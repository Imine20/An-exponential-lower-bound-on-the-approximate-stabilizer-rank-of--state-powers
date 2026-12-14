module

public import StabilizerRank.CodeDefs
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Uniform length cutoffs for the two error terms in Section 6. -/
noncomputable section
open Filter Topology
namespace StabilizerRank

abbrev Control (k : ℕ) := Fin (controls k) → ZMod 2
abbrev Generator (k : ℕ) := Fin (controls k) → Fin (200*k) → ZMod 2

def light (k : ℕ) : ℝ := 5700 * (k : ℝ) + 1

def heavy (k : ℕ) : ℝ := light k * Real.exp (-0.015 * (3800 * (k : ℝ)))

theorem heavy_nonneg (k : ℕ) : 0 ≤ heavy k := by unfold heavy light; positivity

def budget (k : ℕ) : ℝ :=
  201 / 10000 + (101 / 100) ^ 2 *
    (light k ^ 2 * codeBeta k + (Fintype.card (Control k) : ℝ) * heavy k)

private theorem decay {b : ℝ} (hb : b < 0) (i : ℕ) :
    Tendsto (fun k : ℕ => (k : ℝ)^i * Real.exp (b * k)) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one i (Real.exp_pos b).le
    (Real.exp_lt_one_iff.mpr hb)
  exact h.congr fun k => by rw [mul_comm b, Real.exp_nat_mul]

theorem light_beta_limit :
    Tendsto (fun k => light k ^ 2 * codeBeta k) atTop (𝓝 0) := by
  let b := Real.log 2 * (-0.00002 * 3800)
  have hb : b < 0 := mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by norm_num)
  have ht := ((((decay hb 3).const_mul (5700^2 * 200)).add
    ((decay hb 2).const_mul (5700^2 + 2*5700*200))).add
    ((decay hb 1).const_mul (2*5700 + 200))).add (decay hb 0)
  simp only [mul_zero, add_zero] at ht
  refine ht.congr fun k => ?_
  unfold light codeBeta
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    show Real.log 2 * (-0.00002 * (3800 * (k:ℝ))) = b * k by unfold b; ring]
  ring

theorem control_heavy_limit :
    Tendsto (fun k => (Fintype.card (Control k) : ℝ) * heavy k) atTop (𝓝 0) := by
  let b := (Real.log 2 * (459/25000) - 0.015) * 3800
  have hb : b < 0 := by unfold b; linarith only [Real.log_two_lt_d9]
  have ht := ((decay hb 1).const_mul 5700).add (decay hb 0)
  simp only [mul_zero, add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun k => mul_nonneg (Nat.cast_nonneg _) (heavy_nonneg _)) (fun k => ?_)
  have hc : (Fintype.card (Control k) : ℝ) ≤
      Real.exp (Real.log 2 * ((459 / 25000 : ℝ) * (3800 * (k:ℝ)))) := by
    simp only [Control, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
  refine (mul_le_mul_of_nonneg_right hc (heavy_nonneg k)).trans_eq ?_
  unfold heavy light
  rw [mul_left_comm, ← Real.exp_add,
    show Real.log 2 * (459/25000 * (3800 * (k:ℝ))) + -0.015 * (3800 * (k:ℝ)) =
      b * k by unfold b; ring]
  ring

theorem eventually_budget :
    ∀ᶠ k in atTop, 0 < k ∧ codeBeta k ≤ 1/4 ∧ budget k ≤ 1/4 := by
  have h := (light_beta_limit.add control_heavy_limit).eventually
    (gt_mem_nhds (show (0:ℝ)+0 < 1/5 by norm_num))
  filter_upwards [h, eventually_gt_atTop 0] with k hk hk0
  have small : light k ^ 2 * codeBeta k + (Fintype.card (Control k) : ℝ) * heavy k < 1/5 := hk
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Control k))) (heavy_nonneg k)
  refine ⟨hk0, ?_, ?_⟩
  · have hl : 1 ≤ light k := le_add_of_nonneg_left (by positivity)
    have hβ : 0 ≤ codeBeta k := by unfold codeBeta; positivity
    linarith only [small, hn, mul_le_mul_of_nonneg_right (one_le_pow₀ hl : 1 ≤ light k ^ 2) hβ]
  · unfold budget
    linarith only [small]

end StabilizerRank
