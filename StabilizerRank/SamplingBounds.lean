module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Independent-bit generating functions for weighted sampling

The exponents `M`, `P`, `S` count marked retained bits, projected pairs
and single-bit projections. The two bounds apply before conditioning
on the total weight.
-/
noncomputable section
namespace StabilizerRank.SamplingBounds
open Real

def u : ℝ := 3 - 2 * Real.sqrt 2

theorem u_pos : 0 < u := by
  unfold u
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem u_upper : u < 0.172 := by
  unfold u
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

private theorem pair_pos (d : ℝ) : 0 < 1 - 2 * d + 2 * d ^ 2 := by
  nlinarith [sq_nonneg (d - 0.5)]

private theorem single_pos {d : ℝ} (hd : d ≤ 1) : 0 < 1 - (1-u)*d := by
  have hu : 0 ≤ 1-u := by linarith [u_upper]
  linarith [mul_le_mul_of_nonneg_left hd hu, u_pos]

private theorem small_pair_log {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 0.05) :
    log (1 - 2*d + 2*d^2) ≤ -1.99 * d := by
  let v := 2 * d * (1 - d)
  have hv : 0 ≤ v := mul_nonneg (by positivity) (by linarith)
  have hv' : v < 1 := by unfold v; linarith [pair_pos d]
  have h2 : 0 < 2 - v := by linarith
  have h1 : 0 < 1 - v := by linarith
  have hl := Real.sum_range_le_log_div (x := v / (2-v)) (by positivity)
    (by rw [div_lt_iff₀ h2]; linarith) 1
  have hr : (1 + v / (2-v)) / (1 - v / (2-v)) = (1-v)⁻¹ := by
    have hden : 0 < 1 - v / (2-v) := by
      rw [sub_pos, div_lt_iff₀ h2]; linarith
    rw [div_eq_iff hden.ne']
    field_simp
    ring
  rw [hr, Real.log_inv] at hl
  norm_num at hl
  have hlin : 1.99 * d / 2 ≤ v / (2 - v) := by
    rw [le_div_iff₀ h2]
    have h : 0 ≤ 0.02 - 0.02*d - 3.98*d^2 := by nlinarith
    unfold v
    linarith [mul_nonneg hd h]
  rw [show 1 - 2*d + 2*d^2 = 1 - v by unfold v; ring]
  linarith

/-- Three terms of the atanh expansion bound the single-bit factor
on the extreme upper tail. -/
theorem extreme_log : log 0.2134 < -1.5 := by
  have hl := Real.sum_range_le_log_div (x := 3933/6067) (by norm_num) (by norm_num) 3
  rw [show (1 + (3933:ℝ)/6067) / (1 - 3933/6067) = (0.2134:ℝ)⁻¹ by norm_num,
    Real.log_inv] at hl
  norm_num [Finset.sum_range_succ] at hl ⊢
  linarith

theorem light {d p m : ℝ} {M P S : ℕ} (hd : 0 ≤ d) (hd' : d ≤ 0.05)
    (hp : 0 < p) (hm : 0 ≤ m) (hM : (M:ℝ) = p * m) (hP : (P:ℝ) = 0.245 * m)
    (hS : (S:ℝ) = 0.01 * m) :
    (1 + 0.495*d/p)^M * (1-2*d+2*d^2)^P * (1-(1-u)*d)^S ≤ 1 := by
  have ha : 0 < 1 + 0.495*d/p := by positivity
  have hb := pair_pos d
  have hc := single_pos (d := d) (by linarith)
  have h₁ : p * m * log (1 + 0.495*d/p) ≤ 0.495 * m * d := by
    apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ha)
      (show 0 ≤ p * m by positivity)).trans
    apply le_of_eq
    field_simp
    ring
  have h₂ := mul_le_mul_of_nonneg_left (small_pair_log hd hd')
    (show 0 ≤ 0.245 * m by positivity)
  have h₃ : log (1-(1-u)*d) ≤ -0.828*d := by
    linarith [Real.log_le_sub_one_of_pos hc, mul_le_mul_of_nonneg_right u_upper.le hd]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 0.01 * m by positivity)
  conv_rhs => rw [← Real.exp_zero]
  rw [← Real.log_le_iff_le_exp (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, hM, hP, hS]
  linarith only [h₁, h₂, h₄, mul_nonneg hm hd]

theorem heavy {d m : ℝ} {P S : ℕ} (hd : 0.05 < d) (hd' : d ≤ 1) (hm : 0 ≤ m)
    (hP : (P:ℝ) = 0.245 * m) (hS : (S:ℝ) = 0.01 * m) :
    (1-2*d+2*d^2)^P * (1-(1-u)*d)^S ≤ Real.exp (-0.015*m) := by
  have hd₀ : 0 ≤ d := by linarith
  have hb := pair_pos d
  have hc := single_pos hd'
  have hu : 0 ≤ 1 - u := by linarith [u_upper]
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, hP, hS]
  rcases le_or_gt d 0.95 with h | h
  · have h₁ : log (1-2*d+2*d^2) ≤ -0.095 := by
      nlinarith [Real.log_le_sub_one_of_pos hb]
    have h₂ := Real.log_nonpos hc.le (sub_le_self _ (mul_nonneg hu hd₀))
    linarith only [mul_le_mul_of_nonneg_left h₁ hm, mul_le_mul_of_nonneg_left h₂ hm, hm]
  · have h₁ := Real.log_nonpos hb.le (by nlinarith)
    have h₂ : log (1-(1-u)*d) ≤ -1.5 := by
      apply le_trans _ extreme_log.le
      apply Real.log_le_log hc
      linarith [mul_le_mul_of_nonneg_left h.le hu, u_upper]
    linarith only [mul_le_mul_of_nonneg_left h₁ hm, mul_le_mul_of_nonneg_left h₂ hm]

end StabilizerRank.SamplingBounds
