module

public import StabilizerRank.Rank
public import StabilizerRank.Geometry
public import StabilizerRank.Averaging
public import StabilizerRank.Rate

@[expose] public section

/-!
# From Proposition 6.1 to Theorem 1.1

The starting threshold and additive loss are quantified before the vector.
This order matters when the initial overlap is exponentially small.
-/
noncomputable section
open scoped InnerProductSpace

namespace StabilizerRank

def fidelity {n : ℕ} (v : State n) : ℝ :=
  ‖⟪theta n, v⟫_ℂ‖ ^ 2 / ‖v‖ ^ 2

namespace Dictionary
variable (D : Dictionary) {n : ℕ}

/-- The uniform estimate used in Section 6, supplied by Paper.near.
The common loss C may in particular be W/(2*(1+x)). -/
def NearBound : Prop :=
  ∃ (k₀ : ℕ) (C : ℝ), ∀ k : ℕ, k₀ ≤ k → ∀ ψ : State (5700*k),
    ⟪theta (5700*k), ψ⟫_ℂ = 1 → ‖ψ - theta (5700*k)‖ ^ 2 ≤ (1:ℝ)/100 →
    (2 : ℝ) ^ ((11/39 : ℝ) * (controls k : ℝ) - C) ≤ (D.rank ψ : ℝ)

/-- Select a short superposition of sign images. -/
theorem amplify (v : State n) (hv : ⟪theta n, v⟫_ℂ = 1) :
    ∃ ψ : State n, ⟪theta n, ψ⟫_ℂ = 1 ∧ ‖ψ - theta n‖ ^ 2 ≤ (1:ℝ)/100 ∧
      (D.rank ψ : ℝ) ≤ 101 * (D.rank v : ℝ) * ‖v‖ ^ 2 :=
  averaging (fun x : State n => D.rank x) (theta n) v (fun b => W b v)
    (norm_theta n) hv (sum_W_sub_theta v hv)
    (fun b => (inner_theta_W b v).trans hv)
    (fun b => norm_W_sub_theta b v) (fun b => D.rank_W b v)
    D.rank_zero D.rank_add D.rank_smul

/-- Exponential form of the inequality at lines 1162–1169. All constants are independent of v. -/
theorem uniform_loss (h : D.NearBound) :
    ∃ (k₀ : ℕ) (B : ℝ), 0 < B ∧ ∀ (N k : ℕ), N = 5700*k → k₀ ≤ k →
      ∀ v : State N, ⟪theta N, v⟫_ℂ = 1 →
        growth N ≤ B * ((D.rank v : ℝ) * ‖v‖ ^ 2) := by
  obtain ⟨k₀,C,hnear⟩ := h
  refine ⟨k₀, (2:ℝ) ^ (C + 11/39) * 101, by positivity, ?_⟩
  intro N k hN hk v hv
  subst N
  obtain ⟨ψ,hψ,he,hcost⟩ := D.amplify v hv
  calc
    growth (5700*k) ≤ _ := floor_loss k C
    _ ≤ (2:ℝ) ^ (C + 11/39) * (101 * (D.rank v : ℝ) * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left ((hnear k hk ψ hψ he).trans hcost) (by positivity)
    _ = _ := by ring

/-- The tensor-power step is applied to a vector whose target coefficient
is one. Its norm can be arbitrarily large. -/
theorem normalized_lower (h : D.NearBound) (hn : 0 < n)
    (v : State n) (hv : ⟪theta n, v⟫_ℂ = 1) :
    growth n ≤ (D.rank v : ℝ) * ‖v‖ ^ 2 := by
  obtain ⟨k₀, B, hB, hlarge⟩ := D.uniform_loss h
  apply remove_prefactor (growth_pos n) (by positivity) hB
  intro N
  obtain ⟨t,k,ht,hk,_,hlen⟩ := admissible_powers n hn k₀ N
  refine ⟨t, ht, ?_⟩
  have hp := hlarge (n*t) k hlen hk (copies v t) (by rw [inner_copies, hv, one_pow])
  rw [growth_mul, norm_copies_sq] at hp
  rw [mul_pow]
  refine hp.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ?_ (by positivity)) hB.le)
  exact_mod_cast D.rank_copies v t

/-- Squared overlap bound, with growth moved to the left of (1.1). -/
theorem fidelity_mul_growth (h : D.NearBound) (hn : 0 < n)
    (v : State n) (hv : v ≠ 0) :
    fidelity v * growth n ≤ (D.rank v : ℝ) := by
  by_cases hz : ⟪theta n, v⟫_ℂ = 0
  · simp [fidelity, hz]
  let a := ⟪theta n, v⟫_ℂ
  have ha : 0 < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) _
  have hb : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) _
  have hw : ⟪theta n, a⁻¹ • v⟫_ℂ = 1 := by
    rw [inner_smul_right]
    exact inv_mul_cancel₀ hz
  have hl := (D.normalized_lower h hn _ hw).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (D.rank_smul a⁻¹ v)) (sq_nonneg _))
  rw [norm_smul, norm_inv, mul_pow, inv_pow] at hl
  change ‖a‖ ^ 2 / ‖v‖ ^ 2 * growth n ≤ _
  rw [div_mul_eq_mul_div, div_le_iff₀ hb]
  calc
    _ ≤ ‖a‖ ^ 2 * ((D.rank v : ℝ) * ((‖a‖ ^ 2)⁻¹ * ‖v‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hl ha.le
    _ = _ := by
      have hne : ‖a‖ ≠ 0 := (norm_pos_iff.mpr hz).ne'
      field_simp

theorem fidelity_bound (h : D.NearBound) (hn : 0 < n)
    (v : State n) (hv : v ≠ 0) :
    fidelity v ≤ (D.rank v : ℝ) * (2 : ℝ) ^ (-(rate * n)) := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv]
  exact (le_div_iff₀ (growth_pos n)).mpr (D.fidelity_mul_growth h hn v hv)

/-- Equation (1.2) with no normalization required of the approximant. -/
theorem approximate_lower (h : D.NearBound) (hn : 0 < n)
    (ε : ℝ) (hε : 0 ≤ ε) (hsmall : ε < 1) :
    (1 - ε ^ 2) * (2 : ℝ) ^ ((561 / 162500 : ℝ) * n) ≤
      (D.approxRank (theta n) ε hε : ℝ) := by
  obtain ⟨v, hdist, hr⟩ := D.approxRank_spec (theta n) ε hε
  have hv : v ≠ 0 := by
    intro hz
    rw [hz, sub_zero, norm_theta] at hdist
    exact hsmall.not_ge hdist
  have hfid : 1 - ε ^ 2 ≤ fidelity v :=
    (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2) 1).trans
      (fidelity_lower_of_dist (norm_theta n) hv)
  rw [← hr]
  exact (mul_le_mul_of_nonneg_right hfid (growth_pos n).le).trans
    (D.fidelity_mul_growth h hn v hv)

end Dictionary
end StabilizerRank
