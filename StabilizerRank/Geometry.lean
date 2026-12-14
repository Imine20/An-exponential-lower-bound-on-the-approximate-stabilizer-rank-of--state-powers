module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Correlation bounds in the four-terminal argument

The inner product space may be a space of matrices with the Frobenius inner
product or a space of state vectors. No dimension bound is needed.
-/

open scoped InnerProductSpace

namespace StabilizerRank

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Comparing with the specific approximant gives a lower bound on the
squared overlap with its span. The inequality also holds when either vector
vanishes. -/
theorem projection_lower (θ v : E) :
    (‖θ‖ ^ 2 - ‖θ - v‖ ^ 2) * ‖v‖ ^ 2 ≤ ‖⟪θ, v⟫_ℂ‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ)]
  have h := mul_le_mul_of_nonneg_right (RCLike.re_le_norm ⟪θ, v⟫_ℂ) (sq_nonneg ‖v‖)
  linarith only [h, sq_nonneg (‖⟪θ, v⟫_ℂ‖ - ‖v‖ ^ 2)]

/-- The approximant in (1.2) need not be a unit vector. -/
theorem fidelity_lower_of_dist {θ v : E} (hθ : ‖θ‖ = 1) (hv : v ≠ 0) :
    1 - ‖θ - v‖ ^ 2 ≤ ‖⟪θ, v⟫_ℂ‖ ^ 2 / ‖v‖ ^ 2 := by
  apply (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hv) 2)).mpr
  simpa only [hθ, one_pow] using projection_lower θ v

/-- Relative error at most one half gives squared cosine at least three
quarters, even when the target is unnormalized. -/
theorem cosine_lower_of_half_dist {I Y : E} (hI : I ≠ 0)
    (hd : ‖I - Y‖ ≤ ‖I‖ / 2) :
    3 / 4 ≤ ‖⟪I, Y⟫_ℂ‖ ^ 2 / (‖I‖ ^ 2 * ‖Y‖ ^ 2) := by
  have hi : 0 < ‖I‖ := norm_pos_iff.mpr hI
  have hY : Y ≠ 0 := by
    intro h
    rw [h, sub_zero] at hd
    linarith
  have hy : 0 < ‖Y‖ := norm_pos_iff.mpr hY
  have hsq : 3 / 4 * ‖I‖ ^ 2 ≤ ‖I‖ ^ 2 - ‖I - Y‖ ^ 2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hd 2]
  apply (le_div_iff₀ (mul_pos (pow_pos hi 2) (pow_pos hy 2))).mpr
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans (projection_lower I Y)

variable {A : Type*} [Nonempty A]

/-- In the intended application, Q i X is Φᵢ(X) / Φᵢ(I). The correlation
assumption is (2.1) after exponentiation. Both upper bounds hold for every
index, so the proof does not need a maximizing index. -/
theorem spectral_test {I M R : E} {Q : A → E → ℝ} {B : ℝ}
    (hI : I ≠ 0) (hd : ‖M - R - I‖ ≤ ‖I‖ / 2)
    (hcorr : ∀ Y : E, 0 < ‖⟪I, Y⟫_ℂ‖ ^ 2 / (‖I‖ ^ 2 * ‖Y‖ ^ 2) →
      ‖⟪I, Y⟫_ℂ‖ ^ 2 / (‖I‖ ^ 2 * ‖Y‖ ^ 2) ≤ ⨆ i, Q i Y)
    (hsub : ∀ (i : A) (X Y : E), Q i (X - Y) ≤ Q i X + Q i Y)
    (hR : ∀ i, Q i R ≤ 1 / 4) (hM : ∀ i, Q i M ≤ B) :
    1 / 2 ≤ B := by
  rw [norm_sub_rev] at hd
  have hcos := cosine_lower_of_half_dist hI hd
  have hlow := hcos.trans (hcorr (M - R) (lt_of_lt_of_le (by norm_num) hcos))
  have hupp : (⨆ i, Q i (M - R)) ≤ B + 1 / 4 :=
    ciSup_le fun i => (hsub i M R).trans (add_le_add (hM i) (hR i))
  linarith only [hlow.trans hupp]

/-- Lemma 2.3 in rank form. The half-perimeter W is left as a positive
parameter. The source bound includes the rank cost for both branches. -/
theorem spectral_rank_lower {I M R : E} {Q : A → E → ℝ} {W : ℝ} {q h r : ℕ}
    (hW : 0 < W) (hr : 0 < r)
    (hI : I ≠ 0) (hd : ‖M - R - I‖ ≤ ‖I‖ / 2)
    (hcorr : ∀ Y : E, 0 < ‖⟪I, Y⟫_ℂ‖ ^ 2 / (‖I‖ ^ 2 * ‖Y‖ ^ 2) →
      ‖⟪I, Y⟫_ℂ‖ ^ 2 / (‖I‖ ^ 2 * ‖Y‖ ^ 2) ≤ ⨆ i, Q i Y)
    (hsub : ∀ (i : A) (X Y : E), Q i (X - Y) ≤ Q i X + Q i Y)
    (hR : ∀ i, Q i R ≤ 1 / 4)
    (hM : ∀ i, Q i M ≤ (2 : ℝ) ^ (((4 : ℝ) * q + 2 * 0.56 * h +
      2 * (1 + 0.56) * Real.logb 2 r - (4 * q + 2 * h)) / W)) :
    (2 : ℝ) ^ ((11 / 39 : ℝ) * (h : ℝ) - W / (2 * (1 + 0.56))) ≤ (r : ℝ) := by
  have hbound := spectral_test hI hd hcorr hsub hR hM
  rw [one_div, ← Real.rpow_neg_one] at hbound
  have hlog := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hbound
  have hm := (le_div_iff₀ hW).mp hlog
  apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr hr)).mp
  norm_num at hm ⊢
  linarith only [hm]

end StabilizerRank
