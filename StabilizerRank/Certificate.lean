module

public import StabilizerRank.CertificateConstants
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform certificate for the code rate

We use a three-term lower bound on the logarithm in place of the
logarithmic-mean concavity argument. The rest of the certificate uses
exact rational arithmetic.
-/

noncomputable section
namespace StabilizerRank.Certificate
open Real Set

private theorem entropy_right {p : ℝ} (hp : 2⁻¹ ≤ p) (hp' : p ≤ 1) :
    2 * (p - 2⁻¹) ^ 2 ≤ log 2 - binEntropy p := by
  let f (x : ℝ) := log 2 - binEntropy x - 2 * (x - 2⁻¹) ^ 2
  let f' (x : ℝ) := -(log (1 - x) - log x) - 2 * (2 * (x - 2⁻¹))
  have hmono : MonotoneOn f (Icc (2⁻¹) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f' := f')
    · exact ((continuous_const.sub binEntropy_continuous).sub
        (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).continuousOn
    · intro x hx
      rw [interior_Icc, Set.mem_Ioo] at hx
      have h₁ := (hasDerivAt_binEntropy (p := x) (by linarith [hx.1]) hx.2.ne).const_sub (log 2)
      have h₂ := ((((hasDerivAt_id' x).sub_const (2⁻¹)).pow 2).const_mul 2)
      simpa only [f, f', Pi.sub_def, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one,
        mul_one] using (h₁.sub h₂).hasDerivWithinAt (s := interior (Icc (2⁻¹) 1))
    · intro x hx
      rw [interior_Icc, Set.mem_Ioo] at hx
      have h := Real.sum_range_le_log_div (x := 2*x - 1) (by linarith [hx.1])
        (by linarith [hx.2]) 1
      rw [show (1 + (2*x - 1)) / (1 - (2*x - 1)) = x / (1 - x) by
        have h₁ : 1 - x ≠ 0 := by linarith [hx.2]
        have h₂ : 1 - (2*x - 1) ≠ 0 := by linarith [hx.2]
        field_simp
        ring, Real.log_div (by linarith [hx.1]) (by linarith [hx.2])] at h
      norm_num at h
      unfold f'
      linarith
  have h := hmono (show (2⁻¹ : ℝ) ∈ Icc 2⁻¹ 1 from ⟨le_rfl, by norm_num⟩) ⟨hp,hp'⟩ hp
  simp only [f, binEntropy_two_inv, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
  linarith

/-- Quadratic entropy deficit in bits, with both endpoints included. -/
theorem entropy_deficit {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    2.88 * (p - 0.5) ^ 2 ≤ 1 - H₂ p := by
  have hh : 2 * (p - 0.5) ^ 2 ≤ log 2 - binEntropy p := by
    rcases le_total 2⁻¹ p with hl | hr
    · linarith [entropy_right hl hp']
    · have h := entropy_right (p := 1-p) (by linarith) (by linarith)
      rw [binEntropy_one_sub] at h
      linarith
  rw [H₂, le_sub_comm, div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  have hlog : 0 ≤ 2 - 2.88 * log 2 := by linarith [Real.log_two_lt_d9]
  linarith [mul_nonneg hlog (sq_nonneg (p - 0.5))]

private theorem polynomial {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    log 2 ≤ 2 * (0.360855 - 0.081855 * t) * (1 + t ^ 2 / 3 + t ^ 4 / 5) := by
  have h : 0 ≤ (t - 0.337)^2 * (0.247955643879096 + 0.031561079406 * t +
      t^2 * (0.122273892 - 0.032742 * t)) := by
    have hc : 0 < 0.122273892 - 0.032742 * t := by linarith
    positivity
  linarith [Real.log_two_lt_d9]

theorem reciprocal_g {p : ℝ} (hp : 0 < p) :
    1 / g p ≤ 0.279 + 1.458 * p := by
  let t := 0.495 / (2 * p + 0.495)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := by
    unfold t
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hI : 1 + 0.495 / p = (1 + t) / (1 - t) := by
    rw [eq_div_iff (show 1 - t ≠ 0 by linarith)]
    unfold t
    field_simp
    ring
  have hlog := Real.sum_range_le_log_div ht.le ht' 3
  rw [← hI] at hlog
  norm_num [Finset.sum_range_succ] at hlog
  have hcoeff : (0.279 + 1.458 * p) * t = 0.360855 - 0.081855 * t := by
    unfold t
    field_simp
    ring
  have htaylor : 2 * t * (1 + t ^ 2 / 3 + t ^ 4 / 5) ≤ log (1 + 0.495 / p) := by
    linarith
  rw [div_le_iff₀ (g_pos hp), g, Real.logb, ← mul_div_assoc,
      le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), one_mul]
  calc
    _ ≤ _ := polynomial ht.le ht'
    _ = (0.279 + 1.458 * p) * (2 * t * (1 + t ^ 2 / 3 + t ^ 4 / 5)) := by
      rw [← hcoeff]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htaylor (by positivity)

theorem F_lower {p : ℝ} (hp : 0 ≤ p) :
    0.0861 * p / (1.336195 + 1.75689 * p) ≤ F p := by
  rcases eq_or_lt_of_le hp with rfl | h
  · simp
  have hg := g_pos h
  have hb := B₀_pos
  have hd : 1 + B₀ / g p ≤ 1.336195 + 1.75689 * p := by
    have hx := mul_le_mul B₀_upper.le (reciprocal_g h) (by positivity) (by norm_num)
    rw [← mul_div_assoc, mul_one] at hx
    linarith
  unfold F
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hd).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right A₀_lower.le hp) (by positivity))

private theorem minorant {p : ℝ} (hp : 0 ≤ p) :
    0.01838 < 2.88 / 19 * (p - 0.5)^2 + 0.0861 * p / (1.336195 + 1.75689 * p) := by
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)]
  linarith only [mul_nonneg hp (sq_nonneg (p - 0.41)), sq_nonneg (p - 0.4105),
    sq_nonneg (p - 0.4095)]

/-- Uniform bound on the exponent for every relative weight. -/
theorem gap {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (0.01838 : ℝ) < (1 - H₂ p) / 19 + F p := by
  have h₁ := entropy_deficit hp hp'
  have h₂ := F_lower hp
  linarith [minorant hp]

end StabilizerRank.Certificate
