module

public import StabilizerRank.Certificate

@[expose] public section

/-! Real thresholds, with no rounding of the exponent. -/
noncomputable section
namespace StabilizerRank.Certificate

def threshold (p m : ℝ) : ℝ := A₀ * p * m / (B₀ + g p)

theorem threshold_nonneg {p m : ℝ} (hp : 0 < p) (hm : 0 ≤ m) :
    0 ≤ threshold p m :=
  div_nonneg (mul_nonneg (mul_pos A₀_pos hp).le hm) (add_pos B₀_pos (g_pos hp)).le

theorem balance_tail {p : ℝ} (hp : 0 < p) (m : ℝ) :
    g p * threshold p m = m * F p := by
  have hg := g_pos hp
  have hb := B₀_pos
  unfold threshold F
  field_simp
  ring

theorem balance {p : ℝ} (hp : 0 < p) (m : ℝ) :
    -A₀ * p * m + B₀ * threshold p m = -m * F p := by
  have h : threshold p m * (B₀ + g p) = A₀ * p * m :=
    div_mul_cancel₀ _ (add_pos B₀_pos (g_pos hp)).ne'
  linarith [balance_tail hp m]

theorem threshold_power {p : ℝ} (hp : 0 < p) (m : ℝ) :
    ((1 + 0.495 / p) ^ threshold p m)⁻¹ = (2:ℝ) ^ (-m * F p) := by
  have he : (2:ℝ) ^ g p = 1 + 0.495 / p := by
    exact Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  calc
    _ = (((2:ℝ) ^ g p) ^ threshold p m)⁻¹ := by rw [he]
    _ = _ := by
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), balance_tail hp m, neg_mul,
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]

end StabilizerRank.Certificate
