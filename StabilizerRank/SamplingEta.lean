module

public import StabilizerRank.SamplingBounds
public import StabilizerRank.Basis

@[expose] public section

/-! The single-bit postselection ratio in computational coordinates. -/
noncomputable section
namespace StabilizerRank.Sampling

def singleRatio (b : Bool) : ℂ := (1 + (if b then -1 else 1)*ω)/(1+ω)

private theorem omega_re : ω.re = Real.sqrt 2 / 2 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  rw [ω, Complex.div_ofReal_re, Complex.add_re, Complex.one_re, Complex.I_re, add_zero]
  field_simp
  exact (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)).symm

private theorem plus_sq : ‖1+ω‖ ^ 2 = 2 + Real.sqrt 2 := by
  rw [norm_add_sq (𝕜 := ℂ)]
  simp [omega_re]
  ring

private theorem minus_sq : ‖1-ω‖ ^ 2 = 2 - Real.sqrt 2 := by
  rw [norm_sub_sq (𝕜 := ℂ)]
  simp [omega_re]
  ring

@[simp] theorem singleRatio_false : singleRatio false = 1 := by
  have h : 1 + ω ≠ 0 := by
    intro h
    have hh := plus_sq
    rw [h, norm_zero] at hh
    linarith [Real.sqrt_nonneg 2]
  simp [singleRatio, div_self h]

theorem singleRatio_sq (b : Bool) : ‖singleRatio b‖ ^ 2 = if b then SamplingBounds.u else 1 := by
  cases b
  · simp
  · simp only [singleRatio, ite_true, neg_one_mul, ← sub_eq_add_neg, norm_div, div_pow,
      plus_sq, minus_sq, SamplingBounds.u]
    rw [div_eq_iff (by positivity)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

end StabilizerRank.Sampling
