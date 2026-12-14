module

public import StabilizerRank.CertificateDefs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Short rational estimates for the two network constants. -/
noncomputable section
namespace StabilizerRank.Certificate

open Real

theorem W_pos : 0 < W := by unfold W; positivity

theorem W_upper : W < 2 * (0.56 + 0.82849261) := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 1 - 0.56 ^ 2 by norm_num)
  unfold W
  nlinarith

theorem W_lower : 2 * (0.56 + 0.82849260) < W := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 1 - 0.56 ^ 2 by norm_num)
  unfold W
  nlinarith [Real.sqrt_nonneg (1 - 0.56 ^ 2)]

theorem δ_lower : 4 * (1 - 0.85229104) < δ := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 1 - 2 * 0.56 * 0.36 + 0.36 ^ 2 by norm_num)
  unfold δ
  nlinarith

private theorem log26_upper : Real.logb 2 (26/25) < 0.0566 := by
  have h := Real.log_div_le_sum_range_add (x := 1/51) (by norm_num) (by norm_num) 1
  rw [show (1 + (1:ℝ) / 51) / (1 - 1 / 51) = 26 / 25 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  rw [Real.logb, div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  norm_num
  linarith [Real.log_two_gt_d9]

private theorem log25_upper : Real.logb 2 25 < 4.646 := by
  have h := Real.log_div_le_sum_range_add (x := 1/9) (by norm_num) (by norm_num) 2
  rw [show (1 + (1:ℝ) / 9) / (1 - 1 / 9) = 5 / 4 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  have h' : Real.log 25 = 2 * Real.log (5/4) + 4 * Real.log 2 := by
    rw [show (25:ℝ) = (5/4)^2 * 2^4 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num
  rw [Real.logb, div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), h']
  norm_num
  linarith [Real.log_two_gt_d9]

theorem A₀_lower : 0.0861 < A₀ := by
  rw [A₀, lt_div_iff₀ W_pos]
  linarith [δ_lower, log26_upper, W_upper]

theorem A₀_pos : 0 < A₀ := lt_trans (by norm_num) A₀_lower

theorem B₀_upper : B₀ < 1.205 := by
  rw [B₀, div_lt_iff₀ W_pos]
  linarith [W_lower, log25_upper]

theorem B₀_pos : 0 < B₀ := by
  exact div_pos (mul_pos (by norm_num) (Real.logb_pos (by norm_num) (by norm_num))) W_pos

end StabilizerRank.Certificate
