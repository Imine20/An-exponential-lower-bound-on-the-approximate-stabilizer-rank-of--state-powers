module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! Parameters from the correction network and the sampling argument. -/
noncomputable section
namespace StabilizerRank.Certificate

def W : ℝ := 2 * (0.56 + Real.sqrt (1 - 0.56 ^ 2))

def δ : ℝ := 4 * (1 - Real.sqrt (1 - 2 * 0.56 * 0.36 + 0.36 ^ 2))

def A₀ : ℝ := (9 * δ / 19 - 2 * 0.36 * Real.logb 2 (26 / 25)) / W

def B₀ : ℝ := 2 * 0.36 * Real.logb 2 25 / W

def g (p : ℝ) : ℝ := Real.logb 2 (1 + 0.495 / p)

def F (p : ℝ) : ℝ := A₀ * p / (1 + B₀ / g p)

def H₂ (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

@[simp] theorem F_zero : F 0 = 0 := by simp [F]

theorem g_pos {p : ℝ} (hp : 0 < p) : 0 < g p := by
  unfold g
  apply Real.logb_pos (by norm_num)
  exact lt_add_of_pos_right _ (by positivity)

end StabilizerRank.Certificate
