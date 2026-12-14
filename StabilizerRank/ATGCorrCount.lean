module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Sample count for the Frobenius correlation bound

Here q is the reciprocal squared cosine and m the requested precision in bits.
The ceiling in the sample count costs at most one extra bit.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Corr
open Filter

def count (q : ℝ) (n m : ℕ) : ℕ := ⌈q ^ n * ((2:ℝ) ^ m) ^ 2⌉₊

theorem count_pos {q : ℝ} (hq : 1 ≤ q) (n m : ℕ) : 0 < count q n m := by
  have : 0 < q := zero_lt_one.trans_le hq
  exact Nat.ceil_pos.mpr (by positivity)

theorem count_log {q : ℝ} (hq : 1 ≤ q) (n m : ℕ) :
    Real.logb 2 (count q n m) ≤ n * Real.logb 2 q + 2 * m + 1 := by
  have h : 1 ≤ q ^ n * ((2:ℝ) ^ m) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq) (one_le_pow₀ (one_le_pow₀ (by norm_num)))
  have hu : (count q n m:ℝ) ≤ 2 * (q ^ n * ((2:ℝ) ^ m) ^ 2) := by
    unfold count
    linarith only [h, Nat.ceil_lt_add_one (zero_le_one.trans h)]
  have hq' := zero_lt_one.trans_le hq
  apply (Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (Nat.cast_pos.mpr (count_pos hq n m)) hu).trans
  rw [Real.logb_mul (by norm_num) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  push_cast
  linarith

theorem eventual_price {q w W d : ℝ} (hq : 1 ≤ q) (hW : 0 < W)
    (hs : d < w - W * Real.logb 2 q) :
    ∃ g δ : ℝ, 0 < g ∧ 0 < δ ∧
      ∀ᶠ n : ℕ in atTop, (n:ℝ) * d + W * Real.logb 2 (count q n ⌈δ * n⌉₊) ≤
        (w - g) * n := by
  let g := (w - W * Real.logb 2 q - d) / 2
  let δ := g / (4 * W)
  have hg : 0 < g := by unfold g; linarith
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ * (4 * W) = g := div_mul_cancel₀ _ (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (6 * W / g)
  refine ⟨g,δ,hg,hδ,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' := (div_lt_iff₀ hg).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hl := count_log hq n ⌈δ * n⌉₊
  have hm := Nat.ceil_lt_add_one (show 0 ≤ δ * n by positivity)
  have hw : Real.logb 2 (count q n ⌈δ * n⌉₊) ≤ n * Real.logb 2 q + 2 * δ * n + 3 := by
    linarith only [hl,hm]
  have hg' : 2 * g = w - W * Real.logb 2 q - d := by unfold g; ring
  linarith only [mul_le_mul_of_nonneg_left hw hW.le, hn', congrArg (· * (n:ℝ)) he,
    congrArg (· * (n:ℝ)) hg']

end OAI.NumberTheory.Transcendence.Tensor.Robust.Corr
