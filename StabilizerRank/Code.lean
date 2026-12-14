module

public import StabilizerRank.CodeDefs
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace StabilizerRank

open Finset

/-- Binary words are determined by their support. -/
def wordSupportEquiv (L : ℕ) : (Fin L → ZMod 2) ≃ Finset (Fin L) where
  toFun w := univ.filter fun i => w i ≠ 0
  invFun s i := if i ∈ s then 1 else 0
  left_inv w := by
    funext i
    have hc : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hc (w i) with h | h <;> simp [h]
  right_inv s := by
    ext i
    by_cases h : i ∈ s <;> simp [h]

theorem sum_wordWeight (L : ℕ) (f : ℕ → ℝ) :
    (∑ w : Fin L → ZMod 2, f (wordWeight w)) =
      ∑ j ∈ range (L+1), (L.choose j : ℝ) * f j := by
  calc
    _ = ∑ s : Finset (Fin L), f s.card :=
      Fintype.sum_equiv (wordSupportEquiv L) _ _ (fun _ => rfl)
    _ = ∑ s ∈ (univ : Finset (Fin L)).powerset, f s.card := by simp
    _ = _ := by rw [sum_powerset_apply_card]; simp [nsmul_eq_mul]

/-- A single binomial probability is bounded by one. -/
theorem binomial_probability_le_one {j L : ℕ} (hj : j ≤ L)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    p ^ j * (1 - p) ^ (L - j) * (L.choose j : ℝ) ≤ 1 := by
  have hq := sub_nonneg.mpr hp'
  calc
    _ ≤ ∑ i ∈ range (L+1), p ^ i * (1 - p) ^ (L - i) * (L.choose i : ℝ) :=
      single_le_sum (f := fun i => p ^ i * (1 - p) ^ (L - i) * (L.choose i : ℝ))
        (fun _ _ => by positivity) (mem_range_succ_iff.mpr hj)
    _ = 1 := by rw [← add_pow, add_sub_cancel, one_pow]

/-- The base-two entropy bound, without logarithms of zero at either endpoint. -/
theorem choose_le_binary_entropy {j L : ℕ} (hj : j ≤ L) :
    (L.choose j : ℝ) ≤ (2:ℝ) ^ ((L:ℝ) * (Real.binEntropy ((j:ℝ) / L) / Real.log 2)) := by
  by_cases hj0 : j = 0
  · simp [hj0]
  have hL : 0 < (L : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hj0).trans_le hj
  by_cases hjL : j = L
  · simp [hjL, div_self hL.ne']
  let p := (j:ℝ) / L
  have hp : 0 < p := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)) hL
  have hp' : p < 1 := (div_lt_one hL).mpr (Nat.cast_lt.mpr (lt_of_le_of_ne hj hjL))
  have hq : 0 < 1 - p := sub_pos.mpr hp'
  apply (mul_le_mul_iff_of_pos_left (mul_pos (pow_pos hp j) (pow_pos hq (L-j)))).mp
  refine (binomial_probability_le_one hj hp.le hp'.le).trans (le_of_eq ?_)
  have hlog : Real.log (2:ℝ) ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have hpow (x : ℝ) (hx : 0 < x) (n : ℕ) : x ^ n = Real.exp (n * Real.log x) := by
    rw [Real.exp_nat_mul, Real.exp_log hx]
  rw [hpow p hp, hpow (1-p) hq, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
      ← Real.exp_add, ← Real.exp_add, Nat.cast_sub hj,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  conv_lhs => rw [← Real.exp_zero]
  congr 1
  unfold p
  field_simp
  ring

theorem card_binary_words (L : ℕ) :
    (Fintype.card (Fin L → ZMod 2) : ℝ) = (2:ℝ) ^ (L:ℝ) := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Real.rpow_natCast]
  push_cast
  rfl

/-- Each exact weight contributes at most a common exponential bound
after division by the total number of words. -/
theorem weight_contribution_le (F : ℝ → ℝ)
    (hgap : ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
      (0.01838:ℝ) < (1 - Real.binEntropy p / Real.log 2) / 19 + F p)
    {j L m : ℕ} (hj : j ≤ L) (hL : 0 < L) (hm : m = 19 * L) :
    (L.choose j : ℝ) * (2:ℝ) ^ (-(m:ℝ) * F ((j:ℝ) / L)) ≤
      (2:ℝ) ^ (L:ℝ) * (2:ℝ) ^ (-(0.01838:ℝ) * m) := by
  have hp : (j:ℝ) / L ≤ 1 := (div_le_one (Nat.cast_pos.mpr hL)).mpr (Nat.cast_le.mpr hj)
  have hh := mul_le_mul_of_nonneg_left (hgap (by positivity) hp).le (Nat.cast_nonneg (α:=ℝ) L)
  refine le_trans (mul_le_mul_of_nonneg_right (choose_le_binary_entropy hj)
    (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)) ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2), ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  rw [hm]
  push_cast
  linarith only [hh]

/-- Mean over all words, with the denominator cleared. -/
theorem word_cost_sum_le (F : ℝ → ℝ)
    (hgap : ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
      (0.01838:ℝ) < (1 - Real.binEntropy p / Real.log 2) / 19 + F p)
    {L m : ℕ} (hL : 0 < L) (hm : m = 19 * L) :
    (∑ w : Fin L → ZMod 2, wordCost F m w) ≤
      (Fintype.card (Fin L → ZMod 2) : ℝ) *
        (((L:ℝ) + 1) * (2:ℝ) ^ (-(0.01838:ℝ) * m)) := by
  rw [card_binary_words, mul_left_comm, ← Nat.cast_add_one, ← card_range (L + 1),
      ← nsmul_eq_mul, ← sum_const]
  unfold wordCost
  rw [sum_wordWeight L (fun j => (2:ℝ) ^ (-(m:ℝ) * F ((j:ℝ) / L)))]
  exact sum_le_sum (fun _ hj => weight_contribution_le F hgap (mem_range_succ_iff.mp hj) hL hm)

/-- The control count uses the floor from the article. -/
theorem code_budget (k : ℕ) :
    (∑ _a ∈ (univ : Finset (Fin (controls k) → ZMod 2)).erase 0,
      (((200*k:ℕ):ℝ) + 1) * (2:ℝ) ^ (-(0.01838:ℝ) * ((3800*k:ℕ):ℝ))) ≤ codeBeta k := by
  rw [sum_const, nsmul_eq_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_univ ((univ : Finset (Fin (controls k) → ZMod 2)).erase 0))) (by positivity)) ?_
  rw [card_binary_words, mul_left_comm, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  unfold codeBeta
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  unfold controls
  linarith only [Nat.floor_le (by positivity : (0:ℝ) ≤ 459 / 25000 * (3800 * (k:ℝ)))]

/-- Select one binary matrix for all inputs at the given length. A nonzero
kernel element would cost one, contradicting the same budget. -/
theorem choose_binary_code (F : ℝ → ℝ) (hzero : F 0 = 0)
    (hgap : ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
      (0.01838:ℝ) < (1 - Real.binEntropy p / Real.log 2) / 19 + F p)
    {k : ℕ} (hk : 0 < k) (hβ : codeBeta k < 1) :
    ∃ G : Fin (controls k) → Fin (200*k) → ZMod 2,
      (∑ a ∈ univ.erase 0, wordCost F (3800*k) (encodeRow G a)) ≤ codeBeta k ∧
      ∀ a, a ≠ 0 → encodeRow G a ≠ 0 := by
  refine select_binary_code (wordCost F (3800*k)) ?_ ?_
    (word_cost_sum_le F hgap (by positivity) (by ring)) (code_budget k) hβ
  · intro w
    unfold wordCost
    positivity
  · simp [wordCost, wordWeight, hzero]

end StabilizerRank
