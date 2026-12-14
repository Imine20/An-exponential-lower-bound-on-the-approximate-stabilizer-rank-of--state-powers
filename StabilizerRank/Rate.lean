module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Removing a uniform prefactor

Here k indexes admissible lengths. The manuscript has N = 5700 k and m = 3800 k.
Only the existence of arbitrarily large tested powers is used.
-/

noncomputable section
namespace StabilizerRank

def rate : ℝ := 561 / 162500

def controls (k : ℕ) : ℕ :=
  ⌊(459 / 25000 : ℝ) * (3800 * (k : ℝ))⌋₊

def growth (n : ℕ) : ℝ := (2 : ℝ) ^ (rate * (n : ℝ))

theorem growth_pos (n : ℕ) : 0 < growth n :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem growth_mul (n t : ℕ) : growth (n*t) = growth n ^ t := by
  unfold growth
  rw [Nat.cast_mul, ← mul_assoc, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]

theorem rate_identity :
    rate * 5700 = (11 / 39 : ℝ) * ((459 / 25000 : ℝ) * 3800) := by
  norm_num [rate]

theorem floor_loss (k : ℕ) (D : ℝ) :
    growth (5700*k) ≤
      (2 : ℝ) ^ (D + 11/39) * (2 : ℝ) ^ ((11/39:ℝ) * (controls k : ℝ) - D) := by
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  have h := Nat.lt_floor_add_one ((459 / 25000 : ℝ) * (3800 * (k : ℝ)))
  unfold controls
  push_cast
  unfold rate
  linarith

/-- The ranks need not be positive for this limiting argument. -/
theorem remove_prefactor {a b C : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hC : 0 < C)
    (powers : ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧ a ^ t ≤ C * b ^ t) : a ≤ b := by
  by_contra! h
  have hlt : b / a < 1 := (div_lt_one ha).mpr h
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hC) hlt
  obtain ⟨t, ht, hpow⟩ := powers N
  have hsmall := lt_of_le_of_lt (pow_le_pow_of_le_one (div_nonneg hb ha.le) hlt.le ht) hN
  rw [div_pow, div_lt_div_iff₀ (pow_pos ha t) hC, one_mul, mul_comm] at hsmall
  exact (not_lt.mpr hpow) hsmall

/-- Choose a multiple of 5700 beyond both thresholds without rounding n. -/
theorem admissible_powers (n : ℕ) (hn : 0 < n) (k₀ N : ℕ) :
    ∃ t k : ℕ, N ≤ t ∧ k₀ ≤ k ∧ 0 < t ∧ n*t = 5700*k := by
  let j := k₀ + N + 1
  refine ⟨5700*j, n*j, ?_, ?_, ?_, ?_⟩
  · unfold j
    omega
  · exact le_trans (by unfold j; omega : k₀ ≤ j) (Nat.le_mul_of_pos_left j hn)
  · unfold j
    omega
  · ring

end StabilizerRank
