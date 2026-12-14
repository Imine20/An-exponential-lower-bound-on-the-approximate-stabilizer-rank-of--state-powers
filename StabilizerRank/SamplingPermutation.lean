module

public import StabilizerRank.Tail
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Uniform permutations and Bernoulli weights

At the empirical density of a bit string, its weight is a mode of the
binomial law. Permuting that string therefore costs at most a factor of
one plus its length in the expectation of any nonnegative function.
-/

noncomputable section
namespace StabilizerRank.Sampling
open Finset

variable {n : ℕ}

def bitsWeight (e : Bits n) := (univ.filter fun i => e i = true).card

theorem bitsWeight_le (e : Bits n) : bitsWeight e ≤ n := by
  simpa [bitsWeight] using card_filter_le univ (fun i => e i = true)

def density (e : Bits n) : ℝ := (bitsWeight e:ℝ) / n

theorem density_bounds (hn : 0 < n) (e : Bits n) :
    0 ≤ density e ∧ density e ≤ 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr (bitsWeight_le e))⟩

def binMass (n : ℕ) (d : ℝ) (j : ℕ) : ℝ :=
  d^j * (1-d)^(n-j) * (n.choose j : ℝ)

theorem binMass_mode {d : ℝ} {k : ℕ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hk : (k:ℝ) = n * d) (hk' : k ≤ n) {j : ℕ} (hj : j ≤ n) :
    binMass n d j ≤ binMass n d k := by
  have hq : 0 ≤ 1-d := sub_nonneg.mpr hd'
  have hstep (i : ℕ) (hi : i < n) :
      binMass n d i * (((n:ℝ)-i)*d) =
        binMass n d (i+1) * (((i:ℝ)+1)*(1-d)) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n i)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hi.le, Nat.cast_add_one] at h
    unfold binMass
    rw [show n-i = n-(i+1)+1 by omega, pow_succ, pow_succ]
    linear_combination -(d^i * d * (1-d)^(n-(i+1)) * (1-d)) * h
  have hpos (i : ℕ) : 0 ≤ binMass n d i := by unfold binMass; positivity
  rcases le_total j k with hjk | hjk
  · induction hjk using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih =>
      have hit : i < n := hi.trans_le hk'
      have hcast : (i:ℝ)+1 ≤ k := by exact_mod_cast hi
      have hleft : 0 < ((n:ℝ)-i)*d := by
        have hpd : 0 < d := by
          by_contra! h
          have hd0 := le_antisymm h hd
          rw [hd0, mul_zero] at hk
          linarith [Nat.cast_nonneg (α:=ℝ) i]
        exact mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hit)) hpd
      refine le_trans ?_ (ih (by omega))
      apply (mul_le_mul_iff_of_pos_right hleft).mp
      rw [hstep i hit]
      exact mul_le_mul_of_nonneg_left (by linarith only [hcast, hk, hd]) (hpos _)
  · induction hjk with
    | refl => exact le_rfl
    | @step i hi ih =>
      have hcast : (k:ℝ) ≤ i := Nat.cast_le.mpr hi
      have hpd : 0 < 1-d := by
        by_contra! h
        have hd1 : d = 1 := by linarith
        rw [hd1, mul_one] at hk
        linarith [show (i:ℝ) + 1 ≤ n by exact_mod_cast hj]
      refine le_trans ?_ (ih (by omega))
      apply (mul_le_mul_iff_of_pos_right (mul_pos (by positivity : 0 < (i:ℝ) + 1) hpd)).mp
      rw [← hstep i hj]
      exact mul_le_mul_of_nonneg_left (by linarith only [hcast, hk, hd']) (hpos _)

theorem binMass_lower {d : ℝ} {k : ℕ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hk : (k:ℝ) = n * d) (hk' : k ≤ n) :
    1 ≤ ((n:ℝ)+1) * binMass n d k := by
  calc
    (1:ℝ) = (d + (1-d))^n := by rw [add_sub_cancel, one_pow]
    _ = ∑ i ∈ range (n+1), binMass n d i := add_pow _ _ _
    _ ≤ ∑ _i ∈ range (n+1), binMass n d k :=
      sum_le_sum fun _ hi => binMass_mode hd hd' hk hk' (mem_range_succ_iff.mp hi)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add_one]

/-- Equal weight lets us match the one positions and zero positions separately. -/
theorem perm_of_same_weight {e x : Bits n} (h : bitsWeight e = bitsWeight x) :
    ∃ σ : Equiv.Perm (Fin n), e ∘ σ = x := by
  let X := fun i => x i = true
  let E := fun i => e i = true
  have hcard : Fintype.card {i // X i} = Fintype.card {i // E i} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h.symm
  have hcomp : Fintype.card {i // ¬ X i} = Fintype.card {i // ¬ E i} := by
    rw [Fintype.card_subtype_compl X, Fintype.card_subtype_compl E, hcard]
  let f := Fintype.equivOfCardEq hcard
  let g := Fintype.equivOfCardEq hcomp
  refine ⟨(Equiv.sumCompl X).symm.trans ((Equiv.sumCongr f g).trans (Equiv.sumCompl E)), ?_⟩
  funext i
  simp only [Function.comp_apply, Equiv.trans_apply]
  by_cases hi : X i
  · rw [Equiv.sumCompl_symm_apply_of_pos hi]
    exact (f ⟨i, hi⟩).property.trans hi.symm
  · rw [Equiv.sumCompl_symm_apply_of_neg hi]
    exact (Bool.eq_false_iff.mpr (g ⟨i, hi⟩).property).trans (Bool.eq_false_iff.mpr hi).symm

def bitProb (d : ℝ) (b : Bool) : ℝ := if b then d else 1-d

def bernoulli (d : ℝ) (x : Bits n) : ℝ := ∏ i, bitProb d (x i)

theorem bernoulli_weight (d : ℝ) (x : Bits n) :
    bernoulli d x = d ^ bitsWeight x * (1-d) ^ (n - bitsWeight x) := by
  have h := card_filter_add_card_filter_not (s:=univ) (fun i => x i = true)
  rw [card_univ, Fintype.card_fin] at h
  unfold bernoulli bitProb bitsWeight
  rw [prod_ite, prod_const, prod_const]
  congr 2
  omega

def bitsSupportEquiv (n : ℕ) : Bits n ≃ Finset (Fin n) where
  toFun x := univ.filter fun i => x i = true
  invFun s i := decide (i ∈ s)
  left_inv x := by funext i; simp
  right_inv s := by ext i; simp

theorem bernoulli_mass (d : ℝ) {k : ℕ} (hk : k ≤ n) :
    (∑ x : Bits n, if bitsWeight x = k then bernoulli d x else 0) = binMass n d k := by
  let f := fun j : ℕ => if j = k then d^j * (1-d)^(n-j) else (0 : ℝ)
  calc
    _ = ∑ s : Finset (Fin n), f s.card := by
      apply Fintype.sum_equiv (bitsSupportEquiv n)
      intro x
      rw [bernoulli_weight]
      rfl
    _ = ∑ s ∈ (univ : Finset (Fin n)).powerset, f s.card := by simp
    _ = _ := by
      rw [sum_powerset_apply_card, card_univ, Fintype.card_fin]
      simp [f, nsmul_eq_mul, mem_range_succ_iff.mpr hk, binMass, mul_comm]

/-- Permutations at a fixed weight cost a factor at most n + 1 compared with
independent Bernoulli bits of the empirical density. -/
theorem uniform_permutation_bound (hn : 0 < n) (e : Bits n)
    (f : Bits n → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ π : Equiv.Perm (Fin n), f (e ∘ π)) ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
        (((n:ℝ)+1) * ∑ x, bernoulli (density e) x * f x) := by
  let d := density e
  let U (x : Bits n) := ∑ π : Equiv.Perm (Fin n), f (x ∘ π)
  have hU (x : Bits n) : 0 ≤ U x := sum_nonneg (fun _ _ => hf _)
  have heq (x : Bits n) (hw : bitsWeight x = bitsWeight e) : U e = U x := by
    obtain ⟨σ, rfl⟩ := perm_of_same_weight hw
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)
  have hchange (π : Equiv.Perm (Fin n)) :
      (∑ x : Bits n, bernoulli d x * f (x ∘ π)) = ∑ x : Bits n, bernoulli d x * f x := by
    apply Fintype.sum_equiv (π.symm.arrowCongr (Equiv.refl Bool))
    intro x
    change bernoulli d x * f (x ∘ π) = bernoulli d (x ∘ π) * f (x ∘ π)
    rw [bernoulli, bernoulli, ← Equiv.prod_comp π (fun i => bitProb d (x i))]
    rfl
  obtain ⟨hd,hd'⟩ := density_bounds hn e
  have hprob (x : Bits n) : 0 ≤ bernoulli d x := by
    rw [bernoulli_weight]
    have hd₀ : 0 ≤ d := hd
    have hq : 0 ≤ 1 - d := sub_nonneg.mpr hd'
    positivity
  have hnd : (bitsWeight e:ℝ) = n * d := by
    unfold d density
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  have hmode := binMass_lower hd hd' hnd (bitsWeight_le e)
  rw [← bernoulli_mass _ (bitsWeight_le e)] at hmode
  calc
    U e ≤ (((n:ℝ)+1) * (∑ x, if bitsWeight x = bitsWeight e then bernoulli d x else 0)) * U e :=
      le_mul_of_one_le_left (hU _) hmode
    _ ≤ ((n:ℝ)+1) * ∑ x, bernoulli d x * U x := by
      rw [mul_assoc, sum_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro x _
      split
      · rename_i h
        rw [heq x h]
      · rw [zero_mul]
        exact mul_nonneg (hprob x) (hU x)
    _ = _ := by
      unfold U
      simp only [mul_sum]
      rw [sum_comm]
      simp_rw [← mul_sum, hchange]
      rw [sum_const, card_univ, nsmul_eq_mul, mul_left_comm]

end StabilizerRank.Sampling
