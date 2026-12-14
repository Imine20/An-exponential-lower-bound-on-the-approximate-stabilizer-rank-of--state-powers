module

public import StabilizerRank.Walsh
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The high-weight residual

One sample in Ω chooses a permutation for one branch. We sum over Ω × Ω
for the two independent permutations. All means in the hypotheses are
written with denominators cleared. The boost represents λ^Y, and the
threshold T represents λ^s. A label may use either one of the two estimates
from Lemma 5.1. We do not assume that different labels are independent.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace StabilizerRank

variable {Ω : Type*} [Fintype Ω] {n : ℕ} {C D T : ℝ}

/-- The two alternatives in the one-string estimate, with the projection
weight already squared. -/
def OneMoment (w boost : Ω → ℝ) (C D : ℝ) : Prop :=
  (∑ x, w x * boost x) ≤ (Fintype.card Ω : ℝ) * C ∨
  (∑ x, w x) ≤ (Fintype.card Ω : ℝ) * D

private theorem product_sum (a b : Ω → ℝ) :
    (∑ z : Ω × Ω, a z.1 * b z.2) = (∑ x, a x) * ∑ y, b y := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- A light pair pays the reciprocal threshold. If either label is heavy,
the other projection has weight at most one, so a single D suffices. -/
theorem pair_tail_bound (w u b c : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 ≤ c x)
    (hD : 0 ≤ D) (hT : 0 < T)
    (h₁ : OneMoment w b C D) (h₂ : OneMoment u c C D) :
    (∑ z : Ω × Ω, if T < b z.1 * c z.2 then w z.1 * u z.2 else 0) ≤
      (Fintype.card (Ω × Ω) : ℝ) * (C ^ 2 / T + D) := by
  have hcard : (Fintype.card (Ω × Ω) : ℝ) = (Fintype.card Ω : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, sq]
  have he :
      (∑ z : Ω × Ω, if T < b z.1 * c z.2 then w z.1 * u z.2 else 0) ≤
        (∑ x, w x) * ∑ y, u y := by
    rw [← product_sum]
    apply Finset.sum_le_sum
    intro z _
    split
    · exact le_rfl
    · exact mul_nonneg (hw _).1 (hu _).1
  have hcap (a : Ω → ℝ) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) :
      ∑ x, a x ≤ (Fintype.card Ω : ℝ) := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun x _ => (ha x).2))
  have hheavy :
      (Fintype.card Ω : ℝ) ^ 2 * D ≤ (Fintype.card (Ω × Ω) : ℝ) * (C ^ 2 / T + D) := by
    rw [hcard]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)
  rcases h₁ with h₁ | h₁
  · rcases h₂ with h₂ | h₂
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right hD) (Nat.cast_nonneg (Fintype.card (Ω × Ω))))
      rw [← mul_div_assoc, le_div_iff₀ hT, Finset.sum_mul]
      calc
        _ ≤ ∑ z : Ω × Ω, (w z.1 * b z.1) * (u z.2 * c z.2) := by
          apply Finset.sum_le_sum
          intro z _
          rw [mul_mul_mul_comm (w z.1) (b z.1)]
          split
          · rename_i hgt
            exact mul_le_mul_of_nonneg_left hgt.le
              (mul_nonneg (hw _).1 (hu _).1)
          · rw [zero_mul]
            exact mul_nonneg (mul_nonneg (hw _).1 (hu _).1) (mul_nonneg (hb _) (hc _))
        _ = (∑ x, w x * b x) * ∑ y, u y * c y := product_sum (fun x => w x*b x) (fun y => u y*c y)
        _ ≤ ((Fintype.card Ω : ℝ) * C) * ((Fintype.card Ω : ℝ) * C) := by
          have hnn : 0 ≤ ∑ x, u x * c x :=
            Finset.sum_nonneg (fun x _ => mul_nonneg (hu x).1 (hc x))
          exact mul_le_mul h₁ h₂ hnn (hnn.trans h₂)
        _ = _ := by rw [hcard, ← sq, mul_pow]
    · refine he.trans (le_trans ?_ hheavy)
      rw [sq, mul_assoc]
      exact mul_le_mul (hcap w hw) h₂ (Finset.sum_nonneg fun x _ => (hu x).1)
        (Nat.cast_nonneg _)
  · refine he.trans (le_trans ?_ hheavy)
    rw [sq, mul_right_comm _ _ D]
    exact mul_le_mul h₁ (hcap u hu) (Finset.sum_nonneg fun x _ => (hu x).1)
      (mul_nonneg (Nat.cast_nonneg _) hD)


/-- The strict high-weight event, depending on the two permutations
and the two original strings, independently of the signs. -/
def tailKeep (b : Ω → Bits n → ℝ) (T : ℝ) (z : Ω × Ω) : Finset (BitPair n) :=
  Finset.univ.filter fun p => T < b z.1 p.1 * b z.2 p.2

/-- The bound of Lemma 5.2 after averaging over the independent signs.
The two copies use the same functions at independent arguments. -/
theorem nonzero_control_tail (v : State n) (η : Ω → Bits n → ℂ) (b : Ω → Bits n → ℝ)
    (hv₂ : ‖v‖ ^ 2 ≤ 101 / 100) (hη : ∀ x e, ‖η x e‖ ≤ 1)
    (hb : ∀ x e, 0 ≤ b x e) (hD : 0 ≤ D) (hT : 0 < T)
    (hm : ∀ e, OneMoment (fun x => ‖η x e‖ ^ 2) (fun x => b x e) C D) :
    (∑ z : Ω × Ω, ∑ p ∈ tailKeep b T z,
      ‖v p.1 * η z.1 p.1‖ ^ 2 * ‖v p.2 * η z.2 p.2‖ ^ 2) ≤
     (Fintype.card (Ω × Ω) : ℝ) * ((101 / 100) ^ 2 * (C ^ 2 / T + D)) := by
  let m (e : Bits n) := ‖v e‖ ^ 2
  let w (e : Bits n) (x : Ω) := ‖η x e‖ ^ 2
  have hw (e : Bits n) (x : Ω) : 0 ≤ w e x ∧ w e x ≤ 1 := by
    refine ⟨sq_nonneg _, ?_⟩
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hη x e) 2
  have hmass : (∑ p : BitPair n, m p.1 * m p.2) ≤ (101 / 100 : ℝ) ^ 2 := by
    rw [product_sum, ← sq]
    have hmv : ∑ e, m e = ‖v‖ ^ 2 := (EuclideanSpace.norm_sq_eq v).symm
    rw [hmv]
    exact pow_le_pow_left₀ (sq_nonneg _) hv₂ 2
  simp only [tailKeep, Finset.sum_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ p : BitPair n, (m p.1 * m p.2) *
        ((Fintype.card (Ω × Ω) : ℝ) * (C ^ 2 / T + D)) := by
      apply Finset.sum_le_sum
      intro p _
      have hpair := pair_tail_bound (w p.1) (w p.2) (fun x => b x p.1) (fun x => b x p.2)
        (hw _) (hw _) (fun x => hb x _) (fun x => hb x _) hD hT (hm _) (hm _)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hpair (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z _
      split
      · simp only [m, w, norm_mul, mul_pow]
        exact (mul_mul_mul_comm _ _ _ _).le
      · simp
    _ ≤ (101 / 100 : ℝ) ^ 2 * ((Fintype.card (Ω × Ω) : ℝ) * (C ^ 2 / T + D)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = _ := by rw [mul_left_comm]


variable {κ : Type*} [Fintype κ] [Zero κ] [DecidableEq κ]

/-- The zero block omits only the ideal pair. Other blocks keep the
strict upper tail of the selected weight. -/
def residualKeep (b : κ → Ω → Bits n → ℝ) (threshold : κ → ℝ)
    (z : Ω × Ω) (k : κ) : Finset (BitPair n) :=
  if k = 0 then Finset.univ.erase (zeroWord n, zeroWord n)
  else tailKeep (b k) (threshold k) z

/-- Summing the individual residual estimates gives the right hand side
of the final error bound in Section 6. No independence between different k is used. -/
theorem total_tail_bound (v : State n) (η : Ω → Bits n → ℂ)
    (b : κ → Ω → Bits n → ℝ) (threshold : κ → ℝ)
    (hv : ⟪theta n, v⟫_ℂ = 1) (hv₂ : ‖v‖ ^ 2 ≤ 101 / 100)
    (hη : ∀ x e, ‖η x e‖ ≤ 1) (h₀ : ∀ x, η x (zeroWord n) = 1)
    (hb : ∀ k, k ≠ 0 → ∀ x e, 0 ≤ b k x e) (hD : 0 ≤ D)
    (hT : ∀ k, k ≠ 0 → 0 < threshold k)
    (hm : ∀ k, k ≠ 0 → ∀ e, OneMoment (fun x => ‖η x e‖ ^ 2) (fun x => b k x e) C D)
    {B : ℝ} (hcode : ∑ k ∈ Finset.univ.erase 0, (threshold k)⁻¹ ≤ B) :
    (∑ z : Ω × Ω, ∑ k, ∑ p ∈ residualKeep b threshold z k,
      ‖v p.1 * η z.1 p.1‖ ^ 2 * ‖v p.2 * η z.2 p.2‖ ^ 2) ≤
     (Fintype.card (Ω × Ω) : ℝ) *
       (201 / 10000 + (101 / 100) ^ 2 * (C ^ 2 * B + (Fintype.card κ : ℝ) * D)) := by
  let S : Finset κ := Finset.univ.erase 0
  let N : ℝ := Fintype.card (Ω × Ω)
  let a : ℝ := (101 / 100 : ℝ) ^ 2
  let f (k : κ) (z : Ω × Ω) := ∑ p ∈ residualKeep b threshold z k,
      ‖v p.1 * η z.1 p.1‖ ^ 2 * ‖v p.2 * η z.2 p.2‖ ^ 2
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have ha : 0 ≤ a := sq_nonneg _
  have hf₀ : (∑ z, f 0 z) ≤ N * (201 / 10000) := by
    calc
      _ ≤ ∑ _z : Ω × Ω, (201 / 10000 : ℝ) := by
        apply Finset.sum_le_sum
        intro z _
        simpa only [f, residualKeep, ite_true] using
          zero_control_tail v (η z.1) (η z.2) hv hv₂ (hη _) (hη _) (h₀ _) (h₀ _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hf : (∑ k ∈ S, ∑ z, f k z) ≤ N * (a * (C ^ 2 * B + (Fintype.card κ : ℝ) * D)) := by
    calc
      _ ≤ ∑ k ∈ S, N * (a * (C ^ 2 / threshold k + D)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk₀ := (Finset.mem_erase.mp hk).1
        simpa only [f, residualKeep, ite_eq_right hk₀] using
          nonzero_control_tail v η (b k) hv₂ hη (hb k hk₀) hD (hT k hk₀) (hm k hk₀)
      _ ≤ _ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hn
        apply mul_le_mul_of_nonneg_left _ ha
        simp only [div_eq_mul_inv, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hcode (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ S)) hD)
  change (∑ z, ∑ k, f k z) ≤ N * (201 / 10000 + a * (C ^ 2 * B + (Fintype.card κ : ℝ) * D))
  rw [Finset.sum_comm, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : κ)),
    mul_add N, add_comm _ (∑ z, f 0 z)]
  exact add_le_add hf₀ hf


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Equation the final error bound in Section 6 before dividing both sides by the number of permutation
pairs. U may depend on both permutations, but not on either sign string.
Its common norm R is the norm of the identity. -/
theorem residual_second_moment (v : State n) (η : Ω → Bits n → ℂ)
    (b : κ → Ω → Bits n → ℝ) (threshold : κ → ℝ)
    (hv : ⟪theta n, v⟫_ℂ = 1) (hv₂ : ‖v‖ ^ 2 ≤ 101 / 100)
    (hη : ∀ x e, ‖η x e‖ ≤ 1) (h₀ : ∀ x, η x (zeroWord n) = 1)
    (hb : ∀ k, k ≠ 0 → ∀ x e, 0 ≤ b k x e) (hD : 0 ≤ D)
    (hT : ∀ k, k ≠ 0 → 0 < threshold k)
    (hm : ∀ k, k ≠ 0 → ∀ e, OneMoment (fun x => ‖η x e‖ ^ 2) (fun x => b k x e) C D)
    {B : ℝ} (hcode : ∑ k ∈ Finset.univ.erase 0, (threshold k)⁻¹ ≤ B)
    (U : Ω × Ω → κ → BitPair n → E) (R : ℝ) (hR : 0 < R)
    (hU : ∀ z k p, ‖U z k p‖ = R) :
    let A := fun (z : Ω × Ω) (k : κ) (p : BitPair n) =>
      if p ∈ residualKeep b threshold z k then
        ((v p.1 * η z.1 p.1) * conj (v p.2 * η z.2 p.2)) • U z k p
      else 0
    (∑ z, (∑ s, ‖signedBlocks (A z) s‖ ^ 2) / ((Fintype.card (BitPair n) : ℝ) * R ^ 2)) ≤
     (Fintype.card (Ω × Ω) : ℝ) *
       (201 / 10000 + (101 / 100) ^ 2 * (C ^ 2 * B + (Fintype.card κ : ℝ) * D)) := by
  intro A
  refine le_trans ?_ (total_tail_bound v η b threshold hv hv₂ hη h₀ hb hD hT hm hcode)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro z _
  exact truncated_second_moment (fun e => v e * η z.1 e) (fun e => v e * η z.2 e)
    (residualKeep b threshold z) (U z) R hR (hU z)

end StabilizerRank
