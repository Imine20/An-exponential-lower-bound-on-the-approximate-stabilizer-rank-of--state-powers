module

public import StabilizerRank.SamplingPermutation
public import StabilizerRank.SamplingBounds

@[expose] public section

/-!
# The layout of projected positions and the independent-bit product formula
-/
noncomputable section
namespace StabilizerRank.Sampling
open Finset

abbrev Layout (n m P S : ℕ) := (Fin m ⊕ (Fin P × Bool) ⊕ Fin S) ≃ Fin n
variable {n m P S : ℕ}

/-- Retained positions, paired positions, single positions. -/
def split (l : Layout n m P S) :
    Bits n ≃ Bits m × (Fin P → Bool × Bool) × Bits S :=
  (l.symm.arrowCongr (Equiv.refl Bool)).trans <|
    (Equiv.sumArrowEquivProdArrow _ _ _).trans <|
      Equiv.prodCongr (Equiv.refl _) <|
        (Equiv.sumArrowEquivProdArrow _ _ _).trans <|
          Equiv.prodCongr ((Equiv.curry _ _ _).trans
            ((Equiv.refl (Fin P)).arrowCongr (Equiv.boolArrowEquivProd _))) (Equiv.refl _)

def projection (l : Layout n m P S) (u : ℝ) (e : Bits n) : ℝ :=
  (∏ i : Fin P, if ((split l e).2.1 i).1 = ((split l e).2.1 i).2 then (1:ℝ) else 0) *
    ∏ i : Fin S, if (split l e).2.2 i then u else 1

def markedWeight (l : Layout n m P S) (A : Finset (Fin m)) (e : Bits n) : ℕ :=
  (A.filter fun i => (split l e).1 i = true).card

def boost (l : Layout n m P S) (A : Finset (Fin m)) (p : ℝ) (e : Bits n) : ℝ :=
  (1 + 0.495 / p) ^ markedWeight l A e

theorem boost_nonneg (l : Layout n m P S) (A : Finset (Fin m)) {p : ℝ} (hp : 0 < p)
    (e : Bits n) : 0 ≤ boost l A p e := by
  unfold boost
  positivity

theorem projection_nonneg (l : Layout n m P S) (e : Bits n) :
    0 ≤ projection l SamplingBounds.u e := by
  unfold projection
  apply mul_nonneg
  · apply prod_nonneg
    intro i _
    split <;> norm_num
  · apply prod_nonneg
    intro i _
    split
    · exact SamplingBounds.u_pos.le
    · exact zero_le_one

theorem projection_le_one (l : Layout n m P S) (e : Bits n) :
    projection l SamplingBounds.u e ≤ 1 := by
  unfold projection
  have hu := SamplingBounds.u_pos
  have hu' := SamplingBounds.u_upper
  refine le_trans (mul_le_of_le_one_left ?_ ?_) ?_
  · apply prod_nonneg
    intro i _
    split <;> linarith
  · apply prod_le_one₀ <;> intro i _ <;> split <;> norm_num
  · apply prod_le_one₀ <;> intro i _ <;> split <;> linarith

private def markCost (A : Finset (Fin m)) (d p : ℝ) (i : Fin m) (b : Bool) :=
  bitProb d b * (if i ∈ A then if b then 1 + 0.495 / p else 1 else 1)

private def pairCost (d : ℝ) (_i : Fin P) (z : Bool × Bool) :=
  (bitProb d z.2 * bitProb d z.1) * (if z.1 = z.2 then (1:ℝ) else 0)

private def singleCost (d u : ℝ) (_i : Fin S) (b : Bool) :=
  bitProb d b * (if b then u else 1)

private theorem sum_markCost (A : Finset (Fin m)) (d p : ℝ) :
    (∑ w : Bits m, ∏ i, markCost A d p i (w i)) = (1 + 0.495*d/p)^A.card := by
  rw [← Fintype.prod_sum (markCost A d p), ← prod_const, ← Fintype.prod_ite_mem A]
  apply prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  by_cases hi : i ∈ A <;> simp [markCost, bitProb, hi]
  ring

private theorem sum_pairCost (P : ℕ) (d : ℝ) :
    (∑ w : Fin P → Bool × Bool, ∏ i, pairCost d i (w i)) = (1 - 2*d + 2*d^2)^P := by
  rw [← Fintype.prod_sum (pairCost (P:=P) d)]
  have h (i : Fin P) : ∑ z, pairCost d i z = 1 - 2*d + 2*d^2 := by
    simp [Fintype.sum_prod_type, pairCost, bitProb]
    ring
  simp only [h, prod_const, card_univ, Fintype.card_fin]

private theorem sum_singleCost (S : ℕ) (d u : ℝ) :
    (∑ w : Bits S, ∏ i, singleCost d u i (w i)) = (1 - (1-u)*d)^S := by
  rw [← Fintype.prod_sum (singleCost (S:=S) d u)]
  have h (i : Fin S) : ∑ z, singleCost d u i z = 1 - (1-u)*d := by
    simp [singleCost, bitProb]
    ring
  simp only [h, prod_const, card_univ, Fintype.card_fin]

private theorem factored (l : Layout n m P S) (A : Finset (Fin m)) (d p u : ℝ) (e : Bits n) :
    bernoulli d e * (projection l u e * boost l A p e) =
    (∏ i, markCost A d p i ((split l e).1 i)) *
      (∏ i, pairCost d i ((split l e).2.1 i)) *
      (∏ i, singleCost d u i ((split l e).2.2 i)) := by
  have he : bernoulli d e = (∏ i, bitProb d ((split l e).1 i)) *
      ((∏ i, bitProb d (((split l e).2.1 i).2) * bitProb d (((split l e).2.1 i).1)) *
      (∏ i, bitProb d ((split l e).2.2 i))) := by
    rw [bernoulli, ← Equiv.prod_comp l, Fintype.prod_sum_type, Fintype.prod_sum_type,
      Fintype.prod_prod_type]
    simp only [Fintype.prod_bool]
    rfl
  rw [he, projection, boost, markedWeight, ← prod_const, prod_filter]
  unfold markCost pairCost singleCost
  simp only [prod_mul_distrib, Fintype.prod_ite_mem]
  ring

theorem generating (l : Layout n m P S) (A : Finset (Fin m)) (d p u : ℝ) :
    ∑ e : Bits n, bernoulli d e * (projection l u e * boost l A p e) =
      (1 + 0.495*d/p)^A.card * (1 - 2*d + 2*d^2)^P * (1 - (1-u)*d)^S := by
  rw [← sum_markCost, ← sum_pairCost, ← sum_singleCost]
  let g := fun w : Bits m × (Fin P → Bool × Bool) × Bits S =>
    (∏ i, markCost A d p i (w.1 i)) *
      (∏ i, pairCost d i (w.2.1 i)) * (∏ i, singleCost d u i (w.2.2 i))
  refine (Fintype.sum_equiv (split l) _ g (factored l A d p u)).trans ?_
  simp only [g, Fintype.sum_prod_type, ← mul_sum, ← sum_mul]

theorem unweighted (l : Layout n m P S) (d u : ℝ) :
    ∑ e : Bits n, bernoulli d e * projection l u e =
      (1 - 2*d + 2*d^2)^P * (1 - (1-u)*d)^S := by
  simpa [boost, markedWeight] using generating l ∅ d 1 u

end StabilizerRank.Sampling
