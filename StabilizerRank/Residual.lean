module

public import StabilizerRank.Tail
public import StabilizerRank.Transfer
public import StabilizerRank.Selection

@[expose] public section

/-! # The mean squared norm of the corrected contraction -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate
namespace StabilizerRank

variable {Ω κ E F : Type*} [Fintype Ω] [Fintype κ] [Zero κ] [DecidableEq κ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] {n : ℕ}
  {C D B : ℝ}

/-- The coefficient array of the residual after discarding the low-weight terms. -/
def residualArray (v : State n) (η : Ω → Bits n → ℂ)
    (b : κ → Ω → Bits n → ℝ) (threshold : κ → ℝ)
    (U : Ω × Ω → κ → BitPair n → E) (z : Ω × Ω) (k : κ) (p : BitPair n) : E :=
  if p ∈ residualKeep b threshold z k then
    ((v p.1 * η z.1 p.1) * conj (v p.2 * η z.2 p.2)) • U z k p
  else 0

/-- Bell.unitBlock_norm and Bell.subtract supply the two block identities.
The set of samples is the product of two permutation and two sign spaces. -/
theorem residual_of_moments (v : State n) (η : Ω → Bits n → ℂ)
    (b : κ → Ω → Bits n → ℝ) (threshold : κ → ℝ)
    (hv : ⟪theta n,v⟫_ℂ = 1) (he : ‖v - theta n‖ ^ 2 ≤ 1 / 100)
    (hη : ∀ x e, ‖η x e‖ ≤ 1) (h₀ : ∀ x, η x (zeroWord n) = 1)
    (hb : ∀ k, k ≠ 0 → ∀ x e, 0 ≤ b k x e) (hD : 0 ≤ D)
    (hT : ∀ k, k ≠ 0 → 0 < threshold k)
    (hm : ∀ k, k ≠ 0 → ∀ e, OneMoment (fun x => ‖η x e‖ ^ 2) (fun x => b k x e) C D)
    (hcode : ∑ k ∈ Finset.univ.erase 0, (threshold k)⁻¹ ≤ B)
    (hbudget : 201 / 10000 + (101 / 100) ^ 2 *
        (C ^ 2 * B + (Fintype.card κ : ℝ) * D) ≤ 1 / 4)
    (I : F) (M R : (Ω × Ω) × BitPair n → F) (hI : I ≠ 0)
    (U : Ω × Ω → κ → BitPair n → E) (hU : ∀ z k p, ‖U z k p‖ = ‖I‖)
    (hblocks : ∀ z s, ‖M (z,s) - R (z,s) - I‖ =
      ‖signedBlocks (residualArray v η b threshold U z) s‖) :
    (∑ a, ‖M a - R a - I‖ ^ 2) ≤
      (Fintype.card ((Ω × Ω) × BitPair n) : ℝ) * (‖I‖ ^ 2 / 4) := by
  have hv₂ : ‖v‖ ^ 2 ≤ 101 / 100 := by
    rw [norm_sub_sq (𝕜 := ℂ), inner_re_symm, hv, RCLike.one_re, norm_theta] at he
    linarith
  have hi := norm_pos_iff.mpr hI
  have hsign : (0:ℝ) < Fintype.card (BitPair n) := Nat.cast_pos.mpr Fintype.card_pos
  have ht := residual_second_moment v η b threshold hv hv₂ hη h₀ hb hD hT hm
    hcode U ‖I‖ hi hU
  have hq := ht.trans (mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg _))
  rw [← Finset.sum_div, div_le_iff₀ (mul_pos hsign (pow_pos hi 2))] at hq
  rw [Fintype.sum_prod_type, Fintype.card_prod (Ω × Ω) (BitPair n), Nat.cast_mul]
  simp_rw [hblocks]
  exact hq.trans_eq (by ring)

end StabilizerRank
