module

public import StabilizerRank.BFGDefs

@[expose] public section

/-! The number of orthogonal nonzero control columns. -/
namespace StabilizerRank.BFG

theorem column_bound {h n : ℕ} {D : Type} [Fintype D] (V : Q h × Z n → ℂ)
    (rep : D → Z n) (hn : ∀ i, ∃ a, V (a,rep i) ≠ 0)
    (ho : ∀ i j, i ≠ j → ∑ a, V (a,rep i) * star (V (a,rep j)) = 0) :
    Fintype.card D ≤ 2 ^ h := by
  let u : D → EuclideanSpace ℂ (Q h) := fun i => WithLp.toLp 2 fun a => V (a,rep i)
  have hz (i : D) : u i ≠ 0 := by
    obtain ⟨a,ha⟩ := hn i
    intro he
    exact ha (congrArg (fun f : EuclideanSpace ℂ (Q h) => f a) he)
  have hi : LinearIndependent ℂ u := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero hz
    intro i j hij
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    exact ho j i hij.symm
  simpa [finrank_euclideanSpace, Q, Fintype.card_fun, ZMod.card] using hi.fintype_card_le_finrank

end StabilizerRank.BFG
