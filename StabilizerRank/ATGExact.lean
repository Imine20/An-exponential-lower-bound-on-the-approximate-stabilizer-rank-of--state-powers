module

public import StabilizerRank.ATGBlock
public import OAI.NumberTheory.Transcendence.Tensor.Price.Basic

@[expose] public section

/-! Products of wires have exactly their nominal supply cost. A lower
price for the product itself would give a one-term block discount with
zero error at every precision. -/
noncomputable section
namespace StabilizerRank.ATG
open OAI.NumberTheory.Transcendence.Tensor

private theorem exact_discount (W : Wires Plane) (δ : ℝ) (p : ℕ) (η : ℝ)
    (hη : 0 < η) (h : TP W.layout (W.tensor ℂ) (W.cost - δ)) :
    Nonempty (BlockDiscount W δ p η) := by
  refine ⟨{
    H := Unit
    I := Unit
    card_le := ?_
    z := fun _ x => W.tensor ℂ (x ())
    price := fun _ => W.cost - δ
    tp := fun _ => h.pull (Layout.local_eval (fun _ : Unit => W.layout) ())
    expansion := ?_
  }⟩
  · simp only [Fintype.card_unit, Nat.cast_one, mul_one]
    exact Real.one_le_rpow (by norm_num) hη.le
  · intro k
    refine ⟨{fun _ => ()}, ?_, ?_⟩
    · intro f _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_unit,
        Nat.cast_one, nsmul_eq_mul, mul_one]
      exact (mul_comm _ _).le
    · intro x
      refine ⟨0, ?_⟩
      simp only [Finset.sum_singleton, Fintype.prod_unique, PUnit.default_eq_unit,
        Int.cast_zero, mul_zero, sub_self, norm_zero]
      positivity

theorem exact_wires (W : Wires Plane) {p : ℝ} :
    TP W.layout (W.tensor ℂ) p ↔ W.cost ≤ p := by
  refine ⟨fun h => ?_, fun hp => W.tp.mono hp⟩
  by_contra! hlt
  apply blockObstruction.forbid W (W.cost - p) (sub_pos.mpr hlt)
  intro q η hη
  exact exact_discount W (W.cost - p) q η hη (by rwa [sub_sub_cancel])

end StabilizerRank.ATG
