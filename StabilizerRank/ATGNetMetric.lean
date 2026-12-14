module

public import StabilizerRank.ATGPlane
public import StabilizerRank.ATGCorrTwirl

@[expose] public section

/-! Reorder the matrix entries into the two crossed pairs of legs. The
Bell transform and the control-difference reindexing preserve the inner
product, including its complex phase. -/
noncomputable section
namespace StabilizerRank.ATG
open OAI.NumberTheory.Transcendence.Tensor
open Triangle Model
open scoped ComplexConjugate InnerProductSpace

variable {k : ℕ}

def matrixIndex (k : ℕ) : (Control k × Control k) × Coordinates (L k) ≃ Four k where
  toFun z := (((z.1.1,z.2.1.1),(z.1.2,z.2.2.1)),z.2.1.2,z.2.2.2)
  invFun i := ((i.1.1.1,i.1.2.1),(i.1.1.2,i.2.1),i.1.2.2,i.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem output_energy (v : Planar.Y k) : Robust.energy (output v) = ‖v‖ ^ 2 := by
  rw [Robust.energy, ← Equiv.sum_comp (matrixIndex k) (fun i => ‖output v i‖ ^ 2),
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact entry_norm_sq v

theorem output_inner (u v : Planar.Y k) :
    ∑ i, conj (output u i) * output v i = ⟪u,v⟫_ℂ := by
  rw [← Equiv.sum_comp (matrixIndex k) (fun i => conj (output u i) * output v i),
    Fintype.sum_prod_type, Fintype.sum_prod_type, ← entry_inner]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro z _
  exact mul_comm _ _

theorem output_identity (k : ℕ) :
    output (Bell.identity (Control k) (Xi k)) =
      tmul (wire (Left k) ℂ) (wire (Right k) ℂ) := by
  classical
  funext i
  rw [output, identity_entry, tmul_apply, wire, wire]
  by_cases ha : i.1.1 = i.1.2 <;> simp [ha]

theorem cosine_eq (v : Planar.Y k) :
    Robust.cosineSq (output v) (tmul (wire (Left k) ℂ) (wire (Right k) ℂ)) =
      Planar.cosineSq v := by
  rw [← output_identity, Robust.cosineSq, output_inner, output_energy, output_energy,
    Planar.cosineSq, mul_comm (‖v‖ ^ 2)]

theorem card_left (k : ℕ) : Fintype.card (Left k) = 2 ^ (q k + controls k) := by
  apply Nat.cast_injective (R := ℝ)
  rw [← rpow_bits]
  rw [Left, bits_prod, bits_control, bits_data, add_comm, ← Nat.cast_add, Real.rpow_natCast,
    Nat.cast_pow, Nat.cast_ofNat]

theorem card_right (k : ℕ) : Fintype.card (Right k) = 2 ^ q k := by
  apply Nat.cast_injective (R := ℝ)
  rw [← rpow_bits, Right, bits_data, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

end StabilizerRank.ATG
