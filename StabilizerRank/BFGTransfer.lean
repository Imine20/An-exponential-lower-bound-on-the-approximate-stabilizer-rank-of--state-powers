module

public import StabilizerRank.BFGPauli

@[expose] public section

/-! Transport all labels of the same coset by one map at A. -/
noncomputable section
namespace StabilizerRank.BFG

def left {n r s t : ℕ} (w : Z n) (X : Q n → Bits t → Bits r → Bits s → ℂ)
    (x : Q n) (ab : Bits t) (ac : Bits r) (g : Bits s) : ℂ :=
  ∑ u, pauli w x u * X u ab ac g

theorem shifted {n r s t : ℕ} (w z : Z n)
    (X Y : Q n → Bits t → Bits r → Bits s → ℂ)
    (C : Bits r → Bits r → Bits s → ℂ)
    (hp : ∀ x y, pauli (z+w) x y = ∑ ab, ∑ ac, ∑ bc, ∑ g,
      X x ab ac g * Y y ab bc g * C ac bc g)
    (x y : Q n) :
    pauli z x y = ∑ ab, ∑ ac, ∑ bc, ∑ g, left w X x ab ac g * Y y ab bc g *
      (sign (z+w).2 w.1 * C ac bc g) := by
  have hw : w + (z + w) = z := by rw [add_comm z, ← add_assoc, z_twice, zero_add]
  have h : pauli z = sign (z+w).2 w.1 • (pauli w * pauli (z+w)) := by
    rw [pauli_mul, hw, smul_smul, sign_self, one_smul]
  rw [h, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  simp only [hp, Finset.mul_sum, left, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ab _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ac _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro bc _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro u _
  ring

end StabilizerRank.BFG
