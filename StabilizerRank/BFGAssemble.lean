module

public import StabilizerRank.BFGTransfer
public import StabilizerRank.Tensor

@[expose] public section

/-!
# Putting the cosets together

The coset index is shared by A and C. The map at A translates the Pauli
matrix by the chosen representative. The map at C absorbs both the
column coefficient and the phase of this translation.
-/
noncomputable section
namespace StabilizerRank.BFG
variable {h n j r s t : ℕ}

def Acoef (U : Bits j → Q h → ℂ) (rep : Bits j → Z n)
    (X : Q n → Bits t → Bits r → Bits s → ℂ)
    (a : Q h) (x : Q n) (ab : Bits t) (ac : Bits (j+r)) (g : Bits s) : ℂ :=
  U (splitBits j r ac).1 a *
    left (rep (splitBits j r ac).1) X x ab (splitBits j r ac).2 g

def Zcoef (C : Bits j → Z n → ℂ) (rep : Bits j → Z n)
    (F : Z n → Bits r → Bits r → Bits s → ℂ)
    (z : Z n) (ac : Bits (j+r)) (bc : Bits r) (g : Bits s) : ℂ :=
  let d := (splitBits j r ac).1
  C d z * (sign (z+rep d).2 (rep d).1 * F (z+rep d) (splitBits j r ac).2 bc g)

private theorem reindex (f : Bits t → Bits (j+r) → ℂ) :
    (∑ ab, ∑ ac, f ab ac) =
    ∑ d : Bits j, ∑ ab, ∑ e : Bits r, f ab ((splitBits j r).symm (d,e)) := by
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ab _
  rw [← Equiv.sum_comp (splitBits j r).symm (f ab), Fintype.sum_prod_type]

set_option maxHeartbeats 600000 in
theorem assemble (V : Q h × Z n → ℂ) (K : Submodule (ZMod 2) (Z n))
    (rep : Bits j → Z n) (U : Bits j → Q h → ℂ) (C : Bits j → Z n → ℂ)
    (hmem : ∀ d z, C d z ≠ 0 → z + rep d ∈ K)
    (hv : ∀ a z, V (a,z) = ∑ d, U d a * C d z)
    (X Y : Q n → Bits t → Bits r → Bits s → ℂ)
    (F : Z n → Bits r → Bits r → Bits s → ℂ)
    (hK : ∀ z ∈ K, ∀ x y, pauli z x y =
      ∑ ab, ∑ ac, ∑ bc, ∑ g, X x ab ac g * Y y ab bc g * F z ac bc g)
    (a : Q h) (z : Z n) (x y : Q n) :
    V (a,z) * pauli z x y =
      ∑ ab, ∑ ac, ∑ bc, ∑ g, Acoef U rep X a x ab ac g *
        Y y ab bc g * Zcoef C rep F z ac bc g := by
  rw [hv, Finset.sum_mul, reindex (j := j) (r := r)]
  apply Finset.sum_congr rfl
  intro d _
  simp only [Acoef, Zcoef, Equiv.apply_symm_apply]
  by_cases hc : C d z = 0
  · simp [hc]
  rw [shifted (rep d) z X Y (F (z+rep d)) (hK _ (hmem d z hc)) x y]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ab _
  apply Finset.sum_congr rfl
  intro ac _
  apply Finset.sum_congr rfl
  intro bc _
  apply Finset.sum_congr rfl
  intro g _
  ring

end StabilizerRank.BFG
