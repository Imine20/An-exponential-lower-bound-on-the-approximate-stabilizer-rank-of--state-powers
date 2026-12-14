module

public import StabilizerRank.BFGPauli

@[expose] public section

/-! Symplectic transvections on Pauli labels act by left and right
matrix factors independent of the label. -/
noncomputable section
namespace StabilizerRank.BFG
variable {n : ℕ}

def turn (d x : Z n) : Z n := x + symp x d • d

theorem turn_same {d x : Z n} (h : symp x d = 0) : turn d x = x := by
  simp [turn,h]

theorem turn_next {d x : Z n} (h : symp x d = 1) : turn d x = x+d := by
  simp [turn,h]

theorem pairing_fixed (d x : Z n) : symp (turn d x) d = symp x d := by
  rcases bit_cases (symp x d) with h|h
  · rw [turn_same h]
  · rw [turn_next h, symp_add, symp_self, add_zero]

def transvect (d : Z n) : Z n ≃ₗ[ZMod 2] Z n :=
  let hinv : Function.Involutive (turn d) := by
    intro x
    rw [turn, pairing_fixed, turn, add_assoc, ← add_smul, bit_twice, zero_smul, add_zero]
  { toFun := turn d
    invFun := turn d
    left_inv := hinv
    right_inv := hinv
    map_add' := by
      intro x y
      simp only [turn, symp_add, add_smul]
      abel
    map_smul' := by
      intro c x
      rcases bit_cases c with rfl|rfl
      · simp [turn, symp]
      · simp }

theorem turn_symp (d x y : Z n) : symp (turn d x) (turn d y) = symp x y := by
  rcases bit_cases (symp x d) with hx|hx <;> rcases bit_cases (symp y d) with hy|hy
  · rw [turn_same hx, turn_same hy]
  · rw [turn_same hx, turn_next hy, symp_add_right, hx, add_zero]
  · rw [turn_next hx, turn_same hy, symp_add, symp_swap d, hy, add_zero]
  · rw [turn_next hx, turn_next hy, symp_add, symp_add_right, symp_add_right,
      symp_self, hx, symp_swap d, hy, add_zero, add_assoc, bit_twice, add_zero]

abbrev Mat (n : ℕ) := Matrix (Q n) (Q n) ℂ

def Lifted (f : Z n ≃ₗ[ZMod 2] Z n) : Prop :=
  (∀ a b, symp (f a) (f b) = symp a b) ∧
    ∃ L R : Mat n, ∀ w, ∃ c : ℂ, pauli w = c • (L * pauli (f w) * R)

theorem Lifted.comp {f g : Z n ≃ₗ[ZMod 2] Z n} (hf : Lifted f) (hg : Lifted g) :
    Lifted (f.trans g) := by
  refine ⟨fun a b => (hg.1 _ _).trans (hf.1 _ _), ?_⟩
  obtain ⟨L,R,hf'⟩ := hf.2
  obtain ⟨S,T,hg'⟩ := hg.2
  refine ⟨L*S,T*R,fun w => ?_⟩
  obtain ⟨c,hc⟩ := hf' w
  obtain ⟨d,hd⟩ := hg' (f w)
  refine ⟨c*d, ?_⟩
  rw [hc,hd, mul_smul_comm, smul_mul_assoc, smul_smul]
  simp only [LinearEquiv.trans_apply, mul_assoc]

theorem sign_ne (x y : Q n) : sign x y ≠ 0 :=
  left_ne_zero_of_mul_eq_one (sign_self x y)

theorem pauli_comm (d x : Z n) :
    pauli x * pauli d = pm (symp x d) • (pauli d * pauli x) := by
  rw [pauli_mul, pauli_mul, add_comm d, smul_smul, symp, pm_add,
    dotProduct_comm x.1, ← sign_dot, ← sign_dot, mul_assoc, sign_self, mul_one]

private theorem choose_phase (d : Z n) :
    ∃ β : ℂ, β ≠ 0 ∧ (β • pauli d) * (β • pauli d) = -(1:Mat n) := by
  have hs : sign d.2 d.1 = 1 ∨ sign d.2 d.1 = -1 :=
    sq_eq_one_iff.mp (by rw [sq, sign_self])
  rcases hs with h|h
  · refine ⟨Complex.I, Complex.I_ne_zero, ?_⟩
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, Complex.I_sq,
      pauli_mul, z_twice, pauli_zero, h, one_smul, neg_one_smul]
  · exact ⟨1, one_ne_zero, by rw [one_smul, pauli_mul, z_twice, pauli_zero, h, neg_one_smul]⟩

private theorem sandwich (D M : Mat n) (hD : D * D = -1)
    (b : ZMod 2) (h : M * D = pm b • (D * M)) :
    (1 + D) * M * (1 - D) = (2:ℂ) • (if b = 0 then M else D * M) := by
  rw [add_mul, one_mul, mul_sub, mul_one, add_mul, mul_assoc D M, h, mul_smul_comm,
    ← mul_assoc D D, hD, neg_one_mul, two_smul]
  rcases bit_cases b with rfl|rfl <;> simp [pm] <;> abel

theorem transvect_lifted (d : Z n) : Lifted (transvect d) := by
  obtain ⟨β,hβ,hD⟩ := choose_phase d
  let D := β • pauli d
  refine ⟨turn_symp d, 1+D, 1-D, fun w => ?_⟩
  let x := turn d w
  have h : pauli x * D = pm (symp x d) • (D * pauli x) := by
    rw [show D = β • pauli d from rfl, mul_smul_comm, pauli_comm, smul_mul_assoc, smul_comm]
  have h' := sandwich D (pauli x) hD (symp x d) h
  change ∃ c : ℂ, pauli w = c • ((1+D) * pauli x * (1-D))
  rw [h', show symp x d = symp w d from pairing_fixed _ _]
  rcases bit_cases (symp w d) with hw|hw
  · refine ⟨(2:ℂ)⁻¹, ?_⟩
    rw [ite_eq_left hw, show x = w from turn_same hw, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  · have hx : d+x = w := by rw [show x = w+d from turn_next hw, add_comm w,
      ← add_assoc, z_twice, zero_add]
    refine ⟨((2:ℂ) * (β * sign x.2 d.1))⁻¹, ?_⟩
    rw [ite_eq_right (by rw [hw]; decide : symp w d ≠ 0),
      show D = β • pauli d from rfl, smul_mul_assoc, pauli_mul, hx,
      smul_smul β, smul_smul (2:ℂ), inv_smul_smul₀ (mul_ne_zero (by norm_num) (mul_ne_zero hβ (sign_ne _ _)))]

end StabilizerRank.BFG
