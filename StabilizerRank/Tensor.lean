module

public import StabilizerRank.Walsh

@[expose] public section

/-! # Tensor powers in the orthonormal error basis -/

noncomputable section
open scoped InnerProductSpace

namespace StabilizerRank

variable {m n : ℕ}

/-- Split an error word at the boundary between registers. -/
def splitBits (m n : ℕ) : Bits (m + n) ≃ Bits m × Bits n :=
  ((finSumFinEquiv (m := m) (n := n)).symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) Bool)

def tensor (x : State m) (y : State n) : State (m+n) :=
  WithLp.toLp 2 (fun b => x (splitBits m n b).1 * y (splitBits m n b).2)

theorem inner_tensor (x : State m) (y : State n) :
    ⟪theta (m+n), tensor x y⟫_ℂ = ⟪theta m, x⟫_ℂ * ⟪theta n, y⟫_ℂ := by
  simp only [inner_theta]
  rfl

theorem norm_tensor_sq (x : State m) (y : State n) :
    ‖tensor x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type' (fun u v => ‖x u‖ ^ 2 * ‖y v‖ ^ 2)]
  apply Fintype.sum_equiv (splitBits m n)
  intro b
  simp [tensor, mul_pow]

@[simp] theorem tensor_zero_left (y : State n) : tensor (0 : State m) y = 0 := by
  ext; simp [tensor]

@[simp] theorem tensor_zero_right (x : State m) : tensor x (0 : State n) = 0 := by
  ext; simp [tensor]

theorem tensor_smul_left (a : ℂ) (x : State m) (y : State n) :
    tensor (a • x) y = a • tensor x y := by
  ext; simp [tensor, mul_assoc]

theorem tensor_smul_right (a : ℂ) (x : State m) (y : State n) :
    tensor x (a • y) = a • tensor x y := by
  ext; simp [tensor, mul_left_comm]

theorem tensor_add_left (x x' : State m) (y : State n) :
    tensor (x+x') y = tensor x y + tensor x' y := by
  ext; simp [tensor, add_mul]

theorem tensor_add_right (x : State m) (y y' : State n) :
    tensor x (y+y') = tensor x y + tensor x y' := by
  ext; simp [tensor, mul_add]

def copies (v : State n) : (t : ℕ) → State (n*t)
  | 0 => theta 0
  | t+1 => tensor (copies v t) v

theorem inner_copies (v : State n) (t : ℕ) :
    ⟪theta (n*t), copies v t⟫_ℂ = ⟪theta n, v⟫_ℂ ^ t := by
  induction t with
  | zero =>
    change ⟪theta 0, theta 0⟫_ℂ = _
    simp [inner_theta]
  | succ t ih =>
    change ⟪theta (n*t+n), tensor (copies v t) v⟫_ℂ = _
    rw [inner_tensor, ih, pow_succ]

theorem norm_copies_sq (v : State n) (t : ℕ) :
    ‖copies v t‖ ^ 2 = (‖v‖ ^ 2) ^ t := by
  induction t with
  | zero =>
    change ‖theta 0‖ ^ 2 = _
    simp
  | succ t ih =>
    change ‖tensor (copies v t) v‖ ^ 2 = _
    rw [norm_tensor_sq, ih, pow_succ _ t]

end StabilizerRank
