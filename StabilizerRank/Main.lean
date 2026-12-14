module

public import StabilizerRank.BasisTensor
public import StabilizerRank.Transfer

@[expose] public section

/-! Target and fidelity in the computational basis. -/
noncomputable section
open scoped InnerProductSpace
namespace StabilizerRank

variable {n : ℕ}

@[simp] theorem comp_inv_target (n : ℕ) :
    (compEquiv n).symm (tState n) = theta n := by
  rw [← toComp_theta]
  exact (compEquiv n).symm_apply_apply _

theorem norm_tState (n : ℕ) : ‖tState n‖ = 1 := by
  rw [← toComp_theta, norm_toComp, norm_theta]

theorem comp_fidelity (v : State n) :
    fidelity ((compEquiv n).symm v) = ‖⟪tState n, v⟫_ℂ‖ ^ 2 / ‖v‖ ^ 2 := by
  unfold fidelity
  rw [← (compEquiv n).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.norm_map, compEquiv_apply, toComp_theta]

end StabilizerRank
