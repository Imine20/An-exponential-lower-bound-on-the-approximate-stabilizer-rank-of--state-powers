module

public import StabilizerRank.PauliBase

@[expose] public section

/-! # The Clifford producing the uniform superposition -/

noncomputable section
namespace StabilizerRank.Pauli
variable {n : ℕ}

def hadFn (v : State n) : State n :=
  WithLp.toLp 2 fun x => scale n * ∑ e, walsh x e * v e

def hadIso (n : ℕ) : State n →ₗᵢ[ℂ] State n where
  toLinearMap := {
    toFun := hadFn
    map_add' := by
      intro u v
      apply PiLp.ext
      intro x
      simp [hadFn, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c v
      apply PiLp.ext
      intro x
      simp only [hadFn, PiLp.toLp_apply, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
      simp_rw [mul_left_comm (walsh x _) c]
      rw [← Finset.mul_sum, mul_left_comm c]
  }
  norm_map' v := by
    change ‖hadFn v‖ = ‖v‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [EuclideanSpace.norm_sq_eq, hadFn, norm_mul, mul_pow, norm_scale_sq]
    rw [← Finset.mul_sum, walsh_parseval, inv_mul_cancel_left₀]
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

def had (n : ℕ) : Unitary n := (hadIso n).toLinearIsometryEquiv rfl

theorem had_apply (v : State n) (x : Bits n) :
    had n v x = scale n * ∑ e, walsh x e * v e := rfl

private def shift (a : Bits n) : Equiv.Perm (Bits n) where
  toFun := flipWord a
  invFun := flipWord a
  left_inv := by intro b; funext i; simp [flipWord]
  right_inv := by intro b; funext i; simp [flipWord]

private theorem walsh_flip_right (x a e : Bits n) :
    walsh x (flipWord a e) = walsh x e * walsh x a := by
  rw [walsh_comm x, walsh_flipWord, walsh_comm e, walsh_comm a]

theorem had_op (a b : Bits n) (c : ℂ) (v : State n) :
    had n (op a b c v) = op b a (c * walsh a b) (had n v) := by
  apply PiLp.ext
  intro x
  simp only [had_apply, op_apply]
  rw [← Equiv.sum_comp (shift a)
    (fun e => walsh x e * (c * walsh e b * v (flipWord a e)))]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have h : flipWord a (shift a e) = e := (shift a).left_inv e
  rw [h, show shift a e = flipWord a e by rfl, walsh_flip_right,
    walsh_flipWord, walsh_flipWord, walsh_comm b e]
  ring

private theorem phase_four (a b : Bits n) (c : ℂ) (hc : c ^ 4 = 1) :
    (c * walsh a b) ^ 4 = 1 := by
  rw [mul_pow, hc, show 4 = 2 * 2 by rfl, pow_mul, sq (walsh a b), walsh_mul_self]
  norm_num

theorem had_clifford (n : ℕ) : IsClifford (had n) := by
  constructor
  · intro a b c hc
    exact ⟨b, a, c * walsh a b, phase_four a b c hc, had_op a b c⟩
  · intro a b c hc
    refine ⟨b, a, c * walsh a b, phase_four a b c hc, ?_⟩
    intro v
    apply (had n).injective
    rw [LinearIsometryEquiv.apply_symm_apply, had_op,
      LinearIsometryEquiv.apply_symm_apply, mul_assoc, walsh_comm b a, walsh_mul_self, mul_one]

theorem had_zero (n : ℕ) : had n (theta n) = scale n • flat n := by
  apply PiLp.ext
  intro x
  simp [had_apply, theta_apply]

theorem flat_term (n : ℕ) : Term (flat n) := by
  refine ⟨(scale n)⁻¹, had n, had_clifford n, ?_⟩
  rw [had_zero, inv_smul_smul₀ (scale_ne_zero n)]

end StabilizerRank.Pauli
