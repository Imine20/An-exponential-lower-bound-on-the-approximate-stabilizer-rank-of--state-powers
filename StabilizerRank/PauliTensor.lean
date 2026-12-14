module

public import StabilizerRank.PauliBase

@[expose] public section

/-!
# Closure of the Clifford orbit under tensor product

To act on a subsystem, slice amplitudes by the complementary register.
The norm identity for the slices gives a unitary on the full space.
An intertwining identity proved on product vectors extends to arbitrary
entangled inputs because every computational basis vector is a product.
-/

noncomputable section

namespace StabilizerRank.Pauli

variable {m n k : ℕ}

def slice (e : Bits k ≃ Bits m × Bits n) (w : State k) (b : Bits n) : State m :=
  WithLp.toLp 2 fun a => w (e.symm (a, b))

theorem norm_sq_slice (e : Bits k ≃ Bits m × Bits n) (w : State k) :
    (∑ b, ‖slice e w b‖ ^ 2) = ‖w‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, slice]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type' (fun a b => ‖w (e.symm (a,b))‖ ^ 2)]
  exact e.symm.sum_comp (fun a => ‖w a‖ ^ 2)

def liftFn (e : Bits k ≃ Bits m × Bits n) (U : Unitary m) (w : State k) :
    State k :=
  WithLp.toLp 2 fun x => U (slice e w (e x).2) (e x).1

theorem slice_lift (e : Bits k ≃ Bits m × Bits n) (U : Unitary m)
    (w : State k) (b : Bits n) : slice e (liftFn e U w) b = U (slice e w b) := by
  apply PiLp.ext
  intro a
  simp [slice, liftFn]

def liftIso (e : Bits k ≃ Bits m × Bits n) (U : Unitary m) : State k →ₗᵢ[ℂ] State k where
  toLinearMap := {
    toFun := liftFn e U
    map_add' := by
      intro w v
      have add (b : Bits n) : slice e (w + v) b = slice e w b + slice e v b := by
        apply PiLp.ext
        intro a
        rfl
      apply PiLp.ext
      intro x
      simp [liftFn, add]
    map_smul' := by
      intro c w
      have smul (b : Bits n) : slice e (c • w) b = c • slice e w b := by
        apply PiLp.ext
        intro a
        rfl
      apply PiLp.ext
      intro x
      simp [liftFn, smul]
  }
  norm_map' w := by
    change ‖liftFn e U w‖ = ‖w‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← norm_sq_slice e, ← norm_sq_slice e w]
    simp_rw [slice_lift, U.norm_map]

def liftU (e : Bits k ≃ Bits m × Bits n) (U : Unitary m) : Unitary k :=
  (liftIso e U).toLinearIsometryEquiv rfl

private theorem lift_left (U : Unitary m) (x : State m) (y : State n) :
    liftU (splitBits m n) U (tensor x y) = tensor (U x) y := by
  have col (b : Bits n) : slice (splitBits m n) (tensor x y) b = y b • x := by
    apply PiLp.ext
    intro a
    simp [slice, tensor, mul_comm]
  change liftFn (splitBits m n) U (tensor x y) = _
  apply PiLp.ext
  intro z
  simp only [liftFn, PiLp.toLp_apply, col, map_smul, PiLp.smul_apply, smul_eq_mul]
  exact mul_comm _ _

private theorem lift_right (V : Unitary n) (x : State m) (y : State n) :
    liftU ((splitBits m n).trans (Equiv.prodComm _ _)) V (tensor x y) = tensor x (V y) := by
  let e := (splitBits m n).trans (Equiv.prodComm _ _)
  have col (a : Bits m) : slice e (tensor x y) a = x a • y := by
    apply PiLp.ext
    intro b
    simp [slice, tensor, e]
  change liftFn e V (tensor x y) = _
  apply PiLp.ext
  intro z
  simp only [liftFn, PiLp.toLp_apply, col, map_smul, PiLp.smul_apply, smul_eq_mul]
  rfl

def parallel (U : Unitary m) (V : Unitary n) : Unitary (m+n) :=
  (liftU (splitBits m n) U).trans (liftU ((splitBits m n).trans (Equiv.prodComm _ _)) V)

theorem parallel_tensor (U : Unitary m) (V : Unitary n) (x : State m) (y : State n) :
    parallel U V (tensor x y) = tensor (U x) (V y) := by
  rw [parallel, LinearIsometryEquiv.trans_apply, lift_left, lift_right]

theorem parallel_symm_tensor (U : Unitary m) (V : Unitary n) (x : State m) (y : State n) :
    (parallel U V).symm (tensor x y) = tensor (U.symm x) (V.symm y) := by
  apply (parallel U V).injective
  rw [LinearIsometryEquiv.apply_symm_apply, parallel_tensor,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

private theorem single_tensor (a : Bits (m+n)) :
    EuclideanSpace.single a (1 : ℂ) =
      tensor (EuclideanSpace.single (splitBits m n a).1 1)
        (EuclideanSpace.single (splitBits m n a).2 1) := by
  apply PiLp.ext
  intro x
  simp only [tensor, PiLp.toLp_apply, EuclideanSpace.single, PiLp.single_apply]
  by_cases h : x = a
  · subst x
    simp
  · have hx : splitBits m n x ≠ splitBits m n a := fun e => h ((splitBits m n).injective e)
    by_cases h₁ : (splitBits m n x).1 = (splitBits m n a).1
    · have h₂ : (splitBits m n x).2 ≠ (splitBits m n a).2 := fun e => hx (Prod.ext h₁ e)
      simp [h, h₂]
    · simp [h, h₁]

theorem tensor_theta (m n : ℕ) : tensor (theta m) (theta n) = theta (m+n) :=
  (single_tensor (m := m) (n := n) (zeroWord (m+n))).symm

private theorem decompose (w : State k) :
    w = ∑ a : Bits k, w a • EuclideanSpace.single a (1 : ℂ) := by
  apply PiLp.ext
  intro z
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp [EuclideanSpace.single, PiLp.single_apply]

theorem op_tensor (a b : Bits (m+n)) (c d : ℂ) (x : State m) (y : State n) :
    op a b (c * d) (tensor x y) =
      tensor (op (splitBits m n a).1 (splitBits m n b).1 c x)
        (op (splitBits m n a).2 (splitBits m n b).2 d y) := by
  apply PiLp.ext
  intro z
  simp only [op_apply, tensor, PiLp.toLp_apply, walsh_split z b]
  rw [mul_mul_mul_comm c d, mul_mul_mul_comm (c * _) (d * _)]
  rfl

private theorem preserves_tensor {U : Unitary m} {V : Unitary n} {T : Unitary (m+n)}
    (hU : Preserves U) (hV : Preserves V)
    (hT : ∀ x y, T (tensor x y) = tensor (U x) (V y)) : Preserves T := by
  intro a b c hc
  let e := splitBits m n
  obtain ⟨a₁, b₁, c₁, hc₁, hu⟩ := hU (e a).1 (e b).1 c hc
  obtain ⟨a₂, b₂, c₂, hc₂, hv⟩ := hV (e a).2 (e b).2 1 (one_pow 4)
  let a' := e.symm (a₁, a₂)
  let b' := e.symm (b₁, b₂)
  refine ⟨a', b', c₁ * c₂, by rw [mul_pow, hc₁, hc₂, one_mul], ?_⟩
  have aux (x : State m) (y : State n) :
      T (op a b c (tensor x y)) = op a' b' (c₁ * c₂) (T (tensor x y)) := by
    rw [← mul_one c, op_tensor, hT, hT, op_tensor]
    dsimp only [e] at hu hv
    rw [hu, hv]
    simp [a', b', e]
  intro v
  rw [decompose v]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro z _
  rw [single_tensor (m := m) (n := n) z, aux]

theorem IsClifford.parallel {U : Unitary m} {V : Unitary n}
    (hU : IsClifford U) (hV : IsClifford V) : IsClifford (Pauli.parallel U V) :=
  ⟨preserves_tensor hU.1 hV.1 (parallel_tensor U V),
    preserves_tensor hU.2 hV.2 (parallel_symm_tensor U V)⟩

theorem Term.parallel {x : State m} {y : State n} (hx : Term x) (hy : Term y) :
    Term (tensor x y) := by
  obtain ⟨c, U, hU, rfl⟩ := hx
  obtain ⟨d, V, hV, rfl⟩ := hy
  refine ⟨c * d, Pauli.parallel U V, hU.parallel hV, ?_⟩
  rw [tensor_smul_left, tensor_smul_right, mul_smul, ← tensor_theta m n, parallel_tensor]

end StabilizerRank.Pauli
