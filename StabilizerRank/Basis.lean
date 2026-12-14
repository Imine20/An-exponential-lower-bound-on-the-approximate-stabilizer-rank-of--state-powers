module

public import StabilizerRank.Spanning
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# From error coordinates to computational amplitudes

The change of basis is the normalized Walsh transform followed by
a product of single-qubit diagonal phases. Its e-th column is Z^e θₙ.
-/

noncomputable section
open scoped ComplexConjugate InnerProductSpace

namespace StabilizerRank

def ω : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)

def scale (n : ℕ) : ℂ := (Real.sqrt (Fintype.card (Bits n) : ℝ) : ℂ)⁻¹

variable {n : ℕ}

def phase (x : Bits n) : ℂ := ∏ i, if x i then ω else 1

/-- Computational amplitudes of the tensor power of (1, ω)/√2. -/
def tState (n : ℕ) : State n :=
  WithLp.toLp 2 fun x => scale n * phase x

def toComp (v : State n) : State n :=
  WithLp.toLp 2 fun x => scale n * phase x * ∑ e, walsh x e * v e

theorem toComp_apply (v : State n) (x : Bits n) :
    toComp v x = scale n * phase x * ∑ e, walsh x e * v e := rfl

theorem tState_apply (x : Bits n) : tState n x = scale n * phase x := rfl

theorem toComp_add (u v : State n) : toComp (u + v) = toComp u + toComp v := by
  apply PiLp.ext
  intro x
  simp only [toComp_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

theorem toComp_smul (c : ℂ) (v : State n) : toComp (c • v) = c • toComp v := by
  apply PiLp.ext
  intro x
  simp only [toComp_apply, PiLp.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (walsh x _) c]
  rw [← Finset.mul_sum, mul_left_comm c]

@[simp] theorem norm_ω : ‖ω‖ = 1 := by
  have hi : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    simpa [one_add_one_eq_two] using Complex.norm_add_mul_I 1 1
  rw [ω, norm_div, hi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_self (Real.sqrt_ne_zero'.mpr (by norm_num))

@[simp] theorem norm_phase (x : Bits n) : ‖phase x‖ = 1 := by
  rw [phase, norm_prod]
  apply Finset.prod_eq_one
  intro i _
  split <;> simp

theorem scale_ne_zero (n : ℕ) : scale n ≠ 0 := by
  have h : (0 : ℝ) < Fintype.card (Bits n) := Nat.cast_pos.mpr Fintype.card_pos
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h).ne')

theorem norm_scale_sq (n : ℕ) :
    ‖scale n‖ ^ 2 = (Fintype.card (Bits n) : ℝ)⁻¹ := by
  rw [scale, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg _)]

theorem walsh_comm (x e : Bits n) : walsh x e = walsh e x := by
  simp only [walsh, and_comm]

theorem walsh_parseval (v : State n) :
    ∑ x : Bits n, ‖∑ e, walsh x e * v e‖ ^ 2 =
      (Fintype.card (Bits n) : ℝ) * ∑ e, ‖v e‖ ^ 2 := by
  have cross (p q : Bits n) :
      (∑ x, ⟪walsh x p • v p, walsh x q • v q⟫_ℂ) =
      (if p = q then (Fintype.card (Bits n) : ℂ) else 0) * ⟪v p, v q⟫_ℂ := by
    simp_rw [inner_smul_left, inner_smul_right, conj_walsh, ← mul_assoc]
    rw [← Finset.sum_mul]
    by_cases h : p = q
    · subst q
      simp [walsh_mul_self]
    · rw [ite_eq_right h, walsh_orthogonal h]
  have norm_sq (x : ℂ) : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm
  change ∑ x : Bits n, ‖∑ e, walsh x e • v e‖ ^ 2 = _
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, norm_sq,
    Finset.mul_sum, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  simp_rw [cross]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

@[simp] theorem norm_toComp (v : State n) : ‖toComp v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [EuclideanSpace.norm_sq_eq, toComp_apply, norm_mul, norm_phase, mul_one, mul_pow,
    norm_scale_sq]
  rw [← Finset.mul_sum, walsh_parseval, inv_mul_cancel_left₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

@[simp] theorem toComp_theta (n : ℕ) : toComp (theta n) = tState n := by
  apply PiLp.ext
  intro x
  simp [toComp_apply, tState_apply, theta_apply]

theorem toComp_flat (n : ℕ) : toComp (flat n) = (scale n)⁻¹ • theta n := by
  apply PiLp.ext
  intro x
  simp only [toComp_apply, PiLp.smul_apply, smul_eq_mul, theta_apply, flat_apply, mul_one]
  by_cases h : x = zeroWord n
  · subst x
    have hs : ((Real.sqrt (Fintype.card (Bits n) : ℝ) : ℂ)) ^ 2 =
        (Fintype.card (Bits n) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    have hu : (Real.sqrt (Fintype.card (Bits n) : ℝ) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    have hp : phase (zeroWord n) = 1 := by simp [phase, zeroWord]
    simp_rw [walsh_comm (zeroWord n), walsh_zeroWord]
    simp only [hp, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ite_true, scale, inv_inv]
    rw [← hs, sq, inv_mul_cancel_left₀ hu]
  · simp_rw [walsh_comm x]
    simp [h, sum_walsh_eq_zero h]

def compIsometry (n : ℕ) : State n →ₗᵢ[ℂ] State n where
  toLinearMap := { toFun := toComp, map_add' := toComp_add, map_smul' := toComp_smul }
  norm_map' := norm_toComp

def compEquiv (n : ℕ) : State n ≃ₗᵢ[ℂ] State n :=
  (compIsometry n).toLinearIsometryEquiv rfl

@[simp] theorem compEquiv_apply (v : State n) : compEquiv n v = toComp v := rfl

theorem toComp_single (e x : Bits n) :
    toComp (EuclideanSpace.single e 1) x = scale n * phase x * walsh x e := by
  simp [toComp_apply, EuclideanSpace.single, PiLp.single_apply]

/-- Inverse computational transform, with the conjugate phase at each input. -/
theorem compEquiv_symm_apply (v : State n) (e : Bits n) :
    (compEquiv n).symm v e =
      ∑ x : Bits n, v x * conj (scale n * phase x * walsh x e) := by
  let u : State n := EuclideanSpace.single e 1
  have h : ⟪u, (compEquiv n).symm v⟫_ℂ = (compEquiv n).symm v e := by
    simp [u, EuclideanSpace.inner_single_left]
  rw [← h, ← (compEquiv n).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    compEquiv_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [RCLike.inner_apply]
  simp [u, toComp_single]

def flipWord (b x : Bits n) : Bits n := fun i => xor (x i) (b i)

/-- In computational amplitudes J exchanges the two entries and multiplies
them by ω⁻¹ and ω respectively. The ratio cancels every untouched factor. -/
def jGate (b : Bits n) (v : State n) : State n :=
  WithLp.toLp 2 fun x => phase x / phase (flipWord b x) * v (flipWord b x)

theorem walsh_flipWord (b x e : Bits n) :
    walsh (flipWord b x) e = walsh x e * walsh b e := by
  simp only [walsh, flipWord, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have bit (r s t : Bool) :
      (if xor r s = true ∧ t = true then (-1 : ℂ) else 1) =
        (if r = true ∧ t = true then (-1 : ℂ) else 1) *
        (if s = true ∧ t = true then (-1 : ℂ) else 1) := by
    cases r <;> cases s <;> cases t <;> simp
  exact bit (x i) (b i) (e i)

theorem phase_ne_zero (x : Bits n) : phase x ≠ 0 := by
  intro h
  have h' := norm_phase x
  simp [h] at h'

theorem toComp_W (b : Bits n) (v : State n) : toComp (W b v) = jGate b (toComp v) := by
  apply PiLp.ext
  intro x
  have cancel : phase x / phase (flipWord b x) * (scale n * phase (flipWord b x)) =
      scale n * phase x := by
    rw [mul_left_comm, div_mul_cancel₀ _ (phase_ne_zero _)]
  change toComp (W b v) x = phase x / phase (flipWord b x) * toComp v (flipWord b x)
  simp only [toComp_apply, W_apply, walsh_flipWord, ← mul_assoc, cancel]

end StabilizerRank
