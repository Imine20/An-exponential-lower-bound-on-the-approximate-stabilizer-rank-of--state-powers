module

public import StabilizerRank.BellBasis

@[expose] public section

/-! Frobenius products of Bell-diagonal expansions in the four local bases. -/
noncomputable section
namespace StabilizerRank.Triangle
open Finset
open scoped ComplexConjugate InnerProductSpace

variable {L : ℕ}

abbrev Coordinates (L : ℕ) := (Data L × Data L) × (Data L × Data L)

def projector (ξ : Label L) (z : Coordinates L) : ℂ :=
  bellAmplitude ξ z.1.1 z.1.2 * conj (bellAmplitude ξ z.2.1 z.2.2)

theorem projector_orthogonal (ξ ζ : Label L) :
    (∑ z, projector ξ z * conj (projector ζ z)) = if ξ = ζ then 1 else 0 := by
  let f := fun z : Data L × Data L => bellAmplitude ξ z.1 z.2 * conj (bellAmplitude ζ z.1 z.2)
  have h : ∑ z, f z = if ξ = ζ then 1 else 0 := bell_orthogonal ξ ζ
  calc
    _ = ∑ z : Coordinates L, f z.1 * f z.2 := by
      apply sum_congr rfl
      intro z _
      simp only [projector, f, map_mul, conj_bellAmplitude]
      ring
    _ = (∑ z, f z) * (∑ z, f z) := by
      rw [Fintype.sum_prod_type]
      simp_rw [← mul_sum, ← sum_mul]
    _ = _ := by rw [h]; split <;> simp

theorem diagonal_inner (v w : Label L → ℂ) :
    (∑ z, (∑ ξ, v ξ * projector ξ z) * conj (∑ ζ, w ζ * projector ζ z)) =
      ∑ ξ, v ξ * conj (w ξ) := by
  simp only [map_sum, map_mul, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro ξ _
  rw [sum_comm]
  calc
    _ = ∑ ζ, v ξ * conj (w ζ) * (∑ z, projector ξ z * conj (projector ζ z)) := by
      apply sum_congr rfl
      intro ζ _
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      ring
    _ = _ := by simp [projector_orthogonal, mul_ite]

variable {A : Type} [AddCommGroup A] [Fintype A]

/-- Both the control difference and the Bell transform preserve the
Frobenius inner product. -/
theorem entry_inner (M N : Bell.Output A (Label L)) :
    (∑ i : A, ∑ j : A, ∑ z : Coordinates L,
       entry N (i,z.1.1) z.1.2 (j,z.2.1) z.2.2 *
         conj (entry M (i,z.1.1) z.1.2 (j,z.2.1) z.2.2)) = ⟪M,N⟫_ℂ := by
  rw [PiLp.inner_apply]
  conv_rhs =>
    simp only [PiLp.inner_apply, Fintype.sum_prod_type, RCLike.inner_apply]
    rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (Equiv.addLeft i)]
  apply sum_congr rfl
  intro k _
  have hi : Equiv.addLeft i k = i + k := rfl
  simpa only [entry, projector, mul_assoc, hi, add_sub_cancel_left]
    using diagonal_inner (fun ξ => N k (i,ξ)) (fun ξ => M k (i,ξ))

theorem entry_norm_sq (M : Bell.Output A (Label L)) :
    (∑ i : A, ∑ j : A, ∑ z : Coordinates L,
      ‖entry M (i,z.1.1) z.1.2 (j,z.2.1) z.2.2‖ ^ 2) = ‖M‖ ^ 2 := by
  apply Complex.ofReal_injective
  have h (x : ℂ) : ((‖x‖ ^ 2 : ℝ) : ℂ) = x * conj x := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) x).symm
  simp only [Complex.ofReal_sum, h, entry_inner, Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K (𝕜:=ℂ) M

end StabilizerRank.Triangle
