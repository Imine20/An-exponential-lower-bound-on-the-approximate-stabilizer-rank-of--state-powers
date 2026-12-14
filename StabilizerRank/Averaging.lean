module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Amplification by finite orbit averaging

This is a deterministic proof of the sampling step in the Clifford averaging lemma (`lem:amplify`). For each
partial sum we select an image whose centered part has nonpositive real inner
product with the accumulated error. No measure or independence is needed.
-/

open scoped InnerProductSpace

namespace StabilizerRank

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A zero-sum family has a member making a nonpositive real inner product
with any prescribed test vector. -/
theorem exists_nonpos_cross (z : ι → E) (hz : ∑ i, z i = 0) (x : E) :
    ∃ i, RCLike.re ⟪x, z i⟫_ℂ ≤ 0 := by
  by_contra h
  have hpos : 0 < ∑ i, RCLike.re ⟪x, z i⟫_ℂ :=
    Finset.sum_pos (fun i _ => lt_of_not_ge (fun hi => h ⟨i, hi⟩)) Finset.univ_nonempty
  simp only [RCLike.re_to_complex, ← Complex.re_sum, ← inner_sum, hz, inner_zero_right,
    Complex.zero_re] at hpos
  exact (lt_irrefl (0 : ℝ)) hpos

/-- The rank and squared error of a sum of K suitably chosen images both
grow at most linearly in K. -/
theorem averaging_sum (r : E → ℕ) (θ v : E) (w : ι → E)
    (hsum : ∑ i, (w i - θ) = 0)
    (hw : ∀ i, ⟪θ, w i⟫_ℂ = 1) (hnorm : ∀ i, ‖w i - θ‖ = ‖v - θ‖)
    (hr : ∀ i, r (w i) ≤ r v) (hzero : r 0 = 0)
    (hadd : ∀ x y, r (x + y) ≤ r x + r y) (K : ℕ) :
    ∃ x : E, ⟪θ, x⟫_ℂ = K ∧ ‖x - (K : ℂ) • θ‖ ^ 2 ≤ (K : ℝ) * ‖v - θ‖ ^ 2 ∧
        r x ≤ K * r v := by
  induction K with
  | zero => exact ⟨0, by simp [hzero]⟩
  | succ K ih =>
    obtain ⟨x, hx, he, hxr⟩ := ih
    obtain ⟨i, hi⟩ := exists_nonpos_cross (fun j => w j - θ) hsum (x - (K : ℂ) • θ)
    refine ⟨x + w i, ?_, ?_, ?_⟩
    · rw [inner_add_right, hx, hw, Nat.cast_succ]
    · rw [Nat.cast_succ, add_smul, one_smul, add_sub_add_comm, norm_add_sq (𝕜 := ℂ),
        hnorm, Nat.cast_succ, add_mul, one_mul]
      linarith only [hi, he]
    · rw [Nat.succ_mul]
      exact (hadd x (w i)).trans (Nat.add_le_add hxr (hr i))

/-- A constant-error approximant with rank at most 101 times the original
rank divided by squared fidelity, when the ideal coefficient is one. -/
theorem averaging (r : E → ℕ) (θ v : E) (w : ι → E)
    (hθ : ‖θ‖ = 1) (hv : ⟪θ, v⟫_ℂ = 1) (hsum : ∑ i, (w i - θ) = 0)
    (hw : ∀ i, ⟪θ, w i⟫_ℂ = 1) (hnorm : ∀ i, ‖w i - θ‖ = ‖v - θ‖)
    (hr : ∀ i, r (w i) ≤ r v) (hzero : r 0 = 0)
    (hadd : ∀ x y, r (x + y) ≤ r x + r y) (hsmul : ∀ (c : ℂ) x, r (c • x) ≤ r x) :
    ∃ ψ : E, ⟪θ, ψ⟫_ℂ = 1 ∧ ‖ψ - θ‖ ^ 2 ≤ (1 : ℝ) / 100 ∧
        (r ψ : ℝ) ≤ 101 * (r v : ℝ) * ‖v‖ ^ 2 := by
  have hvdiff : ‖v - θ‖ ^ 2 = ‖v‖ ^ 2 - 1 := by
    rw [norm_sub_sq (𝕜 := ℂ), inner_re_symm, hv, RCLike.one_re, hθ]
    ring
  have hvone : 1 ≤ ‖v‖ ^ 2 := by linarith only [hvdiff, sq_nonneg ‖v - θ‖]
  let K : ℕ := ⌈100 * ‖v‖ ^ 2⌉₊
  have hlo : 100 * ‖v‖ ^ 2 ≤ (K : ℝ) := Nat.le_ceil _
  have hhi : (K : ℝ) < 100 * ‖v‖ ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk : (0 : ℝ) < K := by linarith only [hlo, hvone]
  have hkNat : 0 < K := by exact_mod_cast hk
  have hkC : (K : ℂ) ≠ 0 := by exact_mod_cast hkNat.ne'
  obtain ⟨x, hx, he, hxr⟩ := averaging_sum r θ v w hsum hw hnorm hr hzero hadd K
  refine ⟨(K : ℂ)⁻¹ • x, ?_, ?_, ?_⟩
  · rw [inner_smul_right, hx, inv_mul_cancel₀ hkC]
  · have hsub : (K : ℂ)⁻¹ • x - θ = (K : ℂ)⁻¹ • (x - (K : ℂ) • θ) := by
      rw [smul_sub, inv_smul_smul₀ hkC]
    rw [hsub, norm_smul, norm_inv, Complex.norm_natCast, mul_pow]
    calc
      _ ≤ (K : ℝ)⁻¹ ^ 2 * ((K : ℝ) * ((K : ℝ) / 100)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact he.trans (mul_le_mul_of_nonneg_left
          (by linarith only [hvdiff, hlo]) hk.le)
      _ = 1 / 100 := by field_simp
  · have hbound : (r ((K : ℂ)⁻¹ • x) : ℝ) ≤ (K : ℝ) * (r v : ℝ) := by
      exact_mod_cast (hsmul (K : ℂ)⁻¹ x).trans hxr
    calc
      _ ≤ (K : ℝ) * (r v : ℝ) := hbound
      _ ≤ (101 * ‖v‖ ^ 2) * (r v : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hhi, hvone]) (Nat.cast_nonneg _)
      _ = 101 * (r v : ℝ) * ‖v‖ ^ 2 := by ring

end StabilizerRank
