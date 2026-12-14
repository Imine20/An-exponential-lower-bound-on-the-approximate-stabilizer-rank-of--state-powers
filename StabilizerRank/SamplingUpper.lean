module

public import StabilizerRank.Main
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-! The positive-error upper bound and the two averaging steps.
The rescaled all-plus vector has the required variance. -/
noncomputable section
open scoped InnerProductSpace ComplexConjugate Real
namespace StabilizerRank
namespace Dictionary
variable (D : Dictionary) {n : ℕ}

theorem orbit_mean (v : State n) (hv : ⟪theta n, v⟫_ℂ = 1) {K : ℕ} (hk : 0 < K) :
    ∃ ψ : State n, ⟪theta n, ψ⟫_ℂ = 1 ∧
      ‖theta n - ψ‖ ^ 2 ≤ (‖v‖ ^ 2 - 1) / (K:ℝ) ∧ D.rank ψ ≤ K * D.rank v := by
  obtain ⟨x, hx, he, hr⟩ := averaging_sum D.rank (theta n) v (fun b => W b v)
    (sum_W_sub_theta v hv) (fun b => (inner_theta_W b v).trans hv)
    (fun b => norm_W_sub_theta b v) (fun b => D.rank_W b v) D.rank_zero D.rank_add K
  have hkc : (K : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hkr : (0:ℝ) < K := Nat.cast_pos.mpr hk
  refine ⟨(K:ℂ)⁻¹ • x, ?_, ?_, (D.rank_smul _ _).trans hr⟩
  · rw [inner_smul_right, hx, inv_mul_cancel₀ hkc]
  · have hd : ‖v - theta n‖ ^ 2 = ‖v‖ ^ 2 - 1 := by
      rw [norm_sub_sq (𝕜 := ℂ), inner_re_symm, hv, RCLike.one_re, norm_theta]
      ring
    have hsub : (K : ℂ)⁻¹ • x - theta n = (K : ℂ)⁻¹ • (x - (K : ℂ) • theta n) := by
      rw [smul_sub, inv_smul_smul₀ hkc]
    rw [norm_sub_rev, hsub, norm_smul, norm_inv, Complex.norm_natCast, mul_pow]
    exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (by rw [hd]; field_simp)

theorem amplify_fidelity (v : State n) (hf : 0 < fidelity v) :
    ∃ ψ : State n, ⟪theta n, ψ⟫_ℂ = 1 ∧ ‖ψ - theta n‖ ^ 2 ≤ (1:ℝ)/100 ∧
      (D.rank ψ : ℝ) ≤ 101 * D.rank v / fidelity v := by
  let a := ⟪theta n,v⟫_ℂ
  have ha : a ≠ 0 := by
    intro hz
    change 0 < ‖a‖ ^ 2 / ‖v‖ ^ 2 at hf
    simp [hz] at hf
  have h : ⟪theta n, a⁻¹ • v⟫_ℂ = 1 := by
    rw [inner_smul_right]; exact inv_mul_cancel₀ ha
  obtain ⟨ψ, hψ, he, hr⟩ := D.amplify _ h
  refine ⟨ψ, hψ, he, hr.trans ?_⟩
  have hnorm : ‖a⁻¹ • v‖ ^ 2 = (fidelity v)⁻¹ := by
    rw [norm_smul, norm_inv, mul_pow, inv_pow, fidelity, inv_div, div_eq_inv_mul]
  rw [hnorm, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (D.rank_smul _ _)) (by norm_num))
    (by positivity)

end Dictionary

def plusCoord (n : ℕ) := (compEquiv n).symm (flat n)

theorem flat_card (n : ℕ) : (Fintype.card (Bits n) : ℝ) = (2:ℝ)^n := by
  simp [Bits]

theorem norm_plusCoord_sq (n : ℕ) : ‖plusCoord n‖ ^ 2 = (2:ℝ)^n := by
  rw [plusCoord, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
  simp

theorem phase_sum (n : ℕ) : (∑ x : Bits n, phase x) = (ω+1)^n := by
  rw [show (∑ x : Bits n, phase x) =
    ∏ _i : Fin n, ∑ t : Bool, if t then ω else 1 from
    (Fintype.prod_sum (κ := fun _ => Bool) (fun _ : Fin n => fun t => if t then ω else 1)).symm]
  simp

theorem norm_omega_add_one : ‖ω+1‖^2 = 2 + Real.sqrt 2 := by
  rw [norm_add_sq (𝕜 := ℂ), norm_ω, norm_one, inner_re_symm, RCLike.inner_apply]
  simp [ω, Complex.div_re, Complex.normSq_ofReal]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  field_simp
  nlinarith

theorem overlap_plus (n : ℕ) : ‖⟪theta n, plusCoord n⟫_ℂ‖ ^ 2 =
    (2:ℝ)^n * (Real.cos (π/8) ^ 2)^n := by
  have hs : ⟪theta n, plusCoord n⟫_ℂ = conj (scale n * (ω+1)^n) := by
    rw [inner_theta, plusCoord, compEquiv_symm_apply, ← phase_sum, Finset.mul_sum, map_sum]
    simp
  rw [hs, RCLike.norm_conj, norm_mul, mul_pow, norm_scale_sq, flat_card, norm_pow,
      pow_right_comm, norm_omega_add_one, Real.cos_pi_div_eight, div_pow,
      Real.sq_sqrt (by positivity), ← inv_pow, ← mul_pow, ← mul_pow]
  congr 1
  ring

theorem sampling_upper (D : Dictionary) {n : ℕ} (hn : 0 < n)
    (hplus : D.rank (plusCoord n) ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    D.approxRank (theta n) ε hε.le ≤
      ⌈(((Real.cos (π/8) ^ 2)^n)⁻¹ - 1) / ε ^ 2⌉₊ := by
  let a := ⟪theta n, plusCoord n⟫_ℂ
  let f := (Real.cos (π/8) ^ 2)^n
  have hc : Real.cos (π/8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
    rw [Real.cos_pi_div_eight, div_pow, Real.sq_sqrt (by positivity)]; ring
  have hf : 0 < f := by unfold f; rw [hc]; positivity
  have hsmall : f < 1 := by
    unfold f
    rw [hc]
    apply pow_lt_one₀ (by positivity) _ hn.ne'
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have ha : ‖a‖^2 = (2:ℝ)^n * f := overlap_plus n
  have hne : a ≠ 0 := by
    intro h
    have hs : 0 < ‖a‖ ^ 2 := ha.symm ▸ (by positivity : 0 < (2:ℝ)^n * f)
    simp [h] at hs
  have hv : ⟪theta n, a⁻¹ • plusCoord n⟫_ℂ = 1 := by
    rw [inner_smul_right]; exact inv_mul_cancel₀ hne
  have he : ‖a⁻¹ • plusCoord n‖ ^ 2 = f⁻¹ := by
    rw [norm_smul, norm_inv, mul_pow, inv_pow, norm_plusCoord_sq, ha]
    field_simp
  let K := ⌈(f⁻¹ - 1) / ε ^ 2⌉₊
  have hK : (f⁻¹ - 1) / ε ^ 2 ≤ (K:ℝ) := Nat.le_ceil _
  have hp : (0:ℝ) < K :=
    lt_of_lt_of_le (div_pos (sub_pos.mpr (one_lt_inv₀ hf |>.mpr hsmall)) (by positivity)) hK
  obtain ⟨ψ, _, hd, hr⟩ := D.orbit_mean _ hv (Nat.cast_pos.mp hp)
  refine (D.approxRank_le _ ψ hε.le ?_).trans
    (hr.trans ((Nat.mul_le_mul_left K ((D.rank_smul _ _).trans hplus)).trans_eq (mul_one _)))
  rw [he] at hd
  have hx := hd.trans ((div_le_iff₀ hp).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ (by positivity : 0 < ε ^ 2)).mp hK))
  exact (sq_le_sq₀ (norm_nonneg _) hε.le).mp hx

end StabilizerRank
