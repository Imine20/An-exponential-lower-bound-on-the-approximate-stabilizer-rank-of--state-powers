module

public import StabilizerRank.Pauli
public import StabilizerRank.Factor
public import StabilizerRank.Triangle
public import StabilizerRank.SamplingUpper

@[expose] public section

/-! Intermediate bounds using a spectral estimate and a one-term normal form.
MainTheorem proves the normal form. Code selection and the sampling upper
bound are independent of the spectral estimate. -/
noncomputable section
open scoped InnerProductSpace
open Filter
namespace StabilizerRank.Paper
open Bell Model

/-- Spectral inequalities specialized to the finite formats used here.
An implication from the general planar theory is not assumed by Lean. -/
def PlanarBounds : Prop :=
  ∀ k : ℕ, 0 < k → ∃ S : Spec k, RelayLaw S ∧
    ∀ t i R V, Triangle.Restricts R V →
      S.triangle t i V ≤ R.price (q k) (controls k)

/-- Normal form required only for a *single* Clifford-orbit term.
No hypothesis on the rank, approximation quality or fidelity of a sum. -/
def BranchNormalForm : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ G : Generator k, Full G →
    ∀ (π : Perm k) (b : Bits (N k)) (x : State (N k)), Pauli.Term (toComp x) →
      Triangle.Realizable (q k) (controls k) (branch eta (φ G) π b x)

theorem code_and_budget :
    ∀ᶠ k in atTop, 0 < k ∧ codeBeta k ≤ 1/4 ∧ budget k ≤ 1/4 ∧
      ∃ G : Generator k, Full G ∧ ∑ a ∈ Finset.univ.erase 0, (T G a)⁻¹ ≤ codeBeta k := by
  filter_upwards [eventually_budget] with k h
  exact ⟨h.1,h.2.1,h.2.2,exists_code h.1 h.2.1⟩

/-- Proposition 6.1 with the exact loss, and a uniform length cutoff. -/
theorem special (hs : PlanarBounds) (hb : BranchNormalForm) :
    ∀ᶠ k in atTop, ∀ v : State (N k), ⟪theta (N k), v⟫_ℂ = 1 →
      ‖v - theta (N k)‖ ^ 2 ≤ 1 / 100 →
      (2:ℝ) ^ ((11/39:ℝ) * controls k - Certificate.W / (2 * (1+0.56))) ≤
        (Pauli.stabilizers.rank v:ℝ) := by
  filter_upwards [code_and_budget] with k h
  obtain ⟨hk,hβ,hbudget,G,hG,hcode⟩ := h
  obtain ⟨S, hw, hm⟩ := hs k hk
  intro v hv he
  apply comparison S Pauli.stabilizers eta (φ G) (boost G) (T G) v hv he
    (fun π e => Sampling.norm_eta_le _ (e ∘ π))
    (fun π => Sampling.eta_zero (layout k)) (norm_φ G) (φ_ideal G)
    (fun a ha π e => Sampling.boost_nonneg _ _ (fraction_pos hG ha) (e ∘ π))
    (fun a ha => Real.rpow_pos_of_pos
      (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (by norm_num) (fraction_pos hG ha).le)) _)
    (heavy_nonneg k) (moments hk hG) hcode hβ hbudget _ (low_bound hw hG v)
  intro t i π b x hx
  exact Triangle.bound (hb k hk G hG π b x hx) (hm t i)

theorem near (hs : PlanarBounds) (hb : BranchNormalForm) : Pauli.stabilizers.NearBound := by
  obtain ⟨k₀, h⟩ := eventually_atTop.1 (special hs hb)
  exact ⟨k₀, Certificate.W / (2 * (1+0.56)), h⟩

variable {n : ℕ}

/-- The squared fidelity in (1.1). -/
theorem fidelity_bound (hs : PlanarBounds) (hb : BranchNormalForm)
    (hn : 0 < n) (v : State n) (hv : v ≠ 0) :
    ‖⟪tState n,v⟫_ℂ‖ ^ 2 / ‖v‖ ^ 2 ≤
      (Pauli.chi v : ℝ) * (2:ℝ) ^ (-((561 / 162500 : ℝ) * n)) :=
  Pauli.t_fidelity_of_near (near hs hb) hn v hv

/-- The version for a possibly redundant list of entangled stabilizers. -/
theorem sum_bound (hs : PlanarBounds) (hb : BranchNormalForm)
    (hn : 0 < n) {r : ℕ} (c : Fin r → ℂ) (u : Fin r → State n)
    (hu : ∀ j, Pauli.IsStabilizer (u j)) (hv : (∑ j, c j • u j) ≠ 0) :
    let v := ∑ j, c j • u j
    ‖⟪tState n,v⟫_ℂ‖ ^ 2 / ‖v‖ ^ 2 ≤
      (r : ℝ) * (2:ℝ) ^ (-((561 / 162500 : ℝ) * n)) := by
  intro v
  have hχ : Pauli.chi v ≤ r := (Pauli.chi_isLeast v).2 ⟨c,u,hu,rfl⟩
  exact (fidelity_bound hs hb hn v hv).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hχ) (by positivity))

/-- The minimum over the full closed Euclidean ball in (1.2). -/
theorem approximate_bound (hs : PlanarBounds) (hb : BranchNormalForm)
    (hn : 0 < n) (ε : ℝ) (hε : 0 ≤ ε) (hsmall : ε < 1) :
    (1 - ε ^ 2) * (2 : ℝ) ^ ((561 / 162500 : ℝ) * n) ≤
      (Pauli.chiApprox (tState n) ε hε : ℝ) :=
  Pauli.t_approx_of_near (near hs hb) hn ε hε hsmall

theorem exact_bound (hs : PlanarBounds) (hb : BranchNormalForm) (hn : 0 < n) :
    (2:ℝ) ^ ((561 / 162500 : ℝ) * n) ≤ (Pauli.chi (tState n) : ℝ) := by
  simpa using (approximate_bound hs hb hn 0 le_rfl (by norm_num)).trans
    (Nat.cast_le.mpr (Pauli.chiApprox_minimal le_rfl (by simp : ‖tState n - tState n‖ ≤ 0)))

theorem eventual_bound (hs : PlanarBounds) (hb : BranchNormalForm)
    (ε : ℝ) (hε : 0 ≤ ε) (hsmall : ε < 1) :
    ∀ᶠ n : ℕ in atTop, (2:ℝ) ^ ((0.00345:ℝ) * n) ≤
      (Pauli.chiApprox (tState n) ε hε : ℝ) := by
  have hc : 0 < 1 - ε^2 := by nlinarith
  let d := (0.00345:ℝ) - 561 / 162500
  have hd : d < 0 := by unfold d; norm_num
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one
    (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) d).le
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hd)
  filter_upwards [hl.eventually (gt_mem_nhds hc), eventually_gt_atTop 0] with n h hn
  refine le_trans ?_ (approximate_bound hs hb hn ε hε hsmall)
  have hh : ((2:ℝ)^d)^n ≤ 1 - ε^2 := le_of_lt h
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), show d * n =
    0.00345 * (n:ℝ) - 561/162500 * n by unfold d; ring,
    Real.rpow_sub (by norm_num : (0:ℝ) < 2)] at hh
  exact (div_le_iff₀ (by positivity)).mp hh

/-- The unconditional sampling upper bound of Section 8.2. -/
theorem upper_bound (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    Pauli.chiApprox (tState n) ε hε.le ≤
      ⌈(((Real.cos (Real.pi/8) ^ 2)^n)⁻¹ - 1) / ε ^ 2⌉₊ := by
  rw [Pauli.chiApprox, comp_inv_target]
  exact sampling_upper Pauli.stabilizers hn (Pauli.chi_flat n) hε

end StabilizerRank.Paper
