module

public import StabilizerRank.Conditional
public import StabilizerRank.ATGInput

@[expose] public section

/-!
# Unconditional approximate stabilizer rank of T-state powers

All statements below include the construction of the planar input.
The two main estimates use computational coordinates and the literal
minimum over linear combinations of Clifford orbit states.
-/
noncomputable section
open scoped InnerProductSpace
namespace StabilizerRank
open Filter

theorem special_lengths :
    ∀ᶠ k in atTop, ∀ v : State (Model.N k), ⟪theta (Model.N k), v⟫_ℂ = 1 →
      ‖v - theta (Model.N k)‖ ^ 2 ≤ 1 / 100 →
      (2:ℝ) ^ ((11/39:ℝ) * controls k - Certificate.W / (2 * (1+0.56))) ≤
        (Pauli.stabilizers.rank v:ℝ) :=
  Conditional.special_lengths Planar.proved

variable {n : ℕ}

/-- Theorem 1.1, both conclusions in the computational basis. -/
theorem theorem_1_1 (hn : 0 < n) :
    (∀ v : State n, v ≠ 0 →
      ‖⟪tState n,v⟫_ℂ‖ ^ 2 / ‖v‖ ^ 2 ≤
        (Pauli.chi v : ℝ) * (2:ℝ) ^ (-((561 / 162500 : ℝ) * n))) ∧
    (∀ ε : ℝ, ∀ hε : 0 ≤ ε, ε < 1 →
      (1 - ε ^ 2) * (2 : ℝ) ^ ((561 / 162500 : ℝ) * n) ≤
        (Pauli.chiApprox (tState n) ε hε : ℝ)) :=
  Conditional.theorem_1_1 Planar.proved hn

theorem fidelity_of_sum (hn : 0 < n)
    {r : ℕ} (c : Fin r → ℂ) (u : Fin r → State n)
    (hu : ∀ j, Pauli.IsStabilizer (u j)) (hv : (∑ j, c j • u j) ≠ 0) :
    let v := ∑ j, c j • u j
    ‖⟪tState n,v⟫_ℂ‖ ^ 2 / ‖v‖ ^ 2 ≤
      (r : ℝ) * (2:ℝ) ^ (-((561 / 162500 : ℝ) * n)) :=
  Conditional.fidelity_of_sum Planar.proved hn c u hu hv

theorem exact_rank (hn : 0 < n) :
    (2:ℝ) ^ ((561 / 162500 : ℝ) * n) ≤ (Pauli.chi (tState n) : ℝ) :=
  Conditional.exact_rank Planar.proved hn

theorem fixed_error (ε : ℝ) (hε : 0 ≤ ε) (hsmall : ε < 1) :
    ∀ᶠ n : ℕ in atTop, (2:ℝ) ^ ((0.00345:ℝ) * n) ≤
      (Pauli.chiApprox (tState n) ε hε : ℝ) :=
  Conditional.fixed_error Planar.proved ε hε hsmall

/-- The two bounds at a positive error. -/
theorem two_sided (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1) :
    (1 - ε ^ 2) * (2 : ℝ) ^ ((561 / 162500 : ℝ) * n) ≤
      (Pauli.chiApprox (tState n) ε hε.le : ℝ) ∧
    Pauli.chiApprox (tState n) ε hε.le ≤
      ⌈(((Real.cos (Real.pi/8) ^ 2)^n)⁻¹ - 1) / ε ^ 2⌉₊ :=
  ⟨(theorem_1_1 hn).2 ε hε.le hsmall, Paper.upper_bound hn ε hε⟩

/-- This also applies if approximants are required to have norm one. -/
theorem approximant_bound (hn : 0 < n)
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε < 1) (v : State n)
    (hv : ‖v - tState n‖ ≤ ε) :
    (1 - ε ^ 2) * (2 : ℝ) ^ ((561 / 162500 : ℝ) * n) ≤ (Pauli.chi v : ℝ) :=
  ((theorem_1_1 hn).2 ε hε hsmall).trans
    (Nat.cast_le.mpr (Pauli.chiApprox_minimal hε (by rwa [norm_sub_rev])))

end StabilizerRank
