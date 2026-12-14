module

public import StabilizerRank.BFG
public import StabilizerRank.Examples

@[expose] public section

/-!
# Approximate stabilizer rank of T-state powers

The intermediate reduction takes only the planar input, proved in ATGInput. The tripartite
decomposition for the Bell columns used in the proof is proved in
`BFG.tripartite`. Section 8.2 has no planar input.
-/
noncomputable section
open scoped InnerProductSpace
namespace StabilizerRank
open Filter

theorem tripartite_proved : TripartiteInput :=
  Six.branch_normal BFG.tripartite

namespace Conditional

theorem special_lengths (hp : Planar.Input) :
    ∀ᶠ k in atTop, ∀ v : State (Model.N k), ⟪theta (Model.N k), v⟫_ℂ = 1 →
      ‖v - theta (Model.N k)‖ ^ 2 ≤ 1 / 100 →
      (2:ℝ) ^ ((11/39:ℝ) * controls k - Certificate.W / (2 * (1+0.56))) ≤
        (Pauli.stabilizers.rank v:ℝ) :=
  Paper.special (Planar.specialize hp) (branch_normal_form tripartite_proved)

variable {n : ℕ}

/-- Theorem 1.1, both conclusions in the computational basis. -/
theorem theorem_1_1 (hp : Planar.Input) (hn : 0 < n) :
    (∀ v : State n, v ≠ 0 →
      ‖⟪tState n,v⟫_ℂ‖ ^ 2 / ‖v‖ ^ 2 ≤
        (Pauli.chi v : ℝ) * (2:ℝ) ^ (-((561 / 162500 : ℝ) * n))) ∧
    (∀ ε : ℝ, ∀ hε : 0 ≤ ε, ε < 1 →
      (1 - ε ^ 2) * (2 : ℝ) ^ ((561 / 162500 : ℝ) * n) ≤
        (Pauli.chiApprox (tState n) ε hε : ℝ)) :=
  theorem_1_1_of_tripartite hp tripartite_proved hn

theorem fidelity_of_sum (hp : Planar.Input) (hn : 0 < n)
    {r : ℕ} (c : Fin r → ℂ) (u : Fin r → State n)
    (hu : ∀ j, Pauli.IsStabilizer (u j)) (hv : (∑ j, c j • u j) ≠ 0) :
    let v := ∑ j, c j • u j
    ‖⟪tState n,v⟫_ℂ‖ ^ 2 / ‖v‖ ^ 2 ≤
      (r : ℝ) * (2:ℝ) ^ (-((561 / 162500 : ℝ) * n)) :=
  Paper.sum_bound (Planar.specialize hp) (branch_normal_form tripartite_proved)
    hn c u hu hv

theorem exact_rank (hp : Planar.Input) (hn : 0 < n) :
    (2:ℝ) ^ ((561 / 162500 : ℝ) * n) ≤ (Pauli.chi (tState n) : ℝ) :=
  Paper.exact_bound (Planar.specialize hp) (branch_normal_form tripartite_proved) hn

theorem fixed_error (hp : Planar.Input) (ε : ℝ) (hε : 0 ≤ ε) (hsmall : ε < 1) :
    ∀ᶠ n : ℕ in atTop, (2:ℝ) ^ ((0.00345:ℝ) * n) ≤
      (Pauli.chiApprox (tState n) ε hε : ℝ) :=
  fixed_error_of_tripartite hp tripartite_proved ε hε hsmall

/-- The two bounds at a positive error. -/
theorem two_sided (hp : Planar.Input) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1) :
    (1 - ε ^ 2) * (2 : ℝ) ^ ((561 / 162500 : ℝ) * n) ≤
      (Pauli.chiApprox (tState n) ε hε.le : ℝ) ∧
    Pauli.chiApprox (tState n) ε hε.le ≤
      ⌈(((Real.cos (Real.pi/8) ^ 2)^n)⁻¹ - 1) / ε ^ 2⌉₊ :=
  ⟨(theorem_1_1 hp hn).2 ε hε.le hsmall, Paper.upper_bound hn ε hε⟩

/-- This also applies if approximants are required to have norm one. -/
theorem approximant_bound (hp : Planar.Input) (hn : 0 < n)
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε < 1) (v : State n)
    (hv : ‖v - tState n‖ ≤ ε) :
    (1 - ε ^ 2) * (2 : ℝ) ^ ((561 / 162500 : ℝ) * n) ≤ (Pauli.chi v : ℝ) :=
  ((theorem_1_1 hp hn).2 ε hε hsmall).trans
    (Nat.cast_le.mpr (Pauli.chiApprox_minimal hε (by rwa [norm_sub_rev])))

end Conditional
end StabilizerRank
