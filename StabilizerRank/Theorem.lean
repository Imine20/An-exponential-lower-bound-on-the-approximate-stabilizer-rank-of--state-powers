module

public import StabilizerRank.External
public import StabilizerRank.GroupSwap
public import StabilizerRank.RelayNetwork
public import StabilizerRank.Source
public import StabilizerRank.MethodLimit

@[expose] public section

/-!
# Theorem 1.1 in the computational basis

The spectral input below is the specialization used by the two
triangles and the four output sites. MainTheorem proves the remaining
tripartite decomposition for a projected Clifford branch.
-/
noncomputable section
open scoped InnerProductSpace
namespace StabilizerRank
open Bell Model

namespace Planar

/-- The estimate for a network of wires on the rectangle with two relays.
It quantifies over all central arrays and both arbitrary relay arrays. -/
def WireRestriction {k : ℕ} (P : Family k) : Prop :=
  ∀ (U : Finset (Fin (L k))) (D : Type) [Fintype D] [Nonempty D] (v : Y k),
    Network U D v → ∀ i, P.out i v ≤ cost (Routing.wireCost (q k) (controls k)
      ((U.card:ℝ)/L k) (Fintype.card D)) Certificate.W

def Input : Prop := ∀ k : ℕ, 0 < k → ∃ P : Family k, WireRestriction P

theorem specialize (hp : Input) : Paper.PlanarBounds := by
  intro k hk
  obtain ⟨P, hw⟩ := hp k hk
  refine ⟨P.normalized, relay_of_wire Triangle.groupSwap ?_, P.normalized_restrict⟩
  intro U D _ _ v h i
  exact (div_le_div_of_nonneg_right (hw U D v h i)
    (cost_pos (target k) Certificate.W).le).trans_eq (cost_sub _ _ _).symm

end Planar

/-- The normal-form property proved in MainTheorem. The vector v is in the computational
basis. The rank budget and fidelity of any approximant play no role. -/
def TripartiteInput : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ G : Generator k, Full G →
    ∀ (π : Perm k) (v : State (N k)), Pauli.Term v →
      Triangle.Realizable (q k) (controls k) (Source.raw G π v)

theorem branch_normal_form (hb : TripartiteInput) : Paper.BranchNormalForm := by
  intro k hk G hG π b x hx
  exact Source.realizable (hb k hk G hG π _ (Pauli.Term.clifford (Pauli.j_clifford b) hx))

variable {n : ℕ}

/-- Both inequalities, with a minimum over all vectors in the closed ball.
The upper and lower bounds use the same Pauli-normalizer dictionary. -/
theorem theorem_1_1_of_tripartite (hp : Planar.Input) (hb : TripartiteInput) (hn : 0 < n) :
    (∀ v : State n, v ≠ 0 →
      ‖⟪tState n,v⟫_ℂ‖ ^ 2 / ‖v‖ ^ 2 ≤
        (Pauli.chi v : ℝ) * (2:ℝ) ^ (-((561 / 162500 : ℝ) * n))) ∧
    (∀ ε : ℝ, ∀ hε : 0 ≤ ε, ε < 1 →
      (1 - ε ^ 2) * (2 : ℝ) ^ ((561 / 162500 : ℝ) * n) ≤
        (Pauli.chiApprox (tState n) ε hε : ℝ)) :=
  ⟨Paper.fidelity_bound (Planar.specialize hp) (branch_normal_form hb) hn,
    Paper.approximate_bound (Planar.specialize hp) (branch_normal_form hb) hn⟩

theorem fixed_error_of_tripartite (hp : Planar.Input) (hb : TripartiteInput)
    (ε : ℝ) (hε : 0 ≤ ε) (hsmall : ε < 1) :
    ∀ᶠ n : ℕ in Filter.atTop, (2:ℝ) ^ ((0.00345:ℝ) * n) ≤
      (Pauli.chiApprox (tState n) ε hε : ℝ) :=
  Paper.eventual_bound (Planar.specialize hp) (branch_normal_form hb) ε hε hsmall

/-- The minimum cannot be zero anywhere in the stipulated error range. -/
theorem chiApprox_pos (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hsmall : ε < 1) :
    0 < Pauli.chiApprox (tState n) ε hε := by
  obtain ⟨u,hd,hu⟩ := Pauli.chiApprox_realized (tState n) ε hε
  have hn : u ≠ 0 := by
    intro h
    rw [h, sub_zero, norm_tState] at hd
    exact hsmall.not_ge hd
  rw [← hu, Pauli.chi]
  exact Pauli.stabilizers.rank_pos ((map_ne_zero_iff _ (compEquiv n).symm.injective).mpr hn)

theorem rank_at_zero_error (v : State n) : Pauli.chiApprox v 0 le_rfl = Pauli.chi v := by
  obtain ⟨u,hd,hu⟩ := Pauli.chiApprox_realized v 0 le_rfl
  rw [← hu, show u = v from (sub_eq_zero.mp (norm_le_zero_iff.mp hd)).symm]

theorem target_nonzero (n : ℕ) : tState n ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_tState]; exact one_ne_zero)

end StabilizerRank
