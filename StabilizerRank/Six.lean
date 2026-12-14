module

public import StabilizerRank.Theorem
public import StabilizerRank.SixLaws
public import StabilizerRank.SixPauli
public import StabilizerRank.SixQuadratic
public import StabilizerRank.SixBranch

@[expose] public section

/-!
# Reduction to a tripartite normal form for affine quadratic amplitudes

This input concerns arbitrary Bell-column arrays with quadratic phases on
an affine binary support. The reduction proves that every branch of a
single Clifford-orbit term meets the phase hypothesis or vanishes.
-/
noncomputable section
namespace StabilizerRank.Six
open Triangle

abbrev Coordinates3 (h L : ℕ) := ((Fin h → ZMod 2) × Data L) × Data L × Label L

def tensor3 {h L : ℕ} (V : Bell.Column (Fin h → ZMod 2) (Label L))
    (x : Coordinates3 h L) := amplitudes V x.1 x.2.1 x.2.2

/-- Bell-column special case of the tripartite stabilizer normal form. -/
def TripartiteInput : Prop :=
  ∀ (h L : ℕ) (V : Bell.Column (Fin h → ZMod 2) (Label L)) (o : Coordinates3 h L),
    tensor3 V o ≠ 0 → Quadratic triAdd (normalize triAdd (tensor3 V) o) →
    Realizable (9*L) h V

theorem pure_realizable (h : TripartiteInput) {u L : ℕ}
    (V : Bell.Column (Fin u → ZMod 2) (Label L)) (hv : Pure triAdd (tensor3 V)) :
    Realizable (9*L) u V := by
  by_cases hn : ∃ o, tensor3 V o ≠ 0
  · obtain ⟨o,ho⟩ := hn
    exact h _ _ _ _ ho (quadratic (tri_laws _ _) hv ho)
  · push Not at hn
    refine ⟨⟨0,0,0,0,0,0,0⟩, by simp [Resources.Fits], ?_⟩
    refine ⟨(fun _ _ _ _ => 0), (fun _ _ _ _ => 0), (fun _ _ _ _ => 0), ?_⟩
    intro a b ξ
    rw [show amplitudes V a b ξ = 0 from hn (a,b,ξ)]
    simp

theorem branch_normal (h : TripartiteInput) : StabilizerRank.TripartiteInput := by
  intro k _ G _ π v hv
  have hq : Model.q k = 9 * Model.L k := by unfold Model.q Model.L; ring
  rw [hq]
  exact pure_realizable h _ (raw_pure G π v (term_pure hv))

end StabilizerRank.Six
