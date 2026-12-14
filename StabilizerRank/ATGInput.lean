module

public import StabilizerRank.ATGBlock
public import StabilizerRank.ATGFamily
public import StabilizerRank.ATGMetric
public import StabilizerRank.ATGExact

@[expose] public section

/-!
# The planar estimates used in the stabilizer-rank argument

For each length, take the infimum of exponentiated asymptotic costs
of supplying a tensor by wires. One such function on each of the three
formats suffices. We make no assertion about an extension to the whole
spectrum. The wire obstruction is provided explicitly, including its
combinatorial and geometric prerequisites.
-/
noncomputable section
namespace StabilizerRank
open OAI.NumberTheory.Transcendence.Tensor

namespace ATG
open scoped Classical

/-- Correlation with two wires of arbitrary binary dimensions. The
four sites need not form the particular rectangle used in this paper. -/
theorem two_wire_correlation {X Y : Type} [Fintype X] [Fintype Y]
    (m n : ℕ) (hx : Fintype.card X = 2^m) (hy : Fintype.card Y = 2^n)
    (a b c d : Plane) {W : ℝ} (hw : Width ({a,b,c,d} : Set Plane) W) (hW : 0 < W)
    {V : (X × X) × (Y × Y) → ℂ} {p : ℝ}
    (hV : TP ((Layout.wire a c X).prod (Layout.wire b d Y)) V p)
    (hc : 0 < Robust.cosineSq V (tmul (wire X ℂ) (wire Y ℂ))) :
    dist a c * m + dist b d * n -
      W * Real.logb 2 ((Robust.cosineSq V (tmul (wire X ℂ) (wire Y ℂ)))⁻¹) ≤ p := by
  let _ : BlockObstruction := blockObstruction
  exact Robust.two_wires m n hx hy a b c d hw hW hV hc

/-- Correlation with any book of binary triangle labels. -/
theorem book_correlation (b : Robust.Book)
    (hb : ∀ i (a : (b.lab i).A), a+a = 0)
    {W : ℝ} (hw : Width b.layout.supp W) (hW : 0 < W)
    {V : b.Index → ℂ} {d : ℝ} (hV : TP b.layout V d) (hc : 0 < Robust.cosineSq V b.tensor) :
    b.cost - W * Real.logb 2 ((Robust.cosineSq V b.tensor)⁻¹) ≤ d := by
  let _ : BlockObstruction := blockObstruction
  exact b.correlation hb hw hW hV hc

theorem rectangle_correlation {k : ℕ} (v : Planar.Y k) (hv : 0 < Planar.cosineSq v)
    (d : ℝ) (h : TP (rectangle k) (output v) d) :
    Planar.target k - Certificate.W * Real.logb 2 ((Planar.cosineSq v)⁻¹) ≤ d :=
  @corr blockObstruction k v hv d h

end ATG

theorem Planar.proved : Planar.Input := by
  intro k hk
  exact ⟨ATG.realized k ATG.rectangle_correlation, ATG.realized_wires hk ATG.rectangle_correlation⟩

end StabilizerRank
