module

public import StabilizerRank.ATGNetMetric
public import StabilizerRank.ATGWire

@[expose] public section

/-! Specialize the two-wire obstruction to the normalized squared
Frobenius overlap used by the comparison argument. -/
noncomputable section
namespace StabilizerRank.ATG
open OAI.NumberTheory.Transcendence.Tensor
open Model

theorem corr [BlockObstruction] {k : ℕ} (v : Planar.Y k)
    (hv : 0 < Planar.cosineSq v) (d : ℝ) (h : TP (rectangle k) (output v) d) :
    Planar.target k - Certificate.W * Real.logb 2 ((Planar.cosineSq v)⁻¹) ≤ d := by
  rw [← cosine_eq] at hv
  have hc := Robust.two_wires (q k + controls k) (q k) (card_left k) (card_right k)
    (A false) (B false) (A true) (B true) quad_width Certificate.W_pos h hv
  rw [dist_AA, dist_BB, cosine_eq, Nat.cast_add] at hc
  rw [Planar.target]
  linarith only [hc]

end StabilizerRank.ATG
