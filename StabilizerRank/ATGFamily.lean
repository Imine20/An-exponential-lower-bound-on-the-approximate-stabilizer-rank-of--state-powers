module

public import StabilizerRank.ATGGauge
public import StabilizerRank.ATGNetwork

@[expose] public section

/-! Realizing the finite comparison interface with a single supply gauge.
All geometry and local array maps are fixed here. Only the inequality
for overlap with the two crossing wires remains to be inserted. -/
noncomputable section
namespace StabilizerRank.ATG
open OAI.NumberTheory.Transcendence.Tensor
open Model Planar Triangle
open scoped ComplexConjugate

theorem hpos : 0 < H := by unfold H; norm_num

variable {k : ℕ}

theorem src_zero (t : Bool) : source t (0 : V k) = 0 := by
  funext i
  simp [source, amplitudes]

theorem src_smul (t : Bool) (c : ℂ) (v : V k) :
    source t (c • v) = (if t then conj c else c) • source t v := by
  funext i
  cases t <;> simp [source, amplitudes, mul_assoc]

theorem src_add (t : Bool) (v u : V k) :
    source t (v + u) = source t v + source t u := by
  funext i
  cases t <;> simp [source, amplitudes, add_mul]

theorem out_zero (k : ℕ) : output (0 : Y k) = 0 := by
  funext i
  simp [output, entry]

theorem out_neg (v : Y k) : output (-v) = (-1:ℂ) • output v := by
  funext i
  simp [output, entry, Finset.sum_neg_distrib]

theorem out_add (v u : Y k) : output (v + u) = output v + output u := by
  funext i
  simp [output, entry, add_mul, Finset.sum_add_distrib]

def realized (k : ℕ)
    (lower : ∀ (v : Y k), 0 < cosineSq v → ∀ d : ℝ,
      TP (rectangle k) (output v) d →
        target k - Certificate.W * Real.logb 2 ((cosineSq v)⁻¹) ≤ d) : Family k where
  Index := Unit
  tri t _ v := gauge (triangle k t) H (source t v)
  out _ v := gauge (rectangle k) Certificate.W (output v)
  tri_zero t _ := by rw [src_zero, gauge_zero _ hpos]
  tri_scale t _ c v := by rw [src_smul]; exact gauge_smul _ _ _ _
  tri_add t _ v u := by rw [src_add]; exact gauge_add (tri_width k t) hpos _ _
  tri_restrict t _ r v h := gauge_le _ (restrict t r v h)
  out_zero _ := by rw [out_zero, gauge_zero _ Certificate.W_pos]
  out_neg _ v := by
    apply le_antisymm
    · rw [out_neg]; exact gauge_smul _ _ _ _
    · have h := gauge_smul (rectangle k) Certificate.W (-1) (output (-v))
      rw [← out_neg, neg_neg] at h
      exact h
  out_add _ v u := by rw [out_add]; exact gauge_add (rect_width k) Certificate.W_pos _ _
  out_nn _ _ := gauge_nn _ _ _
  star _ v := gauge_le _ (star v)
  pair _ v u d e hv hu :=
    gauge_le _ (pair v u d e (decode_price hpos hv) (decode_price hpos hu))
  corr v hv d h := lower v hv d (decode_price Certificate.W_pos (h ()))

theorem realized_wires (hk : 0 < k) (lower) :
    WireRestriction (realized k lower) := by
  intro U D _ _ v h _
  exact gauge_le _ (wires hk U D v h)

end StabilizerRank.ATG
