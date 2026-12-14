module

public import StabilizerRank.ATGPlane

@[expose] public section

/-!
The exponential of the infimal supply cost is subadditive. Taking the
infimum after exponentiation treats the zero tensor without log 0.
This construction uses wire networks alone, not a spectral existence
hypothesis or a choice of maximizing functional.
-/
noncomputable section
namespace StabilizerRank.ATG
open OAI.NumberTheory.Transcendence.Tensor
open Planar

variable {X : Type} [Finite X] {L : Layout Plane X} {w : ℝ}

def offers (L : Layout Plane X) (w : ℝ) (x : X → ℂ) : Set ℝ :=
  {a | ∃ d : ℝ, TP L x d ∧ a = cost d w}

def gauge (L : Layout Plane X) (w : ℝ) (x : X → ℂ) : ℝ := sInf (offers L w x)

theorem hasOffer (L : Layout Plane X) (w : ℝ) (x : X → ℂ) : (offers L w x).Nonempty := by
  obtain ⟨d, h⟩ := exists_tp_format L
  exact ⟨_, d, h x, rfl⟩

omit [Finite X] in
theorem offer_lower (L : Layout Plane X) (w : ℝ) (x : X → ℂ) : 0 ∈ lowerBounds (offers L w x) := by
  rintro _ ⟨p,_,rfl⟩
  exact (cost_pos _ _).le

theorem gauge_nn (L : Layout Plane X) (w : ℝ) (x : X → ℂ) : 0 ≤ gauge L w x :=
  le_csInf (hasOffer L w x) (offer_lower L w x)

variable {x y : X → ℂ} {d : ℝ}

omit [Finite X] in
theorem gauge_le (w : ℝ) (hx : TP L x d) : gauge L w x ≤ cost d w :=
  csInf_le ⟨0, offer_lower L w x⟩ ⟨d,hx,rfl⟩

theorem cost_lt_iff (hw : 0 < w) {d e : ℝ} : cost d w < cost e w ↔ d < e := by
  rw [cost, cost, Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ) < 2),
    div_lt_div_iff_of_pos_right hw]

theorem decode_price (hw : 0 < w) (hx : gauge L w x ≤ cost d w) : TP L x d := by
  apply TP.of_forall_lt
  intro e he
  have h : sInf (offers L w x) < cost e w := hx.trans_lt ((cost_lt_iff hw).mpr he)
  obtain ⟨_, ⟨p,hp,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt (hasOffer L w x) h
  exact hp.mono ((cost_lt_iff hw).mp hlt).le

theorem cost_inv (hw : 0 < w) {c : ℝ} (hc : 0 < c) :
    cost (w * Real.logb 2 c) w = c := by
  rw [cost, mul_div_cancel_left₀ _ hw.ne', Real.rpow_logb (by norm_num) (by norm_num) hc]

theorem gauge_zero (L : Layout Plane X) (hw : 0 < w) : gauge L w 0 = 0 := by
  apply le_antisymm _ (gauge_nn L w 0)
  by_contra! h
  have hp := half_pos h
  have hh := gauge_le w (TP.zero L (w * Real.logb 2 (gauge L w 0 / 2)))
  rw [cost_inv hw hp] at hh
  exact (half_lt_self h).not_ge hh

theorem gauge_smul (L : Layout Plane X) (w : ℝ) (c : ℂ) (x : X → ℂ) :
    gauge L w (c • x) ≤ gauge L w x := by
  apply le_csInf (hasOffer L w x)
  rintro _ ⟨p,hp,rfl⟩
  exact gauge_le w (hp.smul c)

theorem gauge_add (hl : Width L.supp w) (hw : 0 < w) (x y : X → ℂ) :
    gauge L w (x + y) ≤ gauge L w x + gauge L w y := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (hasOffer L w x)
  rintro _ ⟨p,hp,rfl⟩
  rw [sub_le_iff_le_add, add_comm (cost p w), ← sub_le_iff_le_add]
  apply le_csInf (hasOffer L w y)
  rintro _ ⟨q,hq,rfl⟩
  rw [sub_le_iff_le_add, add_comm (cost q w)]
  let a := cost p w + cost q w
  let d := w * Real.logb 2 a
  have hd : cost d w = a := cost_inv hw (add_pos (cost_pos p w) (cost_pos q w))
  change gauge L w (x+y) ≤ a
  rw [← hd]
  apply gauge_le
  have hb : ∀ i : Bool, TP L (cond i x y) (cond i p q) := by
    intro i
    cases i
    · exact hq
    · exact hp
  have hs := TP.sum_sharp (q:=d) hl hw hb (by
    change (∑ i : Bool, cost (cond i p q) w) ≤ cost d w
    rw [hd]
    simp [a])
  exact hs.congr (by intro i; simp)

end StabilizerRank.ATG
