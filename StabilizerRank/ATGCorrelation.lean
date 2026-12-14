module

public import StabilizerRank.ATGCorrTwirl
public import OAI.NumberTheory.Transcendence.Tensor.Robust.Final

/-!
# Frobenius correlation at the exact label price

A strict improvement on the claimed cost would turn sparse averaging of
tensor powers into exponentially accurate approximations at a fixed discount.
The complex energy obstruction excludes this at any positive rate.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust
open scoped Classical
open Filter

theorem correlation {X : Type} [AddCommGroup X] [Fintype X] [BlockObstruction]
    (H : AddSubgroup X) {L : Layout Plane X} {Y : X → ℂ} {w W : ℝ}
    (hb : Binary L) (hY : IsTarget L Y w) (htp : TP L Y w)
    (hind : Y = fun x => ind (x ∈ H))
    (ha : Amplifies L Y (fun x y => x-y ∈ H) w)
    (hw : Width L.supp W) (hW : 0 < W)
    {V : X → ℂ} {d : ℝ} (hV : TP L V d) (hc : 0 < cosineSq V Y) :
    w - W * Real.logb 2 ((cosineSq V Y)⁻¹) ≤ d := by
  by_contra! hs
  obtain ⟨g,δ,hg,hδ,hprice⟩ := Corr.eventual_price (Corr.normalize H hind hc).1 hW hs
  obtain ⟨n,hp,hno⟩ := (hprice.and
    (exponential_energy_obstruction H hb hY htp hind ha hg hδ)).exists
  obtain ⟨Z,ht,he⟩ := Corr.sample_power H hb hind hw hV hc n ⌈δ * n⌉₊
  exact hno Z (ht.mono hp) he

theorem Book.correlation [BlockObstruction] (b : Book)
    (hb : ∀ i (a : (b.lab i).A), a+a = 0)
    {W : ℝ} (hw : Width b.layout.supp W) (hW : 0 < W)
    {V : b.Index → ℂ} {d : ℝ} (hV : TP b.layout V d) (hc : 0 < cosineSq V b.tensor) :
    b.cost - W * Real.logb 2 ((cosineSq V b.tensor)⁻¹) ≤ d := by
  have hbin : Binary b.layout := {
    double := fun x => funext fun i =>
      Prod.ext (hb i _) (Prod.ext (hb i _) (hb i _))
    translate := fun x _ _ _ e i => by
      simpa [Label.layout, Layout.triple, Layout.wire] using e i }
  have ht : IsTarget b.layout b.tensor b.cost :=
    IsTarget.pi (fun _ => .triple ..)
  have hind : b.tensor = fun x => ind (x ∈ b.diag) := by
    funext x
    rcases ht.zero_or_one x with e | e <;> simp [b.mem_diag, e]
  exact Robust.correlation b.diag hbin ht ht.tp hind b.amplifies hw hW hV hc

end OAI.NumberTheory.Transcendence.Tensor.Robust
