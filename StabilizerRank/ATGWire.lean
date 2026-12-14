module

public import StabilizerRank.ATGCorrelation

/-!
# Two wires as two triangle labels

Repeat each receiving leg at the same site. The resulting local equality
tests cost zero. Extension by zero preserves all Frobenius inner products.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust
open scoped Classical ComplexConjugate

namespace WirePad

theorem binary_group (X : Type) [Fintype X] (m : ℕ) (h : Fintype.card X = 2^m) :
    ∃ g : AddCommGroup X, letI := g; ∀ x : X, x+x=0 := by
  let e : X ≃ (Fin m → ZMod 2) := Fintype.equivOfCardEq (by
    simp [h, ZMod.card])
  refine ⟨e.addCommGroup, ?_⟩
  intro x
  change e.symm (e x + e x) = e.symm 0
  exact congrArg e.symm (funext fun i => (show ∀ z : ZMod 2, z+z=0 by decide) (e x i))

variable (X Y : Type) [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
  (a b c d : Plane)

def book : Book where
  I := Bool
  lab
    | false => { A := X, x := a, y := c, z := c }
    | true => { A := Y, x := b, y := d, z := d }

def proj (u : (book X Y a b c d).Index) : (X × X) × (Y × Y) :=
  (((u false).1, (u false).2.1), ((u true).1, (u true).2.1))

def emb (z : (X × X) × (Y × Y)) : (book X Y a b c d).Index :=
  fun i => Bool.rec (motive := fun j => ((book X Y a b c d).lab j).Index)
    (z.1.1,z.1.2,z.1.2) (z.2.1,z.2.2,z.2.2) i

theorem inj : Function.Injective (emb X Y a b c d) :=
  Function.LeftInverse.injective (g := proj X Y a b c d) (fun _ => rfl)

def good (u : (book X Y a b c d).Index) : Prop :=
  (u false).2.1 = (u false).2.2 ∧ (u true).2.1 = (u true).2.2

def pad (V : (X × X) × (Y × Y) → ℂ) (u : (book X Y a b c d).Index) : ℂ :=
  V (proj X Y a b c d u) * ind (good X Y a b c d u)

theorem pad_emb (V : (X × X) × (Y × Y) → ℂ) (x : (X × X) × (Y × Y)) :
    pad X Y a b c d V (emb X Y a b c d x) = V x := by
  have h : good X Y a b c d (emb X Y a b c d x) := ⟨rfl, rfl⟩
  rw [pad, ind_of_true h, mul_one]
  rfl

theorem pad_zero (V : (X × X) × (Y × Y) → ℂ) (u : (book X Y a b c d).Index)
    (hu : u ∉ Set.range (emb X Y a b c d)) : pad X Y a b c d V u = 0 := by
  have h : ¬ good X Y a b c d u := by
    intro h
    apply hu
    refine ⟨proj X Y a b c d u, ?_⟩
    funext i
    cases i
    · exact Prod.ext rfl (Prod.ext rfl h.1)
    · exact Prod.ext rfl (Prod.ext rfl h.2)
  rw [pad, ind_of_false h, mul_zero]

theorem pad_energy (V : (X × X) × (Y × Y) → ℂ) :
    energy (pad X Y a b c d V) = energy V := by
  symm
  refine Fintype.sum_of_injective _ (inj X Y a b c d) _ _ ?_ ?_
  · intro u hu
    simp [pad_zero X Y a b c d V u hu]
  · intro x
    rw [pad_emb]

theorem pad_cosine (V U : (X × X) × (Y × Y) → ℂ) :
    cosineSq (pad X Y a b c d V) (pad X Y a b c d U) = cosineSq V U := by
  rw [cosineSq, cosineSq, pad_energy, pad_energy]
  congr 3
  symm
  refine Fintype.sum_of_injective _ (inj X Y a b c d) _ _ ?_ ?_
  · intro u hu
    simp [pad_zero X Y a b c d V u hu]
  · intro x
    rw [pad_emb, pad_emb]

theorem pad_tp {V : (X × X) × (Y × Y) → ℂ} {p : ℝ}
    (hV : TP ((Layout.wire a c X).prod (Layout.wire b d Y)) V p) :
    TP (book X Y a b c d).layout (pad X Y a b c d V) p := by
  have hp : (book X Y a b c d).layout.Local
      ((Layout.wire a c X).prod (Layout.wire b d Y)) (proj X Y a b c d) :=
    fun _ _ _ h => ⟨⟨(h false).1, (h false).2.1⟩, ⟨(h true).1, (h true).2.1⟩⟩
  have h₁ : Pays (book X Y a b c d).layout (fun u => (u false).2.1 = (u false).2.2) 0 := by
    apply Pays.site c
    intro x y h
    exact congrArg₂ Eq ((h false).2.1 rfl) ((h false).2.2 rfl)
  have h₂ : Pays (book X Y a b c d).layout (fun u => (u true).2.1 = (u true).2.2) 0 := by
    apply Pays.site d
    intro x y h
    exact congrArg₂ Eq ((h true).2.1 rfl) ((h true).2.2 rfl)
  exact ((hV.pull hp).mul (h₁.both_zero h₂).tp).mono (add_zero p).le

theorem duplicate {A : Type} (x : A × A × A) :
    triple A ℂ x = wire A ℂ (x.1,x.2.1) * ind (x.2.1 = x.2.2) := by
  by_cases h : x.1 = x.2.1 <;> simp [triple, wire, ind, h]

theorem pad_tensor : (book X Y a b c d).tensor =
    pad X Y a b c d (tmul (wire X ℂ) (wire Y ℂ)) := by
  funext x
  rw [Book.tensor, tpi_apply]
  refine (Fintype.prod_bool (fun i => ((book X Y a b c d).lab i).tensor (x i))).trans ?_
  change triple Y ℂ (x true) * triple X ℂ (x false) = _
  erw [duplicate (A := Y) (x true), duplicate (A := X) (x false), pad, good, ind_and]
  exact (show ∀ u v p q : ℂ, u*v*(p*q) = p*u*(q*v) by intros; ring) _ _ _ _

theorem support : (book X Y a b c d).layout.supp ⊆ ({a,b,c,d} : Set Plane) := by
  rintro s ⟨x,y,h⟩
  by_contra hs
  simp at hs
  apply h
  intro i
  cases i
  · exact ⟨fun e => (hs.1 e).elim, fun e => (hs.2.2.1 e).elim,
      fun e => (hs.2.2.1 e).elim⟩
  · exact ⟨fun e => (hs.2.1 e).elim, fun e => (hs.2.2.2 e).elim,
      fun e => (hs.2.2.2 e).elim⟩

theorem cost {m n : ℕ} (hx : Fintype.card X = 2^m) (hy : Fintype.card Y = 2^n) :
    (book X Y a b c d).cost = dist a c * m + dist b d * n := by
  refine (Fintype.sum_bool (fun i => ((book X Y a b c d).lab i).cost)).trans ?_
  change perim3 b d d * bits Y + perim3 a c c * bits X = _
  simp [perim3, dist_comm c a, dist_comm d b, bits_eq, hx, hy, Real.logb_pow]
  ring

end WirePad

open WirePad in
theorem two_wires [BlockObstruction] {X Y : Type} [Fintype X] [Fintype Y]
    (m n : ℕ) (hx : Fintype.card X = 2^m) (hy : Fintype.card Y = 2^n)
    (a b c d : Plane) {W : ℝ} (hw : Width ({a,b,c,d} : Set Plane) W) (hW : 0 < W)
    {V : (X × X) × (Y × Y) → ℂ} {p : ℝ}
    (hV : TP ((Layout.wire a c X).prod (Layout.wire b d Y)) V p)
    (hc : 0 < cosineSq V (tmul (wire X ℂ) (wire Y ℂ))) :
    dist a c * m + dist b d * n -
      W * Real.logb 2 ((cosineSq V (tmul (wire X ℂ) (wire Y ℂ)))⁻¹) ≤ p := by
  obtain ⟨gX, hX⟩ := binary_group X m hx
  obtain ⟨gY, hY⟩ := binary_group Y n hy
  have hb : ∀ i (z : ((book X Y a b c d).lab i).A), z+z = 0 := by
    intro i
    cases i
    · exact hX
    · exact hY
  have he : cosineSq (pad X Y a b c d V) (book X Y a b c d).tensor =
      cosineSq V (tmul (wire X ℂ) (wire Y ℂ)) := by rw [pad_tensor, pad_cosine]
  have h := Book.correlation (book X Y a b c d) hb (hw.subset (support X Y a b c d))
    hW (pad_tp X Y a b c d hV) (he.symm ▸ hc)
  rwa [cost X Y a b c d hx hy, he] at h

end OAI.NumberTheory.Transcendence.Tensor.Robust
