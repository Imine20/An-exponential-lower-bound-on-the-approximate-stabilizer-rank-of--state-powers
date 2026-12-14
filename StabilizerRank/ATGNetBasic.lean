module

public import OAI.NumberTheory.Transcendence.Tensor.Price.Width

@[expose] public section

/-! The EPR/GHZ contraction and the two-relay network as upper bounds on
the asymptotic cost of wire supply. These lemmas allow arbitrary site
layouts and arbitrary complex arrays. -/

noncomputable section
namespace StabilizerRank.ATG
open OAI.NumberTheory.Transcendence.Tensor

variable {S E : Type} [PseudoMetricSpace S] [Finite E] {L : Layout S E}
variable {a b c d f : S}

/-- Sum over one label shared by the three vertices of a triangle. -/
theorem trace_three {G : Type} [Fintype G] {p : ℝ}
    {V : E × G × G × G → ℂ}
    (h : TP (L.prod (Layout.triple a b c G)) V p) :
    TP L (fun x => ∑ g, V (x,g,g,g)) (p + perim3 a b c * bits G) := by
  classical
  refine (h.mul ((tp_triple a b c G).pull (L.local_snd _))).contract.congr ?_
  intro x
  simp [triple, Fintype.sum_prod_type, ite_and, mul_ite]

theorem triangle_supply {A B C AB AC BC G : Type}
    [Fintype AB] [Fintype AC] [Fintype BC] [Fintype G]
    {i : E → A} {j : E → B} {l : E → C}
    (hi : L.At a i) (hj : L.At b j) (hl : L.At c l)
    (X : A → AB → AC → G → ℂ) (Y : B → AB → BC → G → ℂ) (Z : C → AC → BC → G → ℂ) :
    TP L (fun u => ∑ v, ∑ w, ∑ r, ∑ g,
      X (i u) v w g * Y (j u) v r g * Z (l u) w r g)
      (dist a b * bits AB + dist a c * bits AC + dist b c * bits BC +
        perim3 a b c * bits G) := by
  let L₁ := L.prod (Layout.wire a b AB)
  let L₂ := L₁.prod (Layout.wire a c AC)
  let L₃ := L₂.prod (Layout.wire b c BC)
  let M := L₃.prod (Layout.triple a b c G)
  have hX : M.At a (fun u =>
      X (i u.1.1.1.1) u.1.1.1.2.1 u.1.1.2.1 u.2.1) := by
    intro u v e
    simp only [hi _ _ e.1.1.1.1, e.1.1.1.2.1 rfl, e.1.1.2.1 rfl, e.2.1 rfl]
  have hY : M.At b (fun u =>
      Y (j u.1.1.1.1) u.1.1.1.2.2 u.1.2.1 u.2.2.1) := by
    intro u v e
    simp only [hj _ _ e.1.1.1.1, e.1.1.1.2.2 rfl, e.1.2.1 rfl, e.2.2.1 rfl]
  have hZ : M.At c (fun u =>
      Z (l u.1.1.1.1) u.1.1.2.2 u.1.2.2 u.2.2.2) := by
    intro u v e
    simp only [hl _ _ e.1.1.1.1, e.1.1.2.2 rfl, e.1.2.2 rfl, e.2.2.2 rfl]
  exact (trace_three ((hX.tp.mul hY.tp).mul hZ.tp)).trace.trace.trace.mono (le_of_eq (by ring))

/-- Every component can be sent to the center independently. -/
theorem star_supply {A B A' B' : Type} [Finite A] [Finite B] [Finite A'] [Finite B']
    {i : E → A} {j : E → B} {i' : E → A'} {j' : E → B'}
    (hi : L.At a i) (hj : L.At b j) (hi' : L.At d i') (hj' : L.At f j')
    (c : S) (F : A → B → A' → B' → ℂ) :
    TP L (fun x => F (i x) (j x) (i' x) (j' x))
      (dist a c * bits A + dist b c * bits B + dist d c * bits A' + dist f c * bits B') := by
  exact ((((hi.band_send c).prod (hj.band_send c)).prod (hi'.band_send c)).prod
    (hj'.band_send c)).tp (fun z => F z.1.1.1 z.1.1.2 z.1.2 z.2)

theorem relay_supply {A B A' B' P D : Type}
    [Finite A] [Finite B] [Finite A'] [Finite B'] [Finite P] [Fintype D]
    {i : E → A} {j : E → B} {i' : E → A'} {j' : E → B'}
    {x y x' y' : E → P}
    (hi : L.At a i) (hj : L.At b j) (hi' : L.At d i') (hj' : L.At f j')
    (hx : L.At a x) (hy : L.At b y) (hx' : L.At d x') (hy' : L.At f y')
    (c r s : S)
    (H : D → A → B → A' → B' → ℂ) (F G : D → P → P → ℂ) :
    TP L (fun u => ∑ z, H z (i u) (j u) (i' u) (j' u) *
      F z (x u) (y' u) * G z (y u) (x' u))
      (dist a c * bits A + dist b c * bits B + dist d c * bits A' + dist f c * bits B' +
       (dist c r * bits D + dist a r * bits P + dist f r * bits P) +
       (dist c s * bits D + dist b s * bits P + dist d s * bits P)) := by
  let M := Layout.atom c D
  have hz : (L.prod M).At c Prod.snd := fun _ _ e => e.2 rfl
  have h₀ := ((((hz.band.prod ((hi.pull (L.local_fst M)).band_send c)).prod
    ((hj.pull (L.local_fst M)).band_send c)).prod
    ((hi'.pull (L.local_fst M)).band_send c)).prod
    ((hj'.pull (L.local_fst M)).band_send c)).tp
    (fun z => H z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2)
  have h₁ := (((hz.band_send r).prod ((hx.pull (L.local_fst M)).band_send r)).prod
    ((hy'.pull (L.local_fst M)).band_send r)).tp (fun z => F z.1.1 z.1.2 z.2)
  have h₂ := (((hz.band_send s).prod ((hy.pull (L.local_fst M)).band_send s)).prod
    ((hx'.pull (L.local_fst M)).band_send s)).tp (fun z => G z.1.1 z.1.2 z.2)
  exact ((h₀.mul h₁).mul h₂).contract.mono (by rw [zero_add])

end StabilizerRank.ATG
