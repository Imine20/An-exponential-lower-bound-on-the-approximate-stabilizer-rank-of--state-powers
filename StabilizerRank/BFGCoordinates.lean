module

public import StabilizerRank.Six
public import StabilizerRank.SixConverse
public import StabilizerRank.BFGDefs

@[expose] public section

/-! Reading a Bell-column array at data coordinates (0,s) recovers
the coefficients with a common normalization. This restriction is linear
in the binary indices and preserves the six-copy identity. -/
noncomputable section
namespace StabilizerRank.BFG
open Triangle Six
variable {h L : ℕ}

def blocks (L : ℕ) : Q (9*L) ≃ Data L :=
  (qBits (9*L)).trans <| (finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans <|
    ((Equiv.prodComm _ _).arrowCongr (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

theorem blocks_apply (x : Q (9*L)) (j : Fin L) (i : Fin 9) :
    blocks L x j i = bitEquiv (x (finProdFinEquiv (i,j))) := rfl

theorem blocks_add (x y : Q (9*L)) :
    blocks L (x+y) = addData (blocks L x) (blocks L y) :=
  funext fun _ => funext fun _ => bit_add _ _

def labels (L : ℕ) : Z (9*L) ≃ Label L :=
  (Equiv.prodCongr (blocks L) (blocks L)).trans (rowsEquiv L).symm

theorem labels_add (z w : Z (9*L)) :
    labels L (z+w) = addLabel (labels L z) (labels L w) :=
  funext fun _ => funext fun _ => Prod.ext (bit_add _ _) (bit_add _ _)

def bellScalar (n : ℕ) : ℂ := ((Real.sqrt 2 : ℂ)⁻¹)^n

theorem bell_matrix (z : Z (9*L)) (x y : Q (9*L)) :
    bellAmplitude (labels L z) (blocks L x) (blocks L y) =
      bellScalar (9*L) * pauli z x y := by
  have hb (r t u v : ZMod 2) :
      bellBit (bitEquiv r,bitEquiv t) (bitEquiv u) (bitEquiv v) =
        if v = u + r then (Real.sqrt 2 : ℂ)⁻¹ *
          (if u = 1 ∧ t = 1 then (-1:ℂ) else 1) else 0 := by
    simp only [bellBit, ← bit_add, bitEquiv.injective.eq_iff]
    simp [bitEquiv, Bool.and_eq_true, div_eq_mul_inv, mul_comm]
  have he : bellAmplitude (labels L z) (blocks L x) (blocks L y) =
      ∏ i : Fin (9*L), bellBit (bitEquiv (z.1 i), bitEquiv (z.2 i)) (bitEquiv (x i)) (bitEquiv (y i)) := by
    rw [← Equiv.prod_comp (finProdFinEquiv (m := 9) (n := L)), Fintype.prod_prod_type, Finset.prod_comm]
    rfl
  rw [he, pauli, Matrix.of_apply]
  simp_rw [hb]
  split
  · rename_i hy
    subst y
    simp only [Pi.add_apply, ite_true, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, bellScalar, sign]
  · rename_i hy
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    rw [mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

abbrev BellColumn (h L : ℕ) := Bell.Column (Q h) (Label L)

def coefs (V : BellColumn h L) (az : Q h × Z (9*L)) : ℂ :=
  V (az.1, labels L az.2) * bellScalar (9*L)

theorem decode (V : BellColumn h L) (a : Q h) (z : Z (9*L)) (x y : Q (9*L)) :
    amplitudes V (a,blocks L x) (blocks L y) (labels L z) =
      coefs V (a,z) * pauli z x y := by
  rw [amplitudes, bell_matrix, coefs, mul_assoc]

def sectionMap (az : Q h × Z (9*L)) : Coordinates3 h L :=
  ((az.1,blocks L 0),blocks L az.2.1,labels L az.2)

theorem section_add (x y : Q h × Z (9*L)) :
    sectionMap (x+y) = triAdd (sectionMap x) (sectionMap y) := by
  simp only [sectionMap, Prod.fst_add, Prod.snd_add, labels_add, triAdd,
    prodAdd, ← blocks_add, add_zero]

theorem section_eq (V : BellColumn h L) (az : Q h × Z (9*L)) :
    tensor3 V (sectionMap az) = coefs V az := by
  rw [tensor3, sectionMap, decode]
  simp [pauli, sign]

theorem scaled_pure {V : BellColumn h L} {o : Coordinates3 h L} (ho : tensor3 V o ≠ 0)
    (hv : Quadratic triAdd (normalize triAdd (tensor3 V) o)) :
    Pure (· + ·) (coefs V) ∧ ∃ x, coefs V x ≠ 0 := by
  have hl := tri_laws h L
  have h0 : Pure triAdd (tensor3 V) := by
    refine (pure_iff_decomposition hl).mpr (Or.inr ⟨o,tensor3 V o,
      normalize triAdd (tensor3 V) o,ho,hv,?_⟩)
    intro x
    rw [Six.normalize, hl.comm o (triAdd o x), hl.comm o x, hl.cancel, mul_div_cancel₀ _ ho]
  constructor
  · exact (funext (section_eq V)) ▸ h0.pull sectionMap section_add
  · rcases o with ⟨⟨a,x⟩,y,ξ⟩
    obtain ⟨x,rfl⟩ := (blocks L).surjective x
    obtain ⟨y,rfl⟩ := (blocks L).surjective y
    obtain ⟨z,rfl⟩ := (labels L).surjective ξ
    refine ⟨(a,z), fun hz => ho ?_⟩
    change amplitudes V (a,blocks L x) (blocks L y) (labels L z) = 0
    rw [decode, hz, zero_mul]

end StabilizerRank.BFG
