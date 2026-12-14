module

public import StabilizerRank.SixDefs
public import StabilizerRank.SourceDefs
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Multiplicative identities for the local phases and the Bell amplitudes. -/
noncomputable section
namespace StabilizerRank.Six
open Encoding Model Triangle Source
variable {A B : Type} {a : A → A → A}

/-- The bilinear polar factor cancels against the sixth power on the diagonal. -/
theorem pure_polar (a : A → A → A) (v : A → ℂ) (χ : A → A → ℂ)
    (hv : ∀ x y, v (a x y) = v x * v y * χ x y)
    (hc : ∀ x y z, χ (a x y) z = χ x z * χ y z)
    (hd : ∀ z, v z ^ 6 * χ z z = 1) : Pure a v := by
  intro x
  have hχ (z : A) : (∏ i, χ (x i) z) = χ (total a x) z := by
    simp [Fin.prod_univ_succ, total, hc, mul_assoc]
  simp only [hv, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, hχ, mul_assoc, hd, mul_one]

theorem pure_bicharacter (a : A → A → A) (b : B → B → B)
    (χ : A → B → ℂ) (hl : ∀ x y z, χ (a x y) z = χ x z * χ y z)
    (hr : ∀ x y z, χ x (b y z) = χ x y * χ x z)
    (hs : ∀ x y, χ x y * χ x y = 1) :
    Pure (prodAdd a b) (fun x => χ x.1 x.2) := by
  refine pure_polar _ _ (fun x y => χ x.1 y.2 * χ y.1 x.2) ?_ ?_ ?_
  · intro x y
    simp only [prodAdd, hl, hr]
    ring
  · intro x y z
    simp only [prodAdd, hl, hr]
    ring
  · intro z
    rw [hs, mul_one, show 6 = 2*3 by rfl, pow_mul, sq, hs, one_pow]

theorem pure_product {I : Type} [Fintype I] (f : I → A → ℂ)
    (hf : ∀ i, Pure a (f i)) : Pure a (fun x => ∏ i, f i x) := by
  intro x
  rw [Finset.prod_comm]
  conv_rhs => rw [Finset.prod_comm]
  exact Finset.prod_congr rfl (fun i _ => hf i x)

private def sign (x y : Bool) : ℂ := if x && y then -1 else 1

private theorem sign_xor (x y z : Bool) : sign (x ^^ y) z = sign x z * sign y z := by
  cases x <;> cases y <;> cases z <;> simp [sign]

private theorem pure_sign : Pure (prodAdd xor xor) (fun x => sign x.1 x.2) := by
  apply pure_bicharacter xor xor sign sign_xor
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [sign]
  · intro x y
    cases x <;> cases y <;> simp [sign]

private theorem pure_single_beta : Pure xor (fun b => if b then -Complex.I else 1) := by
  refine pure_polar _ _ sign ?_ sign_xor ?_
  · intro x y
    cases x <;> cases y <;> simp [sign, ← sq, Complex.I_sq]
  · intro z
    cases z <;> simp [sign]
    rw [show 6 = 2*3 by rfl, pow_mul, neg_sq, Complex.I_sq]
    norm_num

theorem pure_beta {P : ℕ} : Pure addBits (@beta P) := by
  unfold beta
  refine pure_product (fun i : Fin P => fun x : Bits P => if x i then -Complex.I else 1) ?_
  intro i
  exact pure_single_beta.pull (fun x : Bits P => x i) (fun _ _ => rfl)

private theorem pure_iszero : Pure xor (fun b => if b then (0:ℂ) else 1) := by
  intro x
  have h : (∀ i, (x i ^^ total xor x) = false) ↔ (∀ i, x i = false) := by
    constructor
    · intro he
      have hu (i : Fin 6) : x i = total xor x := by
        have h := he i
        cases h₁ : x i <;> cases h₂ : total xor x <;> simp_all
      have hx : total xor x = false := by
        conv_lhs => unfold total
        rw [hu 0, hu 1, hu 2, hu 3, hu 4, hu 5]
        simp
      exact fun i => (hu i).trans hx
    · intro he i
      simp [total, he]
  have aux (f : Fin 6 → Bool) :
      (∏ i, if f i then (0:ℂ) else 1) = if ∀ i, f i = false then 1 else 0 := by
    split
    · rename_i he
      simp [he]
    · rename_i he
      push Not at he
      obtain ⟨i,hi⟩ := he
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  rw [aux (fun i => x i ^^ total xor x), aux x]
  simp only [h]

private theorem pure_bellBit :
    Pure (prodAdd (prodAdd xor xor) (prodAdd xor xor))
      (fun z => bellBit z.1 z.2.1 z.2.2) := by
  let t := prodAdd (prodAdd xor xor) (prodAdd xor xor)
  have hsi : Pure t (fun z => sign z.2.1 z.1.2) :=
    pure_sign.pull (b:=t) (fun z => (z.2.1,z.1.2)) (fun _ _ => rfl)
  have hz : Pure t (fun z => if z.2.2 ^^ (z.2.1 ^^ z.1.1) then (0:ℂ) else 1) := by
    refine pure_iszero.pull (b:=t) (fun z => z.2.2 ^^ (z.2.1 ^^ z.1.1)) ?_
    intro x y
    have he : ∀ r s u v w z : Bool, ((r ^^ s) ^^ ((u ^^ v) ^^ (w ^^ z))) =
        ((r ^^ (u ^^ w)) ^^ (s ^^ (v ^^ z))) := by decide
    exact he _ _ _ _ _ _
  have hc : Pure t (fun _ => (Real.sqrt 2 : ℂ)⁻¹) := fun _ => rfl
  have hb : (fun z : (Bool × Bool) × Bool × Bool => bellBit z.1 z.2.1 z.2.2) =
      fun z => (if z.2.2 ^^ (z.2.1 ^^ z.1.1) then (0:ℂ) else 1) *
        sign z.2.1 z.1.2 * (Real.sqrt 2 : ℂ)⁻¹ := by
    funext z
    rcases z with ⟨⟨s,t⟩,x,y⟩
    cases s <;> cases t <;> cases x <;> cases y <;> simp [bellBit, sign, div_eq_mul_inv]
  rw [hb]
  exact (hz.mul hsi).mul hc

theorem pure_quadratic {k : ℕ} (G : Generator k) :
    Pure (prodAdd (· + ·) addXi) (fun z => quadraticSign G z.1 z.2) :=
  pure_bicharacter (· + ·) addXi (quadraticSign G)
    (quadraticSign_add_left G) (quadraticSign_add_right G) (fun _ _ => walsh_mul_self _ _)

theorem pure_bell {h L : ℕ} :
    Pure (@triAdd h L) (fun x => bellAmplitude x.2.2 x.1.2 x.2.1) := by
  unfold bellAmplitude
  refine pure_product (a:=@triAdd h L) (fun j : Fin L =>
    fun z => ∏ i : Fin 9, bellBit (z.2.2 j i) (z.1.2 j i) (z.2.1 j i)) ?_
  intro j
  refine pure_product (a:=@triAdd h L) (fun i : Fin 9 =>
    fun z => bellBit (z.2.2 j i) (z.1.2 j i) (z.2.1 j i)) ?_
  intro i
  exact pure_bellBit.pull (b:=@triAdd h L)
    (fun z => (z.2.2 j i,z.1.2 j i,z.2.1 j i)) (fun _ _ => rfl)

end StabilizerRank.Six
