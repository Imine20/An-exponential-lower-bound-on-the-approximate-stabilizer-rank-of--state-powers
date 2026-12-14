module

public import StabilizerRank.Blocks
public import StabilizerRank.EncodingDefs

@[expose] public section

/-!
# Tripartite resources and restriction in computational coordinates

A block of local pure factors can be included in a local linear map by
evaluating the map on that block first. The shared indices left in the
three arrays are exactly the EPR and GHZ labels.
-/
noncomputable section
namespace StabilizerRank.Triangle
open scoped ComplexConjugate

structure Resources where
  a : ℕ
  b : ℕ
  c : ℕ
  ab : ℕ
  ac : ℕ
  bc : ℕ
  g : ℕ

variable {q h L : ℕ} {A : Type}

def Resources.Fits (R : Resources) (q h : ℕ) : Prop :=
  R.a + R.ab + R.ac + R.g ≤ q+h ∧
  R.b + R.ab + R.bc + R.g ≤ q ∧
  R.c + R.ac + R.bc + R.g ≤ 2*q

def Resources.cost (R : Resources) : ℝ :=
  2 * 0.56 * R.ab + R.ac + R.bc + (1 + 0.56) * R.g

def Resources.price (R : Resources) (q h : ℕ) : ℝ :=
  (2 : ℝ) ^ ((R.cost - (2 * q + 0.56 * h)) / (1 + 0.56))

theorem cost_le {R : Resources} (hr : R.Fits q h) :
    R.cost ≤ (2:ℝ) * q + 0.56 * h := by
  obtain ⟨ha,hb,hc⟩ := hr
  have ha' : (R.a:ℝ) + R.ab + R.ac + R.g ≤ (q:ℝ) + h := by exact_mod_cast ha
  have hb' : (R.b:ℝ) + R.ab + R.bc + R.g ≤ (q:ℝ) := by exact_mod_cast hb
  have hc' : (R.c:ℝ) + R.ac + R.bc + R.g ≤ 2 * (q:ℝ) := by exact_mod_cast hc
  unfold Resources.cost
  linarith only [ha', hb', hc', Nat.cast_nonneg (α:=ℝ) R.a,
    Nat.cast_nonneg (α:=ℝ) R.b, Nat.cast_nonneg (α:=ℝ) R.c]

theorem price_le_one {R : Resources} (hr : R.Fits q h) : R.price q h ≤ 1 := by
  unfold Resources.price
  apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (cost_le hr)) (by norm_num)

/-- Coefficient of |x,y⟩ for (Id ⊗ X^s Z^t)(|00⟩ + |11⟩)/√2. -/
def bellBit (st : Bool × Bool) (x y : Bool) : ℂ :=
  if y = (x ^^ st.1) then (if x && st.2 then -1 else 1) / (Real.sqrt 2 : ℂ) else 0

abbrev Data (L : ℕ) := Fin L → Bits 9
abbrev Label (L : ℕ) := Fin L → Encoding.Label

def bellAmplitude (ξ : Label L) (x y : Data L) : ℂ :=
  ∏ j, ∏ i, bellBit (ξ j i) (x j i) (y j i)

def amplitudes (V : Bell.Column A (Label L)) (a : A × Data L) (b : Data L)
    (ξ : Label L) : ℂ :=
  V (a.1, ξ) * bellAmplitude ξ a.2 b

/-- The column ξ labels C. At the other two sites the data are expressed
in the computational basis, before matching the shared labels. -/
def Restricts (R : Resources) (V : Bell.Column A (Label L)) : Prop :=
  ∃ (X : A × Data L → Bits R.ab → Bits R.ac → Bits R.g → ℂ)
    (Y : Data L → Bits R.ab → Bits R.bc → Bits R.g → ℂ)
    (Z : Label L → Bits R.ac → Bits R.bc → Bits R.g → ℂ),
    ∀ a b ξ, amplitudes V a b ξ =
      ∑ ab, ∑ ac, ∑ bc, ∑ g, X a ab ac g * Y b ab bc g * Z ξ ac bc g

def Realizable (q h : ℕ) (V : Bell.Column A (Label L)) : Prop :=
  ∃ R : Resources, R.Fits q h ∧ Restricts R V

theorem bound {V : Bell.Column A (Label L)} (hV : Realizable q h V)
    {f : Bell.Column A (Label L) → ℝ}
    (hmono : ∀ R W, Restricts R W → f W ≤ R.price q h) : f V ≤ 1 := by
  obtain ⟨R,hR,hr⟩ := hV
  exact (hmono R V hr).trans (price_le_one hR)

/-- Conjugation preserves the representation: each local array is conjugated.
No symmetry assumption on a spectral system is needed. -/
def conjugate (V : Bell.Column A (Label L)) : Bell.Column A (Label L) :=
  WithLp.toLp 2 (fun i => conj (V i))

theorem conj_bellAmplitude (ξ : Label L) (x y : Data L) :
    conj (bellAmplitude ξ x y) = bellAmplitude ξ x y := by
  simp [bellAmplitude, bellBit, apply_ite]

theorem Restricts.conjugate {R : Resources} {V : Bell.Column A (Label L)}
    (hr : Restricts R V) : Restricts R (conjugate V) := by
  obtain ⟨X,Y,Z,he⟩ := hr
  refine ⟨(fun a t u w => conj (X a t u w)), (fun b t v w => conj (Y b t v w)),
    (fun ξ u v w => conj (Z ξ u v w)), ?_⟩
  intro a b ξ
  simpa only [amplitudes, Triangle.conjugate, WithLp.ofLp_toLp, map_mul, map_sum,
    conj_bellAmplitude] using congrArg (conj : ℂ → ℂ) (he a b ξ)

theorem Realizable.conjugate {V : Bell.Column A (Label L)} (hv : Realizable q h V) :
    Realizable q h (conjugate V) := by
  obtain ⟨R,hR,hr⟩ := hv
  exact ⟨R,hR,hr.conjugate⟩

theorem realizable_zero : Realizable q h (0 : Bell.Column A (Label L)) := by
  refine ⟨⟨0,0,0,0,0,0,0⟩, by simp [Resources.Fits], ?_⟩
  refine ⟨(fun _ _ _ _ => 0), (fun _ _ _ _ => 0), (fun _ _ _ _ => 0), ?_⟩
  simp [amplitudes]

end StabilizerRank.Triangle
