module

public import StabilizerRank.Encoding
public import StabilizerRank.Model
public import StabilizerRank.Triangle

@[expose] public section

/-!
# Encoding the controls jointly with the Bell labels

The parity map recovers a full-row-rank control. The phase calculation
retains one local factor at each of A and C. We also check the sign of
the controlled swaps directly on the Bell amplitudes.
-/
noncomputable section
namespace StabilizerRank
namespace Encoding

private theorem quad_product (n : ℕ) (x : Labels n) (c : Bool) :
    (if c && quad n x then (-1:ℂ) else 1) =
      ∏ i, if c && ((x i).1 && (x i).2) then (-1:ℂ) else 1 := by
  induction n with
  | zero => simp [quad]
  | succ n ih =>
    rw [quad, Fin.prod_univ_succ]
    have h := ih (Fin.tail x)
    change (if c && quad n (Fin.tail x) then (-1:ℂ) else 1) =
      ∏ i : Fin n, if c && ((x i.succ).1 && (x i.succ).2) then (-1:ℂ) else 1 at h
    rw [← h]
    cases c <;> cases (x 0).1 && (x 0).2 <;> cases quad n (Fin.tail x) <;> simp

theorem Q_product (x : Label) (c : Bool) :
    (if c && Q x then (-1:ℂ) else 1) =
      ∏ i, if c && ((x i).1 && (x i).2) then (-1:ℂ) else 1 :=
  quad_product 9 x c

end Encoding
namespace Model

variable {k : ℕ}

theorem code_injective {G : Generator k} (hG : Full G) : Function.Injective (code G) := by
  intro a b h
  have hz : ∀ x y : ZMod 2, decide (x ≠ 0) = decide (y ≠ 0) → x = y := by decide
  have he : encodeRow G a = encodeRow G b := funext fun j => hz _ _ (congrFun h j)
  have hsub : encodeRow G (a-b) = encodeRow G a - encodeRow G b := by
    simp only [encodeRow, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  by_contra hab
  exact hG (a-b) (sub_ne_zero.mpr hab) (by rw [hsub, he, sub_self])

theorem written_injective {G : Generator k} (hG : Full G) :
    Function.Injective (fun x : Control k × Xi k => written G x.1 x.2) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  change written G a x = written G b y at h
  have he (j : Fin (L k)) : x j = y j ∧ code G a j = code G b j := by
    apply Encoding.w_injective
    funext i
    rw [← written_apply, ← written_apply, h]
  exact Prod.ext (code_injective hG (funext fun j => (he j).2)) (funext fun j => (he j).1)

def addXi (x y : Xi k) : Xi k := fun j => Encoding.addLabels (x j) (y j)

theorem written_add (G : Generator k) (a b : Control k) (x y : Xi k) :
    written G (a+b) (addXi x y) = Encoding.addBits (written G a x) (written G b y) := by
  funext t
  obtain ⟨⟨j,i⟩,rfl⟩ := (coord k).surjective t
  simp only [Encoding.addBits, written_apply, addXi, code_add, flipWord, Encoding.w_add]

def linearCorrection (x : Xi k) : Bits (L k) := fun j => Encoding.ℓ (x j)

theorem linearCorrection_add (x y : Xi k) :
    linearCorrection (addXi x y) = flipWord (linearCorrection y) (linearCorrection x) := by
  funext j
  exact Encoding.ℓ_add (x j) (y j)

def quadraticSign (G : Generator k) (a : Control k) (x : Xi k) : ℂ :=
  walsh (code G a) (linearCorrection x)

theorem quadraticSign_add_left (G : Generator k) (a b : Control k) (x : Xi k) :
    quadraticSign G (a+b) x = quadraticSign G a x * quadraticSign G b x := by
  rw [quadraticSign, code_add, walsh_flipWord]
  rfl

theorem quadraticSign_add_right (G : Generator k) (a : Control k) (x y : Xi k) :
    quadraticSign G a (addXi x y) = quadraticSign G a x * quadraticSign G a y := by
  rw [quadraticSign, linearCorrection_add, walsh_comm, walsh_flipWord,
    walsh_comm (linearCorrection x), walsh_comm (linearCorrection y)]
  rfl

def controlPhase (G : Generator k) (a : Control k) : ℂ :=
  ∏ j, ω ^ (19 * (code G a j).toNat)

def labelPhase (x : Xi k) : ℂ := ∏ j, phase (Encoding.D (x j))

theorem controlPhase_ne (G : Generator k) (a : Control k) :
    controlPhase G a ≠ 0 := by
  have hω : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_ω]; norm_num)
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ hω

theorem labelPhase_ne (x : Xi k) : labelPhase x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => phase_ne_zero _

theorem phase_written (G : Generator k) (a : Control k) (x : Xi k) :
    phase (written G a x) * quadraticSign G a x =
      controlPhase G a * labelPhase x * swapSign G a x := by
  have hp : phase (written G a x) =
      ∏ j, phase (Encoding.w (x j) (code G a j)) := by
    rw [phase, ← Equiv.prod_comp (coord k), Fintype.prod_prod_type]
    simp only [written_apply, phase]
  rw [hp, quadraticSign, swapSign, controlPhase, labelPhase]
  simp only [walsh, linearCorrection, ← Finset.prod_mul_distrib, ← Bool.and_eq_true]
  apply Finset.prod_congr rfl
  intro j _
  rw [Encoding.phase_formula, mul_comm (phase _)]

theorem φ_from_encoding (G : Generator k) (π : Perm k) (e : Bits (N k))
    (a : Control k) (x : Xi k) :
    φ G π e (a,x) = (phase (written G a x) * walsh (written G a x) (retain π e) *
      quadraticSign G a x) / (controlPhase G a * labelPhase x) := by
  rw [eq_div_iff (mul_ne_zero (controlPhase_ne G a) (labelPhase_ne x)), φ]
  dsimp only
  rw [mul_right_comm (phase _), phase_written]
  ring

theorem swapSign_product (G : Generator k) (a : Control k) (x : Xi k) :
    swapSign G a x = ∏ j, ∏ i,
      if code G a j && ((x j i).1 && (x j i).2) then (-1:ℂ) else 1 := by
  simp only [swapSign, walsh, ← Bool.and_eq_true, Encoding.Q_product]

open Triangle

def swapData (G : Generator k) (a : Control k) (x y : Data (L k)) : Data (L k) :=
  fun j => if code G a j then y j else x j

private theorem swap_bit (c : Bool) (s : Bool × Bool) (x y : Bool) :
    bellBit s (if c then y else x) (if c then x else y) =
      (if c && (s.1 && s.2) then (-1:ℂ) else 1) * bellBit s x y := by
  rcases s with ⟨s,t⟩
  cases c <;> cases s <;> cases t <;> cases x <;> cases y <;> simp [bellBit, neg_div]

theorem controlled_swap (G : Generator k) (a : Control k) (ξ : Xi k)
    (x y : Data (L k)) :
    bellAmplitude ξ (swapData G a x y) (swapData G a y x) =
      swapSign G a ξ * bellAmplitude ξ x y := by
  simp only [bellAmplitude, swapData, ite_apply, swap_bit, Finset.prod_mul_distrib,
    swapSign_product]

end Model
end StabilizerRank
