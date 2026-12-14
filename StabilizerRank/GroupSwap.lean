module

public import StabilizerRank.GroupBell
public import StabilizerRank.Encoding

@[expose] public section

/-!
# The common action on the nine swapped pairs

The character induced by the difference of the two error words separates
over the label bits by linearity of the nineteen-bit encoding.
-/

noncomputable section
namespace StabilizerRank.Triangle

open Finset

private def signBit (b : Bool) : ℂ := if b then -1 else 1

private def chBit (a b : Bool) (u : Bool × Bool) :=
  signBit (a && u.1) * signBit (b && u.2)

private def routeBit (a b x z : Bool) : ℂ :=
  if z = (x ^^ b) then signBit (a && x) else 0

private theorem root_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

set_option maxHeartbeats 3200000 in
private theorem bit_swap (a b x y x' y' : Bool) :
    (∑ u : Bool × Bool, chBit a b u * signBit (u.1 && u.2) *
      bellBit u x y * bellBit u x' y') = routeBit a b x y' * routeBit a b y x' := by
  cases a <;> cases b <;> cases x <;> cases y <;> cases x' <;> cases y' <;>
    norm_num [bellBit, Fintype.sum_prod_type, chBit, routeBit, signBit, div_mul_div_comm,
      ← sq, root_sq] <;> ring_nf <;> norm_num [inv_pow, root_sq]

private def ch (w : Bits 19) (ξ : Encoding.Label) : ℂ := walsh (Encoding.D ξ) w

private theorem ch_add (w : Bits 19) (ξ ζ : Encoding.Label) :
    ch w (Encoding.addLabels ξ ζ) = ch w ξ * ch w ζ := by
  unfold ch
  rw [Encoding.D_add]
  exact walsh_flipWord _ _ _

private theorem ch_zero (w : Bits 19) : ch w (fun _ => (false,false)) = 1 := by
  let z : Encoding.Label := fun _ => (false,false)
  have h : ch w z = ch w z * ch w z := ch_add w z z
  exact h.trans (walsh_mul_self _ _)

private def isoBit (i : Fin 9) (u : Bool × Bool) : Encoding.Label :=
  fun j => if j = i then u else (false,false)

private theorem ch_prod (w : Bits 19) (ξ : Encoding.Label) :
    ch w ξ = ∏ i, ch w (isoBit i (ξ i)) := by
  let select (S : Finset (Fin 9)) : Encoding.Label := fun i =>
    if i ∈ S then ξ i else (false,false)
  have h (S : Finset (Fin 9)) :
      ch w (select S) = ∏ i ∈ S, ch w (isoBit i (ξ i)) := by
    induction S using Finset.induction_on with
    | empty => simp [select, ch_zero]
    | @insert i S hi ih =>
      have he : select (insert i S) = Encoding.addLabels (isoBit i (ξ i)) (select S) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [select, isoBit, Encoding.addLabels, hi]
        · simp [select, isoBit, Encoding.addLabels, hj]
      rw [prod_insert hi, he, ch_add, ih]
  simpa [select] using h univ

private theorem ch_sign (w : Bits 19) (ξ : Encoding.Label) :
    ∃ a : Bool, ch w ξ = signBit a := by
  have hs : (ch w ξ - 1)*(ch w ξ + 1) = 0 := by
    rw [sub_mul, mul_add, mul_one, one_mul, show ch w ξ * ch w ξ = 1 from walsh_mul_self _ _]
    ring
  rcases mul_eq_zero.mp hs with h|h
  · exact ⟨false, sub_eq_zero.mp h⟩
  · exact ⟨true, eq_neg_of_add_eq_zero_left h⟩

private theorem ch_single (w : Bits 19) (i : Fin 9) :
    ∃ a b : Bool, ∀ u, ch w (isoBit i u) = chBit a b u := by
  obtain ⟨a, ha⟩ := ch_sign w (isoBit i (true,false))
  obtain ⟨b, hb⟩ := ch_sign w (isoBit i (false,true))
  refine ⟨a, b, ?_⟩
  rintro ⟨_|_, _|_⟩
  · have he : isoBit i (false,false) = fun _ => (false,false) := by funext j; simp [isoBit]
    rw [he, ch_zero]
    simp [chBit,signBit]
  · rw [hb]
    simp [chBit,signBit]
  · rw [ha]
    simp [chBit,signBit]
  · have he : isoBit i (true,true) =
        Encoding.addLabels (isoBit i (true,false)) (isoBit i (false,true)) := by
      funext j
      by_cases hj : j = i <;> simp [isoBit, Encoding.addLabels, hj]
    rw [he, ch_add, ha, hb]
    simp [chBit]

private theorem quad_prod (n : ℕ) (ξ : Encoding.Labels n) :
    signBit (Encoding.quad n ξ) = ∏ i, signBit ((ξ i).1 && (ξ i).2) := by
  induction n with
  | zero => simp [Encoding.quad, signBit]
  | succ n ih =>
    have ht := ih (Fin.tail ξ)
    change signBit (Encoding.quad n (Fin.tail ξ)) =
      ∏ i : Fin n, signBit ((ξ i.succ).1 && (ξ i.succ).2) at ht
    rw [Encoding.quad, Fin.prod_univ_succ, ← ht]
    cases (ξ 0).1 && (ξ 0).2 <;> cases Encoding.quad n (Fin.tail ξ) <;> simp [signBit]

theorem groupSwap (w : Bits 19) :
    ∃ f g : Bits 9 → Bits 9 → ℂ, ∀ x y x' y' : Bits 9,
      (∑ ξ : Encoding.Label, walsh (Encoding.D ξ) w *
        (if Encoding.Q ξ then (-1:ℂ) else 1) * groupBell ξ x y * groupBell ξ x' y') =
      f x y' * g y x' := by
  choose a b hab using ch_single w
  let f (x z : Bits 9) := ∏ i, routeBit (a i) (b i) (x i) (z i)
  refine ⟨f, f, ?_⟩
  intro x y x' y'
  change (∑ ξ : Encoding.Label, ch w ξ * signBit (Encoding.quad 9 ξ) *
    groupBell ξ x y * groupBell ξ x' y') = _
  have hp (ξ : Encoding.Label) : ch w ξ = ∏ i, chBit (a i) (b i) (ξ i) := by
    rw [ch_prod]
    simp_rw [hab]
  simp only [hp, quad_prod, groupBell, f, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin 9 => Bool × Bool)
    (fun i u => chBit (a i) (b i) u * signBit (u.1 && u.2) *
      bellBit u (x i) (y i) * bellBit u (x' i) (y' i))]
  simp_rw [bit_swap]

end StabilizerRank.Triangle
