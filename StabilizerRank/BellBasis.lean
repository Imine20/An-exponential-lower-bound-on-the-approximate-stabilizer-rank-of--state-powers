module

public import StabilizerRank.Triangle

@[expose] public section

/-!
# The Bell expansion and the computational-basis contraction
-/
noncomputable section
namespace StabilizerRank.Triangle

open Finset
open scoped ComplexConjugate

private theorem sqrt_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private def bit (u z : Bool × Bool) := bellBit u z.1 z.2

private theorem bit_orthogonal (u v : Bool × Bool) :
    ∑ z, bit u z * bit v z = if u = v then 1 else 0 := by
  rcases u with ⟨s,t⟩
  rcases v with ⟨s',t'⟩
  cases s <;> cases t <;> cases s' <;> cases t' <;>
    norm_num [bit, bellBit, Fintype.sum_prod_type, div_mul_div_comm, ← sq, sqrt_sq] <;>
    ring_nf <;> norm_num [inv_pow, sqrt_sq]

private theorem bit_complete (u v : Bool × Bool) :
    ∑ z, bit z u * bit z v = if u = v then 1 else 0 := by
  rcases u with ⟨s,t⟩
  rcases v with ⟨s',t'⟩
  cases s <;> cases t <;> cases s' <;> cases t' <;>
    norm_num [bit, bellBit, Fintype.sum_prod_type, div_mul_div_comm, ← sq, sqrt_sq] <;>
    ring_nf <;> norm_num [inv_pow, sqrt_sq]

private theorem product_orthogonal {I J : Type} [DecidableEq I] [Fintype I]
    [Fintype J] [DecidableEq J] {T : J → J → ℂ}
    (h : ∀ u v, ∑ z, T u z * T v z = if u = v then 1 else 0)
    (u v : I → J) :
    ∑ z : I → J, (∏ i, T (u i) (z i)) * (∏ i, T (v i) (z i)) =
      if u = v then 1 else 0 := by
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i t => T (u i) t * T (v i) t)]
  simp_rw [h]
  by_cases huv : u = v
  · simp [huv]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp huv
    rw [ite_eq_right huv]
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

variable {L : ℕ}

def pairRows (x y : Data L) : Label L := fun j i => (x j i, y j i)

def rowsEquiv (L : ℕ) : Label L ≃ Data L × Data L where
  toFun ξ := (fun j i => (ξ j i).1, fun j i => (ξ j i).2)
  invFun z := pairRows z.1 z.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem bell_orthogonal (ξ ζ : Label L) :
    (∑ z : Data L × Data L, bellAmplitude ξ z.1 z.2 * conj (bellAmplitude ζ z.1 z.2)) =
    if ξ = ζ then 1 else 0 := by
  simp only [conj_bellAmplitude]
  rw [← Equiv.sum_comp (rowsEquiv L)]
  exact product_orthogonal (T := fun a b : Encoding.Label => ∏ i, bit (a i) (b i))
    (product_orthogonal bit_orthogonal) ξ ζ

theorem bell_complete (x y x' y' : Data L) :
    (∑ ξ, bellAmplitude ξ x y * conj (bellAmplitude ξ x' y')) =
    if x = x' ∧ y = y' then 1 else 0 := by
  simp only [conj_bellAmplitude]
  have hp : pairRows x y = pairRows x' y' ↔ x = x' ∧ y = y' := by
    rw [← (rowsEquiv L).injective.eq_iff]
    change (x,y) = (x',y') ↔ _
    exact Prod.mk.injEq .. |>.to_iff
  simp only [← hp]
  exact product_orthogonal (T := fun a b : Encoding.Label => ∏ i, bit (b i) (a i))
    (product_orthogonal (T := fun a b => bit b a) bit_complete) (pairRows x y) (pairRows x' y')

variable {A : Type} [AddCommGroup A]

/-- The output entries in the four computational bases. The difference
coordinate in Bell.Output is a' - a. -/
def entry (M : Bell.Output A (Label L)) (a : A × Data L) (b : Data L)
    (a' : A × Data L) (b' : Data L) : ℂ :=
  ∑ ξ, M (a'.1 - a.1) (a.1, ξ) * bellAmplitude ξ a.2 b * conj (bellAmplitude ξ a'.2 b')

theorem contract_entry (V U : Bell.Column A (Label L))
    (a : A × Data L) (b : Data L) (a' : A × Data L) (b' : Data L) :
    entry (Bell.contract V U) a b a' b' =
      ∑ ξ, amplitudes V a b ξ * conj (amplitudes U a' b' ξ) := by
  unfold entry
  apply sum_congr rfl
  intro ξ _
  simp only [Bell.contract, WithLp.ofLp_toLp, add_sub_cancel, amplitudes, map_mul]
  ring

theorem identity_entry [Fintype A] [DecidableEq A]
    (a : A × Data L) (b : Data L) (a' : A × Data L) (b' : Data L) :
    entry (Bell.identity A (Label L)) a b a' b' =
      if a = a' ∧ b = b' then 1 else 0 := by
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := a'
  by_cases he : i = j
  · subst j
    simpa [entry, Bell.identity] using bell_complete x b y b'
  · have hd : j-i ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    simp [entry, Bell.identity, hd, he]

end StabilizerRank.Triangle
