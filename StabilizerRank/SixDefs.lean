module

public import StabilizerRank.Encoding
public import StabilizerRank.Triangle

@[expose] public section

/-! A six-copy identity for amplitudes, including unnormalized vectors. -/
noncomputable section
namespace StabilizerRank.Six
open Encoding

variable {A B : Type}
def total (add : A → A → A) (x : Fin 6 → A) : A :=
  add (add (x 0) (x 1)) (add (add (x 2) (x 3)) (add (x 4) (x 5)))

def Pure (add : A → A → A) (v : A → ℂ) : Prop :=
  ∀ x : Fin 6 → A, (∏ i, v (add (x i) (total add x))) = ∏ i, v (x i)

structure Laws (add : A → A → A) : Prop where
  comm : ∀ x y, add x y = add y x
  assoc : ∀ x y z, add (add x y) z = add x (add y z)
  cancel : ∀ x y, add (add x y) y = x

def prodAdd (a : A → A → A) (b : B → B → B) (x y : A × B) : A × B :=
  (a x.1 y.1,b x.2 y.2)

def addData {L : ℕ} (x y : Triangle.Data L) : Triangle.Data L := fun j => addBits (x j) (y j)
def addLabel {L : ℕ} (x y : Triangle.Label L) : Triangle.Label L := fun j => addLabels (x j) (y j)

def triAdd {h L : ℕ} := prodAdd (prodAdd (fun a b : Fin h → ZMod 2 => a+b) (@addData L))
  (prodAdd (@addData L) (@addLabel L))

variable {a : A → A → A} {b : B → B → B} {u v : A → ℂ}

theorem Pure.pull (hv : Pure a v) (f : B → A) (hf : ∀ x y, f (b x y) = a (f x) (f y)) :
    Pure b (fun x => v (f x)) := by
  intro x
  simpa only [total, hf] using hv (fun i => f (x i))

theorem Pure.mul (hu : Pure a u) (hv : Pure a v) : Pure a (fun x => u x * v x) := by
  intro x
  rw [Finset.prod_mul_distrib, hu, hv, Finset.prod_mul_distrib]

def reflect {n : ℕ} (t : Fin 6 → Bits n) : Fin 6 → Bits n :=
  fun i => addBits (t i) (total addBits t)

theorem total_reflect {n : ℕ} (t : Fin 6 → Bits n) :
    total addBits (reflect t) = total addBits t := by
  funext j
  have h (x y z : Bool) : ((x ^^ z) ^^ (y ^^ z)) = (x ^^ y) := by
    cases x <;> cases y <;> cases z <;> rfl
  simp only [total, addBits, reflect, h]

theorem reflect_inv {n : ℕ} : Function.Involutive (@reflect n) := by
  intro t
  funext i j
  change ((reflect t i j) ^^ (total addBits (reflect t) j)) = _
  rw [total_reflect]
  simp [reflect, addBits]

theorem Pure.sum {n : ℕ} {f : A × Bits n → ℂ} (hf : Pure (prodAdd a addBits) f) :
    Pure a (fun x => ∑ y, f (x,y)) := by
  intro x
  rw [Fintype.prod_sum (κ := fun _ => Bits n), Fintype.prod_sum (κ := fun _ => Bits n)]
  symm
  refine Fintype.sum_equiv (Equiv.mk reflect reflect reflect_inv reflect_inv) _ _ ?_
  intro t
  exact (hf (fun i => (x i,t i))).symm

end StabilizerRank.Six
