module

public import StabilizerRank.SixDefs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-! Binary labels and the unnormalized Bell coefficient matrices. -/
noncomputable section
namespace StabilizerRank.BFG

abbrev Q (n : ℕ) := Fin n → ZMod 2
abbrev Z (n : ℕ) := Q n × Q n

def sign {n : ℕ} (z x : Q n) : ℂ :=
  ∏ i, if x i = 1 ∧ z i = 1 then -1 else 1

def pauli {n : ℕ} (z : Z n) : Matrix (Q n) (Q n) ℂ :=
  Matrix.of fun x y => if y = x + z.1 then sign z.2 x else 0

def bitEquiv : ZMod 2 ≃ Bool where
  toFun z := decide (z = 1)
  invFun b := if b then 1 else 0
  left_inv := by intro z; exact (by decide : ∀ x : ZMod 2, (if decide (x = 1) then (1:ZMod 2) else 0) = x) z
  right_inv := by intro b; cases b <;> decide

def qBits (n : ℕ) : Q n ≃ Bits n :=
  (Equiv.refl (Fin n)).arrowCongr bitEquiv

theorem bit_add (x y : ZMod 2) : bitEquiv (x+y) = (bitEquiv x ^^ bitEquiv y) :=
  (by decide : ∀ x y : ZMod 2, bitEquiv (x+y) = (bitEquiv x ^^ bitEquiv y)) x y

theorem qBits_add {n : ℕ} (x y : Q n) :
    qBits n (x+y) = Encoding.addBits (qBits n x) (qBits n y) :=
  funext fun i => bit_add (x i) (y i)

end StabilizerRank.BFG
