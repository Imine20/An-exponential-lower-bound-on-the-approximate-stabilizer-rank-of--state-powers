module

public import StabilizerRank.BFGDefs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace StabilizerRank.BFG

variable {n : ℕ}

def symp (u v : Z n) : ZMod 2 := dotProduct u.1 v.2 + dotProduct u.2 v.1
abbrev anti (u v : Z n) : Prop := symp u v = 1

theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

def pm (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

theorem pm_add (a b : ZMod 2) : pm (a+b) = pm a * pm b := by
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;>
    simp [pm, show (1:ZMod 2)+1 = 0 by decide]

theorem sign_dot (z x : Q n) : sign z x = pm (dotProduct z x) := by
  have aux (s : Finset (Fin n)) : (∏ i ∈ s, pm (z i * x i)) = pm (∑ i ∈ s, z i * x i) := by
    induction s using Finset.induction_on with
    | empty => simp [pm]
    | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, pm_add]
  rw [dotProduct, ← aux]
  apply Finset.prod_congr rfl
  intro i _
  rcases bit_cases (x i) with hx|hx <;> rcases bit_cases (z i) with hz|hz <;> simp [pm,hx,hz]

theorem sign_add_right (z x y : Q n) : sign z (x+y) = sign z x * sign z y := by
  simp only [sign_dot, dotProduct_add, pm_add]

theorem sign_comm (z x : Q n) : sign z x = sign x z := by
  rw [sign_dot, sign_dot, dotProduct_comm]

theorem sign_self (z x : Q n) : sign z x * sign z x = 1 := by
  rw [sign_dot, pm]
  split <;> simp

theorem pauli_mul (z w : Z n) : pauli z * pauli w = sign w.2 z.1 • pauli (z+w) := by
  ext x y
  simp only [Matrix.mul_apply, pauli, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add,
    add_assoc]
  simp only [mul_ite, mul_zero]
  split
  · rw [sign_add_right, sign_comm (z.2+w.2), sign_add_right, sign_comm x z.2, sign_comm x w.2]
    ring
  · rfl

theorem pauli_zero : pauli (0 : Z n) = 1 := by
  ext x y
  simp [pauli, Matrix.one_apply, eq_comm, sign]

theorem symp_swap (u v : Z n) : symp u v = symp v u := by
  rw [symp, symp, dotProduct_comm u.1, dotProduct_comm u.2, add_comm]

theorem symp_add (u v w : Z n) : symp (u+v) w = symp u w + symp v w := by
  simp only [symp, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

theorem symp_add_right (u v w : Z n) : symp u (v+w) = symp u v + symp u w := by
  rw [symp_swap, symp_add, symp_swap v, symp_swap w]

theorem bit_twice (x : ZMod 2) : x+x = 0 := by revert x; decide

theorem z_twice (u : Z n) : u+u = 0 := by
  ext i <;> exact bit_twice _

@[simp] theorem symp_self (u : Z n) : symp u u = 0 := by
  rw [symp, dotProduct_comm, bit_twice]

theorem dual_exists {u : Z n} (h : u ≠ 0) : ∃ v, symp u v = 1 := by
  by_cases ha : u.1 = 0
  · have hb : u.2 ≠ 0 := fun hz => h (Prod.ext ha hz)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
    exact ⟨(Pi.single i 1,0), by simp [symp,(bit_cases (u.2 i)).resolve_left hi]⟩
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    exact ⟨(0,Pi.single i 1), by simp [symp,(bit_cases (u.1 i)).resolve_left hi]⟩

end StabilizerRank.BFG
