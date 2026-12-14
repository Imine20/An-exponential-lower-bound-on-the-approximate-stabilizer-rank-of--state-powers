module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Two finite selection steps

The first selection, in lines 1059–1088, is made among all binary matrices,
including those with nontrivial kernel. The second, in lines 1090–1121,
uses the same code for the spectral estimate and the squared error estimate.
-/

namespace StabilizerRank

/-- We work with an unnormalized finite sum, to avoid a division by the
number of samples. -/
theorem select_le_average {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) {b : ℝ} (h : ∑ i, f i ≤ (Fintype.card Ω : ℝ) * b) :
    ∃ i, f i ≤ b := by
  by_contra hn
  have hlt : (∑ _i : Ω, b) < ∑ i, f i :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun i _ => lt_of_not_ge (fun hi => hn ⟨i, hi⟩))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  exact hlt.not_ge h

/-- One branch simultaneously meets the relative error and spectral bounds.
Here d is the Frobenius norm of the identity, and err is the unnormalized
Frobenius norm of the residual. -/
theorem select_branch {Ω A : Type*} [Fintype Ω] [Nonempty Ω]
    (err : Ω → ℝ) (Q : Ω → A → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hQ : ∀ b a, Q b a ≤ 1 / 4)
    (hE : ∑ b, err b ^ 2 ≤ (Fintype.card Ω : ℝ) * (d ^ 2 / 4)) :
    ∃ b, err b ≤ d / 2 ∧ ∀ a, Q b a ≤ 1 / 4 := by
  obtain ⟨b, hb⟩ := select_le_average (fun b => err b ^ 2) hE
  refine ⟨b, ?_, hQ b⟩
  by_contra! h
  nlinarith only [hb, hd, h]

/-- A first-moment bound on each nonzero control difference suffices for
one code with small total cost and no nonzero kernel word. -/
theorem select_code {G K W : Type*} [Fintype G] [Nonempty G]
    [Fintype K] [Zero K] [DecidableEq K] [Zero W]
    (encode : G → K → W) (cost : W → ℝ) (bound : K → ℝ) {B : ℝ}
    (hcost : ∀ w, 0 ≤ cost w) (hzero : cost 0 = 1)
    (hfirst : ∀ k, k ≠ 0 → ∑ g, cost (encode g k) ≤ (Fintype.card G : ℝ) * bound k)
    (hbudget : ∑ k ∈ Finset.univ.erase 0, bound k ≤ B) (hB : B < 1) :
    ∃ g, (∑ k ∈ Finset.univ.erase 0, cost (encode g k)) ≤ B ∧
      ∀ k, k ≠ 0 → encode g k ≠ 0 := by
  have hm : ∑ g, ∑ k ∈ Finset.univ.erase 0, cost (encode g k) ≤
      (Fintype.card G : ℝ) * B := by
    rw [Finset.sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg _))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k hk => hfirst k (Finset.mem_erase.mp hk).1)
  obtain ⟨g, hg⟩ := select_le_average _ hm
  refine ⟨g, hg, fun k hk hkg => ?_⟩
  have hs : cost (encode g k) ≤ ∑ j ∈ Finset.univ.erase 0, cost (encode g j) :=
    Finset.single_le_sum (fun j _ => hcost (encode g j))
      (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  rw [hkg, hzero] at hs
  exact hB.not_ge (hs.trans hg)

/-- A surjective additive map sends the uniform law to the uniform law.
The conclusion is the identity of expectations after clearing denominators. -/
theorem uniform_additive {G W : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup W] [Fintype W] (f : G → W)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsurj : Function.Surjective f)
    (cost : W → ℝ) :
    (Fintype.card W : ℝ) * (∑ g, cost (f g)) =
      (Fintype.card G : ℝ) * (∑ w, cost w) := by
  have hshift (w : W) : (∑ g, cost (f g + w)) = ∑ g, cost (f g) := by
    obtain ⟨y, rfl⟩ := hsurj w
    exact Fintype.sum_equiv (Equiv.addRight y) _ _ (fun x => congrArg cost (hadd x y).symm)
  have htrans (g : G) : (∑ w, cost (f g + w)) = ∑ w, cost w :=
    Equiv.sum_comp (Equiv.addLeft (f g)) cost
  calc
    _ = ∑ _w : W, ∑ g, cost (f g) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ w : W, ∑ g, cost (f g + w) := Finset.sum_congr rfl (fun w _ => (hshift w).symm)
    _ = ∑ g, ∑ w : W, cost (f g + w) := Finset.sum_comm
    _ = ∑ _g : G, ∑ w, cost w := Finset.sum_congr rfl (fun g _ => htrans g)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Encoding by a matrix represented as its list of rows. -/
def encodeRow {h L : ℕ} (G : Fin h → Fin L → ZMod 2) (k : Fin h → ZMod 2) :
    Fin L → ZMod 2 := ∑ i, k i • G i

/-- For each nonzero k, the word kG is uniform when G ranges over all
binary matrices. This proof makes no claim of joint independence. -/
theorem uniform_encodeRow {h L : ℕ} (k : Fin h → ZMod 2) (hk : k ≠ 0)
    (cost : (Fin L → ZMod 2) → ℝ) :
    (Fintype.card (Fin L → ZMod 2) : ℝ) *
      (∑ G : Fin h → Fin L → ZMod 2, cost (encodeRow G k)) =
      (Fintype.card (Fin h → Fin L → ZMod 2) : ℝ) * (∑ w, cost w) := by
  refine uniform_additive (fun G => encodeRow G k) ?_ ?_ cost
  · intro G H
    simp only [encodeRow, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  · intro w
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    change k i ≠ 0 at hi
    refine ⟨fun j => if j = i then (k i)⁻¹ • w else 0, ?_⟩
    simp [encodeRow, smul_ite, smul_inv_smul₀ hi]

/-- Selection for the actual binary matrix ensemble. The hypothesis on
the cost is a bound on its mean over words, prior to imposing full rank. -/
theorem select_binary_code {h L : ℕ} (cost : (Fin L → ZMod 2) → ℝ) {b B : ℝ}
    (hcost : ∀ w, 0 ≤ cost w) (hzero : cost 0 = 1)
    (hword : ∑ w, cost w ≤ (Fintype.card (Fin L → ZMod 2) : ℝ) * b)
    (hbudget : (∑ _k ∈ (Finset.univ : Finset (Fin h → ZMod 2)).erase 0, b) ≤ B)
    (hB : B < 1) :
    ∃ G : Fin h → Fin L → ZMod 2,
      (∑ k ∈ Finset.univ.erase 0, cost (encodeRow G k)) ≤ B ∧
        ∀ k, k ≠ 0 → encodeRow G k ≠ 0 := by
  apply select_code encodeRow cost (fun _ => b) hcost hzero _ hbudget hB
  intro k hk
  have hpos : (0 : ℝ) < Fintype.card (Fin L → ZMod 2) := Nat.cast_pos.mpr Fintype.card_pos
  apply (mul_le_mul_iff_of_pos_left hpos).mp
  rw [uniform_encodeRow k hk, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hword (Nat.cast_nonneg _)

end StabilizerRank
