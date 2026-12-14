module

public import StabilizerRank.CodeDefs

@[expose] public section

/-!
# Limitation of summing costs for ideal control differences

This bounds the coefficient available from a particular estimate.
It gives no upper bound on the true stabilizer rank.
-/

noncomputable section
namespace StabilizerRank.MethodLimit

open Finset
variable {h q : ℕ} {x : ℝ}

def y (x : ℝ) : ℝ := Real.sqrt (1 - x^2)
def width (x : ℝ) : ℝ := 2 * (x + y x)
def B (x : ℝ) : ℝ := ((1-x)/(1+x)) * (2*(1-y x)/width x)

theorem width_pos (hx : 0 < x) : 0 < width x := by unfold width y; positivity

theorem y_lt_one (hx : 0 < x) (hu : x < 1) : y x < 1 := by
  have hs : y x ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  nlinarith

/-- Positive-polynomial verification equivalent to the bound on the
denominator after the substitution in §8.1. -/
private theorem quartic {v : ℝ} (hv : 0 < v) :
    54*v^2 < (1+2*v)^2 * (1+4*v+2*v^2) := by
  have hid : (1+2*v)^2 * (1+4*v+2*v^2) - 54*v^2 =
      (1 - 2.8*v^2)^2 + 8*v*(1-1.7*v)^2 +
      0.8*v^2 + 0.88*v^3 + 0.16*v^4 := by ring
  rw [← sub_pos, hid]
  positivity

theorem B_lt (hx : 0 < x) (hu : x < 1) : B x < 1/27 := by
  have hx' := sub_pos.mpr hu
  have hy : 0 ≤ y x := Real.sqrt_nonneg _
  have hs : y x ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  have ht : 0 < x + y x - 1 := by
    have h : 1 - x < y x := by nlinarith
    linarith
  let v := (x+y x-1)/(2*(1-x))
  have hv : 0 < v := div_pos ht (by positivity)
  have ht₁ : 2*v*(1-x) = x+y x-1 := by unfold v; field_simp
  have ht₂ : 1-y x = 2*v^2*(1-x) := by
    unfold v
    field_simp
    nlinarith only [hs]
  have h₁ : 1+x = (1+2*v)^2 * (1-x) := by linarith only [ht₁, ht₂]
  have h₂ : x+y x = (1+4*v+2*v^2) * (1-x) := by linarith only [ht₁, ht₂]
  rw [B, width, div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by norm_num)]
  rw [h₁, h₂, ht₂]
  linarith only [mul_lt_mul_of_pos_right (quartic hv) (sq_pos_of_pos hx')]

theorem per_input_lt (hx : 0 < x) (hu : x < 1) : B x * (9/19) < 1/54 := by
  linarith only [B_lt hx hu]

abbrev Controls (h : ℕ) := Fin h → ZMod 2

/-- A linear swap indicator is either zero or balanced over control words. -/
theorem mean_bit (f : Controls h → ZMod 2) (hf : ∀ u v, f (u+v) = f u + f v) :
    (∑ u, if f u ≠ 0 then (1:ℝ) else 0) ≤ (2:ℝ)^h / 2 := by
  by_cases hz : ∀ u, f u = 0
  · simp only [hz, ne_eq, not_true_eq_false, ite_false, sum_const_zero]
    positivity
  push Not at hz
  obtain ⟨v,hv⟩ := hz
  have hbit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hv' := (hbit _).resolve_left hv
  let b (u : Controls h) : ℝ := if f u ≠ 0 then 1 else 0
  have hp (u : Controls h) : b u + b (u+v) = 1 := by
    have h₂ : (1:ZMod 2) + 1 = 0 := by decide
    rcases hbit (f u) with hu|hu <;> simp [b, hf, hv', hu, h₂]
  have hr : (∑ u, b (u+v)) = ∑ u, b u := Equiv.sum_comp (Equiv.addRight v) b
  have he : (∑ u, b u) + (∑ u, b u) = 2^h := by
    calc
      _ = (∑ u, b u) + ∑ u, b (u+v) := by rw [hr]
      _ = _ := by
        rw [← sum_add_distrib]
        simp [hp, Controls, ZMod.card]
  change (∑ u, b u) ≤ _
  linarith only [he]

theorem mean_swaps (G : Fin h → Fin q → ZMod 2) :
    (∑ u, (wordWeight (encodeRow G u):ℝ)) ≤ (2:ℝ)^h * (q/2:ℝ) := by
  have hw (u : Controls h) : (wordWeight (encodeRow G u):ℝ) =
      ∑ i : Fin q, if encodeRow G u i ≠ 0 then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp [wordWeight]
  simp_rw [hw]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : Fin q, (2:ℝ)^h / 2 := by
      apply sum_le_sum
      intro i _
      apply mean_bit (fun u => encodeRow G u i)
      intro u v
      simp [encodeRow, add_smul, sum_add_distrib]
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- An equivalent finite Jensen estimate obtained from the tangent
`exp(t) ≥ t+1` at the common upper bound on the mean swap count. -/
theorem jensen (G : Fin h → Fin q → ZMod 2) {a : ℝ} (ha : 0 ≤ a) :
    (2:ℝ)^((h:ℝ) - a*(q/2)) ≤ ∑ u, (2:ℝ)^(-a * (wordWeight (encodeRow G u):ℝ)) := by
  let t (u : Controls h) := Real.log 2 * (a * (q/2 - (wordWeight (encodeRow G u):ℝ)))
  have hcard : (Fintype.card (Controls h) : ℝ) = 2^h := by
    simp [Controls, ZMod.card]
  have ht : 0 ≤ ∑ u, t u := by
    unfold t
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_sub_distrib, sum_const, card_univ,
      nsmul_eq_mul, hcard]
    exact mul_nonneg (Real.log_nonneg (by norm_num)) (mul_nonneg ha (sub_nonneg.mpr (mean_swaps G)))
  have hb : (2:ℝ)^h ≤ ∑ u, Real.exp (t u) := by
    refine le_trans ?_ (sum_le_sum (s := univ) (fun u _ => Real.add_one_le_exp (t u)))
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hcard, mul_one]
    exact le_add_of_nonneg_left ht
  rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_natCast, mul_comm]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (2:ℝ)^(-(a*(q/2))))).trans_eq ?_
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    ← Real.exp_add]
  unfold t
  congr 1
  ring

def ratio (x : ℝ) (w : ℕ) : ℝ := (2:ℝ)^(-4*(1-y x)*w/width x)

theorem control_lt (G : Fin h → Fin q → ZMod 2) (hx : 0 < x) (hu : x < 1)
    (hsum : (∑ u ∈ univ.erase 0, ratio x (wordWeight (encodeRow G u))) < 1) :
    (h:ℝ) < 2*(1-y x)*q/width x + 1 := by
  have hz : ratio x (wordWeight (encodeRow G 0)) = 1 := by
    simp [encodeRow, wordWeight, ratio]
  have hs : (∑ u, ratio x (wordWeight (encodeRow G u))) < 2 := by
    rw [← sum_erase_add _ _ (mem_univ 0), hz]
    linarith
  have ha : 0 ≤ 4*(1-y x)/width x :=
    div_nonneg (mul_nonneg (by norm_num) (sub_pos.mpr (y_lt_one hx hu)).le) (width_pos hx).le
  have hj := jensen G ha
  have hr (w : ℕ) :
      (2:ℝ)^(-(4*(1-y x)/width x)*(w:ℝ)) = ratio x w := by
    unfold ratio
    congr 1
    ring
  simp_rw [hr] at hj
  have he : (2:ℝ)^((h:ℝ) - 4*(1-y x)/width x * (q/2)) < (2:ℝ)^(1:ℝ) :=
    (hj.trans_lt hs).trans_eq (Real.rpow_one _).symm
  have le := (Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp he
  rw [show 4*(1-y x)/width x * (q/2) = 2*(1-y x)*q/width x by ring] at le
  linarith only [le]

theorem ideal_ratio (x : ℝ) (q h w : ℕ) :
    (2:ℝ)^(((2*(h:ℝ) + 4*(q - (w:ℝ)) + 4*y x*w) - (4*q + 2*h))/width x) =
      ratio x w := by
  unfold ratio
  congr 1
  ring

/-- The additive term accounts for the zero control. The coefficient of
input length in this method is strictly below one fifty-fourth. -/
theorem exponent_cap (G : Fin h → Fin q → ZMod 2) (hx : 0 < x) (hu : x < 1)
    (hsum : (∑ u ∈ univ.erase 0, ratio x (wordWeight (encodeRow G u))) < 1)
    {N : ℕ} (hn : 19*(q:ℝ) ≤ 9*N) :
    (1-x)/(1+x) * h < (N:ℝ)/54 + (1-x)/(1+x) := by
  have h₀ := mul_lt_mul_of_pos_left (control_lt G hx hu hsum)
    (show 0 < (1-x)/(1+x) from div_pos (sub_pos.mpr hu) (by positivity))
  have he : (1-x)/(1+x) * (2*(1-y x)*q/width x + 1) =
      B x * q + (1-x)/(1+x) := by unfold B; ring
  rw [he] at h₀
  linarith only [h₀, hn, mul_le_mul_of_nonneg_right (B_lt hx hu).le
    (Nat.cast_nonneg (α := ℝ) q), Nat.cast_nonneg (α := ℝ) q]

end StabilizerRank.MethodLimit
