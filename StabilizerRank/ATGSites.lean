module

public import StabilizerRank.CertificateDefs
public import OAI.NumberTheory.Transcendence.Tensor.Price.Width
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace StabilizerRank.ATG
open OAI.NumberTheory.Transcendence.Tensor

def y : ℝ := Real.sqrt (1 - 0.56 ^ 2)
def A (t : Bool) : Plane := if t then !₂[-0.56, -y] else !₂[0.56, y]
def B (t : Bool) : Plane := if t then !₂[0.56, -y] else !₂[-0.56, y]
def R (t : Bool) : Plane := if t then !₂[-0.36, 0] else !₂[0.36, 0]


theorem y_pos : 0 < y := Real.sqrt_pos.2 (by norm_num)

theorem y_sq : y^2 = 1 - 0.56^2 := Real.sq_sqrt (by norm_num)

private theorem ds (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

@[simp] theorem dist_A (t : Bool) : dist (A t) 0 = 1 := by
  apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
  rw [ds]; cases t <;> norm_num [A, y_sq]

@[simp] theorem dist_B (t : Bool) : dist (B t) 0 = 1 := by
  apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
  rw [ds]; cases t <;> norm_num [B, y_sq]

@[simp] theorem dist_R (t : Bool) : dist (R t) 0 = 0.36 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 0.36)).mp
  rw [ds]; cases t <;> norm_num [R]

@[simp] theorem dist_AB (t : Bool) : dist (A t) (B t) = 2 * 0.56 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 2 * 0.56)).mp
  rw [ds]; cases t <;> norm_num [A, B]

@[simp] theorem dist_AR (t : Bool) :
    dist (A t) (R t) = Real.sqrt (1 - 2 * 0.56 * 0.36 + 0.36^2) := by
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  rw [ds, Real.sq_sqrt (by norm_num)]; cases t <;> norm_num [A, R, y_sq]

@[simp] theorem dist_BR (t : Bool) :
    dist (B (!t)) (R t) = Real.sqrt (1 - 2 * 0.56 * 0.36 + 0.36^2) := by
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  rw [ds, Real.sq_sqrt (by norm_num)]; cases t <;> norm_num [B, R, y_sq]

theorem dist_cross (t : Bool) : dist (B t) (A (!t)) = 2 * y := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (by norm_num) y_pos.le : 0 ≤ 2*y)).mp
  rw [ds]; cases t <;> norm_num [A, B] <;> ring

theorem dist_AA : dist (A false) (A true) = 2 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 2)).mp
  rw [ds]; norm_num [A]; nlinarith [y_sq]

theorem dist_BB : dist (B false) (B true) = 2 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 2)).mp
  rw [ds]; norm_num [B]; nlinarith [y_sq]

theorem quad_width : Width ({A false, B false, A true, B true} : Set Plane) Certificate.W := by
  apply (width_quad _ _ _ _).mono
  have h₀ : dist (B false) (A true) = 2*y := dist_cross false
  have h₁ : dist (B true) (A false) = 2*y := dist_cross true
  rw [dist_AB, dist_AB, h₀, h₁]
  unfold Certificate.W y
  exact le_of_eq (by ring)

end StabilizerRank.ATG
