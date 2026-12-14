module

public import StabilizerRank.SamplingLayout
public import StabilizerRank.SamplingEta

@[expose] public section

/-!
# Weighted sampling for the postselection amplitudes

The permutation is uniform over the entire register. Signs are handled
separately by Walsh orthogonality. No conditioning on success is used.
-/
noncomputable section
namespace StabilizerRank.Sampling

open Finset
variable {n m P S : ℕ}

/-- The normalized Bell and plus-bra ratios on the discarded positions. -/
def eta (l : Layout n m P S) (e : Bits n) : ℂ :=
  (∏ i : Fin P, if ((split l e).2.1 i).1 = ((split l e).2.1 i).2 then (1:ℂ) else 0) *
    ∏ i : Fin S, singleRatio ((split l e).2.2 i)

theorem eta_zero (l : Layout n m P S) : eta l (zeroWord n) = 1 := by
  have h : split l (zeroWord n) =
      (zeroWord m, (fun _ : Fin P => (false,false)), zeroWord S) := rfl
  rw [eta, h]
  simp [zeroWord]

theorem norm_eta_sq (l : Layout n m P S) (e : Bits n) :
    ‖eta l e‖ ^ 2 = projection l SamplingBounds.u e := by
  rw [eta, norm_mul, mul_pow, norm_prod, norm_prod, ← Finset.prod_pow, ← Finset.prod_pow,
      projection]
  simp only [singleRatio_sq]
  congr 1
  apply prod_congr rfl
  intro i _
  split <;> simp

theorem norm_eta_le (l : Layout n m P S) (e : Bits n) : ‖eta l e‖ ≤ 1 := by
  have h := projection_le_one l e
  rw [← norm_eta_sq] at h
  nlinarith

theorem sampling_moment (l : Layout n m P S) (A : Finset (Fin m)) {p : ℝ}
    (hn : 0 < n) (hp : 0 < p) (hA : (A.card:ℝ) = p * m)
    (hP : (P:ℝ) = 0.245 * m) (hS : (S:ℝ) = 0.01 * m) (e : Bits n) :
    OneMoment (fun π : Equiv.Perm (Fin n) => projection l SamplingBounds.u (e ∘ π))
      (fun π => boost l A p (e ∘ π)) ((n:ℝ)+1) (((n:ℝ)+1) * Real.exp (-0.015*m)) := by
  obtain ⟨hd,hd'⟩ := density_bounds hn e
  rcases le_or_gt (density e) 0.05 with h | h
  · left
    refine (uniform_permutation_bound hn e
      (fun x => projection l SamplingBounds.u x * boost l A p x)
      (fun x => mul_nonneg (projection_nonneg l x) (boost_nonneg l A hp x))).trans ?_
    rw [generating]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact mul_le_of_le_one_right (by positivity)
      (SamplingBounds.light hd h hp (Nat.cast_nonneg _) hA hP hS)
  · right
    refine (uniform_permutation_bound hn e (projection l SamplingBounds.u)
      (projection_nonneg l)).trans ?_
    rw [unweighted]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (SamplingBounds.heavy h hd' (Nat.cast_nonneg _) hP hS)
      (by positivity)

theorem eta_moment (l : Layout n m P S) (A : Finset (Fin m)) {p : ℝ}
    (hn : 0 < n) (hp : 0 < p) (hA : (A.card:ℝ) = p * m)
    (hP : (P:ℝ) = 0.245 * m) (hS : (S:ℝ) = 0.01 * m) (e : Bits n) :
    OneMoment (fun π : Equiv.Perm (Fin n) => ‖eta l (e ∘ π)‖ ^ 2)
      (fun π => boost l A p (e ∘ π)) ((n:ℝ)+1) (((n:ℝ)+1) * Real.exp (-0.015*m)) := by
  simp only [norm_eta_sq]
  exact sampling_moment l A hn hp hA hP hS e

end StabilizerRank.Sampling
