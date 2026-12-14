module

public import StabilizerRank.SourceDefs

@[expose] public section

/-! Computation of the projected amplitudes term by term. -/
noncomputable section
namespace StabilizerRank.Source
open Finset
variable {n m P S : ℕ}

private def character (x e : Bool) : ℂ :=
  (if x then ω else 1) * (if x = true ∧ e = true then -1 else 1)

private def pair (d : Bool) (e : Bool × Bool) : ℂ :=
  (if d then -Complex.I else 1) * (character d e.2 * character d e.1)

private theorem pair_sum (e : Bool × Bool) :
    (∑ d : Bool, pair d e) = 2 * (if e.1 = e.2 then 1 else 0) := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hω : ω ^ 2 = Complex.I := by
    rw [ω, div_pow, h, div_eq_iff (by norm_num : (2 : ℂ) ≠ 0), add_sq, Complex.I_sq]
    ring
  have hi : Complex.I * ω ^ 2 = -1 := by rw [hω, ← sq, Complex.I_sq]
  rcases e with ⟨s,t⟩
  cases s <;> cases t <;> simp [pair, character]
  · linear_combination -hi
  · linear_combination hi
  · linear_combination hi
  · linear_combination -hi

private theorem one_add_ne : 1 + ω ≠ 0 := by
  intro h
  have hu := Sampling.singleRatio_false
  rw [Sampling.singleRatio, h, div_zero] at hu
  exact zero_ne_one hu

private theorem single_sum (e : Bool) :
    (∑ z : Bool, character z e) = (1+ω) * Sampling.singleRatio e := by
  rw [Sampling.singleRatio, mul_div_cancel₀ _ one_add_ne]
  cases e <;> simp [character] <;> ring

private theorem decompose (l : Sampling.Layout n m P S) (π : Equiv.Perm (Fin n))
    (y e : Bits n) :
    phase (y ∘ π.symm) * walsh (y ∘ π.symm) e =
      phase (Sampling.split l y).1 * walsh (Sampling.split l y).1 (Sampling.split l (e ∘ π)).1 *
      ((∏ i, character (((Sampling.split l y).2.1 i).2) (((Sampling.split l (e ∘ π)).2.1 i).2) *
        character (((Sampling.split l y).2.1 i).1) (((Sampling.split l (e ∘ π)).2.1 i).1)) *
      ∏ i, character ((Sampling.split l y).2.2 i) ((Sampling.split l (e ∘ π)).2.2 i)) := by
  rw [phase, walsh, ← prod_mul_distrib, ← Equiv.prod_comp π]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [← Equiv.prod_comp l, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type,
    phase, walsh, ← prod_mul_distrib]
  simp only [Fintype.prod_bool]
  rfl

private theorem packed (l : Sampling.Layout n m P S) (π : Equiv.Perm (Fin n))
    (r : Bits m) (d : Bits P) (z : Bits S) (e : Bits n) :
    beta d * (phase (packing l r d z ∘ π.symm) * walsh (packing l r d z ∘ π.symm) e) =
      phase r * walsh r (Sampling.split l (e ∘ π)).1 *
      ((∏ i, pair (d i) ((Sampling.split l (e ∘ π)).2.1 i)) *
        ∏ i, character (z i) ((Sampling.split l (e ∘ π)).2.2 i)) := by
  rw [decompose, packing, Equiv.apply_symm_apply]
  simp only [beta, pair, prod_mul_distrib]
  ring

theorem projected_word (l : Sampling.Layout n m P S) (π : Equiv.Perm (Fin n))
    (r : Bits m) (e : Bits n) :
    (∑ d : Bits P, ∑ z : Bits S,
      beta d * (phase (packing l r d z ∘ π.symm) * walsh (packing l r d z ∘ π.symm) e)) =
      2 ^ P * (1 + ω) ^ S * phase r * walsh r (Sampling.split l (e ∘ π)).1 *
        Sampling.eta l (e ∘ π) := by
  let f := fun i d => pair d ((Sampling.split l (e ∘ π)).2.1 i)
  let g := fun i z => character z ((Sampling.split l (e ∘ π)).2.2 i)
  have hf : (∑ d : Bits P, ∏ i, f i (d i)) =
      2 ^ P * ∏ i : Fin P, if ((Sampling.split l (e ∘ π)).2.1 i).1 =
        ((Sampling.split l (e ∘ π)).2.1 i).2 then (1:ℂ) else 0 := by
    rw [← Fintype.prod_sum f]
    simp only [f, pair_sum, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hg : (∑ z : Bits S, ∏ i, g i (z i)) =
      (1 + ω) ^ S * ∏ i, Sampling.singleRatio ((Sampling.split l (e ∘ π)).2.2 i) := by
    rw [← Fintype.prod_sum g]
    simp only [g, single_sum, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  simp only [packed, ← mul_sum, ← sum_mul]
  unfold f at hf
  unfold g at hg
  rw [hf,hg,Sampling.eta]
  ring

def multiplier (n P S : ℕ) : ℂ := scale n * 2 ^ P * (1 + ω) ^ S

theorem multiplier_ne (n P S : ℕ) : multiplier n P S ≠ 0 :=
  mul_ne_zero (mul_ne_zero (scale_ne_zero n) (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ one_add_ne)

theorem project_toComp (l : Sampling.Layout n m P S) (π : Equiv.Perm (Fin n))
    (v : State n) (r : Bits m) :
    project l π (toComp v) r = multiplier n P S *
      ∑ e, v e * Sampling.eta l (e ∘ π) * (phase r * walsh r (Sampling.split l (e ∘ π)).1) := by
  simp only [project, toComp_apply, mul_sum]
  simp_rw [sum_comm (s := univ (α := Bits S)) (t := univ (α := Bits n))]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have h := projected_word l π r e
  calc
    _ = v e * scale n * ∑ d : Bits P, ∑ z : Bits S, beta d *
        (phase (packing l r d z ∘ π.symm) * walsh (packing l r d z ∘ π.symm) e) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro z _
      ring
    _ = _ := by rw [h, multiplier]; ring

end StabilizerRank.Source
