module

public import StabilizerRank.SixDifferences

@[expose] public section

/-!
# Converse to the six-copy test

For the common shift s, the product of the six polar factors collapses to
the single diagonal value B(s,s). The fourth-root condition then cancels
the remaining phase. The involution treats tuples with zero amplitudes.
-/
noncomputable section
namespace StabilizerRank.Six
variable {A : Type} {add : A → A → A} {v f : A → ℂ}

private theorem shift_total (h : Laws add) (x : Fin 6 → A) (s : A) :
    total add (fun i => add (x i) s) = total add x := by
  have h₂ (a b : A) : add (add a s) (add b s) = add a b := by
    rw [h.comm b s, ← h.assoc, h.cancel]
  simp only [total, h₂]

private theorem Quadratic.rebuild (_hq : Quadratic add f) {x y : A}
    (hx : f x ≠ 0) (hy : f y ≠ 0) :
    f (add x y) = f x * f y * polar add f x y := by
  rw [polar, mul_div_cancel₀ _ (mul_ne_zero hx hy)]

private theorem prod_polar (hq : Quadratic add f) (x : Fin 6 → A)
    (hx : ∀ i, f (x i) ≠ 0) {s : A} (hs : f s ≠ 0) :
    (∏ i, polar add f s (x i)) = polar add f s (total add x) := by
  have h₀ := hq.closed (hx 0) (hx 1)
  have h₂ := hq.closed (hx 2) (hx 3)
  have h₄ := hq.closed (hx 4) (hx 5)
  rw [total, hq.bilinear hs h₀ (hq.closed h₂ h₄), hq.bilinear hs (hx 0) (hx 1),
      hq.bilinear hs h₂ h₄, hq.bilinear hs (hx 2) (hx 3), hq.bilinear hs (hx 4) (hx 5)]
  simp [Fin.prod_univ_succ, mul_assoc]

private theorem nonzero_test (h : Laws add) (hq : Quadratic add f) (x : Fin 6 → A)
    (hx : ∀ i, f (x i) ≠ 0) :
    (∏ i, f (add (x i) (total add x))) = ∏ i, f (x i) := by
  let s := total add x
  have hs : f s ≠ 0 :=
    hq.closed (hq.closed (hx 0) (hx 1))
      (hq.closed (hq.closed (hx 2) (hx 3)) (hq.closed (hx 4) (hx 5)))
  have hc : f s ^ 6 * polar add f s s = 1 := by
    have hd := hq.rebuild hs hs
    rw [hq.one] at hd
    calc
      _ = f s ^ 4 * (f s * f s * polar add f s s) := by ring
      _ = 1 := by rw [← hd, hq.fourth hs, one_mul]
  have he (i : Fin 6) : f (add (x i) s) = f (x i) * (f s * polar add f s (x i)) := by
    rw [h.comm, hq.rebuild hs (hx i)]
    ring
  change (∏ i, f (add (x i) s)) = _
  simp only [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, prod_polar hq x hx hs]
  exact congrArg ((∏ i, f (x i)) * ·) hc |>.trans (mul_one _)

theorem Quadratic.pure (h : Laws add) (hq : Quadratic add f) : Pure add f := by
  intro x
  by_cases hx : ∀ i, f (x i) ≠ 0
  · exact nonzero_test h hq x hx
  let y := fun i => add (x i) (total add x)
  by_cases hy : ∀ i, f (y i) ≠ 0
  · have he := nonzero_test h hq y hy
    rw [show total add y = total add x from shift_total h x _] at he
    simpa only [y, h.cancel] using he.symm
  push Not at hx hy
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact (Finset.prod_eq_zero (Finset.mem_univ j) hj).trans
    (Finset.prod_eq_zero (Finset.mem_univ i) hi).symm

theorem pure_of_affine (h : Laws add) (hq : Quadratic add f) (o : A) (c : ℂ) :
    Pure add (fun x => c * f (add o x)) := by
  intro x
  have he := hq.pure h (fun i => add (x i) o)
  rw [shift_total h] at he
  have h' (i : Fin 6) : add (add (x i) o) (total add x) = add o (add (x i) (total add x)) := by
    rw [h.comm (x i) o, h.assoc]
  simp only [h'] at he
  simp only [Finset.prod_mul_distrib]
  rw [he]
  simp only [h.comm o]

theorem pure_iff_decomposition (h : Laws add) :
    Pure add v ↔ (∀ x, v x = 0) ∨ ∃ (o : A) (c : ℂ) (f : A → ℂ),
      c ≠ 0 ∧ Quadratic add f ∧ ∀ x, v x = c * f (add o x) := by
  refine ⟨decomposition h, ?_⟩
  rintro (hz | ⟨o,c,f,_,hq,he⟩)
  · intro x
    simp only [hz]
  · rw [funext he]
    exact pure_of_affine h hq o c

end StabilizerRank.Six
