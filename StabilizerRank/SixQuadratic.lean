module

public import StabilizerRank.SixQuadraticDefs

@[expose] public section

/-!
# Extracting the affine support and quadratic phase from six copies

The tuple (x,0,y,z,y+z,0) has total x. Its six-copy identity yields
the polarization law, including cases where some amplitudes vanish.
-/
noncomputable section
namespace StabilizerRank.Six
variable {A : Type} {add : A → A → A} {v f : A → ℂ}

private theorem right_zero (h : Laws add) (x y : A) :
    add x (add y y) = x := by rw [← h.assoc, h.cancel]

private theorem left_zero (h : Laws add) (x y : A) :
    add (add y y) x = x := by rw [h.comm, right_zero h]

private theorem shift_pair (h : Laws add) (o x y : A) :
    add (add o x) (add o y) = add x y := by
  rw [← h.assoc, h.comm o x, h.cancel]

theorem pure_normalize (h : Laws add) (hv : Pure add v) (o : A) :
    Pure add (normalize add v o) := by
  intro x
  have ht : total add (fun i => add o (x i)) = total add x := by
    simp only [total, shift_pair h]
  have he := hv (fun i => add o (x i))
  rw [ht] at he
  simp only [normalize, Finset.prod_div_distrib]
  simp only [h.assoc o] at he
  rw [he]

private theorem six (hv : Pure add f) (a b c d e g t : A)
    (ht : add (add a b) (add (add c d) (add e g)) = t) :
    f (add a t) * (f (add b t) * (f (add c t) * (f (add d t) *
      (f (add e t) * f (add g t))))) = f a * (f b * (f c * (f d * (f e * f g)))) := by
  have he := hv ![a,b,c,d,e,g]
  have he' : total add ![a,b,c,d,e,g] = t := ht
  rw [he'] at he
  simpa [Fin.prod_univ_succ] using he

private theorem product_identity (h : Laws add) (hv : Pure add f)
    (h₀ : ∀ u, f (add u u) = 1) {x : A} (hx : f x ≠ 0) (y z : A) :
    f (add x y) * f (add x z) * f (add x (add y z)) * f x =
      f y * f z * f (add y z) := by
  have he := six hv x (add x x) y z (add y z) (add x x) x (by
    rw [right_zero h, right_zero h, right_zero h])
  rw [h₀, left_zero h, h.comm y x, h.comm z x, h.comm (add y z) x] at he
  apply mul_left_cancel₀ hx
  linear_combination he

private theorem fourth_power (h : Laws add) (hv : Pure add f)
    (h₀ : ∀ u, f (add u u) = 1) {x : A} (hx : f x ≠ 0) :
    f x ^ 4 = 1 := by
  have he := product_identity h hv h₀ hx (add x x) (add x x)
  simp only [right_zero h, h₀, one_mul] at he
  linear_combination he

private theorem second_power (h : Laws add) (hv : Pure add f)
    (h₀ : ∀ u, f (add u u) = 1) {x : A} (hx : f x ≠ 0) (y : A) :
    f (add x y) ^ 2 = (f x * f y) ^ 2 := by
  have he := product_identity h hv h₀ hx y y
  rw [right_zero h, h₀, mul_one] at he
  linear_combination f x ^ 2 * he - f (add x y) ^ 2 * fourth_power h hv h₀ hx

private theorem polar_sq (h : Laws add) (hv : Pure add f)
    (h₀ : ∀ u, f (add u u) = 1) {x y : A} (hx : f x ≠ 0) (hy : f y ≠ 0) :
    polar add f x y ^ 2 = 1 := by
  rw [polar, div_pow, second_power h hv h₀ hx y, div_self (pow_ne_zero _ (mul_ne_zero hx hy))]

private theorem closed (h : Laws add) (hv : Pure add f) (h₀ : ∀ u, f (add u u) = 1)
    {x y : A} (hx : f x ≠ 0) (hy : f y ≠ 0) : f (add x y) ≠ 0 := by
  intro he
  have hp := second_power h hv h₀ hx y
  rw [he, zero_pow (by decide : 2 ≠ 0)] at hp
  exact (pow_ne_zero 2 (mul_ne_zero hx hy)) hp.symm

private theorem polar_add (h : Laws add) (hv : Pure add f)
    (h₀ : ∀ u, f (add u u) = 1) {x y z : A}
    (hx : f x ≠ 0) (hy : f y ≠ 0) (hz : f z ≠ 0) :
    polar add f x (add y z) = polar add f x y * polar add f x z := by
  have hyz := closed h hv h₀ hy hz
  have he : polar add f x y * polar add f x z * polar add f x (add y z) = 1 := by
    rw [polar, polar, polar, div_mul_div_comm, div_mul_div_comm, div_eq_iff
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) (mul_ne_zero hx hz)) (mul_ne_zero hx hyz))]
    apply mul_left_cancel₀ hx
    linear_combination product_identity h hv h₀ hx y z -
      (f y * f z * f (add y z)) * fourth_power h hv h₀ hx
  calc
    _ = (polar add f x y * polar add f x z * polar add f x (add y z)) *
        polar add f x (add y z) := by rw [he, one_mul]
    _ = _ := by rw [mul_assoc _ (polar add f x (add y z)), ← sq,
      polar_sq h hv h₀ hx hyz, mul_one]

theorem quadratic (h : Laws add) (hv : Pure add v) {o : A} (ho : v o ≠ 0) :
    Quadratic add (normalize add v o) := by
  have h₀ (u : A) : normalize add v o (add u u) = 1 := by
    rw [normalize, right_zero h, div_self ho]
  have hn := pure_normalize h hv o
  refine ⟨h₀, fun hx hy => closed h hn h₀ hx hy,
    fun hx => fourth_power h hn h₀ hx, ?_, fun hx hy hz => polar_add h hn h₀ hx hy hz⟩
  intro x y hx hy
  exact sq_eq_one_iff.mp (polar_sq h hn h₀ hx hy)

end StabilizerRank.Six
