module

public import StabilizerRank.SixQuadratic

@[expose] public section

/-! Multiplicative finite differences in the original coordinates. -/
noncomputable section
namespace StabilizerRank.Six
variable {A : Type} {add : A → A → A} {v f : A → ℂ}

def diff (add : A → A → A) (v : A → ℂ) (a x : A) : ℂ := v (add x a) / v x

def second (add : A → A → A) (v : A → ℂ) (a b x : A) : ℂ :=
  diff add (diff add v a) b x

def third (add : A → A → A) (v : A → ℂ) (a b c x : A) : ℂ :=
  diff add (second add v a b) c x

private theorem twice (h : Laws add) (x y : A) : add x (add x y) = y := by
  rw [h.comm x (add x y), h.comm x y, h.cancel]

private theorem normalized_ne {o : A} (ho : v o ≠ 0) (x : A) :
    normalize add v o x ≠ 0 ↔ v (add o x) ≠ 0 := by
  unfold normalize
  exact ⟨fun h h₀ => h (by rw [h₀, zero_div]), fun h => div_ne_zero h ho⟩

theorem affine_support (h : Laws add) (hv : Pure add v) {x y z : A}
    (hx : v x ≠ 0) (hy : v y ≠ 0) (hz : v z ≠ 0) : v (add (add x y) z) ≠ 0 := by
  have hn := quadratic h hv hx
  have h₁ : normalize add v x (add x y) ≠ 0 := (normalized_ne hx _).mpr (by rwa [twice h])
  have h₂ : normalize add v x (add x z) ≠ 0 := (normalized_ne hx _).mpr (by rwa [twice h])
  have hh := (normalized_ne hx _).mp (hn.closed h₁ h₂)
  rw [← h.assoc, twice h, ← h.assoc, h.comm y x] at hh
  exact hh

theorem fourth_ratio (h : Laws add) (hv : Pure add v) {x y : A}
    (hx : v x ≠ 0) (hy : v y ≠ 0) : (v y / v x) ^ 4 = 1 := by
  have h₁ : normalize add v x (add x y) ≠ 0 := (normalized_ne hx _).mpr (by rwa [twice h])
  have h₂ := (quadratic h hv hx).fourth h₁
  rwa [normalize, twice h] at h₂

theorem modulus_constant (h : Laws add) (hv : Pure add v) {x y : A}
    (hx : v x ≠ 0) (hy : v y ≠ 0) : ‖v y‖ = ‖v x‖ := by
  have h₁ := congrArg (fun z : ℂ => ‖z‖) (fourth_ratio h hv hx hy)
  simp only [norm_pow, norm_one, norm_div] at h₁
  have h₂ : ‖v y‖ / ‖v x‖ = 1 := by
    exact (pow_left_inj₀ (by positivity) (by norm_num) (by decide : (4:ℕ) ≠ 0)).mp
      (h₁.trans (one_pow 4).symm)
  exact (div_eq_one_iff_eq (norm_ne_zero_iff.mpr hx)).mp h₂

theorem Quadratic.polar_comm (h : Laws add) (f : A → ℂ) (x y : A) :
    polar add f x y = polar add f y x := by rw [polar, polar, h.comm, mul_comm]

theorem Quadratic.polar_left (h : Laws add) (hq : Quadratic add f) {x y z : A}
    (hx : f x ≠ 0) (hy : f y ≠ 0) (hz : f z ≠ 0) :
    polar add f (add x y) z = polar add f x z * polar add f y z := by
  rw [polar_comm h f _ z, hq.bilinear hz hx hy, polar_comm h f z x, polar_comm h f z y]

theorem Quadratic.diff_eq (h : Laws add) {x a : A} (hx : f x ≠ 0) (ha : f a ≠ 0) :
    diff add f a x = f a * polar add f a x := by
  rw [diff, polar, h.comm x a]
  field_simp

theorem Quadratic.second_eq (h : Laws add) (hq : Quadratic add f) {x a b : A}
    (hx : f x ≠ 0) (ha : f a ≠ 0) (hb : f b ≠ 0) :
    second add f a b x = polar add f a b := by
  rw [second, diff, diff_eq h (hq.closed hx hb) ha, diff_eq h hx ha, hq.bilinear ha hx hb]
  have hp : polar add f a x ≠ 0 := by
    rcases hq.sign ha hx with h₀ | h₀ <;> rw [h₀] <;> norm_num
  field_simp

private theorem normalized_diff (h : Laws add) {o : A} (ho : v o ≠ 0) (x a : A) :
    diff add (normalize add v o) a x = diff add v a (add o x) := by
  rw [diff, normalize, normalize, diff, h.assoc]
  exact div_div_div_cancel_right₀ ho _ _

/-- Only a single nonzero reference amplitude is required. Both directions
are in its translated support, and the evaluation point is arbitrary in
the original support. -/
theorem second_constant (h : Laws add) (hv : Pure add v) {o x a b : A}
    (ho : v o ≠ 0) (hx : v x ≠ 0) (ha : v (add o a) ≠ 0) (hb : v (add o b) ≠ 0) :
    second add v a b x = polar add (normalize add v o) a b := by
  have h₁ : normalize add v o (add o x) ≠ 0 := (normalized_ne ho _).mpr (by rwa [twice h])
  have he := (quadratic h hv ho).second_eq h h₁
    ((normalized_ne ho _).mpr ha) ((normalized_ne ho _).mpr hb)
  rw [second, diff, normalized_diff h ho, normalized_diff h ho, ← h.assoc,
    twice h] at he
  exact he

theorem second_sign (h : Laws add) (hv : Pure add v) {x a b : A}
    (hx : v x ≠ 0) (ha : v (add x a) ≠ 0) (hb : v (add x b) ≠ 0) :
    second add v a b x = 1 ∨ second add v a b x = -1 := by
  rw [second_constant h hv hx hx ha hb]
  exact (quadratic h hv hx).sign ((normalized_ne hx _).mpr ha) ((normalized_ne hx _).mpr hb)

theorem third_trivial (h : Laws add) (hv : Pure add v) {x a b c : A}
    (hx : v x ≠ 0) (ha : v (add x a) ≠ 0) (hb : v (add x b) ≠ 0)
    (hc : v (add x c) ≠ 0) : third add v a b c x = 1 := by
  rw [third, diff, second_constant h hv hx hc ha hb, second_constant h hv hx hx ha hb]
  apply div_self
  rcases (quadratic h hv hx).sign ((normalized_ne hx _).mpr ha)
    ((normalized_ne hx _).mpr hb) with he | he <;> rw [he] <;> norm_num

theorem decomposition (h : Laws add) (hv : Pure add v) :
    (∀ x, v x = 0) ∨ ∃ (o : A) (c : ℂ) (f : A → ℂ),
      c ≠ 0 ∧ Quadratic add f ∧ ∀ x, v x = c * f (add o x) := by
  by_cases hz : ∀ x, v x = 0
  · exact Or.inl hz
  push Not at hz
  obtain ⟨o,ho⟩ := hz
  refine Or.inr ⟨o, v o, normalize add v o, ho, quadratic h hv ho, ?_⟩
  intro x
  rw [normalize, twice h, mul_div_cancel₀ _ ho]

end StabilizerRank.Six
