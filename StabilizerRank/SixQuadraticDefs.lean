module

public import StabilizerRank.SixDefs

@[expose] public section

/-! A quadratic phase on the translated support of a nonzero state. -/
noncomputable section
namespace StabilizerRank.Six
variable {A : Type}

def normalize (add : A → A → A) (v : A → ℂ) (o x : A) : ℂ :=
  v (add o x) / v o

def polar (add : A → A → A) (f : A → ℂ) (x y : A) : ℂ :=
  f (add x y) / (f x * f y)

/-- The nonzero set is a binary subspace. On it, f takes fourth roots
of unity, with a signed bicharacter as polarization. -/
structure Quadratic (add : A → A → A) (f : A → ℂ) : Prop where
  one : ∀ x, f (add x x) = 1
  closed : ∀ {x y}, f x ≠ 0 → f y ≠ 0 → f (add x y) ≠ 0
  fourth : ∀ {x}, f x ≠ 0 → f x ^ 4 = 1
  sign : ∀ {x y}, f x ≠ 0 → f y ≠ 0 →
    polar add f x y = 1 ∨ polar add f x y = -1
  bilinear : ∀ {x y z}, f x ≠ 0 → f y ≠ 0 → f z ≠ 0 →
    polar add f x (add y z) = polar add f x y * polar add f x z

end StabilizerRank.Six
