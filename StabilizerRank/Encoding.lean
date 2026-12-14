module

public import StabilizerRank.EncodingDefs
public import StabilizerRank.Basis

@[expose] public section

/-!
# The nineteen-bit group map

The recursion inserts each new pair at the front. We track the weight
modulo four and prove that adding its parity bit gives a bijection
onto all nineteen-bit words.
-/
namespace StabilizerRank.Encoding
variable {n : ℕ}

def weight (y : Bits n) : ℕ := ∑ i, (y i).toNat

def addLabels (x y : Labels n) : Labels n :=
  fun i => ((x i).1 ^^ (y i).1, (x i).2 ^^ (y i).2)

def addBits (x y : Bits n) : Bits n := fun i => x i ^^ y i

private theorem wt_cons (b : Bool) (y : Bits n) :
    weight (n := n+1) (Fin.cons b y) = b.toNat + weight y := by
  simp [weight, Fin.sum_univ_succ]

@[simp] theorem flip_false (y : Bits n) : flip y false = y := by
  funext i
  simp [flip]

theorem wt_flip (y : Bits n) : weight (flip y true) + weight y = n := by
  have h (a : Bool) : (a ^^ true).toNat + a.toNat = 1 := by cases a <;> rfl
  simp only [weight, flip, ← Finset.sum_add_distrib, h]
  simp

private theorem update (n k : ℕ) (a b q l : Bool) (hk : k ≤ 2*n+1)
    (h : k % 4 = 2 * (q ^^ l).toNat) :
    (a.toNat + (b.toNat + (if a ^^ b then 2*n+1-k else k))) % 4 =
      2 * (((a && b) ^^ q) ^^
        ((decide ((n+1) % 2 = 1) && (a ^^ b)) ^^ l)).toNat := by
  by_cases hn : (n+1) % 2 = 1 <;>
    cases a <;> cases b <;> cases q <;> cases l <;> simp [hn] at h ⊢ <;> omega

private theorem wt_encode (n : ℕ) (x : Labels n) :
    weight (encode n x) % 4 = 2 * (quad n x ^^ lin n x).toNat := by
  induction n with
  | zero => simp [encode, weight, zeroWord, quad, lin]
  | succ n ih =>
    let z := encode n (Fin.tail x)
    have h (c : Bool) :
        weight (flip z c) = if c then 2*n+1-weight z else weight z := by
      cases c
      · rw [flip_false]; rfl
      · simp only [ite_true]; have := wt_flip z; omega
    rw [encode, wt_cons, wt_cons, quad, lin, h]
    apply update
    · have := wt_flip z; omega
    · exact ih _

theorem weight_D (x : Label) :
    weight (D x) % 4 = 2 * (Q x ^^ ℓ x).toNat := wt_encode 9 x

theorem D_even (x : Label) : weight (D x) % 2 = 0 := by
  have h := weight_D x
  omega

theorem w_parity (x : Label) (c : Bool) : weight (w x c) % 2 = c.toNat := by
  cases c
  · rw [w, flip_false]; exact D_even x
  · rw [w, Bool.toNat_true]
    have := D_even x
    have := wt_flip (D x)
    omega

private theorem encode_injective (n : ℕ) : Function.Injective (encode n) := by
  induction n with
  | zero =>
    intro x y _
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro x y h
    rw [encode, encode] at h
    have h₀ := congrFun h 0
    have h₁ := congrFun h (Fin.succ 0)
    simp only [Fin.cons_zero, Fin.cons_succ] at h₀ h₁
    have htail : Fin.tail x = Fin.tail y := by
      apply ih
      funext i
      have h₂ := congrFun h (Fin.succ (Fin.succ i))
      simp only [Fin.cons_succ, flip, h₀, h₁] at h₂
      simpa using congrArg (fun b => b ^^ ((y 0).1 ^^ (y 0).2)) h₂
    calc
      x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
      _ = Fin.cons (y 0) (Fin.tail y) := by rw [htail, Prod.ext h₀ h₁]
      _ = y := Fin.cons_self_tail y

theorem D_injective : Function.Injective D := encode_injective 9

theorem w_injective {x y : Label} {a b : Bool} (h : w x a = w y b) :
    x = y ∧ a = b := by
  have hab : a = b := by
    have he : a.toNat = b.toNat := by rw [← w_parity x a, h, w_parity]
    clear h
    cases a <;> cases b <;> simp_all
  subst b
  refine ⟨D_injective ?_, rfl⟩
  funext i
  simpa [w,flip] using congrArg (fun s => s ^^ a) (congrFun h i)

theorem w_bijective : Function.Bijective (fun p : Label × Bool => w p.1 p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => Prod.ext (w_injective h).1 (w_injective h).2, ?_⟩
  norm_num [Label, Labels, Bits, Fintype.card_prod, Fintype.card_fun]

theorem D_range (y : Bits 19) : (∃ x : Label, D x = y) ↔ weight y % 2 = 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    exact D_even x
  · intro hy
    obtain ⟨⟨x,c⟩,rfl⟩ := w_bijective.surjective y
    change weight (w x c) % 2 = 0 at hy
    rw [w_parity] at hy
    cases c
    · exact ⟨x, (flip_false _).symm⟩
    · contradiction

private theorem add4 (s t u v : Bool) :
    ((s ^^ t) ^^ (u ^^ v)) = ((s ^^ u) ^^ (t ^^ v)) := by
  cases s <;> cases t <;> cases u <;> cases v <;> rfl

private theorem add6 (s t u v a b : Bool) :
    ((a ^^ b) ^^ ((s ^^ t) ^^ (u ^^ v))) = ((a ^^ (s ^^ u)) ^^ (b ^^ (t ^^ v))) := by
  rw [add4 s t u v, add4 a b (s ^^ u) (t ^^ v)]

private theorem encode_add (n : ℕ) (x y : Labels n) :
    encode n (addLabels x y) = addBits (encode n x) (encode n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have htail : Fin.tail (addLabels x y) = addLabels (Fin.tail x) (Fin.tail y) := rfl
    rw [encode, encode, encode, htail, ih]
    funext i
    change Fin (2*n + 1 + 1 + 1) at i
    cases i using Fin.cases with
    | zero => simp [Fin.cons_zero, addLabels, addBits]
    | succ j =>
      cases j using Fin.cases with
      | zero => simp [Fin.cons_zero, addLabels, addBits]
      | succ k =>
        simp only [addLabels, addBits, Fin.cons_succ, flip]
        exact add6 _ _ _ _ _ _

private theorem lin_add (n : ℕ) (x y : Labels n) :
    lin n (addLabels x y) = (lin n x ^^ lin n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have htail : Fin.tail (addLabels x y) = addLabels (Fin.tail x) (Fin.tail y) := rfl
    rw [lin, lin, lin, htail, ih]
    simp only [addLabels]
    rw [add4 (x 0).1 (y 0).1 (x 0).2 (y 0).2]
    cases decide ((n+1) % 2 = 1) <;> simp only [Bool.false_and, Bool.true_and, Bool.false_xor]
    exact add4 _ _ _ _

theorem D_add (x y : Label) : D (addLabels x y) = addBits (D x) (D y) := encode_add 9 x y

theorem ℓ_add (x y : Label) : ℓ (addLabels x y) = (ℓ x ^^ ℓ y) := lin_add 9 x y

theorem w_add (x y : Label) (a b : Bool) :
    w (addLabels x y) (a ^^ b) = addBits (w x a) (w y b) := by
  unfold w
  rw [D_add]
  funext i
  exact add4 _ _ _ _

theorem phase_weight (x : Bits n) : phase x = ω ^ weight x := by
  rw [weight, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  cases x i <;> simp

private theorem omega_four : ω ^ 4 = -1 := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hh : ω ^ 2 = Complex.I := by
    rw [ω, div_pow, h, div_eq_iff (by norm_num : (2 : ℂ) ≠ 0), add_sq, Complex.I_sq]
    ring
  rw [show 4 = 2 * 2 from rfl, pow_mul, hh, Complex.I_sq]

private theorem phase_double (x : Label) :
    ω ^ weight (D x) * ω ^ weight (D x) = if Q x ^^ ℓ x then -1 else 1 := by
  rw [← pow_add]
  have h : weight (D x) + weight (D x) = 4 * (Q x ^^ ℓ x).toNat + 8 * (weight (D x) / 4) := by
    have := weight_D x
    omega
  have h8 : ω ^ 8 = 1 := by
    rw [show 8 = 4 * 2 from rfl, pow_mul, omega_four]
    norm_num
  rw [h, pow_add, pow_mul, omega_four, pow_mul, h8, one_pow, mul_one]
  cases Q x ^^ ℓ x <;> simp

theorem phase_formula (x : Label) (c : Bool) :
    phase (w x c) * (if c && ℓ x then -1 else 1) =
    phase (D x) * ω ^ (19 * c.toNat) * (if c && Q x then -1 else 1) := by
  cases c
  · simp [w]
  · simp only [Bool.true_and, Bool.toNat_true, Nat.mul_one, phase_weight, w]
    have he : ω ^ 19 = ω ^ weight (flip (D x) true) * ω ^ weight (D x) := by
      rw [← pow_add, wt_flip]
    rw [he, mul_left_comm]
    rw [phase_double]
    cases Q x <;> cases ℓ x <;> simp

end StabilizerRank.Encoding
