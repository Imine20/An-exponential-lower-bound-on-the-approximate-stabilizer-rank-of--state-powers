module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Signs in the error basis

The coordinates are indexed by the orthonormal family of error states
Z^e θₙ. In these coordinates the target is supported at the all-false
word, and the random Clifford images in Section 6 act by Walsh signs.
-/

noncomputable section

open scoped InnerProductSpace
namespace StabilizerRank

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev State (n : ℕ) := EuclideanSpace ℂ (Bits n)

def zeroWord (n : ℕ) : Bits n := fun _ => false

def theta (n : ℕ) : State n := EuclideanSpace.single (zeroWord n) 1

variable {n : ℕ}

def walsh (b e : Bits n) : ℂ :=
  ∏ i, if b i = true ∧ e i = true then (-1 : ℂ) else 1

def W (b : Bits n) (v : State n) : State n :=
  WithLp.toLp 2 fun e => walsh b e * v e

@[simp] theorem W_apply (b : Bits n) (v : State n) (e : Bits n) :
    W b v e = walsh b e * v e := rfl

theorem theta_apply (e : Bits n) :
    theta n e = if e = zeroWord n then 1 else 0 := by
  simp only [theta, EuclideanSpace.single, PiLp.single_apply]

@[simp] theorem norm_theta (n : ℕ) : ‖theta n‖ = 1 := by
  simp [theta, EuclideanSpace.single, PiLp.norm_single]

theorem inner_theta (v : State n) : ⟪theta n, v⟫_ℂ = v (zeroWord n) := by
  simp [theta, EuclideanSpace.inner_single_left]

@[simp] theorem walsh_zeroWord (b : Bits n) : walsh b (zeroWord n) = 1 := by
  simp [walsh, zeroWord]

@[simp] theorem norm_walsh (b e : Bits n) : ‖walsh b e‖ = 1 := by
  rw [walsh, norm_prod]
  apply Finset.prod_eq_one
  intro i _
  split <;> simp

theorem inner_theta_W (b : Bits n) (v : State n) :
    ⟪theta n, W b v⟫_ℂ = ⟪theta n, v⟫_ℂ := by
  simp [inner_theta]

@[simp] theorem W_theta (b : Bits n) : W b (theta n) = theta n := by
  apply PiLp.ext
  intro e
  by_cases h : e = zeroWord n <;> simp [theta_apply, h]

@[simp] theorem norm_W (b : Bits n) (v : State n) :
    ‖W b v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp [EuclideanSpace.norm_sq_eq]

theorem W_sub (b : Bits n) (u v : State n) : W b (u - v) = W b u - W b v := by
  apply PiLp.ext
  intro e
  simp [mul_sub]

theorem norm_W_sub_theta (b : Bits n) (v : State n) :
    ‖W b v - theta n‖ = ‖v - theta n‖ := by
  simpa only [W_sub, W_theta] using norm_W b (v - theta n)

/-- A single differing coordinate gives a zero factor in the product of sums. -/
theorem walsh_orthogonal {e f : Bits n} (h : e ≠ f) :
    ∑ b : Bits n, walsh b e * walsh b f = 0 := by
  have hx : ∃ i, e i ≠ f i := Function.ne_iff.mp h
  obtain ⟨i, hi⟩ := hx
  let g (j : Fin n) (x : Bool) : ℂ :=
    (if x = true ∧ e j = true then (-1 : ℂ) else 1) *
    (if x = true ∧ f j = true then (-1 : ℂ) else 1)
  simp only [walsh, ← Finset.prod_mul_distrib]
  change (∑ b : Bits n, ∏ j, g j (b j)) = 0
  rw [← Fintype.prod_sum (κ := fun _ => Bool) g]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [Fintype.sum_bool]
  cases he : e i <;> cases hf : f i <;> simp_all [g]

theorem sum_walsh_eq_zero {e : Bits n} (h : e ≠ zeroWord n) :
    ∑ b : Bits n, walsh b e = 0 := by
  simpa using walsh_orthogonal h

/-- The finite population of signed images has mean θ after scaling the
target coefficient to one. -/
theorem sum_W_sub_theta (v : State n) (hv : ⟪theta n, v⟫_ℂ = 1) :
    ∑ b : Bits n, (W b v - theta n) = 0 := by
  rw [inner_theta] at hv
  apply PiLp.ext
  intro e
  rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply]
  by_cases h : e = zeroWord n
  · simp [theta_apply, h, hv]
  · simp only [PiLp.sub_apply, W_apply, theta_apply, ite_eq_right h, sub_zero]
    rw [← Finset.sum_mul, sum_walsh_eq_zero h, zero_mul]

/-- Two independent random strings act on the ordered pair of original
error labels, even when two retained substrings coincide. -/
abbrev BitPair (n : ℕ) := Bits n × Bits n

def pairSign (s p : BitPair n) : ℂ := walsh s.1 p.1 * walsh s.2 p.2

open scoped ComplexConjugate

theorem conj_walsh (b e : Bits n) : conj (walsh b e) = walsh b e := by
  rw [walsh, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  split <;> simp

theorem walsh_mul_self (b e : Bits n) : walsh b e * walsh b e = 1 := by
  rw [walsh, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  split <;> simp

theorem pairSign_orthogonality (p q : BitPair n) :
    (∑ s : BitPair n, conj (pairSign s p) * pairSign s q) =
      if p = q then (Fintype.card (BitPair n) : ℂ) else 0 := by
  simp only [pairSign, map_mul, conj_walsh]
  by_cases h : p = q
  · subst q
    rw [ite_eq_left rfl]
    trans ∑ _s : BitPair n, (1 : ℂ)
    · apply Finset.sum_congr rfl
      intro s _
      rw [mul_mul_mul_comm, walsh_mul_self, walsh_mul_self, one_mul]
    · simp
  rw [ite_eq_right h, Fintype.sum_prod_type]
  simp only [mul_mul_mul_comm (walsh _ p.1) (walsh _ p.2) (walsh _ q.1) (walsh _ q.2)]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  by_cases h₁ : p.1 = q.1
  · have h₂ : p.2 ≠ q.2 := fun eq => h (Prod.ext h₁ eq)
    rw [walsh_orthogonal h₂, mul_zero]
  · rw [walsh_orthogonal h₁, zero_mul]

/-- Finite two-copy second moment. The coefficient vectors can already
include arbitrary deterministic truncation and postselection factors.
Divide by the number of sign pairs to obtain the uniform expectation. -/
theorem pairSign_second_moment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (A : BitPair n → E) :
    (∑ s : BitPair n, ‖∑ p, pairSign s p • A p‖ ^ 2) =
      (Fintype.card (BitPair n) : ℝ) * ∑ p, ‖A p‖ ^ 2 := by
  have norm_sq (x : E) : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm
  have cross (p q : BitPair n) :
      (∑ s, ⟪pairSign s p • A p, pairSign s q • A q⟫_ℂ) =
      (if p = q then (Fintype.card (BitPair n) : ℂ) else 0) * ⟪A p, A q⟫_ℂ := by
    simp_rw [inner_smul_left, inner_smul_right, ← mul_assoc]
    rw [← Finset.sum_mul, pairSign_orthogonality]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, norm_sq,
    Finset.mul_sum, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  simp_rw [cross]
  simp

section Blocks

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Each control difference occupies a separate orthogonal block. All
blocks use the same pair of random signs. -/
def signedBlocks (A : κ → BitPair n → E) (s : BitPair n) : PiLp 2 (fun _ : κ => E) :=
  WithLp.toLp 2 fun k => ∑ p, pairSign s p • A k p

theorem signedBlocks_second_moment (A : κ → BitPair n → E) :
    (∑ s, ‖signedBlocks A s‖ ^ 2) =
      (Fintype.card (BitPair n) : ℝ) * ∑ k, ∑ p, ‖A k p‖ ^ 2 := by
  simp only [signedBlocks, PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact pairSign_second_moment (A k)

/-- The second moment at lines 773–785 in orthogonal block coordinates. The arrays a and b
include the projection factors of the two branches. For each control
difference k the retained set of original label pairs may depend on k,
but it is chosen independently of the signs. -/
theorem truncated_second_moment (a b : Bits n → ℂ) (keep : κ → Finset (BitPair n))
    (U : κ → BitPair n → E) (R : ℝ) (hR : 0 < R)
    (hU : ∀ k p, ‖U k p‖ = R) :
    let A := fun k p => if p ∈ keep k then (a p.1 * conj (b p.2)) • U k p else 0
    (∑ s, ‖signedBlocks A s‖ ^ 2) / ((Fintype.card (BitPair n) : ℝ) * R ^ 2) =
      ∑ k, ∑ p ∈ keep k, ‖a p.1‖ ^ 2 * ‖b p.2‖ ^ 2 := by
  intro A
  have hcard : (0 : ℝ) < (Fintype.card (BitPair n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [signedBlocks_second_moment, div_eq_iff (mul_pos hcard (pow_pos hR 2)).ne',
    mul_comm _ (_ * R ^ 2), mul_assoc]
  apply congrArg ((Fintype.card (BitPair n) : ℝ) * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (keep k))
    (f := fun p => ‖A k p‖ ^ 2) (by
      intro p _ hp
      simp [A, hp])]
  apply Finset.sum_congr rfl
  intro p hp
  simp [A, hp, norm_smul, hU, mul_pow, mul_comm]

end Blocks

/-- Pointwise projection factors of modulus at most one do not increase
the squared coefficient mass before any coinciding labels are combined. -/
theorem projected_mass_le (v : State n) (η : Bits n → ℂ) (hη : ∀ e, ‖η e‖ ≤ 1) :
    ∑ e, ‖v e * η e‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro e _
  rw [norm_mul]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_of_le_one_right (norm_nonneg _) (hη e)) 2

/-- The zero-control residual at lines 800–806 omits exactly the ideal pair.
Both projection arrays share the same input vector but may come from
different permutations. -/
theorem zero_control_tail (v : State n) (η η' : Bits n → ℂ)
    (hv : ⟪theta n, v⟫_ℂ = 1) (hv₂ : ‖v‖ ^ 2 ≤ 101 / 100)
    (hη : ∀ e, ‖η e‖ ≤ 1) (hη' : ∀ e, ‖η' e‖ ≤ 1)
    (h₀ : η (zeroWord n) = 1) (h₀' : η' (zeroWord n) = 1) :
    ∑ p ∈ (Finset.univ : Finset (BitPair n)).erase (zeroWord n, zeroWord n),
      ‖v p.1 * η p.1‖ ^ 2 * ‖v p.2 * η' p.2‖ ^ 2 ≤ 201 / 10000 := by
  rw [inner_theta] at hv
  let a (e : Bits n) := ‖v e * η e‖ ^ 2
  let b (e : Bits n) := ‖v e * η' e‖ ^ 2
  have hsum : (∑ p : BitPair n, a p.1 * b p.2) ≤ (101 / 100 : ℝ) * (101 / 100) := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul ((projected_mass_le v η hη).trans hv₂)
      ((projected_mass_le v η' hη').trans hv₂)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (zeroWord n, zeroWord n))] at hsum
  have hunit : a (zeroWord n) * b (zeroWord n) = 1 := by simp [a, b, hv, h₀, h₀']
  rw [hunit] at hsum
  exact (le_sub_iff_add_le.mpr hsum).trans (by norm_num)

end StabilizerRank
