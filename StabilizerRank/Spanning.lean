module

public import StabilizerRank.Walsh

@[expose] public section

/-!
# An explicit spanning family in the error basis

In the basis of error states Z^e θₙ, the computational basis state |0…0⟩
has equal coordinates. We omit its common normalization factor. The orbit
under Walsh signs spans the entire complex state space.
-/

noncomputable section

namespace StabilizerRank

def flat (n : ℕ) : State n := WithLp.toLp 2 fun _ => (1 : ℂ)

variable {n : ℕ}

@[simp] theorem flat_apply (e : Bits n) : flat n e = 1 := rfl

/-- Discrete Walsh inversion for the unnormalized orbit of the flat state. -/
theorem flat_expansion (v : State n) :
    (∑ b : Bits n, (∑ e : Bits n, (v e / (Fintype.card (Bits n) : ℂ)) * walsh b e) •
      W b (flat n)) = v := by
  have hc : (Fintype.card (Bits n) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  apply PiLp.ext
  intro f
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, W_apply, flat_apply, mul_one, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_eq_single f]
  · simp only [walsh_mul_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_mul_cancel₀ _ hc
  · intro e _ hef
    rw [walsh_orthogonal hef, mul_zero]
  · simp

theorem flat_spans (v : State n) :
    ∃ c : Bits n → ℂ, (∑ b : Bits n, c b • W b (flat n)) = v :=
  ⟨fun b => ∑ e, (v e / (Fintype.card (Bits n) : ℂ)) * walsh b e, flat_expansion v⟩

end StabilizerRank
