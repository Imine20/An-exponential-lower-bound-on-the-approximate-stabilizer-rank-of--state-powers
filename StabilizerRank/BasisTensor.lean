module

public import StabilizerRank.Basis
public import StabilizerRank.Tensor

@[expose] public section

/-!
# Compatibility of the error basis with register concatenation

The normalization, the output phase, and each Walsh character factor
across the same register boundary as the input amplitudes.
-/

noncomputable section

namespace StabilizerRank

variable {m n : ℕ}

theorem scale_add (m n : ℕ) : scale (m + n) = scale m * scale n := by
  unfold scale
  rw [Fintype.card_congr (splitBits m n), Fintype.card_prod, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, mul_inv]

theorem phase_split (x : Bits (m + n)) :
    phase x = phase (splitBits m n x).1 * phase (splitBits m n x).2 := by
  unfold phase
  rw [← (finSumFinEquiv (m := m) (n := n)).prod_comp, Fintype.prod_sum_type]
  rfl

theorem walsh_split (x e : Bits (m + n)) :
    walsh x e = walsh (splitBits m n x).1 (splitBits m n e).1 *
      walsh (splitBits m n x).2 (splitBits m n e).2 := by
  unfold walsh
  rw [← (finSumFinEquiv (m := m) (n := n)).prod_comp, Fintype.prod_sum_type]
  rfl

theorem tState_tensor (m n : ℕ) :
    tState (m + n) = tensor (tState m) (tState n) := by
  apply PiLp.ext
  intro b
  simp only [tensor, PiLp.toLp_apply, tState_apply, scale_add m n, phase_split b]
  exact mul_mul_mul_comm _ _ _ _

theorem toComp_tensor (x : State m) (y : State n) :
    toComp (tensor x y) = tensor (toComp x) (toComp y) := by
  apply PiLp.ext
  intro b
  simp only [toComp_apply, tensor, PiLp.toLp_apply, scale_add m n, phase_split b]
  rw [mul_mul_mul_comm (scale m) (scale n), mul_mul_mul_comm (scale m * _) (∑ _, _)]
  congr 1
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type'
    (fun u v => (walsh (splitBits m n b).1 u * x u) * (walsh (splitBits m n b).2 v * y v))]
  apply Fintype.sum_equiv (splitBits m n)
  intro e
  rw [walsh_split b e, mul_mul_mul_comm]

end StabilizerRank
