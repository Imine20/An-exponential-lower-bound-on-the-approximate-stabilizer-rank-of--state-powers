module

public import StabilizerRank.PauliBase
public import StabilizerRank.SixDefs

@[expose] public section

/-! The six-copy identity follows directly from the action of the
Pauli normalizer. A supported difference gives a Pauli with nonzero
expectation by Walsh inversion, hence a scalar action on the state. -/
noncomputable section
namespace StabilizerRank.Six
open Encoding Pauli
open scoped InnerProductSpace ComplexConjugate

variable {n : ℕ}

theorem bits_laws (n : ℕ) : Laws (@addBits n) where
  comm x y := by
    funext i
    exact Bool.xor_comm _ _
  assoc x y z := by
    funext i
    exact Bool.xor_assoc _ _ _
  cancel x y := by
    funext i
    simp [addBits]

theorem char_add (x y b : Bits n) : walsh (addBits x y) b = walsh x b * walsh y b :=
  walsh_flipWord y x b

theorem char_add' (x y b : Bits n) : walsh b (addBits x y) = walsh b x * walsh b y := by
  rw [walsh_comm, char_add, walsh_comm x, walsh_comm y]

private theorem nonzero_character (f : State n) (x : Bits n) (hx : f x ≠ 0) :
    ∃ b, (∑ e, f e * walsh b e) ≠ 0 := by
  by_contra! h
  have h0 : (0 : State n) = f := by
    refine Eq.trans ?_ (flat_expansion f)
    symm
    apply Finset.sum_eq_zero
    intro b _
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, h, zero_div, zero_smul]
  exact hx (by rw [← h0]; rfl)

theorem nonzero_expectation (v : State n) (x y : Bits n) (hx : v x ≠ 0) (hy : v y ≠ 0) :
    ∃ b, ⟪v, op (addBits x y) b 1 v⟫_ℂ ≠ 0 := by
  let f : State n := WithLp.toLp 2 fun i => conj (v i) * v (addBits i (addBits x y))
  have he : addBits x (addBits x y) = y := by
    rw [(bits_laws n).comm x (addBits x y), (bits_laws n).comm x y, (bits_laws n).cancel]
  have hf : f x ≠ 0 := by simp [f, he, hx, hy]
  obtain ⟨b,hb⟩ := nonzero_character f x hf
  refine ⟨b, ?_⟩
  suffices ⟪v, op (addBits x y) b 1 v⟫_ℂ = ∑ e, f e * walsh b e from this.symm ▸ hb
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply, op_apply, walsh_comm b]
  change 1 * walsh i b * v (flipWord (addBits x y) i) * conj (v i) =
    conj (v i) * v (flipWord (addBits x y) i) * walsh i b
  ring

private theorem scalar_action {v : State n} (hv : Term v) (a b : Bits n)
    (hne : ⟪v, op a b 1 v⟫_ℂ ≠ 0) : ∃ c : ℂ, op a b 1 v = c • v := by
  obtain ⟨s, U, hU, rfl⟩ := hv
  obtain ⟨a',b',c',_,hcon⟩ := hU.2 a b 1 (one_pow _)
  have hzero : a' = zeroWord n := by
    by_contra ha'
    apply hne
    rw [← U.symm.inner_map_map, hcon, map_smul, U.symm_apply_apply, map_smul,
      inner_smul_left, inner_smul_right, inner_theta, op_apply]
    have hflip : flipWord a' (zeroWord n) = a' := by funext i; simp [zeroWord, flipWord]
    simp [hflip, theta_apply, ha']
  subst a'
  have hdiag : op (zeroWord n) b' c' (theta n) = c' • theta n := by
    apply PiLp.ext
    intro i
    have hflip : flipWord (zeroWord n) i = i := by funext j; simp [zeroWord, flipWord]
    rw [op_apply, hflip, PiLp.smul_apply]
    by_cases hi : i = zeroWord n <;> simp [theta_apply, hi, walsh_comm (zeroWord n)]
  refine ⟨c', U.symm.injective ?_⟩
  rw [hcon, map_smul, U.symm_apply_apply, map_smul, hdiag, map_smul, map_smul,
    U.symm_apply_apply, smul_comm]

def Shift (v : State n) (d : Bits n) : Prop :=
  ∃ (c : ℂ) (b : Bits n), ∀ i, v (addBits i d) = c * walsh i b * v i

theorem supported_shift {v : State n} (hv : Term v) {x y : Bits n}
    (hx : v x ≠ 0) (hy : v y ≠ 0) : Shift v (addBits x y) := by
  obtain ⟨b,hb⟩ := nonzero_expectation v x y hx hy
  obtain ⟨c,hc⟩ := scalar_action hv _ _ hb
  refine ⟨c,b, fun i => ?_⟩
  have hi := congrArg (fun v : State n => v i) hc
  change 1 * walsh i b * v (addBits i (addBits x y)) = c * v i at hi
  rw [one_mul] at hi
  calc
    _ = (walsh i b * walsh i b) * v (addBits i (addBits x y)) := by rw [walsh_mul_self, one_mul]
    _ = _ := by rw [mul_assoc, hi]; ring

theorem Shift.add {v : State n} {d e : Bits n} (hd : Shift v d) (he : Shift v e) :
    Shift v (addBits d e) := by
  obtain ⟨c,b,h⟩ := hd
  obtain ⟨c',b',h'⟩ := he
  refine ⟨c' * c * walsh d b',addBits b b',fun i => ?_⟩
  rw [← (bits_laws n).assoc, h', h, char_add, char_add']
  ring

private theorem shift_factor {v : State n} {d b : Bits n} {c : ℂ}
    (h : ∀ i, v (addBits i d) = c * walsh i b * v i) {i : Bits n} (hi : v i ≠ 0) :
    c ^ 6 * walsh d b = 1 := by
  have hs : c ^ 2 * walsh d b = 1 := by
    apply mul_right_cancel₀ hi
    calc
      _ = c * walsh (addBits i d) b * (c * walsh i b * v i) := by
        rw [char_add]
        calc
          _ = c ^ 2 * walsh d b * v i * (walsh i b * walsh i b) := by rw [walsh_mul_self, mul_one]
          _ = _ := by ring
      _ = _ := by rw [← h, ← h, (bits_laws n).cancel, one_mul]
  calc
    _ = (c ^ 2 * walsh d b) ^ 3 := by
      rw [mul_pow, ← pow_mul, show (3:ℕ) = 2+1 by rfl, pow_succ (walsh d b), sq (walsh d b),
        walsh_mul_self, one_mul]
    _ = 1 := by rw [hs, one_pow]

private theorem pure_nonzero {v : State n} (hv : Term v) (x : Fin 6 → Bits n)
    (hx : (∏ i, v (x i)) ≠ 0) : (∏ i, v (reflect x i)) = ∏ i, v (x i) := by
  have hn (i : Fin 6) : v (x i) ≠ 0 := (Finset.prod_ne_zero_iff.mp hx) _ (Finset.mem_univ i)
  have ht : Shift v (total addBits x) := (supported_shift hv (hn 0) (hn 1)).add
    ((supported_shift hv (hn 2) (hn 3)).add (supported_shift hv (hn 4) (hn 5)))
  obtain ⟨c,b,h⟩ := ht
  have hw : (∏ i, walsh (x i) b) = walsh (total addBits x) b := by
    simp only [total, char_add, Fin.prod_univ_succ]
    simp [mul_assoc]
  simp only [reflect, h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hw, shift_factor h (hn 0), one_mul]

theorem term_pure {v : State n} (hv : Term v) : Pure addBits (fun i => v i) := by
  intro x
  by_cases hx : (∏ i, v (x i)) = 0
  · by_cases hy : (∏ i, v (reflect x i)) = 0
    · exact hy.trans hx.symm
    · have h := pure_nonzero hv (reflect x) hy
      rw [reflect_inv x] at h
      exact h.symm
  · exact pure_nonzero hv x hx

end StabilizerRank.Six
