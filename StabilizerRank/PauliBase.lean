module

public import StabilizerRank.BasisTensor
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pauli normalizer and the Walsh action

A Pauli acts on computational amplitudes as `c Zᵇ Xᵃ` with `c⁴ = 1`.
For complex-linear unitaries, the two intertwining conditions express equality
of the conjugated Pauli group with the original group.
-/

noncomputable section

namespace StabilizerRank.Pauli

abbrev Unitary (n : ℕ) := State n ≃ₗᵢ[ℂ] State n

variable {m n : ℕ}

def op (a b : Bits n) (c : ℂ) : State n →ₗ[ℂ] State n where
  toFun v := WithLp.toLp 2 fun x => c * walsh x b * v (flipWord a x)
  map_add' v w := by
    apply PiLp.ext
    intro x
    simp [mul_add]
  map_smul' d v := by
    apply PiLp.ext
    intro x
    simp [mul_left_comm]

theorem op_apply (a b : Bits n) (c : ℂ) (v : State n) (x : Bits n) :
    op a b c v x = c * walsh x b * v (flipWord a x) := rfl

def Preserves (U : Unitary n) : Prop :=
  ∀ (a b : Bits n) (c : ℂ), c ^ 4 = 1 →
    ∃ (a' b' : Bits n) (c' : ℂ), c' ^ 4 = 1 ∧
      ∀ v : State n, U (op a b c v) = op a' b' c' (U v)

def IsClifford (U : Unitary n) : Prop := Preserves U ∧ Preserves U.symm

/-- A unit vector in the Clifford orbit of the computational zero vector.
Global phases are allowed since they commute with every Pauli. -/
def IsStabilizer (v : State n) : Prop :=
  ∃ U : Unitary n, IsClifford U ∧ v = U (theta n)

/-- One summand of a stabilizer decomposition, including its coefficient. -/
def Term (v : State n) : Prop :=
  ∃ (c : ℂ) (U : Unitary n), IsClifford U ∧ v = c • U (theta n)

theorem term_iff (v : State n) :
    Term v ↔ ∃ (c : ℂ) (s : State n), IsStabilizer s ∧ v = c • s := by
  constructor
  · rintro ⟨c, U, hU, rfl⟩
    exact ⟨c, U (theta n), ⟨U, hU, rfl⟩, rfl⟩
  · rintro ⟨c, _, ⟨U, hU, rfl⟩, rfl⟩
    exact ⟨c, U, hU, rfl⟩

theorem IsStabilizer.unit {v : State n} (h : IsStabilizer v) : ‖v‖ = 1 := by
  obtain ⟨U, -, rfl⟩ := h
  rw [U.norm_map, norm_theta]

theorem preserves_id (n : ℕ) : Preserves (LinearIsometryEquiv.refl ℂ (State n)) :=
  fun a b c hc => ⟨a, b, c, hc, fun _ => rfl⟩

theorem clifford_id (n : ℕ) : IsClifford (LinearIsometryEquiv.refl ℂ (State n)) :=
  ⟨preserves_id n, preserves_id n⟩

theorem Preserves.trans {U V : Unitary n} (hU : Preserves U) (hV : Preserves V) :
    Preserves (U.trans V) := by
  intro a b c hc
  obtain ⟨a', b', c', hc', h⟩ := hU a b c hc
  obtain ⟨a'', b'', c'', hc'', h'⟩ := hV a' b' c' hc'
  refine ⟨a'', b'', c'', hc'', ?_⟩
  intro v
  rw [LinearIsometryEquiv.trans_apply, h, h']
  rfl

theorem IsClifford.trans {U V : Unitary n} (hU : IsClifford U) (hV : IsClifford V) :
    IsClifford (U.trans V) :=
  ⟨hU.1.trans hV.1, hV.2.trans hU.2⟩

theorem Term.coeff (c : ℂ) {v : State n} (hv : Term v) : Term (c • v) := by
  obtain ⟨a, U, hU, rfl⟩ := hv
  exact ⟨c * a, U, hU, (mul_smul _ _ _).symm⟩

theorem Term.clifford {U : Unitary n} (hU : IsClifford U) {v : State n} (hv : Term v) :
    Term (U v) := by
  obtain ⟨c, V, hV, rfl⟩ := hv
  exact ⟨c, V.trans U, hV.trans hU, map_smul U c _⟩

theorem vacuum_term (n : ℕ) : Term (theta n) :=
  ⟨1, LinearIsometryEquiv.refl ℂ (State n), clifford_id n, (one_smul ℂ _).symm⟩

private theorem omega_sq : ω ^ 2 = Complex.I := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [ω, div_pow, h, div_eq_iff (by norm_num : (2 : ℂ) ≠ 0), add_sq, Complex.I_sq]
  ring

private theorem phase_ratio_bit (x a d : Bool) :
    (if x then ω else 1) / (if xor x d then ω else 1) =
    (if a = true ∧ d = true then -Complex.I else 1) *
    (if x = true ∧ (a && d) = true then (-1 : ℂ) else 1) *
    ((if xor x a then ω else 1) / (if xor (xor x a) d then ω else 1)) := by
  have hn : ω ≠ 0 := by
    intro hz
    have h := norm_ω
    rw [hz, norm_zero] at h
    exact zero_ne_one h
  have hi : -Complex.I * ω ^ 2 = 1 := by
    rw [omega_sq, neg_mul, ← sq, Complex.I_sq, neg_neg]
  cases x <;> cases a <;> cases d <;> simp [div_self hn]
  · rw [← one_div, div_eq_iff hn, ← neg_mul]
    rw [sq, ← mul_assoc] at hi
    exact hi.symm
  · rw [← div_eq_mul_inv, eq_div_iff hn, ← sq, omega_sq]

private def phaseOffset (a d : Bits n) : ℂ :=
  ∏ i, if a i = true ∧ d i = true then -Complex.I else 1

private theorem phaseOffset_four (a d : Bits n) : phaseOffset a d ^ 4 = 1 := by
  rw [phaseOffset, ← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  split
  · rw [show 4 = 2 * 2 by rfl, pow_mul, neg_sq, Complex.I_sq]
    norm_num
  · simp

private theorem phase_ratio (x a d : Bits n) :
    phase x / phase (flipWord d x) =
    phaseOffset a d * walsh x (fun i => a i && d i) *
      (phase (flipWord a x) / phase (flipWord d (flipWord a x))) := by
  simp only [phase, phaseOffset, walsh, flipWord, ← Finset.prod_div_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => phase_ratio_bit (x i) (a i) (d i)

private theorem flip_twice (d x : Bits n) : flipWord d (flipWord d x) = x := by
  funext i
  simp [flipWord]

private theorem flip_comm (d a x : Bits n) :
    flipWord a (flipWord d x) = flipWord d (flipWord a x) := by
  funext i
  simp only [flipWord]
  cases x i <;> cases d i <;> cases a i <;> rfl

theorem jGate_inv (d : Bits n) (v : State n) : jGate d (jGate d v) = v := by
  apply PiLp.ext
  intro x
  simp only [jGate, PiLp.toLp_apply, flip_twice, ← mul_assoc]
  rw [div_mul_div_cancel₀ (phase_ne_zero _), div_self (phase_ne_zero _), one_mul]

def jUnitary (d : Bits n) : Unitary n where
  toFun := jGate d
  invFun := jGate d
  left_inv := jGate_inv d
  right_inv := jGate_inv d
  map_add' v w := by
    apply PiLp.ext
    intro x
    simp [jGate, mul_add]
  map_smul' c v := by
    apply PiLp.ext
    intro x
    simp [jGate, mul_left_comm]
  norm_map' v := by
    obtain ⟨u, rfl⟩ := (compEquiv n).surjective v
    change ‖jGate d (compEquiv n u)‖ = _
    rw [compEquiv_apply, ← toComp_W, norm_toComp, norm_W, norm_toComp]

theorem j_preserves (d : Bits n) : Preserves (jUnitary d) := by
  intro a b c hc
  let ad : Bits n := fun i => a i && d i
  refine ⟨a, flipWord ad b, c * walsh d b * phaseOffset a d, ?_, ?_⟩
  · have hw : walsh d b ^ 2 = 1 := by rw [sq, walsh_mul_self]
    rw [mul_pow, mul_pow, hc, phaseOffset_four, show 4 = 2 * 2 by rfl, pow_mul, hw]
    norm_num
  · intro v
    change jGate d (op a b c v) = op a (flipWord ad b) _ (jGate d v)
    apply PiLp.ext
    intro x
    simp only [jGate, PiLp.toLp_apply, op_apply]
    rw [phase_ratio x a d, walsh_flipWord d x b, walsh_comm x (flipWord ad b),
      walsh_flipWord ad b x, walsh_comm b x, walsh_comm ad x, flip_comm d a x]
    dsimp only [ad]
    ring

theorem j_clifford (d : Bits n) : IsClifford (jUnitary d) :=
  ⟨j_preserves d, j_preserves d⟩

end StabilizerRank.Pauli
