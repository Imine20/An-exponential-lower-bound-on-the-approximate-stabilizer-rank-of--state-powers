module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import StabilizerRank.MainTheorem

/-!
# An exponential lower bound on the approximate stabilizer rank of T-state powers

A stabilizer decomposition expresses a state as a complex linear combination
of Clifford images of the computational zero state. We allow entanglement,
repetitions and nonorthogonal terms. The approximate rank minimizes the
number of terms over a closed Euclidean ball, including vectors of any norm.

For a fixed error below one, the bound grows exponentially in the number of
qubits. The zero-error case gives the exact stabilizer rank lower bound.
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace

namespace TStateBounds

/-- Computational basis labels for `n` qubits. -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- Complex amplitudes with the Euclidean inner product. -/
abbrev State (n : ℕ) := EuclideanSpace ℂ (Bits n)

/-- The tensor power of the unit vector (1, exp(iπ/4)) / √2. -/
abbrev tState (n : ℕ) : State n :=
  WithLp.toLp 2 fun x =>
    (Real.sqrt (Fintype.card (Bits n) : ℝ) : ℂ)⁻¹ *
      ∏ i, if x i then (1 + Complex.I) / (Real.sqrt 2 : ℂ) else 1

variable {n : ℕ}

/-- Action of c Zᵇ Xᵃ on amplitudes. For a Pauli operator, c is a fourth root of unity. -/
def pauli (a b : Bits n) (c : ℂ) (v : State n) : State n :=
  WithLp.toLp 2 fun x =>
    c * (∏ i, if x i = true ∧ b i = true then (-1 : ℂ) else 1) *
      v (fun i => xor (x i) (a i))

/-- Conjugation by the unitary U sends each Pauli operator to a Pauli operator. -/
def preservesPaulis (U : State n ≃ₗᵢ[ℂ] State n) : Prop :=
  ∀ (a b : Bits n) (c : ℂ), c ^ 4 = 1 →
    ∃ (a' b' : Bits n) (c' : ℂ), c' ^ 4 = 1 ∧
      ∀ v : State n, U (pauli a b c v) = pauli a' b' c' (U v)

/-- The Clifford orbit of |0…0⟩, including all global phases. Requiring both
U and its inverse to preserve Paulis expresses the normalizer condition. -/
def isStabilizer (v : State n) : Prop :=
  ∃ U : State n ≃ₗᵢ[ℂ] State n, (preservesPaulis U ∧ preservesPaulis U.symm) ∧
    v = U (EuclideanSpace.single (fun _ => false) 1)

/-- The minimum number of stabilizer states in a complex linear decomposition of v. -/
def chi (v : State n) : ℕ :=
  sInf {r : ℕ | ∃ (c : Fin r → ℂ) (s : Fin r → State n),
    (∀ i, isStabilizer (s i)) ∧ v = ∑ i, c i • s i}

/-- For ε ≥ 0, the minimum stabilizer rank within distance ε of v. -/
def chiApprox (v : State n) (ε : ℝ) : ℕ :=
  sInf {r : ℕ | ∃ u : State n, ‖u - v‖ ≤ ε ∧ chi u = r}

private theorem chi_eq (v : State n) : chi v = StabilizerRank.Pauli.chi v :=
  (StabilizerRank.Pauli.chi_isLeast v).csInf_eq

private theorem chiApprox_eq (v : State n) {ε : ℝ} (hε : 0 ≤ ε) :
    chiApprox v ε = StabilizerRank.Pauli.chiApprox v ε hε := by
  unfold chiApprox
  simp_rw [chi_eq]
  exact (StabilizerRank.Pauli.chiApprox_isLeast v ε hε).csInf_eq

/-- For every positive number of qubits, the squared fidelity of a nonzero
vector with the T-state power is at most its rank times an exponential factor.
Consequently every error in [0, 1) gives the stated approximate rank bound. -/
theorem theorem_1_1 (hn : 0 < n) :
    (∀ v : State n, v ≠ 0 →
      ‖⟪tState n, v⟫_ℂ‖ ^ 2 / ‖v‖ ^ 2 ≤
        (chi v : ℝ) * (2 : ℝ) ^ (-((561 / 162500 : ℝ) * n))) ∧
    (∀ ε : ℝ, 0 ≤ ε → ε < 1 →
      (1 - ε ^ 2) * (2 : ℝ) ^ ((561 / 162500 : ℝ) * n) ≤
        (chiApprox (tState n) ε : ℝ)) := by
  obtain ⟨hf, hr⟩ := StabilizerRank.theorem_1_1 hn
  constructor
  · intro v hv
    rw [chi_eq]
    exact hf v hv
  · intro ε hε hlt
    rw [chiApprox_eq _ hε]
    exact hr ε hε hlt

end TStateBounds
