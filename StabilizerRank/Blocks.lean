module

public import StabilizerRank.Residual

@[expose] public section

/-! Bell-diagonal contractions. A column coordinate includes the Bell label.
The outer ℓ² coordinate is the control difference, so distinct blocks are
orthogonal by construction. -/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace StabilizerRank.Bell

variable {n : ℕ} {A B Ω : Type} [AddCommGroup A] [DecidableEq A]
    [Fintype A] [Fintype B]

abbrev Column (A B : Type) := EuclideanSpace ℂ (A × B)
abbrev Output (A B : Type) := PiLp 2 (fun _ : A => Column A B)
abbrev Sample (Ω : Type) (n : ℕ) := (Ω × Ω) × BitPair n

def identity (A B : Type) [AddCommGroup A] [DecidableEq A] [Fintype A] [Fintype B] :
    Output A B := PiLp.single 2 (0:A) (WithLp.toLp 2 fun _ => (1:ℂ))

theorem identity_sq : ‖identity A B‖ ^ 2 = (Fintype.card (A × B) : ℝ) := by
  rw [identity, PiLp.norm_single, EuclideanSpace.norm_sq_eq]
  simp

theorem identity_ne [Nonempty B] : identity A B ≠ 0 := by
  intro h
  have he := identity_sq (A := A) (B := B)
  rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0)] at he
  exact (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ) < Fintype.card (A × B)).ne he

def contract (V V' : Column A B) : Output A B := WithLp.toLp 2 fun k =>
  WithLp.toLp 2 fun x => V x * conj (V' (x.1 + k, x.2))

variable (η : Ω → Bits n → ℂ) (φ : Ω → Bits n → A × B → ℂ)

def branch (π : Ω) (b : Bits n) : State n →ₗ[ℂ] Column A B where
  toFun v := WithLp.toLp 2 fun x =>
    ∑ e, walsh b e * (v e * η π e) * φ π e x
  map_add' v w := by
    apply PiLp.ext
    intro x
    simp [add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    apply PiLp.ext
    intro x
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring

def matrix (v : State n) (d : Sample Ω n) : Output A B :=
  contract (branch η φ d.1.1 d.2.1 v) (branch η φ d.1.2 d.2.2 v)

def unitBlock (z : Ω × Ω) (k : A) (p : BitPair n) : Column A B :=
  WithLp.toLp 2 fun x => φ z.1 p.1 x * conj (φ z.2 p.2 (x.1 + k,x.2))

theorem unitBlock_norm (hφ : ∀ π e x, ‖φ π e x‖ = 1) (z : Ω × Ω) (k : A) (p : BitPair n) :
    ‖unitBlock φ z k p‖ = ‖identity A B‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), identity_sq, EuclideanSpace.norm_sq_eq]
  simp [unitBlock, hφ]

def term (v : State n) (d : Sample Ω n) (k : A) (p : BitPair n) : Column A B :=
  pairSign d.2 p • (((v p.1 * η d.1.1 p.1) * conj (v p.2 * η d.1.2 p.2)) •
    unitBlock φ d.1 k p)

omit [DecidableEq A] [Fintype A] [Fintype B] in
theorem expansion (v : State n) (d : Sample Ω n) (k : A) :
    matrix η φ v d k = ∑ p, term η φ v d k p := by
  apply PiLp.ext
  intro x
  simp only [matrix, contract, branch, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply, term, pairSign, unitBlock,
    PiLp.smul_apply, smul_eq_mul, Fintype.sum_prod_type, map_sum, map_mul, conj_walsh,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ideal_term (v : State n) (hv : ⟪theta n,v⟫_ℂ = 1)
    (hη : ∀ π, η π (zeroWord n) = 1)
    (hφ₀ : ∀ π π' x, φ π (zeroWord n) x * conj (φ π' (zeroWord n) x) = 1)
    (d : Sample Ω n) :
    term η φ v d 0 (zeroWord n,zeroWord n) = identity A B 0 := by
  rw [inner_theta] at hv
  apply PiLp.ext
  intro x
  simp [term, identity, pairSign, hv, hη, unitBlock, hφ₀]

variable (boost : A → Ω → Bits n → ℝ) (T : A → ℝ)

def low (v : State n) (d : Sample Ω n) (k : A) : Output A B :=
  PiLp.single 2 k (∑ p ∈ Finset.univ \ tailKeep (boost k) (T k) d.1,
    term η φ v d k p)

def correction (v : State n) (d : Sample Ω n) : Output A B :=
  ∑ k ∈ Finset.univ.erase 0, low η φ boost T v d k

theorem subtract (v : State n) (hv : ⟪theta n,v⟫_ℂ = 1)
    (hη : ∀ π, η π (zeroWord n) = 1)
    (hφ₀ : ∀ π π' x, φ π (zeroWord n) x * conj (φ π' (zeroWord n) x) = 1)
    (z : Ω × Ω) (s : BitPair n) :
    matrix η φ v (z,s) - correction η φ boost T v (z,s) - identity A B =
      signedBlocks (residualArray v η boost T (unitBlock φ) z) s := by
  apply PiLp.ext
  intro k
  have hr : signedBlocks (residualArray v η boost T (unitBlock φ) z) s k =
      ∑ p ∈ residualKeep boost T z k, term η φ v (z,s) k p := by
    simp only [signedBlocks, WithLp.ofLp_toLp, residualArray, smul_ite, smul_zero,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, term]
  rw [hr, PiLp.sub_apply, PiLp.sub_apply, expansion]
  by_cases hk : k = 0
  · subst k
    have hz : correction η φ boost T v (z,s) 0 = 0 := by
      rw [correction, WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i hi => by
        simp [low, Ne.symm (Finset.mem_erase.mp hi).1]
    rw [hz, sub_zero, ← ideal_term η φ v hv hη hφ₀ (z,s)]
    simp only [residualKeep, ite_true]
    exact (Finset.sum_erase_eq_sub (Finset.mem_univ _)).symm
  · have hz : correction η φ boost T v (z,s) k =
        ∑ p ∈ Finset.univ \ tailKeep (boost k) (T k) z, term η φ v (z,s) k p := by
      rw [correction, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem k
        (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)]
      · simp [low]
      · intro i _ hi
        simp [low, Ne.symm hi]
    rw [hz, show identity A B k = 0 by simp [identity, hk],
      sub_zero, residualKeep, ite_eq_right hk, sub_eq_iff_eq_add]
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ _)]

end StabilizerRank.Bell
