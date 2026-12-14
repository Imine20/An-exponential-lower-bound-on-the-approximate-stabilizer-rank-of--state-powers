module

public import StabilizerRank.Blocks
public import StabilizerRank.Budget
public import StabilizerRank.CertificateBalance

@[expose] public section

/-!
# From spectral estimates on individual inputs and corrections to a rank bound

Only the restrictions of the spectral functions to the Bell coordinates
are used. The triangle functions are divided by the price of a single
atom, and the output functions by the price of the identity.
-/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace StabilizerRank.Bell

variable {n q h : ℕ} {A B Ω : Type} [AddCommGroup A] [DecidableEq A]
    [Fintype A] [Fintype B]

def price (q h : ℕ) (u v : ℝ) : ℝ :=
  (2:ℝ) ^ (((4:ℝ) * q + 2 * 0.56 * h + (1 + 0.56) * (Real.logb 2 u + Real.logb 2 v)
    - (4 * q + 2 * h)) / Certificate.W)

/-- Restricted spectral laws. The second triangle is evaluated on the
conjugate input. No reflection symmetry of a spectral point is used. -/
structure Spectrum (A B : Type) [AddCommGroup A] [DecidableEq A]
    [Fintype A] [Fintype B] (q h : ℕ) where
  ι : Type
  [inh : Nonempty ι]
  Q : ι → Output A B → ℝ
  triangle : Bool → ι → Column A B → ℝ
  tri_zero : ∀ t i, triangle t i 0 = 0
  tri_scale : ∀ t i (c : ℂ) V, triangle t i (c • V) ≤ triangle t i V
  tri_add : ∀ t i V U, triangle t i (V + U) ≤ triangle t i V + triangle t i U
  Q_zero : ∀ i, Q i 0 = 0
  Q_add : ∀ i X Y, Q i (X + Y) ≤ Q i X + Q i Y
  Q_neg : ∀ i X, Q i (-X) = Q i X
  contraction : ∀ i V U (u v : ℝ), 0 < u → 0 < v →
    triangle false i V ≤ u → triangle true i U ≤ v → Q i (contract V U) ≤ price q h u v
  correlation : ∀ Y : Output A B,
    0 < ‖⟪identity A B,Y⟫_ℂ‖ ^ 2 / (‖identity A B‖ ^ 2 * ‖Y‖ ^ 2) →
    ‖⟪identity A B,Y⟫_ℂ‖ ^ 2 / (‖identity A B‖ ^ 2 * ‖Y‖ ^ 2) ≤ ⨆ i, Q i Y

variable (S : Spectrum A B q h) (D : Dictionary)

theorem triangle_rank (f : State n →ₗ[ℂ] Column A B) (t : Bool) (i : S.ι)
    (ha : ∀ v, D.atom n v → S.triangle t i (f v) ≤ 1) (v : State n) :
    S.triangle t i (f v) ≤ D.rank v := by
  suffices ∀ {w : State n} {j : ℕ}, D.Expansion w j → S.triangle t i (f w) ≤ j from
    this (D.expansion v)
  intro w j e
  induction e with
  | zero => simp [S.tri_zero]
  | leaf hw => simpa using ha _ hw
  | scale c _ ih => rw [map_smul]; exact (S.tri_scale _ _ _ _).trans ih
  | add _ _ ih₁ ih₂ =>
    rw [map_add, Nat.cast_add]
    exact (S.tri_add _ _ _ _).trans (add_le_add ih₁ ih₂)

theorem sum_price (i : S.ι) (r : A → Output A B) (cost : A → ℝ)
    (hr : ∀ a, a ≠ 0 → S.Q i (r a) ≤ cost a) :
    S.Q i (∑ a ∈ Finset.univ.erase 0, r a) ≤ ∑ a ∈ Finset.univ.erase 0, cost a := by
  suffices ∀ s : Finset A, 0 ∉ s → S.Q i (∑ a ∈ s, r a) ≤ ∑ a ∈ s, cost a from
    this _ (Finset.notMem_erase _ _)
  intro s
  induction s using Finset.induction_on with
  | empty => simp [S.Q_zero]
  | @insert a s has ih =>
    simp only [Finset.mem_insert, not_or, Finset.sum_insert has]
    intro hs
    exact (S.Q_add _ _ _).trans (add_le_add (hr _ (Ne.symm hs.1)) (ih hs.2))

variable [Fintype Ω] [Nonempty Ω] [Nonempty B]

/-- The estimates for individual stabilizer terms and individual
nonzero differences enter at different stages of the argument. -/
theorem comparison (η : Ω → Bits n → ℂ) (φ : Ω → Bits n → A × B → ℂ)
    (boost : A → Ω → Bits n → ℝ) (T : A → ℝ)
    (v : State n) (hv : ⟪theta n,v⟫_ℂ = 1) (he : ‖v - theta n‖ ^ 2 ≤ 1 / 100)
    (hη : ∀ π e, ‖η π e‖ ≤ 1) (h₀ : ∀ π, η π (zeroWord n) = 1)
    (hφ : ∀ π e x, ‖φ π e x‖ = 1)
    (hφ₀ : ∀ π π' x, φ π (zeroWord n) x * conj (φ π' (zeroWord n) x) = 1)
    (hb : ∀ a, a ≠ 0 → ∀ π e, 0 ≤ boost a π e)
    (hT : ∀ a, a ≠ 0 → 0 < T a)
    {C E β : ℝ} (hE : 0 ≤ E)
    (hm : ∀ a, a ≠ 0 → ∀ e, OneMoment (fun π => ‖η π e‖ ^ 2) (fun π => boost a π e) C E)
    (hcode : ∑ a ∈ Finset.univ.erase 0, (T a)⁻¹ ≤ β) (hβ : β ≤ 1/4)
    (hbudget : 201 / 10000 + (101 / 100) ^ 2 *
        (C ^ 2 * β + (Fintype.card A : ℝ) * E) ≤ 1 / 4)
    (ha : ∀ t i π b x, D.atom n x → S.triangle t i (branch η φ π b x) ≤ 1)
    (hwire : ∀ d i a, a ≠ 0 → S.Q i (low η φ boost T v d a) ≤ (T a)⁻¹) :
    (2:ℝ) ^ ((11/39:ℝ) * (h:ℝ) - Certificate.W / (2 * (1+0.56))) ≤ (D.rank v:ℝ) := by
  let _ := S.inh
  have hr : 0 < D.rank v := D.rank_pos (fun h => by simp [h] at hv)
  have hr' := (Nat.cast_pos.mpr hr : (0:ℝ) < D.rank v)
  have hs := residual_of_moments v η boost T hv he hη h₀ hb hE hT hm hcode hbudget
    (identity A B) (matrix η φ v) (correction η φ boost T v) identity_ne
    (unitBlock φ) (unitBlock_norm φ hφ)
    (fun z s => congrArg norm (subtract η φ boost T v hv h₀ hφ₀ z s))
  have hR (d : Sample Ω n) (i : S.ι) : S.Q i (correction η φ boost T v d) ≤ 1/4 :=
    (sum_price S i _ _ (hwire d i)).trans (hcode.trans hβ)
  obtain ⟨d, hd, hdR⟩ := select_branch
    (fun d => ‖matrix η φ v d - correction η φ boost T v d - identity A B‖)
    (fun d i => S.Q i (correction η φ boost T v d)) (norm_nonneg _) hR hs
  apply spectral_rank_lower (q := q) Certificate.W_pos hr identity_ne hd S.correlation _ hdR
  · intro i
    have m := S.contraction i _ _ _ _ hr' hr'
      (triangle_rank S D _ false i (ha false i d.1.1 d.2.1) v)
      (triangle_rank S D _ true i (ha true i d.1.2 d.2.2) v)
    unfold price at m
    rw [← two_mul, ← mul_assoc (1 + 0.56 : ℝ) 2, mul_comm (1 + 0.56 : ℝ) 2] at m
    exact m
  · intro i X Y
    simpa only [sub_eq_add_neg, S.Q_neg] using S.Q_add i X (-Y)

end StabilizerRank.Bell
