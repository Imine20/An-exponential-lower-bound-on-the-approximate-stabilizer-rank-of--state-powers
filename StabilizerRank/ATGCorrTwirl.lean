module

public import OAI.NumberTheory.Transcendence.Tensor.Robust.NoisyPrice
public import StabilizerRank.ATGCorrCount
public import OAI.NumberTheory.Transcendence.Tensor.Price.Sums

/-!
# Sharp sampling loss for complex amplitudes

Normalize along the target direction before taking the tensor power.
The sample size is calibrated to the actual squared cosine. No real-part
projection or restriction of the scalar field is used.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust
open scoped Classical BigOperators ComplexConjugate

variable {X : Type} [Fintype X]

/-- Squared Frobenius cosine of two arrays in the same format. -/
def cosineSq (V Y : X → ℂ) : ℝ :=
  ‖∑ x, conj (Y x) * V x‖ ^ 2 / (energy V * energy Y)

namespace Corr
open Twirl
variable [AddCommGroup X] (H : AddSubgroup X)
  {Y V : X → ℂ}

theorem inner_coeff (hind : Y = fun x => ind (x ∈ H)) (V : X → ℂ) :
    ∑ x, conj (Y x) * V x = coeff H V * (Fintype.card H : ℂ) := by
  rw [coeff, Finset.expect_eq_sum_div_card, Finset.card_univ,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
  rw [hind]
  simp only [ind, apply_ite (conj : ℂ → ℂ), map_one, map_zero, ite_mul, zero_mul, one_mul,
    ← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) V

theorem cosine_coeff (hind : Y = fun x => ind (x ∈ H)) (V : X → ℂ) :
    cosineSq V Y = ‖coeff H V‖ ^ 2 * energy Y / energy V := by
  have hp : (0:ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  rw [cosineSq, inner_coeff H hind, norm_mul, Complex.norm_natCast, hind, energy_ind H,
    mul_pow, ← div_div]
  rw [div_right_comm, sq (Fintype.card H : ℝ), ← mul_assoc, mul_div_cancel_right₀ _ hp.ne']

theorem normalize (hind : Y = fun x => ind (x ∈ H)) (hc : 0 < cosineSq V Y) :
    1 ≤ (cosineSq V Y)⁻¹ ∧ ∃ c : ℂ,
      coeff H (c • V) = 1 ∧ energy (c • V) = (cosineSq V Y)⁻¹ * energy Y := by
  rw [cosine_coeff H hind] at hc ⊢
  have hv : 0 < energy V := (energy_nonneg _).lt_of_ne fun he => by
    rw [← he, div_zero] at hc
    exact lt_irrefl _ hc
  have hy := zero_lt_one.trans_le (one_le_energy H hind)
  have hp : 0 < ‖coeff H V‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro he
    rw [← he, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div] at hc
    exact lt_irrefl _ hc
  refine ⟨one_le_inv₀ hc |>.mpr ((div_le_one hv).mpr (energy_projection H hind V)),
    (coeff H V)⁻¹, ?_, ?_⟩
  · rw [coeff_smul, inv_mul_cancel₀ (norm_pos_iff.mp hp)]
  · rw [energy_smul, norm_inv]
    field_simp

private theorem scaled_bound {q : ℝ} (hq : 1 ≤ q) (n m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (count q n m:ℝ) * ((count q n m:ℝ)⁻¹ ^ 2 * (q * t) ^ n) ≤
      (((2:ℝ) ^ m)⁻¹)^2 * t ^ n := by
  have hk : (0:ℝ) < count q n m := Nat.cast_pos.mpr (count_pos hq n m)
  have he : q ^ n * ((2:ℝ) ^ m)^2 ≤ (count q n m:ℝ) := Nat.le_ceil _
  rw [mul_pow q]
  field_simp
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right he (pow_nonneg ht _)

theorem sample_power {L : Layout Plane X} {W d : ℝ} (hb : Binary L)
    (hind : Y = fun x => ind (x ∈ H)) (hw : Width L.supp W)
    (hV : TP L V d) (hc : 0 < cosineSq V Y) (n m : ℕ) :
    ∃ Z, TP (L.pow n) Z ((n:ℝ) * d + W * Real.logb 2 (count (cosineSq V Y)⁻¹ n m)) ∧
      energy (tpow Y n - Z) ≤ (((2:ℝ) ^ m)⁻¹)^2 * energy (tpow Y n) := by
  obtain ⟨hq,c,hc₁,hc₂⟩ := normalize H hind hc
  let q := (cosineSq V Y)⁻¹
  let k := count q n m
  let K := many H (Fin n)
  let U := (k:ℂ)⁻¹ • tpow (c • V) n
  have hk : 0 < k := count_pos hq n m
  have hm (x : Fin n → X) : 𝔼 s : Seed K, run K s U x = (coeff K U • tpow Y n) x := by
    rw [ind_pow H n hind, expect_run]
    rfl
  have hm₁ : (k:ℂ) * coeff K U = 1 := by
    unfold U K
    rw [coeff_smul, coeff_pow, hc₁, one_pow, mul_one,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne')]
  obtain ⟨s,hs⟩ := exists_sample hm k
  simp only [energy_run, Fintype.expect_const] at hs
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hm₁, one_smul] at hs
  refine ⟨∑ i, run K (s i) U, ?_, ?_⟩
  · have hb' : Binary (L.pow n) := Binary.array fun _ => hb
    have ht : TP (L.pow n) U ((n:ℝ)*d) := ((hV.smul c).tpow n).smul _
    have he := TP.sum (hw.subset (L.supp_pow n)) (fun i => tp K hb' (s i) ht)
    rw [bits_eq, Fintype.card_fin] at he
    exact he.congr fun x => (Finset.sum_apply x _ _).symm
  · rw [← energy_neg, neg_sub]
    refine hs.trans ?_
    rw [show U = (k:ℂ)⁻¹ • tpow (c • V) n from rfl, energy_smul, norm_inv,
      Complex.norm_natCast, energy_pow, energy_pow, hc₂]
    exact scaled_bound hq n m (energy_nonneg _)

end Corr
end OAI.NumberTheory.Transcendence.Tensor.Robust
