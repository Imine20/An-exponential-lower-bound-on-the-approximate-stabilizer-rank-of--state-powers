module

public import StabilizerRank.CertificateBalance
public import StabilizerRank.CodeDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import StabilizerRank.Walsh

@[expose] public section

/-!
# Shared error labels and the correction network

The test counts two supports separately. The two relays receive only their
symmetric difference. The label bound holds for a real threshold, including
zero. All network costs below are sums of wire costs. The conversion to a
spectral bound requires the restriction estimate for the tensor in question.
-/

noncomputable section
namespace StabilizerRank.Routing
open Finset
open Certificate
variable {m q h L : ℕ} {s p : ℝ}

def labels (A : Finset (Fin m)) (s : ℝ) : Finset (Finset (Fin m)) :=
  A.powerset.filter (fun t => (t.card : ℝ) ≤ s)

theorem mem_labels {A B : Finset (Fin m)} :
    B ∈ labels A s ↔ B ⊆ A ∧ (B.card : ℝ) ≤ s := by
  simp [labels]

theorem labels_pos (A : Finset (Fin m)) (hs : 0 ≤ s) : 0 < (labels A s).card :=
  card_pos.mpr ⟨∅, mem_labels.mpr ⟨empty_subset _, by simpa using hs⟩⟩

def supportOn (A : Finset (Fin m)) (e : Fin m → Bool) := A.filter (fun i => e i = true)

def xorLabel (A : Finset (Fin m)) (e f : Fin m → Bool) :=
  supportOn A (fun i => xor (e i) (f i))

theorem xorLabel_card (A : Finset (Fin m)) (e f : Fin m → Bool) :
    (xorLabel A e f).card ≤ (supportOn A e).card + (supportOn A f).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  simp only [xorLabel, supportOn, mem_filter, mem_union] at *
  obtain ⟨ha, hx⟩ := hi
  cases he : e i <;> cases hf : f i <;> simp_all

theorem xorLabel_mem (A : Finset (Fin m)) (e f : Fin m → Bool)
    (he : ((supportOn A e).card : ℝ) + (supportOn A f).card ≤ s) :
    xorLabel A e f ∈ labels A s := by
  apply mem_labels.mpr
  refine ⟨filter_subset _ _, le_trans ?_ he⟩
  exact_mod_cast xorLabel_card A e f


/-- The exact truncated binomial sum includes the empty support. -/
theorem labels_card (A : Finset (Fin m)) (hs : 0 ≤ s) :
    (labels A s).card = ∑ j ∈ range (min A.card ⌊s⌋₊ + 1), A.card.choose j := by
  have hr : (range (A.card + 1)).filter (fun j : ℕ => (j:ℝ) ≤ s) =
      range (min A.card ⌊s⌋₊ + 1) := by
    ext j
    simp only [mem_filter, mem_range, Nat.lt_succ_iff, le_min_iff, Nat.le_floor_iff hs]
  rw [← hr, labels, card_eq_sum_ones, sum_filter, sum_powerset, sum_filter]
  apply sum_congr rfl
  intro j _
  calc
    _ = ∑ _t ∈ powersetCard j A, if (j:ℝ) ≤ s then 1 else 0 := by
      apply sum_congr rfl
      intro t ht
      rw [(mem_powersetCard.mp ht).2]
    _ = _ := by
      rw [sum_const, card_powersetCard]
      split <;> simp

/-- The canonical union of the nineteen-position groups selected by a codeword. -/
def positions (w : Fin L → ZMod 2) (hm : L * 19 = m) : Finset (Fin m) :=
  (((univ.filter fun i => w i ≠ 0) ×ˢ (univ : Finset (Fin 19))).map
    (finProdFinEquiv.trans (finCongr hm)).toEmbedding)

theorem positions_card (w : Fin L → ZMod 2) (hm : L * 19 = m) :
    (positions w hm).card = wordWeight w * 19 := by
  simp [positions, wordWeight]

theorem positions_weight (w : Fin L → ZMod 2) (hw : w ≠ 0) (hm : L * 19 = m) :
    ((positions w hm).card : ℝ) = (wordWeight w:ℝ)/L*m := by
  have hL : (L : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((wordWeight_pos hw).trans_le (wordWeight_le w)).ne'
  rw [positions_card, ← hm]
  push_cast
  field_simp

/-- Regrouping the selected error pairs by their common relay label.
The three scalar arrays at a specified matrix entry represent the center
and the two end relays, respectively. -/
theorem relay_contraction {ι : Type*} (T : Finset ι) (A : Finset (Fin m))
    (e f : ι → Fin m → Bool)
    (hT : ∀ i ∈ T, ((supportOn A (e i)).card : ℝ) + (supportOn A (f i)).card ≤ s)
    (C : ι → ℂ) (U V : Finset (Fin m) → ℂ) :
    let z := fun i => xorLabel A (e i) (f i)
    (∑ i ∈ T, C i * U (z i) * V (z i)) =
      ∑ a ∈ labels A s, ∑ b ∈ labels A s,
        (if a = b then ∑ i ∈ T with z i = a, C i else 0) * U a * V b := by
  intro z
  have ht : ∀ i ∈ T, z i ∈ labels A s :=
    fun i hi => xorLabel_mem A (e i) (f i) (hT i hi)
  rw [← sum_fiberwise_of_maps_to ht]
  apply sum_congr rfl
  intro a ha
  rw [sum_eq_single_of_mem a ha (fun b _ hba => by simp [Ne.symm hba]),
    ite_eq_left rfl, sum_mul, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

theorem labels_card_le (A : Finset (Fin m)) (s : ℝ) :
    ((labels A s).card : ℝ) ≤ (25 : ℝ)^s * (26/25 : ℝ)^A.card := by
  have hp : (∑ t ∈ A.powerset, (25 : ℝ)⁻¹ ^ t.card) = (26/25 : ℝ)^A.card := by
    have h₀ := sum_pow_mul_eq_add_pow (25:ℝ)⁻¹ 1 A
    rw [show (25:ℝ)⁻¹ + 1 = 26/25 by norm_num] at h₀
    simpa using h₀
  calc
    _ = ∑ _t ∈ labels A s, (1 : ℝ) := by simp
    _ ≤ ∑ t ∈ labels A s, (25 : ℝ)^s * (25:ℝ)⁻¹ ^ t.card := by
      apply sum_le_sum
      intro t ht
      rw [inv_pow, ← div_eq_mul_inv, one_le_div (by positivity), ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mem_labels.mp ht).2
    _ ≤ ∑ t ∈ A.powerset, (25 : ℝ)^s * (25:ℝ)⁻¹ ^ t.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by rw [← Finset.mul_sum, hp]

theorem log_labels_le (A : Finset (Fin m)) (hs : 0 ≤ s) :
    Real.logb 2 (labels A s).card ≤
      s * Real.logb 2 25 + A.card * Real.logb 2 (26/25) := by
  have h := Real.logb_le_logb_of_le (show (1:ℝ) < 2 by norm_num)
    (Nat.cast_pos.mpr (labels_pos A hs)) (labels_card_le A s)
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by norm_num), Real.logb_pow] at h
  exact h

/-- The four direct bundles, the two label wires and the four relay bundles. -/
def wireCost (q h : ℕ) (p : ℝ) (D : ℕ) : ℝ :=
  4 * (1-p) * q + 2 * h + 2 * 0.36 * Real.logb 2 D +
    4 * p * q * Real.sqrt (1 - 2 * 0.56 * 0.36 + 0.36^2)

theorem wireCost_eq (q h : ℕ) (p : ℝ) (D : ℕ) :
    wireCost q h p D = 4 * q + 2 * h - δ * p * q + 2 * 0.36 * Real.logb 2 D := by
  unfold wireCost δ
  ring

theorem wireCost_le (q h : ℕ) (hq : (q:ℝ) = 9*m/19)
    (A : Finset (Fin m)) (hA : (A.card:ℝ) = p*m) (hs : 0 ≤ s) :
    (wireCost q h p (labels A s).card - (4*(q:ℝ)+2*h)) / Certificate.W ≤
      -A₀*p*m+B₀*s := by
  have hl := log_labels_le A hs
  rw [hA] at hl
  rw [wireCost_eq, hq, A₀, B₀]
  have hw := W_pos
  field_simp
  linarith only [hl]

theorem wireCost_le_wordCost (w : Fin L → ZMod 2) (hw : w ≠ 0)
    (hq : (q:ℝ) = 9*m/19) (A : Finset (Fin m))
    (hA : (A.card:ℝ) = (wordWeight w:ℝ)/L*m) :
    let p := (wordWeight w:ℝ)/L
    (2:ℝ)^((wireCost q h p (labels A (threshold p m)).card -
      (4*(q:ℝ)+2*h))/Certificate.W) ≤ wordCost F m w := by
  intro p
  have hw' := wordWeight_pos hw
  have hL : 0 < L := hw'.trans_le (wordWeight_le w)
  have hp : 0 < p := div_pos (Nat.cast_pos.mpr hw') (Nat.cast_pos.mpr hL)
  unfold wordCost
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact (wireCost_le q h hq A hA (threshold_nonneg hp (Nat.cast_nonneg _))).trans_eq
    (balance hp m)

end StabilizerRank.Routing
