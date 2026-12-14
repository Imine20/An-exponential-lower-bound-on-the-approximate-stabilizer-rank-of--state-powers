module

public import StabilizerRank.Model
public import StabilizerRank.Basis

@[expose] public section

/-! The two relays share the XOR of the retained errors on the swapped
groups. The center receives the unswapped variables only. -/
noncomputable section
open scoped ComplexConjugate
namespace StabilizerRank.Model
open Bell Routing Certificate
variable {k : ℕ}

def omitMarked {n : ℕ} (A : Finset (Fin n)) (x : Bits n) : Bits n :=
  fun i => if i ∈ A then false else x i

def indicator {n : ℕ} (z : Finset (Fin n)) : Bits n := fun i => decide (i ∈ z)

theorem splitCharacter {n : ℕ} (A : Finset (Fin n)) (x e f : Bits n) :
    walsh x e * walsh x f = walsh (omitMarked A x) (flipWord f e) *
      walsh x (indicator (xorLabel A e f)) := by
  simp only [walsh, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ A <;> cases hx : x i <;> cases he : e i <;> cases hf : f i <;>
    simp [omitMarked, indicator, flipWord, xorLabel, supportOn, hi, hx, he, hf]

def relay (G : Generator k) (a : Control k) (z : Finset (Fin (m k))) (ξ : Xi k) : ℂ :=
  walsh (plain ξ) (indicator z) * swapSign G a ξ

def label (G : Generator k) (a : Control k) (d : Sample (Perm k) (N k))
    (p : BitPair (N k)) : Finset (Fin (m k)) :=
  xorLabel (marked G a) (retain d.1.1 p.1) (retain d.1.2 p.2)

def centerTerm (G : Generator k) (a : Control k) (v : State (N k)) (d : Sample (Perm k) (N k))
    (p : BitPair (N k)) (b : Control k) (x : Bits (m k)) : ℂ :=
  pairSign d.2 p * ((v p.1 * eta d.1.1 p.1) * conj (v p.2 * eta d.1.2 p.2)) *
  walsh (repeatCode G b) (retain d.1.1 p.1) *
  walsh (repeatCode G (b + a)) (retain d.1.2 p.2) *
  walsh x (flipWord (retain d.1.2 p.2) (retain d.1.1 p.1))

theorem term_factor (G : Generator k) (a : Control k) (v : State (N k))
    (d : Sample (Perm k) (N k)) (p : BitPair (N k)) (b : Control k) (ξ : Xi k) :
    term eta (φ G) v d a p (b,ξ) =
      centerTerm G a v d p b (omitMarked (marked G a) (plain ξ)) *
        relay G a (label G a d p) ξ := by
  have hs : swapSign G (b+a) ξ = swapSign G b ξ * swapSign G a ξ := by
    simp only [swapSign, code_add, walsh_flipWord]
  have hc (c : Control k) : conj (swapSign G c ξ) = swapSign G c ξ := conj_walsh _ _
  have hu : swapSign G b ξ * swapSign G b ξ = 1 := walsh_mul_self _ _
  simp only [term, unitBlock, PiLp.smul_apply, smul_eq_mul, φ,
    written, walsh_flipWord, map_mul, conj_walsh, hc, hs, centerTerm, relay, label]
  rw [show ∀ x y z t u w : ℂ,
        (x*y*z) * (t*u*(z*w)) = (x*t)*(y*u)*(z*z)*w from by intros; ring]
  rw [hu, splitCharacter (marked G a)]
  ring

def selected (G : Generator k) (a : Control k) (d : Sample (Perm k) (N k)) :=
  Finset.univ \ tailKeep (boost G a) (T G a) d.1

def alphabet (G : Generator k) (a : Control k) :=
  labels (marked G a) (threshold (fraction G a) (m k))

theorem label_mem {G : Generator k} (hG : Full G) {a : Control k} (ha : a ≠ 0)
    (d : Sample (Perm k) (N k)) (p : BitPair (N k)) (hp : p ∈ selected G a d) :
    label G a d p ∈ alphabet G a := by
  have h := (Finset.mem_sdiff.mp hp).2
  simp only [tailKeep, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
    T, boost, Sampling.boost, ← pow_add] at h
  have hf := fraction_pos hG ha
  rw [← Real.rpow_natCast, Real.rpow_le_rpow_left_iff
    (lt_add_of_pos_right (1:ℝ) (show 0 < 0.495 / fraction G a by positivity)), Nat.cast_add] at h
  exact xorLabel_mem (marked G a) (retain d.1.1 p.1) (retain d.1.2 p.2) h

def routed (G : Generator k) (a : Control k)
    (Z : Finset (Finset (Fin (m k))))
    (C : Finset (Fin (m k)) → Control k → Bits (m k) → ℂ) : Output (Control k) (Xi k) :=
  PiLp.single 2 a (WithLp.toLp 2 fun x =>
    ∑ z ∈ Z, C z x.1 (omitMarked (marked G a) (plain x.2)) * relay G a z x.2)

theorem low_routed {G : Generator k} (hG : Full G) {a : Control k} (ha : a ≠ 0)
    (v : State (N k)) (d : Sample (Perm k) (N k)) :
    ∃ C, low eta (φ G) (boost G) (T G) v d a = routed G a (alphabet G a) C := by
  refine ⟨fun z b x => ∑ p ∈ selected G a d with label G a d p = z, centerTerm G a v d p b x, ?_⟩
  unfold low routed
  apply congrArg (PiLp.single 2 a)
  apply PiLp.ext
  rintro ⟨b,ξ⟩
  rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_toLp]
  change (∑ p ∈ selected G a d, term eta (φ G) v d a p (b,ξ)) = _
  rw [← Finset.sum_fiberwise_of_maps_to (label_mem hG ha d)]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [term_factor, (Finset.mem_filter.mp hp).2]

/-- The wire restriction inequality needed on a single relay network.
The central array can vary freely with the label, control, and unswapped
entries. No dependence on the input state or the selected error pairs. -/
def RelayLaw (S : Spec k) : Prop :=
  ∀ (G : Generator k), Full G → ∀ a : Control k, a ≠ 0 →
    ∀ (Z : Finset (Finset (Fin (m k)))), 0 < Z.card → (∀ z ∈ Z, z ⊆ marked G a) →
    ∀ C i, S.Q i (routed G a Z C) ≤ (2:ℝ)^((wireCost (q k) (controls k) (fraction G a)
      Z.card - (4*(q k:ℝ)+2*controls k))/Certificate.W)

theorem low_bound {S : Spec k} (hw : RelayLaw S) {G : Generator k} (hG : Full G)
    (v : State (N k)) (d : Sample (Perm k) (N k)) (i : S.ι) (a : Control k)
    (ha : a ≠ 0) :
    S.Q i (low eta (φ G) (boost G) (T G) v d a) ≤ (T G a)⁻¹ := by
  obtain ⟨C,hC⟩ := low_routed hG ha v d
  rw [hC, T_inv hG ha]
  exact (hw G hG a ha _ (labels_pos _ (threshold_nonneg (fraction_pos hG ha)
    (Nat.cast_nonneg _))) (fun _ hz => (mem_labels.mp hz).1) C i).trans
    (wireCost_le_wordCost (m := m k) (q := q k) (h := controls k) _ (hG _ ha)
      (by unfold m q; push_cast; ring) _ (positions_weight _ (hG _ ha) _))

end StabilizerRank.Model
