module

public import StabilizerRank.RelayDefs

@[expose] public section

/-!
# Factoring the correction into the two relay arrays and a central array

A change of summation coordinates keeps the labels of unmarked groups
together. On marked groups, the sum over all Bell labels is a product
of independent single-group identities.
-/
noncomputable section
namespace StabilizerRank.Model
open Bell Triangle Routing Certificate Finset
open scoped ComplexConjugate

variable {k : ℕ}

theorem split_group_sum {n : ℕ} (U : Finset (Fin n))
    (F : (Outside U → Encoding.Label) → ℂ)
    (T : Fin n → Encoding.Label → ℂ) :
    (∑ ξ : Fin n → Encoding.Label, F (fun j => ξ j) * ∏ j, T j (ξ j)) =
    (∑ ξ : Outside U → Encoding.Label, F ξ * ∏ j : Outside U, T j (ξ j)) *
    (∏ j : U, ∑ z, T j z) := by
  let e : (Fin n → Encoding.Label) ≃ (↥U → Encoding.Label) × (Outside U → Encoding.Label) :=
    ((Equiv.sumCompl (fun j => j ∈ U)).symm.arrowCongr (Equiv.refl _)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  let g := fun w : (↥U → Encoding.Label) × (Outside U → Encoding.Label) =>
    (F w.2 * ∏ j : Outside U, T j (w.2 j)) * ∏ j : U, T j (w.1 j)
  calc
    _ = ∑ w, g w := by
      apply Fintype.sum_equiv e
      intro ξ
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun j => j ∈ U)]
      have hinst : Subtype.fintype (fun j => j ∈ U) = Finset.Subtype.fintype U :=
        Subsingleton.elim _ _
      rw [← mul_assoc, mul_right_comm, hinst]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.prod_sum (fun j : U => T j)]
      unfold g
      simp_rw [← sum_mul, ← mul_sum]

def site (G : Generator k) (a : Control k) (z : Finset (Fin (m k)))
    (j : Fin (L k)) (x y x' y' : Bits 9) (ξ : Encoding.Label) : ℂ :=
  walsh (Encoding.D ξ) (slice k (indicator z) j) *
  (if code G a j = true ∧ Encoding.Q ξ = true then (-1:ℂ) else 1) *
  groupBell ξ x y * groupBell ξ x' y'

theorem relay_groups (G : Generator k) (a : Control k) (z : Finset (Fin (m k)))
    (ξ : Xi k) (x y x' y' : Data (L k)) :
    relay G a z ξ * bellAmplitude ξ x y * conj (bellAmplitude ξ x' y') =
    ∏ j, site G a z j (x j) (y j) (x' j) (y' j) (ξ j) := by
  rw [relay, walsh_groups, conj_bellAmplitude]
  unfold swapSign
  conv_lhs => enter [1, 1, 2]; rw [walsh]
  simp only [site, prod_mul_distrib]
  rfl

def middle (G : Generator k) (a : Control k)
    (C : Finset (Fin (m k)) → Control k → Bits (m k) → ℂ)
    (z : Finset (Fin (m k))) (b c : Control k)
    (x y x' y' : Blocks (Outside (groups G a))) : ℂ :=
  if c - b = a then
    ∑ ξ : Outside (groups G a) → Encoding.Label,
      C z b (unmarkedWord G a ξ) * ∏ j : Outside (groups G a), site G a z j (x j) (y j) (x' j) (y' j) (ξ j)
  else 0

theorem routed_entry (G : Generator k) (a : Control k)
    (Z : Finset (Finset (Fin (m k))))
    (C : Finset (Fin (m k)) → Control k → Bits (m k) → ℂ)
    (b c : Control k) (x y x' y' : Data (L k)) :
    entry (routed G a Z C) (b,x) y (c,x') y' =
    ∑ z ∈ Z, middle G a C z b c
      (restBlocks (groups G a) x) (restBlocks (groups G a) y)
      (restBlocks (groups G a) x') (restBlocks (groups G a) y') *
      ∏ j : groups G a, ∑ ξ, site G a z j (x j) (y j) (x' j) (y' j) ξ := by
  by_cases he : c-b = a
  · simp only [entry, routed, he, PiLp.single_eq_same, WithLp.ofLp_toLp, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [middle, ite_eq_left he]
    unfold restBlocks
    rw [← split_group_sum (groups G a)
      (fun ξ => C z b (unmarkedWord G a ξ))
      (fun j => site G a z j (x j) (y j) (x' j) (y' j))]
    apply sum_congr rfl
    intro ξ _
    rw [omitMarked_eq, ← relay_groups]
    ring
  · simp [entry, routed, middle, he]

theorem network_routed (swap : GroupIdentity) (G : Generator k) (a : Control k)
    (Z : Finset (Finset (Fin (m k))))
    (C : Finset (Fin (m k)) → Control k → Bits (m k) → ℂ) :
    Network (groups G a) ↥Z (routed G a Z C) := by
  unfold GroupIdentity at swap
  choose f g hfg using swap
  let P := fun (z : Z) (x y' : Blocks (groups G a)) =>
    ∏ j : groups G a, f (slice k (indicator z) j) (x j) (y' j)
  let M := fun (z : Z) (y x' : Blocks (groups G a)) =>
    ∏ j : groups G a, g (slice k (indicator z) j) (y j) (x' j)
  refine ⟨(fun z => middle G a C z), P, M, ?_⟩
  intro b c x y x' y'
  rw [routed_entry, ← sum_coe_sort]
  apply sum_congr rfl
  intro z _
  unfold P M takeBlocks
  rw [mul_assoc, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro j _
  have hj := (mem_groups G a j).mpr j.property
  simp only [site, hj, true_and]
  exact hfg _ _ _ _ _

theorem relay_of_wire (swap : GroupIdentity) {S : Spec k} (hw : WireLaw S) : RelayLaw S := by
  intro G _ a _ Z hZ _ C i
  let _ : Nonempty ↥Z := (card_pos.mp hZ).to_subtype
  have h := hw _ _ _ (network_routed swap G a Z C) i
  rw [Fintype.card_coe] at h
  exact h

end StabilizerRank.Model
