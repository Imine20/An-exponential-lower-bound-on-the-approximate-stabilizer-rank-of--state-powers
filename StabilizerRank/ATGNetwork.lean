module

public import StabilizerRank.ATGPlane
public import StabilizerRank.ATGNetBasic

@[expose] public section

noncomputable section
namespace StabilizerRank.ATG
open OAI.NumberTheory.Transcendence.Tensor
open Model Triangle Planar
open scoped ComplexConjugate

variable {k : ℕ}

theorem kept_bits (U : Finset (Fin (Model.L k))) :
    bits (Blocks U) = 9 * (U.card : ℝ) := by
  rw [Blocks, bits_fun, bits_bits, Nat.card_eq_fintype_card, Fintype.card_coe]
  norm_num
  ring

theorem outside_bits (U : Finset (Fin (Model.L k))) :
    bits (Blocks (Outside U)) = q k - 9 * (U.card : ℝ) := by
  have hc : Fintype.card (Outside U) = Model.L k - U.card := by
    unfold Outside
    rw [Fintype.card_subtype_compl (fun i => i ∈ U), Fintype.card_fin,
      Fintype.card_coe]
  have hu : U.card ≤ Model.L k := by simpa using Finset.card_le_univ U
  rw [Blocks, bits_fun, bits_bits, Nat.card_eq_fintype_card, hc, Nat.cast_sub hu]
  norm_num [q, Model.L]
  ring

theorem relay_cost (hk : 0 < k) (U : Finset (Fin (Model.L k))) (D : Type) [Fintype D] :
    dist (A false) 0 * bits (Control k × Blocks (Outside U)) +
    dist (B false) 0 * bits (Blocks (Outside U)) +
    dist (A true) 0 * bits (Control k × Blocks (Outside U)) +
    dist (B true) 0 * bits (Blocks (Outside U)) +
    (dist 0 (R false) * bits D +
      dist (A false) (R false) * bits (Blocks U) +
      dist (B true) (R false) * bits (Blocks U)) +
    (dist 0 (R true) * bits D +
      dist (B false) (R true) * bits (Blocks U) +
      dist (A true) (R true) * bits (Blocks U)) =
    Routing.wireCost (q k) (controls k) ((U.card:ℝ) / Model.L k) (Fintype.card D) := by
  have hL : (Model.L k : ℝ) ≠ 0 := by unfold Model.L; positivity
  have hq : (q k : ℝ) = 9 * (Model.L k : ℝ) := by norm_num [q, Model.L]; ring
  have hb₁ := dist_BR false
  have hb₂ := dist_BR true
  simp only [Bool.not_false, Bool.not_true] at hb₁ hb₂
  rw [dist_comm 0 (R false), dist_comm 0 (R true)]
  simp only [dist_A, dist_B, dist_AR, hb₁, hb₂, dist_R, bits_prod, bits_control,
    outside_bits, kept_bits, bits_eq D, Routing.wireCost, hq]
  field_simp
  ring

private theorem left₁ (k : ℕ) : (rectangle k).At (A false) (fun i => i.1.1) :=
  fun _ _ e => e.1.1 rfl

private theorem left₂ (k : ℕ) : (rectangle k).At (A true) (fun i => i.1.2) :=
  fun _ _ e => e.1.2 rfl

private theorem right₁ (k : ℕ) : (rectangle k).At (B false) (fun i => i.2.1) :=
  fun _ _ e => e.2.1 rfl

private theorem right₂ (k : ℕ) : (rectangle k).At (B true) (fun i => i.2.2) :=
  fun _ _ e => e.2.2 rfl

theorem star (v : Y k) : TP (rectangle k) (output v) (target k) := by
  refine (star_supply (left₁ k) (right₁ k) (left₂ k) (right₂ k) 0 (entry v)).mono ?_
  simp only [dist_A, dist_B, Left, Right, bits_prod, bits_data, bits_control, target]
  exact le_of_eq (by ring)

theorem pair (v u : V k) (d e : ℝ)
    (hv : TP (triangle k false) (source false v) d)
    (hu : TP (triangle k true) (source true u) e) :
    TP (rectangle k) (output (Bell.contract v u)) (d+e) := by
  let M := (rectangle k).prod (Layout.atom 0 (Xi k))
  have hv' : M.Local (triangle k false) (fun i => (i.1.1.1,i.1.2.1,i.2)) :=
    fun _ _ _ h => ⟨h.1.1.1,h.1.2.1,h.2⟩
  have hu' : M.Local (triangle k true) (fun i => (i.1.1.2,i.1.2.2,i.2)) :=
    fun _ _ _ h => ⟨h.1.1.2,h.1.2.2,h.2⟩
  refine ((hv.pull hv').mul (hu.pull hu')).contract.congr ?_
  intro i
  rw [output, contract_entry]
  rfl

theorem restrict (t : Bool) (r : Resources) (v : V k) (h : Restricts r v) :
    TP (triangle k t) (source t v) r.cost := by
  have h₁ : (triangle k t).At (A t) (fun i => i.1) := fun _ _ e => e.1 rfl
  have h₂ : (triangle k t).At (B t) (fun i => i.2.1) := fun _ _ e => e.2.1 rfl
  have h₃ : (triangle k t).At 0 (fun i => i.2.2) := fun _ _ e => e.2.2 rfl
  obtain ⟨X,Y,Z,hv⟩ := h
  let f (z : ℂ) := if t then conj z else z
  have ht := triangle_supply h₁ h₂ h₃
    (fun a j l g => f (X a j l g))
    (fun b j l g => f (Y b j l g))
    (fun c j l g => f (Z c j l g))
  refine ht.mono ?_ |>.congr ?_
  · simp only [dist_A, dist_B, dist_AB, perim, bits_bits, Resources.cost, H]
    exact le_of_eq (by ring)
  · intro i
    rw [source, hv]
    cases t <;> simp [f, map_sum, map_mul]

theorem wires (hk : 0 < k) (U : Finset (Fin (L k))) (D : Type) [Fintype D] [Nonempty D]
    (v : Y k) (h : Network U D v) :
    TP (rectangle k) (output v)
      (Routing.wireCost (q k) (controls k) ((U.card:ℝ)/L k) (Fintype.card D)) := by
  obtain ⟨H,P,M,hv⟩ := h
  have h₁ := (left₁ k).then_apply (fun z => (z.1, restBlocks U z.2))
  have h₂ := (right₁ k).then_apply (restBlocks U)
  have h₃ := (left₂ k).then_apply (fun z => (z.1, restBlocks U z.2))
  have h₄ := (right₂ k).then_apply (restBlocks U)
  have ht := relay_supply h₁ h₂ h₃ h₄
    ((left₁ k).then_apply (fun z => takeBlocks U z.2))
    ((right₁ k).then_apply (takeBlocks U))
    ((left₂ k).then_apply (fun z => takeBlocks U z.2))
    ((right₂ k).then_apply (takeBlocks U))
    0 (R false) (R true) (fun z a b a' b' => H z a.1 a'.1 a.2 b a'.2 b') P M
  refine (ht.mono (relay_cost hk U D).le).congr ?_
  intro i
  exact (hv i.1.1.1 i.1.2.1 i.1.1.2 i.2.1 i.1.2.2 i.2.2).symm

end StabilizerRank.ATG
