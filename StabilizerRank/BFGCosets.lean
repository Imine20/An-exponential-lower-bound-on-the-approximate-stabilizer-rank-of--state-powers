module

public import StabilizerRank.BFGColumnBound
public import StabilizerRank.BFGPauli

@[expose] public section

/-! Enumerate the occupied cosets. Padding to a power of two introduces
zero coefficients. We need no rounding estimate on the number of cosets. -/
noncomputable section
namespace StabilizerRank.BFG
open Module
variable {n h : ℕ}

theorem coset_eq (K : Submodule (ZMod 2) (Z n)) (z w : Z n) :
    (Submodule.Quotient.mk z : Z n ⧸ K) = Submodule.Quotient.mk w ↔ z + w ∈ K := by
  rw [Submodule.Quotient.eq, sub_eq_add_neg, show -w = w from neg_eq_of_add_eq_zero_left (z_twice w)]

theorem coset_card (K : Submodule (ZMod 2) (Z n)) :
    Fintype.card (Z n ⧸ K) = 2 ^ finrank (ZMod 2) (Z n ⧸ K) := by
  rw [Fintype.card_congr (Module.finBasis (ZMod 2) (Z n ⧸ K)).equivFun.toEquiv]
  simp [ZMod.card]

set_option maxHeartbeats 800000 in
theorem arrange (V : Q h × Z n → ℂ) (hne : ∃ x, V x ≠ 0)
    (K : Submodule (ZMod 2) (Z n))
    (hp : ∀ z z' : Z n, z + z' ∈ K → ∃ c : ℂ, ∀ a, V (a,z) = c * V (a,z'))
    (ho : ∀ z z' : Z n, z + z' ∉ K → ∑ a, V (a,z) * star (V (a,z')) = 0) :
    ∃ j : ℕ, j ≤ h ∧ j + finrank (ZMod 2) K ≤ 2*n ∧
      ∃ (rep : Bits j → Z n) (U : Bits j → Q h → ℂ) (C : Bits j → Z n → ℂ),
        (∀ d z, C d z ≠ 0 → z + rep d ∈ K) ∧
        ∀ a z, V (a,z) = ∑ d, U d a * C d z := by
  classical
  let cls : Z n → Z n ⧸ K := Submodule.Quotient.mk
  let D := {d : Z n ⧸ K // ∃ z, cls z = d ∧ ∃ a, V (a,z) ≠ 0}
  obtain ⟨⟨a₀,z₀⟩,h₀⟩ := hne
  have : Nonempty D := ⟨⟨cls z₀,z₀,rfl,a₀,h₀⟩⟩
  have hex (d : D) : ∃ z, cls z = d.val ∧ ∃ a, V (a,z) ≠ 0 := d.property
  choose base hcls hbase using hex
  have hhb : Fintype.card D ≤ 2 ^ h := by
    apply column_bound V base hbase
    intro i j hij
    apply ho
    intro he
    exact hij (Subtype.ext ((hcls i).symm.trans (((coset_eq K _ _).mpr he).trans (hcls j))))
  let m := finrank (ZMod 2) (Z n ⧸ K)
  have hmb : Fintype.card D ≤ 2 ^ m :=
    (Fintype.card_le_of_injective (fun d : D => d.val) Subtype.val_injective).trans_eq
      (coset_card K)
  let j := min h m
  have hj : Fintype.card D ≤ Fintype.card (Bits j) := by
    simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    unfold j
    rcases le_total h m with h₁|h₂
    · rwa [min_eq_left h₁]
    · rwa [min_eq_right h₂]
  have hjn : j + finrank (ZMod 2) K ≤ 2 * n := by
    have hm : m + finrank (ZMod 2) K = 2 * n := by
      unfold m
      rw [K.finrank_quotient_add_finrank]
      simp [Z, Q, Module.finrank_prod, two_mul]
    exact (Nat.add_le_add_right (min_le_right h m) _).trans_eq hm
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hj
  let rep := fun i : Bits j => base (Function.invFun e i)
  have he (d : D) : cls (rep (e d)) = d.val := by
    unfold rep
    rw [Function.leftInverse_invFun e.injective d, hcls]
  have hc (z : Z n) : ∃ c : Bits j → ℂ,
      (∀ d, c d ≠ 0 → z + rep d ∈ K) ∧ ∀ a, V (a,z) = ∑ d, V (a,rep d) * c d := by
    by_cases hz : ∃ a, V (a,z) ≠ 0
    · let d : D := ⟨cls z,z,rfl,hz⟩
      have hk := (coset_eq K z (rep (e d))).mp (he d).symm
      obtain ⟨c,hc⟩ := hp _ _ hk
      refine ⟨fun i => if i = e d then c else 0, ?_, ?_⟩
      · intro i hi
        by_cases hi' : i = e d
        · exact hi'.symm ▸ hk
        · simp [hi'] at hi
      · intro a
        rw [hc a]
        simp only [mul_ite, mul_zero, Fintype.sum_ite_eq']
        exact mul_comm _ _
    · push Not at hz
      exact ⟨fun _ => 0, by simp [hz]⟩
  choose c hk hc using hc
  exact ⟨j,min_le_left _ _,hjn,rep,fun d a => V (a,rep d),fun d z => c z d,
    fun d z => hk z d,fun a z => hc z a⟩

end StabilizerRank.BFG
