module

public import StabilizerRank.BFGColumnShift
public import StabilizerRank.BFGColumnBound
public import StabilizerRank.SixLaws

@[expose] public section

/-!
# Parallel and orthogonal control columns

A label shift belongs to K if it preserves the support without moving the
control register and pairs trivially with every supported control shift.
A nontrivial pairing makes the column inner product vanish by translation.
-/
noncomputable section
namespace StabilizerRank.BFG
open Six

variable {h n : ℕ}

private abbrev plus {h n : ℕ} (x y : Q h × Z n) : Q h × Z n := x + y

private theorem plus_laws (h n : ℕ) : Laws (@plus h n) := by
  have hh := zmod_laws.pointwise (Fin h)
  have hn := zmod_laws.pointwise (Fin n)
  exact hh.product (hn.product hn)

private theorem self_add (x : Q h × Z n) : x + x = 0 := by
  simpa only [plus, zero_add] using (plus_laws h n).cancel 0 x

private theorem pair_shift (a : Q h) (z z' : Z n) :
    (a,z') + (0,z+z') = (a,z) := by
  have hh : z' + z' = 0 :=
    congrArg Prod.snd (self_add ((0:Q h),z'))
  rw [Prod.mk_add_mk, add_zero, add_comm z z', ← add_assoc, hh, zero_add]

private theorem ctrl_shift (z : Z n) (a a' : Q h) :
    (a',z) + (a+a',0) = (a,z) := by
  have hh : a' + a' = 0 :=
    congrArg Prod.fst (self_add (a',(0:Z n)))
  rw [Prod.mk_add_mk, add_zero, add_comm a a', ← add_assoc, hh, zero_add]

variable {V : Q h × Z n → ℂ} {o : Q h × Z n}
private def colKernel (f : Q h × Z n → ℂ) (hq : Quadratic plus f) :
    Submodule (ZMod 2) (Z n) where
  carrier := {d | f (0,d) ≠ 0 ∧ ∀ b : Q h, f (b,0) ≠ 0 → polar plus f (0,d) (b,0) = 1}
  zero_mem' := by
    have hzero : f (0,0) = 1 := by rw [← show (0:Q h × Z n) = (0,0) from rfl, ← self_add (0:Q h × Z n)]; exact hq.one 0
    refine ⟨by rw [hzero]; exact one_ne_zero, ?_⟩
    intro b hb
    rw [polar, hzero, one_mul, show plus (0,0) (b,0) = (b,0) from zero_add (b,0), div_self hb]
  add_mem' := by
    intro x y hx hy
    have he : (0,x+y) = plus ((0:Q h),x) (0,y) := by simp [plus]
    refine ⟨by rw [he]; exact hq.closed hx.1 hy.1, ?_⟩
    intro b hb
    rw [he, hq.polar_left (plus_laws h n) hx.1 hy.1 hb, hx.2 b hb, hy.2 b hb, one_mul]
  smul_mem' := by
    intro c x hx
    rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
    · rw [zero_smul]
      have hzero : f (0,0) = 1 := by rw [← show (0:Q h × Z n) = (0,0) from rfl, ← self_add (0:Q h × Z n)]; exact hq.one 0
      refine ⟨by rw [hzero]; exact one_ne_zero, ?_⟩
      intro b hb
      rw [polar, hzero, one_mul, show plus (0,0) (b,0) = (b,0) from zero_add (b,0), div_self hb]
    · rwa [one_smul]

private theorem col_parallel (hv : Pure plus V) (ho : V o ≠ 0) (z z' : Z n)
    (hd : V (o + (0,z+z')) ≠ 0)
    (hs : ∀ b : Q h, normalize plus V o (b,0) ≠ 0 →
      polar plus (normalize plus V o) (0,z+z') (b,0) = 1) :
    ∃ c : ℂ, ∀ a, V (a,z) = c * V (a,z') := by
  have hl := plus_laws h n
  have he (a : Q h) : V (a,z) ≠ 0 ↔ V (a,z') ≠ 0 := by
    rw [← pair_shift a z z']
    exact support_shift hl hv ho hd
  by_cases hn : ∃ a₀, V (a₀,z') ≠ 0
  · obtain ⟨a₀,ha₀⟩ := hn
    refine ⟨V (a₀,z) / V (a₀,z'), ?_⟩
    intro a
    by_cases ha : V (a,z') ≠ 0
    · have hb : V (o + (a+a₀,0)) ≠ 0 :=
        support_diff hl hv ho ha₀ (by rwa [ctrl_shift])
      have hf := diff_shift hl hv ho hd hb ha₀
      rw [hs _ ((normalize_ne ho).mpr hb), one_mul] at hf
      simp only [diff, plus, ctrl_shift, pair_shift] at hf
      exact (div_eq_iff ha).mp hf
    · rw [not_not.mp (mt (he a).mp ha), not_not.mp ha, mul_zero]
  · push Not at hn
    refine ⟨0, fun a => ?_⟩
    rw [zero_mul]
    exact not_not.mp (mt (he a).mp (not_not.mpr (hn a)))

private theorem col_orthogonal (hv : Pure plus V) (ho : V o ≠ 0) (z z' : Z n)
    (hK : z + z' ∉ colKernel _ (quadratic (plus_laws h n) hv ho)) :
    ∑ a, V (a,z) * star (V (a,z')) = 0 := by
  have hl := plus_laws h n
  by_cases hd : V (o + (0,z+z')) ≠ 0
  · have hdn : normalize plus V o (0,z+z') ≠ 0 := (normalize_ne ho).mpr hd
    have hh : ¬ ∀ b : Q h, normalize plus V o (b,0) ≠ 0 →
        polar plus (normalize plus V o) (0,z+z') (b,0) = 1 :=
      fun ht => hK ⟨hdn,ht⟩
    push Not at hh
    obtain ⟨b,hb,hs⟩ := hh
    have hsgn := ((quadratic hl hv ho).sign hdn hb).resolve_left hs
    let g := fun a => V (a,z) * star (V (a,z'))
    have hg (a : Q h) : g (a+b) = -g a := by
      have he := cross_shift hl hv ho hd ((normalize_ne ho).mp hb) (a,z')
      rw [hsgn, neg_one_mul] at he
      rw [show plus (a,z') (b,0) = (a+b,z') by simp [plus]] at he
      simp only [plus, pair_shift] at he
      exact he
    have hh := Equiv.sum_comp (Equiv.addRight b) g
    simp only [Equiv.coe_addRight, hg, Finset.sum_neg_distrib] at hh
    exact neg_eq_self.mp hh
  · exact Finset.sum_eq_zero fun a _ => by
      by_cases ha : V (a,z') ≠ 0
      · have hz : V (a,z) = 0 := by
          by_contra hn
          apply hd
          exact support_diff hl hv ho ha
            (by rwa [pair_shift])
        rw [hz, zero_mul]
      · rw [not_not.mp ha, star_zero, mul_zero]

theorem column_cosets {h n : ℕ} (V : Q h × Z n → ℂ) (hv : Pure (·+·) V)
    (hne : ∃ x, V x ≠ 0) :
    ∃ K : Submodule (ZMod 2) (Z n),
      (∀ z z' : Z n, z + z' ∈ K → ∃ c : ℂ, ∀ a, V (a,z) = c * V (a,z')) ∧
      (∀ z z' : Z n, z + z' ∉ K → ∑ a, V (a,z) * star (V (a,z')) = 0) := by
  obtain ⟨o,ho⟩ := hne
  refine ⟨colKernel _ (quadratic (plus_laws h n) hv ho), ?_, col_orthogonal hv ho⟩
  intro z z' hd
  exact col_parallel hv ho z z' ((normalize_ne ho).mp hd.1) hd.2

end StabilizerRank.BFG
