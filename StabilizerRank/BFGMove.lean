module

public import StabilizerRank.BFGTurn

@[expose] public section

/-! Move one nonzero label or a symplectic pair by transvections. -/
noncomputable section
namespace StabilizerRank.BFG
variable {n : ℕ}

theorem directly {x y : Z n} (h : anti x y) : transvect (x+y) x = y := by
  have he : symp x (x+y) = 1 := by rw [symp_add_right, symp_self, zero_add]; exact h
  change turn _ _ = _
  rw [turn_next he, ← add_assoc, z_twice, zero_add]

theorem common_dual {x y : Z n} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ z, anti x z ∧ anti y z := by
  obtain ⟨u,hu⟩ := dual_exists hx
  obtain ⟨v,hv⟩ := dual_exists hy
  rcases bit_cases (symp y u) with hyu|hyu
  · rcases bit_cases (symp x v) with hxv|hxv
    · exact ⟨u+v, by rw [anti, symp_add_right, hu, hxv, add_zero],
        by rw [anti, symp_add_right, hyu, hv, zero_add]⟩
    · exact ⟨v,hxv,hv⟩
  · exact ⟨u,hu,hyu⟩

theorem moveOne {u u' : Z n} (h : u ≠ 0) (h' : u' ≠ 0) :
    ∃ f : Z n ≃ₗ[ZMod 2] Z n, (∀ a b, symp (f a) (f b) = symp a b) ∧ f u = u' ∧
      ∃ L R : Mat n, ∀ w, ∃ c : ℂ, pauli w = c • (L * pauli (f w) * R) := by
  obtain ⟨z,hz,hz'⟩ := common_dual h h'
  have hf := (transvect_lifted (u+z)).comp (transvect_lifted (z+u'))
  refine ⟨_,hf.1,?_,hf.2⟩
  rw [LinearEquiv.trans_apply, directly hz, directly (by rw [anti, symp_swap]; exact hz')]

private theorem keep {a x y : Z n} (hx : anti a x) (hy : anti a y) :
    transvect (x+y) a = a :=
  turn_same (by rw [symp_add_right, show symp a x = 1 from hx,
    show symp a y = 1 from hy, bit_twice])

private theorem move_second {a x y : Z n} (hx : anti a x) (hy : anti a y) :
    ∃ f : Z n ≃ₗ[ZMod 2] Z n, Lifted f ∧ f a = a ∧ f x = y := by
  rcases bit_cases (symp x y) with h|h
  · have hx' : anti a (x+a) := by rw [anti, symp_add_right, symp_self, add_zero]; exact hx
    have ht : transvect a x = x+a := turn_next (by rw [symp_swap]; exact hx)
    have ht' : transvect a a = a := turn_same (symp_self a)
    have hxy : anti (x+a) y := by rw [anti, symp_add, h, zero_add]; exact hy
    exact ⟨_, (transvect_lifted a).comp (transvect_lifted (x+a+y)),
      by rw [LinearEquiv.trans_apply, ht', keep hx' hy],
      by rw [LinearEquiv.trans_apply, ht, directly hxy]⟩
  · exact ⟨_, transvect_lifted (x+y), keep hx hy, directly h⟩

theorem movePair {u v u' v' : Z n} (h : anti u v) (h' : anti u' v') :
    ∃ f : Z n ≃ₗ[ZMod 2] Z n, (∀ a b, symp (f a) (f b) = symp a b) ∧ f u = u' ∧ f v = v' ∧
      ∃ L R : Mat n, ∀ w, ∃ c : ℂ, pauli w = c • (L * pauli (f w) * R) := by
  have hn {a b : Z n} (hh : anti a b) : a ≠ 0 := by
    rintro rfl
    simp [anti,symp] at hh
  obtain ⟨f,hf,hu,hM⟩ := moveOne (hn h) (hn h')
  obtain ⟨g,hg,ha,hv⟩ := move_second (show anti u' (f v) by rw [← hu,anti,hf]; exact h) h'
  have hc := (show Lifted f from ⟨hf,hM⟩).comp hg
  exact ⟨_,hc.1, by rw [LinearEquiv.trans_apply,hu,ha],hv,hc.2⟩

end StabilizerRank.BFG
