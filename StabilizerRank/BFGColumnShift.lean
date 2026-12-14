module

public import StabilizerRank.SixDifferences

@[expose] public section

/-! A shift along the affine support acts on amplitude ratios by the polar sign. -/
noncomputable section
namespace StabilizerRank.Six
variable {A : Type} {add : A → A → A} {v : A → ℂ} {o d x b : A}

theorem normalize_ne (ho : v o ≠ 0) :
    normalize add v o d ≠ 0 ↔ v (add o d) ≠ 0 := by
  exact ⟨fun h he => h (by rw [normalize,he,zero_div]), fun h => div_ne_zero h ho⟩

theorem support_shift (h : Laws add) (hv : Pure add v) (ho : v o ≠ 0)
    (hd : v (add o d) ≠ 0) : v (add x d) ≠ 0 ↔ v x ≠ 0 := by
  have hh {y : A} (hy : v y ≠ 0) : v (add y d) ≠ 0 := by
    have he := affine_support h hv hy ho hd
    rwa [← h.assoc, h.cancel] at he
  exact ⟨fun hx => (h.cancel x d) ▸ hh hx, hh⟩

theorem support_diff (h : Laws add) (hv : Pure add v) (ho : v o ≠ 0)
    (hx : v x ≠ 0) (hd : v (add x d) ≠ 0) : v (add o d) ≠ 0 := by
  have he := affine_support h hv ho hx hd
  rwa [← h.assoc, h.cancel] at he

theorem diff_shift (h : Laws add) (hv : Pure add v) (ho : v o ≠ 0)
    (hd : v (add o d) ≠ 0) (hb : v (add o b) ≠ 0) (hx : v x ≠ 0) :
    diff add v d (add x b) = polar add (normalize add v o) d b * diff add v d x :=
  (div_eq_iff (div_ne_zero ((support_shift h hv ho hd).mpr hx) hx)).mp
    (second_constant h hv ho hx hd hb)

theorem cross_shift (h : Laws add) (hv : Pure add v) (ho : v o ≠ 0)
    (hd : v (add o d) ≠ 0) (hb : v (add o b) ≠ 0) (x : A) :
    v (add (add x b) d) * star (v (add x b)) =
      polar add (normalize add v o) d b * (v (add x d) * star (v x)) := by
  by_cases hx : v x ≠ 0
  · have hy := (support_shift h hv ho hb).mpr hx
    have hm := modulus_constant h hv hx hy
    have hc (y : A) (he : v y ≠ 0) :
        v (add y d) * star (v y) = diff add v d y * (‖v y‖ ^ 2 : ℝ) := by
      rw [diff, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
      field_simp
    rw [hc _ hy, hc _ hx, hm, diff_shift h hv ho hd hb hx, mul_assoc]
  · have hy := mt (support_shift h hv ho hb (x := x)).mp hx
    rw [not_not.mp hx, not_not.mp hy]
    simp

end StabilizerRank.Six
