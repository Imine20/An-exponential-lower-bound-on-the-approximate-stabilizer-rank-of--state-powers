module

public import StabilizerRank.SourceProjection

@[expose] public section

/-! Removing the two local phases preserves the tripartite resource counts. -/
noncomputable section
namespace StabilizerRank.Source
open Model Triangle

variable {k : ℕ}

/-- The raw branch differs from the Bell coefficient formula by a nonzero
scalar and two phases at separate terminals. -/
theorem raw_to_branch (G : Generator k) (π : Model.Perm k) (b : Bits (N k))
    (x : State (N k)) (a : Control k) (ξ : Xi k) :
    raw G π (jGate b (toComp x)) (a,ξ) =
      multiplier (N k) (931*k) (38*k) * controlPhase G a * labelPhase ξ *
        Bell.branch eta (φ G) π b x (a,ξ) := by
  rw [← toComp_W]
  simp only [raw, WithLp.ofLp_toLp, project_toComp, W_apply, Bell.branch,
    LinearMap.coe_mk, AddHom.coe_mk, φ, eta, retain, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  have he := phase_written G a ξ
  linear_combination (walsh b e * x e * multiplier (N k) (931*k) (38*k) *
    Sampling.eta (layout k) (e ∘ π) * walsh (written G a ξ) (Sampling.split (layout k) (e ∘ π)).1) * he

private theorem local_factors {A : Type} {L q h : ℕ} {V U : Bell.Column A (Label L)}
    (X : A → ℂ) (Z : Label L → ℂ)
    (he : ∀ a ξ, V (a,ξ) = X a * Z ξ * U (a,ξ))
    (hx : ∀ a, X a ≠ 0) (hz : ∀ ξ, Z ξ ≠ 0)
    (hr : Realizable q h V) : Realizable q h U := by
  obtain ⟨R, hR, A₀, B₀, C₀, h₀⟩ := hr
  refine ⟨R, hR, fun a t u w => (X a.1)⁻¹ * A₀ a t u w, B₀,
    fun ξ u v w => (Z ξ)⁻¹ * C₀ ξ u v w, ?_⟩
  intro a b ξ
  have h := h₀ a b ξ
  unfold amplitudes at h ⊢
  rw [he] at h
  apply mul_left_cancel₀ (mul_ne_zero (hx a.1) (hz ξ))
  rw [← mul_assoc, h]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  have ha := hx a.1
  have hc := hz ξ
  field_simp

theorem realizable {G : Generator k} {π : Model.Perm k} {b : Bits (N k)} {x : State (N k)}
    (hr : Realizable (Model.q k) (controls k) (raw G π (jGate b (toComp x)))) :
    Realizable (Model.q k) (controls k) (Bell.branch eta (φ G) π b x) :=
  local_factors (fun a => multiplier (N k) (931*k) (38*k) * controlPhase G a)
    labelPhase (raw_to_branch G π b x)
    (fun a => mul_ne_zero (multiplier_ne _ _ _) (controlPhase_ne G a)) labelPhase_ne hr

end StabilizerRank.Source
