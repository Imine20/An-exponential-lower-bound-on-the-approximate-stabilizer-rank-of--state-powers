module

public import StabilizerRank.Source
public import StabilizerRank.Pauli
public import StabilizerRank.Results

@[expose] public section

/-! Boundary cases and nonzero instances, all independent of the spectral input. -/
noncomputable section
open scoped InnerProductSpace
namespace StabilizerRank.Examples
open Model Triangle
variable {k : ℕ}

theorem zero_input_is_stabilizer (n : ℕ) : Pauli.IsStabilizer (theta n) :=
  ⟨_, Pauli.clifford_id n, rfl⟩

theorem rank_one_vacuum (n : ℕ) : Pauli.chi (theta n) = 1 := by
  have h := (Pauli.vacuum_term n).chi_le
  have hn : theta n ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_theta]; norm_num)
  have hp : 0 < Pauli.chi (theta n) := Pauli.stabilizers.rank_pos
    ((map_ne_zero_iff _ (compEquiv n).symm.injective).mpr hn)
  omega

theorem close_example (k : ℕ) :
    ⟪theta (N k), theta (N k)⟫_ℂ = 1 ∧
    ‖theta (N k) - theta (N k)‖ ^ 2 ≤ (1:ℝ)/100 := by
  simp

/-- An arbitrary control vector and a single Bell column require at
most q EPR pairs between A and B. -/
theorem single_column (V : Bell.Column (Control k) (Xi k)) (ξ₀ : Xi k)
    (h : ∀ a ξ, ξ ≠ ξ₀ → V (a,ξ) = 0) : Realizable (q k) (controls k) V := by
  classical
  let e : Bits (q k) ≃ Data (L k) :=
    Fintype.equivOfCardEq (by
      simp only [Bits, Data, L, q, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
      congr 1; ring)
  let R : Resources := ⟨0,0,0,q k,0,0,0⟩
  refine ⟨R, by simp [R, Resources.Fits], ?_⟩
  refine ⟨fun a j _ _ => if e j = a.2 then V (a.1,ξ₀) else 0,
    fun b j _ _ => bellAmplitude ξ₀ (e j) b,
    fun ξ _ _ _ => if ξ = ξ₀ then 1 else 0, ?_⟩
  intro a b ξ
  by_cases hx : ξ = ξ₀
  · subst ξ
    have he (j : Bits (q k)) : e j = a.2 ↔ j = e.symm a.2 :=
      e.eq_symm_apply.symm
    simp [R, amplitudes, he, ite_mul]
  · simp [amplitudes, hx, h _ _ hx]

def nilLabel (k : ℕ) : Xi k := fun _ _ => (false,false)

theorem zero_written (G : Generator k) : written G 0 (nilLabel k) = zeroWord (m k) := by
  have h := written_add G 0 0 (nilLabel k) (nilLabel k)
  rw [zero_add, show addXi (nilLabel k) (nilLabel k) = nilLabel k from rfl] at h
  exact h.trans (by funext i; simp [Encoding.addBits, zeroWord])

theorem projected_zero {n r p s : ℕ} (l : Sampling.Layout n r p s)
    (π : Equiv.Perm (Fin n)) (w : Bits r) (hw : w ≠ zeroWord r) :
    Source.project l π (theta n) w = 0 := by
  unfold Source.project
  apply Finset.sum_eq_zero
  intro d _
  apply Finset.sum_eq_zero
  intro z _
  have h : Source.packing l w d z ∘ π.symm ≠ zeroWord n := by
    intro h
    have eq : Source.packing l w d z = zeroWord n := by
      funext i
      simpa [Function.comp, zeroWord] using congrFun h (π i)
    have he := congrArg (fun x => (Sampling.split l x).1) eq
    simp only [Source.packing, Equiv.apply_symm_apply] at he
    exact hw he
  simp [theta_apply, h]

theorem vacuum_branch {G : Generator k} (hG : Full G) (π : Perm k) :
    Realizable (q k) (controls k) (Source.raw G π (theta (N k))) := by
  apply single_column _ (nilLabel k)
  intro a ξ hξ
  have h : written G a ξ ≠ zeroWord (m k) := by
    intro he
    have t : (a,ξ) = (0,nilLabel k) :=
      written_injective hG (he.trans (zero_written G).symm)
    exact hξ (congrArg Prod.snd t)
  simp only [Source.raw, WithLp.ofLp_toLp, projected_zero _ _ _ h, zero_mul]

end StabilizerRank.Examples
