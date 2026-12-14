module

public import StabilizerRank.BFGLift
public import StabilizerRank.BFGMove

@[expose] public section

/-!
# Tripartite decomposition of a Pauli subspace

A noncommuting pair gives a full two-dimensional head. In the commuting
case a nonzero label can be made the first Z, and the X coordinate then
vanishes throughout the transformed subspace. Each step reduces the
number of data qubits by one.
-/
noncomputable section
namespace StabilizerRank.BFG
open Module
variable {n : ℕ}

theorem first_anti (n : ℕ) : anti (firstX n) (firstZ n) := by
  simp [anti, symp, firstX, firstZ]

theorem firstZ_ne (n : ℕ) : firstZ n ≠ 0 := by
  intro h
  have hh := first_anti n
  rw [h] at hh
  simp [anti, symp] at hh

theorem decomposed_all (K : Submodule (ZMod 2) (Z n)) : Decomposed K := by
  induction n with
  | zero =>
    have hz : K = ⊥ := by
      apply eq_bot_iff.mpr
      intro z _
      change z = 0
      exact Subsingleton.elim _ _
    rw [hz]
    exact decomposed_zero _
  | succ n ih =>
    by_cases hp : ∃ u ∈ K, ∃ v ∈ K, anti u v
    · obtain ⟨u,hu,v,hv,h⟩ := hp
      obtain ⟨f,_,fu,fv,L,R,hc⟩ := movePair h (first_anti n)
      apply Decomposed.transport f L R hc
      exact decompose_pair (Submodule.mem_map.mpr ⟨u,hu,fu⟩)
        (Submodule.mem_map.mpr ⟨v,hv,fv⟩) (ih _)
    by_cases hn : ∃ u ∈ K, u ≠ 0
    · obtain ⟨u,hu,h⟩ := hn
      obtain ⟨f,hf,fu,L,R,hc⟩ := moveOne h (firstZ_ne n)
      apply Decomposed.transport f L R hc
      refine decompose_diag (Submodule.mem_map.mpr ⟨u,hu,fu⟩) ?_ (ih _)
      intro w hw
      obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hw
      have hh : symp u v = 0 := (bit_cases _).resolve_right (fun h => hp ⟨u,hu,v,hv,h⟩)
      rw [← hf, fu] at hh
      simpa [symp, firstZ] using hh
    · push Not at hn
      have hz : K = ⊥ := eq_bot_iff.mpr (fun z hz => show z = 0 from hn z hz)
      rw [hz]
      exact decomposed_zero _

theorem decompose (K : Submodule (ZMod 2) (Z n)) :
    ∃ r s t : ℕ, t + r + s = n ∧ 2*r + s = finrank (ZMod 2) K ∧
      ∃ (X Y : Q n → Bits t → Bits r → Bits s → ℂ)
        (C : Z n → Bits r → Bits r → Bits s → ℂ),
      ∀ z ∈ K, ∀ x y, pauli z x y =
        ∑ ab, ∑ ac, ∑ bc, ∑ g, X x ab ac g * Y y ab bc g * C z ac bc g :=
  decomposed_all K

end StabilizerRank.BFG
