module

public import StabilizerRank.BFGAssemble
public import StabilizerRank.BFGCoordinates
public import StabilizerRank.BFGCosets
public import StabilizerRank.BFGColumns
public import StabilizerRank.BFGDecompose

@[expose] public section

/-!
# Bell-column tripartite stabilizer restriction

The occupied columns split into orthogonal cosets of a binary Pauli
subspace. Its noncommuting pairs contribute one AC and one BC index per
pair. The commuting directions contribute GHZ indices. The remaining
data qubits give AB indices. We encode the occupied cosets on additional
AC indices, whose number is bounded by both the control register and
the codimension of the Pauli subspace.
-/
noncomputable section
namespace StabilizerRank.BFG
open Triangle

set_option maxHeartbeats 600000 in
theorem tripartite : Six.TripartiteInput := by
  intro h L V o ho hq
  obtain ⟨hv,hne⟩ := scaled_pure ho hq
  obtain ⟨K,hp,ho'⟩ := column_cosets (coefs V) hv hne
  obtain ⟨j,hj,hjn,rep,U,C,hmem,hv'⟩ := arrange (coefs V) hne K hp ho'
  obtain ⟨r,s,t,ht,hf,X,Y,F,hK⟩ := decompose K
  refine ⟨⟨0,0,0,t,j+r,r,s⟩, ?_, ?_⟩
  · simp only [Resources.Fits]
    omega
  · refine ⟨(fun u => Acoef U rep X u.1 ((blocks L).symm u.2)),
      (fun y => Y ((blocks L).symm y)),
      (fun ξ => Zcoef C rep F ((labels L).symm ξ)), ?_⟩
    rintro ⟨a,x⟩ y ξ
    obtain ⟨x,rfl⟩ := (blocks L).surjective x
    obtain ⟨y,rfl⟩ := (blocks L).surjective y
    obtain ⟨z,rfl⟩ := (labels L).surjective ξ
    rw [decode]
    simp only [Equiv.symm_apply_apply]
    exact assemble (coefs V) K rep U C hmem hv' X Y F hK a z x y

end StabilizerRank.BFG
