module

public import StabilizerRank.BFGDefs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Removing the first pair of binary coordinates

If the first X and Z directions lie in the subspace, projection to the
tail drops dimension by two. If only Z is needed and every X component
vanishes there, it drops dimension by one.
-/
noncomputable section
namespace StabilizerRank.BFG
open Module
variable {n : ℕ}

def firstX (n : ℕ) : Z (n+1) := (Pi.single 0 1,0)
def firstZ (n : ℕ) : Z (n+1) := (0,Pi.single 0 1)

def dropPair (z : Z (n+1)) : Z n :=
  (fun i => z.1 i.succ, fun i => z.2 i.succ)

def tailMap (K : Submodule (ZMod 2) (Z (n+1))) : K →ₗ[ZMod 2] Z n where
  toFun z := dropPair z.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tailSpace (K : Submodule (ZMod 2) (Z (n+1))) : Submodule (ZMod 2) (Z n) :=
  LinearMap.range (tailMap K)

theorem mem_tailSpace {K : Submodule (ZMod 2) (Z (n+1))} {z : Z (n+1)} (h : z ∈ K) :
    dropPair z ∈ tailSpace K := ⟨⟨z,h⟩,rfl⟩

abbrev HeadSpace (K : Submodule (ZMod 2) (Z (n+1))) := LinearMap.ker (tailMap K)

private theorem head_ext {K : Submodule (ZMod 2) (Z (n+1))} {u v : HeadSpace K}
    (hx : u.val.val.1 0 = v.val.val.1 0) (hz : u.val.val.2 0 = v.val.val.2 0) :
    u = v := by
  have h : dropPair u.val.val = dropPair v.val.val :=
    (LinearMap.mem_ker.mp u.property).trans (LinearMap.mem_ker.mp v.property).symm
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (funext (Fin.cases hx (fun i => congrFun (congrArg Prod.fst h) i)))
    (funext (Fin.cases hz (fun i => congrFun (congrArg Prod.snd h) i)))

theorem tail_finrank_two {K : Submodule (ZMod 2) (Z (n+1))}
    (hx : firstX n ∈ K) (hz : firstZ n ∈ K) :
    finrank (ZMod 2) (tailSpace K) + 2 = finrank (ZMod 2) K := by
  let f : HeadSpace K →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    { toFun := fun u => (u.val.val.1 0,u.val.val.2 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => head_ext (congrArg Prod.fst h) (congrArg Prod.snd h), ?_⟩
    rintro ⟨a,b⟩
    refine ⟨⟨⟨a • firstX n + b • firstZ n, K.add_mem (K.smul_mem a hx) (K.smul_mem b hz)⟩,
      ?_⟩, ?_⟩
    · change dropPair (a • firstX n + b • firstZ n) = 0
      ext i <;> simp [dropPair, firstX, firstZ]
    · simp [f, firstX, firstZ]
  have hdim : finrank (ZMod 2) (HeadSpace K) = 2 := by
    rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_prod]
    simp
  exact (congrArg (fun i => finrank (ZMod 2) (tailSpace K) + i) hdim.symm).trans
    (tailMap K).finrank_range_add_finrank_ker

theorem tail_finrank_one {K : Submodule (ZMod 2) (Z (n+1))}
    (hz : firstZ n ∈ K) (hx : ∀ w ∈ K, w.1 0 = 0) :
    finrank (ZMod 2) (tailSpace K) + 1 = finrank (ZMod 2) K := by
  let f : HeadSpace K →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u => u.val.val.2 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    refine ⟨fun u v h => head_ext ((hx _ u.val.property).trans (hx _ v.val.property).symm) h, ?_⟩
    intro b
    refine ⟨⟨⟨b • firstZ n, K.smul_mem b hz⟩, ?_⟩, ?_⟩
    · change dropPair (b • firstZ n) = 0
      ext i <;> simp [dropPair, firstZ]
    · simp [f, firstZ]
  have hdim : finrank (ZMod 2) (HeadSpace K) = 1 := by
    rw [(LinearEquiv.ofBijective f hf).finrank_eq]
    simp
  exact (congrArg (fun i => finrank (ZMod 2) (tailSpace K) + i) hdim.symm).trans
    (tailMap K).finrank_range_add_finrank_ker

end StabilizerRank.BFG
