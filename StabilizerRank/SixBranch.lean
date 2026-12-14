module

public import StabilizerRank.SixBranchPhase

@[expose] public section

/-!
# Six-copy invariance under the computational-basis branch

This argument sums over the packed coordinates of the projected qubits
and applies the Bell amplitudes before the two final local phase removals.
-/
noncomputable section
namespace StabilizerRank.Six
open Encoding Model Triangle Source
variable {n m P S k : ℕ}

theorem packing_add (l : Sampling.Layout n m P S)
    (x y : Bits m) (d e : Bits P) (z t : Bits S) :
    packing l (addBits x y) (addBits d e) (addBits z t) =
      addBits (packing l x d z) (packing l y e t) := by
  have h (u v : Bits n) :
      Sampling.split l (addBits u v) =
        (addBits (Sampling.split l u).1 (Sampling.split l v).1,
         addLabels (Sampling.split l u).2.1 (Sampling.split l v).2.1,
         addBits (Sampling.split l u).2.2 (Sampling.split l v).2.2) := rfl
  apply (Sampling.split l).injective
  rw [h]
  simp only [packing, Equiv.apply_symm_apply]
  rfl

theorem project_pure (l : Sampling.Layout n m P S) (π : Equiv.Perm (Fin n))
    (v : State n) (hv : Pure addBits (fun e => v e)) :
    Pure addBits (project l π v) := by
  let t := prodAdd (prodAdd (@addBits m) (@addBits P)) (@addBits S)
  let f := fun r : (Bits m × Bits P) × Bits S => packing l r.1.1 r.1.2 r.2 ∘ π.symm
  have hf : ∀ r s, f (t r s) = addBits (f r) (f s) := by
    intro r s
    simp only [f, t, prodAdd, packing_add]
    rfl
  have h₁ := hv.pull (b:=t) f hf
  have h₂ := (pure_beta (P:=P)).pull (b:=t) (fun r => r.1.2) (fun _ _ => rfl)
  exact (h₂.mul h₁).sum.sum

theorem raw_pure (G : Generator k) (π : Model.Perm k) (v : State (Model.N k))
    (hv : Pure addBits (fun e => v e)) :
    Pure triAdd (fun x => Triangle.amplitudes (Source.raw G π v) x.1 x.2.1 x.2.2) := by
  let t := @triAdd (controls k) (Model.L k)
  have h₁ := (project_pure (layout k) π v hv).pull (b:=t)
    (fun x => written G x.1.1 x.2.2)
    (fun x y => written_add G x.1.1 y.1.1 x.2.2 y.2.2)
  have h₂ := (pure_quadratic G).pull (b:=t)
    (fun x => (x.1.1,x.2.2)) (fun _ _ => rfl)
  exact (h₁.mul h₂).mul pure_bell

end StabilizerRank.Six
