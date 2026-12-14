module

public import StabilizerRank.EncodingJoint

@[expose] public section

/-! A computational-basis branch before local phase removal. -/
noncomputable section
namespace StabilizerRank.Source
open Model

variable {n m P S k : ℕ}

def packing (l : Sampling.Layout n m P S) (r : Bits m) (d : Bits P) (z : Bits S) : Bits n :=
  (Sampling.split l).symm (r, (fun i => (d i,d i)), z)

/-- The two supported entries per projected pair are 1 and -i.
A single-bit plus bra has both entries one. This omits only scalar
normalizations independent of the computational basis string. -/
def beta (d : Bits P) : ℂ := ∏ i, if d i then -Complex.I else 1

def project (l : Sampling.Layout n m P S) (π : Equiv.Perm (Fin n))
    (v : State n) (r : Bits m) : ℂ :=
  ∑ d : Bits P, ∑ z : Bits S, beta d * v (packing l r d z ∘ π.symm)

/-- Restrict to the binary encoding, implement the quadratic sign,
and attach the Bell vector indexed by the column. The latter is
expanded in `Triangle.amplitudes`. -/
def raw (G : Generator k) (π : Model.Perm k) (v : State (N k)) :
    Bell.Column (Control k) (Xi k) :=
  WithLp.toLp 2 fun x =>
    project (layout k) π v (written G x.1 x.2) * quadraticSign G x.1 x.2

end StabilizerRank.Source
