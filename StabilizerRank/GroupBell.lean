module

public import StabilizerRank.BellBasis

@[expose] public section

noncomputable section
namespace StabilizerRank.Triangle

def groupBell (ξ : Encoding.Label) (x y : Bits 9) : ℂ :=
  ∏ i, bellBit (ξ i) (x i) (y i)

end StabilizerRank.Triangle
