module

public import StabilizerRank.Walsh

@[expose] public section

/-! Group encoding for the Bell labels, presented in reverse pair order. -/

namespace StabilizerRank.Encoding

abbrev Labels (n : ℕ) := Fin n → Bool × Bool
abbrev Label := Labels 9

def flip {n : ℕ} (x : Bits n) (c : Bool) : Bits n := fun i => x i ^^ c

/-- Add each new pair at the front, toggling every old bit when its two
entries differ. The single initial bit is the shared parity coordinate. -/
def encode : (n : ℕ) → Labels n → Bits (2*n+1)
  | 0, _ => zeroWord 1
  | n + 1, x => Fin.cons (x 0).1 (Fin.cons (x 0).2
      (flip (encode n (Fin.tail x)) ((x 0).1 ^^ (x 0).2)))

def quad : (n : ℕ) → Labels n → Bool
  | 0, _ => false
  | n + 1, x => ((x 0).1 && (x 0).2) ^^ quad n (Fin.tail x)

def lin : (n : ℕ) → Labels n → Bool
  | 0, _ => false
  | n + 1, x => ((decide ((n + 1) % 2 = 1)) && ((x 0).1 ^^ (x 0).2)) ^^ lin n (Fin.tail x)

def D (x : Label) : Bits 19 := encode 9 x

def Q (x : Label) : Bool := quad 9 x

def ℓ (x : Label) : Bool := lin 9 x

def w (x : Label) (c : Bool) : Bits 19 := flip (D x) c

end StabilizerRank.Encoding
