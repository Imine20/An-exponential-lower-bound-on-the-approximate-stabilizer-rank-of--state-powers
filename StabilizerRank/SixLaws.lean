module

public import StabilizerRank.SixDefs

@[expose] public section

/-! The additive structure on all three computational registers. -/
noncomputable section
namespace StabilizerRank.Six
open Encoding
variable {A B I : Type} {a : A → A → A} {b : B → B → B}

theorem Laws.product (ha : Laws a) (hb : Laws b) : Laws (prodAdd a b) where
  comm _ _ := Prod.ext (ha.comm _ _) (hb.comm _ _)
  assoc _ _ _ := Prod.ext (ha.assoc _ _ _) (hb.assoc _ _ _)
  cancel _ _ := Prod.ext (ha.cancel _ _) (hb.cancel _ _)

theorem Laws.pointwise (ha : Laws a) (I : Type) :
    Laws (fun x y : I → A => fun i => a (x i) (y i)) where
  comm _ _ := funext fun _ => ha.comm _ _
  assoc _ _ _ := funext fun _ => ha.assoc _ _ _
  cancel _ _ := funext fun _ => ha.cancel _ _

theorem xor_laws : Laws xor where
  comm := Bool.xor_comm
  assoc := Bool.xor_assoc
  cancel := by decide

theorem zmod_laws : Laws (fun x y : ZMod 2 => x+y) where
  comm := add_comm
  assoc := add_assoc
  cancel := by decide

theorem tri_laws (h L : ℕ) : Laws (@triAdd h L) :=
  ((zmod_laws.pointwise (Fin h)).product
    ((xor_laws.pointwise (Fin 9)).pointwise (Fin L))).product
      (((xor_laws.pointwise (Fin 9)).pointwise (Fin L)).product
        (((xor_laws.product xor_laws).pointwise (Fin 9)).pointwise (Fin L)))

end StabilizerRank.Six
