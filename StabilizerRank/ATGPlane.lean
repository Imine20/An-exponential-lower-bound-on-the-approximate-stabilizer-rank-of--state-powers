module

public import StabilizerRank.Theorem
public import StabilizerRank.ATGSites

@[expose] public section

noncomputable section
namespace StabilizerRank.ATG
open OAI.NumberTheory.Transcendence.Tensor
open Model Triangle Planar
open scoped ComplexConjugate

abbrev Left (k : ℕ) := Control k × Data (L k)
abbrev Right (k : ℕ) := Data (L k)
abbrev Four (k : ℕ) := (Left k × Left k) × (Right k × Right k)
abbrev Three (k : ℕ) := Left k × Right k × Xi k

def rectangle (k : ℕ) : Layout Plane (Four k) :=
  (Layout.wire (A false) (A true) (Left k)).prod
    (Layout.wire (B false) (B true) (Right k))

def triangle (k : ℕ) (t : Bool) : Layout Plane (Three k) :=
  (Layout.atom (A t) (Left k)).prod
    ((Layout.atom (B t) (Right k)).prod (Layout.atom 0 (Xi k)))

variable {k : ℕ}

def output (v : Y k) (i : Four k) : ℂ := entry v i.1.1 i.2.1 i.1.2 i.2.2

def source (t : Bool) (v : V k) (i : Three k) : ℂ :=
  if t then conj (amplitudes v i.1 i.2.1 i.2.2)
  else amplitudes v i.1 i.2.1 i.2.2

@[simp] theorem perim (t : Bool) : perim3 (A t) (B t) 0 = H := by
  rw [perim3, dist_AB, dist_B, dist_comm 0, dist_A]
  unfold H
  norm_num

@[simp] theorem bits_bits (n : ℕ) : bits (Bits n) = n := by
  rw [bits_eq]
  simp [Bits, Real.logb_pow]

@[simp] theorem bits_control (k : ℕ) : bits (Control k) = controls k := by
  rw [bits_eq]
  simp [Control, ZMod.card, Real.logb_pow]

@[simp] theorem bits_data (k : ℕ) : bits (Data (L k)) = q k := by
  rw [Data, bits_fun, bits_bits, Nat.card_fin]
  unfold q L
  push_cast
  ring

theorem tri_width (k : ℕ) (t : Bool) : Width (triangle k t).supp H := by
  rw [← perim t]
  refine (width_triangle _ _ _).subset ?_
  rintro s ⟨i,j,h⟩
  by_contra hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
  exact h ⟨fun e => (hs.1 e).elim, fun e => (hs.2.1 e).elim, fun e => (hs.2.2 e).elim⟩

theorem rect_width (k : ℕ) : Width (rectangle k).supp Certificate.W := by
  refine quad_width.subset ?_
  rintro s ⟨i,j,h⟩
  by_contra hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
  exact h ⟨⟨fun e => (hs.1 e).elim, fun e => (hs.2.2.1 e).elim⟩,
    fun e => (hs.2.1 e).elim, fun e => (hs.2.2.2 e).elim⟩

end StabilizerRank.ATG
