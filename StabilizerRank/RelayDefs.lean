module

public import StabilizerRank.Factor
public import StabilizerRank.BellMetric
public import StabilizerRank.GroupBell

@[expose] public section

/-!
# A network in computational coordinates

Each relay sees exactly its two swapped data bundles and a shared label.
The central tensor sees the label, both controls and the four unswapped
bundles. All arrays are arbitrary. Their shapes do not refer to error words,
the code, or the contraction that will be represented.
-/
noncomputable section
namespace StabilizerRank.Model
open Bell Triangle Routing Certificate Finset

variable {k : ℕ}

abbrev Outside {n : ℕ} (U : Finset (Fin n)) := {j : Fin n // j ∉ U}
abbrev Blocks (I : Type) := I → Bits 9
def takeBlocks {n : ℕ} (U : Finset (Fin n)) (x : Data n) : Blocks U :=
  fun i => x i
def restBlocks {n : ℕ} (U : Finset (Fin n)) (x : Data n) : Blocks (Outside U) :=
  fun i => x i

def Network (U : Finset (Fin (L k))) (D : Type) [Fintype D]
    (V : Output (Control k) (Xi k)) : Prop :=
  ∃ (H : D → Control k → Control k →
       Blocks (Outside U) → Blocks (Outside U) → Blocks (Outside U) → Blocks (Outside U) → ℂ)
    (P M : D → Blocks U → Blocks U → ℂ),
    ∀ b c x y x' y', entry V (b,x) y (c,x') y' =
      ∑ z : D, H z b c (restBlocks U x) (restBlocks U y)
        (restBlocks U x') (restBlocks U y') *
        P z (takeBlocks U x) (takeBlocks U y') * M z (takeBlocks U y) (takeBlocks U x')

def WireLaw (S : Spec k) : Prop :=
  ∀ (U : Finset (Fin (L k))) (D : Type) [Fintype D] [Nonempty D]
    (V : Output (Control k) (Xi k)), Network U D V → ∀ i,
      S.Q i V ≤ (2:ℝ)^((wireCost (q k) (controls k) ((U.card:ℝ)/L k)
        (Fintype.card D) - (4*(q k:ℝ)+2*controls k))/Certificate.W)

/-- A single group identity suffices to factor all the marked bundles. -/
def GroupIdentity : Prop :=
  ∀ w : Bits 19, ∃ f g : Bits 9 → Bits 9 → ℂ, ∀ x y x' y' : Bits 9,
    (∑ ξ : Encoding.Label, walsh (Encoding.D ξ) w *
      (if Encoding.Q ξ then (-1:ℂ) else 1) * groupBell ξ x y * groupBell ξ x' y') =
       f x y' * g y x'

def groups (G : Generator k) (a : Control k) : Finset (Fin (L k)) :=
  univ.filter (fun j => encodeRow G a j ≠ 0)

theorem mem_groups (G : Generator k) (a : Control k) (j : Fin (L k)) :
    code G a j = true ↔ j ∈ groups G a := by
  simp [code, groups]

theorem marked_coord (G : Generator k) (a : Control k) (j : Fin (L k)) (i : Fin 19) :
    coord k (j,i) ∈ marked G a ↔ j ∈ groups G a := by
  change coord k (j,i) ∈ ((groups G a ×ˢ (univ : Finset (Fin 19))).map
    (coord k).toEmbedding) ↔ _
  simp

def slice (k : ℕ) (w : Bits (m k)) (j : Fin (L k)) : Bits 19 := fun i => w (coord k (j,i))

theorem walsh_groups (ξ : Xi k) (w : Bits (m k)) :
    walsh (plain ξ) w = ∏ j, walsh (Encoding.D (ξ j)) (slice k w j) := by
  unfold walsh
  rw [← Equiv.prod_comp (coord k), Fintype.prod_prod_type]
  simp [plain, slice]
  rfl

def unmarkedWord (G : Generator k) (a : Control k)
    (ξ : Outside (groups G a) → Encoding.Label) : Bits (m k) := fun i =>
  if h : ((coord k).symm i).1 ∉ groups G a then
    Encoding.D (ξ ⟨_,h⟩) ((coord k).symm i).2 else false

theorem omitMarked_eq (G : Generator k) (a : Control k) (ξ : Xi k) :
    omitMarked (marked G a) (plain ξ) = unmarkedWord G a (fun j => ξ j) := by
  funext i
  obtain ⟨⟨j,t⟩,rfl⟩ := (coord k).surjective i
  by_cases hj : j ∈ groups G a <;> simp [omitMarked, marked_coord, plain, unmarkedWord, hj]

end StabilizerRank.Model
