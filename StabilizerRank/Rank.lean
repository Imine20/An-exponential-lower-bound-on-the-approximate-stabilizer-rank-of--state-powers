module

public import StabilizerRank.Tensor
public import StabilizerRank.Spanning

@[expose] public section

/-!
# Rank as a minimum over finite superpositions

A dictionary is given in error coordinates. Scalar multiples are free and
the cost of a sum is the sum of the numbers of leaves. Full spanning follows
from the Walsh orbit of the computational zero state, so no finiteness
hypothesis on the rank is needed.
-/

noncomputable section
open scoped InnerProductSpace

namespace StabilizerRank

/-- The three closure properties used in the reduction. -/
structure Dictionary where
  atom : (n : ℕ) → State n → Prop
  vacuum : ∀ n, atom n (flat n)
  signs : ∀ {n} (b : Bits n) {v : State n}, atom n v → atom n (W b v)
  pair : ∀ {m n} {x : State m} {y : State n},
    atom m x → atom n y → atom (m+n) (tensor x y)

namespace Dictionary

variable (D : Dictionary) {n m : ℕ}

/-- A finite linear combination with k atom occurrences. -/
inductive Expansion {n : ℕ} : State n → ℕ → Prop
  | zero : Expansion 0 0
  | leaf {x} : D.atom n x → Expansion x 1
  | scale (a : ℂ) {x k} : Expansion x k → Expansion (a • x) k
  | add {x y k l} : Expansion x k → Expansion y l → Expansion (x+y) (k+l)

theorem expansion_exists (v : State n) : ∃ k, D.Expansion v k := by
  obtain ⟨c, hc⟩ := flat_spans v
  have hs (s : Finset (Bits n)) :
      D.Expansion (∑ b ∈ s, c b • W b (flat n)) s.card := by
    induction s using Finset.induction_on with
    | empty => simpa using (Expansion.zero (D := D) (n := n))
    | @insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.card_insert_of_notMem hb, Nat.add_comm]
      exact Expansion.add (Expansion.scale _ (.leaf (D.signs b (D.vacuum n)))) ih
  exact ⟨_, hc ▸ hs Finset.univ⟩

open Classical in
def rank (v : State n) : ℕ := Nat.find (D.expansion_exists v)

theorem minimal {v : State n} {k : ℕ} (h : D.Expansion v k) : D.rank v ≤ k := by
  classical
  exact Nat.find_min' (D.expansion_exists v) h

theorem expansion (v : State n) : D.Expansion v (D.rank v) := by
  classical
  exact Nat.find_spec (D.expansion_exists v)

@[simp] theorem rank_zero : D.rank (0 : State n) = 0 :=
  Nat.eq_zero_of_le_zero (D.minimal .zero)

theorem rank_pos {v : State n} (hv : v ≠ 0) : 0 < D.rank v := by
  have aux {x : State n} {k : ℕ} (h : D.Expansion x k) : k = 0 → x = 0 := by
    induction h with
    | zero => simp
    | leaf => simp
    | scale a _ ih => exact fun hk => by rw [ih hk, smul_zero]
    | add _ _ ihx ihy =>
      intro hk
      rw [ihx (by omega), ihy (by omega), add_zero]
  exact Nat.pos_of_ne_zero fun h => hv (aux (D.expansion v) h)

theorem rank_add (x y : State n) : D.rank (x+y) ≤ D.rank x + D.rank y :=
  D.minimal (.add (D.expansion x) (D.expansion y))

theorem rank_smul (a : ℂ) (x : State n) : D.rank (a • x) ≤ D.rank x :=
  D.minimal (.scale a (D.expansion x))

theorem expansion_W (b : Bits n) {x : State n} {k : ℕ} (hx : D.Expansion x k) :
    D.Expansion (W b x) k := by
  induction hx with
  | zero =>
    have h : W b 0 = 0 := by ext; simp
    rw [h]
    exact .zero
  | leaf h => exact .leaf (D.signs b h)
  | @scale a v k _ ih =>
    have h : W b (a • v) = a • W b v := by ext; simp [mul_left_comm]
    rw [h]
    exact .scale a ih
  | @add x y k l _ _ ihx ihy =>
    have h : W b (x+y) = W b x + W b y := by ext; simp [mul_add]
    rw [h]
    exact .add ihx ihy

theorem rank_W (b : Bits n) (x : State n) : D.rank (W b x) ≤ D.rank x :=
  D.minimal (D.expansion_W b (D.expansion x))

theorem expansion_tensor {x : State m} {y : State n} {k l : ℕ}
    (ex : D.Expansion x k) (ey : D.Expansion y l) :
    D.Expansion (tensor x y) (k*l) := by
  induction ex with
  | zero => rw [tensor_zero_left, zero_mul]; exact .zero
  | scale a _ ih => rw [tensor_smul_left]; exact .scale a ih
  | add _ _ ihx ihy => rw [tensor_add_left, add_mul]; exact .add ihx ihy
  | leaf hx =>
    rw [one_mul]
    induction ey with
    | zero => rw [tensor_zero_right]; exact .zero
    | leaf hy => exact .leaf (D.pair hx hy)
    | scale a _ ih => rw [tensor_smul_right]; exact .scale a ih
    | add _ _ ihx ihy => rw [tensor_add_right]; exact .add ihx ihy

theorem rank_tensor (x : State m) (y : State n) :
    D.rank (tensor x y) ≤ D.rank x * D.rank y :=
  D.minimal (D.expansion_tensor (D.expansion x) (D.expansion y))

theorem rank_copies (x : State n) (t : ℕ) : D.rank (copies x t) ≤ (D.rank x) ^ t := by
  induction t with
  | zero =>
    have hf : theta 0 = flat 0 := by
      apply PiLp.ext
      intro e
      have he : e = zeroWord 0 := funext fun i => Fin.elim0 i
      simp [theta_apply, he, flat]
    change D.rank (theta 0) ≤ _
    rw [hf, pow_zero]
    exact D.minimal (.leaf (D.vacuum 0))
  | succ t ih =>
    change D.rank (tensor (copies x t) x) ≤ _
    rw [pow_succ]
    exact (D.rank_tensor _ _).trans (Nat.mul_le_mul_right _ ih)

/-- Approximation is by an arbitrary vector, with no unit-norm constraint. -/
theorem feasible (θ : State n) (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ k, ∃ v : State n, ‖θ - v‖ ≤ ε ∧ D.rank v = k :=
  ⟨D.rank θ, θ, by simpa using hε, rfl⟩

open Classical in
def approxRank (θ : State n) (ε : ℝ) (hε : 0 ≤ ε) : ℕ :=
  Nat.find (D.feasible θ ε hε)

theorem approxRank_spec (θ : State n) (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ v : State n, ‖θ - v‖ ≤ ε ∧ D.rank v = D.approxRank θ ε hε := by
  classical
  exact Nat.find_spec (D.feasible θ ε hε)

theorem approxRank_le (θ v : State n) {ε : ℝ} (hε : 0 ≤ ε) (h : ‖θ - v‖ ≤ ε) :
    D.approxRank θ ε hε ≤ D.rank v := by
  classical
  exact Nat.find_min' (D.feasible θ ε hε) ⟨v, h, rfl⟩

end Dictionary
end StabilizerRank
