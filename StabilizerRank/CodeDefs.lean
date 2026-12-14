module

public import StabilizerRank.Selection
public import StabilizerRank.Rate

@[expose] public section

/-!
# A single code for the correction and error bounds

Definitions for the Hamming weight, the exponential per-word cost and
the target bound on the sum over nonzero control differences.
-/

noncomputable section
namespace StabilizerRank

open Finset

def wordWeight {L : ℕ} (w : Fin L → ZMod 2) : ℕ :=
  (univ.filter fun i => w i ≠ 0).card

theorem wordWeight_le {L : ℕ} (w : Fin L → ZMod 2) : wordWeight w ≤ L := by
  simpa [wordWeight] using card_filter_le univ (fun i => w i ≠ 0)

theorem wordWeight_pos {L : ℕ} {w : Fin L → ZMod 2} (hw : w ≠ 0) : 0 < wordWeight w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩

def wordCost {L : ℕ} (F : ℝ → ℝ) (m : ℕ) (w : Fin L → ZMod 2) : ℝ :=
  (2:ℝ) ^ (-(m:ℝ) * F ((wordWeight w:ℝ) / (L:ℝ)))

def codeBeta (k : ℕ) : ℝ :=
  (200 * (k:ℝ) + 1) * (2:ℝ) ^ (-(0.00002:ℝ) * (3800 * (k:ℝ)))

end StabilizerRank
