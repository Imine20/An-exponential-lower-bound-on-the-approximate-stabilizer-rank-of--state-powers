module

public import StabilizerRank.Results
public import StabilizerRank.BellMetric

@[expose] public section

/-!
# Specializing the planar spectral input

The functions below are the unnormalized spectral points Φ, restricted
to the two triangles and the rectangle. On the reflected triangle the
input to the point is the conjugate column. Correlation is in the
upper-bound formulation of the supremum, with the logarithm in base two.
-/
noncomputable section
open scoped InnerProductSpace
namespace StabilizerRank.Planar
open Bell Model

abbrev V (k : ℕ) := Column (Control k) (Xi k)
abbrev Y (k : ℕ) := Output (Control k) (Xi k)
def base (k : ℕ) : ℝ := 2 * q k + 0.56 * controls k
def target (k : ℕ) : ℝ := 4 * q k + 2 * controls k
def H : ℝ := 1 + 0.56
def cost (d w : ℝ) : ℝ := (2:ℝ) ^ (d / w)

variable {k : ℕ}
def cosineSq (v : Y k) : ℝ :=
  ‖⟪identity (Control k) (Xi k), v⟫_ℂ‖ ^ 2 /
    (‖identity (Control k) (Xi k)‖ ^ 2 * ‖v‖ ^ 2)

theorem cost_pos (d w : ℝ) : 0 < cost d w := Real.rpow_pos_of_pos (by norm_num) _

theorem cost_sub (a b w : ℝ) : cost (a-b) w = cost a w / cost b w := by
  rw [cost, sub_div, Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
  rfl

theorem cost_log (d w r : ℝ) (hw : 0 < w) (hr : 0 < r) :
    cost (d + w * Real.logb 2 r) w = r * cost d w := by
  rw [cost, add_div, mul_div_cancel_left₀ _ hw.ne',
    Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_logb (by norm_num) (by norm_num) hr,
    mul_comm]
  rfl

/-- Consequences needed from each ordinary system, on just the formats
used in the proof. Triangle restriction is stated for the actual EPR/GHZ
index contraction. The output star at C costs at most w(I). -/
structure Family (k : ℕ) where
  Index : Type
  [inh : Nonempty Index]
  tri : Bool → Index → V k → ℝ
  out : Index → Y k → ℝ
  tri_zero : ∀ t i, tri t i 0 = 0
  tri_scale : ∀ t i (c : ℂ) v, tri t i (c • v) ≤ tri t i v
  tri_add : ∀ t i v u, tri t i (v+u) ≤ tri t i v + tri t i u
  tri_restrict : ∀ t i R v, Triangle.Restricts R v → tri t i v ≤ cost R.cost H
  out_zero : ∀ i, out i 0 = 0
  out_neg : ∀ i v, out i (-v) = out i v
  out_add : ∀ i v u, out i (v+u) ≤ out i v + out i u
  out_nn : ∀ i v, 0 ≤ out i v
  star : ∀ i v, out i v ≤ cost (target k) Certificate.W
  pair : ∀ i v u d e, tri false i v ≤ cost d H → tri true i u ≤ cost e H →
    out i (contract v u) ≤ cost (d+e) Certificate.W
  corr : ∀ v, 0 < cosineSq v → ∀ d : ℝ, (∀ i, out i v ≤ cost d Certificate.W) →
    target k - Certificate.W * Real.logb 2 ((cosineSq v)⁻¹) ≤ d

namespace Family
variable (P : Family k)

def ratio (i : P.Index) (v : Y k) := P.out i v / cost (target k) Certificate.W

/-- No maximizer is required. The lower bound applies to the least
upper bound over the whole family. -/
theorem correlation (v : Y k) (hv : 0 < cosineSq v) :
    cosineSq v ≤ ⨆ i, P.ratio i v := by
  have := P.inh
  have h0 := cost_pos (target k) Certificate.W
  have hb : BddAbove (Set.range fun i => P.ratio i v) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (div_le_one h0).mpr (P.star i v)
  let s := ⨆ i, P.ratio i v
  have hs (i : P.Index) : P.ratio i v ≤ s := le_ciSup hb i
  have hsn : 0 ≤ s := by
    obtain ⟨i⟩ := P.inh
    exact (div_nonneg (P.out_nn i v) h0.le).trans (hs i)
  by_contra! h
  have hlt : s < cosineSq v := h
  let r := (s + cosineSq v) / 2
  have hr : 0 < r := by unfold r; linarith
  have hsr : s ≤ r := by unfold r; linarith
  have hr' : r < cosineSq v := by unfold r; linarith
  have ht := P.corr v hv (target k + Certificate.W * Real.logb 2 r)
    (fun i => by
      rw [cost_log _ _ _ Certificate.W_pos hr]
      exact (div_le_iff₀ h0).mp ((hs i).trans hsr))
  rw [Real.logb_inv] at ht
  have hl := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) hr hr'
  linarith only [ht, mul_lt_mul_of_pos_left hl Certificate.W_pos]

def normalized : Spec k where
  ι := P.Index
  inh := P.inh
  Q := P.ratio
  triangle t i v := P.tri t i v / cost (base k) H
  tri_zero t i := by simp [P.tri_zero]
  tri_scale t i c v := div_le_div_of_nonneg_right (P.tri_scale t i c v) (cost_pos _ _).le
  tri_add t i v u := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (P.tri_add _ _ _ _) (cost_pos _ _).le
  Q_zero i := by simp [ratio, P.out_zero]
  Q_add i v u := by
    unfold ratio
    rw [← add_div]
    exact div_le_div_of_nonneg_right (P.out_add _ _ _) (cost_pos _ _).le
  Q_neg i v := by rw [ratio, P.out_neg]; rfl
  contraction i v u a b ha hb hv hu := by
    have hbase := cost_pos (base k) H
    have hH : 0 < H := by norm_num [H]
    have hp := P.pair i v u (base k + H * Real.logb 2 a) (base k + H * Real.logb 2 b)
      (by rw [cost_log _ _ _ hH ha]; exact (div_le_iff₀ hbase).mp hv)
      (by rw [cost_log _ _ _ hH hb]; exact (div_le_iff₀ hbase).mp hu)
    refine (div_le_div_of_nonneg_right hp (cost_pos (target k) Certificate.W).le).trans_eq ?_
    rw [← cost_sub]
    unfold price cost target base H
    congr 2
    ring
  correlation := P.correlation

theorem normalized_restrict (t : Bool) (i : P.normalized.ι) (R : Triangle.Resources)
    (v : V k) (h : Triangle.Restricts R v) :
    P.normalized.triangle t i v ≤ R.price (q k) (controls k) := by
  refine (div_le_div_of_nonneg_right (P.tri_restrict t i R v h)
    (cost_pos (base k) H).le).trans_eq ?_
  rw [← cost_sub]
  rfl

end Family
end StabilizerRank.Planar
