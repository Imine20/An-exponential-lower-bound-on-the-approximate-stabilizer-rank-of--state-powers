module

public import StabilizerRank.Comparison
public import StabilizerRank.EncodingDefs
public import StabilizerRank.Routing
public import StabilizerRank.Sampling
public import StabilizerRank.Code

@[expose] public section

/-! The retained groups, the two independent permutations, and the
Bell-basis phases of Section 3. The group order is the order of
`finProdFinEquiv`. -/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace StabilizerRank.Model

open Bell Certificate
abbrev N (k : ℕ) := 5700*k
abbrev m (k : ℕ) := 3800*k
abbrev L (k : ℕ) := 200*k
abbrev q (k : ℕ) := 1800*k
abbrev Xi (k : ℕ) := Fin (L k) → Encoding.Label
abbrev Perm (k : ℕ) := Equiv.Perm (Fin (N k))
abbrev Spec (k : ℕ) := Spectrum (Control k) (Xi k) (q k) (controls k)

variable {k : ℕ}

def layout (k : ℕ) : Sampling.Layout (N k) (m k) (931*k) (38*k) :=
  Fintype.equivOfCardEq (by simp [N, m]; omega)

def coord (k : ℕ) : Fin (L k) × Fin 19 ≃ Fin (m k) :=
  finProdFinEquiv.trans (finCongr (by unfold L m; ring))

def retain (π : Perm k) (e : Bits (N k)) : Bits (m k) :=
  (Sampling.split (layout k) (e ∘ π)).1

def eta (π : Perm k) (e : Bits (N k)) : ℂ :=
  Sampling.eta (layout k) (e ∘ π)

def plain (ξ : Xi k) : Bits (m k) := fun i =>
  Encoding.D (ξ ((coord k).symm i).1) ((coord k).symm i).2

def code (G : Generator k) (a : Control k) : Bits (L k) :=
  fun j => decide (encodeRow G a j ≠ 0)

def repeatCode (G : Generator k) (a : Control k) : Bits (m k) :=
  fun i => code G a ((coord k).symm i).1

def written (G : Generator k) (a : Control k) (ξ : Xi k) : Bits (m k) :=
  flipWord (repeatCode G a) (plain ξ)

theorem written_apply (G : Generator k) (a : Control k) (ξ : Xi k)
    (j : Fin (L k)) (i : Fin 19) :
    written G a ξ (coord k (j,i)) = Encoding.w (ξ j) (code G a j) i := by
  simp [written, flipWord, plain, repeatCode, Encoding.w, Encoding.flip]

theorem code_add (G : Generator k) (a b : Control k) :
    code G (a+b) = flipWord (code G b) (code G a) := by
  have h : encodeRow G (a+b) = encodeRow G a + encodeRow G b := by
    simp only [encodeRow, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hz : ∀ x y : ZMod 2, decide (x+y ≠ 0) = (decide (x ≠ 0) ^^ decide (y ≠ 0)) := by decide
  funext j
  simp only [code, h, Pi.add_apply, flipWord, hz]

def swapSign (G : Generator k) (a : Control k) (ξ : Xi k) : ℂ :=
  walsh (code G a) (fun j => Encoding.Q (ξ j))

def φ (G : Generator k) (π : Perm k) (e : Bits (N k)) (x : Control k × Xi k) : ℂ :=
  walsh (written G x.1 x.2) (retain π e) * swapSign G x.1 x.2

theorem norm_φ (G : Generator k) (π : Perm k) (e : Bits (N k)) (x : Control k × Xi k) :
    ‖φ G π e x‖ = 1 := by simp [φ, swapSign]

theorem φ_ideal (G : Generator k) (π π' : Perm k) (x : Control k × Xi k) :
    φ G π (zeroWord (N k)) x * conj (φ G π' (zeroWord (N k)) x) = 1 := by
  have hz (σ : Perm k) : retain σ (zeroWord (N k)) = zeroWord (m k) := rfl
  simp only [φ, swapSign, hz, walsh_zeroWord, one_mul, conj_walsh, walsh_mul_self]

def fraction (G : Generator k) (a : Control k) : ℝ :=
  (wordWeight (encodeRow G a) : ℝ) / (L k)

def marked (G : Generator k) (a : Control k) : Finset (Fin (m k)) :=
  Routing.positions (encodeRow G a) (by unfold m; ring)

def boost (G : Generator k) (a : Control k) (π : Perm k) (e : Bits (N k)) : ℝ :=
  Sampling.boost (layout k) (marked G a) (fraction G a) (e ∘ π)

def T (G : Generator k) (a : Control k) : ℝ :=
  (1 + 0.495 / fraction G a) ^ threshold (fraction G a) (m k)

def Full (G : Generator k) : Prop := ∀ a, a ≠ 0 → encodeRow G a ≠ 0

theorem fraction_pos {G : Generator k} (hG : Full G) {a : Control k} (ha : a ≠ 0) :
    0 < fraction G a :=
  div_pos (Nat.cast_pos.mpr (wordWeight_pos (hG _ ha)))
    (Nat.cast_pos.mpr ((wordWeight_pos (hG _ ha)).trans_le (wordWeight_le _)))

theorem T_inv {G : Generator k} (hG : Full G) {a : Control k} (ha : a ≠ 0) :
    (T G a)⁻¹ = wordCost F (m k) (encodeRow G a) :=
  threshold_power (fraction_pos hG ha) _

theorem moments (hk : 0 < k) {G : Generator k} (hG : Full G) (a : Control k)
    (ha : a ≠ 0) (e : Bits (N k)) :
    OneMoment (fun π => ‖eta π e‖ ^ 2) (fun π => boost G a π e) (light k) (heavy k) := by
  have hh := Sampling.eta_moment (layout k) (marked G a) (by unfold N; positivity)
    (fraction_pos hG ha) (Routing.positions_weight _ (hG _ ha) _)
    (by unfold m; push_cast; ring) (by unfold m; push_cast; ring) e
  simpa only [eta, boost, light, heavy, N, m, Nat.cast_mul, Nat.cast_ofNat] using hh

theorem exists_code (hk : 0 < k) (hβ : codeBeta k ≤ 1 / 4) :
    ∃ G : Generator k, Full G ∧ ∑ a ∈ Finset.univ.erase 0, (T G a)⁻¹ ≤ codeBeta k := by
  obtain ⟨G, hc, hf⟩ := choose_binary_code F F_zero gap hk (by linarith)
  refine ⟨G, hf, le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hc⟩
  intro a ha
  exact T_inv hf (Finset.mem_erase.mp ha).1

end StabilizerRank.Model
