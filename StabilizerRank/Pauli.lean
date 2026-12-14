module

public import StabilizerRank.PauliHad
public import StabilizerRank.PauliTensor
public import StabilizerRank.Main
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Rank with respect to the full Pauli normalizer

The dictionary internally uses error coordinates. The two minimum theorems
state its exact computational-coordinate meaning. The transfer theorems below
retain the high-fidelity premise explicitly.
-/

noncomputable section

open scoped InnerProductSpace
namespace StabilizerRank.Pauli

variable {m n : ℕ}

def stabilizers : Dictionary where
  atom _ x := Term (toComp x)
  vacuum n := by rw [toComp_flat]; exact Term.coeff _ (vacuum_term n)
  signs := by
    intro n b v h
    rw [toComp_W]
    exact Term.clifford (j_clifford b) h
  pair := by
    intro m n x y h k
    rw [toComp_tensor]
    exact Term.parallel h k

def chi (v : State n) : ℕ := stabilizers.rank ((compEquiv n).symm v)

def chiApprox (v : State n) (ε : ℝ) (hε : 0 ≤ ε) : ℕ :=
  stabilizers.approxRank ((compEquiv n).symm v) ε hε

/-- Expansion and a literal list of scalar multiples of Clifford orbit states have the same length. -/
theorem expansion_list {v : State n} {k : ℕ} (hv : stabilizers.Expansion v k) :
    ∃ l : List (State n), (∀ x ∈ l, Term x) ∧ l.length = k ∧ l.sum = toComp v := by
  induction hv with
  | zero =>
    refine ⟨[], by simp, rfl, ?_⟩
    exact (map_zero (compEquiv _)).symm
  | @leaf x hx =>
    change Term (toComp x) at hx
    exact ⟨[toComp x], by simpa using hx, rfl, by simp⟩
  | @scale a x k _ ih =>
    obtain ⟨l,hl,hk,hs⟩ := ih
    refine ⟨l.map (a • ·), ?_, by simpa using hk, ?_⟩
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact Term.coeff _ (hl z hz)
    · rw [toComp_smul, ← hs]
      suffices aux : ∀ z : List (State n), (z.map (a • ·)).sum = a • z.sum from aux l
      intro z
      induction z with
      | nil => simp
      | cons z zs ih => simp [ih, smul_add]
  | add _ _ ih₁ ih₂ =>
    obtain ⟨l,hl,hk,hs⟩ := ih₁
    obtain ⟨l',hl',hk',hs'⟩ := ih₂
    refine ⟨l ++ l', ?_, by simp [hk,hk'], ?_⟩
    · intro y hy
      exact (List.mem_append.mp hy).elim (hl y) (hl' y)
    · rw [List.sum_append, hs, hs', toComp_add]

theorem chi_realized (v : State n) :
    ∃ l : List (State n), (∀ x ∈ l, Term x) ∧ l.length = chi v ∧ l.sum = v := by
  obtain ⟨l,hl,hk,hs⟩ := expansion_list (stabilizers.expansion ((compEquiv n).symm v))
  exact ⟨l,hl,hk,hs.trans ((compEquiv n).apply_symm_apply v)⟩

theorem chi_minimal (l : List (State n)) (hl : ∀ x ∈ l, Term x) :
    chi l.sum ≤ l.length := by
  induction l with
  | nil => simp [chi]
  | cons a l ih =>
    have hleaf : stabilizers.atom n ((compEquiv n).symm a) := by
      change Term (compEquiv n ((compEquiv n).symm a))
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hl a (by simp)
    have ha : chi a ≤ 1 := stabilizers.minimal (.leaf hleaf)
    have ht := ih (fun x hx => hl x (by simp [hx]))
    rw [List.sum_cons, List.length_cons, Nat.add_comm]
    unfold chi
    rw [map_add]
    exact (stabilizers.rank_add _ _).trans (Nat.add_le_add ha ht)

theorem chiApprox_realized (v : State n) (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ u : State n, ‖v - u‖ ≤ ε ∧ chi u = chiApprox v ε hε := by
  obtain ⟨u,hd,hr⟩ := stabilizers.approxRank_spec ((compEquiv n).symm v) ε hε
  refine ⟨compEquiv n u, ?_, ?_⟩
  · rw [← (compEquiv n).symm.norm_map (v - _), map_sub,
      LinearIsometryEquiv.symm_apply_apply]
    exact hd
  · rw [chi, LinearIsometryEquiv.symm_apply_apply]
    exact hr

theorem chiApprox_minimal {v u : State n} {ε : ℝ} (hε : 0 ≤ ε) (hd : ‖v - u‖ ≤ ε) :
    chiApprox v ε hε ≤ chi u := by
  apply stabilizers.approxRank_le _ _ hε
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  exact hd

/-- The literal minimum in §1, with no restrictions on coefficients,
orthogonality or entanglement. -/
theorem chi_isLeast (v : State n) :
    IsLeast {r : ℕ | ∃ (c : Fin r → ℂ) (s : Fin r → State n),
      (∀ i, IsStabilizer (s i)) ∧ v = ∑ i, c i • s i} (chi v) := by
  constructor
  · obtain ⟨l, hl, hk, hs⟩ := chi_realized v
    rw [← hk]
    have ht (i : Fin l.length) :
        ∃ (c : ℂ) (s : State n), IsStabilizer s ∧ l[i.val] = c • s :=
      (term_iff _).mp (hl _ (List.getElem_mem i.isLt))
    choose c s h h' using ht
    refine ⟨c, s, h, ?_⟩
    simp_rw [← h']
    exact hs.symm.trans (Fin.sum_univ_getElem l).symm
  · rintro r ⟨c,s,h,rfl⟩
    have ht (i : Fin r) : Term (c i • s i) :=
      (term_iff _).mpr ⟨c i, s i, h i, rfl⟩
    have hr := chi_minimal (List.ofFn (fun i => c i • s i)) (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact ht i)
    simpa only [Fin.sum_ofFn, List.length_ofFn] using hr

theorem chiApprox_isLeast (v : State n) (ε : ℝ) (hε : 0 ≤ ε) :
    IsLeast {r : ℕ | ∃ u : State n, ‖u - v‖ ≤ ε ∧ chi u = r} (chiApprox v ε hε) := by
  constructor
  · obtain ⟨u, hd, hr⟩ := chiApprox_realized v ε hε
    exact ⟨u, by rwa [norm_sub_rev], hr⟩
  · rintro r ⟨u, hd, rfl⟩
    exact chiApprox_minimal hε (by rwa [norm_sub_rev])

@[simp] theorem chi_zero (n : ℕ) : chi (0 : State n) = 0 := by simp [chi]

theorem Term.chi_le {v : State n} (hv : Term v) : chi v ≤ 1 := by
  simpa using chi_minimal [v] (by simpa using hv)

theorem chi_flat (n : ℕ) : chi (flat n) ≤ 1 := (flat_term n).chi_le

theorem chi_smul (a : ℂ) (v : State n) : chi (a • v) ≤ chi v := by
  unfold chi
  rw [map_smul]
  exact stabilizers.rank_smul _ _

theorem chi_add (v w : State n) : chi (v + w) ≤ chi v + chi w := by
  unfold chi
  rw [map_add]
  exact stabilizers.rank_add _ _

theorem chi_clifford_le {U : Unitary n} (hU : IsClifford U) (v : State n) :
    chi (U v) ≤ chi v := by
  obtain ⟨l, hl, hk, hs⟩ := chi_realized v
  have hu := chi_minimal (l.map U) (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Term.clifford hU (hl y hy))
  rw [List.length_map, hk, ← map_list_sum, hs] at hu
  exact hu

theorem chi_clifford {U : Unitary n} (hU : IsClifford U) (v : State n) :
    chi (U v) = chi v := by
  apply le_antisymm (chi_clifford_le hU v)
  have hV : IsClifford U.symm := ⟨hU.2, hU.1⟩
  simpa using chi_clifford_le hV (U v)

theorem chi_tensor (x : State m) (y : State n) :
    chi (tensor x y) ≤ chi x * chi y := by
  unfold chi
  have h : (compEquiv (m+n)).symm (tensor x y) =
      tensor ((compEquiv m).symm x) ((compEquiv n).symm y) := by
    apply (compEquiv (m+n)).injective
    rw [LinearIsometryEquiv.apply_symm_apply, compEquiv_apply, toComp_tensor]
    exact congrArg₂ tensor ((compEquiv m).apply_symm_apply x).symm
      ((compEquiv n).apply_symm_apply y).symm
  rw [h]
  exact stabilizers.rank_tensor _ _

/-- Equation (1.1) conditional on a uniform high-fidelity lower bound. -/
theorem t_fidelity_of_near (h : stabilizers.NearBound) (hn : 0 < n)
    (v : State n) (hv : v ≠ 0) :
    ‖⟪tState n,v⟫_ℂ‖ ^ 2 / ‖v‖ ^ 2 ≤
      (chi v : ℝ) * (2:ℝ) ^ (-((561 / 162500 : ℝ) * n)) := by
  rw [← comp_fidelity]
  exact stabilizers.fidelity_bound h hn _ ((map_ne_zero_iff _ (compEquiv n).symm.injective).mpr hv)

/-- Theorem 1.1, equation (1.2), conditional on the uniform high-fidelity estimate. -/
theorem t_approx_of_near (h : stabilizers.NearBound) (hn : 0 < n)
    (ε : ℝ) (hε : 0 ≤ ε) (hsmall : ε < 1) :
    (1 - ε ^ 2) * (2 : ℝ) ^ ((561 / 162500 : ℝ) * n) ≤
      (chiApprox (tState n) ε hε : ℝ) := by
  rw [chiApprox, comp_inv_target]
  exact stabilizers.approximate_lower h hn ε hε hsmall

end StabilizerRank.Pauli
