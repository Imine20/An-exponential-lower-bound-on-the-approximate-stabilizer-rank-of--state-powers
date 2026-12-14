module

public import StabilizerRank.BFGSplit
public import StabilizerRank.BFGPauli

@[expose] public section

/-!
# Three tensor constructions for subspaces of binary Pauli labels

The zero space uses only AB pairs. A free first coordinate uses one AC
and one BC pair; a diagonal first coordinate uses one GHZ label. Two
arbitrary changes of the outside bases act on the two local arrays.
-/
noncomputable section
namespace StabilizerRank.BFG
open Module Finset
variable {n r s t : ℕ}

def Decomposed (K : Submodule (ZMod 2) (Z n)) : Prop :=
  ∃ r s t : ℕ, t + r + s = n ∧ 2*r + s = finrank (ZMod 2) K ∧
    ∃ (X Y : Q n → Bits t → Bits r → Bits s → ℂ)
      (C : Z n → Bits r → Bits r → Bits s → ℂ),
      ∀ z ∈ K, ∀ x y, pauli z x y =
        ∑ ab, ∑ ac, ∑ bc, ∑ g, X x ab ac g * Y y ab bc g * C z ac bc g

theorem decomposed_zero (n : ℕ) : Decomposed (n:=n) ⊥ := by
  refine ⟨0,0,n,by simp,by simp,
    (fun x ab _ _ => if ab = qBits n x then 1 else 0),
    (fun y ab _ _ => if ab = qBits n y then 1 else 0),
    (fun _ _ _ _ => 1), ?_⟩
  intro z hz x y
  change z = 0 at hz
  rw [hz, pauli_zero]
  simp [Matrix.one_apply, eq_comm]

theorem Decomposed.transport {K : Submodule (ZMod 2) (Z n)}
    (f : Z n ≃ₗ[ZMod 2] Z n) (L R : Matrix (Q n) (Q n) ℂ)
    (hc : ∀ w, ∃ c : ℂ, pauli w = c • (L * pauli (f w) * R))
    (hd : Decomposed (K.map f.toLinearMap)) : Decomposed K := by
  obtain ⟨r,s,t,h₁,h₂,X,Y,C,hXY⟩ := hd
  choose c hc using hc
  refine ⟨r,s,t,h₁,h₂.trans (f.finrank_map_eq K),
    (fun x ab ac g => ∑ i, L x i * X i ab ac g),
    (fun y ab bc g => ∑ j, Y j ab bc g * R j y),
    (fun z ac bc g => c z * C (f z) ac bc g), ?_⟩
  intro z hz x y
  have h := hXY (f z) (Submodule.mem_map.mpr ⟨z,hz,rfl⟩)
  rw [hc, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.mul_apply, h, sum_mul, mul_sum]
  conv_lhs => rw [sum_comm]
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
    enter [2,a]
    rw [sum_comm]
    enter [2,b]
    rw [sum_comm]
    enter [2,d]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro ab _
  rw [sum_comm]
  apply sum_congr rfl
  intro ac _
  rw [sum_comm]
  apply sum_congr rfl
  intro bc _
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def headP (z : Z (n+1)) (x y : ZMod 2) : ℂ :=
  if y = x + z.1 0 then (if x = 1 ∧ z.2 0 = 1 then -1 else 1) else 0

theorem pauli_first (z : Z (n+1)) (x y : Q (n+1)) :
    pauli z x y = headP z (x 0) (y 0) * pauli (dropPair z) (Fin.tail x) (Fin.tail y) := by
  have he : y = x + z.1 ↔ y 0 = x 0 + z.1 0 ∧
      Fin.tail y = Fin.tail x + (dropPair z).1 := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · rintro ⟨hx,ht⟩
      exact funext (Fin.cases hx (fun i => congrFun ht i))
  simp only [pauli, Matrix.of_apply, headP, he, sign]
  rw [Fin.prod_univ_succ]
  split_ifs <;> first | rfl | simp_all [dropPair, Fin.tail]

private def consQ (u : ZMod 2) (t : Bits r) : Bits (r+1) :=
  Fin.cons (bitEquiv u) t

private theorem sum_bits_head (f : Bits (r+1) → ℂ) :
    ∑ x, f x = ∑ u : ZMod 2, ∑ t : Bits r, f (consQ u t) := by
  let e := (Equiv.prodCongr bitEquiv (Equiv.refl (Bits r))).trans
    (Fin.consEquiv (n:=r) (fun _ => Bool))
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  rfl

private theorem sum_choose_bit (x : ZMod 2) (f : ZMod 2 → Bits r → ℂ) :
    (∑ a : Bits (r+1), if bitEquiv.symm (a 0) = x then
      f (bitEquiv.symm (a 0)) (Fin.tail a) else 0) = ∑ a, f x a := by
  rw [sum_bits_head]
  simp only [consQ, Fin.cons_zero, Equiv.symm_apply_apply, Fin.tail_cons,
    sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]

theorem decompose_pair {K : Submodule (ZMod 2) (Z (n+1))}
    (hx : firstX n ∈ K) (hz : firstZ n ∈ K)
    (hd : Decomposed (tailSpace K)) : Decomposed K := by
  obtain ⟨r,s,t,h₁,h₂,X,Y,C,hXY⟩ := hd
  have hdim := tail_finrank_two hx hz
  refine ⟨r+1,s,t,by omega,by omega,
    (fun x ab ac g => if bitEquiv.symm (ac 0) = x 0 then
      X (Fin.tail x) ab (Fin.tail ac) g else 0),
    (fun y ab bc g => if bitEquiv.symm (bc 0) = y 0 then
      Y (Fin.tail y) ab (Fin.tail bc) g else 0),
    (fun z ac bc g => headP z (bitEquiv.symm (ac 0)) (bitEquiv.symm (bc 0)) *
      C (dropPair z) (Fin.tail ac) (Fin.tail bc) g), ?_⟩
  intro z hm x y
  rw [pauli_first, hXY _ (mem_tailSpace hm)]
  simp only [mul_sum]
  apply sum_congr rfl
  intro ab _
  simp only [ite_mul, zero_mul]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero]
  rw [sum_choose_bit (x 0) (fun u ac =>
    ∑ bc : Bits (r+1), if bitEquiv.symm (bc 0) = y 0 then
      ∑ g, X (Fin.tail x) ab ac g * Y (Fin.tail y) ab (Fin.tail bc) g *
        (headP z u (bitEquiv.symm (bc 0)) * C (dropPair z) ac (Fin.tail bc) g) else 0)]
  apply sum_congr rfl
  intro ac _
  rw [sum_choose_bit (y 0) (fun v bc =>
    ∑ g, X (Fin.tail x) ab ac g * Y (Fin.tail y) ab bc g *
      (headP z (x 0) v * C (dropPair z) ac bc g))]
  apply sum_congr rfl
  intro bc _
  apply sum_congr rfl
  intros
  ring

theorem decompose_diag {K : Submodule (ZMod 2) (Z (n+1))}
    (hz : firstZ n ∈ K) (hx : ∀ z ∈ K, z.1 0 = 0)
    (hd : Decomposed (tailSpace K)) : Decomposed K := by
  obtain ⟨r,s,t,h₁,h₂,X,Y,C,hXY⟩ := hd
  have hdim := tail_finrank_one hz hx
  refine ⟨r,s+1,t,by omega,by omega,
    (fun x ab ac g => if bitEquiv.symm (g 0) = x 0 then
      X (Fin.tail x) ab ac (Fin.tail g) else 0),
    (fun y ab bc g => if bitEquiv.symm (g 0) = y 0 then
      Y (Fin.tail y) ab bc (Fin.tail g) else 0),
    (fun z ac bc g => headP z (bitEquiv.symm (g 0)) (bitEquiv.symm (g 0)) *
      C (dropPair z) ac bc (Fin.tail g)), ?_⟩
  intro z hm x y
  rw [pauli_first, hXY _ (mem_tailSpace hm)]
  simp only [mul_sum]
  apply sum_congr rfl
  intro ab _
  apply sum_congr rfl
  intro ac _
  apply sum_congr rfl
  intro bc _
  simp only [ite_mul, zero_mul]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero]
  rw [sum_choose_bit (x 0) (fun u g =>
    if u = y 0 then X (Fin.tail x) ab ac g * Y (Fin.tail y) ab bc g *
      (headP z u u * C (dropPair z) ac bc g) else 0)]
  apply sum_congr rfl
  intro g _
  by_cases he : y 0 = x 0
  · rw [he, ite_eq_left rfl]
    ring
  · simp [headP, hx z hm, he, Ne.symm he]

end StabilizerRank.BFG
