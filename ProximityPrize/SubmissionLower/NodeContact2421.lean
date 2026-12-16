import ProximityPrize.SubmissionLower.NodeBasis2421

section Pack
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
namespace Koala6971.TrimBank.Window2421
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_2 MvPolynomial
open K1_13_4_2_3_1 (grade)
open scoped Polynomial BigOperators
namespace Pivot

def limit (q : ℕ) := min q (min 2258 ((10480-q)/2))
def gain (q k c : ℕ) :=
  min (2*(limit q-k)) (min (2*(2258-k-c)) (2258-2*c))
def cnt (q k c : ℕ) := 5000+k-q-gain q k c

abbrev Tests :=
  Σ q : Fin 6790, Σ k : Fin (limit q.val + 1),
    Σ c : Fin (min k.val (2258-k.val)+1), Fin (cnt q.val k.val c.val)

def column (p : Tests) : Flat :=
  let q := p.1.val
  let k := p.2.1.val
  let c := p.2.2.1.val
  let i := p.2.2.2.val
  origin (T^i*A^(q-k)*B^(k-c)*D^c)

def space := Submodule.span Geom (Set.range column)
instance : Module.Finite Geom space :=
  Module.Finite.span_of_finite Geom (Set.finite_range column)

theorem space_rank :
    Module.finrank Geom space ≤
    ∑ q ∈ Finset.range 6790, ∑ k ∈ Finset.range (limit q + 1),
      ∑ c ∈ Finset.range (min k (2258-k)+1), cnt q k c := by
  apply (finrank_range_le_card (R := Geom) column).trans
  simp only [Tests,Fintype.card_sigma,Fintype.card_fin]
  simp_rw [Fin.sum_univ_eq_sum_range]
  have aux (q : ℕ) := Fin.sum_univ_eq_sum_range (fun k =>
    ∑ c ∈ Finset.range (min k (2258-k)+1), cnt q k c) (limit q+1)
  simp_rw [aux]
  exact (Fin.sum_univ_eq_sum_range (fun q => ∑ k ∈ Finset.range (limit q + 1),
    ∑ c ∈ Finset.range (min k (2258-k)+1), cnt q k c) 6790).le

def Tame (e : Exp) : Prop :=
  let a := e (some 0)
  let b := e (some 1)
  let c := e (some 2)
  a+b+c ≤ 6789 ∧ b+2*c ≤ 2258 ∧ a+b+c+2*(b+c) ≤ 10480

private theorem monomial_eq (e : Exp) :
    (monomial e (1 : Geom)) =
      T^(e none)*A^(e (some 0))*B^(e (some 1))*D^(e (some 2)) := by
  simp only [T,A,B,D,X_pow_eq_monomial,monomial_mul_monomial,one_mul]
  congr 2
  ext x
  cases x with
  | none => simp
  | some j => fin_cases j <;> simp

private theorem scalar_mono (e : Exp) (x : Geom) :
    (monomial e x : Flat) = x • monomial e 1 := by
  rw [← map_smul]
  simp

private theorem zero_of_t (i a b c : ℕ) (hi : 5000 ≤ i) :
    origin (T^i*A^a*B^b*D^c) = 0 := by
  apply (weightedTruncation_eq_zero_iff _ _ _).mpr
  change shear (T^i*A^a*B^b*D^c) ∈ restrictWeightedOrder contactWeight 5000
  rw [show T^i*A^a*B^b*D^c=T^i*(A^a*B^b*D^c) by ring, map_mul,map_pow,shT]
  intro e he
  have hh := (tDeep i).mul (show Deep 0 (shear (A^a*B^b*D^c)) from
    fun _ _ => Nat.zero_le _) e he
  change 5000 ≤ e.weight contactWeight
  rw [show e.weight contactWeight = e none + 3*e (some 0) by
      simpa using contactWeight_eq e.some (e none)]
  omega

private theorem charge_mem (q k c i : ℕ) (hq : q ≤ 6789) (hk : k ≤ limit q)
    (hc : c ≤ min k (2258-k)) (hi : i < cnt q k c) :
    origin (T^i*A^(q-k)*B^(k-c)*D^c) ∈ space := by
  apply Submodule.subset_span
  exact ⟨⟨⟨q,by omega⟩,⟨k,by exact Nat.lt_succ_iff.mpr hk⟩,
    ⟨c,by exact Nat.lt_succ_iff.mpr hc⟩,⟨i,hi⟩⟩,rfl⟩

theorem column_mem (m : ℕ) (e : Exp) (hu : Tame e) (hi : 5000 ≤ m + e none) :
    origin (monomial e (1 : Geom)) ∈ space := by
  induction m generalizing e with
  | zero =>
    rw [monomial_eq,zero_of_t _ _ _ _ (by omega)]
    exact Submodule.zero_mem _
  | succ m ih =>
    let i := e none
    let a := e (some 0)
    let b := e (some 1)
    let c := e (some 2)
    let q := a+b+c
    let k := b+c
    change q ≤ 6789 ∧ b+2*c ≤ 2258 ∧ q+2*k ≤ 10480 at hu
    have hk : k ≤ limit q := by unfold limit q k at *; omega
    have ha : limit q ≤ q := min_le_left .. 
    have hc : c ≤ min k (2258-k) := by unfold k at *; omega
    rw [monomial_eq]
    change origin (T^i*A^a*B^b*D^c) ∈ space
    by_cases hd : i < cnt q k c
    · have hf := charge_mem q k c i hu.1 hk hc hd
      rwa [show q-k=a by unfold q k; omega, show k-c=b by unfold k; omega] at hf
    have hs : 5000 ≤ i+a+min (2*(limit q-(b+c))) (min (2*(2258-b-2*c)) (2258-2*c)) := by
      unfold cnt gain at hd
      rw [show 2258-k-c=2258-b-2*c by unfold k; omega] at hd
      change 5000 ≤ i+a+min (2*(limit q-k)) (min (2*(2258-b-2*c)) (2258-2*c))
      have : q=a+k := by unfold q k; omega
      omega
    obtain ⟨P,hP,hv⟩ := vanish hk ha hu.2.1 hs
    rw [hv]
    apply Submodule.neg_mem
    have expand := congrArg origin P.as_sum
    rw [map_sum] at expand
    rw [expand]
    apply Submodule.sum_mem
    intro f hf
    have hh := hP f hf
    change _ ≤ q ∧ _ ≤ limit q ∧ _ ≤ 2258 ∧ i+1 ≤ f none at hh
    have hlim : q+2*limit q ≤ 10480 := by unfold limit; omega
    rw [scalar_mono,map_smul]
    apply Submodule.smul_mem
    apply ih
    · unfold Tame
      omega
    · change 5000 ≤ m+1+i at hi
      omega

theorem cover {F : Flat} (h : ∀ e ∈ F.support, Tame e) :
    origin F ∈ space := by
  have expand := congrArg origin F.as_sum
  rw [map_sum] at expand
  rw [expand]
  apply Submodule.sum_mem
  intro e he
  rw [scalar_mono,map_smul]
  exact Submodule.smul_mem _ _ (column_mem 5000 e (h e he) (by omega))

end Pivot
end
end Koala6971.TrimBank.Window2421
end Pack

section Pack
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
namespace Koala6971.TrimBank.Window2421
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_2 MvPolynomial
open K1_13_4_2_3_1 (grade)
open ReedSolomon.HiddenDerivative
open scoped Polynomial BigOperators

/- Coefficient transfer as in Fast050 and ClipSupport. -/
private theorem flatCoeff_apply (n : ℕ) (F : PhysicalRow) (e : Exp) :
    (flatCoeff n F).coeff e = (F.coeff (e.some.optionElim n)).coeff (e none) := by
  have h := optionEquivRight_coeff_coeff (flatCoeff n F) e.some (e none)
  rw [Finsupp.optionElim_some] at h
  change ((toRow (toRow.symm (seedCoeff n F))).coeff e.some).coeff (e none) = _ at h
  rw [AlgEquiv.apply_symm_apply] at h
  rw [← h]
  exact congrArg (fun p : Polynomial Geom => p.coeff (e none))
    (optionEquivLeft_coeff_coeff (Polynomial Geom) F n e.some)
private theorem degree_eq (e : Exp) :
    e.weight gradeWeight = e (some 0) + e (some 1) + e (some 2) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_three, gradeWeight,
    add_assoc]

private theorem index_eq (e : Exp) :
    e.weight indexWeight = e (some 1) + 2*e (some 2) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_three, indexWeight,
    smul_eq_mul, Nat.mul_comm]
private def capWeight (j : Option (Fin 3)) : ℕ := j.elim 0 ![1,3,3]

private theorem capWeight_eq (e : Exp) :
    e.weight capWeight = e.weight gradeWeight + 2*(e (some 1)+e (some 2)) := by
  rw [degree_eq]
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_three, capWeight, smul_eq_mul]
  omega

theorem normalize_clip (x v : Geom) (n : ℕ) {F : PhysicalRow}
    (h : ∀ e ∈ F.support, grade e.some + 2*(e.some 1 + e.some 2) ≤ 10480) :
    ∀ e ∈ (normalize x v (flatCoeff n F)).support,
      e.weight gradeWeight + 2*(e (some 1)+e (some 2)) ≤ 10480 := by
  have hc : flatCoeff n F ∈ restrictWeightAtMost capWeight 10480 := by
    apply mem_restrictWeightAtMost.mpr
    intro e he
    have hcoeff : (flatCoeff n F).coeff e = (F.coeff (e.some.optionElim n)).coeff (e none) := by
      have hh := optionEquivRight_coeff_coeff (flatCoeff n F) e.some (e none)
      rw [Finsupp.optionElim_some] at hh
      change ((toRow (toRow.symm (seedCoeff n F))).coeff e.some).coeff (e none) = _ at hh
      rw [AlgEquiv.apply_symm_apply] at hh
      rw [← hh]
      exact congrArg (fun p : Polynomial Geom => p.coeff (e none))
        (optionEquivLeft_coeff_coeff (Polynomial Geom) F n e.some)
    have hn := mem_support_iff.mp he
    rw [hcoeff] at hn
    have hF : e.some.optionElim n ∈ F.support :=
      mem_support_iff.mpr (fun hz => hn (by rw [hz, Polynomial.coeff_zero]))
    rw [capWeight_eq,degree_eq]
    simpa [grade] using h _ hF
  intro e he
  rw [← capWeight_eq]
  exact mem_restrictWeightAtMost.mp
    (globalPointTranslation_mem_restrictWeightAtMost (Nat.zero_le _) (Nat.zero_le _) x v hc) e he
private theorem cover_normalized {F : PhysicalRow} (h : Caps box F) (clip : clipped F)
    (x v : Geom) (n : ℕ) :
    origin (normalize x v (flatCoeff n F)) ∈ Pivot.space := by
  have preserve (w : Option (Fin 3) → ℕ) (a : ℕ)
      (hQ : ∀ e ∈ F.support, e.weight w ≤ a)
      (hs : ∀ (n : ℕ) (e : Exp), (e.some.optionElim n).weight w = e.weight w) :
      ∀ e ∈ (normalize x v (flatCoeff n F)).support, e.weight w ≤ a := by
    apply mem_restrictWeightAtMost.mp
    apply globalPointTranslation_mem_restrictWeightAtMost (Nat.zero_le _) (Nat.zero_le _)
    apply mem_restrictWeightAtMost.mpr
    intro e he
    have hc := MvPolynomial.mem_support_iff.mp he
    rw [flatCoeff_apply] at hc
    have hy : e.some.optionElim n ∈ F.support := MvPolynomial.mem_support_iff.mpr
      (fun h => hc (by rw [h, Polynomial.coeff_zero]))
    rw [← hs n e]
    exact hQ _ hy
  have hg := preserve gradeWeight 6789 (fun e he =>
    (le_weightedTotalDegree gradeWeight he).trans h.1)
    (by intro n e; simp [degree_eq])
  have hj := preserve indexWeight 2258 (fun e he =>
    (le_weightedTotalDegree indexWeight he).trans h.2.1)
    (by intro n e; simp [index_eq])
  apply Pivot.cover
  intro e he
  have ht := normalize_clip x v n clip e he
  rw [degree_eq] at ht
  exact ⟨by rw [← degree_eq]; exact hg e he, by rw [← index_eq]; exact hj e he, ht⟩

/- The coefficient-to-contact argument follows PR 829 Link09Pole with a variable seed cap. -/
private theorem seedCoeff_eq_zero {C : ℕ} {F : PhysicalRow} (hS : seedDegree F ≤ C)
    {n : ℕ} (hn : C < n) : seedCoeff n F = 0 := by
  have hdeg : (seedView F).natDegree ≤ C := by
    simpa only [seedView, natDegree_optionEquivLeft, seedDegree] using hS
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hn)
private theorem mem_contact_of_origin_eq_zero {C : ℕ} {x v : Geom} {F : PhysicalRow}
    (hS : seedDegree F ≤ C)
    (h : ∀ n : Fin (C+1), origin (normalize x v (flatCoeff n F)) = 0) :
    F ∈ contactAt x v := by
  apply (mem_contactAt x v F).mpr
  intro e
  let P := (backwardShift x v F).coeff (e.some.optionElim (e none))
  let E := Polynomial.taylorEquiv x
  have hE : E ((Polynomial.X - Polynomial.C x) ^ (5000 - 3 * e (some 0))) =
      Polynomial.X ^ (5000 - 3 * e (some 0)) := by
    have hX : E (Polynomial.X - Polynomial.C x) = Polynomial.X := by
      rw [map_sub]
      change Polynomial.taylor x Polynomial.X - Polynomial.taylor x (Polynomial.C x) = _
      simp
    rw [map_pow, hX]
  have hP : P = (backwardShift x v F).coeff e := by simp [P]
  rw [← hP, ← map_dvd_iff E, hE, Polynomial.X_pow_dvd_iff]
  intro i hi
  have hcoeff : E P =
      (toRow (shear (normalize x v (flatCoeff (e none) F)))).coeff e.some :=
    (node_coeff x v F (e none) e.some).symm
  rw [hcoeff]
  change ((optionEquivRight Geom (Fin 3) _).coeff e.some).coeff i = 0
  rw [optionEquivRight_coeff_coeff]
  by_cases hn : e none < (C+1)
  · have hz := congrArg (fun Q : Flat => Q.coeff (e.some.optionElim i)) (h ⟨e none, hn⟩)
    change (weightedTruncation contactWeight 5000
      (shear (normalize x v (flatCoeff (e none) F)))).coeff (e.some.optionElim i) = 0 at hz
    have hlt : (e.some.optionElim i).weight contactWeight < 5000 := by
      rw [contactWeight_eq]
      change i + 3 * e (some 0) < 5000
      omega
    rw [coeff_weightedTruncation] at hz
    simpa only [hlt, ite_true] using hz
  · have hz := seedCoeff_eq_zero hS (n := e none) (by omega)
    have hz' : flatCoeff (e none) F = 0 := by
      change toRow.symm (seedCoeff (e none) F) = 0
      rw [hz, map_zero]
    simp [hz']

theorem node_bound_of_price
    (price : (∑ q ∈ Finset.range 6790, ∑ k ∈ Finset.range (Pivot.limit q+1),
      ∑ c ∈ Finset.range (min k (2258-k)+1), Pivot.cnt q k c) ≤ 10380274989985)
    (C : ℕ) (α w : Geom) (V : Submodule Geom PhysicalRow)
    [Module.Finite Geom V] (_hC : C = 10297 ∨ C = 14433)
    (fit : ∀ F ∈ V, Caps box F ∧ seedDegree F ≤ C)
    (clip : ∀ F ∈ V, clipped F) :
    codimIn V (contactAt α w) ≤ (C+1)*10380274989985 := by
  let A : V →ₗ[Geom] (Fin (C+1) → Pivot.space) :=
    LinearMap.pi fun n =>
      (origin ∘ₗ (normalize α w).toLinearMap ∘ₗ flatCoeff n ∘ₗ V.subtype).codRestrict _
        (fun F => cover_normalized (fit F F.2).1 (clip F F.2) α w n)
  have hzero (F : A.ker) : (F.1 : PhysicalRow) ∈ contactAt α w := by
    apply mem_contact_of_origin_eq_zero (fit F.1 F.1.2).2
    intro n
    have h := congrFun (LinearMap.mem_ker.mp F.2) n
    exact congrArg (fun z : Pivot.space => z.val) h
  let f : A.ker →ₗ[Geom] ↥(V ⊓ contactAt α w) :=
    (V.subtype ∘ₗ A.ker.subtype).codRestrict _ fun F => Submodule.mem_inf.mpr ⟨F.1.2, hzero F⟩
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun s : ↥(V ⊓ contactAt α w) => (s : PhysicalRow)) h
  have hk := LinearMap.finrank_le_finrank_of_injective (f := f) hf
  have hr := Submodule.finrank_le A.range
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id] at hr
  have hnull := LinearMap.finrank_range_add_finrank_ker (K := Geom)
    (V := ↥V) (V₂ := Fin (C+1) → Pivot.space) A
  have hcod : codimIn V (contactAt α w) ≤ Module.finrank Geom A.range := by
    unfold codimIn
    omega
  exact hcod.trans (hr.trans (Nat.mul_le_mul_left (C+1) (Pivot.space_rank.trans price)))
#print axioms node_bound_of_price
end
end Koala6971.TrimBank.Window2421
end Pack
