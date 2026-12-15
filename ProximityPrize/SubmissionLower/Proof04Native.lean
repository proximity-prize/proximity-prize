import ProximityPrize.SubmissionLower.Proof04Chart
import Mathlib.RingTheory.MvPolynomial.Localization

/-! Work over Frac(Geom[X]). Irreducibility is needed only before
inverting the nonzero coefficient polynomials. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala6979.Proof04
noncomputable section
open Part23 MvPolynomial
open Koala6978.Jet4 (polyToGeneric polyToGeneric_injective)
open Koala6978.Jet4.AlgGeo (totalDeriv coeffDerivRow coeff_coeffDerivRow liftRow)
open K1_13 (Row Geom)

abbrev K:=K1_13_6.GenericField
variable {n:ℕ}

def rowMap:Row n →+* Jets K n:=MvPolynomial.map polyToGeneric

theorem rowMap_ne {f:Row n} (hf:f ≠ 0):rowMap f ≠ 0:=
  (map_ne_zero_iff rowMap (MvPolynomial.map_injective _ polyToGeneric_injective)).mpr hf

theorem rowMap_lift (f:Row n):rowMap (liftRow f) = up (rowMap f):=
  MvPolynomial.map_rename _ _ _

theorem rowMap_wt (f:Row n) (w:Fin n → ℕ) :
    weightedTotalDegree w (rowMap f) = weightedTotalDegree w f:=by
  unfold weightedTotalDegree rowMap
  rw [MvPolynomial.support_map_of_injective _ polyToGeneric_injective]

theorem rowMap_deg (f:Row n) (i:Fin n) :
    (rowMap f).degreeOf i = f.degreeOf i:=by
  rw [← weightedTotalDegree_piSingle,rowMap_wt,weightedTotalDegree_piSingle]

section Localize
attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem disjoint_coeff {f:Row n} {i:Fin n} (ht:0 < f.degreeOf i) :
    Disjoint (((nonZeroDivisors (Polynomial Geom)).map (C:Polynomial Geom →+* Row n)) :
      Set (Row n)) ((Ideal.span {f}:Ideal (Row n)):Set (Row n)):=by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨d,hd,rfl⟩ hm
  have hn: (C d:Row n) ≠ 0:=
    (map_ne_zero_iff _ (MvPolynomial.C_injective (Fin n) (Polynomial Geom))).mpr (nonZeroDivisors.ne_zero hd)
  have h:=weightedTotalDegree_le_of_dvd (Pi.single i 1:Fin n → ℕ)
    (Ideal.mem_span_singleton.mp hm) hn
  rw [weightedTotalDegree_piSingle,weightedTotalDegree_piSingle,degreeOf_C] at h
  omega

theorem rowMap_prime {f:Row n} {i:Fin n} (hf:Irreducible f)
    (ht:0 < f.degreeOf i):Prime (rowMap f):=by
  let M:Submonoid (Row n):= (nonZeroDivisors (Polynomial Geom)).map C
  letI:IsLocalization M (Jets K n):=
    MvPolynomial.isLocalization (nonZeroDivisors (Polynomial Geom)) K
  have hp:=IsLocalization.isPrime_of_isPrime_disjoint M (Jets K n) (Ideal.span {f})
    ((Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime) (disjoint_coeff ht)
  rw [Ideal.map_span,Set.image_singleton] at hp
  exact (Ideal.span_singleton_prime (rowMap_ne hf.ne_zero)).mp hp

theorem rowMap_mem {f:Row n} {i:Fin n} (hf:Irreducible f)
    (ht:0 < f.degreeOf i) (u:Row n) :
    rowMap u ∈ Ideal.span {rowMap f} ↔ f ∣ u:=by
  let M:Submonoid (Row n):= (nonZeroDivisors (Polynomial Geom)).map C
  letI:IsLocalization M (Jets K n):=
    MvPolynomial.isLocalization (nonZeroDivisors (Polynomial Geom)) K
  have hp:=IsLocalization.under_map_of_isPrime_disjoint M (Jets K n)
    ((Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime) (disjoint_coeff ht)
  rw [Ideal.map_span,Set.image_singleton] at hp
  exact (SetLike.ext_iff.mp hp u).trans Ideal.mem_span_singleton

end Localize

theorem deg_up {k:Type*} [Field k] (f:Jets k n) :
    (up f).degreeOf (Fin.last n) = 0:=by
  change (rename Fin.castSucc f).degreeOf (Fin.last n) = 0
  rw [← weightedTotalDegree_piSingle,weightedTotalDegree_rename_of_injective
    (Fin.castSucc_injective n)]
  have hw: (Pi.single (Fin.last n) 1:Fin (n+1) → ℕ) ∘ Fin.castSucc =
      (0:Fin n → ℕ):=by
    funext i
    simp [Fin.castSucc_ne_last i]
  rw [hw]
  simp [weightedTotalDegree,Finsupp.weight_apply]

theorem wt_up {k:Type*} [Field k] (f:Jets k n) (w:Fin (n+1) → ℕ) :
    weightedTotalDegree w (up f) = weightedTotalDegree (w ∘ Fin.castSucc) f:=
  weightedTotalDegree_rename_of_injective (Fin.castSucc_injective n)

theorem below_top {f:Row (n+1)} (ht:0 < f.degreeOf (Fin.last n))
    {u:Row n} (hu:u ≠ 0):up (rowMap u) ∉ Ideal.span {rowMap f}:=by
  intro h
  have h' :=weightedTotalDegree_le_of_dvd (Pi.single (Fin.last n) 1:Fin (n+1) → ℕ)
    (Ideal.mem_span_singleton.mp h) (up_ne (rowMap_ne hu))
  rw [weightedTotalDegree_piSingle,weightedTotalDegree_piSingle,rowMap_deg,deg_up] at h'
  exact ht.not_ge h'

private theorem coeff_bound (w:Fin n → ℕ) (f:Row n) :
    weightedTotalDegree w (coeffDerivRow f) ≤ weightedTotalDegree w f:=by
  unfold weightedTotalDegree
  apply Finset.sup_mono
  intro m hm
  by_contra h
  exact (MvPolynomial.mem_support_iff.mp hm) (by
    rw [coeff_coeffDerivRow,MvPolynomial.notMem_support_iff.mp h,Polynomial.derivative_zero])

theorem flow_bound (w:Fin (n+1) → ℕ) (d δ:ℕ)
    (shift: ∀ i:Fin n,w i.succ ≤ w i.castSucc + δ)
    (cost: ∀ i:Fin n,w i.castSucc ≤ d) (f:Row n)
    (h:weightedTotalDegree (w ∘ Fin.castSucc) f ≤ d) :
    weightedTotalDegree w (rowMap (totalDeriv f)) ≤ d + δ:=by
  rw [rowMap_wt]
  have lift (g:Row n) :
      weightedTotalDegree w (liftRow g) = weightedTotalDegree (w ∘ Fin.castSucc) g:=
    weightedTotalDegree_rename_of_injective (Fin.castSucc_injective n)
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  unfold totalDeriv
  apply Submodule.add_mem
  · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
    rw [lift]
    exact (coeff_bound _ f).trans (h.trans (Nat.le_add_right _ _))
  apply Submodule.sum_mem
  intro i _
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
  rw [mul_assoc]
  refine (weightedTotalDegree_mul_le _ _ _).trans ?_
  rw [weightedTotalDegree_C,zero_add]
  refine (weightedTotalDegree_mul_le _ _ _).trans ?_
  rw [lift]
  have hx:weightedTotalDegree w (MvPolynomial.X i.succ:Row (n+1)) ≤ w i.succ:=
    mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
      (X_mem_restrictWeightedDegree _ _ _ le_rfl)
  have hp:weightedTotalDegree (w ∘ Fin.castSucc) (pderiv i f) ≤ d - w i.castSucc:=
    (weightedTotalDegree_pderiv_le_sub _ _ _).trans (Nat.sub_le_sub_right h _)
  have hs:=shift i
  have hc:=cost i
  omega

def rest (f:Row (n+1)):Row (n+1):=
  coeffDerivRow f + ∑ i:Fin n,
    C ((i.val + 1:ℕ):Polynomial Geom) * pderiv i.castSucc f * MvPolynomial.X i.succ

def slope (f:Row (n+1)):Row (n+1):=
  C ((n+1:ℕ):Polynomial Geom) * pderiv (Fin.last n) f

theorem flow_eq (f:Row (n+1)) :
    rowMap (totalDeriv f) = graphEq (rowMap (rest f)) (rowMap (slope f)):=by
  have e:totalDeriv f =
      liftRow (rest f) + liftRow (slope f) * MvPolynomial.X (Fin.last (n+1)):=by
    rw [totalDeriv,Fin.sum_univ_castSucc,← add_assoc,rest,slope,map_add,map_sum]
    simp only [liftRow,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,map_mul,
      rename_C,rename_X] <;> rfl
  rw [e,map_add,map_mul,rowMap_lift,rowMap_lift]
  exact congrArg (fun z => up (rowMap (rest f)) + up (rowMap (slope f)) * z)
    (MvPolynomial.map_X _ _)

private theorem cast_nonzero {m:ℕ} (hm:0 < m) (hp:m < K1.p) :
    (m:Polynomial Geom) ≠ 0:=by
  letI:CharP (Polynomial Geom) K1.p:=
    charP_of_injective_ringHom Polynomial.C_injective K1.p
  exact fun e => hp.not_ge (Nat.le_of_dvd hm
    ((CharP.cast_eq_zero_iff (Polynomial Geom) K1.p m).mp e))

theorem derivative_proper {f:Row n} {i:Fin n} (hf:Irreducible f)
    (ht:0 < f.degreeOf i) (hp:f.degreeOf i < K1.p) :
    rowMap (pderiv i f) ∉ Ideal.span {rowMap f}:=by
  intro hm
  have hn:=pderiv_ne_zero_of_natCast_ne_zero i f (cast_nonzero ht hp)
  have hd:=weightedTotalDegree_le_of_dvd (Pi.single i 1:Fin n → ℕ)
    ((rowMap_mem hf ht _).mp hm) hn
  rw [weightedTotalDegree_piSingle,weightedTotalDegree_piSingle] at hd
  have he:=degreeOf_pderiv_le_sub_one i f
  omega

theorem slope_proper {f:Row (n+1)} (hf:Irreducible f)
    (ht:0 < f.degreeOf (Fin.last n)) (hp:f.degreeOf (Fin.last n) < K1.p)
    (hn:n+1 < K1.p):rowMap (slope f) ∉ Ideal.span {rowMap f}:=by
  rw [slope,map_mul]
  have h:=rowMap_prime hf ht
  intro hm
  rcases ((Ideal.span_singleton_prime h.ne_zero).mpr h).mem_or_mem hm with hc | hd
  · have hC: (C ((n+1:ℕ):Polynomial Geom):Row (n+1)) ≠ 0:=
      (map_ne_zero_iff _ (MvPolynomial.C_injective (Fin (n+1)) (Polynomial Geom))).mpr (cast_nonzero (Nat.succ_pos n) hn)
    have he:=weightedTotalDegree_le_of_dvd (Pi.single (Fin.last n) 1:Fin (n+1) → ℕ)
      ((rowMap_mem hf ht _).mp hc) hC
    rw [weightedTotalDegree_piSingle,weightedTotalDegree_piSingle,degreeOf_C] at he
    exact ht.not_ge he
  · exact derivative_proper hf ht hp hd


end
end Koala6979.Proof04
