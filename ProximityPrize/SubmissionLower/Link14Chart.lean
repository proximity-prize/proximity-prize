import ProximityPrize.SubmissionLower.Proof04
import ProximityPrize.SubmissionLower.Fast074
import ProximityPrize.SubmissionLower.Merge03Base
/-!
The chart is the saturation of the two physical equations. Work in the
native five-variable ring until a field extension is explicitly applied.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Link14
noncomputable section

open K1_13 (Row Geom atJet)
open K1_13_6 (GenericField GeoField separant partialFlow jetNumerator eval_jetNumerator)
open K1_13_6_2_2 (lift4 rawGraph numerator denominator padded)
open K1_13_6_2_2_2 (Chart graphMap incl S W invS q negQuarter negQuarter_mul_four)
open K1_13_6_2_2_1 (fifthWeight support_bounds)
open Koala6978.Jet4 (jetPoint5 evalGeneric5 polyToGeneric polyToGeneric_injective
  evalGeneric5_toGenericField5)
open Koala6978.Jet4.AlgGeo (totalDeriv liftRow atJet_liftRow totalDeriv_atJet_eq_zero)
open Koala6978.Jet4.Descent (evalAlg5 toAlg5 genericToAlg evalAlg5_toAlg5)
open MvPolynomial (weightedTotalDegree)
open Proof04 (rowMap mark5)
open Part23 (five Caps)
open scoped Classical BigOperators

abbrev Five:=Part23.Jets GenericField 5
abbrev GeoFive:=Part23.Jets GeoField 5

variable {F:Row 4} {T:Polynomial Geom}

theorem graph_eq (F:Row 4):rawGraph F = totalDeriv F:=by
  have rest:partialFlow F = Proof04.rest F:=by
    unfold partialFlow Proof04.rest
    apply congrArg (fun z => K1_13_6.coefficientDerivative F + z)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.C_eq_natCast,mul_right_comm]
  have split:totalDeriv F = liftRow (Proof04.rest F) +
      liftRow (Proof04.slope F) * MvPolynomial.X (Fin.last 4):=by
    rw [totalDeriv,Fin.sum_univ_castSucc,← add_assoc,Proof04.rest,Proof04.slope,
      map_add,map_sum]
    simp only [liftRow,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,map_mul,
      MvPolynomial.rename_C,MvPolynomial.rename_X] <;> rfl
  rw [rawGraph,rest,split,Proof04.slope,map_mul]
  have h:liftRow (MvPolynomial.C (((3+1:ℕ)):Polynomial Geom)) =
      (MvPolynomial.C (4:Polynomial Geom):Row 5):=by
    simp [liftRow]
  rw [h] <;> rfl

/-- A map killing the actual derivative factors through the physical
localization. The localization eliminates the last variable uniquely. -/
theorem factor_chart {A:Type*} [CommRing A] (e:Row 5 →+* A)
    (hs:IsUnit (e (lift4 (separant F)))) (hd:e (totalDeriv F) = 0) :
    ∃ l:Chart F →+* A,(∀ x,l (incl F x) = e (lift4 x)) ∧
      l.comp (graphMap F) = e:=by
  let l:Chart F →+* A:=IsLocalization.Away.lift (separant F)
    (g:=e.comp lift4.toRingHom) hs
  have old (x:Row 4):l (incl F x) = e (lift4 x):=IsLocalization.Away.lift_eq _ _ _
  have hi:e (lift4 (separant F)) * l (invS F) = 1:=by
    rw [← old,← map_mul,K1_13_6_2_2_2.S_mul_invS,map_one]
  have hq:l (q F) * 4 = -1:=by
    let u:= (l.comp (K1_13_6_2_2_2.constants F)).comp Polynomial.C
    change u negQuarter * 4 = -1
    calc
      _ = u negQuarter * u 4:=by rw [map_ofNat]
      _ = _:=by rw [← map_mul,negQuarter_mul_four,map_neg,map_one]
  have last:l (W F) = e (MvPolynomial.X (Fin.last 4)):=by
    have four:e (MvPolynomial.C (4:Polynomial Geom)) = 4:=by
      change (e.comp MvPolynomial.C) 4 = 4
      rw [map_ofNat]
    rw [← graph_eq,rawGraph,map_add,map_mul,map_mul,four] at hd
    rw [W,map_mul,map_mul,old,eq_neg_of_add_eq_zero_left hd]
    calc
      _ = -(l (q F) * 4) * (e (lift4 (separant F)) * l (invS F)) *
          e (MvPolynomial.X (Fin.last 4)):=by ring
      _ = _:=by rw [hi,hq,neg_neg,one_mul,one_mul]
  refine ⟨l,old,?_⟩
  apply MvPolynomial.ringHom_ext
  · intro c
    simpa only [RingHom.comp_apply,K1_13_6_2_2_2.graphMap_C,
      K1_13_6_2_2_2.constants,MvPolynomial.rename_C,lift4] using old (MvPolynomial.C c)
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [RingHom.comp_apply,K1_13_6_2_2_2.graphMap_X_last,last]
    · rw [RingHom.comp_apply,K1_13_6_2_2_2.graphMap_X_old,old,lift4,MvPolynomial.rename_X]

theorem graph_compare {A:Type*} [CommRing A] (e:Row 5 →+* A)
    (hs:IsUnit (e (lift4 (separant F)))) (hd:e (totalDeriv F) = 0) (k:ℕ) :
    e (numerator F k) * e (lift4 (separant F)) ^ (k+8) =
      e (lift4 (jetNumerator F (k+4))):=by
  obtain ⟨l,old,he⟩:=factor_chart e hs hd
  have hn:l (graphMap F (numerator F k)) = e (numerator F k):=
    RingHom.congr_fun he _
  have h:=congrArg l (K1_13_6_2_2_2.compare_numerators F k)
  rw [map_mul,map_pow,hn,S,old,old] at h
  exact h

/-- With the separant inverted the new cut tests exactly the old
equation, including on primes other than evaluations. -/
theorem graph_prime_iff {A:Type*} [CommRing A] (e:Row 5 →+* A)
    {P:Ideal A} (hp:P.IsPrime) (hs:e (lift4 (separant F)) ∉ P)
    (hd:e (totalDeriv F) ∈ P) (k:ℕ) :
    e (numerator F k) ∈ P ↔ e (lift4 (jetNumerator F (k+4))) ∈ P:=by
  letI:=hp
  let L:=Localization.AtPrime P
  let r:A →+* L:=algebraMap A L
  let m:=IsLocalRing.maximalIdeal L
  have mem (x:A):r x ∈ m ↔ x ∈ P:=
    IsLocalization.AtPrime.to_map_mem_maximal_iff L P x
  let π:= (Ideal.Quotient.mk m).comp r
  have zero (x:A):π x = 0 ↔ x ∈ P:=
    Ideal.Quotient.eq_zero_iff_mem.trans (mem x)
  have u:IsUnit ((π.comp e) (lift4 (separant F))):=by
    have hu:IsUnit (r (e (lift4 (separant F)))):=
      IsLocalization.map_units L (⟨_,hs⟩:P.primeCompl)
    exact hu.map (Ideal.Quotient.mk m)
  have h:=graph_compare (π.comp e) u ((zero _).mpr hd) k
  rw [← zero (e (numerator F k)),← zero (e (lift4 (jetNumerator F (k+4))))]
  change (π.comp e) _ = 0 ↔ (π.comp e) _ = 0
  rw [← h]
  exact ⟨fun hz => by rw [hz,zero_mul],fun hz =>
    (u.pow (k+8)).mul_right_cancel (hz.trans (zero_mul _).symm)⟩

theorem eval_row5 (T:Polynomial Geom) (P:Row 5) :
    evalGeneric5 T (rowMap P) = polyToGeneric (atJet P T):=
  evalGeneric5_toGenericField5 P T

theorem eval_old (T:Polynomial Geom) (P:Row 4) :
    evalGeneric5 T (rowMap (lift4 P)) = polyToGeneric (atJet P T):=by
  rw [eval_row5,show lift4 P = liftRow P from rfl,atJet_liftRow]

theorem eval_num (hf:atJet F T = 0) (hs:atJet (separant F) T ≠ 0) (k:ℕ) :
    evalGeneric5 T (rowMap (numerator F k)) =
      polyToGeneric (Polynomial.derivative^[k+4] T) *
        polyToGeneric (atJet (separant F) T) ^ k:=by
  let e:= (evalGeneric5 T).comp (rowMap (n:=5))
  have nz:polyToGeneric (atJet (separant F) T) ≠ 0:=
    (map_ne_zero_iff _ polyToGeneric_injective).mpr hs
  have hu:IsUnit (e (lift4 (separant F))):=by
    change IsUnit (evalGeneric5 T (rowMap (lift4 (separant F))))
    rw [eval_old]
    exact isUnit_iff_ne_zero.mpr nz
  have hd:e (totalDeriv F) = 0:=by
    change evalGeneric5 T (rowMap (totalDeriv F)) = 0
    rw [eval_row5,totalDeriv_atJet_eq_zero hf,map_zero]
  have h:=graph_compare e hu hd k
  simp only [e,RingHom.comp_apply,eval_old,eval_jetNumerator F T hf,map_mul,map_pow] at h
  apply mul_right_cancel₀ (pow_ne_zero (k+8) nz)
  rw [h,show 2*(k+4) = k+(k+8) by omega,pow_add]
  rw [mul_comm (_ * _) _,← mul_assoc]

theorem eval_padded (hf:atJet F T = 0) (hs:atJet (separant F) T ≠ 0)
    (k i:ℕ) (hi:i ≤ k+4) :
    evalGeneric5 T (rowMap (padded F k i)) =
      polyToGeneric (Polynomial.derivative^[i] T) * polyToGeneric (atJet (separant F) T)^k:=by
  have den (n:ℕ):evalGeneric5 T (rowMap (denominator F n)) =
      polyToGeneric (atJet (separant F) T)^n:=by
    rw [denominator,map_pow,map_pow,eval_old]
  by_cases h:i < 4
  · rw [padded,dite_eq_left h,map_mul,map_mul,den,map_mul,map_mul,eval_old,
      K1_13_6_2_2.ordinary_eq_hasse,map_mul]
    simp only [rowMap,MvPolynomial.map_C,evalGeneric5,MvPolynomial.eval_C,
      atJet,MvPolynomial.eval_X,K1_13.jet]
  · rw [padded,dite_eq_right h,map_mul,map_mul,den,eval_num hf hs,
      show i-4+4 = i by omega,mul_assoc,← pow_add,Nat.add_sub_of_le (by omega:i-4 ≤ k)]

/-- Contraction after genuine extension of coefficients, including
the fifth coordinate. -/
theorem mark_contraction (T:Polynomial Geom) :
    (RingHom.ker (evalAlg5 T)).comap toAlg5 = mark5 T:=by
  ext y
  change evalAlg5 T (toAlg5 y) = 0 ↔ evalGeneric5 T y = 0
  rw [evalAlg5_toAlg5,map_eq_zero_iff _ genericToAlg.injective]

theorem graph_geometric {B:Ideal GeoFive} (hp:B.IsPrime)
    (hd:toAlg5 (rowMap (totalDeriv F)) ∈ B)
    (hs:toAlg5 (rowMap (lift4 (separant F))) ∉ B) (k:ℕ) :
    rowMap (numerator F k) ∈ B.comap toAlg5 ↔
      K1_13_6_2_2.generic5 (lift4 (jetNumerator F (k+4))) ∈ B:=by
  have base (x:Row 5):toAlg5 (rowMap x) = K1_13_6_2_2.generic5 x:=by
    rw [toAlg5,rowMap,MvPolynomial.map_map] <;> rfl
  rw [← base]
  exact graph_prime_iff (toAlg5.comp rowMap) hp hs hd k


end
end Koala6979.Link14
