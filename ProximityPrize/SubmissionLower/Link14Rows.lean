import ProximityPrize.SubmissionLower.Proof04
import ProximityPrize.SubmissionLower.Fast074
import ProximityPrize.SubmissionLower.Merge03Base

section MergedLink14Chart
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

end MergedLink14Chart

section MergedLink14Rows

/-! Native Taylor entries in the precise (total, index, fifth) direction.
The first four entries need no denominator. This matters in short prefixes
when the index cap per step is one. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Link14
noncomputable section

open K1_13 (Row Geom atJet)
open K1_13_6 (GenericField separant)
open K1_13_6_2_2 (lift4 numerator denominator padded)
open K1_13_6_2_2_1 (fifthWeight support_bounds)
open Koala6978.Jet4 (jetPoint5 evalGeneric5 polyToGeneric polyToGeneric_injective)
open MvPolynomial (weightedTotalDegree)
open Proof04 (rowMap mark5)
open Part23 (five Caps)
open scoped Classical BigOperators

variable {F:Row 4} {T:Polynomial Geom} {v:Caps 3} {m:ℕ}

structure Fits (F:Row 4) (v:Caps 3):Prop where
  pos: ∀ i,0 < v i
  tot:weightedTotalDegree 1 F ≤ v 0 + 1
  idx:weightedTotalDegree Fin.val F ≤ v 1 + 2

def room (v:Caps 3) (m:ℕ):=five.box GenericField (m • v)

theorem coord_mem (hv: ∀ i,0 < v i) {i:Fin 5} (hi:i.val ≤ m) (hm:0 < m) :
    MvPolynomial.X i ∈ room v m:=by
  apply five.mem_box.mpr
  intro r
  have hx:weightedTotalDegree (five.wt r) (MvPolynomial.X i:Five) ≤ five.wt r i:=
    MvPolynomial.mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
      (MvPolynomial.X_mem_restrictWeightedDegree _ _ _ le_rfl)
  refine hx.trans (le_trans ?_ (show m ≤ (m • v) r by
    rw [Pi.smul_apply,nsmul_eq_mul]
    exact Nat.le_mul_of_pos_right _ (hv r)))
  fin_cases r
  · exact hm
  · exact hi
  · change (Pi.single (4:Fin 5) 1:Fin 5 → ℕ) i ≤ m
    rw [Pi.single_apply]
    split <;> omega

theorem room_C (c:GenericField):MvPolynomial.C c ∈ room v m:=by
  apply five.mem_box.mpr
  intro r
  simp [Part23.Weights.degrees]

theorem Fits.pads (fit:Fits F v) (k:ℕ) :
    rowMap (denominator F k) ∈ room v (k+4) ∧
      ∀ i ≤ k+4,rowMap (padded F k i) ∈ room v (k+4):=by
  have hb:weightedTotalDegree ((1:Fin 5 → ℕ) ∘ Fin.castSucc) F ≤ v 0 + 1:=fit.tot
  have hj:weightedTotalDegree ((Fin.val:Fin 5 → ℕ) ∘ Fin.castSucc) F ≤ v 1 + 2:=fit.idx
  have hf:weightedTotalDegree (fifthWeight ∘ Fin.castSucc) F ≤ 0:=by
    have hw:fifthWeight ∘ Fin.castSucc = (0:Fin 4 → ℕ):=by
      funext i
      change (Pi.single (Fin.last 4) 1:Fin 5 → ℕ) i.castSucc = 0
      rw [Pi.single_apply,if_neg (Fin.castSucc_ne_last i)]
    rw [hw]
    apply Finset.sup_le
    intro a _
    simp [Finsupp.weight_eq_sum]
  have h1:= (support_bounds 1 0 (fun _ => le_rfl) (by decide)
    (fun _ => le_rfl) hb (Nat.succ_pos _)).2 k
  have h2:= (support_bounds Fin.val 1 (fun _ => le_rfl) (by decide)
    (fun i => i.isLt.le) hj (show 3 ≤ v 1+2 by have:=fit.pos 1; omega)).2 k
  have h3:= (support_bounds fifthWeight 1 (fun i => by fin_cases i <;> decide) (by decide)
    (fun i => by fin_cases i <;> decide) hf (by decide)).2 k
  have bound {P:Row 5} (ht:weightedTotalDegree 1 P ≤ 1+k*(v 0+1-1+0))
      (hi:weightedTotalDegree Fin.val P ≤ 4+k*(v 1+2-3+1))
      (hl:weightedTotalDegree fifthWeight P ≤ 1+k*(0-0+1)) :
      rowMap P ∈ room v (k+4):=by
    apply five.mem_box.mpr
    intro i
    rw [Part23.Weights.degrees,Proof04.rowMap_wt,Pi.smul_apply,nsmul_eq_mul,Nat.cast_id,Nat.add_mul]
    fin_cases i
    · have hv:=fit.pos 0
      refine ht.trans ?_
      rw [Nat.add_sub_cancel,add_zero]
      change _ ≤ k*v 0+4*v 0
      omega
    · have hv:=fit.pos 1
      rw [show v 1+2-3+1 = v 1 by omega] at hi
      exact hi.trans (show 4+k*v 1 ≤ k*v 1+4*v 1 by omega)
    · have hv:=fit.pos 2
      refine hl.trans ?_
      change 1+k*(0-0+1) ≤ k*v 2+4*v 2
      have hk:=Nat.le_mul_of_pos_right k hv
      simp only [Nat.sub_zero,zero_add,mul_one]
      omega
  exact ⟨bound h1.1 h2.1 h3.1,fun i hi =>
    bound (h1.2 i hi) (h2.2 i hi) (h3.2 i hi)⟩

/-- The physical tests W_i used at and beyond the message cutoff. -/
def testRow (F:Row 4) (i:ℕ):=rowMap (numerator F (i-4))

theorem Fits.test (fit:Fits F v) {i:ℕ} (hi:4 ≤ i):testRow F i ∈ room v i:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hi
  rw [add_comm 4 k,testRow,Nat.add_sub_cancel,← K1_13_6_2_2.padded_last]
  exact (fit.pads k).2 _ le_rfl

theorem test_zero (hf:atJet F T = 0) (hs:atJet (separant F) T ≠ 0)
    {i:ℕ} (hi:4 ≤ i) (hd:T.natDegree < i):testRow F i ∈ mark5 T:=by
  change evalGeneric5 T (rowMap (numerator F (i-4))) = 0
  rw [eval_num hf hs,Nat.sub_add_cancel hi,K1_13_6_2_2.ordinary_eq_hasse,
    Polynomial.hasseDeriv_eq_zero_of_lt_natDegree T i hd,mul_zero,map_zero,zero_mul]

theorem Fits.read (fit:Fits F v) (pos:0 < m) (small:m ≤ 133500) :
    ∃ D ∈ room v m,∃ N:Fin m → Five,(∀ i,N i ∈ room v m) ∧
      ∀ T:Polynomial Geom,atJet F T = 0 → atJet (separant F) T ≠ 0 →
        evalGeneric5 T D ≠ 0 ∧ ∀ i,evalGeneric5 T (N i) =
          evalGeneric5 T D * polyToGeneric (Polynomial.hasseDeriv i.val T):=by
  by_cases hm:m < 4
  · let j (i:Fin m):Fin 5:= ⟨i.val,by omega⟩
    refine ⟨MvPolynomial.C 1,room_C _,fun i => MvPolynomial.X (j i),
      fun i => coord_mem fit.pos i.isLt.le pos,?_⟩
    intro T _ _
    simp [evalGeneric5,jetPoint5,K1_13.jet,j]
  let k:=m-4
  have eq:k+4 = m:=by omega
  have h:=fit.pads k
  rw [eq] at h
  let z (i:Fin m):=polyToGeneric (Polynomial.C (i.val.factorial:Geom))
  refine ⟨_,h.1,fun i => MvPolynomial.C (z i)⁻¹ * rowMap (padded F k i.val),
    fun i => by
      change MvPolynomial.C (z i)⁻¹ * rowMap (padded F k i.val) ∈ room v m
      rw [← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (h.2 _ i.isLt.le),?_⟩
  intro T hf hs
  have den:evalGeneric5 T (rowMap (denominator F k)) =
      polyToGeneric (atJet (separant F) T)^k:=by
    rw [denominator,map_pow,map_pow,eval_old]
  rw [den]
  refine ⟨pow_ne_zero _ ((map_ne_zero_iff _ polyToGeneric_injective).mpr hs),?_⟩
  intro i
  have hn:z i ≠ 0:=
    (map_ne_zero_iff _ polyToGeneric_injective).mpr
      ((map_ne_zero_iff _ Polynomial.C_injective).mpr
        (K1_13_7_1.factorial_cast_ne_zero (i.isLt.trans_le (small.trans (by decide)))))
  have ci:evalGeneric5 T (MvPolynomial.C (z i)⁻¹) = (z i)⁻¹:=MvPolynomial.eval_C _
  rw [map_mul,ci,eval_padded hf hs k i.val (by omega),K1_13_6_2_2.ordinary_eq_hasse,map_mul]
  change (z i)⁻¹ * (z i * _ * _) = _
  rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ hn,one_mul,mul_comm]


end
end Koala6979.Link14

end MergedLink14Rows
