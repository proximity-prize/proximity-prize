import ProximityPrize.SubmissionLower.Solve13Contact
import ProximityPrize.SubmissionLower.Proof06
import ProximityPrize.SubmissionLower.Port79_24
import ProximityPrize.SubmissionLower.Port79_23
/-! Native simple-curve lengths and contact of the physical pair on that curve. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala6979.Solve13
noncomputable section

open K1_13 (Row Geom extend taylorLength)
open K1_13_6 (GeoJets separant toGeneric membershipTest jetNumerator intersectionIdeal cycleLength)
open K1_13_6_3 (SimpleCut)
open Part26 (NativeJets extendJets)
open Proof06 (Pair Lift Surface test mult flow Stable localLength)
open Koala6978.Jet4.Subcase2b (toGen genToGeo genToGeo_comp_toGen)
open Koala6978.Jet4.AlgGeo (principalCut_cycleLength_ge)
open MvPolynomial (pderiv)
open scoped ENat Classical

variable {P B:Surface} {«Z» W:Ideal GeoJets} {F Q:Row 4}
  {g q y:NativeJets} {r:ℕ}

section Length

/-- A proper cut of a prime through B costs its order modulo the prime.
The same lower bound holds if the original parent ideal is smaller.
The multiplier is only required to avoid B. -/
theorem local_length_ge {I T:Surface} (hp:B.IsPrime)
    (ht:T.IsPrime) (hlt:T < B) (hi:I ≤ T) (hq:q ∈ B)
    (ord: ∃ d ∉ B,d*q ∈ B^r ⊔ I) :
    (r:ℕ∞) ≤ localLength (I ⊔ Ideal.span {q}) B hp:=by
  letI:B.IsPrime:=hp
  letI:T.IsPrime:=ht
  let J:=I ⊔ Ideal.span {q}
  have hin:J ≤ B:=sup_le (hi.trans hlt.le) ((Ideal.span_singleton_le_iff_mem _).mpr hq)
  by_cases fin:localLength J B hp = ⊤
  · exact le_top.trans_eq fin.symm
  have hm:=Join14.minimal_of_finite hp hin fin
  obtain ⟨d,hd,ha⟩:=ord
  obtain ⟨x,hx,b,hb,he⟩:=Submodule.mem_sup.mp ha
  have hxb:x ∈ B:= (B.add_mem_iff_left (hin (Ideal.mem_sup_left hb))).mp
    (he.symm ▸ B.mul_mem_left d hq)
  have lift (D:Surface) (p:D.IsPrime) (le:D ≤ B) (hT:T ≤ D) (hx' :x ∈ D) :
      J ≤ D:=by
    have aux:d*q ∈ D:=he ▸ D.add_mem hx' (hT (hi hb))
    have hq' := (p.mem_or_mem aux).resolve_left (fun h => hd (le h))
    exact sup_le (hi.trans hT) ((Ideal.span_singleton_le_iff_mem _).mpr hq')
  have hxt:x ∉ T:=fun h => hlt.not_ge (hm.2 ⟨ht,lift T ht hlt.le le_rfl h⟩ hlt.le)
  have hmin: (T ⊔ Ideal.span {x}).IsMinimalPrime B:=by
    refine ⟨⟨hp,sup_le hlt.le ((Ideal.span_singleton_le_iff_mem _).mpr hxb)⟩,?_⟩
    intro D hD le
    exact hm.2 ⟨hD.1,lift D hD.1 le (le_sup_left.trans hD.2)
      (hD.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))⟩ le
  let L:=Localization.AtPrime B
  let j:=algebraMap NativeJets L
  have hj:j x ∈ IsLocalRing.maximalIdeal L ^ r:=by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal B L,← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hx
  let A:=T ⊔ Ideal.span {x}
  have hle:J.map j ≤ A.map j:=by
    have hu:IsUnit (j d):= (IsLocalization.AtPrime.isUnit_to_map_iff L B d).mpr hd
    have hv:d*q ∈ A:=he ▸ A.add_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      (Ideal.mem_sup_left (hi hb))
    have hv' :=Ideal.mem_map_of_mem j hv
    rw [map_mul] at hv'
    apply Ideal.map_le_iff_le_comap.mpr
    exact sup_le ((hi.trans le_sup_left).trans Ideal.le_comap_map)
      ((Ideal.span_singleton_le_iff_mem _).mpr ((Ideal.unit_mul_mem_iff_mem _ hu).mp hv'))
  exact (principalCut_cycleLength_ge hxt hmin hj).trans
    (Module.length_le_of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle))

/-- At a simple divisor, every power of the defining test has precisely
its stated length. This works over either field. -/
theorem simple_power_length {A:Type*} [CommRing A] [IsNoetherianRing A]
    {I D:Ideal A} {x:A} (hi:I.IsPrime) (hd:D.IsPrime) (hx:x ∉ I)
    (hl:Part24.lengthAt (Part24.cut I x) ⟨D,hd⟩ = 1) (n:ℕ) :
    Part24.lengthAt (Part24.cut I (x^n)) ⟨D,hd⟩ = (n:ℕ∞):=by
  rw [Part24.length_cut_pow (Part24.regular_of_proper hi hx),hl,mul_one]

/-- A prime of height at least three strictly contains a prime through
any two specified entries. -/
theorem smaller_pair (hp:B.IsPrime) (hB:2 < B.height) (hg:g ∈ B) (hy:y ∈ B) :
    ∃ T:Surface,T.IsPrime ∧ T < B ∧ Ideal.span {g,y} ≤ T:=by
  letI:B.IsPrime:=hp
  have h:Ideal.span {g,y} ≤ B:=by
    rw [Ideal.span_insert]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hg)
      ((Ideal.span_singleton_le_iff_mem _).mpr hy)
  obtain ⟨T,ht,le⟩:=Ideal.exists_minimalPrimes_le h
  have hc: ({g,y}:Set NativeJets).ncard ≤ 2:= (Set.ncard_insert_le _ _).trans (by simp)
  have height:T.height ≤ 2:=
    (Ideal.height_le_ncard_of_mem_minimalPrimes_span (by simp) ht).trans (by exact_mod_cast hc)
  exact ⟨T,ht.isPrime,lt_of_le_of_ne le (fun e => hB.not_ge (e ▸ height)),ht.le⟩

/-- On a proper curve section the order of q modulo g gives a lower
bound for the length of the three actual equations, even when other
components also pass through this curve. -/
theorem triple_length (hp:P.IsPrime) (hP:P.height = 2) (hg:g ∈ P) (hq:q ∈ P)
    (hb:B.IsPrime) (hle:P ≤ B) (hy:y ∈ B) (out:y ∉ P)
    (ord: ∃ d b:NativeJets,d ∉ B ∧ d*q - b*g ∈ P^r) :
    (r:ℕ∞) ≤ localLength (Ideal.span {g,q} ⊔ Ideal.span {y}) B hb:=by
  letI:P.IsPrime:=hp
  letI:B.IsPrime:=hb
  have hlt:P < B:=lt_of_le_of_ne hle fun e => out (e.ge hy)
  have ht:=Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [hP] at ht
  have hB:2 < B.height:=lt_of_lt_of_le (by decide: (2:ℕ∞) < 2 + 1) ht
  obtain ⟨T,hT,hTB,hI⟩:=smaller_pair hb hB (hle hg) hy
  have swap:Ideal.span {g,q} ⊔ Ideal.span {y} = Ideal.span {g,y} ⊔ Ideal.span {q}:=by
    rw [Ideal.span_insert,Ideal.span_insert,sup_right_comm]
  rw [swap]
  apply local_length_ge hb hT hTB hI (hle hq)
  obtain ⟨d,b,hd,hpow⟩:=ord
  refine ⟨d,hd,?_⟩
  have hbg:b*g ∈ Ideal.span {g,y}:=
    Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  exact (Submodule.sub_mem_iff_left _ (Ideal.mem_sup_right hbg)).mp
    (Ideal.mem_sup_left (Ideal.pow_right_mono hle r hpow))

end Length

section Curves

/-- A chosen geometric lift suffices to extract a transverse direction.
All subsequent specializations may use different geometric primes. -/
theorem pair_contact (h:Pair g q) (hm: (Ideal.span {g,q}).IsMinimalPrime P)
    (hw:W.IsPrime) (hle:P ≤ W.comap extendJets)
    (hs:pderiv 3 g ∉ W.comap extendJets) (hr:r ≤ mult g q P) :
    ∃ d b:NativeJets,d ∉ W.comap extendJets ∧ d*q - b*g ∈ P^r:=by
  obtain ⟨«Z»,hz,he⟩:=Proof06.exists_lift hm.isPrime
  obtain ⟨i,hd⟩:=h.direction hm (h.lift hm hz he) (fun x => hs (hle x))
  exact contact_of_length hm h.proper i hd hw hle hs (h.length_eq hm) hr

theorem sep_out (hs:toGeneric (separant F) ∉ W) :
    pderiv 3 (toGen F) ∉ W.comap extendJets:=by
  rw [← Proof06.sep_native]
  change genToGeo (toGen (separant F)) ∉ W
  rwa [genToGeo_comp_toGen]

theorem flow_jets (st:Stable (flow (toGen F)) B) {k:ℕ}
    (hm:toGen (jetNumerator F k) ∈ B) (l:ℕ) :
    toGen (jetNumerator F (k+l)) ∈ B:=by
  induction l with
  | zero => exact hm
  | succ l ih =>
    rw [← Nat.add_assoc,jetNumerator,K1_13_6.clearedStep,map_sub,map_mul,map_mul,
      ← Proof06.flow_toGen]
    exact B.sub_mem (B.mul_mem_left _ (st _ ih)) (B.mul_mem_left _ ih)

/-- Contact of the companion survives every flow derivative on the
stable surface. The new denominator avoids the contracted curve. -/
theorem flow_contact (hp:B.IsPrime) (st:Stable (flow g) P)
    (ord: ∃ d b:NativeJets,d ∉ B ∧ d*q - b*g ∈ P^r) (l:ℕ) :
    ∃ d b:NativeJets,d ∉ B ∧ d*(flow g)^[l] q - b*g ∈ P^r:=by
  induction l with
  | zero => exact ord
  | succ l ih =>
    obtain ⟨d,b,hd,ho⟩:=ih
    let D:=flow g
    have h:=Proof06.stable_power (Proof06.flow_mul g) st r _ ho
    change D (d * D^[l] q - b*g) ∈ P^r at h
    have hmul:=Proof06.flow_mul g
    change Proof06.ProductRule D at hmul
    have hz:D g = 0:=Proof06.flow_self g
    rw [map_sub,hmul d (D^[l] q),hmul b g,hz,mul_zero,add_zero] at h
    refine ⟨d*d,d*D b-D d*b,hp.mul_notMem hd hd,?_⟩
    rw [Function.iterate_succ_apply']
    have he:d*d * D (D^[l] q) - (d*D b-D d*b)*g =
        d * (D d * D^[l] q + d * D (D^[l] q) - D b * g) -
        D d * (d * D^[l] q - b * g):=by ring
    change d*d * D (D^[l] q) - (d*D b-D d*b)*g ∈ P^r
    rw [he]
    exact (P^r).sub_mem ((P^r).mul_mem_left _ h) ((P^r).mul_mem_left _ ho)

/-- At the simple curve, the cut powers have their exact lengths over
both fields. The native triple has length at least the full pair
multiplicity, even if that triple has other components through the curve. -/
theorem simple_curve (pair:Pair (toGen F) (toGen Q))
    (hm: (Ideal.span {toGen F,toGen Q}).IsMinimalPrime P)
    (a:Lift P «Z») (eq:P.map extendJets = «Z»)
    (st:Stable (flow (toGen F)) P) (cut:SimpleCut F «Z» W)
    (hs:toGeneric (separant F) ∉ W) :
    let B:=W.comap extendJets
    let n:=mult (toGen F) (toGen Q) P
    let hb:=cut.minimal.isPrime.comap extendJets
    (P ⊔ Ideal.span {test F}).IsMinimalPrime B ∧
    Stable (flow (toGen F)) B ∧
    (∀ k,toGen (jetNumerator F (taylorLength+k)) ∈ B) ∧
    (∀ k:ℕ,localLength (P ⊔ Ideal.span {test F ^ k}) B hb = (k:ℕ∞) ∧
      cycleLength («Z» ⊔ Ideal.span {toGeneric (membershipTest F) ^ k}) W
        cut.minimal.isPrime = (k:ℕ∞)) ∧
    (∀ k:ℕ,∃ d b:NativeJets,d ∉ B ∧
      d*(flow (toGen F))^[k] (toGen Q) - b*toGen F ∈ P^n) ∧
    (n:ℕ∞) ≤ localLength
      (Ideal.span {toGen F,toGen Q} ⊔ Ideal.span {test F}) B hb:=by
  let B:=W.comap extendJets
  have hb:B.IsPrime:=cut.minimal.isPrime.comap extendJets
  obtain ⟨hmin,h1,stable⟩:=Proof06.simple_native a eq st cut hs
  have le:P ≤ B:=le_sup_left.trans hmin.le
  have ht:test F ∈ B:=hmin.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hproper:test F ∉ P:=fun h => cut.proper ((a.row_mem _).mpr h)
  have ord:=pair_contact pair hm cut.minimal.isPrime le (sep_out hs) le_rfl
  refine ⟨hmin,stable,flow_jets (k:=taylorLength) stable ht,fun k => ⟨?_,?_⟩,
    flow_contact hb st ord,?_⟩
  · exact simple_power_length a.native_prime hb hproper h1 k
  · exact simple_power_length a.prime cut.minimal.isPrime cut.proper cut.one k
  · exact triple_length hm.isPrime a.native_height (hm.le (Ideal.subset_span (by simp)))
      (hm.le (Ideal.subset_span (by simp))) hb le ht hproper ord

end Curves


end
end Koala6979.Solve13
