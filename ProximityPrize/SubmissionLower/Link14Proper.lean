import ProximityPrize.SubmissionLower.Link14Rank
import ProximityPrize.SubmissionLower.Carry90

/-! Pay the proper first cut. Use the actual prefix on all three pieces.
The two invariant cases use the geometric rank comparison and the
noninvariant cases retain the lengths of the differential systems. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Link14
noncomputable section
open Finset
open scoped Classical
open P1 (K I)
open K1_13 (Row TrueWeightLE)
open K1_13_6 (GenericField)
open K1_13_6_3 (dimension)
open Part23 (delta)
open Solve14 (atMarks pts raw)

open Proof04 (chartSlices deg idx rowMap)
open Crit02 (lambda)
open Part19 (Messages6979)
open Koala6978.Jet4.AlgGeo (cycleWeight)
open Solve14 (Scalar Labels Three graph first face point openCoord common Geometry Through
  Prefix Stable chart_shift first_upper one_chart point_prime graph_double fit_self
  middle avoid_faces pairCut raw_le middle_upper middle_cover restricted graph_equations
  restricted_lt residual_after pay_residual)

variable {w:I → K} {s:Scalar} {Δ:Labels} {u:Three} {F:Row 4}
  {hb:2 ≤ deg (rowMap F)} {hj:3 ≤ idx (rowMap F)}

theorem graph_dim (geo:Geometry F u hb hj):dimension (graph F) = 3:=by
  have h:= (dimensions geo.base.prime 2 (by simpa using geo.base.height)).1
  omega

theorem face_dim (geo:Geometry F u hb hj) {x:Five} (hx:x ∉ graph F)
    {P:Ideal Five} (hp: (face F x).IsMinimalPrime P):dimension P = 2:=by
  letI:=geo.base.prime
  have h:dimension P + 1 = dimension (graph F):=
    MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hx hp
  rw [graph_dim geo] at h
  omega

section
variable (hm:Messages6979 w Δ s) (geo:Geometry F u hb hj)
  (inc: ∀ a ∈ Δ,Through s F u a)
  (A:Prefix F (Solve14.field91 F hb hj) s Δ)
  (hv:A.D = Solve14.vector F) (hr:A.row = Solve14.testRow F)
  (light:TrueWeightLE F 33759987)

include hm geo inc hv hr light in
theorem charge_faces (hx:A.row 0 ∉ graph F) :
    let T:=Δ \ first s Δ F (A.row 0) (A.system 4875)
    ((first s Δ F (A.row 0) (A.system 4875)).card:ℝ) ≤
      lambda^2/4876 * (133500 * Proof04.Zmax91 (deg (rowMap F)) (idx (rowMap F)) -
        delta (Solve14.field91 F hb hj) (atMarks T (pts s) (raw F (A.row 0))) 2):=by
  intro T
  let L:=first s Δ F (A.row 0) (A.system 4875)
  have hL:L ⊆ Δ:=filter_subset _ _
  have hb' :=first_upper geo hx (chart_shift (F:=F) (hb:=hb) (hj:=hj) (A.fits 0))
  let V:=Solve14.field91 F hb hj
  have hd (a:K) (ha:a∈T):openCoord F ∉ point s a:=(inc a (sdiff_subset ha)).2.1
  obtain ⟨z,hz,hout⟩:=Solve14.avoid90 (x:=A.row 0) (L:=A.system 4875) hd (Γ:=Δ) (by exact le_rfl)
  have he:=Part23.carry90 hb' (Solve14.face_marks90 hd) hz
  have move (a:K) (ha:a∈L):∃ P,(Proof04.sat z (face F (A.row 0))).IsMinimalPrime P ∧ common (A.system 4875) P ∧ P ≤ point s a:=by
    obtain ⟨P,hp,hc,h⟩:=(mem_filter.mp ha).2
    exact ⟨P,(Proof04.minimal_sat (hout P hp hc)).mpr hp,hc,h⟩
  refine Crit02.cycle_pay he (point s) (openCoord F) (common (A.system 4875))
    move (fun a ha => (inc a (hL ha)).2.1) (by positivity) ?_
  intro P hp' ho hc N sub ne onP
  have away := Proof04.sat_minimal_avoids hp'
  have hp := (Proof04.minimal_sat away).mp hp'
  rw [Proof04.sat_cycle hp.isPrime away]
  have hs:=sub.trans hL
  have ul:=hb'.of_le hp.le
  rw [← mul_assoc]
  by_cases st:Stable A.D P
  · have ht:MinimalTail F P:=by
      intro Q hQ subQ hg tests
      exact hp.2 ⟨hQ,sup_le hg ((Ideal.span_singleton_le_iff_mem _).mpr
        (by rw [hr]; exact tests 0))⟩ subQ
    have pay:=stable_count (hm.mono hs) ul hp.isPrime (le_sup_left.trans hp.le) ho
      (hv ▸ st) (by rw [← hr]; exact hc _ (A.entry (Nat.zero_le _))) light ht
      (face_dim geo hx hp) (Or.inr rfl) onP (fun a ha => (inc a (hs ha)).2.1)
    refine pay.trans (mul_le_mul_of_nonneg_right ?_ ul.delta_nonneg)
    have hw: (1:ℝ) ≤ cycleWeight (face F (A.row 0)) P:=by
      exact_mod_cast Crit02.weight_pos V hp
    norm_num [lambda,rate]
    linarith only [hw]
  have eq:=graph_double (hm.mono hs) geo.base hb hj (fit_self hb hj)
    (fun a ha => ⟨(inc a (hs ha)).onRow,(inc a (hs ha)).2.1⟩) hx hp onP
  have pay:=Crit02.pay_double (hm.mono hs) (one_chart (F:=F) hb hj) ((Crit02.inj5 hm).mono hs)
    (fun a _ => point_prime s a) hp.isPrime ul onP eq
  refine pay.trans (mul_le_mul_of_nonneg_right ?_ ul.delta_nonneg)
  have hw: (4876:ℝ) ≤ cycleWeight (face F (A.row 0)) P:=by
    exact_mod_cast A.face_length hp hc st
  unfold lambda
  linarith only [hw]

include hm geo inc hv hr light in
theorem charge_curves (hx:A.row 0 ∉ graph F) :
    let T:=Δ \ first s Δ F (A.row 0) (A.system 4875)
    ((middle s T F (A.system 8336)).card:ℝ) ≤
      lambda/3462 * (138375 *
        delta (Solve14.field91 F hb hj) (atMarks T (pts s) (raw F (A.row 0))) 2):=by
  intro T
  let V:=Solve14.field91 F hb hj
  let x:=A.row 0
  let N:=middle s T F (A.system 8336)
  have hT:T ⊆ Δ:=sdiff_subset
  have hN:N ⊆ T:=filter_subset _ _
  have hd (a:K) (ha:a ∈ T):= (inc a (hT ha)).2.1
  obtain ⟨z,hz,hcut⟩:=avoid_faces s Δ F x (A.system 4875)
  have on (a:K) (ha:a ∈ T):pairCut F x z ≤ point s a:=
    sup_le ((raw_le F x).trans (sup_le (inc a (hT ha)).1
      ((Ideal.span_singleton_le_iff_mem _).mpr (A.hit 0 a (hT ha)))))
      ((Ideal.span_singleton_le_iff_mem _).mpr (A.hits_system (hT ha) 4875 z hz))
  have fb:=first_upper geo hx (chart_shift (F:=F) (hb:=hb) (hj:=hj) (A.fits 0))
  have ih := fb.of_le (Solve14.face_marks90 hd)
  have hu:Part23.Upper V (restricted s T F x z) 1 (138375*delta V (atMarks T (pts s) (raw F x)) 2):=Solve14.cut_atMarks (d:=1) ih.at_delta
    (Solve14.second_regular geo hx hcut hd on) (by decide:0 < 138375) ((A.tests 4875).cost z hz)
  have cover (a:K) (ha:a ∈ N):=
    middle_cover geo hx hcut (A.entry (by decide:0 ≤ 8336))
      (A.nested (by decide:4875 ≤ 8336) hz) hd ha
  refine Crit02.cycle_pay hu (point s) (openCoord F) (common (A.system 8336))
    cover (fun a ha => hd a (hN ha)) (show 0 ≤ lambda/3462 by
      exact div_nonneg Crit02.lambda_pos.le (by norm_num)) ?_
  intro P hp ho hc L sub ne onP
  have hs:L ⊆ Δ:=sub.trans (hN.trans hT)
  have ul:=hu.of_le hp.le
  rw [← mul_assoc]
  by_cases st:Stable A.D P
  · obtain ⟨a,ha⟩:=ne
    have haT:=hN (sub ha)
    have below:pairCut F x z ≤ P:= (Solve14.le_atMarks _ _ _).trans hp.le
    have faceP:face F x ≤ P:=Solve14.face_le hp.isPrime ho (le_sup_left.trans below)
    have height:=Solve14.pair_grow geo.base hx hcut haT (hd a haT) hp.isPrime below (onP a ha)
    have height' :4 ≤ P.height.toNat:=by
      rw [← ENat.natCast_toNat (ht_finite hp.isPrime)] at height
      exact_mod_cast height
    have count:= (dimensions hp.isPrime _ (ENat.natCast_toNat (ht_finite hp.isPrime)).symm).1
    have drop:=dim_lt hp.isPrime (point_prime s a) (restricted_lt hp haT (onP a ha))
    have dim:dimension P = 1:=by omega
    have ht:MinimalTail F P:=by
      intro Q hQ subQ hg tests
      have all:common (A.system 4875) Q:=by
        change A.system 4875 ≤ Q.restrictScalars GenericField
        apply Submodule.span_le.mpr
        rintro y ⟨i,_,rfl⟩
        rw [hr]
        exact tests i
      have le:face F x ≤ Q:=sup_le hg ((Ideal.span_singleton_le_iff_mem _).mpr
        (all _ (A.entry (Nat.zero_le _))))
      have cut:pairCut F x z ≤ Q:=sup_le ((raw_le _ _).trans le)
        ((Ideal.span_singleton_le_iff_mem _).mpr (all z hz))
      exact hp.2 ⟨hQ,Solve14.below_mark haT hQ cut (subQ.trans (onP a ha))⟩ subQ
    have pay:=stable_count (hm.mono hs) ul hp.isPrime (le_sup_left.trans faceP) ho
      (hv ▸ st) (by rw [← hr]; exact hc _ (A.entry (Nat.zero_le _))) light ht
      dim (Or.inl rfl) onP (fun a ha => (inc a (hs ha)).2.1)
    refine pay.trans (mul_le_mul_of_nonneg_right ?_ ul.delta_nonneg)
    have hw: (1:ℝ) ≤ cycleWeight (restricted s T F x z) P:=by
      exact_mod_cast Crit02.weight_pos V hp
    norm_num [lambda,rate]
    linarith only [hw]
  have hh:3462 ≤ cycleWeight (restricted s T F x z) P:=by
    obtain ⟨a,ha⟩:=ne
    exact A.curve_length (hN (sub ha)) (onP a ha) hz hp ho hc st
  have eq:=graph_equations (hm.mono hs) hb hj (fit_self hb hj) hp.isPrime
    (fun a ha => ⟨(inc a (hs ha)).onRow,(inc a (hs ha)).2.1⟩)
    (fun a ha => restricted_lt hp (hN (sub ha)) (onP a ha))
  have tests:=Crit02.equations_tests (one_chart (F:=F) hb hj) hp.isPrime ul
    (fun a _ => point_prime s a) onP (r:=fun _ => 1) (fun _ _ => le_rfl) eq
  have pay: (L.card:ℝ) ≤ lambda*delta V P 1:=by
    simpa only [sum_const,smul_eq_mul,mul_one,Nat.cast_one,one_mul] using
      Crit02.pay_curve (hm.mono hs) (one_chart (F:=F) hb hj) hp.isPrime ul
        ((Crit02.inj5 hm).mono hs) (fun a _ => point_prime s a) onP (by decide:0 < 1) tests
  refine pay.trans (mul_le_mul_of_nonneg_right ?_ ul.delta_nonneg)
  have hw: (3462:ℝ) ≤ cycleWeight (restricted s T F x z) P:=by exact_mod_cast hh
  unfold lambda
  linarith only [hw]

include hm geo inc hv hr light in
theorem proper_graph (hx:A.row 0 ∉ graph F) :
    (Δ.card:ℝ) ≤ Crit01.earlyRegularCost (deg (rowMap F)) (idx (rowMap F)):=by
  simp only [Crit01.earlyRegularCost,lam_eq]
  apply le_max_of_le_right
  let L:=first s Δ F (A.row 0) (A.system 4875)
  let T:=Δ \ L
  let N:=middle s T F (A.system 8336)
  have hL:L ⊆ Δ:=filter_subset _ _
  have hT:T ⊆ Δ:=sdiff_subset
  have hN:N ⊆ T:=filter_subset _ _
  have hR:T \ N ⊆ Δ:=sdiff_subset.trans hT
  have h₁:=charge_faces hm geo inc A hv hr light hx
  have h₂:=charge_curves hm geo inc A hv hr light hx
  have h₃:=pay_residual (hm.mono hR) geo (fun a ha => inc a (hR ha))
    (residual_after geo hx (A.entry (by decide:0 ≤ 4875)) (A.system 8336) s Δ)
    ((A.tests 4875).mono hR) ((A.tests 8336).mono hR)
  rw [Crit02.splitCard hL,Crit02.splitCard hN]
  refine (add_le_add h₁ (add_le_add h₂ h₃)).trans ?_
  have hpos := (first_upper geo hx (chart_shift (F:=F) (hb:=hb) (hj:=hj) (A.fits 0))).of_le
    (Solve14.face_marks90 (Δ:=T) (s:=s) (fun a ha => (inc a (hT ha)).2.1))
  have shift : lambda/3462*138375 ≤ lambda^2/4876:=by norm_num [lambda]
  have pay:=mul_le_mul_of_nonneg_right shift hpos.delta_nonneg
  linarith only [pay]

end
end
end Koala6979.Link14
