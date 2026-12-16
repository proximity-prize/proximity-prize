import ProximityPrize.SubmissionLower.Link14Rank
import ProximityPrize.SubmissionLower.Carry90

section Pack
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

variable {w:I → K} {s:Scalar} {Δ:Labels} {u:Solve14.SectionData} {F:Row 4}
  {hb:2 ≤ deg (rowMap F)} {hj:3 ≤ idx (rowMap F)}

def regularCost (u : Solve14.SectionData) (b j : ℕ) :=
  let d : ℝ := 133500
  let z := Proof04.Z b j
  max (z*73*d^2) (u.cost b j * (d+5625)*(d+12525) +
      z*d*(Crit01.lam^2/5626))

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
  (A:Prefix F (chartSlices GenericField hb hj) s Δ)
  (hv:A.D = Solve14.vector F) (hr:A.row = Solve14.testRow F)
  (light:TrueWeightLE F 31140849)

include hm geo inc hv hr light in
theorem charge_faces (hx:A.row 0 ∉ graph F) :
    let T:=Δ \ first s Δ F (A.row 0) (A.system 5625)
    ((first s Δ F (A.row 0) (A.system 5625)).card:ℝ) ≤
      lambda^2/5626 * (133500 * Proof04.Z (deg (rowMap F)) (idx (rowMap F)) -
        delta (chartSlices GenericField hb hj) (atMarks T (pts s) (raw F (A.row 0))) 2):=by
  intro T
  let L:=first s Δ F (A.row 0) (A.system 5625)
  have hL:L ⊆ Δ:=filter_subset _ _
  have hb' :=first_upper geo hx (chart_shift (hb:=hb) (hj:=hj) (A.fits 0))
  let V:=chartSlices GenericField hb hj
  have hd (a:K) (ha:a∈T):openCoord F ∉ point s a:=(inc a (sdiff_subset ha)).2.1
  obtain ⟨z,hz,hout⟩:=Solve14.avoid90 (x:=A.row 0) (L:=A.system 5625) hd (Γ:=Δ) (by exact le_rfl)
  have he:=Part23.carry90 hb' (Solve14.face_marks90 hd) hz
  have move (a:K) (ha:a∈L):∃ P,(Proof04.sat z (face F (A.row 0))).IsMinimalPrime P ∧ common (A.system 5625) P ∧ P ≤ point s a:=by
    obtain ⟨P,hp,hc,h⟩:=(mem_filter.mp ha).2
    exact ⟨P,(Proof04.minimal_sat (hout P hp hc)).mpr hp,hc,h⟩
  refine Crit02.cycle_pay he (point s) (openCoord F) (common (A.system 5625))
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
  have pay:=Crit02.pay_double (hm.mono hs) (one_chart hb hj) ((Crit02.inj5 hm).mono hs)
    (fun a _ => point_prime s a) hp.isPrime ul onP eq
  refine pay.trans (mul_le_mul_of_nonneg_right ?_ ul.delta_nonneg)
  have hw: (5626:ℝ) ≤ cycleWeight (face F (A.row 0)) P:=by
    exact_mod_cast A.face_length hp hc st
  unfold lambda
  linarith only [hw]

include hm geo inc hv hr light in
theorem charge_curves (hx:A.row 0 ∉ graph F) :
    let T:=Δ \ first s Δ F (A.row 0) (A.system 5625)
    ((middle s T F (A.system 12525)).card:ℝ) ≤
      lambda/6901 * (139125 *
        delta (chartSlices GenericField hb hj) (atMarks T (pts s) (raw F (A.row 0))) 2):=by
  intro T
  let V:=chartSlices GenericField hb hj
  let x:=A.row 0
  let N:=middle s T F (A.system 12525)
  have hT:T ⊆ Δ:=sdiff_subset
  have hN:N ⊆ T:=filter_subset _ _
  have hd (a:K) (ha:a ∈ T):= (inc a (hT ha)).2.1
  obtain ⟨z,hz,hcut⟩:=avoid_faces s Δ F x (A.system 5625)
  have on (a:K) (ha:a ∈ T):pairCut F x z ≤ point s a:=
    sup_le ((raw_le F x).trans (sup_le (inc a (hT ha)).1
      ((Ideal.span_singleton_le_iff_mem _).mpr (A.hit 0 a (hT ha)))))
      ((Ideal.span_singleton_le_iff_mem _).mpr (A.hits_system (hT ha) 5625 z hz))
  have fb:=first_upper geo hx (chart_shift (hb:=hb) (hj:=hj) (A.fits 0))
  have ih := fb.of_le (Solve14.face_marks90 hd)
  have hu:Part23.Upper V (restricted s T F x z) 1 (139125*delta V (atMarks T (pts s) (raw F x)) 2):=Solve14.cut_atMarks (d:=1) ih.at_delta
    (Solve14.second_regular geo hx hcut hd on) (by decide:0 < 139125) ((A.tests 5625).cost z hz)
  have cover (a:K) (ha:a ∈ N):=
    middle_cover geo hx hcut (A.entry (by decide:0 ≤ 12525))
      (A.nested (by decide:5625 ≤ 12525) hz) hd ha
  refine Crit02.cycle_pay hu (point s) (openCoord F) (common (A.system 12525))
    cover (fun a ha => hd a (hN ha)) (show 0 ≤ lambda/6901 by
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
      have all:common (A.system 5625) Q:=by
        change A.system 5625 ≤ Q.restrictScalars GenericField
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
  have hh:6901 ≤ cycleWeight (restricted s T F x z) P:=by
    obtain ⟨a,ha⟩:=ne
    exact A.curve_length (hN (sub ha)) (onP a ha) hz hp ho hc st
  have eq:=graph_equations (hm.mono hs) hb hj (fit_self hb hj) hp.isPrime
    (fun a ha => ⟨(inc a (hs ha)).onRow,(inc a (hs ha)).2.1⟩)
    (fun a ha => restricted_lt hp (hN (sub ha)) (onP a ha))
  have tests:=Crit02.equations_tests (one_chart hb hj) hp.isPrime ul
    (fun a _ => point_prime s a) onP (r:=fun _ => 1) (fun _ _ => le_rfl) eq
  have pay: (L.card:ℝ) ≤ lambda*delta V P 1:=by
    simpa only [sum_const,smul_eq_mul,mul_one,Nat.cast_one,one_mul] using
      Crit02.pay_curve (hm.mono hs) (one_chart hb hj) hp.isPrime ul
        ((Crit02.inj5 hm).mono hs) (fun a _ => point_prime s a) onP (by decide:0 < 1) tests
  refine pay.trans (mul_le_mul_of_nonneg_right ?_ ul.delta_nonneg)
  have hw: (6901:ℝ) ≤ cycleWeight (restricted s T F x z) P:=by exact_mod_cast hh
  unfold lambda
  linarith only [hw]

include hm geo inc hv hr light in
theorem proper_graph (hx:A.row 0 ∉ graph F) :
    (Δ.card:ℝ) ≤ regularCost u (deg (rowMap F)) (idx (rowMap F)):=by
  simp only [regularCost,lam_eq]
  apply le_max_of_le_right
  let L:=first s Δ F (A.row 0) (A.system 5625)
  let T:=Δ \ L
  let N:=middle s T F (A.system 12525)
  have hL:L ⊆ Δ:=filter_subset _ _
  have hT:T ⊆ Δ:=sdiff_subset
  have hN:N ⊆ T:=filter_subset _ _
  have hR:T \ N ⊆ Δ:=sdiff_subset.trans hT
  have h₁:=charge_faces hm geo inc A hv hr light hx
  have h₂:=charge_curves hm geo inc A hv hr light hx
  have h₃:=pay_residual (hm.mono hR) geo (fun a ha => inc a (hR ha))
    (residual_after geo hx (A.entry (by decide:0 ≤ 5625)) (A.system 12525) s Δ)
    ((A.tests 5625).mono hR) ((A.tests 12525).mono hR)
  rw [Crit02.splitCard hL,Crit02.splitCard hN]
  refine (add_le_add h₁ (add_le_add h₂ h₃)).trans ?_
  have hpos := (first_upper geo hx (chart_shift (hb:=hb) (hj:=hj) (A.fits 0))).of_le
    (Solve14.face_marks90 (Δ:=T) (s:=s) (fun a ha => (inc a (hT ha)).2.1))
  have shift : lambda/6901*139125 ≤ lambda^2/5626:=by norm_num [lambda]
  have pay:=mul_le_mul_of_nonneg_right shift hpos.delta_nonneg
  linarith only [pay]

end
end
end Koala6979.Link14
end Pack

section Pack
/-! A single cleared expansion in the physical ring gives both a
proper value section and the inverse to the projection at every
regular mark. The degree argument uses the graph direction (b-1,j-2,1). -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Link14
noncomputable section
open Finset Polynomial
open K1_13 (Geom Row atJet jet extend embed taylorLength)
open K1_13_6 (GenericField separant jetNumerator eval_jetNumerator)
open K1_13_6_3 (CoeffIdeal CoeffRing coeffPoint freshImage markPoint)
open K1_13_7_1 (ordinary_eq_hasse factorial_cast_ne_zero jet_bound topPartial_bound)
open Proof04 (rowMap deg idx chartSlices up)
open Solve14 (lifted point graph openCoord)
open MvPolynomial (weightedTotalDegree weightedTotalDegree_mul_le weightedTotalDegree_pow_le
  mem_restrictWeightedDegree_iff_weightedTotalDegree_le zeroLocus)
open scoped Classical BigOperators

variable {F:Row 4} {T:Polynomial Geom} {A:CoeffIdeal} {P:Ideal Five}

def paddedOrd (F:Row 4) (i:Fin 133500):Row 4:=
  separant F ^ (2*(133500-i.val)) * jetNumerator F i.val

def cleared (F:Row 4) (i:Fin 133500):Row 4:=
  MvPolynomial.C (C (i.val.factorial:Geom)⁻¹) * paddedOrd F i

theorem cleared_eval (hf:atJet F T = 0) (i:Fin 133500) :
    atJet (cleared F i) T = atJet (separant F) T ^ 267000 * hasseDeriv i.val T:=by
  have nz:=factorial_cast_ne_zero (i.isLt.trans (by decide:133500 < K1.p))
  have inv:C (i.val.factorial:Geom)⁻¹ * C (i.val.factorial:Geom) = 1:=by
    rw [← map_mul,inv_mul_cancel₀ nz,map_one]
  unfold cleared paddedOrd
  conv_lhs => unfold atJet
  rw [map_mul,MvPolynomial.eval_C,map_mul,map_pow]
  change _ * (atJet (separant F) T ^ _ * atJet (jetNumerator F i.val) T) = _
  rw [eval_jetNumerator _ _ hf,ordinary_eq_hasse]
  calc
    _ = (C (i.val.factorial:Geom)⁻¹ * C (i.val.factorial:Geom)) *
        ((atJet (separant F) T ^ (2*(133500-i.val)) *
          atJet (separant F) T ^ (2*i.val)) * hasseDeriv i.val T):=by ac_rfl
    _ = _:=by rw [inv,one_mul,← pow_add,← Nat.mul_add,Nat.sub_add_cancel i.isLt.le,show 2*133500 = 267000 by rfl]

def expansion (F:Row 4):Polynomial (Row 4):=
  ∑ i:Fin 133500,monomial i.val (cleared F i)

theorem expansion_map (hd:T.natDegree < 133500) (hf:atJet F T = 0) :
    (expansion F).map (MvPolynomial.eval (jet T:Fin 4 → Polynomial Geom)) =
    C (atJet (separant F) T ^ 267000) * taylor Polynomial.X (T.map C):=by
  let U:=taylor (Polynomial.X:Polynomial Geom) (T.map (C:Geom →+* Polynomial Geom))
  have co (i:ℕ):U.coeff i = hasseDeriv i T:=by
    unfold U
    rw [taylor_coeff,hasseDeriv_map,eval_map,eval₂_C_X]
  have degU:U.natDegree < 133500:=by
    unfold U
    rw [natDegree_taylor]
    exact natDegree_map_le.trans_lt hd
  have eq: (∑ j:Fin 133500,monomial j.val (hasseDeriv j.val T)) = U:=by
    simp only [← co]
    rw [Fin.sum_univ_eq_sum_range (fun n:ℕ => monomial n (U.coeff n))]
    exact (U.as_sum_range' _ degU).symm
  change _ = C _ * U
  rw [← eq,Finset.mul_sum,expansion,Polynomial.map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_monomial,Polynomial.C_mul_monomial]
  exact congrArg (monomial i.val) (cleared_eval hf i)

def recover (F:Row 4) (i:Fin taylorLength):Row 4:=
  (taylor (-MvPolynomial.C (Polynomial.X:Polynomial Geom)) (expansion F)).coeff i.val

theorem recover_eval (hd:T.natDegree < 133500) (hf:atJet F T = 0)
    (i:Fin taylorLength) :
    atJet (recover F i) T = C (T.coeff i.val) * atJet (separant F) T ^ 267000:=by
  unfold atJet recover
  rw [← Polynomial.coeff_map,Polynomial.map_taylor,map_neg,MvPolynomial.eval_C,
    expansion_map hd hf,taylor_mul,taylor_C,taylor_taylor]
  simp only [neg_add_cancel,add_neg_cancel,taylor_zero]
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_map,mul_comm] <;> rfl

theorem represent (F:Row 4) (p:CoeffRing) :
    ∃ (n:ℕ) (R:Row 4),∀ T:Polynomial Geom,T.natDegree < 133500 → atJet F T = 0 →
      atJet R T = C (MvPolynomial.eval (coeffPoint T) p) * atJet (separant F) T ^ n:=by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,MvPolynomial.C (C c),by intros; simp [atJet]⟩
  | add p q h₁ h₂ =>
    obtain ⟨n,R,hR⟩:=h₁
    obtain ⟨m,S,hS⟩:=h₂
    refine ⟨n+m,R * separant F ^ m + S * separant F ^ n,fun T hd hf => ?_⟩
    simp only [atJet,map_mul,map_pow,map_add]
    have h:=hR T hd hf
    have k:=hS T hd hf
    unfold atJet at h k
    rw [h,k,pow_add]
    ring
  | mul_X p i ih =>
    obtain ⟨n,R,hR⟩:=ih
    refine ⟨n+267000,R*recover F i,fun T hd hf => ?_⟩
    have h:=hR T hd hf
    have k:=recover_eval hd hf i
    unfold atJet at h k ⊢
    rw [map_mul,h,k,map_mul,MvPolynomial.eval_X,map_mul,pow_add]
    unfold coeffPoint
    exact mul_mul_mul_comm _ _ _ _

theorem Model.all_marks (m:Model F A) (short:Short A) (ctr:P.comap up = shadow A)
    {s:Join03.Messages} {a:P1.K} (hd: (extend (s a)).natDegree < 133500)
    (onF:atJet F (extend (s a)) = 0) (reg:openCoord F ∉ point s a)
    (sub:P ≤ point s a):markPoint s a ∈ zeroLocus Geom A:=by
  intro p hp
  obtain ⟨n,R,hR⟩:=represent F p
  have mem:K1_13_6.toGeneric R ∈ freshImage A:=by
    refine fresh m.prime fun x hx => ?_
    rw [hR _ (short_degree short hx) (physical m.row hx),poly_coeff,
      show MvPolynomial.eval x p = 0 from hx p hp,map_zero,zero_mul]
  have hit:= (Solve14.lifted_mem R s a).mp (sub
    ((above_mem («Z» :=freshImage A) ctr.symm R).mp mem))
  rw [hR _ hd onF] at hit
  exact C_injective (((mul_eq_zero.mp hit).resolve_right
    (pow_ne_zero _ (regular_sep reg))).trans (map_zero C).symm)

def valueRow (F:Row 4) (x a:Geom):Row 4:=
  (∑ i:Fin 133500,MvPolynomial.C ((C x-Polynomial.X)^i.val) * cleared F i) -
    MvPolynomial.C (C a) * separant F ^ 267000

theorem value_eval (hd:T.natDegree < 133500) (hf:atJet F T = 0) (x a:Geom) :
    atJet (valueRow F x a) T = atJet (separant F) T ^ 267000 * C (T.eval x - a):=by
  let E:=MvPolynomial.eval (jet T:Fin 4 → Polynomial Geom)
  have id:E (∑ i:Fin 133500,MvPolynomial.C ((C x-Polynomial.X)^i.val) * cleared F i) =
      ((expansion F).map E).eval (C x-Polynomial.X):=by
    rw [map_sum,expansion,Polynomial.map_sum,Polynomial.eval_finsetSum]
    refine sum_congr rfl fun i _ => ?_
    have ec (z:Polynomial Geom):E (MvPolynomial.C z) = z:=MvPolynomial.eval_C _
    rw [map_mul,ec,Polynomial.map_monomial,Polynomial.eval_monomial,mul_comm]
  have ec (z:Polynomial Geom):E (MvPolynomial.C z) = z:=MvPolynomial.eval_C _
  change E (valueRow F x a) = _
  rw [valueRow,map_sub,id,expansion_map hd hf,Polynomial.eval_mul,Polynomial.eval_C,taylor_eval]
  simp only [sub_add_cancel,add_sub_cancel]
  rw [Polynomial.eval_map_apply,map_mul,ec,map_pow]
  change _ - C a * atJet (separant F) T ^ 267000 = _
  rw [map_sub,mul_sub,mul_comm (C a)]

private theorem value_weight (w:Fin 4 → ℕ) (r:ℕ)
    (hsep:weightedTotalDegree w (separant F) ≤ r)
    (hnum: ∀ i,weightedTotalDegree w (jetNumerator F i) ≤ 1 + 2*i*r)
    (hr:0 < r) (x a:Geom):weightedTotalDegree w (valueRow F x a) ≤ 267001*r:=by
  have scalar {b:Row 4} (c:Polynomial Geom) :
      weightedTotalDegree w (MvPolynomial.C c * b) ≤ weightedTotalDegree w b:=
    (weightedTotalDegree_mul_le _ _ _).trans (by simp)
  unfold valueRow
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  apply Submodule.sub_mem
  · apply Submodule.sum_mem
    intro i _
    apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
    unfold cleared paddedOrd
    refine (scalar _).trans ((scalar _).trans ?_)
    refine (weightedTotalDegree_mul_le _ _ _).trans ((Nat.add_le_add
      ((weightedTotalDegree_pow_le _ _ _).trans (Nat.mul_le_mul_left _ hsep))
      (hnum i.val)).trans ?_)
    rw [← Nat.add_assoc,add_right_comm,← Nat.add_mul,← Nat.mul_add,Nat.sub_add_cancel i.isLt.le]
    omega
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
  exact (scalar _).trans ((weightedTotalDegree_pow_le _ _ _).trans
    (Nat.mul_le_mul (by decide) hsep))

private theorem cap_bound {u v M b j:ℕ} (h:u ≤ M*(b-1)) (k:v ≤ M*(j-2)) :
    Part23.firstCap u v ≤ M • Part23.graphDirection b j:=by
  intro i
  simp only [Pi.smul_apply,nsmul_eq_mul,Nat.cast_id]
  fin_cases i
  · exact h
  · exact k
  · exact Nat.zero_le _

theorem value_fits (hb:2 ≤ deg (rowMap F)) (hj:3 ≤ idx (rowMap F)) (x a:Geom) :
    lifted (valueRow F x a) ∈ (chartSlices GenericField hb hj).space 267001:=by
  let b:=deg (rowMap F)
  let j:=idx (rowMap F)
  have h₁:weightedTotalDegree 1 F ≤ b:= (Proof04.rowMap_wt F 1).ge
  have h₂:weightedTotalDegree Fin.val F ≤ j:= (Proof04.rowMap_wt F Fin.val).ge
  change 2 ≤ b at hb
  change 3 ≤ j at hj
  rw [lifted,Proof04.rowMap_lift]
  apply Part23.five.mem_box.mpr
  rw [Proof04.deg_five]
  refine cap_bound (b:=b) (j:=j) (M:=267001) ?_ ?_
  · rw [deg,Proof04.rowMap_wt]
    refine value_weight (F:=F) 1 (b-1) ((topPartial_bound 1 F).trans (Nat.sub_le_sub_right h₁ 1))
      (fun k => ?_) (by omega) x a
    have h:=jet_bound 1 0 (fun _ => le_rfl) (show (1:Fin 4 → ℕ) 3 ≤ b by
      change 1 ≤ b; omega) h₁ k
    simpa only [Pi.one_apply,add_zero,mul_left_comm,mul_assoc] using h
  · rw [idx,Proof04.rowMap_wt]
    have sep:weightedTotalDegree Fin.val (separant F) ≤ j-2:=
      (topPartial_bound Fin.val F).trans ((Nat.sub_le_sub_right h₂ 3).trans (by omega))
    refine value_weight (F:=F) Fin.val (j-2) sep (fun k => ?_) (by omega) x a
    have h:=jet_bound Fin.val 1 (fun _ => le_rfl) (show (3:Fin 4).val ≤ j from hj) h₂ k
    change weightedTotalDegree Fin.val (jetNumerator F k) ≤ 0+k*(2*(j-3)+1) at h
    rw [zero_add] at h
    exact h.trans ((Nat.mul_le_mul_left k (show 2*(j-3)+1 ≤ 2*(j-2) by omega)).trans
      (by rw [mul_left_comm,← mul_assoc]; omega))

end
end Koala6979.Link14
end Pack

section Pack
/-! The test can vanish on the entire threefold. Cut the coefficient
family and the native graph at the same word site. Each selected
coefficient surface gives a minimal prime of the physical cut, and
recovery works for every regular label on that prime. -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Link14
noncomputable section
open Finset
open P1 (K I node)
open K1_13 (Row Geom extend embed atJet taylorLength TrueWeightLE)
open K1_13_6 (GenericField separant toGeneric)
open K1_13_6_3 (CoeffIdeal CoeffRing freshImage valueCut valueCut_eval coeffPoint jetLinear
  markPoint dimension)
open Solve14 (Three Labels Scalar Through Geometry point point_prime graph lifted openCoord
  face one_chart chart_shift)
open Proof04 (rowMap deg idx up chartSlices)
open Part23 (Upper delta)
open Part19 (Messages6979)
open Koala6978.Jet4.AlgGeo (cycleWeight)
open Crit02 (hits miss)
open MvPolynomial (zeroLocus principalCut_natDegree_affineHilbertPolynomial_add_one)
open scoped Classical BigOperators

variable {w:I → K} {s:Scalar} {Δ:Labels} {a:K} {F:Row 4} {u:Solve14.SectionData}
  {hb:2 ≤ deg (rowMap F)} {hj:3 ≤ idx (rowMap F)}
  {P:Ideal Five} {A:CoeffIdeal}

theorem native_lower {b j d:ℕ} {hb:2 ≤ b} {hj:3 ≤ j} {B:ℝ}
    (hu:Upper (chartSlices GenericField hb hj) P d B)
    (hp:P.IsPrime) (hd:dimension P = d) (le:P ≤ point s a) :
    1 ≤ (4:ℝ)^d * B:=by
  let V:=chartSlices GenericField hb hj
  induction d generalizing P B with
  | zero =>
    rw [pow_zero,one_mul]
    refine hu 1 ⟨by norm_num,0,fun n => ?_⟩
    simpa only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,one_mul] using
      (Nat.cast_le (α:=ℝ)).mpr (Crit02.rank_one (one_chart hb hj) hp.ne_top (n+0))
  | succ d ih =>
    have lt:P < point s a:=lt_of_le_of_ne le (by
      intro h
      have hd' :dimension (point s a) = 0:=dim_point s a
      rw [h,hd'] at hd
      omega)
    obtain ⟨y,out,fit,hit⟩:=coord_section (Part23.graphDirection_pos hb hj) lt
    letI:=hp
    letI:=point_prime s a
    have cut:P ⊔ Ideal.span {y} ≤ point s a:=
      sup_le le ((Ideal.span_singleton_le_iff_mem _).mpr hit)
    obtain ⟨Q,hQ,hsub⟩:=Ideal.exists_minimalPrimes_le cut
    have drop:dimension Q+1 = dimension P:=
      principalCut_natDegree_affineHilbertPolynomial_add_one out hQ
    have hu' :=Crit02.shift_cut (d:=d) hu hp out (by decide:0 < 4)
      (chart_shift (hb:=hb) (hj:=hj) fit)
    have h:=ih (hu'.of_le hQ.le) hQ.isPrime (by omega) hsub
    rw [pow_succ,mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left
      (by rw [Nat.cast_ofNat]; exact mul_le_mul_of_nonneg_left hu.delta_le (by norm_num))
      (by positivity))

theorem degree_mark (hm:Messages6979 w Δ s) (ha:a ∈ Δ) :
    (extend (s a)).natDegree < 133500:=by
  rw [extend,Polynomial.natDegree_map]
  have hd: (s a).natDegree < 133478:=Nat.lt_succ_of_le (hm.degree a ha)
  -- The cleared expansion in Link14Read still covers all degrees below 133500.
  exact lt_trans hd (by decide: (133478:ℕ) < 133500)

theorem value_poly {z:CoeffVec} {x y:K}
    (h:MvPolynomial.eval z (valueCut x y) = 0): (poly z).eval (embed x) = embed y:=by
  rw [valueCut,map_sub,MvPolynomial.eval_C,sub_eq_zero] at h
  rw [← h]
  simp only [poly,Polynomial.eval_finsetSum,Polynomial.eval_monomial,jetLinear,map_sum,
    map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,Nat.choose_zero_right,Nat.cast_one,
    one_mul,Nat.sub_zero,mul_comm]

def chartSite (F:Row 4) (x y:K):=lifted (valueRow F (embed x) (embed y))

theorem chartSite_iff (hd: (extend (s a)).natDegree < 133500)
    (inc:Through s F u a) (x y:K) :
    chartSite F x y ∈ point s a ↔ (s a).eval x = y:=by
  rw [chartSite,Solve14.lifted_mem,value_eval hd inc.onRow,mul_eq_zero,
    or_iff_right (pow_ne_zero _ (regular_sep inc.2.1)),
    map_eq_zero_iff _ Polynomial.C_injective,sub_eq_zero,extend,Polynomial.eval_map_apply]
  exact embed.injective.eq_iff

theorem value_inside (m:Model F A) (short:Short A) {x y:K}
    (cut:valueCut x y ∈ A) (ctr:P.comap up = shadow A):chartSite F x y ∈ P:=by
  apply (above_mem («Z» :=freshImage A) ctr.symm _).mp
  refine fresh m.prime fun z hz => ?_
  have eval:=value_poly (x:=x) (y:=y) (z:=z) (hz _ cut)
  rw [value_eval (short_degree short hz) (physical m.row hz),eval,sub_self,map_zero,mul_zero]

def selected (F:Row 4) (P:Ideal Five):Prop:=
  ∃ A,Model F A ∧ Short A ∧ dimension A = 2 ∧ P.comap up = shadow A

theorem section_cover (geo:Geometry F u hb hj)
    (m:Model F A) (short:Short A) (dim:dimension A = 3)
    (inc:Through s F u a) (hd: (s a).natDegree < taylorLength)
    (mark:markPoint s a ∈ zeroLocus Geom A)
    {x y:K} (proper:valueCut x y ∉ A) (out:chartSite F x y ∉ graph F)
    (hit: (s a).eval x = y) :
    ∃ Q,(face F (chartSite F x y)).IsMinimalPrime Q ∧ selected F Q ∧ Q ≤ point s a:=by
  letI:=m.prime
  let J:=A ⊔ Ideal.span {valueCut x y}
  have onJ:markPoint s a ∈ zeroLocus Geom J:=by
    exact MvPolynomial.mem_zeroLocus_sup_span_singleton_iff.mpr
      ⟨mark,(valueCut_eval hd).mpr hit⟩
  obtain ⟨B,hB,markB⟩:=MvPolynomial.exists_retainedMinimalPrime_of_mem_zeroLocus
    J (1:CoeffRing) _ onJ (by simp)
  have hp:= (Ideal.mem_retainedMinimalPrimes.mp hB).1
  have drop:dimension B+1 = dimension A:=
    principalCut_natDegree_affineHilbertPolynomial_add_one proper hp
  have dimB:dimension B = 2:=by omega
  have sub:A ≤ B:=le_sup_left.trans hp.le
  have row:toGeneric F ∈ freshImage B:=
    (show freshImage A ≤ freshImage B from Ideal.comap_mono (Ideal.map_mono sub)) m.row
  have degree: (extend (s a)).natDegree < taylorLength:=by
    rw [extend,Polynomial.natDegree_map]
    exact hd
  have below:freshImage B ≤ K1_13_6.markIdeal (extend (s a)):=by
    have h:=below_poly markB
    rw [markPoint,coeff_poly degree] at h
    exact h
  have reg:toGeneric (separant F) ∉ freshImage B:=by
    intro h
    have he:=physical h markB
    rw [markPoint,coeff_poly degree] at he
    exact regular_sep inc.2.1 he
  have mB:=model hp.isPrime row reg
  have shortB:Short B:=fun i hi => sub (short i hi)
  have incl:shadow B ≤ (point s a).comap up:=by
    rw [point_contract,← Part26.mark_comap]
    exact Ideal.comap_mono below
  obtain ⟨Q,hqp,hq,hg,ctr,dq⟩:=mB.cone (point_prime s a) inc.1 inc.2.1 incl
  have hy:chartSite F x y ∈ Q:=value_inside mB shortB
    (hp.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))) ctr
  have le:face F (chartSite F x y) ≤ Q:=
    sup_le hg ((Ideal.span_singleton_le_iff_mem _).mpr hy)
  letI:=hq
  obtain ⟨R,hr,hrq⟩:=Ideal.exists_minimalPrimes_le le
  have dr:=face_dim geo out hr
  have eq:R = Q:=by
    by_contra ne
    have:=dim_lt hr.isPrime hq (lt_of_le_of_ne hrq ne)
    omega
  subst R
  exact ⟨Q,hr,⟨B,mB,shortB,dimB,ctr⟩,hqp⟩

theorem site_pay (hm:Messages6979 w Δ s) (geo:Geometry F u hb hj)
    (inc: ∀ a ∈ Δ,Through s F u a)
    (m:Model F A) (short:Short A) (dim:dimension A = 3)
    (marks: ∀ a ∈ Δ,markPoint s a ∈ zeroLocus Geom A) (i:I) (missed:miss w s Δ i) :
    ((hits w s Δ i).card:ℝ) ≤ rate 2 * (267001 * Proof04.Z (deg (rowMap F)) (idx (rowMap F))):=by
  let V:=chartSlices GenericField hb hj
  let q:=chartSite F (node i) (w i)
  obtain ⟨a,ha,ne⟩:=missed
  have out:q ∉ graph F:=fun h =>
    ne ((chartSite_iff (degree_mark hm ha) (inc a ha) _ _).mp ((inc a ha).1 h))
  have proper:valueCut (node i) (w i) ∉ A:=fun h =>
    ne ((valueCut_eval (Solve13.short hm a ha)).mp (marks a ha _ h))
  have fit:q ∈ V.space 267001:=value_fits hb hj _ _
  have hu:Upper V (face F q) 2 (267001 * Proof04.Z (deg (rowMap F)) (idx (rowMap F))):=by
    have h:=Crit02.shift_cut (d:=2) geo.graphUpper geo.base.prime out (by decide:0 < 267001)
      (chart_shift (hb:=hb) (hj:=hj) fit)
    intro c hc
    refine (h c hc).trans ?_
    rw [Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left geo.graphUpper.delta_le (by norm_num)
  have sub:hits w s Δ i ⊆ Δ:=filter_subset _ _
  have pos:0 ≤ rate 2:=by norm_num [rate]
  refine Crit02.cycle_pay hu (point s) (openCoord F) (selected F)
    (fun t ht => section_cover geo m short dim (inc t (sub ht)) (Solve13.short hm t (sub ht))
      (marks t (sub ht)) proper out (mem_filter.mp ht).2)
    (fun t ht => (inc t (sub ht)).2.1) pos ?_
  rintro Q hp _ ⟨B,mB,hB,dB,ctr⟩ L le _ onQ
  have l:=le.trans sub
  have ub:=hu.of_le hp.le
  have pay:=mB.count (hm.mono l) ub ctr.le dB (Or.inr rfl)
    (fun t ht => mB.all_marks hB ctr (degree_mark hm (l ht))
      (inc t (l ht)).onRow (inc t (l ht)).2.1 (onQ t ht))
  have hw: (1:ℝ) ≤ cycleWeight (face F q) Q:=by exact_mod_cast Crit02.weight_pos V hp
  exact pay.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ub.delta_nonneg hw) pos)

theorem whole_graph (hm:Messages6979 w Δ s) (geo:Geometry F u hb hj)
    (inc: ∀ a ∈ Δ,Through s F u a) (light:TrueWeightLE F 31140849)
    (hx:Solve14.testRow F 0 ∈ graph F) :
    (Δ.card:ℝ) ≤ regularCost u (deg (rowMap F)) (idx (rowMap F)):=by
  have z:=geo.graphUpper.delta_nonneg.trans geo.graphUpper.delta_le
  have r:=geo.lowerUpper.delta_nonneg.trans geo.lowerUpper.delta_le
  simp only [regularCost,lam_eq]
  apply le_max_of_le_left
  rcases Δ.eq_empty_or_nonempty with empty | ⟨a,ha⟩
  · rw [empty,card_empty,Nat.cast_zero]
    rcases contactOrder87_cases with h87 | h87 | h87 | h87 | h87 <;> rw [h87] at r <;> norm_num at r <;> linarith only [z,r]
  have ho:openCoord F ∉ graph F:=fun h => (inc a ha).2.1 ((inc a ha).1 h)
  have gd:=graph_dim geo
  obtain ⟨A,m,short,_,dim,marks⟩:=stable_model geo.base.prime le_rfl ho
    (Solve14.tangent_graph F) hx light (fun _ _ _ sub _ => sub)
  have all (t:K) (ht:t ∈ Δ):markPoint s t ∈ zeroLocus Geom A:=by
    exact marks (extend (s t)) ((degree_mark hm ht).trans (by decide:133500 < taylorLength))
      ((Ideal.comap_mono (inc t ht).1).trans_eq (point_contract _ _)) (regular_sep (inc t ht).2.1)
  have lower:=native_lower geo.graphUpper geo.base.prime gd (inc a ha).1
  have hd:1 ≤ rate 2 * (267001 * Proof04.Z (deg (rowMap F)) (idx (rowMap F))):=by
    norm_num [rate]
    linarith only [lower]
  have pay:=Crit02.pay_integral (Join03.occupancy hm) (Subset.refl Δ) hd
    (site_pay hm geo inc m short (dim.symm.trans gd) all)
  refine pay.trans ?_
  norm_num [rate]
  rcases contactOrder87_cases with h87 | h87 | h87 | h87 | h87 <;> rw [h87] at r <;> norm_num at r <;> linarith only [z,r]

theorem regular (hm:Messages6979 w Δ s) (geo:Geometry F u hb hj)
    (inc: ∀ a ∈ Δ,Through s F u a) (light:TrueWeightLE F 31140849) :
    (Δ.card:ℝ) ≤ regularCost u (deg (rowMap F)) (idx (rowMap F)):=by
  by_cases hx:Solve14.testRow F 0 ∈ graph F
  · exact whole_graph hm geo inc light hx
  exact proper_graph hm geo inc (Solve14.prefixAt hm hb hj (fun a ha => (inc a ha).onRow))
    rfl rfl light hx

end
end Koala6979.Link14
end Pack
