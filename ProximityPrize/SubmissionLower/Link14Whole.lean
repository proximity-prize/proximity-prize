import ProximityPrize.SubmissionLower.Link14Proper

section MergedLink14Read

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
    lifted (valueRow F x a) ∈ (Solve14.field91 F hb hj).space 267001:=by
  let b:=deg (rowMap F)
  let j:=idx (rowMap F)
  have h₁:weightedTotalDegree 1 F ≤ b:= (Proof04.rowMap_wt F 1).ge
  have h₂:weightedTotalDegree Fin.val F ≤ j:= (Proof04.rowMap_wt F Fin.val).ge
  change 2 ≤ b at hb
  change 3 ≤ j at hj
  rw [lifted,Proof04.rowMap_lift]
  apply Solve14.liftUp91 F hb hj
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

end MergedLink14Read

section MergedLink14Whole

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

variable {w:I → K} {s:Scalar} {Δ:Labels} {a:K} {F:Row 4} {u:Three}
  {hb:2 ≤ deg (rowMap F)} {hj:3 ≤ idx (rowMap F)}
  {P:Ideal Five} {A:CoeffIdeal}

theorem native_lower {b j d:ℕ} {hb:2 ≤ b} {hj:3 ≤ j} {B:ℝ}
    (hu:Upper (Solve14.field91 F hb hj) P d B)
    (hp:P.IsPrime) (hd:dimension P = d) (le:P ≤ point s a) :
    1 ≤ (4:ℝ)^d * B:=by
  let V:=Solve14.field91 F hb hj
  induction d generalizing P B with
  | zero =>
    rw [pow_zero,one_mul]
    refine hu 1 ⟨by norm_num,0,fun n => ?_⟩
    simpa only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,one_mul] using
      (Nat.cast_le (α:=ℝ)).mpr (Crit02.rank_one (one_chart (F:=F) hb hj) hp.ne_top (n+0))
  | succ d ih =>
    have lt:P < point s a:=lt_of_le_of_ne le (by
      intro h
      have hd' :dimension (point s a) = 0:=dim_point s a
      rw [h,hd'] at hd
      omega)
    obtain ⟨i,out⟩:=Solve14.proper_coordinate lt
    let y:Five:=MvPolynomial.X i-MvPolynomial.C (Solve14.pts s a i)
    have fit:y∈V.space 4:=
      (V.space 4).sub_mem (Solve14.coordinate_mem (F:=F) hb hj (by decide)
        (Nat.le_of_lt_succ i.isLt)) (Solve14.const91 F hb hj _ _)
    have hit:y∈point s a:=by
      change MvPolynomial.eval (Solve14.pts s a) y = 0
      simp [y]
    letI:=hp
    letI:=point_prime s a
    have cut:P ⊔ Ideal.span {y} ≤ point s a:=
      sup_le le ((Ideal.span_singleton_le_iff_mem _).mpr hit)
    obtain ⟨Q,hQ,hsub⟩:=Ideal.exists_minimalPrimes_le cut
    have drop:dimension Q+1 = dimension P:=
      principalCut_natDegree_affineHilbertPolynomial_add_one out hQ
    have hu' :=Crit02.shift_cut (d:=d) hu hp out (by decide:0 < 4)
      (chart_shift (F:=F) (hb:=hb) (hj:=hj) fit)
    have h:=ih (hu'.of_le hQ.le) hQ.isPrime (by omega) hsub
    rw [pow_succ,mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left
      (by rw [Nat.cast_ofNat]; exact mul_le_mul_of_nonneg_left hu.delta_le (by norm_num))
      (by positivity))

theorem degree_mark (hm:Messages6979 w Δ s) (ha:a ∈ Δ) :
    (extend (s a)).natDegree < 133500:=by
  rw [extend,Polynomial.natDegree_map]
  have hd: (s a).natDegree < 133472:=Nat.lt_succ_of_le ((hm.degree a ha).trans (by decide))
  -- The cleared expansion in Link14Read still covers all degrees below 133500.
  exact lt_trans hd (by decide: (133472:ℕ) < 133500)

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
    ((hits w s Δ i).card:ℝ) ≤ rate 2 * (267001 * Proof04.Zmax91 (deg (rowMap F)) (idx (rowMap F))):=by
  let V:=Solve14.field91 F hb hj
  let q:=chartSite F (node i) (w i)
  obtain ⟨a,ha,ne⟩:=missed
  have out:q ∉ graph F:=fun h =>
    ne ((chartSite_iff (degree_mark hm ha) (inc a ha) _ _).mp ((inc a ha).1 h))
  have proper:valueCut (node i) (w i) ∉ A:=fun h =>
    ne ((valueCut_eval (Solve13.short hm a ha)).mp (marks a ha _ h))
  have fit:q ∈ V.space 267001:=value_fits hb hj _ _
  have hu:Upper V (face F q) 2 (267001 * Proof04.Zmax91 (deg (rowMap F)) (idx (rowMap F))):=by
    have h:=Crit02.shift_cut (d:=2) geo.graphUpper geo.base.prime out (by decide:0 < 267001)
      (chart_shift (F:=F) (hb:=hb) (hj:=hj) fit)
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
    (inc: ∀ a ∈ Δ,Through s F u a) (light:TrueWeightLE F 33761604)
    (hx:Solve14.testRow F 0 ∈ graph F) :
    (Δ.card:ℝ) ≤ Crit01.earlyRegularCost (deg (rowMap F)) (idx (rowMap F)):=by
  have z:=geo.graphUpper.delta_nonneg.trans geo.graphUpper.delta_le
  have r:=geo.lowerUpper.delta_nonneg.trans geo.lowerUpper.delta_le
  simp only [Crit01.earlyRegularCost,lam_eq]
  apply le_max_of_le_left
  rcases Δ.eq_empty_or_nonempty with empty | ⟨a,ha⟩
  · rw [empty,card_empty,Nat.cast_zero]
    rcases contactOrder87_cases with h87 | h87 | h87 | h87 | h87 | h87 <;> rw [h87] at r <;> norm_num at r <;> linarith only [z,r]
  have ho:openCoord F ∉ graph F:=fun h => (inc a ha).2.1 ((inc a ha).1 h)
  have gd:=graph_dim geo
  obtain ⟨A,m,short,_,dim,marks⟩:=stable_model geo.base.prime le_rfl ho
    (Solve14.tangent_graph F) hx light (fun _ _ _ sub _ => sub)
  have all (t:K) (ht:t ∈ Δ):markPoint s t ∈ zeroLocus Geom A:=by
    exact marks (extend (s t)) ((degree_mark hm ht).trans (by decide:133500 < taylorLength))
      ((Ideal.comap_mono (inc t ht).1).trans_eq (point_contract _ _)) (regular_sep (inc t ht).2.1)
  have lower:=native_lower (F:=F) geo.graphUpper geo.base.prime gd (inc a ha).1
  have hd:1 ≤ rate 2 * (267001 * Proof04.Zmax91 (deg (rowMap F)) (idx (rowMap F))):=by
    norm_num [rate]
    linarith only [lower]
  have pay:=Crit02.pay_integral (Join03.occupancy hm) (Subset.refl Δ) hd
    (site_pay hm geo inc m short (dim.symm.trans gd) all)
  refine pay.trans ?_
  norm_num [rate]
  rcases contactOrder87_cases with h87 | h87 | h87 | h87 | h87 | h87 <;> rw [h87] at r <;> norm_num at r <;> linarith only [z,r]

theorem regular (hm:Messages6979 w Δ s) (geo:Geometry F u hb hj)
    (inc: ∀ a ∈ Δ,Through s F u a) (light:TrueWeightLE F 33761604) :
    (Δ.card:ℝ) ≤ Crit01.earlyRegularCost (deg (rowMap F)) (idx (rowMap F)):=by
  by_cases hx:Solve14.testRow F 0 ∈ graph F
  · exact whole_graph hm geo inc light hx
  exact proper_graph hm geo inc (Solve14.prefixAt hm hb hj (fun a ha => (inc a ha).onRow))
    rfl rfl light hx

end
end Koala6979.Link14

end MergedLink14Whole
