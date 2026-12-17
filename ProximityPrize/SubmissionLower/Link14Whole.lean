import ProximityPrize.SubmissionLower.Link14Read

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
  have hd: (s a).natDegree < 133483:=Nat.lt_succ_of_le ((hm.degreeClipped a ha).trans (by decide))
  -- The cleared expansion in Link14Read still covers all degrees below 133500.
  exact lt_trans hd (by decide: (133483:ℕ) < 133500)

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
    (inc: ∀ a ∈ Δ,Through s F u a) (light:TrueWeightLE F 33759987)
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
    (inc: ∀ a ∈ Δ,Through s F u a) (light:TrueWeightLE F 33759987) :
    (Δ.card:ℝ) ≤ Crit01.earlyRegularCost (deg (rowMap F)) (idx (rowMap F)):=by
  by_cases hx:Solve14.testRow F 0 ∈ graph F
  · exact whole_graph hm geo inc light hx
  exact proper_graph hm geo inc (Solve14.prefixAt hm hb hj (fun a ha => (inc a ha).onRow))
    rfl rfl light hx

end
end Koala6979.Link14
