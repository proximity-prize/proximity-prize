import ProximityPrize.SubmissionLower.Focus27Groups
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxSynthPendingDepth 24
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

namespace Koala6980.Rise09
noncomputable section
open Finset Polynomial
open scoped Polynomial Classical BigOperators
open K1 (K I p)
open K1_14 (Shape L Jet FX Seeds Equation atX graphEval jetAt liftPoly)
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2 (mass Fits dot)
open K1_14_3 (SeedClosure SeedField Surface Parent ProjectedProduct)
open Research6966 Research6969
open Pade.Native (Sep sheets)
open Part31 (hits degreeCap terminal)
variable {u:P1.Words} {del:Finset I} {M:P1.ModelAt 33949 u del}
  {Γ T:Finset K}
open K1_14_2_2_2_1 (seedDegree seedDegree_le)
open Koala6978.NativeAffineShave (tightAffineFee price_floor_tight)
open K1 (node)
open Part31 (nodes Box Ideals Genuine incident MarkContact cutPrice PairTest losses)
open K1_14_2 (Ambient OnJet toJet eval_toJet ODE fixedAt)
open K1_14_2_2 (Active RowCaps FixedPart ODECaps fixedOn sectionDegree weight sum_dot fits_mono)
open K1_14_2_2_4 (pairCap)
open Lower6960.DifferentialContact (Native)
open Lower6960.HelperPrefix (dual_order_of_tests exceptional_history timesShape)
open Lower6960.PrefixRows (power_caps)
open K1_14_2_2_2_3 (jetEquiv jetEquiv_apply)
open K1_14_3 (NoMovingCommon)
section Fixed
open P1_7_3 (persistentNodes hits_persistent)
open K1_13 (Geom Row extend embed)
open K1_13_5 (RegularAt)
open K1_13_5_3
open K1_14_2_5 (clear_equation factor_cover)
open K1_14_3_6 (power totalCap topCap)

open Part31 (common_bound incidence)

theorem section_bound {w:I → K} {T:Finset K} {s:K → (Polynomial K)} {d a v:ℕ}
    (hw:RetainedShortening.Word hits d w s T) (f:Row 2) (hf:Irreducible f) (hfpos:0 < f.degreeOf 1)
    (hreg: ∀ γ ∈ T,RegularAt 1 f (extend (s γ))) (ha:0 < a) (hv:0 < v)
    (i:I) (hmiss: ∃ γ ∈ T,(s γ).eval (node i) ≠ w i)
    (cut:MvPolynomial (Fin 2) CenterField)
    (hcut:cut ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1 a v)
    (heval: ∀ γ ∈ T,MvPolynomial.aeval (marked (extend (s γ))) cut = 0 ↔
      (s γ).eval (node i) = w i) :
    (T.filter fun γ => (s γ).eval (node i) = w i).card ≤
      MvPolynomial.cappedDegreeMixedVolume f.totalDegree (f.degreeOf 1) a v:=by
  classical
  let x (γ:K):=marked (extend (s γ))
  have hx:Set.InjOn x (T:Set K):=fun _ ha _ hb heq =>
    hw.distinct ha hb (Polynomial.map_injective _ embed.injective (marked_injective heq))
  have hroot (γ:K) (hγ:γ ∈ T):MvPolynomial.aeval (x γ) (plane f) = 0:=by
    dsimp only [x]
    rw [aeval_plane,(hreg γ hγ).1,map_zero]
  have hproper:cut ∉ Ideal.span {plane f}:=by
    obtain ⟨η,hη,hbad⟩:=hmiss
    intro hmem
    obtain ⟨q,hq⟩:=Ideal.mem_span_singleton.mp hmem
    exact hbad ((heval η hη).mp (by rw [hq,map_mul,hroot η hη,zero_mul]))
  let hits:=T.filter fun γ => (s γ).eval (node i) = w i
  have hplane:plane f ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1
      f.totalDegree (f.degreeOf 1):=by
    intro m hm
    have hm' :=MvPolynomial.support_map_subset toCenter f hm
    exact ⟨MvPolynomial.le_totalDegree hm',MvPolynomial.monomial_le_degreeOf 1 hm'⟩
  have hc:=capped_cut_card ha hv (plane_ne_zero hf.ne_zero) (plane_prime hf hfpos)
    hplane hcut hproper (hits.image x) (by
      intro z hz
      obtain ⟨γ,hγ,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨hγT,hγi⟩:=Finset.mem_filter.mp hγ
      exact ⟨hroot γ hγT,(heval γ hγT).mpr hγi⟩)
  rwa [Finset.card_image_of_injOn (hx.mono (Finset.filter_subset _ _))] at hc

private theorem volume_limit {t B v G:ℕ} (ht:0 < t) (large:2 ≤ B)
    (pos:0 < v) (slope:v ≤ G) (hb:G ≤ B) :
    MvPolynomial.cappedDegreeMixedVolume G v (totalCap t B) (topCap t B v) ≤ 4*t*(B*v):=by
    have x:totalCap t B ≤ 2*t*B:=by
      have h:=Nat.mul_le_mul_right (B-1) (show power t ≤ 2*t from Nat.sub_le ..)
      have e:=Nat.mul_add (2*t) (B-1) 1
      rw [Nat.sub_add_cancel (by omega:1 ≤ B),Nat.mul_one] at e
      unfold totalCap
      omega
    have y:topCap t B v ≤ 2*t*v:=by
      apply (min_le_right _ _).trans
      have h:=Nat.mul_le_mul_right (v-1) (show power t ≤ 2*t from Nat.sub_le ..)
      have e:=Nat.mul_add (2*t) (v-1) 1
      rw [Nat.sub_add_cancel (show 1 ≤ v from pos),Nat.mul_one] at e
      omega
    have capped:topCap t B v ≤ totalCap t B:=min_le_left _ _
    rw [MvPolynomial.cappedDegreeMixedVolume_eq slope capped]
    exact (Nat.add_le_add (Nat.mul_le_mul ((Nat.sub_le G v).trans hb) y)
      (Nat.mul_le_mul_left v x)).trans (le_of_eq (by ring))

private theorem fee_limit (z:ℕ) (hz:z ≤ 164670) :
    262144 * (4 * max 1 (164670-z)) ≤ (179613-z)*964000:=by omega

private theorem regular_credit {z count t B v:ℕ} (hz:z ≤ 164670)
    (arith:262144 * (4*t) ≤ (179613-z)*964000)
    (cnt: (179613-z)*count ≤ (262144-z)*(4*t*(B*v))) :
    count ≤ 964000 * B * v:=by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 179613-z by omega)
  calc
    _ ≤ (262144-z)*(4*t*(B*v)):=cnt
    _ ≤ 262144*(4*t*(B*v)):=Nat.mul_le_mul_right _ (Nat.sub_le ..)
    _ = 262144*(4*t)*(B*v):= (Nat.mul_assoc ..).symm
    _ ≤ (179613-z)*964000*(B*v):=Nat.mul_le_mul_right _ arith
    _ = _:=by ring

private theorem regular_price (F:P1.FamilyAt 179633 M Γ) (hi:M.overhead.toNat ≤ 33599)
    (sub:T ⊆ Γ) {B:ℕ} (large:2 ≤ B) (g:Row 2)
    (irr:Irreducible g) (pos:0 < g.degreeOf 1) (hb:g.totalDegree ≤ B)
    (reg: ∀ γ ∈ T,RegularAt 1 g (extend (F.scalar γ))) :
    T.card ≤ 964000 * B * g.degreeOf 1:=by
  let v:=g.degreeOf 1
  by_cases few:T.card ≤ 1
  · exact few.trans (Nat.mul_pos (Nat.mul_pos (by decide) (by omega:0 < B)) pos)
  let z:= (persistentNodes M.word T F.scalar).card
  let t:=max 1 (degreeCap - z)
  have hz:z ≤ degreeCap:=common_bound F hi sub (by omega)
  have ht:0 < t:=Nat.zero_lt_one.trans_le (le_max_left 1 (degreeCap - z))
  have ht' :t ≤ degreeCap:=max_le (by decide) (Nat.sub_le _ _)
  have total:0 < totalCap t B:=Nat.zero_lt_one.trans_le (Nat.le_add_right 1 _)
  have top:0 < topCap t B v:=lt_min total (ht.trans_le (Nat.le_add_left ..))
  have m:=volume_limit (t:=t) (B:=B) (v:=v) ht large pos (g.degreeOf_le_totalDegree 1) hb
  have cnt:=incidence F sub (4*t*(B*v)) (fun i miss => by
    obtain ⟨cut,hcut,he⟩:=P1_7_4_3.short_cut g (by decide:degreeCap < p) ht'
      pos hb le_rfl (persistentNodes M.word T F.scalar) (by change degreeCap ≤ z+t; unfold t; omega)
      M.word i
    let hw:=restricted_word F hi sub
    exact (section_bound hw g irr pos reg total top i miss cut hcut
      (fun γ hγ => he _ (hw.degree γ hγ) (reg γ hγ) (fun _ hj => hits_persistent hγ hj))).trans m)
  exact regular_credit (z:=z) (count:=T.card) (t:=t) (B:=B) (v:=v)
    hz (fee_limit z hz) cnt

theorem ode_price (F:P1.FamilyAt 179633 M Γ) (hi:M.overhead.toNat ≤ 33599)
    {B b j:ℕ} (large:2 ≤ B) (small:B ≤ 400000) (le:b ≤ B)
    (G:ODE) (caps:ODECaps G b j) :
    (Γ.filter fun γ => fixedAt G (F.scalar γ) = 0).card ≤
      964000 * B * j + (p+1)*b:=by
  let T:=Γ.filter fun γ => fixedAt G (F.scalar γ) = 0
  have sub:T ⊆ Γ:=filter_subset _ _
  let s:=F.scalar
  have hroot (γ:K) (m:γ ∈ T):fixedAt G (s γ) = 0:= (mem_filter.mp m).2
  obtain ⟨q,hq,hb,hj,hsolve⟩:=clear_equation G caps.1 caps.2.1 caps.2.2
  by_cases zero:b = 0
  · have eq:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (hb.trans_eq zero))
    have emp:T = ∅ :=by
      apply eq_empty_iff_forall_notMem.mpr
      intro γ m
      have h:=hsolve _ (hroot γ m)
      rw [K1_13.atJet,eq,MvPolynomial.eval_C] at h
      exact hq (eq.trans (by rw [h,map_zero]))
    change T.card ≤ _
    rw [emp,card_empty]
    exact Nat.zero_le _
  have mid:max b 2 ≤ B:=max_le le large
  obtain ⟨A,R,hA,hAb,hAj,hR,hRd,hcover⟩:=factor_cover q hq (le_max_right b 2)
    (mid.trans_lt (small.trans_lt (by decide))) (hb.trans (le_max_left ..)) hj
  have hw:=restricted_word F hi sub
  let ordinary:=T.filter fun γ => R.eval (extend (s γ)) = 0
  let reg (g:Row 2):=T.filter fun γ => RegularAt 1 g (extend (s γ))
  have hord:ordinary.card ≤ max b 2 * (max b 2 - 1):=by
    let v (γ:K):=extend (s γ)
    have hinj:Set.InjOn v (ordinary:Set K):=fun _ ha _ hb he =>
      hw.distinct (Finset.filter_subset _ _ ha) (Finset.filter_subset _ _ hb)
        (Polynomial.map_injective embed embed.injective he)
    have hcard: (ordinary.image v).card ≤ R.natDegree:=by
      apply Polynomial.card_le_degree_of_subset_roots
      intro z hz
      obtain ⟨γ,hγ,rfl⟩:=Finset.mem_image.mp hz
      exact (Polynomial.mem_roots hR).mpr (Finset.mem_filter.mp hγ).2
    rw [Finset.card_image_of_injOn hinj] at hcard
    exact hcard.trans hRd
  have htotal:T.card ≤ ordinary.card + ∑ g ∈ A,(reg g).card:=by
    have hsub:T ⊆ ordinary ∪ A.biUnion reg:=by
      intro γ hγ
      rcases hcover _ (hsolve _ (hroot γ hγ)) with hr | ⟨g,ha,hr⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ,hr⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨g,ha,Finset.mem_filter.mpr ⟨hγ,hr⟩⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))

  have charge: (∑ g ∈ A,(reg g).card) ≤ 964000 * B * j:=by
    apply le_trans _ (Nat.mul_le_mul_left (964000 * B) hAj)
    rw [Finset.mul_sum]
    exact sum_le_sum fun g hg => regular_price F hi (T:=reg g) ((filter_subset _ _).trans sub) large
      g (hA g hg).1 (hA g hg).2
      (((single_le_sum (fun f _ => Nat.zero_le f.totalDegree) hg).trans hAb).trans mid)
      (fun _ h => (mem_filter.mp h).2)
  have other:ordinary.card ≤ (p+1)*b:=calc
    _ ≤ max b 2 * (max b 2-1):=hord
    _ ≤ (2*b)*400000:=Nat.mul_le_mul (by omega) (by omega)
    _ = 800000*b:=by ring
    _ ≤ _:=Nat.mul_le_mul_right _ (by decide)
  exact htotal.trans ((Nat.add_le_add other charge).trans_eq (Nat.add_comm ..))

end Fixed

theorem fixed_costs (F:P1.FamilyAt 179633 M Γ) (hi:M.overhead.toNat ≤ 33599)
    {cap price:Box} (large:2 ≤ cap 2) (small:cap 2 ≤ 400000)
    (pt:1 ≤ price 0) (ode:964000 * cap 2 ≤ price 1)
    (seed:p+1 ≤ price 2) (direct:1 ≤ price 3):Part31.FixedCosts F cap price:=
  ⟨pt,seed,direct,fun b j hb _ f cf => (ode_price F hi large small hb f cf).trans
    (Nat.add_le_add (Nat.mul_le_mul_right _ ode) (Nat.mul_le_mul_right _ seed))⟩


end
end Koala6980.Rise09
