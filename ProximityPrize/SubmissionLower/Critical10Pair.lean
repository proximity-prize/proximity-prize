import ProximityPrize.SubmissionLower.Critical10
import ProximityPrize.SubmissionLower.LocalRingGlue

/-!
Regular pair components in allocation 01. Count the native primes once.
For every such prime the degree bound applies to the full geometric pair
and hence to its smaller closed fibre. One physical cut suffices for all
the failed components, including primes with several geometric branches.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Koala6979.Crit10
noncomputable section

open Finset MvPolynomial
open P1 (K)
open K1_13 (Row extend InBox)
open K1_13_6 (GenericField GeoField GeoJets)
open Join03 (Word Surface Jets Messages Branch Witness mark Head Point RadicalFactors delay)
open Koala6978.Jet4.Subcase2bCore (shape4 mem_box4Submodule_iff shape4_mul_eq
  shape4_b_eq shape4_j_eq shape4_t_eq
  one_le_totalDegree_of_irreducible)
open Koala6978.Jet4.Subcase2b (genToGeo height_comap_genToGeo_eq)
open Koala6978.Jet4.AlgGeo (weighted_cut_of_local_order)
open scoped Classical BigOperators

variable {w:Word} {Γ:Finset K} {s:Messages} {P:Surface} {g q:Jets}

/-- Native version of the second-difference argument from Fast075 at
26c6d07. The proof body is lines 3753 to 3781 of that file. -/
private theorem native_degree (P:Surface) (hP:P ≠ ⊤)
    (hd: (affineHilbertPolynomial P).natDegree = 2):1 ≤ affineDegree P:=by
  let H:=affineHilbertPolynomial P
  change H.natDegree = 2 at hd
  have he (x:ℚ):H.eval x = H.coeff 0 + H.coeff 1 * x + H.coeff 2 * x ^ 2:=by
    rw [Polynomial.eval_eq_sum_range,hd]
    norm_num [Finset.sum_range_succ]
  obtain ⟨n,hn⟩:=exists_eval_affineHilbertPolynomial P
  have h (j:ℕ):H.eval ((n + j:ℕ):ℚ) = affineHilbertFunction P (n + j):=
    hn _ (Nat.le_add_right ..)
  have hdiff:2 * H.coeff 2 =
      (affineHilbertFunction P (n + 2):ℚ) - 2 * (affineHilbertFunction P (n + 1):ℚ) +
        (affineHilbertFunction P (n + 0):ℚ):=by
    rw [← h 0,← h 1,← h 2,he,he,he]
    push_cast
    ring
  have hdeg:affineDegree P = 2 * H.coeff 2:=by
    change (H.natDegree.factorial:ℚ) * H.leadingCoeff = 2 * H.coeff 2
    rw [Polynomial.leadingCoeff,hd]
    norm_num
  let z:ℤ:= (affineHilbertFunction P (n + 2):ℤ) -
    2 * (affineHilbertFunction P (n + 1):ℤ) + (affineHilbertFunction P (n + 0):ℤ)
  have hz: (z:ℚ) = affineDegree P:=by
    rw [hdeg,hdiff]
    push_cast [z]
    rfl
  have hp: (0:ℤ) < z:=by
    have hpos: (0:ℚ) < (z:ℚ):=by rw [hz]; exact affineDegree_pos hP
    exact_mod_cast hpos
  rw [← hz]
  exact_mod_cast (show (1:ℤ) ≤ z by omega)

/-- Count native components directly by cutting the prime hypersurface.
The field of definition of either polynomial need not be perfect. -/
theorem pair_count (hg:Irreducible g) (hq: ¬ g ∣ q)
    (T:Finset Surface) (ht: ∀ P ∈ T,(Ideal.span {g,q}).IsMinimalPrime P) :
    T.card ≤ g.totalDegree * q.totalDegree:=by
  let I:=Join03.principal g
  letI hi:I.IsPrime:=Join03.principal_prime hg
  have ho:q ∉ I:=fun h => hq (Ideal.mem_span_singleton.mp h)
  have hmin (P:Surface) (h:P ∈ T): (I ⊔ Ideal.span {q}).IsMinimalPrime P:=by
    have hm:=ht P h
    rw [Ideal.span_insert] at hm
    exact hm
  have bound:=weighted_cut_of_local_order hi ho 1 T (by
    intro P hp
    have hm:=hmin P hp
    letI:P.IsPrime:=hm.isPrime
    refine ⟨hm.isPrime,hm,?_⟩
    rw [pow_one]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P q).mpr
      ((ht P hp).le (Ideal.subset_span (by simp))))
  have hdeg:affineDegree I = (g.totalDegree:ℚ):=affineDegree_span_singleton hg.ne_zero
  rw [Nat.cast_one,one_mul,hdeg] at bound
  have hdim: (affineHilbertPolynomial I).natDegree + 1 = 4:=by
    have h:=natDegree_affineHilbertPolynomial_span_singleton_add_one hg.ne_zero hi.ne_top
    rw [Nat.card_fin] at h
    exact h
  have base: (T.card:ℚ) ≤ ∑ P ∈ T,affineDegree P:=by
    have hsum: (∑ _P ∈ T,(1:ℚ)) ≤ ∑ P ∈ T,affineDegree P:=by
      refine sum_le_sum fun P hp => native_degree P (ht P hp).isPrime.ne_top ?_
      have hdrop:=principalCut_natDegree_affineHilbertPolynomial_add_one ho (hmin P hp)
      omega
    simpa using hsum
  exact_mod_cast (base.trans bound)

section LyingOver
open Part26 (NativeJets)

-- Private integral extension proof from lean79/Port79_26.lean, lines 74 to 95.
attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem integral_jets:Algebra.IsIntegral NativeJets GeoJets:=by
  constructor
  intro x
  induction x using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨f,hm,hf⟩:=Algebra.IsIntegral.isIntegral (R:=GenericField) a
    refine ⟨f.map (C:GenericField →+* NativeJets),hm.map _,?_⟩
    have eq: (algebraMap NativeJets GeoJets).comp (C:GenericField →+* NativeJets) =
        (C:GeoField →+* GeoJets).comp (algebraMap GenericField GeoField):=by
      apply RingHom.ext
      intro c
      exact MvPolynomial.map_C _ _
    rw [Polynomial.eval₂_map,eq,← Polynomial.hom_eval₂,hf,map_zero]
  | add p q hp hq => exact hp.add hq
  | mul_X p i hp =>
    apply hp.mul
    have hi: (MvPolynomial.X i:GeoJets) = algebraMap NativeJets GeoJets (MvPolynomial.X i):=by
      rw [MvPolynomial.algebraMap_def,MvPolynomial.map_X]
    rw [hi]
    exact isIntegral_algebraMap

theorem above (hp:P.IsPrime): ∃ «Z» :Ideal GeoJets,«Z».IsPrime ∧ «Z».comap genToGeo = P:=by
  letI:P.IsPrime:=hp
  letI:Algebra.IsIntegral NativeJets GeoJets:=integral_jets
  have h: (P.map genToGeo).under NativeJets ≤ P:= (contraction P).le
  obtain ⟨«Z»,_,hz,he⟩:=Ideal.exists_ideal_over_prime_of_isIntegral P (P.map genToGeo) h
  exact ⟨«Z»,hz,he⟩

end LyingOver

/-- The map of the pair ideal is contained in the map of its native
component. The quotient onto the latter can only decrease local length. -/
theorem fibre_bound (hp: (Ideal.span {g,q}).IsMinimalPrime P)
    (hg:Irreducible g) (hq: ¬ g ∣ q)
    {«Z» :Ideal GeoJets} (hz: «Z».IsPrime) («over» : «Z».comap genToGeo = P) :
    K1_13_6.cycleLength (P.map genToGeo) «Z» hz ≤
      (↑(g.totalDegree * q.totalDegree):ℕ∞):=by
  letI: «Z».IsPrime:=hz
  let L:=Localization.AtPrime «Z»
  let j:=algebraMap GeoJets L
  have hle: ((Ideal.span {g,q}).map genToGeo).map j ≤ (P.map genToGeo).map j:=
    Ideal.map_mono (Ideal.map_mono hp.le)
  have hbez:=Join14.degree_bound hp hg.ne_zero (hg.isRelPrime_iff_not_dvd.mpr hq) hz «over»
  refine le_trans ?_ hbez
  exact Module.length_le_of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)

/-- Even a split prime passes the geometric branch test exactly when the
native Hasse tests pass. The length threshold comes from the two degrees. -/
theorem pair_iff (hp: (Ideal.span {g,q}).IsMinimalPrime P)
    (hg:Irreducible g) (hq: ¬ g ∣ q)
    (hd:g.totalDegree * q.totalDegree < K1.p) :
    Branch w P ↔ Tested w P:=by
  refine ⟨tested_of_branch,?_⟩
  intro ht
  obtain ⟨«Z»,hz,«over»⟩:=above hp.isPrime
  refine branch_of_tested ht hz «over» ?_ ?_
  · rw [← height_comap_genToGeo_eq hz,«over»]
    exact pair_height hg hq hp
  · rw [«over»]
    exact (fibre_bound hp hg hq hz «over»).trans_lt (by exact_mod_cast hd)

/-- The native cycle weight is also the multiplicity of every geometric
branch. The direction is chosen before quantifying over the branches. -/
theorem component_data (hp: (Ideal.span {g,q}).IsMinimalPrime P)
    (hg:Irreducible g) (hq: ¬ g ∣ q)
    (hd:g.totalDegree * q.totalDegree < K1.p) (hs:pderiv 3 g ∉ P) :
    ∃ (n:ℕ) (i:Fin 4),0 < n ∧ n ≤ g.totalDegree * q.totalDegree ∧ n < K1.p ∧
      Part24.lengthAt (Ideal.span {g,q}) ⟨P,hp.isPrime⟩ = (n:ℕ∞) ∧
      Koala6978.Jet4.AlgGeo.cycleWeight (Part23.pairIdeal g q) P = n ∧
      (∃ x ∈ P,Part26.tangent g i x ∉ P) ∧
      ∀ (B:Ideal GeoJets) (hb:B.IsPrime),B.comap genToGeo = P →
        K1_13_6.cycleLength (P.map genToGeo) B hb = 1 ∧
        K1_13_6.cycleLength ((Ideal.span {g,q}).map genToGeo) B hb = (n:ℕ∞):=by
  obtain ⟨«Z»,hz,«over»⟩:=above hp.isPrime
  have rel:=hg.isRelPrime_iff_not_dvd.mpr hq
  obtain ⟨n,he,pos,le⟩:=Join14.native_length hp hg.ne_zero rel hz «over»
  have small:= (Join14.degree_bound hp hg.ne_zero rel hz «over»).trans_lt
    (show (↑(g.totalDegree * q.totalDegree):ℕ∞) < (K1.p:ℕ∞) by exact_mod_cast hd)
  obtain ⟨i,dir⟩:=Join14.native_direction hp rel hs hz «over» small
  have hn:Part24.lengthAt (Ideal.span {g,q}) ⟨P,hp.isPrime⟩ = (n:ℕ∞):=he
  refine ⟨n,i,pos,le,le.trans_lt hd,hn,(Join03.native_multiplicity hp.isPrime hn).2,dir,?_⟩
  intro B hb hB
  exact ⟨Join14.fibre_one hb hB (Part26.branch_local_eq hp rel hs i dir hb hB),
    (Join14.pair_length_exact hp rel hs hb hB i dir).symm.trans he⟩

/-- Every regular mark on the pair admits a witness in the same finite
native list. The Hasse tests will be enforced jointly across all lists. -/
theorem pair_list (Γ:Finset K) (s:Messages) (w:Word)
    (hg:Irreducible g) (hq: ¬ g ∣ q)
    (hb:InBox (shape4 g) ⟨338,147,45⟩) (hd:q.totalDegree ≤ 32160) :
    ∃ T:Finset Surface,T.card ≤ (shape4 g).b * 32160 ∧
      (∀ P ∈ T,(Ideal.span {g,q}).IsMinimalPrime P ∧ (Tested w P → Branch w P)) ∧
      ∀ a ∈ Γ,g ∈ mark s a → q ∈ mark s a → pderiv 3 g ∉ mark s a →
        ∃ P ∈ T,Witness s a P:=by
  let T:= (Ideal.span {g,q}).minimalPrimesFinset
  have ht: ∀ P ∈ T,(Ideal.span {g,q}).IsMinimalPrime P:=
    fun _ h => Ideal.mem_minimalPrimesFinset.mp h
  have hdeg:g.totalDegree ≤ 338:=hb.1
  have small:=Part26.length_guard (Nat.mul_le_mul hdeg hd)
  refine ⟨T,?_,?_,?_⟩
  · exact (pair_count hg hq T ht).trans (Nat.mul_le_mul_left _ hd)
  · exact fun P h => ⟨ht P h,(pair_iff (ht P h) hg hq small).mpr⟩
  · intro a _ hga hqa hs
    letI: (mark s a).IsPrime:=Join03.mark_prime s a
    have hle:Ideal.span {g,q} ≤ mark s a:=by
      rw [Ideal.span_insert]
      exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hga)
        ((Ideal.span_singleton_le_iff_mem _).mpr hqa)
    obtain ⟨P,hmin,hpm⟩:=Ideal.exists_minimalPrimes_le hle
    have hp: (Ideal.span {g,q}).IsMinimalPrime P:=hmin
    obtain ⟨«Z»,hz,«over»⟩:=above hp.isPrime
    have hm: «Z» ≤ K1_13_6.markIdeal (extend (s a)):=
      Part25.branch_le_mark (P:=P) (B:= «Z») (S:=extend (s a)) «over» hpm
    refine ⟨P,Ideal.mem_minimalPrimesFinset.mpr hp,⟨«Z»,hz,«over»,hm⟩,g,?_,hs⟩
    exact ⟨hp.le (Ideal.subset_span (by simp)),mem_box4Submodule_iff.mpr hb⟩

/-- Differentiate the actual attaining generator to the exact multiplicity
of g. Its residual marked order is at least the full delay, simultaneously
at all messages, including those away from g. -/
theorem delay_companion (good:Part21.Good w Γ s) (hg:Irreducible g)
    (hs: ¬ g ∣ pderiv 3 g) (hd:0 < delay w g) :
    ∃ q:Jets,¬ g ∣ q ∧ InBox (shape4 q) Part41.bank ∧
      ∀ a ∈ Γ,q ∈ mark s a ^ delay w g:=by
  obtain ⟨W,r,n,hW,_,hr,⟨z,hz⟩,hnext⟩:=Join03.attaining (w:=w) (f:=g) hd le_rfl
  have hu:Part21.generic W ∈ Part21.U w r:=Part21.generator_mem hW
  have box:=Join03.bank_box (w:=w) r hu
  have hb: (Part21.generic W).totalDegree ≤ 32160:=box.1
  have hnz: ¬ g ∣ z:=by
    rintro ⟨y,hy⟩
    apply hnext
    exact ⟨y,by rw [hz,hy,pow_succ,mul_assoc]⟩
  have hzero:z ≠ 0:=fun h => hnz (by rw [h]; exact dvd_zero _)
  have hn:n < K1.p:=by
    have hprod: (Part42.caps (Part21.generic W)).b =
        n * g.totalDegree + z.totalDegree:=by
      rw [hz,Part42.caps_mul (pow_ne_zero n hg.ne_zero) hzero,Part42.caps_pow hg.ne_zero] <;> rfl
    have hle:=Nat.mul_le_mul_left n (one_le_totalDegree_of_irreducible hg)
    rw [Nat.mul_one] at hle
    change (Part21.generic W).totalDegree = _ at hprod
    exact lt_of_le_of_lt (hle.trans ((Nat.le_add_right _ _).trans (hprod.ge.trans hb)))
      (by decide:32160 < K1.p)
  refine ⟨(pderiv 3)^[n] (Part21.generic W),?_,?_,?_⟩
  · rw [hz]
    exact Part41.exact_partial hg 3 hs hn hnz
  · have hdeg (m:ℕ) :
        InBox (shape4 ((pderiv 3)^[m] (Part21.generic W))) Part41.bank:=by
      induction m with
      | zero => exact box
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        unfold InBox at ih ⊢
        rw [shape4_b_eq,shape4_j_eq,shape4_t_eq] at ih ⊢
        exact ⟨(weightedTotalDegree_pderiv_le _ 3 _).trans ih.1,
          (weightedTotalDegree_pderiv_le _ 3 _).trans ih.2.1,
          (weightedTotalDegree_pderiv_le _ 3 _).trans ih.2.2⟩
    exact hdeg n
  · intro a ha
    have hw:Part21.generic W ∈ mark s a ^ r:=
      mark_power (Part21.simultaneous good (r:=r) hu a ha)
    have hw' :Part21.generic W ∈ mark s a ^ (delay w g + n):=
      Ideal.pow_le_pow_right (by omega:delay w g + n ≤ r) hw
    have hc:=Part26.iterate_contact (pderiv 3) (M:=mark s a) (g:=0)
      (x:=Part21.generic W) (map_zero _) n (delay w g) (Ideal.mem_sup_left hw')
    simpa only [Part26.contact,Ideal.span_singleton_zero,sup_bot_eq] using hc

/-- The early product removes the small-delay cases. A single regular
incidence outside it supplies the nondivisibility used for every mark. -/
theorem factor_list (good:Part21.Good w Γ s) {H:Head w} (full:H.Full)
    (hg:Irreducible g) (hb:InBox (shape4 g) ⟨338,147,45⟩) :
    ∃ T:Finset Surface,T.card ≤ (shape4 g).b * 32160 ∧
      (∀ P ∈ T,Tested w P → Branch w P) ∧
      (T.Nonempty → ∃ q:Jets,¬ g ∣ q ∧ InBox (shape4 q) Part41.bank ∧
        (∀ a ∈ Γ,q ∈ mark s a ^ delay w g) ∧
        ∀ P ∈ T,(Ideal.span {g,q}).IsMinimalPrime P ∧ pderiv 3 g ∉ P) ∧
      ∀ a ∈ Γ,H.product ∉ mark s a → g ∈ mark s a → pderiv 3 g ∉ mark s a →
        ∃ P ∈ T,Witness s a P:=by
  by_cases h: ∃ a ∈ Γ,H.product ∉ mark s a ∧ g ∈ mark s a ∧ pderiv 3 g ∉ mark s a
  · obtain ⟨a,_,ha,hg',hs⟩:=h
    have ht:0 < (shape4 g).t:=by
      change 0 < g.degreeOf 3
      apply Nat.pos_of_ne_zero
      intro h0
      exact hs (by rw [pderiv_eq_zero_of_degreeOf_eq_zero h0]; exact Ideal.zero_mem _)
    have hd:10 < delay w g:=full.delay_of_incidence ha hg ht hg'
    have hdvd: ¬ g ∣ pderiv 3 g:=fun hdiv => hs ((mark s a).mem_of_dvd hdiv hg')
    obtain ⟨q,hq,hdeg,hmarks⟩:=delay_companion good hg hdvd (by omega)
    obtain ⟨T,card,htest,hit⟩:=pair_list Γ s w hg hq hb hdeg.1
    let C:=T.filter fun P => pderiv 3 g ∉ P
    refine ⟨C,(card_le_card (filter_subset _ T)).trans card,
      fun P hp => (htest P (mem_filter.mp hp).1).2,?_,?_⟩
    · intro _
      refine ⟨q,hq,hdeg,hmarks,?_⟩
      intro P hp
      exact ⟨(htest P (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
    intro b hmem _ hgb hsb
    have hm:q ∈ mark s b ^ 1:=
      Ideal.pow_le_pow_right (by omega:1 ≤ delay w g) (hmarks b hmem)
    rw [pow_one] at hm
    obtain ⟨P,hp,hw⟩:=hit b hmem hgb hm hsb
    exact ⟨P,mem_filter.mpr ⟨hp,fun hx => hsb (hw.1.native hx)⟩,hw⟩
  · refine ⟨∅,by simp,by simp,by simp,?_⟩
    exact fun a ha he hm hs => (h ⟨a,ha,he,hm,hs⟩).elim

/-- Local candidate lists, their aggregate size and one physical cut.
The same Q works for every factor of the point row. -/
theorem regular_cover (good:Part21.Good w Γ s) {H:Head w} (full:H.Full)
    {R:Row 4} (pt:Point Γ s R) {S:Finset Jets}
    (fac:RadicalFactors (Part21.generic R) S) :
    ∃ T:Jets → Finset Surface,
      (∀ g ∈ S,(T g).card ≤ (shape4 g).b * 32160) ∧
      (S.biUnion T).card ≤ 338 * 32160 ∧
      (∀ g ∈ S,(T g).Nonempty → ∃ q:Jets,¬ g ∣ q ∧ InBox (shape4 q) Part41.bank ∧
        (∀ a ∈ Γ,q ∈ mark s a ^ delay w g) ∧
        ∀ P ∈ T g,(Ideal.span {g,q}).IsMinimalPrime P ∧ pderiv 3 g ∉ P) ∧
      (∀ g ∈ S,∀ a ∈ Γ,H.product ∉ mark s a → g ∈ mark s a →
        pderiv 3 g ∉ mark s a → ∃ P ∈ T g,Witness s a P) ∧
      ∃ Q ∈ cutRows Γ s,Q ≠ 0 ∧ InBox (shape4 (Part21.generic Q)) Part41.bank ∧
        (∀ a ∈ Γ,Part21.generic Q ∈ mark s a ^ 4) ∧
        ∀ P ∈ S.biUnion T,Part21.generic Q ∈ P → Branch w P:=by
  have hR:Part21.generic R ≠ 0:=by
    intro hz
    have hs:=Part21.generic_support R
    rw [hz,MvPolynomial.support_zero] at hs
    exact pt.1 (MvPolynomial.support_eq_empty.mp hs.symm)
  have hsub {f:Jets} (hd:f ∣ Part21.generic R) :
      InBox (shape4 f) ⟨338,146,45⟩:=by
    obtain ⟨y,hy⟩:=hd
    have hn:f * y ≠ 0:=by rwa [← hy]
    have hm:=shape4_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
    rw [← hy] at hm
    have hbox:=pt.2.1
    unfold InBox at hbox ⊢
    omega
  have lists (g:Jets): ∃ C:Finset Surface,g ∈ S →
      C.card ≤ (shape4 g).b * 32160 ∧ (∀ P ∈ C,Tested w P → Branch w P) ∧
      (C.Nonempty → ∃ q:Jets,¬ g ∣ q ∧ InBox (shape4 q) Part41.bank ∧
        (∀ a ∈ Γ,q ∈ mark s a ^ delay w g) ∧
        ∀ P ∈ C,(Ideal.span {g,q}).IsMinimalPrime P ∧ pderiv 3 g ∉ P) ∧
      ∀ a ∈ Γ,H.product ∉ mark s a → g ∈ mark s a → pderiv 3 g ∉ mark s a →
        ∃ P ∈ C,Witness s a P:=by
    by_cases h:g ∈ S
    · have hb:=hsub ((dvd_prod_of_mem (fun f:Jets => f) h).trans fac.2.2.1)
      obtain ⟨C,hc⟩:=factor_list good full (fac.1 g h)
        ⟨hb.1,hb.2.1.trans (by decide:146 ≤ 147),hb.2.2⟩
      exact ⟨C,fun _ => hc⟩
    · exact ⟨∅,fun hg => (h hg).elim⟩
  choose T ht using lists
  obtain ⟨Q,hQ,hn,test⟩:=common_cut good (S.biUnion T)
  refine ⟨T,fun g hg => (ht g hg).1,?_,fun g hg => (ht g hg).2.2.1,fun g hg => (ht g hg).2.2.2,
    Q,hQ,hn,cut_box hQ,cut_mark hQ,?_⟩
  · have hsum: (∑ f ∈ S,(shape4 f).b) ≤ 338:=by
      have he:=Join03.shape_product S (fun f => f) (fun f hf => (fac.1 f hf).ne_zero)
      exact he.1.ge.trans (hsub fac.2.2.1).1
    refine card_biUnion_le.trans ((sum_le_sum (fun g hg => (ht g hg).1)).trans ?_)
    rw [← sum_mul]
    exact Nat.mul_le_mul_right _ hsum
  · intro P hp hm
    obtain ⟨g,hg,hpg⟩:=mem_biUnion.mp hp
    exact (ht g hg).2.1 P hpg (test P hp hm)

/-- Family-level output at the low-window parameters. Each regular mark
off the head has a native witness, and failure of retention forces the
same order-four equation to be proper at that witness. -/
theorem regular_family {u:P1.Words} {del:Finset P1.I} {M:P1.ModelAt 34377 u del}
    (F:P1.FamilyAt 179332 M Γ) (hi:M.overhead ≤ 1640) :
    ∃ R:Row 4,Point Γ F.scalar R ∧
    ∃ H:Head M.word,H.Full ∧
    ∃ S,RadicalFactors (Part21.generic R) S ∧
      (∀ a ∈ Γ,∃ g ∈ S,g ∈ mark F.scalar a) ∧
    ∃ T:Jets → Finset Surface,
      (∀ g ∈ S,(T g).card ≤ (shape4 g).b * 32160) ∧
      (S.biUnion T).card ≤ 338 * 32160 ∧
      (∀ g ∈ S,(T g).Nonempty → ∃ q:Jets,¬ g ∣ q ∧ InBox (shape4 q) Part41.bank ∧
        (∀ a ∈ Γ,q ∈ mark F.scalar a ^ delay M.word g) ∧
        ∀ P ∈ T g,(Ideal.span {g,q}).IsMinimalPrime P ∧ pderiv 3 g ∉ P) ∧
    ∃ Q ∈ cutRows Γ F.scalar,Q ≠ 0 ∧ InBox (shape4 (Part21.generic Q)) Part41.bank ∧
      K1_13.TrueWeightLE Q 4337245410 ∧
      (∀ a ∈ Γ,Part21.generic Q ∈ mark F.scalar a ^ 4) ∧
      ∀ g ∈ S,∀ a ∈ Γ,H.product ∉ mark F.scalar a → g ∈ mark F.scalar a →
        pderiv 3 g ∉ mark F.scalar a → ∃ P ∈ T g,Witness F.scalar a P ∧
          (Branch M.word P ∨ Part21.generic Q ∉ P):=by
  have good:=Part21.good_of_family F hi
  obtain ⟨R,pt⟩:=Join03.point_of_good good
  obtain ⟨H,full⟩:=Join03.full_head M.word
  obtain ⟨S,fac,cover⟩:=Join03.point_factors pt
  obtain ⟨T,count,budget,pairs,assign,Q,hQ,hn,hb,ord,test⟩:=regular_cover good full pt fac
  refine ⟨R,pt,H,full,S,fac,cover,T,count,budget,pairs,Q,hQ,hn,hb,cut_weight hQ,ord,?_⟩
  intro g hg a ha he hm hs
  obtain ⟨P,hp,hw⟩:=assign g hg a ha he hm hs
  refine ⟨P,hp,hw,?_⟩
  by_cases h:Part21.generic Q ∈ P
  · exact Or.inl (test P (mem_biUnion.mpr ⟨g,hg,hp⟩) h)
  · exact Or.inr h


end
end Koala6979.Crit10
