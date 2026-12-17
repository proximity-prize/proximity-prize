import ProximityPrize.SubmissionLower.LowAssembled6979

/-!
A single physical row for all failed native order tests in a finite pool.
The row has marked order four and stays on the 24000 taper at the actual
fourth cutoff. On the components it contains, the generator tests give
retention as soon as one small geometric fibre is available. For a
descended prime of a proper pair the fibre and height follow automatically.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace Koala6979.Crit10
noncomputable section

open P1 (K)
open K1_13 (Geom Row extend InBox)
open K1_13_2_2 (gradeWeight)
open K1_13_6 (GenericField GeoField GeoJets toGeneric)
open Koala6978.Jet4.AlgGeo (VanishesTo hasseDeriv multiOrder hasseDeriv_map hasseDeriv_zero
  coeff_hasseDeriv mem_support_hasseDeriv orderAt_hasseDeriv
  exists_minimal_proper_hasse_cut cycleLength_self k1_p_prime)
open Koala6978.Jet4.Subcase2b (genToGeo height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bCore (shape4 exists_notMem_biUnion_proper_submodules_infinite)
open Koala6978.Jet4.Row4Bank24000 (jetColumns24000 jetExponents24000_finite)
open Join03 (Word Surface Jets Messages Branch)
open scoped Classical

variable {w:Word} {Γ:Finset K} {s:Messages} {P:Surface}

/-- Test the original bank rows in the native polynomial algebra. -/
def Tested (w:Word) (P:Surface):Prop:=
  ∀ r:ℕ,∀ W ∈ Part21.bank w (Part21.limit r),
    VanishesTo P (Part21.generic W) (r-3)

theorem tested_of_branch (h:Branch w P):Tested w P:=
  fun r W hW => Part27.hasse_of_local h.prime (h.retains r W hW)

/-- A test in the native algebra works on every geometric branch above it. -/
theorem branch_of_tested (h:Tested w P) {«Z» :Ideal GeoJets}
    (hz: «Z».IsPrime) (over: «Z».comap genToGeo = P) (ht: «Z».height = 2)
    (hf:K1_13_6.cycleLength ((«Z».comap genToGeo).map genToGeo) «Z» hz < (K1.p:ℕ∞)) :
    Branch w P:=by
  refine ⟨«Z»,hz,over,ht,hf,?_⟩
  intro r W hW α ha
  have hm:hasseDeriv α (Part21.generic W) ∈ «Z».comap genToGeo:=
    over.ge (h r W hW α ha)
  change MvPolynomial.map (algebraMap GenericField GeoField)
    (hasseDeriv α (Part21.generic W)) ∈ «Z» at hm
  rw [hasseDeriv_map] at hm
  rw [← Part25.base_row]
  exact hm

/-- Keep the bound on polynomial coefficients when combining the cuts. -/
def cutRows (Γ:Finset K) (s:Messages):Submodule Geom (Row 4) where
  carrier:= {W | W ∈ Part21.pointLayer Γ s 4 ∧ Part21.Bounded (Part21.limit 4) W}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ hm => by simp at hm⟩
  add_mem' :=by
    intro U V hu hv
    refine ⟨Submodule.add_mem _ hu.1 hv.1,(Part21.bounded_iff _ _).mpr ?_⟩
    intro m i hi
    rw [MvPolynomial.coeff_add,Polynomial.coeff_add,
      (Part21.bounded_iff _ U).mp hu.2 m i hi,
      (Part21.bounded_iff _ V).mp hv.2 m i hi,add_zero]
  smul_mem' :=by
    intro c W hw
    refine ⟨Submodule.smul_mem _ c hw.1,?_⟩
    intro m hm
    rw [MvPolynomial.coeff_smul]
    exact lt_of_le_of_lt (Nat.add_le_add_right (Polynomial.natDegree_smul_le c (W.coeff m)) _)
      (hw.2 m (MvPolynomial.support_smul hm))

/-- The Hasse derivative removes a fixed multi-index from each monomial.
Its coefficient only acquires a constant factor. -/
theorem cut_mem (good:Part21.Good w Γ s) {r:ℕ} {W:Row 4}
    (hw:W ∈ Part21.bank w (Part21.limit r)) {α:Fin 4 →₀ ℕ}
    (ha:multiOrder α < r-3):hasseDeriv α W ∈ cutRows Γ s:=by
  have h4:4 ≤ r:=by omega
  have hlim:Part21.limit r ≤ Part21.limit 4:=
    Nat.sub_le_sub_left (Nat.mul_le_mul_right Part21.width (Nat.sub_le_sub_right h4 1)) _
  have hb:Part21.Bounded (Part21.limit 4) (hasseDeriv α W):=by
    intro m hm
    have hw' :Part21.wt m ≤ Part21.wt (m + α):=by
      unfold Part21.wt
      rw [← P0_9_2.weight_eq_sum m (fun i => Part21.degreeCap - i.val),
        ← P0_9_2.weight_eq_sum (m + α) (fun i => Part21.degreeCap - i.val),map_add]
      exact Nat.le_add_right _ _
    have hd: ((hasseDeriv α W).coeff m).natDegree ≤ (W.coeff (m + α)).natDegree:=by
      rw [coeff_hasseDeriv]
      exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_natCast,zero_add])
    exact lt_of_le_of_lt (Nat.add_le_add hd hw')
      ((hw.2.1 _ (mem_support_hasseDeriv hm)).trans_le hlim)
  refine ⟨⟨?_,?_,?_⟩,hb⟩
  · intro m hm
    exact Part21.taper_downward (hw.1 _ (mem_support_hasseDeriv hm))
  · intro m hm
    exact (hb m hm).trans_le (by decide:Part21.limit 4 ≤ Part21.wideCut + 1)
  · intro a ha' m hm
    have ho:=orderAt_hasseDeriv (Part21.generator_order good (r:=r) hw a ha') α
    exact (show 4 ≤ r - multiOrder α by omega).trans (ho m hm)

theorem proper_cut (good:Part21.Good w Γ s) (h: ¬ Tested w P) :
    ∃ Q ∈ cutRows Γ s,Part21.generic Q ∉ P:=by
  unfold Tested at h
  obtain ⟨r,hr⟩:=not_forall.mp h
  obtain ⟨W,hw⟩:=not_forall.mp hr
  obtain ⟨hW,hfail⟩:=not_imp.mp hw
  obtain ⟨α,ha,hn,_,_⟩:=exists_minimal_proper_hasse_cut hfail
  refine ⟨hasseDeriv α W,cut_mem good (r:=r) hW ha,?_⟩
  unfold Part21.generic
  rw [hasseDeriv_map]
  exact hn

private theorem bot_fails (w:Word): ¬ Tested w ⊥ :=by
  intro ht
  obtain ⟨W,hn,hw,_⟩:=Part21.deep_generator w
  have h:=ht 307 W hw 0 (show multiOrder (0:Fin 4 →₀ ℕ) < 307-3 by simp)
  rw [hasseDeriv_zero] at h
  have hzero:Part21.generic W = 0:=Ideal.mem_bot.mp h
  exact hn (Koala6978.Jet4.Subcase2b.toGen_injective
    (show Koala6978.Jet4.Subcase2b.toGen W = Koala6978.Jet4.Subcase2b.toGen 0 from
      hzero.trans (map_zero Part21.generic).symm))

/-- One row handles the whole finite pool, including non-prime ideals.
Adjoining the zero ideal ensures a nonzero row even for an empty pool. -/
theorem common_cut (good:Part21.Good w Γ s) (T:Finset Surface) :
    ∃ Q ∈ cutRows Γ s,Q ≠ 0 ∧ ∀ P ∈ T,Part21.generic Q ∈ P → Tested w P:=by
  let V:=cutRows Γ s
  let U:= (insert (⊥ :Surface) T).filter fun P => ¬ Tested w P
  let bad (P:Surface):= ((P.comap Part21.generic).restrictScalars Geom).comap V.subtype
  have proper: ∀ P ∈ U,bad P ≠ ⊤ :=by
    intro P hp he
    obtain ⟨W,hw,hn⟩:=proper_cut good (Finset.mem_filter.mp hp).2
    have hm: (⟨W,hw⟩:V) ∈ bad P:=by rw [he]; trivial
    exact hn hm
  obtain ⟨Q,hQ⟩:=exists_notMem_biUnion_proper_submodules_infinite (k:=Geom) (V:= ↥V) U bad proper
  refine ⟨Q.val,Q.property,?_,?_⟩
  · intro he
    apply hQ ⊥ (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,bot_fails w⟩)
    change Part21.generic Q.val ∈ (⊥ :Surface)
    rw [he,map_zero]
    exact Ideal.zero_mem _
  · intro P hp hm
    by_contra ht
    exact hQ P (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hp,ht⟩) hm

theorem cut_box {Q:Row 4} (hq:Q ∈ cutRows Γ s) :
    InBox (shape4 (Part21.generic Q)) Part41.bank:=by
  have hs: (Part21.generic Q).support ⊆ jetColumns24000:=by
    rw [Part21.generic_support]
    exact fun m hm => jetExponents24000_finite.mem_toFinset.mpr (hq.1.1 m hm)
  have hm:Part21.generic Q ∈
      Koala6978.Jet4.Subcase2bCore.Box4Submodule GenericField 32160 13920 4320:=by
    rw [Koala6978.Jet4.Subcase2bCore.Box4Submodule,MvPolynomial.mem_restrictSupport_iff]
    exact fun m hm => Join03.columns_box m (hs hm)
  exact Koala6978.Jet4.Subcase2bCore.mem_box4Submodule_iff.mp hm

/-- The fourth layer saves three widths. The physical weight adds
1500 per jet factor, with at most 32160 factors in each monomial. -/
theorem cut_weight {Q:Row 4} (hq:Q ∈ cutRows Γ s) :
    K1_13.TrueWeightLE Q 4354611810:=by
  intro m hm
  have hb:m.weight gradeWeight ≤ 32160:= (hq.1.1 m hm).1
  have hw: (Q.coeff m).natDegree + Part21.wt m < 4306371810:=
    (hq.2 m hm).trans_le (by decide)
  rw [P0_9_2.weight_eq_sum m gradeWeight] at hb
  unfold Part21.wt at hw
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hb
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [Fin.sum_univ_four,gradeWeight,one_mul] at hb
  rw [Fin.sum_univ_four] at hw ⊢
  change (Q.coeff m).natDegree +
    (132171*m 0 + 132170*m 1 + 132169*m 2 + 132168*m 3) < 4306371810 at hw
  change (Q.coeff m).natDegree +
    (133671*m 0 + 133670*m 1 + 133669*m 2 + 133668*m 3) ≤ 4354611810
  omega

/-- Translate back over the native function field. Every translated
monomial contributes its full degree to the ordinary power of the mark. -/
theorem mark_power {Q:Jets} {S:Polynomial Geom} {r:ℕ}
    (h:Part21.GenericOrder Q S r):Q ∈ Part25.nativeMark S ^ r:=by
  let x:=Part26.nativePoint S
  let A:Jets →ₐ[GenericField] Jets:=
    MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (x i)
  let B:Jets →ₐ[GenericField] Jets:=
    MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (x i)
  have hcancel:B.comp A = AlgHom.id GenericField Jets:=by
    apply MvPolynomial.algHom_ext
    intro i
    simp [A,B]
  have he:B (A Q) = Q:=DFunLike.congr_fun hcancel Q
  let M:=Part26.nativeMark S
  have hx (i:Fin 4):B (MvPolynomial.X i) ∈ M:=by
    simp [M,Part26.nativeMark,RingHom.mem_ker,B,x]
  change ∀ m ∈ (A Q).support,r ≤ m.sum (fun _ a => a) at h
  rw [show Part25.nativeMark S = M from Part26.mark_comap S,← he,
    MvPolynomial.as_sum (A Q),map_sum]
  apply Ideal.sum_mem
  intro m hm
  rw [MvPolynomial.monomial_eq,map_mul,Finsupp.prod,map_prod]
  apply Ideal.mul_mem_left
  apply Ideal.pow_le_pow_right (h m hm)
  have hp:=Ideal.prod_mem_prod (s:=m.support)
    (I:=fun i => M ^ m i) (x:=fun i => B (MvPolynomial.X i) ^ m i)
    (fun i _ => Ideal.pow_mem_pow (hx i) (m i))
  rw [Finset.prod_pow_eq_pow_sum] at hp
  simp only [map_pow]
  exact hp

theorem cut_mark {Q:Row 4} (hq:Q ∈ cutRows Γ s) (a:K) (ha:a ∈ Γ) :
    Part21.generic Q ∈ Join03.mark s a ^ 4:=
  mark_power ((Part21.generic_order_iff Q (extend (s a)) 4).mpr (hq.1.2.2 a ha))

/-- The chain from zero through the irreducible principal ideal is strict
because the second equation is proper. The two generators give the reverse bound. -/
theorem pair_height {g q:Jets} (hg:Irreducible g) (hq: ¬ g ∣ q)
    (hp: (Ideal.span {g,q}).IsMinimalPrime P):P.height = 2:=by
  letI:P.IsPrime:=hp.isPrime
  letI: (Join03.principal g).IsPrime:=Join03.principal_prime hg
  have hcount: ({g,q}:Set Jets).ncard ≤ 2:=
    (Set.ncard_insert_le _ _).trans (by simp)
  have hupper:P.height ≤ 2:=
    (Ideal.height_le_ncard_of_mem_minimalPrimes_span (by simp) hp).trans (by exact_mod_cast hcount)
  have hstrict:Join03.principal g < P:=by
    have hle:Join03.principal g ≤ P:=
      (Ideal.span_singleton_le_iff_mem _).mpr (hp.le (Ideal.subset_span (by simp)))
    refine lt_of_le_of_ne hle ?_
    intro heq
    exact hq (Ideal.mem_span_singleton.mp
      (heq.ge (hp.le (Ideal.subset_span (by simp)):q ∈ P)))
  have hpos: (⊥ :Surface) < Join03.principal g:=by
    apply bot_lt_iff_ne_bot.mpr
    intro heq
    exact hg.ne_zero (Ideal.mem_bot.mp (heq.le (Ideal.mem_span_singleton_self g)))
  have hone:1 ≤ (Join03.principal g).height:=by
    simpa [Ideal.height_bot] using Ideal.height_add_one_le_of_lt_of_isPrime hpos
  exact le_antisymm hupper
    ((add_le_add_left hone 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hstrict))

theorem contraction (P:Surface): (P.map genToGeo).comap genToGeo = P:=by
  refine le_antisymm ?_ Ideal.le_comap_map
  intro x hx
  exact Part25.mem_of_base_mem (I:=P) (x:=x) hx

/-- For the entire extended prime the closed fibre has length exactly one. -/
theorem descended_iff {g q:Jets} (hg:Irreducible g) (hq: ¬ g ∣ q)
    (hp: (Ideal.span {g,q}).IsMinimalPrime P) (hz: (P.map genToGeo).IsPrime) :
    Branch w P ↔ Tested w P:=by
  refine ⟨tested_of_branch,fun ht => branch_of_tested ht hz (contraction P) ?_ ?_⟩
  · rw [← height_comap_genToGeo_eq hz,contraction]
    exact pair_height hg hq hp
  · letI: (P.map genToGeo).IsPrime:=hz
    rw [contraction]
    have hone:K1_13_6.cycleLength (P.map genToGeo) (P.map genToGeo) hz = 1:=
      cycleLength_self (P.map genToGeo)
    rw [hone]
    have hlarge:1 < K1.p:=k1_p_prime.two_le
    exact_mod_cast hlarge

/-- A single cut on the physical messages and the simultaneous block on
the components it contains. The prime list need not have common defining
equations. The weight function is arbitrary, as in Join03.full_blocks. -/
theorem cut_and_block (good:Part21.Good w Γ s) (T:Finset Surface)
    (pairs: ∀ P ∈ T,∃ g q:Jets,Irreducible g ∧ ¬ g ∣ q ∧
      (Ideal.span {g,q}).IsMinimalPrime P ∧ (P.map genToGeo).IsPrime)
    (wt:Surface → ℕ) :
    ∃ Q ∈ cutRows Γ s,Q ≠ 0 ∧ InBox (shape4 (Part21.generic Q)) Part41.bank ∧
      let S:=T.filter fun P => Part21.generic Q ∈ P
      ∃ hb: (∀ P ∈ S,Branch w P),
      ∃ W G:Jets,W ≠ 0 ∧ InBox (shape4 W) Part41.bank ∧
        Part41.OnAll (Join03.data wt hb) 456 W ∧
        G ≠ 0 ∧ InBox (shape4 G) ⟨141,61,18⟩ ∧ ∀ P ∈ S,G ∈ P:=by
  obtain ⟨Q,hQ,hn,test⟩:=common_cut good T
  let S:=T.filter fun P => Part21.generic Q ∈ P
  have hb: ∀ P ∈ S,Branch w P:=by
    intro P hp
    obtain ⟨hT,hm⟩:=Finset.mem_filter.mp hp
    obtain ⟨g,q,hg,hq,hmin,hz⟩:=pairs P hT
    exact (descended_iff hg hq hmin hz).mpr (test P hT hm)
  exact ⟨Q,hQ,hn,cut_box hQ,hb,Join03.full_blocks wt hb⟩

end
end Koala6979.Crit10
