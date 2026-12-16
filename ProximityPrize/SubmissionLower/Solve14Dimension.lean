import ProximityPrize.SubmissionLower.Solve14Middle
/-!
# Strict inclusion at the intermediate cuts

The coordinate test for singleton fibres needs a prime strictly
smaller than the mark. For an individual component of the first cut,
move a proposed equation modulo that prime to miss all the other
components. The parameter criterion then rules out an isolated mark.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Solve14
noncomputable section
open Finset
open scoped Classical
open P1 (K)
open K1_13 (Row)
open K1_13_6 (GenericField)
open Part23 (RegularMod)
variable {s:Scalar} {Δ:Labels} {F:Row 4} {u:Solve14.SectionData}
  {b j:ℕ} {hb:2 ≤ b} {hj:3 ≤ j} {x y z:Five}
  {J P Q:Ideal Five} {a:K}

theorem below_mark (ha:a ∈ Δ) (hp:P.IsPrime) (hle:J ≤ P) (sub:P ≤ point s a) :
    atMarks Δ (pts s) J ≤ P:=by
  let M:=rational (pts s a)
  letI:M.IsPrime:=rational_prime _
  intro y hy
  obtain ⟨d,hd,he⟩:= (IsLocalization.algebraMap_mem_map_algebraMap_iff M.primeCompl
    (Localization.AtPrime M) J y).mp ((mem_atMarks Δ (pts s)).mp hy a ha)
  exact (hp.mem_or_mem (hle he)).resolve_left (fun h => hd (sub h))

theorem not_regular (h:J.IsMinimalPrime P) (hx:x ∈ P): ¬ RegularMod J x:=by
  intro hr
  have hd:IsSMulRegular (Five ⧸ J) x:=
    (isSMulRegular_quotient_iff_mem_of_smul_mem J x).mpr hr
  have hn:x ∉ P:=by
    apply hd.notMem_of_mem_minimalPrimes
    rw [Ideal.annihilator_quotient]
    exact h
  exact hn hx

theorem four_not_isolated (s:Scalar) (a:K) (F:Row 4) (x y:Five) :
    ¬ (pairCut F x y).IsMinimalPrime (point s a):=by
  intro hm
  let xs:= [lifted F,derived F,x] ++ [y]
  have eq:Ideal.ofList xs = pairCut F x y:=by
    rw [show xs = [lifted F,derived F,x] ++ [y] from rfl,
      Ideal.ofList_append,list3,Ideal.ofList_singleton] <;> rfl
  have hM: (atMarks {a} (pts s) (Ideal.ofList xs)).IsMinimalPrime (point s a):=by
    rw [eq]
    refine ⟨⟨hm.isPrime,atMarks_le _ _ (mem_singleton_self a) hm.le⟩,?_⟩
    exact fun Q hQ h => hm.2 ⟨hQ.1,(le_atMarks _ _ _).trans hQ.2⟩ h
  apply not_regular hM (point s a).zero_mem
  apply regular_atMarks {a} (pts s) xs [] 0 rfl
  intro a' ha'
  obtain rfl:=mem_singleton.mp ha'
  have zeroSpan:Ideal.span {(0:Five)} = ⊥ :=
    bot_unique ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.zero_mem _))
  rw [List.append_nil,Ideal.ofList_append,Ideal.ofList_singleton,eq,zeroSpan,
    sup_bot_eq]
  exact hm

theorem restricted_lt (h: (restricted s Δ F x z).IsMinimalPrime P)
    (ha:a ∈ Δ) (sub:P ≤ point s a):P < point s a:=by
  refine lt_of_le_not_ge sub fun he => four_not_isolated s a F x z ?_
  refine ⟨⟨point_prime s a,(le_atMarks _ _ _).trans (h.le.trans sub)⟩,?_⟩
  intro Q hQ hle
  exact he.trans (h.2 ⟨hQ.1,below_mark ha hQ.1 hQ.2 hle⟩ (hle.trans he))

theorem face_minimal_raw (hp: (face F x).IsMinimalPrime P)
    (hd:openCoord F ∉ P): (raw F x).IsMinimalPrime P:=by
  refine ⟨⟨hp.isPrime,(raw_le F x).trans hp.le⟩,?_⟩
  exact fun Q hQ le => hp.2 ⟨hQ.1,face_le hQ.1 (fun e => hd (le e)) hQ.2⟩ le

theorem face_lt (hp: (face F x).IsMinimalPrime P) (hd:openCoord F ∉ point s a)
    (sub:P ≤ point s a):P < point s a:=by
  have hm:=face_minimal_raw hp (fun e => hd (sub e))
  refine lt_of_le_not_ge sub fun he => four_not_isolated s a F x 0 ?_
  refine ⟨⟨point_prime s a,sup_le (hm.le.trans sub)
    ((Ideal.span_singleton_le_iff_mem _).mpr (point s a).zero_mem)⟩,?_⟩
  exact fun Q hQ le => he.trans (hm.2 ⟨hQ.1,le_sup_left.trans hQ.2⟩ (le.trans he))

private theorem move_equation (hp: (face F x).IsMinimalPrime P) (hy:y ∉ P)
    (sub:P ≤ point s a) (hit:y ∈ point s a) :
    ∃ t:Five,CutsFaces s {a} F x t ∧ t ∈ point s a ∧
      ∀ Q:Ideal Five,P ≤ Q → t ∈ Q → y ∈ Q:=by
  let U:=P.restrictScalars GenericField
  let L:=U ⊔ Submodule.span GenericField ({y}:Set Five)
  have ex (Q:Ideal Five) (hQ: (face F x).IsMinimalPrime Q)
      (_: ∃ i ∈ ({a}:Labels),Q ≤ point s i): ∃ t ∈ L,t ∉ Q:=by
    by_cases h:P ≤ Q
    · have hQP:=hQ.2 ⟨hp.isPrime,hp.le⟩ h
      exact ⟨y,Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton y)),
        fun he => hy (hQP he)⟩
    obtain ⟨p,hp',he⟩:=Set.not_subset.mp (show ¬ (P:Set Five) ⊆ (Q:Set Five) from h)
    exact ⟨p,Submodule.mem_sup_left hp',he⟩
  obtain ⟨t,ht,avoid⟩:=choose_test L (face F x)
    (fun Q => ∃ i ∈ ({a}:Labels),Q ≤ point s i) ex
  have hnot:=avoid P hp ⟨a,mem_singleton_self _,sub⟩
  obtain ⟨p,hp',v,hv,rfl⟩:=Submodule.mem_sup.mp ht
  obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hv
  have hn:c ≠ 0:=by
    intro e
    rw [e,zero_smul,add_zero] at hnot
    exact hnot hp'
  refine ⟨_,avoid,(point s a).add_mem (sub hp')
    (((point s a).restrictScalars GenericField).smul_mem c hit),?_⟩
  intro Q hQ he
  have hmem:c • y ∈ Q:= (Q.add_mem_iff_right (hQ hp')).mp he
  change y ∈ Q.restrictScalars GenericField
  simpa only [inv_smul_smul₀ hn] using
    (Q.restrictScalars GenericField).smul_mem c⁻¹ hmem

theorem curve_lt (geo:GraphBase F) (hx:x ∉ graph F)
    (hp: (face F x).IsMinimalPrime P) (hd:openCoord F ∉ point s a)
    (hy:y ∉ P) (hQ: (P ⊔ Ideal.span {y}).IsMinimalPrime Q)
    (sub:Q ≤ point s a):Q < point s a:=by
  refine lt_of_le_not_ge sub ?_
  intro he
  have hP:P ≤ point s a:=le_sup_left.trans (hQ.le.trans sub)
  have hy' :y ∈ point s a:=sub (hQ.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)))
  obtain ⟨t,ht,hit,back⟩:=move_equation hp hy hP hy'
  have ex (R:Ideal Five) (hR: (pairCut F x t).IsMinimalPrime R)
      (lt:R < point s a): ∃ v ∈ P.restrictScalars GenericField,v ∉ R:=by
    have hn: ¬ P ≤ R:=by
      intro h
      have hyR:=back R h (hR.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
      exact lt.not_ge (he.trans (hQ.2 ⟨hR.isPrime,
        sup_le h ((Ideal.span_singleton_le_iff_mem _).mpr hyR)⟩ (lt.le.trans he)))
    exact Set.not_subset.mp (show ¬ (P:Set Five) ⊆ (R:Set Five) from hn)
  obtain ⟨v,hv,hv'⟩:=choose_test (P.restrictScalars GenericField)
    (pairCut F x t) (fun R => R < point s a) ex
  have hm:=face_minimal_raw hp (fun e => hd (hP e))
  have h₀: (atMarks {a} (pts s) (raw F x)).IsMinimalPrime P:=by
    refine ⟨⟨hp.isPrime,below_mark (mem_singleton_self _) hp.isPrime hm.le hP⟩,?_⟩
    exact fun R hR h => hm.2 ⟨hR.1,(le_atMarks _ _ _).trans hR.2⟩ h
  apply not_regular h₀ (show v ∈ P from hv)
  unfold raw
  rw [← list3]
  apply regular_atMarks {a} (pts s) [lifted F,derived F,x] [t] v rfl
  intro i hi
  have hia:=mem_singleton.mp hi
  subst i
  rw [list5,show inter (lifted F) (derived F) x v t = pairCut F x t ⊔ Ideal.span {v}
    from sup_right_comm _ _ _]
  refine ⟨⟨point_prime s a,sup_le (sup_le (hm.le.trans hP)
    ((Ideal.span_singleton_le_iff_mem _).mpr hit))
    ((Ideal.span_singleton_le_iff_mem _).mpr (hP hv))⟩,?_⟩
  intro T hT le
  by_contra hne
  have hlt:=lt_of_le_not_ge le hne
  letI:=hT.1
  obtain ⟨R,hR,hRT⟩:=Ideal.exists_minimalPrimes_le
    (le_sup_left.trans hT.2:pairCut F x t ≤ T)
  have hRM:=lt_of_le_of_lt hRT hlt
  have lt:R < T:=lt_of_le_not_ge hRT (fun e => hv' R hR hRM
    (e (hT.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self v)))))
  exact ends_at_mark hR.isPrime hT.1
    (pair_grow geo hx ht (mem_singleton_self _) hd hR.isPrime hR.le hRM.le) lt hlt

theorem proper_coordinate (lt:P < point s a) :
    ∃ i:Fin 5,(MvPolynomial.X i - MvPolynomial.C (pts s a i):Five) ∉ P:=by
  by_contra! h
  let π:=Ideal.Quotient.mk P
  have he: (π.comp MvPolynomial.C).comp (MvPolynomial.eval (pts s a)) = π:=by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      have e:=Ideal.Quotient.eq_zero_iff_mem.mpr (h i)
      rw [map_sub,sub_eq_zero] at e
      simpa [π] using e.symm
  apply lt.not_ge
  intro y hy
  have hz:MvPolynomial.eval (pts s a) y = 0:=RingHom.mem_ker.mp hy
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    ((RingHom.congr_fun he y).symm.trans (by rw [RingHom.comp_apply,hz,map_zero]))

end
end Koala6979.Solve14
