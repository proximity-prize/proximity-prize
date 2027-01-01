import ProximityPrize.SubmissionLower.LegacyPart139
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
section
section
namespace K1_13_5
noncomputable section
open K1 K1_13 Polynomial
open scoped BigOperators
def RegularAt{r:ℕ}(top:Fin r)(f:Row r)(S:(Polynomial Geom)):Prop:=
 atJet f S=0∧atJet (MvPolynomial.pderiv top f) S≠0
end
end K1_13_5
end
section
namespace K1_13_5_3
noncomputable section
open K1 K1_13 K1_13_5 Polynomial PolynomialDifferential
open scoped BigOperators nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
abbrev CenterField:=FractionRing (Polynomial Geom)
abbrev toCenter:(Polynomial Geom) →+* CenterField:=algebraMap (Polynomial Geom) CenterField
abbrev constants:Geom →+* CenterField:=toCenter.comp Polynomial.C
abbrev center:CenterField:=toCenter Polynomial.X
def flatten(f:Row 2):DifferentialPolynomial Geom 1:=
 (MvPolynomial.optionEquivRight Geom (Fin 2)).symm f
def chart(f:Row 2):DifferentialPolynomial CenterField 1:=
 MvPolynomial.map constants (flatten f)
def plane(f:Row 2):MvPolynomial (Fin 2) CenterField:=MvPolynomial.map toCenter f
def marked(S:(Polynomial Geom)):Fin 2→ CenterField:=
 polynomialJet center (S.map constants)
theorem toCenter_inj:Function.Injective toCenter:=IsFractionRing.injective _ _
theorem eval_at_center(S:(Polynomial Geom)):(S.map constants).eval center=toCenter S:=by
 rw[Polynomial.eval_map]
 change eval₂RingHom constants center S=toCenter S
 congr 1
 apply Polynomial.ringHom_ext
 · intro a
   simp[constants]
 · simp[center]
theorem marked_apply(S:(Polynomial Geom))(i:Fin 2):
  marked S i=toCenter (jet S i):=by
 change (hasseDeriv i.val (S.map constants)).eval center=_
 rw[Polynomial.hasseDeriv_map,eval_at_center]
 rfl
theorem marked_injective:Function.Injective marked:=by
 intro S T heq
 have h:=congrFun heq (0:Fin 2)
 simpa only[marked_apply,jet,Fin.val_zero,Polynomial.hasseDeriv_zero',
  toCenter_inj.eq_iff] using h
theorem aeval_plane(f:Row 2)(S:(Polynomial Geom)):
  MvPolynomial.aeval (marked S) (plane f)=toCenter (atJet f S):=by
 have hm:marked S=toCenter ∘ jet S:=funext (marked_apply S)
 rw[plane,MvPolynomial.aeval_eq_eval,hm,atJet, ←MvPolynomial.map_eval]
theorem plane_ne_zero{f:Row 2}(hf:f≠0):plane f≠0:=
 fun h=>hf ((MvPolynomial.map_injective _ toCenter_inj) (h.trans (map_zero _).symm))
theorem plane_prime{f:Row 2}(hf:Irreducible f)(hp:0<f.degreeOf 1):
  (Ideal.span {plane f}).IsPrime:=by
 let M:=((Polynomial Geom)⁰).map (MvPolynomial.C (σ:=Fin 2))
 have hI:(Ideal.span {f}).IsPrime:=
  (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
 have hdis:Disjoint (M:Set (Row 2)) (Ideal.span {f}:Ideal (Row 2)):=by
  rw[Set.disjoint_left]
  rintro _ ⟨a,ha,rfl⟩ hd
  obtain⟨q,hq⟩:=Ideal.mem_span_singleton.mp hd
  have ha':a≠0:=nonZeroDivisors.ne_zero ha
  have hq':q≠0:=by
   intro h
   exact ha' (by simpa[h] using hq)
  have hh:=congrArg (MvPolynomial.degreeOf (1:Fin 2)) hq
  rw[MvPolynomial.degreeOf_C,MvPolynomial.degreeOf_mul_eq hf.ne_zero hq'] at hh
  omega
 have h:=IsLocalization.isPrime_of_isPrime_disjoint M
  (MvPolynomial (Fin 2) CenterField) (Ideal.span {f}) hI hdis
 simpa only[plane,MvPolynomial.algebraMap_def,Ideal.map_span,Set.image_singleton] using h
theorem chart_degree(f:Row 2):jetTotalDegree (chart f)≤f.totalDegree:=by
 apply(jetTotalDegree_map_le constants _).trans
 have hw:(jetDegreeWeight:Option (Fin 2)→ℕ) =
   fun v=>v.elim 0 (fun _=>1):=by
  funext v
  cases v<;>rfl
 rw[jetTotalDegree,hw, ←MvPolynomial.totalDegree_optionEquivRight]
 simp only[flatten,AlgEquiv.apply_symm_apply,le_refl]
theorem chart_top(f:Row 2):(chart f).degreeOf (some 1)≤f.degreeOf 1:=by
 have h:(flatten f).degreeOf (some 1)=f.degreeOf 1:=by
  rw[←MvPolynomial.degreeOf_optionEquivRight]
  simp only[flatten,AlgEquiv.apply_symm_apply]
 rw[←h,MvPolynomial.degreeOf_def,MvPolynomial.degreeOf_def]
 exact Multiset.count_le_of_le _ MvPolynomial.degrees_map_le
end
end K1_13_5_3
end
section
namespace K1_14_2_5
noncomputable section
open K1_13 K1_13_5 MvPolynomial UniqueFactorizationMonoid
open scoped BigOperators Polynomial
def firstView(R:Type*)[CommSemiring R]:
  MvPolynomial (Fin 2) R ≃ₐ[R] (Polynomial (MvPolynomial (Fin 1) R)):=
 (renameEquiv R finSuccEquivLast).trans (optionEquivLeft R (Fin 1))
private abbrev valueView:Row 1 ≃ₐ[(Polynomial Geom)] (Polynomial (Polynomial Geom)):=
 uniqueAlgEquiv (Polynomial Geom) (Fin 1)
private theorem firstView_degree(f:Row 2):(firstView (Polynomial Geom) f).natDegree=f.degreeOf 1:=by
 change (optionEquivLeft _ _ (rename finSuccEquivLast f)).natDegree=f.degreeOf 1
 rw[natDegree_optionEquivLeft]
 exact degreeOf_rename_of_injective finSuccEquivLast.injective (Fin.last 1)
private theorem firstView_pderiv(f:Row 2):
  firstView (Polynomial Geom) (pderiv 1 f)=(firstView (Polynomial Geom) f).derivative:=by
 change optionEquivLeft _ _ (rename finSuccEquivLast (pderiv 1 f)) =
  (optionEquivLeft _ _ (rename finSuccEquivLast f)).derivative
 rw[←pderiv_rename finSuccEquivLast.injective,
  show finSuccEquivLast (1:Fin 2)=none from finSuccEquivLast_last,
  optionEquivLeft_pderiv_none]
private theorem valueView_eval(g:Row 1)(S:(Polynomial Geom)):
  (valueView g).eval S=MvPolynomial.eval (jet S) g:=by
 have h:=eval₂_uniqueAlgEquiv (f:=g) (φ:=RingHom.id (Polynomial Geom)) (a:=jet S)
 have hzero:jet S (default:Fin 1)=S:=by
  change Polynomial.hasseDeriv 0 S=S
  simp
 simpa only[Polynomial.eval₂_id,MvPolynomial.eval₂_id,hzero] using h
private theorem firstView_eval(f:Row 2)(S:(Polynomial Geom)):
  ((firstView (Polynomial Geom) f).map (MvPolynomial.eval (jet S))).eval (jet S (1:Fin 2)) =
   atJet f S:=by
 rw[firstView,AlgEquiv.trans_apply,renameEquiv_apply, ←optionEquivLeft_elim_eval,
  eval_rename,atJet]
 apply congrArg (fun x:Fin 2→(Polynomial Geom)=>MvPolynomial.eval x f)
 funext i
 fin_cases i<;>rfl
private theorem valueView_degree_le(g:Row 1):(valueView g).natDegree≤g.totalDegree:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro k hk
 rw[valueView,coeff_uniqueAlgEquiv]
 by_contra hn
 have h:=le_totalDegree (mem_support_iff.mpr hn)
 change (Finsupp.single (default:Fin 1) k).degree≤g.totalDegree at h
 rw[Finsupp.degree_single] at h
 exact(not_le_of_gt hk) h
private theorem firstView_coeff_bound(f:Row 2)(k:ℕ)(hk:k≤f.totalDegree):
  k+(valueView ((firstView (Polynomial Geom) f).coeff k)).natDegree≤f.totalDegree:=by
 change k+(valueView ((optionEquivLeft _ _ (rename finSuccEquivLast f)).coeff k)).natDegree≤_
 have hdeg:(rename finSuccEquivLast f).totalDegree=f.totalDegree:=
  totalDegree_renameEquiv finSuccEquivLast f
 have hh:=totalDegree_coeff_optionEquivLeft_add_le (Polynomial Geom) (Fin 1)
  (rename finSuccEquivLast f) k
  (by rw[hdeg];exact hk)
 rw[hdeg] at hh
 exact(Nat.add_le_add_left (valueView_degree_le _) _).trans (by simpa[add_comm] using hh)
private def eliminant(f:Row 2):(Polynomial (Polynomial Geom)):=
 let A:=firstView (Polynomial Geom) f
 if 0<A.natDegree then
  valueView (A.resultant A.derivative A.natDegree (A.natDegree-1))
 else valueView (A.coeff 0)
set_option maxHeartbeats 600000 in
private theorem eliminant_spec(f:Row 2)(hf:Irreducible f){B:ℕ}(hB:2≤B)
  (hchar:B<K1.p)(hb:f.totalDegree≤B):
  eliminant f≠0∧(eliminant f).natDegree≤f.totalDegree*(B-1) ∧
   ∀S:(Polynomial Geom),atJet f S=0→(eliminant f).eval S=0 ∨
    (0<f.degreeOf 1∧RegularAt 1 f S):=by
 let A:=firstView (Polynomial Geom) f
 let c:=A.natDegree
 let b:=f.totalDegree
 have hcb:c≤b:=by
  change (firstView (Polynomial Geom) f).natDegree≤f.totalDegree
  exact(firstView_degree f).le.trans (f.degreeOf_le_totalDegree 1)
 have hAb:A≠0:=(map_ne_zero_iff _ (firstView (Polynomial Geom)).injective).mpr hf.ne_zero
 by_cases hc:0<c
 · let R:=A.resultant A.derivative c (c-1)
   have hform:eliminant f=valueView R:=ite_eq_left hc
   have hcast:(c:Row 1)≠0:=by
    have:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
    have:CharP (Polynomial Geom) K1.p:=
     charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
    have:CharP (Row 1) K1.p:=
     charP_of_injective_ringHom (MvPolynomial.C_injective (σ:=Fin 1) (R:=(Polynomial Geom))) K1.p
    intro h
    have hp:K1.p∣c:=(CharP.cast_eq_zero_iff (Row 1) K1.p c).mp h
    exact(not_le_of_gt (hcb.trans_lt (hb.trans_lt hchar)))
     (Nat.le_of_dvd hc hp)
   have hder:A.derivative≠0:=by
    intro h
    have hz:=congrArg (fun P:(Polynomial (Row 1))=>P.coeff (c-1)) h
    rw[Polynomial.coeff_derivative,Nat.sub_add_cancel hc,Polynomial.coeff_zero] at hz
    have hnat:(((c-1:ℕ):Row 1)+1)=(c:Row 1):=calc
     _=((c-1+1:ℕ):Row 1):=by rw[Nat.cast_add,Nat.cast_one]
     _=_:=congrArg (fun k:ℕ=>(k:Row 1)) (Nat.sub_add_cancel hc)
    rw[hnat] at hz
    change A.leadingCoeff*(c:Row 1)=0 at hz
    exact(mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hAb) hcast) hz
   have hR:R≠0:=
    Polynomial.resultant_derivative_ne_zero_of_irreducible A (hf.map (firstView (Polynomial Geom))) hder
   have hdeg:(valueView R).natDegree+c^2≤(2*c-1)*b:=by
    let B:=A.map valueView.toRingHom
    have h:=Polynomial.natDegree_resultant_derivative_padded_add_sq_le B c b (by
     intro k hk
     rw[Polynomial.coeff_map]
     exact firstView_coeff_bound f k (hk.trans hcb))
    dsimp only[B] at h
    rw[Polynomial.derivative_map,Polynomial.resultant_map_map] at h
    exact h
   have hbudget:(valueView R).natDegree≤b*(b-1):=by
    have hbpos:1≤b:=hc.trans_le hcb
    have hcpos:1≤2*c:=by omega
    zify [hbpos,hcpos] at hdeg ⊢
    nlinarith [sq_nonneg ((b:ℤ)-(c:ℤ))]
   refine⟨by rw[hform];exact(map_ne_zero_iff _ valueView.injective).mpr hR, ?_, ?_⟩
   · rw[hform]
     exact hbudget.trans (Nat.mul_le_mul_left b (Nat.sub_le_sub_right hb 1))
   · intro S hS
     by_cases hS':atJet (pderiv 1 f) S=0
     · left
       rw[hform,valueView_eval]
       exact Polynomial.map_resultant_eq_zero_of_common_root (MvPolynomial.eval (jet S))
        A A.derivative le_rfl (Polynomial.natDegree_derivative_le A) (Or.inl hc.ne')
        (jet S (1:Fin 2)) ((firstView_eval f S).trans hS) (by
         rw[show A.derivative=firstView (Polynomial Geom) (pderiv 1 f) from (firstView_pderiv f).symm]
         exact(firstView_eval _ S).trans hS')
     · exact Or.inr ⟨(firstView_degree f) ▸ hc,hS,hS'⟩
 · have hform:eliminant f=valueView (A.coeff 0):=ite_eq_right hc
   have hAc:A=Polynomial.C (A.coeff 0):=
    Polynomial.eq_C_of_natDegree_le_zero (Nat.eq_zero_of_not_pos hc).le
   have hA0:A.coeff 0≠0:=fun h=>hAb (by simpa[h] using hAc)
   refine⟨by rw[hform];exact(map_ne_zero_iff _ valueView.injective).mpr hA0, ?_, ?_⟩
   · rw[hform]
     have h:=firstView_coeff_bound f 0 (Nat.zero_le _)
     exact(by simpa using h:(valueView (A.coeff 0)).natDegree≤b).trans
      (by simpa using Nat.mul_le_mul_left b (by omega:1≤B-1))
   · intro S hS
     left
     have h:=(firstView_eval f S).trans hS
     change (A.map _).eval _=0 at h
     conv at h=>lhs;rw[hAc]
     rw[hform,valueView_eval]
     simpa only[Polynomial.map_C,Polynomial.eval_C] using h
theorem factor_cover(q:Row 2){B J:ℕ}(hq:q≠0)(hB:2≤B)
  (hchar:B<K1.p)(hb:q.totalDegree≤B)(hj:q.degreeOf 1≤J):
  ∃(A:Finset (Row 2)) (u:(Polynomial (Polynomial Geom))),
   (∀g∈A,Irreducible g∧0<g.degreeOf 1) ∧
   (∑g∈A,g.totalDegree)≤B∧(∑g∈A,g.degreeOf 1)≤J ∧
   u≠0∧u.natDegree≤B*(B-1) ∧
   ∀S:(Polynomial Geom),atJet q S=0→u.eval S=0∨ ∃g∈A,RegularAt 1 g S:=by
 classical
 let _:StrongNormalizationMonoid (Row 2):=
  UniqueFactorizationMonoid.strongNormalizationMonoid
 let M:=normalizedFactors q
 let A:=M.toFinset
 let T:=A.filter fun g=>0<g.degreeOf 1
 have hA:∀g∈A,Irreducible g:=fun g hg=>
  irreducible_of_normalized_factor g (Multiset.mem_toFinset.mp hg)
 have hdiv:(∏g∈A,g)∣q:=
  (Multiset.toFinset_prod_dvd_prod M).trans (prod_normalizedFactors hq).dvd
 have hcap:(∑g∈A,g.totalDegree)≤B:=by
  have h:=sum_weightedTotalDegree_le_of_prod_dvd (1:Fin 2→ℕ) A id hq hdiv
  simp only[id_eq,weightedTotalDegree_one] at h
  exact h.trans hb
 have hT:∀g∈T,Irreducible g∧0<g.degreeOf 1:=fun g hg=>
  ⟨hA g (Finset.mem_filter.mp hg).1,(Finset.mem_filter.mp hg).2⟩
 have hJ:(∑g∈T,g.degreeOf 1)≤J:=by
  obtain⟨r,hr⟩:=(Finset.prod_dvd_prod_of_subset T A id
   (Finset.filter_subset _ _)).trans hdiv
  have hprod:=Finset.prod_ne_zero_iff.mpr fun g hg=>(hT g hg).1.ne_zero
  have hr0:r≠0:=fun hh=>hq (by simp[hr,hh])
  simp only[id_eq] at hr
  have hb':=hj
  rw[hr,degreeOf_mul_eq hprod hr0,degreeOf_prod_eq T (fun g=>g)
   (fun g hg=>(hT g hg).1.ne_zero)] at hb'
  exact(Nat.le_add_right _ _).trans hb'
 have hspec (g:Row 2) (hg:g∈A):=
  eliminant_spec g (hA g hg) hB hchar
   ((Finset.single_le_sum (fun x _=>Nat.zero_le x.totalDegree) hg).trans hcap)
 let u:= ∏g∈A,eliminant g
 refine⟨T,u,hT, ?_,hJ,Finset.prod_ne_zero_iff.mpr (fun g hg=>(hspec g hg).1), ?_, ?_⟩
 · exact(Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun g _ _=>Nat.zero_le g.totalDegree)).trans hcap
 · calc
    u.natDegree≤ ∑g∈A,(eliminant g).natDegree:=Polynomial.natDegree_prod_le _ _
    _≤ ∑g∈A,g.totalDegree*(B-1):=Finset.sum_le_sum fun g hg=>(hspec g hg).2.1
    _≤B*(B-1):=by rw[←Finset.sum_mul];exact Nat.mul_le_mul_right _ hcap
 · intro S hS
   have hroot:MvPolynomial.eval (jet S) M.prod=0:=by
    have hd:=map_dvd (MvPolynomial.eval (jet S)) (prod_normalizedFactors hq).symm.dvd
    change atJet q S∣ _ at hd
    rwa[hS,zero_dvd_iff] at hd
   rw[map_multiset_prod,Multiset.prod_eq_zero_iff,Multiset.mem_map] at hroot
   obtain⟨g,hgM,hgS⟩:=hroot
   have hgA:g∈A:=Multiset.mem_toFinset.mpr hgM
   rcases (hspec g hgA).2.2 S hgS with hzero | ⟨hpos,hreg⟩
   · left
     change Polynomial.evalRingHom S u=0
     rw[show u= ∏g∈A,eliminant g from rfl,map_prod]
     exact Finset.prod_eq_zero_iff.mpr ⟨g,hgA,hzero⟩
   · exact Or.inr ⟨g,Finset.mem_filter.mpr ⟨hgA,hpos⟩,hreg⟩
end
end K1_14_2_5
end
section
namespace K1_14_3_6
noncomputable section
open K1 K1_13 K1_14 K1_14_3 Polynomial
open K1_13_5_3
def power(d:ℕ):ℕ:=2*d-3
def totalCap(d b:ℕ):ℕ:=1+power d*(b-1)
def topCap(d b j:ℕ):ℕ:=min (totalCap d b) (power d*(j-1)+d)
end
end K1_14_3_6
end
end
section
section
namespace K1_13_4_3_1
noncomputable section
open K1 K1_13
open scoped Polynomial PowerSeries
@[simp] theorem rescale_const {A:Type*} [CommSemiring A] (a b:A):
  PowerSeries.rescale a (PowerSeries.C b)=PowerSeries.C b:=by
 ext n
 cases n<;>simp
end
end K1_13_4_3_1
end
end
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
section
namespace K1_14_3_7
noncomputable section
open K1_14 K1_14_3 Polynomial
open scoped Polynomial
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 8
private abbrev toSeed:Seeds →+* SeedField:=algebraMap _ _
private abbrev toClosure:SeedField →+* SeedClosure:=algebraMap _ _
private theorem toSeed_injective:Function.Injective toSeed:=
 IsFractionRing.injective Seeds SeedField
private theorem seedGeneric_injective:Function.Injective seedGeneric:=
 toClosure.injective.comp toSeed_injective
private theorem pair_pow_le{S:Type*} [CommRing S](I J:Ideal S)(n j:ℕ):
  (I⊔J)^(n+j)≤I^n⊔J^(j+1):=by
 rw[←Ideal.add_eq_sup,add_pow,Ideal.sum_eq_sup]
 apply Finset.sup_le
 intro i hi
 by_cases hn:n≤ i
 · exact Ideal.mul_le_left.trans
    (Ideal.mul_le_left.trans ((Ideal.pow_le_pow_right hn).trans le_sup_left))
 · refine Ideal.mul_le_left.trans
    (Ideal.mul_le_right.trans ((Ideal.pow_le_pow_right ?_).trans le_sup_right))
   omega
private theorem leading_dvd_of_contact{S:Type*} [CommRing S]
  (a b:S)(G:Polynomial S)(k:ℕ)
  (h:G∈(Ideal.span ({C a,Polynomial.X-C b}:Set (Polynomial S)))^k):
  a^(k-G.natDegree)∣G.leadingCoeff:=by
 let j:=G.natDegree
 change a^(k-j)∣G.coeff j
 by_cases hj:k≤j
 · simp[Nat.sub_eq_zero_of_le hj]
 let B:(Polynomial S):=Polynomial.X-C b
 have hpair:Ideal.span ({C a,B}:Set (Polynomial S)) =
   Ideal.span {C a}⊔Ideal.span {B}:=by
  rw[←Ideal.span_union,Set.singleton_union]
 change G∈Ideal.span ({C a,B}:Set (Polynomial S))^k at h
 rw[hpair] at h
 have hle:=pair_pow_le (Ideal.span ({C a}:Set (Polynomial S))) (Ideal.span {B}) (k-j) j
 rw[Nat.sub_add_cancel (by omega:j≤k)] at hle
 have hsum:G∈Ideal.span ({C (a^(k-j))}:Set (Polynomial S)) ⊔
   Ideal.span {B^(j+1)}:=by
  simpa only[Ideal.span_singleton_pow, ←C_pow] using hle h
 obtain⟨r,hr,s,hs,hrs⟩:=Submodule.mem_sup.mp hsum
 obtain⟨e,he⟩:=Ideal.mem_span_singleton.mp hr
 obtain⟨d,hd⟩:=Ideal.mem_span_singleton.mp hs
 let I:Ideal S:=Ideal.span {a^(k-j)}
 let π:=Ideal.Quotient.mk I
 let φ:=Polynomial.mapRingHom π
 have hπ:π (a^(k-j))=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
 let B':(Polynomial (S ⧸ I)):=Polynomial.X-C (π b)
 have hφC:φ (C (a^(k-j)))=0:=by
  change (C (a^(k-j))).map π=0
  rw[Polynomial.map_C,hπ,C_0]
 have hφB:φ B=B':=by
  change B.map π=B'
  simp only[B,B',Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
 have hmap:φ G=B'^(j+1)*φ d:=by
  rw[←hrs,he,hd,map_add,map_mul,hφC,zero_mul,zero_add,map_mul,map_pow,hφB]
 have hzero:φ G=0:=by
  by_contra hn
  have:Nontrivial (S ⧸ I):=by
   rcases subsingleton_or_nontrivial (S ⧸ I) with hsub | hnon
   · have:=hsub
     exact False.elim (hn (Subsingleton.elim _ _))
   · exact hnon
  have hm:B'.Monic:=monic_X_sub_C _
  have hdeg:(B'^(j+1)).natDegree=j+1:=by
   rw[hm.natDegree_pow,show B'.natDegree=1 from natDegree_X_sub_C _,mul_one]
  have hlt:(φ G).natDegree<(B'^(j+1)).natDegree:=by
   rw[hdeg]
   exact Nat.lt_succ_of_le (natDegree_map_le (p:=G) (f:=π))
  exact(hm.pow _).not_dvd_of_natDegree_lt hn hlt ⟨φ d,hmap⟩
 apply Ideal.mem_span_singleton.mp
 apply Ideal.Quotient.eq_zero_iff_mem.mp
 change π (G.coeff j)=0
 rw[←coeff_map,show G.map π=0 from hzero,coeff_zero]
private theorem fibre_leading_dvd{q:Surface}{y v:SeedClosure}
  (hq:OnSeedFibre q y v){P:Jet}{k:ℕ}(h:OrderAt q P k):
  (Polynomial.X-C y)^(k-P.natDegree)∣P.leadingCoeff.map seedGeneric:=by
 have hi:Function.Injective (Polynomial.mapRingHom seedGeneric):=
  Polynomial.map_injective _ seedGeneric_injective
 have hc:=leading_dvd_of_contact (Polynomial.X-C y) (C v) (fibreRow P) k (h y v hq)
 unfold fibreRow at hc
 rw[natDegree_map_eq_of_injective hi,leadingCoeff_map_of_injective hi] at hc
 exact hc
private theorem minpoly_pow_dvd{y:SeedClosure}(hy:IsSeparable SeedField y)
  {n:ℕ}{g:(Polynomial SeedField)}(h:(Polynomial.X-C y)^n∣g.map toClosure):
  minpoly SeedField y^n∣g:=by
 induction n generalizing g with
 | zero=>simp
 | succ n ih=>
  by_cases hg:g=0
  · simp[hg]
  have hgmap:g.map toClosure≠0:=
   (Polynomial.map_ne_zero_iff toClosure.injective).mpr hg
  have hlin:Polynomial.X-C y∣g.map toClosure:=
   (dvd_pow_self _ (by omega:n+1≠0)).trans h
  have hroot:(g.map toClosure).IsRoot y:=dvd_iff_isRoot.mp hlin
  have hmin:minpoly SeedField y∣g:=by
   apply minpoly.dvd
   simpa only[IsRoot.def,eval_map,aeval_def] using hroot
  obtain⟨g',rfl⟩:=hmin
  have hsep:((minpoly SeedField y).map toClosure).Separable:=
   Polynomial.Separable.map hy
  have hle:=rootMultiplicity_le_one_of_separable hsep y
  rw[Polynomial.map_mul] at hgmap h
  have hmul:=(le_rootMultiplicity_iff (a:=y) hgmap).mpr h
  rw[rootMultiplicity_mul hgmap] at hmul
  have hg'map:g'.map toClosure≠0:=right_ne_zero_of_mul hgmap
  have hrest:(Polynomial.X-C y)^n∣g'.map toClosure:=
   (le_rootMultiplicity_iff (a:=y) hg'map).mp (by omega)
  rw[pow_succ']
  exact mul_dvd_mul_left _ (ih hrest)
@[instance_reducible] private def seedGCD:NormalizedGCDMonoid Seeds:=by
 let:UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (σ:=Fin 2)
 let:=UniqueFactorizationMonoid.strongNormalizationMonoid (α:=Seeds)
 exact UniqueFactorizationMonoid.toNormalizedGCDMonoid Seeds
private theorem primitive_model(g:(Polynomial SeedField))(hg:g≠0):
  ∃f:Equation,f.IsPrimitive∧Associated (f.map toSeed) g:=by
 classical
 let:=seedGCD
 let D:Equation:=IsLocalization.integerNormalization (nonZeroDivisors Seeds) g
 obtain⟨a,ha,hD⟩:=IsLocalization.integerNormalization_spec (nonZeroDivisors Seeds) g
 have hD0:D≠0:=
  (IsFractionRing.integerNormalization_eq_zero_iff (A:=Seeds) (p:=g)).not.mpr hg
 have hcontent:IsUnit (C (toSeed D.content)):=by
  apply isUnit_C.mpr
  exact((map_ne_zero_iff toSeed toSeed_injective).mpr (content_eq_zero_iff.not.mpr hD0)).isUnit
 have ha':IsUnit (C (toSeed a)):=
  isUnit_C.mpr ((map_ne_zero_iff toSeed toSeed_injective).mpr (nonZeroDivisors.ne_zero ha)).isUnit
 have hscale:C (toSeed D.content)*D.primPart.map toSeed=C (toSeed a)*g:=by
  calc
   _=D.map toSeed:=by
    rw[←Polynomial.map_C, ←Polynomial.map_mul, ←D.eq_C_content_mul_primPart]
   _=_:=by
    simpa only[Algebra.smul_def,Polynomial.algebraMap_apply] using hD
 refine⟨D.primPart,D.isPrimitive_primPart, ?_⟩
 have hunit:Associated (C (toSeed a)*g) g:=associated_unit_mul_left _ _ ha'
 rw[←hscale] at hunit
 exact(associated_unit_mul_right _ _ hcontent).trans hunit
private theorem eval_at_fibre_C(f:Equation)(y v:SeedClosure):
  seedFibreEval y v (C f)=aeval y (f.map toSeed):=by
 change (eval₂RingHom (eval₂RingHom seedGeneric y) v) (C f)=_
 rw[coe_eval₂RingHom,eval₂_C,coe_eval₂RingHom,aeval_def,eval₂_map]
 rfl
def ordinateProduct{E:Type*} [Field E][Algebra SeedField E]
  (qs:Finset Surface)(y: ↥qs→E):Polynomial SeedField:=by
 classical
 exact ∏u∈qs.attach.image (fun q=>minpoly SeedField (y q)),u
theorem projected_from_points(qs:Finset Surface)(hqs:qs.Nonempty)
  (y v: ↥qs→ SeedClosure)(hpoint:∀q,OnSeedFibre q.val (y q) (v q))
  (hy:∀q,IsSeparable SeedField (y q)):
  ∃f:Equation,ProjectedProduct qs f ∧
   Associated (f.map (algebraMap Seeds SeedField)) (ordinateProduct qs y):=by
 classical
 let m (q: ↥qs):=minpoly SeedField (y q)
 let factors:Finset ((Polynomial SeedField)):=qs.attach.image m
 have hmem (q: ↥qs):m q∈factors:=
  Finset.mem_image.mpr ⟨q,Finset.mem_attach _ _,rfl⟩
 have hpre {u:(Polynomial SeedField)} (hu:u∈factors):∃q: ↥qs,m q=u:=by
  obtain⟨q,_,hq⟩:=Finset.mem_image.mp hu
  exact⟨q,hq⟩
 have hmonic (u:(Polynomial SeedField)) (hu:u∈factors):u.Monic:=by
  obtain⟨q,rfl⟩:=hpre hu
  exact minpoly.monic (hy q).isIntegral
 have hirr (u:(Polynomial SeedField)) (hu:u∈factors):Irreducible u:=by
  obtain⟨q,rfl⟩:=hpre hu
  exact minpoly.irreducible (hy q).isIntegral
 have hpair (u:(Polynomial SeedField)) (hu:u∈factors) (w:(Polynomial SeedField)) (hw:w∈factors)
   (hne:u≠w):IsCoprime u w:=by
  apply(hirr u hu).coprime_iff_not_dvd.mpr
  intro hd
  exact hne (eq_of_monic_of_associated (hmonic u hu) (hmonic w hw)
   (associated_of_dvd_dvd hd ((hirr u hu).dvd_symm (hirr w hw) hd)))
 let g:(Polynomial SeedField):= ∏u∈factors,u
 have hg:g≠0:=(monic_prod_of_monic _ _ hmonic).ne_zero
 have hsep:g.Separable:=by
  apply separable_prod' hpair
  intro u hu
  obtain⟨q,rfl⟩:=hpre hu
  exact hy q
 have hm_dvd (q: ↥qs):m q∣g:=Finset.dvd_prod_of_mem id (hmem q)
 obtain⟨f,hprim,hassoc⟩:=primitive_model g hg
 have hfmap:f.map toSeed≠0:=
  (Polynomial.map_ne_zero_iff toSeed_injective).mpr hprim.ne_zero
 refine⟨f,⟨?_,hprim,hsep.of_dvd hassoc.dvd, ?_, ?_⟩,hassoc⟩
 · obtain⟨q,hq⟩:=hqs
   have hdeg:=natDegree_le_of_dvd ((hm_dvd ⟨q,hq⟩).trans hassoc.dvd') hfmap
   rw[natDegree_map_eq_of_injective toSeed_injective] at hdeg
   exact(hirr _ (hmem ⟨q,hq⟩)).natDegree_pos.trans_le hdeg
 · intro q hq
   let q': ↥qs:=⟨q,hq⟩
   rw[←hpoint q',RingHom.mem_ker,eval_at_fibre_C]
   exact minpoly.dvd_iff.mp ((hm_dvd q').trans hassoc.dvd')
 · intro P k _ horder
   let n:=k-P.natDegree
   have hdiv:g^n∣P.leadingCoeff.map toSeed:=by
    rw[show g^n= ∏u∈factors,u^n from (Finset.prod_pow factors n id).symm]
    apply Finset.prod_dvd_of_coprime
    · intro u hu w hw hne
      exact(hpair u hu w hw hne).pow
    · intro u hu
      obtain⟨q,rfl⟩:=hpre hu
      have hc:=fibre_leading_dvd (hpoint q) (horder q q.property)
      rw[show seedGeneric=toClosure.comp toSeed from rfl, ←Polynomial.map_map] at hc
      exact minpoly_pow_dvd (hy q) hc
   let:=seedGCD
   have hpow (e:ℕ):(f^e).IsPrimitive:=by
    induction e with
    | zero=>simpa only[pow_zero] using (isPrimitive_one:(1:Equation).IsPrimitive)
    | succ e ih=>rw[pow_succ];exact ih.mul hprim
   apply(hpow n).dvd_of_fraction_map_dvd_fraction_map (K:=SeedField)
   rw[Polynomial.map_pow]
   exact hassoc.pow_pow.dvd.trans hdiv
theorem proof:K1_14_3.c7:=by
 classical
 intro qs hqs hparents
 choose y v hpoint hy _hv using fun q: ↥qs=>(hparents q q.property).seed_side
 obtain⟨f,product,_⟩:=projected_from_points qs hqs y v hpoint hy
 exact⟨f,product⟩
end
end K1_14_3_7
end
section
set_option autoImplicit false
section
namespace K1_13_6_3_6
noncomputable section
open K1_13_6
open scoped BigOperators
section Quotients
variable{R:Type} [CommRing R]
def quotientMul(I:Ideal R)(g:R):
  (R ⧸ I.colon {g}) →ₗ[R] (R ⧸ I):=
 (I.colon {g}).liftQ (LinearMap.toSpanSingleton R (R ⧸ I) (Ideal.Quotient.mk I g))
  fun a ha=>by
   rw[LinearMap.mem_ker,LinearMap.toSpanSingleton_apply]
   change Ideal.Quotient.mk I a*Ideal.Quotient.mk I g=0
   rw[←map_mul]
   exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_colon_singleton.mp ha)
@[simp]
theorem quotientMul_mk(I:Ideal R)(g a:R):
  quotientMul I g (Ideal.Quotient.mk (I.colon {g}) a)=Ideal.Quotient.mk I (a*g):=by
 change quotientMul I g (Submodule.Quotient.mk a)=_
 rw[quotientMul,Submodule.liftQ_apply,LinearMap.toSpanSingleton_apply]
 exact(map_mul (Ideal.Quotient.mk I) a g).symm
theorem quotientMul_injective(I:Ideal R)(g:R):Function.Injective (quotientMul I g):=by
 rw[←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
 intro a ha
 obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective a
 rw[quotientMul_mk,Ideal.Quotient.eq_zero_iff_mem] at ha
 exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_colon_singleton.mpr ha)
end Quotients
end
end K1_13_6_3_6
end
section
namespace K1_13_6_3_4
noncomputable section
open MvPolynomial
def boundaryIdeal{k σ:Type*} [Field k](I:Ideal (MvPolynomial σ k)):
  Ideal (MvPolynomial σ k):=
 Ideal.span {q | ∃(p:MvPolynomial σ k) (n:ℕ),
  p∈I∧p.totalDegree≤n∧q=homogeneousComponent n p}
def boundaryChart{k σ:Type*} [Field k](I:Ideal (MvPolynomial σ k))(i:σ):
  Ideal (MvPolynomial σ k):=
 boundaryIdeal I⊔Ideal.span {MvPolynomial.X i-1}
def ValueReduction{k σ:Type*} [Field k](I:Ideal (MvPolynomial σ k))
  (ℓ:MvPolynomial σ k):Prop:=
 ∃N:ℕ, ∀n≥N, ∀z∈quotientDegreeLE I (n+1),
  ∃a∈quotientDegreeLE I n, ∃b∈quotientDegreeLE I n,
   z=a+Ideal.Quotient.mk I ℓ*b
end
end K1_13_6_3_4
end
namespace K1_13_5_4_4_2
noncomputable section
open MvPolynomial K1_13_6_3_4
section
open scoped MonomialOrder
variable{k σ:Type*} [Field k]
theorem component_mul_homogeneous{p q:MvPolynomial σ k}{d:ℕ}
  (hq:q.IsHomogeneous d)(n:ℕ):
  homogeneousComponent n (p*q) =
   if d≤n then homogeneousComponent (n-d) p*q else 0:=by
 classical
 conv_lhs=>rw[←sum_homogeneousComponent p,Finset.sum_mul,map_sum]
 simp only[homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous _ _).mul hq)]
 by_cases hd:d≤n
 · rw[ite_eq_left hd]
   by_cases hr:n-d∈Finset.range (p.totalDegree+1)
   · rw[Finset.sum_eq_single_of_mem (n-d) hr]
     · simp[Nat.sub_add_cancel hd]
     · intro b _ hb
       rw[ite_eq_right (by omega)]
   · have hlt:p.totalDegree<n-d:=by
      rw[Finset.mem_range] at hr
      omega
     rw[homogeneousComponent_eq_zero _ _ hlt,zero_mul]
     exact Finset.sum_eq_zero fun b hb=>ite_eq_right (by
      have:=Finset.mem_range.mp hb
      omega)
 · rw[ite_eq_right hd]
   exact Finset.sum_eq_zero fun b _=>ite_eq_right (by omega)
theorem lift_boundary_component(I:Ideal (MvPolynomial σ k)){q:MvPolynomial σ k}
  (hq:q∈boundaryIdeal I)(n:ℕ):
  ∃p∈I,p.totalDegree≤n∧homogeneousComponent n p=homogeneousComponent n q:=by
 revert n
 induction hq using Submodule.span_induction with
 | mem q hq=>
  obtain⟨p,d,hp,hd,rfl⟩:=hq
  intro n
  by_cases h:n=d
  · subst n
    exact⟨p,hp,hd,(homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous d p)).symm⟩
  · exact⟨0,I.zero_mem,by simp,by
     rw[homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous d p),ite_eq_right h,map_zero]⟩
 | zero=>exact fun _=>⟨0,I.zero_mem,by simp,rfl⟩
 | add q r _ _ hq hr=>
  intro n
  obtain⟨p,hp,hn,he⟩:=hq n
  obtain⟨s,hs,hm,hf⟩:=hr n
  exact⟨p+s,I.add_mem hp hs,(totalDegree_add _ _).trans (max_le hn hm),by
   rw[map_add,map_add,he,hf]⟩
 | smul a q _ hq=>
  intro n
  change ∃p∈I,p.totalDegree≤n∧homogeneousComponent n p=homogeneousComponent n (a*q)
  induction a using MvPolynomial.induction_on' with
  | monomial e c=>
   rw[mul_comm,component_mul_homogeneous (isHomogeneous_monomial c rfl)]
   split_ifs with h
   · obtain⟨p,hp,hn,he⟩:=hq (n-e.degree)
     refine⟨p*monomial e c,I.mul_mem_right _ hp,
      (totalDegree_mul _ _).trans ?_, ?_⟩
     · have hmono:=(isHomogeneous_monomial c (rfl:e.degree=e.degree)).totalDegree_le
       omega
     · rw[component_mul_homogeneous (isHomogeneous_monomial c rfl),ite_eq_left h,he]
   · exact⟨0,I.zero_mem,by simp,map_zero _⟩
  | add a b ha hb=>
   obtain⟨p,hp,hn,he⟩:=ha
   obtain⟨s,hs,hm,hf⟩:=hb
   exact⟨p+s,I.add_mem hp hs,(totalDegree_add _ _).trans (max_le hn hm),by
    rw[add_mul,map_add,map_add,he,hf]⟩
theorem boundary_component_mem(I:Ideal (MvPolynomial σ k)){q:MvPolynomial σ k}
  (hq:q∈boundaryIdeal I)(n:ℕ):homogeneousComponent n q∈boundaryIdeal I:=by
 obtain⟨p,hp,hd,he⟩:=lift_boundary_component I hq n
 exact Ideal.subset_span ⟨p,n,hp,hd,he.symm⟩
private theorem leading_component[LinearOrder σ][WellFoundedGT σ]
  {p:MvPolynomial σ k}(hp:p≠0):
  (homogeneousComponent p.totalDegree p)≠0 ∧
   MonomialOrder.degLex.degree (homogeneousComponent p.totalDegree p) =
    MonomialOrder.degLex.degree p:=by
 let m:=MonomialOrder.degLex (σ:=σ)
 have hmem:=m.degree_mem_support hp
 have htop:m.degree p∈(homogeneousComponent p.totalDegree p).support:=by
  rw[support_homogeneousComponent,Finset.mem_filter]
  exact⟨hmem,degree_degLexDegree⟩
 have hne:(homogeneousComponent p.totalDegree p)≠0:=by
  intro h
  simp[h] at htop
 refine⟨hne,m.toSyn.injective (le_antisymm ?_ (m.le_degree htop))⟩
 apply m.le_degree
 have h:=m.degree_mem_support hne
 rw[support_homogeneousComponent,Finset.mem_filter] at h
 exact h.1
theorem hilbertPolynomial_boundary[LinearOrder σ][WellFoundedGT σ][Finite σ]
  (I:Ideal (MvPolynomial σ k)):
  affineHilbertPolynomial (boundaryIdeal I)=affineHilbertPolynomial I:=by
 have he:MonomialOrder.degLex.standardExponents (boundaryIdeal I) =
   MonomialOrder.degLex.standardExponents I:=by
  ext e
  constructor
  · intro h p hp hp₀ hle
    obtain⟨hq,hd⟩:=leading_component hp₀
    exact h _ (Ideal.subset_span ⟨p,p.totalDegree,hp,le_rfl,rfl⟩) hq (hd.symm ▸ hle)
  · intro h q hq hq₀ hle
    obtain⟨p,hp,hn,htop⟩:=lift_boundary_component I hq q.totalDegree
    obtain⟨hne,hd⟩:=leading_component hq₀
    have heq:p.totalDegree=q.totalDegree:=by
     by_contra h
     rw[homogeneousComponent_eq_zero _ _ (lt_of_le_of_ne hn h)] at htop
     exact hne htop.symm
    have hp₀:p≠0:=fun h=>hne (by simpa[h] using htop.symm)
    have hd':=(leading_component hp₀).2
    rw[heq,htop,hd] at hd'
    exact h p hp hp₀ (hd'.symm ▸ hle)
 obtain⟨N,hN⟩:=exists_eval_affineHilbertPolynomial I
 symm
 apply eq_affineHilbertPolynomial_of_eval_eq (N₀:=N)
 intro n hn
 rw[affineHilbertFunction_eq_standard_count,he, ←affineHilbertFunction_eq_standard_count]
 exact hN n hn
end
section
variable{k K σ:Type*} [Field k][Field K][Algebra k K]
private theorem linear_cut_regular(I:Ideal (MvPolynomial σ k))(i:σ):
  IsLeftRegular (Ideal.Quotient.mk (boundaryIdeal I) (MvPolynomial.X i-1)):=by
 rw[isLeftRegular_iff_right_eq_zero_of_mul]
 intro z hz
 obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective z
 rw[←map_mul,Ideal.Quotient.eq_zero_iff_mem] at hz
 have h (n:ℕ):homogeneousComponent n p∈boundaryIdeal I:=by
  induction n with
  | zero=>
   have h₀:=boundary_component_mem I hz 0
   rw[sub_mul,one_mul,map_sub,mul_comm (MvPolynomial.X i),
    component_mul_homogeneous (isHomogeneous_X k i),ite_eq_right (by omega),zero_sub] at h₀
   exact neg_mem_iff.mp h₀
  | succ n ih=>
   have hn:=boundary_component_mem I hz (n+1)
   rw[sub_mul,one_mul,map_sub,mul_comm (MvPolynomial.X i),
    component_mul_homogeneous (isHomogeneous_X k i),ite_eq_left (by omega),
    Nat.add_sub_cancel] at hn
   exact(Submodule.sub_mem_iff_right (boundaryIdeal I) (Ideal.mul_mem_right _ _ ih)).mp hn
 rw[Ideal.Quotient.eq_zero_iff_mem, ←sum_homogeneousComponent p]
 exact(boundaryIdeal I).sum_mem fun n _=>h n
theorem boundaryChart_dimension[Finite σ][LinearOrder σ][WellFoundedGT σ]
  (I:Ideal (MvPolynomial σ k))(hI:(affineHilbertPolynomial I).natDegree=1)(i:σ):
  (affineHilbertPolynomial (boundaryChart I i)).natDegree=0:=by
 have hdeg:(MvPolynomial.X i-1:MvPolynomial σ k).totalDegree≤1:=
  (totalDegree_sub _ _).trans (max_le (totalDegree_X i).le (by simp))
 have h:=(principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le
  (linear_cut_regular I i) hdeg).1
 rw[hilbertPolynomial_boundary I,hI] at h
 exact Nat.eq_zero_of_le_zero h
private theorem drop_component{p:MvPolynomial σ k}{n:ℕ}(h:p.totalDegree≤n+1):
  (p-homogeneousComponent (n+1) p).totalDegree≤n:=by
 refine Finset.sup_le fun d hd=> ?_
 change d.degree≤n
 rw[MvPolynomial.mem_support_iff,coeff_sub,coeff_homogeneousComponent] at hd
 by_contra! hnd
 have hs:n+1≤d.degree:=Nat.succ_le_of_lt hnd
 rcases eq_or_lt_of_le hs with he | hlt
 · simp[←he] at hd
 · have hp:=coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt h hlt)
   simp[hp] at hd
theorem valueReduction_of_geometric[Finite σ][IsAlgClosed K](I:Ideal (MvPolynomial σ k))
  {l:MvPolynomial σ k}(hl:l.IsHomogeneous 1)
  (hfree:∀x:σ→K,x∈zeroLocus K (boundaryIdeal I)→aeval x l=0→x=0):
  ValueReduction I l:=by
 let J:=boundaryIdeal I⊔Ideal.span {l}
 have hrad:idealOfVars σ k≤J.radical:=by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw[←vanishingIdeal_zeroLocus_eq_radical (K:=K)]
  intro x hx
  rw[aeval_X,hfree x (zeroLocus_anti_mono (le_sup_left:boundaryIdeal I≤J) hx)
   (hx l (Ideal.mem_sup_right (Ideal.mem_span_singleton_self l)))]
  rfl
 obtain⟨N,hN⟩:=Ideal.exists_pow_le_of_le_radical_of_fg hrad (idealOfVars_fg σ k)
 refine⟨N,fun n hn z hz=> ?_⟩
 obtain⟨p,hp,rfl⟩:=mem_quotientDegreeLE.mp hz
 have hm:homogeneousComponent (n+1) p∈J:=by
  apply hN
  apply(mem_pow_idealOfVars_iff N _).2
  intro e he
  have heq:e.degree=n+1:=by
   by_contra hne
   exact(MvPolynomial.mem_support_iff.mp he) ((homogeneousComponent_isHomogeneous (n+1) p).coeff_eq_zero hne)
  omega
 obtain⟨q,hq,r,hr,he⟩:=Submodule.mem_sup.mp hm
 obtain⟨s,rfl⟩:=Ideal.mem_span_singleton'.mp hr
 obtain⟨u,hu,hdu,huc⟩:=lift_boundary_component I hq (n+1)
 have hc:homogeneousComponent (n+1) (p-u-l*homogeneousComponent n s)=0:=by
  have ht:=congrArg (homogeneousComponent (n+1)) he
  rw[homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous _ _),
   map_add,component_mul_homogeneous hl,ite_eq_left (by omega),Nat.add_sub_cancel] at ht
  rw[map_sub,map_sub,huc, ←ht,add_sub_cancel_left,mul_comm l,
   homogeneousComponent_eq_self ((homogeneousComponent_isHomogeneous _ _).mul hl),sub_self]
 let a:=p-u-l*homogeneousComponent n s
 have ha:a.totalDegree≤n+1:=
  (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le hp hdu))
   ((totalDegree_mul _ _).trans (by
    have hs:=(homogeneousComponent_isHomogeneous n s).totalDegree_le
    have hld:=hl.totalDegree_le
    omega)))
 have ha':a.totalDegree≤n:=by simpa[a,hc] using drop_component ha
 refine⟨Ideal.Quotient.mk I a,mk_mem_quotientDegreeLE ha',
  Ideal.Quotient.mk I (homogeneousComponent n s),
  mk_mem_quotientDegreeLE ((homogeneousComponent_isHomogeneous _ _).totalDegree_le), ?_⟩
 rw[←map_mul, ←map_add]
 dsimp only[a]
 rw[sub_add_cancel,map_sub,Ideal.Quotient.eq_zero_iff_mem.mpr hu,sub_zero]
end
end
end K1_13_5_4_4_2
section
namespace K1_13_6_3_5_3
noncomputable section
open K1_13 K1_13_6 MvPolynomial
open scoped Polynomial WithZero
variable(k L:Type)[Field k][Field L][Algebra k L]
def CurveField:Prop:=
 ∃t:L,Transcendental k t∧Module.Finite (IntermediateField.adjoin k {t}) L
structure CurvePlace where
 value:Valuation L ℤᵐ⁰
 normalized:Function.Surjective value
 on_constants:∀c:k,c≠0→value (algebraMap k L c)=1
variable{L} in
def poleOrder(v:Valuation L ℤᵐ⁰)(x:L):ℕ:=
 (WithZero.log (v x)).toNat
end
end K1_13_6_3_5_3
end
section
namespace K1_13_6_3_5_3_2
open K1_13_6_3_5_3
variable(k L:Type)[Field k][Field L][Algebra k L]
abbrev ParameterRing(x:L):=Algebra.adjoin k ({x}:Set L)
abbrev Normalization(x:L):=integralClosure (ParameterRing k L x) L
def origin(x:L):Ideal (ParameterRing k L x):=
 Ideal.span {⟨x,Algebra.self_mem_adjoin_singleton k x⟩}
end K1_13_6_3_5_3_2
end
section
set_option maxHeartbeats 800000
namespace K1_13_6_3_5_3_2
noncomputable section
open K1_13_6_3_5_3 IntermediateField
open scoped WithZero Polynomial algebraAdjoinAdjoin nonZeroDivisors
variable{k L:Type} [Field k][Field L][Algebra k L]
theorem parameterRing_pid{x:L}(hx:Transcendental k x):
  IsPrincipalIdealRing (ParameterRing k L x):=
 IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental k x hx).toRingHom
  (Polynomial.algEquivOfTranscendental k x hx).surjective
private def originEquiv{x:L}(hx:Transcendental k x):
  (ParameterRing k L x ⧸ origin k L x) ≃ₐ[k] k:=by
 let e:=Polynomial.algEquivOfTranscendental k x hx
 refine(Ideal.quotientEquivAlg (Ideal.span {Polynomial.X}) (origin k L x) e ?_).symm.trans ?_
 · rw[Ideal.map_span,Set.image_singleton]
   unfold origin
   change Ideal.span {⟨x,Algebra.self_mem_adjoin_singleton k x⟩}=Ideal.span {e Polynomial.X}
   simp only[e,Polynomial.algEquivOfTranscendental_apply_X]
 · rw[show(Ideal.span {Polynomial.X}:Ideal (Polynomial k)) =
     Ideal.span {Polynomial.X-Polynomial.C (0:k)} by rw[map_zero,sub_zero]]
   exact Polynomial.quotientSpanXSubCAlgEquiv (0:k)
theorem origin_isMaximal{x:L}(hx:Transcendental k x):
  (origin k L x).IsMaximal:=
 Ideal.Quotient.maximal_of_isField _ ((originEquiv hx).toRingEquiv.isField (Field.toIsField k))
end
end K1_13_6_3_5_3_2
end
section
namespace K1_13_6_3_5_3_3
noncomputable section
open K1_13_6_3_5_3
open scoped WithZero
variable{k L σ:Type} [Field k][Field L][Algebra k L][Fintype σ]
theorem finite_of_transcendental(h:CurveField k L){z:L}(hz:Transcendental k z):
  Module.Finite (IntermediateField.adjoin k {z}) L:=by
 obtain⟨t,ht,hfin⟩:=h
 let E:=IntermediateField.adjoin k {t}
 let e:RatFunc k ≃ₐ[k] E:=RatFunc.algEquivOfTranscendental t ht
 let g:RatFunc k →ₐ[k] L:=E.val.comp e.toAlgHom
 let:Algebra (RatFunc k) L:=g.toRingHom.toAlgebra
 have:IsScalarTower k (RatFunc k) L:=IsScalarTower.of_algebraMap_eq
  fun x=>(g.commutes x).symm
 have:Module.Finite E L:=hfin
 have:FunctionField k L:=
  ((Module.finBasis E L).mapCoeffs e.symm fun c x=>by
   rw[Algebra.smul_def,Algebra.smul_def]
   change (e (e.symm c):L)*x=(c:L)*x
   rw[e.apply_symm_apply]).finiteDimensional_of_finite
 exact FunctionField.finiteDimensional_of_adjoin_transcendental hz
theorem poleOrder_eq_zero_iff(v:Valuation L ℤᵐ⁰)(x:L):
  poleOrder v x=0↔v x≤1:=by
 by_cases hx:x=0
 · simp[hx,poleOrder]
 have hv:=(v.ne_zero_iff).2 hx
 rw[poleOrder,Int.toNat_eq_zero]
 simpa only[WithZero.exp_zero] using (WithZero.log_le_iff_le_exp (a:=0) hv)
end
end K1_13_6_3_5_3_3
end
end
end
end
