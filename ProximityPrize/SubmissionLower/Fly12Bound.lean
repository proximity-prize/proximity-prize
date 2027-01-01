import ProximityPrize.SubmissionLower.QuickTier18
import ProximityPrize.SubmissionLower.FieldPairs18
import ProximityPrize.SubmissionLower.MicroPairs18
import ProximityPrize.SubmissionLower.BMDegree18
import ProximityPrize.SubmissionLower.BrStation18
import ProximityPrize.SubmissionLower.LineResult18
import ProximityPrize.SubmissionLower.MovePlan18
import ProximityPrize.SubmissionLower.MoveCheck18
import ProximityPrize.SubmissionLower.Bank18
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Matrix Finset Polynomial
open scoped Classical
section
variable{E Φ S:Type} [Field E][Field Φ][Algebra E Φ][CommRing S][IsDomain S]
 {d e:ℕ}{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
 {H:MvPolynomial (Fin 4) E}{f:Polynomial Φ}
 {F G:Polynomial (MvPolynomial (Fin 4) E)}
theorem elimination_one(hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hH:H≠0)(hm:f.Monic)(hn:0<f.natDegree)
  (hF:F.natDegree≤e)(hG:G.natDegree≤e)
  (hfd:∀i,(F.coeff i).totalDegree≤d)(hgd:∀i,(G.coeff i).totalDegree≤d)
  (σ:MvPolynomial (Fin 4) E →+* S)
  (hprime:Prime (F.map σ))(hnd:¬ (F.map σ)∣(G.map σ))
  (hfe:(F.map σ).natDegree=e)(hl:f.natDegree≤e)(hu:e≤f.natDegree)
  (hz:f∣F.map φ.toRingHom)(hw:f∣G.map φ.toRingHom):
  H.totalDegree≤2*d:=by
 have hd:∀i j,(syl F G e e i j).totalDegree≤d:=by
  intro i j
  change ((shifted F G e e i).coeff j.val).totalDegree≤d
  induction i using Fin.addCases with
  | left i=>
   rw[shifted_left,coeff_X_pow_mul']
   split
   · exact hfd _
   simp
  | right i=>
   rw[shifted_right,coeff_X_pow_mul']
   split
   · exact hgd _
   simp
 have hdet:(syl F G e e).det≠0:=by
  intro hz'
  apply det_nonzero hprime hnd hfe (natDegree_map_le.trans hG) (hn.trans_le hl)
  rw[←det_map,hz',map_zero]
 have hm':=minor_degree hp hf hH hm (le_trans hl (Nat.le_add_right e e)) hd hdet
 have hv:f.natDegree*H.totalDegree≤(e+e)*d:=by
  apply hm'
  intro i
  refine⟨(shifted F G e e i).map φ.toRingHom,
   lt_of_le_of_lt natDegree_map_le (degree_shifted hF hG i),?_,fun j=>coeff_map ..⟩
  induction i using Fin.addCases with
  | left i=>
   rw[shifted_left,Polynomial.map_mul]
   exact dvd_mul_of_dvd_right hz _
  | right i=>
   rw[shifted_right,Polynomial.map_mul]
   exact dvd_mul_of_dvd_right hw _
 apply Nat.le_of_mul_le_mul_left _ hn
 rw[←mul_assoc]
 exact hv.trans (Nat.mul_le_mul_right _ (by omega))
end
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
 {f:Polynomial Φ}
theorem front_one(hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hg:H.degreeOf 3=1):
  Module.Finite (Front φ) Φ∧Module.finrank (Front φ) Φ≤1:=by
 have hi:Function.Injective (toFront φ):=by
  apply Function.Injective.of_comp (f:=algebraMap (Front φ) Φ)
  exact show Function.Injective ((algebraMap (Front φ) Φ).comp (toFront φ))
   from by rw[toFront_eq];exact atFirst_inj hp hn
 let P:=(lastPoly E H).map (toFront φ)
 have hd:P.natDegree=1:=by rw[show P=_ from rfl,natDegree_map_eq_of_injective hi,lastDegree,hg]
 have hP:P≠0:=by intro h;rw[h,natDegree_zero] at hd;contradiction
 have he:Polynomial.aeval (axis φ 3) P=0:=(last_eval φ H).trans ((hp H).mpr (dvd_refl H))
 have hi':IsIntegral (Front φ) (axis φ 3):=IsAlgebraic.isIntegral ⟨P,hP,he⟩
 have hm:=IntermediateField.adjoin.finrank hi'
 have hp':0<Module.finrank (Front φ) Φ:=by
  rw[←IntermediateField.finrank_top',←front_top hf]
  letI:=IntermediateField.adjoin.finiteDimensional hi'
  exact Module.finrank_pos
 refine⟨Module.finite_of_finrank_pos hp',?_⟩
 rw[front_top hf,IntermediateField.finrank_top'] at hm
 rw[hm,←hd]
 exact natDegree_le_of_dvd (minpoly.dvd _ _ he) hP
variable[Fact (Irreducible f)]
theorem relation_one(hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hg:H.degreeOf 3=1)
  (hm:f.Monic):
  ∃P:Polynomial (Three E),P≠0∧P.natDegree≤1*f.natDegree ∧
   (P.map (embed3 φ f)).eval (AdjoinRoot.root f)=0:=by
 obtain⟨hfin,hr⟩:=front_one hp hf hn hg
 letI:Module.Finite (Front φ) Φ:=hfin
 letI:=(AdjoinRoot.powerBasis hm.ne_zero).finite
 letI:Module.Finite (Front φ) (AdjoinRoot f):=Module.Finite.trans Φ _
 let t:=AdjoinRoot.root f
 let A:=minpoly (Front φ) t
 have hA:A≠0:=minpoly.ne_zero (IsIntegral.of_finite _ _)
 have ha:A.natDegree≤1*f.natDegree:=by
  apply(minpoly.natDegree_le t).trans
  rw[←Module.finrank_mul_finrank (Front φ) Φ (AdjoinRoot f),
   (AdjoinRoot.powerBasis hm.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
  exact Nat.mul_le_mul_right _ hr
 obtain⟨P,c,hc,hd,he⟩:=clear_polynomial (front_fractions φ) A
 refine⟨P,?_,hd.trans ha,?_⟩
 · intro h
   rw[h,Polynomial.map_zero] at he
   exact mul_ne_zero (C_ne_zero.mpr hc) hA he.symm
 have he':embed3 φ f=(algebraMap (Front φ) (AdjoinRoot f)).comp (toFront φ):=by
  rw[IsScalarTower.algebraMap_eq (Front φ) Φ (AdjoinRoot f),
   RingHom.comp_assoc,toFront_eq]
  rfl
 rw[he',←Polynomial.map_map,he,eval_map,←aeval_def,map_mul]
 exact mul_eq_zero_of_right _ (minpoly.aeval (Front φ) t)
theorem fundamental_one(hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hg:H.degreeOf 3=1)
  (hm:f.Monic):∃P,Fundamental φ f P∧P.natDegree≤f.natDegree:=by
 obtain⟨Q,hQ,hd,hz⟩:=relation_one hp hf hn hg hm
 obtain⟨P,hP,hdv,hz'⟩:=prime_vanishing (rootEval φ f) Q hQ
  ((rootEval_apply _ _ _).trans hz)
 have hne:P.map (atFirst φ)≠0:=by
  intro he
  exact hP.ne_zero (Polynomial.map_injective _ (atFirst_inj hp hn)
   (he.trans (Polynomial.map_zero _).symm))
 have hl:=(natDegree_le_of_dvd ((rootEval_iff _).mp hz') hne).trans natDegree_map_le
 have hnf:0<f.natDegree:=Irreducible.natDegree_pos (Fact.out:Irreducible f)
 have hup:=(natDegree_le_of_dvd hdv hQ).trans hd
 refine⟨P,⟨hP,hl,by omega,fun R=>⟨?_,?_⟩⟩,by omega⟩
 · intro hR
   apply divides_by_root hP (hnf.trans_le hl) _ (embed3_injective hp hn f) (AdjoinRoot.root f)
   · rwa[←rootEval_apply]
   rwa[←rootEval_apply]
 rintro ⟨S,rfl⟩
 rw[map_mul,hz',zero_mul]
end Aster71.Plane.BM18
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:Four E →ₐ[E] Φ}{H:Four E}{f:Polynomial Φ} [Fact (Irreducible f)]
 {i:ℕ}{P:Polynomial (Three E)}
 {τ:Three (RootBase E f) →ₐ[RootBase E f] AdjoinRoot f}
 {δ D₀:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}
theorem principal_one(hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hg:H.degreeOf 3=1)(hm:f.Monic)
  (hi:Transcendental (base φ 2) (f.coeff i))
  (hτ:∀i:Fin 3,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i)):
  ∃F:MvPolynomial (Fin 3) (RootBase E f),
   (F≠0∧ ∀Q,τ Q=0↔F∣Q)∧1≤F.degreeOf 2:=by
 obtain⟨P,hP,_⟩:=fundamental_one hp hf hn hg hm
 have ht:=rootValue_transcendental hm hi
 refine⟨carry (rootValue E f) P,carry_principal hτ ht hP,?_⟩
 by_contra! hx
 apply hP.prime.ne_zero
 apply vanishes_without_X hp hn (root_transcendental hm hi) ((hP.vanishes _).mpr (dvd_refl _))
 intro j
 exact Nat.eq_zero_of_le_zero ((carry_degree (P:=P) ht j 2).trans (by omega))
theorem degree_one{F:MvPolynomial (Fin 3) (RootBase E f)}
  (hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:Deck.Follows φ H d₀ δ)(hg:H.degreeOf 3=1)
  (hm:f.Monic)(hs:coeffDer δ f=0)
  (hi:Transcendental (base φ 2) (f.coeff i))
  (hτ:∀i:Fin 3,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))
  (hF:F≠0∧ ∀Q,τ Q=0↔F∣Q)(hx:F.degreeOf 2=1):
  H.totalDegree≤2*F.totalDegree:=by
 obtain⟨P,hP,hu⟩:=fundamental_one hp hf hn hg hm
 have hb:=first_bounds hm hi hτ hF hP
 have ht:=root_transcendental hm hi
 have hz:=partialX_nonzero hp hn ht hP (fun j=>(hb j).2.trans_eq hx)
 obtain⟨c,hc⟩:=section_separates d₀ hP hz
 have ha:∀j,((expand3 P).coeff j).totalDegree≤F.totalDegree:=by
  intro j
  rw[expand3,Polynomial.coeff_map]
  exact(totalDegree_rename_le _ _).trans (hb j).1
 have hmoving:∀j,((moving d₀ P).coeff j).totalDegree≤F.totalDegree:=by
  intro j
  rw[moving,liftDer_coeff]
  exact(along_total _ _).trans (ha j)
 have hH:H≠0:=fun he=>hn (by rw[he,map_zero,map_zero])
 have hn':0<f.natDegree:=Irreducible.natDegree_pos (Fact.out:Irreducible f)
 have he:(expand3 P).natDegree≤P.natDegree:=Polynomial.natDegree_map_le
 refine elimination_one hp hf hH hm hn' he ((liftDer_le _ _).trans he)
  ha hmoving (Projection.sectionAt c).toRingHom ?_ ?_ ?_ hP.lower hu ?_
   (divides_moving hn hd hs hP)
 · rw[expand3_section];exact hP.prime
 · rwa[expand3_section]
 · rw[expand3_section]
 rw[expand3_map,←rootEval_iff,hP.vanishes]
end Aster71.Plane.BM18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.BM18
open MvPolynomial Koala73.Geometry
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:Four E →ₐ[E] Φ}{H:Four E}{f:Polynomial Φ} [Fact (Irreducible f)]
 {i:ℕ}{P:Polynomial (Three E)}
 {τ:Three (RootBase E f) →ₐ[RootBase E f] AdjoinRoot f}
 {δ D₀:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}
theorem derivative_multiple[CharP E 2130706433](Q R:Three E)(h:Q.degreeOf 2<2130706433)
  (he:pderiv 2 Q=Q*R):Q.degreeOf 2=0:=by
 by_contra hn
 have hd:pderiv 2 Q=0:=by
  by_contra hc
  have hm:Q*R≠0:=he ▸ hc
  have ha:(pderiv 2 Q).degreeOf 2≤Q.degreeOf 2-1:=by
   rw[degreeOf_le_iff]
   intro ν hν
   have hh:ν+Finsupp.single 2 1∈Q.support:=by
    rw[mem_support_iff] at hν ⊢
    rw[coeff_pderiv] at hν
    exact left_ne_zero_of_mul hν
   have hx:=le_degreeOf_of_mem_support 2 hh
   simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hx
   omega
  rw[he,degreeOf_mul_eq (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm)] at ha
  omega
 apply hn
 refine Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun ν hν=> ?_)
 by_contra! hx
 let μ:=ν-Finsupp.single 2 1
 have heq:μ+Finsupp.single 2 1=ν:=Finsupp.sub_add_single_one_cancel hx.ne'
 have hv:μ 2+1=ν 2:=by simpa using DFunLike.congr_fun heq 2
 have hlt:=(le_degreeOf_of_mem_support 2 hν).trans_lt h
 have hc:(ν 2:E)≠0:=by
  rw[Ne,CharP.cast_eq_zero_iff E 2130706433]
  exact fun hdv=>hlt.not_ge (Nat.le_of_dvd hx hdv)
 have ha:=coeff_pderiv (i:=2) Q μ
 rw[heq,←Nat.cast_add_one,hv,hd] at ha
 exact mul_ne_zero (mem_support_iff.mp hν) hc (by simpa using ha.symm)
theorem px_big[CharP E 2130706433](hp:Banner.principal φ H)(hn:φ (pderiv 3 H)≠0)
  (ht:Transcendental (base φ 2) (AdjoinRoot.root f))
  (hP:Fundamental φ f P)(hx:∀i,(P.coeff i).degreeOf 2<2130706433):
  rootEval φ f (partialX P)≠0:=by
 intro hz
 obtain⟨Q,hQ⟩:=(hP.vanishes _).mp hz
 have hd:Q.natDegree=0:=by
  by_cases hq:Q=0
  · rw[hq,Polynomial.natDegree_zero]
  have he:(partialX P).natDegree≤P.natDegree:=liftDer_le _ _
  rw[hQ,Polynomial.natDegree_mul hP.prime.ne_zero hq] at he
  omega
 apply hP.prime.ne_zero
 apply vanishes_without_X hp hn ht ((hP.vanishes _).mpr (dvd_refl P))
 intro j
 apply derivative_multiple _ (Q.coeff 0) (hx j)
 rw[←partialX_coeff,hQ]
 have he:=congrArg (fun t=>(P*t).coeff j) (Polynomial.eq_C_of_natDegree_eq_zero hd)
 exact he.trans (Polynomial.coeff_mul_C _ _ _)
theorem degree_flex[CharP E 2130706433]{F:MvPolynomial (Fin 3) (RootBase E f)}
  (hp:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:Deck.Follows φ H d₀ δ)(hg:H.degreeOf 3=1)
  (hm:f.Monic)(hs:coeffDer δ f=0)
  (hi:Transcendental (base φ 2) (f.coeff i))
  (hτ:∀i:Fin 3,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))
  (hF:F≠0∧ ∀Q,τ Q=0↔F∣Q)(hx:H.totalDegree≤64):
  H.totalDegree≤2*F.totalDegree:=by
 obtain⟨P,hP,hu⟩:=fundamental_one hp hf hn hg hm
 have hb:=first_bounds hm hi hτ hF hP
 have ht:=root_transcendental hm hi
 by_contra! hh
 apply hh.not_ge
 have hz:=px_big hp hn ht hP (fun j=>by
  have hv:=(degreeOf_le_totalDegree (P.coeff j) 2).trans (hb j).1
  omega)
 obtain⟨c,hc⟩:=section_separates d₀ hP hz
 have ha:∀j,((expand3 P).coeff j).totalDegree≤F.totalDegree:=by
  intro j
  rw[expand3,Polynomial.coeff_map]
  exact(totalDegree_rename_le _ _).trans (hb j).1
 have hmoving:∀j,((moving d₀ P).coeff j).totalDegree≤F.totalDegree:=by
  intro j
  rw[moving,liftDer_coeff]
  exact(along_total _ _).trans (ha j)
 have hH:H≠0:=fun he=>hn (by rw[he,map_zero,map_zero])
 have hn':0<f.natDegree:=Irreducible.natDegree_pos (Fact.out:Irreducible f)
 have he:(expand3 P).natDegree≤P.natDegree:=Polynomial.natDegree_map_le
 refine elimination_one hp hf hH hm hn' he ((liftDer_le _ _).trans he)
  ha hmoving (Projection.sectionAt c).toRingHom ?_ ?_ ?_ hP.lower hu ?_
   (divides_moving hn hd hs hP)
 · rw[expand3_section];exact hP.prime
 · rwa[expand3_section]
 · rw[expand3_section]
 rw[expand3_map,←rootEval_iff,hP.vanishes]
end Aster71.Plane.BM18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open Census Koala73.Geometry Koala73.Loom
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
open Plane Plane.BM18 Pool Gauge Deck
variable{x:Fin 4→E}{d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
def flexA(b u a w m:ℕ):=
 max (cutW u w m+1) (u^2*(a+3)+6*b*m-(2+3*((b+1)/2))*u*m)
def flexRaw(b u a w m d j:ℕ):=
 let A:=flexA b u a w m
 let W:=cutW u w m
 (slope b u A W (a+3) (w+3)-m*gain d j A W)^3/(216*volume b u A W^2)
def flex(b u a w m:ℕ):=
 flexRaw b u a w m ((b+1)/2) 2
theorem Limit.flexCost{b u a w m d j r:ℕ}(h:Limit b u d j m a w r)(hu:0<u):
  r≤flexRaw b u a w m d j:=by
 let W:=cutW u w m
 let A:=flexA b u a w m
 have hw:0<W:=lt_of_lt_of_le (by decide:0<1) (le_max_left _ _)
 have ha:W<A:=Nat.lt_of_succ_le (le_max_left _ _)
 have h₁:11*u*W^3<18*u*A*W^2:=by
  rw[pow_succ W 2]
  have hx:=Nat.mul_lt_mul_of_pos_right ha (show 0<11*u*W^2 by positivity)
  have hy:=Nat.mul_le_mul_right (u*A*W^2) (by decide:11≤18)
  nlinarith only[hx,hy]
 have hv:0<volume b u A W:=Nat.sub_pos_of_lt (h₁.trans_le (Nat.le_add_right _ _))
 apply(Nat.le_div_iff_mul_le (show 0<216*volume b u A W^2 by positivity)).mpr
 convert h A W hw ha using 1
 ring
theorem stationaryFlex[CharP E 2130706433][Fact (Irreducible f)]
  (hp:principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:Deck.Follows φ H d₀ δ)
  (hg:H.degreeOf 3=1)
  (hx:MvPolynomial.eval x H=0)(hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (hb:H.totalDegree≤64)(hu:0< idx H)
  (hm:f.Monic)(hz:coeffDer δ f=0)
  (hi:Transcendental (base φ 2) (f.coeff i)):
  rows φ (f^m) a w≤flex H.totalDegree (idx H) a w m:=by
 let τ:=MvPolynomial.aeval (R:=RootBase E f)
  (fun i:Fin 3=>algebraMap Φ (AdjoinRoot f) (first φ i))
 have hτ:∀i,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i):=
  fun i=>MvPolynomial.aeval_X _ i
 obtain⟨F,hF,he⟩:=principal_one hp hf hn hg hm hi hτ
 have ht:Transcendental E (AdjoinRoot.root f):=
  Transcendental.restrictScalars (algebraMap E (base φ 2)).injective (root_transcendental hm hi)
 have hh:H≠0:=fun h=>hn (by rw[h,map_zero,map_zero])
 have h₀:=wtLast F
 have h₁:=degree_flex hp hf hn hd hg hm hz hi hτ hF hb
 refine Limit.flexCost ?_ hu
 exact limit_rows hp hh hf hx hs ht hτ hF.1 hF.2 (by omega) (by omega)
theorem flex_bound[CharP E 2130706433][Infinite E][CharP Φ 2130706433]
  (hp:principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:Deck.Follows φ H d₀ δ)
  (hg:H.degreeOf 3=1)(hx:MvPolynomial.eval x H=0)
  (hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (hb:1≤H.totalDegree)(hb':H.totalDegree≤64)(hu:0< idx H)
  (ha:w≤a)(hba:H.totalDegree≤a)(huw:idx H≤w)
  (hk:0<k)(hl:l<4000000)(ht:12*H.totalDegree*a<2130706433)
  (hv:V≤roof φ l a w (w+1))
  (hbad:∀P∈V,P≠0→ ¬Gauge.Guarded E δ P k):
  finrank E V≤(l-k)*flex H.totalDegree (idx H) a w (k+1):=by
 letI:Module.Finite E V:=Submodule.finiteDimensional_of_le hv
 have hl' (P) (hP:P∈V):natDegree P≤l:=(mem_palette.mp (hv hP)).1
 by_cases hv':∃P∈V,P≠0
 · obtain⟨P,hP,hz,hdiv⟩:=common hk (show l<2130706433 by omega) hl' hv'
   have hu':=hbad P hP hz
   unfold Guarded at hu'
   push Not at hu'
   obtain⟨f,hf',he,hm,i,hi⟩:=hu'
   obtain⟨hir,hm',_⟩:=good hz hf'
   letI:Fact (Irreducible f):=⟨hir⟩
   have hd':δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
   have ht':Transcendental (base φ 2) (f.coeff i):=fun ha'=>
    hi (constant_of_fixed hp hf hn hd (by omega:H.totalDegree<2130706433)
     (ribbon_total hf hz hf' (hv hP) i) (copies_pos hf') (by nlinarith) ha' hd')
   have ht₂:k<(f^(k+1)).natDegree:=by
    rw[natDegree_pow]
    have h₀:0<f.natDegree:=Irreducible.natDegree_pos hir
    nlinarith
   refine(leader_narrow (Q:=face φ a w) ht₂ hl' (hdiv f hf' hm)
    (fun P hP=>(mem_palette.mp (hv hP)).2)).trans (Nat.mul_le_mul_left _ ?_)
   exact stationaryFlex hp hf hn hd hg hx hs (by omega) hu hm' he ht'
 push Not at hv'
 have hz:V=⊥ := eq_bot_iff.mpr fun P h=>by rw[hv' P h];exact Submodule.zero_mem _
 subst V
 simp
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.Direct18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open Banner Raw
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{P₀:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ₀:Derivation ℤ Φ Φ}
 {a b u w n i p l j m e c d:ℕ}{f h:Polynomial Φ}{V:Submodule E (Polynomial Φ)}
 {o:Tiers}{row:Lane18}
def flexLimit(d a w b u l k:ℕ):=
 min (limit d a w b u l k) ((l-k)*Brunn18.flex b u a w (k+1))
def flexTest(o:Tiers)(row:Lane18)(d b u a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000∧1≤b∧b≤64∧0<u) &&
 Ledger18.test o (Lane18.nodeTest row b u a w l e p)
  (flexLimit d a w b u l) (initial a w b u l) l (last d w)
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][Infinite E][CharP Φ 2130706433]
 {R H:Form k}{D:Polynomial k}{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
 {π:Labels k →ₗ[k] Labels k}{δ:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem interpolateFlex[CharP E 2130706433]{x:Fin 4→E}
  (hg:(toE H).degreeOf 3=1)
  (hx:eval x (toE H)=0)(hs:eval x (pderiv 3 (toE H))≠0)
  (hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hp:∀P∈rack k l a w,π P∈rack k l a w)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0)(hd:Follows φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)(ht:Tilt18.width (toE H)=3)
  (hfit:Fits d (toE H))(hcheck:flexTest o row d H.totalDegree (Raw.index H) a w l e p=true)
  (hM:Funding H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ o.cap):
  ∃i y,Lane18.nodeTest row H.totalDegree (Raw.index H) a w l e p i y=true ∧
   ∃h∈towerSpace φ pin msg (fun i=>m-e*μ i) H D π l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) y,
   h∈roof φ l a w (w+1)∧h≠0∧Guarded E δ₀ h i:=by
 have h₁:=archive_surplus hh hD hM.large hM.small hM.labels hp hf hc hM.meter hM.whole hM.extra
 have hne:(toE H)≠0:=base_ne hh.prime.ne_zero
 have h₂:(toE H).totalDegree≤a:=(base_degree _).le.trans hM.meter.size
 have h₃:idx (toE H)≤w:=(base_index _).le.trans hM.meter.width
 have h₄:w-idx (toE H)≤a-(toE H).totalDegree:=by rw[base_degree,base_index];exact hM.small
 simp only[flexTest,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨he,hc',hl,hb,hb',hu⟩,hcheck⟩:=hcheck
 have hsm':12*(toE H).totalDegree*a<2130706433:=by rwa[base_degree]
 have hsm:(toE H).totalDegree*a<2130706433:=by
  rw[mul_assoc] at hsm'
  omega
 refine Ledger18.sieve (Q:=roof φ l a w (w+1)) (P:=fun i h=>Guarded E δ₀ h i)
  (project_faithful hφ hh) archive_le (fun P hP=>project_cap φ (physically_le (archive_le hP)))
  ?_ hcheck ?_ (fun _=>endpoint hφ hr hn hd hv hsm ht hfit) h₁
 · rw[roof,palette_dim,Angle18.rank_main hφ hne h₂ h₃ hM.large h₄,base_degree,base_index]
   exact le_rfl
 intro i y hnode S hsV hbad
 have hi:0< i:=by
  simp only[Lane18.nodeTest,Bool.and_eq_true,decide_eq_true_eq] at hnode
  exact hnode.1.1.1
 have hrk:=rank hφ hr hn hd hv hsm ht hfit hne h₂ h₃ hM.large h₄ (hl.trans (by decide)) hi hsV hbad
 have hflex:=Brunn18.flex_bound hφ hr hn hd hg hx hs
  (by rwa[base_degree]) (by rwa[base_degree]) (by rwa[base_index])
  hM.large h₂ h₃ hi hl hsm' hsV hbad
 rw[base_degree,base_index] at hflex hrk
 exact le_min hrk hflex
end Aster71.Swell.Direct18
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
namespace Direct18
def flexPasses(d b u p i:ℕ)(row:Lane18)(z:Window18):Bool:=
 decide (z.a≤z.l) && z.block.na2k b u z.a z.w z.l z.tier.cap i &&
  flexTest z.tier row d b u z.a z.w z.l z.block.scale p
def flexReady(d b u p j:ℕ)(row:Lane18):ℕ→ List Window18→Bool
 | i,[]=>decide (j< i)
 | i,z::zs=>flexPasses d b u p i row z && flexReady d b u p j row (z.block.top+1) zs
structure FlexFund(d b u p i j:ℕ) (row:Lane18):Prop where
 get:∀L h,953≤h→h≤1074→i≤L→ L≤j→(131071+h)*b≤L →
  ∃(a w l m e δ:ℕ) (o:Tiers),flexTest o row d b u a w l e p=true ∧
   Biv.allowed (131071+h) L m e∧Funding b u L h l a w m e δ o.cap
theorem flexReady_sound{zs:List Window18}(h:flexReady d b u p j row i zs=true):
  FlexFund d b u p i j row:=by
 induction zs generalizing i with
 | nil=>
  rw[flexReady,decide_eq_true_eq] at h
  exact⟨fun L _ _ _ hi hj=>by omega⟩
 | cons z zs ih=>
  simp only[flexReady,flexPasses,Bool.and_eq_true,decide_eq_true_eq] at h
  refine⟨fun L h₀ hf hg hi hj hd=> ?_⟩
  by_cases he:L≤z.block.top
  · obtain⟨ha,hm⟩:=coupon18 h.1.1.1 h.1.1.2 hf hg hi he hd
    exact⟨_,_,_,_,_,_,_,h.1.2,ha,hm⟩
  exact(ih h.2).get L h₀ hf hg (Nat.lt_of_not_ge he) hj hd
structure FlexSupply(d b u n L:ℕ) (row:Lane18):Prop where
 ok:Lane18.Allowed b u row
 proof:∃p,Grant18 b u n p 0∧FlexFund d b u p (132024*b) L row
def FlexLinear(d b u n L:ℕ):Prop:=
 ∃row:Lane18,FlexSupply d b u n L row ∧
  row.hazard=1∧b-1≤row.s∧u-3+1≤row.t
/-- A single (1,3) plan or the separate quadratic and cubic graphs. -/
def FlexPlans(b u n L:ℕ):Prop:=
 FlexLinear 3 b u n L∨(FlexLinear 4 b u n L∧FlexLinear 6 b u n L)
open Deck
variable{δ₀:Derivation ℤ Φ Φ}
theorem flexForbid
  (τ:JetTrace18 ρ fam D S)
  (hA:Atom R H)(h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:MidConcrete k fam jets)(hR:ShortEq k (toE H))
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:I₀⊆hits fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hd:Follows φ (toE H) g.d δ₀)
  (hrun:Runs18 (toE H) g.d jets I₀ row.s row.t)
  (hdg:(toE H).degreeOf 3≤1)(hhz:row.hazard=1)
  (hd₀:Tilt18.width (toE H)=3)(hfit:Direct18.Fits d (toE H))
  (ok:Lane18.Allowed H.totalDegree (Raw.index H) row)
  (hcost:1000000*((p:ℚ)+4)<I₀.card)
  (hp:flexTest o row d H.totalDegree (Raw.index H) a w l e p=true)
  (ha:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
  (hf₀:Funding H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ o.cap):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 choose μ hμ using fun i=>precision_exists hA (grid ρ i) (word ρ fam i)
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  partial_out h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 obtain⟨z,hz⟩:=h.nonempty
 have hg':(toE H).degreeOf 3=1:=by
  by_contra hn
  exact h.derivative (pderiv_eq_zero_of_degreeOf_eq_zero (by omega))
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=Direct18.interpolateFlex hg' (h.vanishes _ hz) (he _ hz) hA τ.positive (S.stable (l:=l))
  hμ IRSProfile.card_index hφ hf hsep hd hb hd₀ hfit hp hf₀
 simp only[flexTest,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine reject (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd hcost hr hne hg hp.1.1 hp.1.2.2.1 hnode τ.tight ?_
 intro z hz i' j' h1 h2
 have hvis:z∈visible (toE H) (toE (1:Form k)) jets (hits fam jets H):=by
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs hz,he z hz⟩,by simp⟩
 have hx:altitude (131071+D.natDegree) (1:Form k)=0:=by
  simp[Raw.altitude,weightedTotalDegree,support_one,Finsupp.weight_apply]
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg
 exact τ.naK2 (.inl ⟨hhz,hdg⟩) hμ (fun i=>naL1 _ _) hφ
  (by rw[hx,add_zero];exact ha) (by rw[hx,add_zero])
  (by simp only[add_zero];exact le_rfl) hP hvis h1 h2
theorem FlexPlans.choose{P:MvPolynomial Coord E}(hp:FlexPlans b u n j):
  ∃d,Direct18.Fits d P∧FlexLinear d b u n j:=by
 rcases hp with h|⟨h₄,h₆⟩
 · exact⟨3,.inl rfl,h⟩
 rcases le_or_gt (width P) 4 with hq|hq
 · exact⟨4,.inr (.inl ⟨rfl,hq⟩),h₄⟩
 exact⟨6,.inr (.inr ⟨rfl,hq⟩),h₆⟩
local notation "activeSites" => clearSet (toE H) jets (hits fam jets H)
theorem flexSolo
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3≤1)(hm:¬Plane.Multiplicity φ δ₀ 2)
  (hplans:FlexPlans H.totalDegree (Raw.index H) n j)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨d,hfit,row,hp,hz,hb,hu⟩:=hplans.choose (P:=toE H)
 obtain⟨p,hc,hr⟩:=hp.proof
 have hv:=hc.regular hh.full g.toMidSetup hh.large
 have ht:=hc.large.trans_lt hv
 have hs:activeSites⊆hits fam jets H:=filter_subset ..
 have h':=hh.full.restrict hs (card_pos.mp (lt_trans (by decide) ht))
 have hR:ShortEq k (toE H):=
  (polyBox_map (E:=E) (altitude_iff.mp hh₁)).short hj ((base_degree H).le.trans hh.full.small)
 have he:∀z∈activeSites,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp hz).2
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  partial_out h'.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have htt:Tilt18.width (toE H)=3:=Tilt18.width_three h'.derivative (fun ν hν=>
  (Plane.support_of_not_multiplicity hφ hsep hd hm ν hν).trans (by omega))
 have h3:pderiv 3 (pderiv 3 (toE H))=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 3 (toE H);omega)
 have hw:WeightCap Fin.val (Raw.index H) (toE H):=Finset.sup_le_iff.mp h'.index.le
 have hl:Law (toE H) 3 H.totalDegree (Raw.index H):=⟨h'.degree.le,hw,fun i _=>by omega⟩
 have hrun:Runs18 (toE H) g.d jets activeSites row.s row.t:=
  Runs18.linear (g.jets_at h'.inside) h'.vanishes he hl (hp.ok.positive.trans hp.ok.spacing) hb hu h3
 have hdeg:=altitude_degree (131071+D.natDegree) hh.prime.ne_zero
 have hd₀:=Nat.mul_le_mul_right H.totalDegree (show 132024≤131071+D.natDegree by
  have:=τ.floor;omega)
 obtain⟨a,w,l,m,e,δ,o,htest,ha,hpay⟩:=hr.get _ _ τ.floor τ.tight (hd₀.trans hdeg) hh₁ hdeg
 rw[zero_add] at hv
 exact flexForbid τ hh.toAtom h' g hR hφ hf hs he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hz htt hfit hp.ok (by exact_mod_cast hv)
  htest ha hpay
open Plane
theorem flexStraight[IsAlgClosed k]
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hfix:∀z∈fam.labels,Koala73.Slices.Orbit.turn (fam.g z)=fam.g z)
  (hH:PolyBox k 1100000000 (toE H))
  (hl:Reach18.High H.totalDegree (Raw.index H) n j)
  (hu:Raw.index H≤17)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (h₀:FlexPlans H.totalDegree (Raw.index H) n j)
  (h₁:Reach18.Linear H.totalDegree (Raw.index H) n j (Raw.index H) 2):
  2≤(toE H).degreeOf 3:=by
 by_contra hdg'
 have hdg:(toE H).degreeOf 3≤1:=by omega
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 by_cases hm:Plane.Multiplicity φ δ 2
 · have hc:=Reach18.supply_clear (E:=E) (ρ:=ρ) (H:=H) (Classical.choose_spec h₁).1 hh g
   have hw:WeightCap Fin.val (Raw.index H) (toE H):=Finset.sup_le_iff.mp hc.index.le
   have hlaw:Law (toE H) 3 H.totalDegree (Raw.index H):=⟨hc.degree.le,hw,fun i _=>by omega⟩
   have h₃:pderiv 3 (pderiv 3 (toE H))=0:=
    pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 3 (toE H);omega)
   obtain⟨row,hp,hq,hmul,hz,hs,ht⟩:=h₁
   have hr:Guide φ (toE H) g.d jets activeSites row 0:=
    ⟨⟨δ,hd,.inl (by rw[hmul];exact hm)⟩,
     (width_bound _).trans (hc.index.le.trans hq.ge),.inl ⟨hz,hdg⟩,
     Runs18.linear (g.jets_at hc.inside) hc.vanishes (fun z hz=>(mem_filter.mp hz).2)
      hlaw (hp.ok.positive.trans hp.ok.spacing) hs ht h₃⟩
   exact τ.solo hh g hfix hφ hf hr hp hl.bound (hl.low hh g hH τ)
 exact Direct18.flexSolo τ hh g hφ hf hd hdg hm h₀ hl.bound (hl.low hh g hH τ)
end Direct18
end Aster71.Swell
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Swell
open scoped Classical Pointwise
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{F:Form k}
local notation "Coord" => Fin 4
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{H G:Form k}{env:MidConcrete k fam (fieldJet E ρ fam)}
variable{n b u q j:ℕ}
open Banner Deck Plane in
theorem nna4[IsAlgClosed k]
  (hl:Reach18.High b u (unit18*q) j)
  (h₀:Direct18.FlexPlans b u (unit18*q) j)
  (h₁:Reach18.Linear b u (unit18*q) j u 2)
  (hu:u≤17)
  (p:Packet18 E ρ fam F env)
  (r:Raw.Rich fam jets F H (unit18*q))(hb:H.totalDegree=b)(hi:Raw.index H=u):
  2≤(toE H).degreeOf 3:=by
 subst b u
 obtain⟨_,_,_,_,_,c,h₂,h₃⟩:=p.chord
 obtain⟨_,_,hτ⟩:=nau9 ρ c h₂ h₃
 obtain⟨L,hL,hEL,φ,hφ,hf⟩:=field (E:=E) r.full.prime
 exact Direct18.flexStraight hτ r env c.fixed (p.widebox r.toAtom) hl hu hφ hf h₀ h₁
theorem nm9X(hl:Reach18.High b 5 (unit18*q) j)
  (h₀:Direct18.FlexPlans b 5 (unit18*q) j)
  (h₁:Reach18.Linear b 5 (unit18*q) j 5 2):Bound18 b 5 q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g p r hb hi
 have hh:=nna4 hl h₀ h₁ (by decide) p r hb hi
 have hw:WeightCap Fin.val (Raw.index H) (MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H):=Finset.sup_le_iff.mp r.full.index.le
 have he:(MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H).degreeOf 3≤1:=by
  refine degreeOf_le_iff.mpr fun x hx=> ?_
  have ho:Contact.ord x≤Raw.index H:=hw x hx
  rw[Contact.ord_eq] at ho
  omega
 omega
end Aster71.Contact
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 60000
noncomputable section
namespace Aster71.Swell.Reach18
open Contact
theorem no7Y:High 17 5 84000000000000000 2539252:=by
 refine⟨by decide,by decide+kernel,[⟨4855,2944,4962,94,2542734,32666348646174⟩,⟨5375,3230,5500,104,2565338,48301385092448⟩,⟨5334,3243,5504,104,2633402,48795797222274⟩,⟨5172,3267,5375,98,2756608,48631089043078⟩,⟨4676,3105,4943,87,2978082,38251570874905⟩,⟨2964,2065,3176,52,3304017,7386192841659⟩,⟨4674,3420,5171,79,3922490,56596793143296⟩],?_⟩
 decide+kernel
private def nA0B:List Window18:=[⟨589638,310356,3970679,⟨598325,12056,2391830,4978719165412984372923⟩,⟨2150111417938161009056039,143258317,(Aster71.Swell.mesh18 43105 9 2 36251748 974275 [674577,592579,502886,413807,337009,270048,218545,174739,142376,117250,94895,80538,65703,57271,46931,42086,34484,30849,28012,22743,22059,17689,17773,14008])⟩⟩,⟨592510,341387,3269175,⟨608811,11946,2539252,6413727830436657841479⟩,⟨3017746109463118819535766,156341203,(Aster71.Swell.mesh18 252879 8 1 37739939 9948076 [3250423,1547703,790278,443544,270141,175644])⟩⟩]
private theorem nsZ8:
  ready18 17 5 83974283747 0 2539252 ⟨5,16,3,2,1,88311⟩ (132024*17) nA0B=true:=by rw[← Aster71.Swell.readyQ18_eq];decide +kernel
theorem nh5K:Linear 17 5 84000000000000000 2539252 5 2:=by
 refine⟨⟨5,16,3,2,1,88311⟩,⟨?_,83974283747,?_,naa2 nsZ8⟩,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,453,7665724,49200,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
end Aster71.Swell.Reach18
namespace Aster71.Swell.Direct18
open Contact
private def rowsFlex:List Window18:=[
 ⟨464049,241125,3997099,⟨463430,9371,2253667,1799799787797013082953⟩,⟨1001329300522570517959558,260824934,(Aster71.Swell.pairs18 79 2976 31963701 406265 2976 335 2 622454 0x1229f0ed6e5799ae6b32bb2d33a40d90a5b2650ce47d9faf816365347ad2f88c88e2dffd7d7cf9189af6f47e0f7abc3f4c5d07cf3e3dd7a3d2759f32b4419ce2c7acf5d740d182ebae7d383cf9844cfc2ad2c2a7f0f44d2d2a35e4b62027e628ef5219e4e2595ebf4c28a7125e3ec29bef5f50ff5a620b6166dc8cd65df38e36c6119de0d6d2ebcfd9a8639f8ff62ef45fe0df77ceabf00cb674275d147021b68a7b600775d4fabd2ef0c7696007096a66b07e90fe2d983cb60d7687dd1)⟩⟩,
 ⟨300837,155051,2685587,⟨300122,6057,2278155,312196401172433715957⟩,⟨178843792911528594440779,167773489,(Aster71.Swell.mesh18 64159 12 1 21614911 2087655 [1106197,764358,504508,335636,226824,157235,114662,83007,64658,49322,37938,32379,24567,22265,16760,16172,12977,10186,10883,7603,8754,6884,5135,6681,4055,5759])⟩⟩,
 ⟨389451,204301,3320012,⟨388228,7548,2361414,931410831335389134309⟩,⟨558665825317907242092177,220959541,(Aster71.Swell.mesh18 172870 11 1 31330278 11413518 [2829264,1157791,549531,295113,177569,112307,78124,53763,41511,29699])⟩⟩,
 ⟨520031,292207,3735397,⟨533458,10424,2539252,3605424208005843218551⟩,⟨2468895785034097220736762,315548734,(Aster71.Swell.mesh18 48701 1 1 61874306 47798918 [2857392,807371,334037])⟩⟩]
private theorem paidFlex:
  flexReady 3 17 5 83974283747 2539252 ⟨6,16,3,1,1,88311⟩ (132024*17) rowsFlex=true:=by
 decide+kernel
theorem lineFlex:FlexLinear 3 17 5 84000000000000000 2539252:=by
 refine⟨⟨6,16,3,1,1,88311⟩,⟨?_,83974283747,?_,flexReady_sound paidFlex⟩,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,453,7665724,49200,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
end Aster71.Swell.Direct18
namespace Aster71.Contact.Flex18
open Swell
theorem nc7D:Bound18 17 5 84000:=
 nm9X Reach18.no7Y (.inl Direct18.lineFlex) Reach18.nh5K
end Aster71.Contact.Flex18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
namespace Aster71.Swell.FlexRows18
open Contact
def prices:List (ℕ×ℕ×ℕ):=[(17,5,84000)]
theorem settled:Settled18 prices:=
 naa1 Flex18.nc7D (nae2)
end Aster71.Swell.FlexRows18
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Banner.Ledger18
open Finset Module Contact Biv
open scoped Classical
variable{a b c d e l m n r t u w i j:ℕ}
variable{E M:Type} [Field E][AddCommGroup M][Module E M]
 {Q:Submodule E M}{W:ℕ→ Submodule E M}
 {N:ℕ→ℕ→Bool}{L:ℕ→ℕ}{P:ℕ→M→ Prop}
 {xs:List (ℕ×ℕ)}{o:Swell.Tiers}
variable{k:Type} [Field k]{H:Form k}{V:Submodule k (Labels k)}
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {z:Labels k→M}
theorem sieve_stop[Module.Finite k V][Module.Finite E Q]
  (hz:faithful H E z)(hv:V≤physically k l a w d n)
  (hQ:∀h∈V,z h∈Q)(hr:finrank E Q≤b)
  (htest:test o N L b l t=true)
  (hbound:∀i y,N i y=true→ ∀S:Submodule E M,S≤Q →
    (∀h∈S,h≠0→ ¬P i h)→finrank E S≤L i)
  (hend:L t=0)
  (hp:(l+1)*o.cap+(l+1)*columns (a-H.totalDegree) (w-Raw.index H)
   (w-Raw.index H) d (n-Raw.altitude d H)<finrank k V):
  ∃i y,N i y=true∧ ∃h∈fleet E z (layer V H l a w d n y),h∈Q∧h≠0∧P i h:=by
 let W:=fun r=>fleet E z (layer V H l a w d n r)
 have hw:Antitone W:=fun _ _ h=>slower h
 have hle (r:ℕ):W r≤Q:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨h,hh,rfl⟩
  exact hQ h hh.1
 have hfin (r:ℕ):Module.Finite E (W r):=Submodule.finiteDimensional_of_le (hle r)
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨ht,hpath⟩,hcost⟩:=htest
 by_contra! hbad
 have hc:∀i y,N i y=true→finrank E (W y)≤L i:=
  fun i y h=>hbound i y h _ (hle y) (fun v hv he=>hbad i y h v hv (hle _ hv) he)
 have hi:=(Submodule.finrank_mono (hle 0)).trans hr
 have hsum:=(integrate hfin hw hi hpath hc).2.trans hcost
 rw[Nat.Ico_zero_eq_range] at hsum
 have h₀:∀h∈layer V H l a w d n o.z,Polynomial.C H∣h:=by
  intro h hh
  apply zero_factor hz
  have hrow:finrank E (W o.z)=0:=Nat.eq_zero_of_le_zero (hend ▸ hc _ _ ht)
  have hw₀:=Submodule.finrank_eq_zero.mp hrow
  have hmem:z h∈W o.z:=enters hh
  rwa[hw₀,Submodule.mem_bot] at hmem
 refine hp.not_ge (layer_due hz hv (bill:=fun r=>finrank E (W r)) ?_ h₀ hsum)
 intro r _ m f hf hi
 have hf₀:=hfin r
 have hs:Submodule.span E (Set.range fun j=>z (f j))≤W r:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact enters (hf i)
 have hr:=Submodule.finrank_mono hs
 rwa[finrank_span_eq_card hi,Fintype.card_fin] at hr
end Aster71.Banner.Ledger18
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.Fly18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open Banner Raw Divisor18 MarkMove18
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{P₀:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ₀:Derivation ℤ Φ Φ}
 {a b u w n i p l j m e c d:ℕ}{f h:Polynomial Φ}{V:Submodule E (Polynomial Φ)}
 {o:Tiers}{row:Lane18}
variable{q trim:ℕ}
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][Infinite E][CharP Φ 2130706433]
 {R H:Form k}{D:Polynomial k}{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
 {π:Labels k →ₗ[k] Labels k}{δ:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{χ:ι→ℕ}{r t:ℕ}{fee:Bill}
def price(b u a w l i:ℕ):=(l-i)*Brunn18.flex b u a w (i+1)
def test(o:Tiers)(row:Lane18)(b u a w l e p:ℕ):Bool:=
 decide (0<e∧12*b*a<2130706433∧l<4000000∧1≤b∧b≤64∧0<u∧price b u a w l w=0) &&
 Ledger18.test o (Lane18.nodeTest row b u a w l e p)
  (price b u a w l) (Direct18.initial a w b u l) l w
theorem interpolate[CharP E 2130706433]{x:Fin 4→E}(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (S:Axis k)(hlarge:w≤a)(hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r)(hφ:principal φ (toE H))(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0)(hd:Follows φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hg:(toE H).degreeOf 3=1)(hx:eval x (toE H)=0)(hse:eval x (pderiv 3 (toE H))≠0)
  (hcheck:test o row H.totalDegree (Raw.index H) a w l e p=true)
  (hM:Funding H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):
  ∃i y,Lane18.nodeTest row H.totalDegree (Raw.index H) a w l e p i y=true ∧
   ∃h∈towerSpace φ pin msg (fun i=>m-e*(μ i+t*χ i)) H D (S.swap l) l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a) y,
   h∈roof φ l a w (w+1)∧h≠0∧Guarded E δ₀ h i:=by
 have h₁:=MarkMove18.archive_surplus hh hD (S.stable (l:=l)) hf hc hχ hM
 have hne:(toE H)≠0:=base_ne hh.prime.ne_zero
 have h₂:(toE H).totalDegree≤a:=(base_degree _).le.trans hM.bounds.1
 have h₃:idx (toE H)≤w:=(base_index _).le.trans hM.bounds.2.1
 have h₄:w-idx (toE H)≤a-(toE H).totalDegree:=by rw[base_degree,base_index];exact hsmall
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨he,hc',hl,hb,hb',hu,hstop⟩,hcheck⟩:=hcheck
 have hsm':12*(toE H).totalDegree*a<2130706433:=by rwa[base_degree]
 refine Ledger18.sieve_stop (Q:=roof φ l a w (w+1)) (P:=fun i h=>Guarded E δ₀ h i)
  (project_faithful hφ hh) archive_le (fun P hP=>project_cap φ (physically_le (archive_le hP)))
  ?_ hcheck ?_ hstop h₁
 · rw[roof,palette_dim,Angle18.rank_main hφ hne h₂ h₃ hlarge h₄,base_degree,base_index]
   exact le_rfl
 intro i y hnode U hsV hbad
 have hi:0< i:=by
  simp only[Lane18.nodeTest,Bool.and_eq_true,decide_eq_true_eq] at hnode
  exact hnode.1.1.1
 have hflex:=Brunn18.flex_bound hφ hr hn hd hg hx hse
  (by rwa[base_degree]) (by rwa[base_degree]) (by rwa[base_index])
  hlarge h₂ h₃ hi hl hsm' hsV hbad
 rw[base_degree,base_index] at hflex
 exact hflex
end Aster71.Swell.Fly18
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {fam:Family} {ρ:K →+* k} {z:K}
 {R H:Form k} {D:Polynomial k} {S:Axis k} {δ γ:ℕ}
 {μ:I→ℕ} {J:Finset I} {P:Polynomial k}
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable {I₀:Finset K} {row:Lane18} {loss:ℕ} {o:Tiers}
namespace Fly18
open MarkMove18
open Deck
variable {δ₀:Derivation ℤ Φ Φ}
theorem forbid {χ:I→ℕ} {fee:Bill}
  (τ:JetTrace18 ρ fam D S)
  (hA:Atom R H) (h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:MidConcrete k fam jets) (hR:ShortEq k (toE H))
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hs:I₀⊆hits fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hd:Follows φ (toE H) g.d δ₀)
  (hrun:Runs18 (toE H) g.d jets I₀ row.s row.t)
  (hdg:(toE H).degreeOf 3=1) (hhz:row.hazard=1)
  (ok:Lane18.Allowed H.totalDegree (Raw.index H) row)
  (hcost:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test o row H.totalDegree (Raw.index H) a w l e p=true)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (hχ:∀i,χ i≤r)
  (hη:DiscMark18.IsMark ρ fam I₀ χ n)
  (hf₀:Funding H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n o.cap (∑i,μ i) (∑i,χ i) fee):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨_,_,hlarge,hsmall,_⟩:=hf₀.bounds
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  partial_out h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 obtain⟨z,hz⟩:=h.nonempty
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=interpolate hA τ.positive S hlarge hsmall
  hμ IRSProfile.card_index hχ hφ hf hsep hd hb hdg (h.vanishes _ hz) (he _ hz) hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine Direct18.reject (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd hcost hr hne hg hp.1.1 hp.1.2.2.1 hnode τ.tight ?_
 intro z hz i' j' h1 h2
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg
 exact stair τ (.inl ⟨hhz,by omega⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz) h1 h2
variable {χ:I→ℕ} {N:ℕ} {U:ℕ}
def Burn (b u L h n s U r p:ℕ) (row:Lane18):Prop:=
 ∃(a w l m e t:ℕ) (o:Tiers) (fee:Bill),
  test o row b u a w l e p=true ∧
  Funding b u a w l m e r t L h n o.cap s U fee
structure Grant (b u N p:ℕ) (row:Lane18):Prop where
 ok:Lane18.Allowed b u row
 base:Grant18 b u N p 0
 extra:Grant18 b u N (p+1) 0
 hazard:row.hazard=1
 s:b-1≤row.s
 t:u-3+1≤row.t
local notation "activeSites" => clearSet (toE H) jets (hits fam jets H)
theorem solo
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H N) (g:MidConcrete k fam jets)
  (hφ:principal φ (toE H)) (hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=1)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hχ:∀i,χ i≤r) (hmark:Mark ρ fam χ n)
  (hc₀:Grant H.totalDegree (Raw.index H) N p row)
  (hp:Burn H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree n (∑i,μ i) (∑i,χ i) r p row)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨a,w,l,m,e,t,o,fee,hcheck,hfund⟩:=hp
 obtain⟨hok,hc,hc',hz,hb,hu⟩:=hc₀
 have hv:=hc'.regular hh.full g.toMidSetup hh.large
 have hs:activeSites⊆hits fam jets H:=filter_subset ..
 obtain⟨T,hT,hcard,hmark'⟩:=hmark _ (hs.trans hh.full.inside) _ hv
 have hv':0+1000000*(p+4)<T.card:=
  (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (show p+4<p+1+4 by omega) (by decide:0<1000000)) 0).trans_le hcard
 have ht:=hc.large.trans_lt hv'
 have h':=hh.full.restrict (hT.trans hs) (card_pos.mp (lt_trans (by decide) ht))
 have hR:ShortEq k (toE H):=
  (polyBox_map (E:=E) (altitude_iff.mp hh₁)).short hj ((base_degree H).le.trans hh.full.small)
 have he:∀z∈T,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp (hT hz)).2
 have h₃:pderiv 3 (pderiv 3 (toE H))=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 3 (toE H);omega)
 have hw:WeightCap Fin.val (Raw.index H) (toE H):=Finset.sup_le_iff.mp h'.index.le
 have hl:Law (toE H) 3 H.totalDegree (Raw.index H):=⟨h'.degree.le,hw,fun i _=>by omega⟩
 have hrun:Runs18 (toE H) g.d jets T row.s row.t:=
  Runs18.linear (g.jets_at h'.inside) h'.vanishes he hl (hok.positive.trans hok.spacing) hb hu h₃
 rw[zero_add] at hv'
 exact forbid τ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hz hok (by exact_mod_cast hv')
  hcheck hμ hχ hmark' hfund
end Fly18
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 4500000
set_option maxRecDepth 36000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Fly18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Contact Disc18 High18 Koala73.Pivot7101
open MarkMove18 FluxFive18 DiscMark18 DiscDone18
open scoped Classical Pointwise
variable{b d n q a v o p r u f y j z t w c h L m s U:ℕ}{row:Lane18}
def Window(b p i j h₀ h₁ r:ℕ)(row:Lane18)(z:Rule):Prop:=
 ∀L h n s U,953≤h→h≤1074→i≤L→ L≤j→h₀≤n→n≤h₁ →
  (131071+h)*b≤L→z.Holds b L h n s U→Burn b 5 L h n s U r p row
variable{h₀ h₁ i:ℕ}{rule:Rule}
theorem single{x:DeckRow}{g:Tiers}
  (ht:test g row b 5 x.a x.w x.l x.e p=true)
  (hp:x.check b 5 i j h₀ h₁ r g.cap rule=true):
  Window b p i j h₀ h₁ r row rule:=by
 intro L h n s U hf hh hi hj hn hm hl hr
 exact⟨_,_,_,_,_,_,_,_,ht,x.funded hp hf hh hi hj hn hm hl hr⟩
theorem join{k:ℕ}
  (hl:Window b p i k h₀ h₁ r row rule)
  (hr:Window b p (k+1) j h₀ h₁ r row rule):
  Window b p i j h₀ h₁ r row rule:=by
 intro L h n s U hf hh hi hj hn hm hL hx
 by_cases hs:L≤k
 · exact hl L h n s U hf hh hi hs hn hm hL hx
 exact hr L h n s U hf hh (by omega) hj hn hm hL hx
theorem joinN{k:ℕ}
  (hl:Window b p i j h₀ k r row rule)
  (hr:Window b p i j (k+1) h₁ r row rule):
  Window b p i j h₀ h₁ r row rule:=by
 intro L h n s U hf hh hi hj hn hm hL hx
 by_cases hs:n≤k
 · exact hl L h n s U hf hh hi hj hn hs hL hx
 exact hr L h n s U hf hh hi hj (by omega) hm hL hx
def rate(b n a v f o t z w c u y:ℕ):Rule:=
 let bar:=FluxSix18.bar b n a v f o t z w c
 ⟨bar.c,bar.h,bar.f,bar.g,y,u⟩
inductive Ladder(b n p i j:ℕ) (row:Lane18):ℕ→ℕ→ℕ→ℕ→ℕ→ Prop
 | top {h₀ h₁ r u y d a v f o t z w c:ℕ}
  (hp:Hexa18.Net 132145 d a v f o t z w c)
  (hd:b≤d+n)(hc:w*132145≤c)(ht:a+v+2*f+o+3*t+z=10000)
  (hfull:10000*215994≤c)
  (hprice:Window b p i j h₀ h₁ r row (rate b n a v f o t z w c u y)):
  Ladder b n p i j row h₀ h₁ r u y
 | step {h₀ h₁ r u y d a v f o t z w c k:ℕ}
  (hp:Hexa18.Net 132145 d a v f o t z w c)
  (hd:b≤d+n)(hc:w*132145≤c)(ht:a+v+2*f+o+3*t+z=10000)
  (hbound:∀N U:ℕ,U+178295≤N+262144→w*N+c<10000*U+w*132145→N≤k)
  (hprice:Window b p i j h₀ h₁ r row (rate b n a v f o t z w c u y))
  (hnext:Ladder b n p i j row 132145 k 1 w c):
  Ladder b n p i j row h₀ h₁ r u y
inductive Cover(b n p:ℕ) (row:Lane18):ℕ→ℕ→ Prop
 | single {i j:ℕ} (h:Ladder b n p i j row 0 0 0 0 0):Cover b n p row i j
 | join {i j k:ℕ} (hl:Cover b n p row i k) (hr:Cover b n p row (k+1) j):
   Cover b n p row i j
theorem Cover.choose(hc:Cover b n p row i j)(hi:i≤L)(hj:L≤j):
  ∃i' j',i'≤L∧L≤j'∧Ladder b n p i' j' row 0 0 0 0 0:=by
 induction hc with
 | single h=>exact⟨_,_,hi,hj,h⟩
 | @join i j k _ _ hl hr=>
  by_cases hs:L≤k
  · exact hl hi hs
  exact hr (by omega) hj
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {ρ:K →+* k}{fam:Family}{H:Form k}{ν:Shape}{μ χ:I→ℕ}
theorem altitude_add(hh:h≤1074)(H:Form k):
  altitude 132145 H+h*H.totalDegree≤altitude (131071+h) H+1074*H.totalDegree:=by
 have hlo:altitude 132145 H≤altitude (131071+h) H+(1074-h)*H.totalDegree:=by
  apply altitude_iff.mpr
  intro x hx
  have hz:132145=(131071+h)+(1074-h):=by omega
  rw[hz,add_mul,←add_assoc]
  exact Nat.add_le_add (ceiling _ H x hx)
   (Nat.mul_le_mul_left _ (le_totalDegree hx))
 have ht:=Nat.mul_le_mul_right H.totalDegree (show h≤1074 by exact hh)
 rw[Nat.sub_mul] at hlo
 omega
def Claim(ρ:K →+* k)(fam:Family)(b p L h s:ℕ)(row:Lane18):=
  ∃(χ:I→ℕ) (n r:ℕ),(∀i,χ i≤r)∧Mark ρ fam χ n ∧
   Burn b 5 L h n s (∑i,χ i) r p row
include E in
theorem ladder_bound
  (hν:ν 0=0)(hw:ord ν=5)(hf:fiber H ν≠0)
  (hu:Raw.index H=5)(hn:2≤ν.degree)(hn':ν.degree≤5)
  (hmin:minOrder H ν.degree)
  (hm:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hfit:Contact.Fits fam 132145)(hh:953≤h)(hh':h≤1074)
  (hdeg:(131071+h)*H.totalDegree≤altitude (131071+h) H)
  (hi:i≤altitude (131071+h) H)(hj:altitude (131071+h) H≤j)
  (hproof:Ladder H.totalDegree ν.degree p i j row h₀ h₁ r u y)
  (hχ:∀i,χ i≤r)(hη:Mark ρ fam χ m)
  (hl:h₀≤m)(hr:m≤h₁)
  (hx:y+u*m≤10000*(∑i,χ i)+u*132145):
  Claim ρ fam H.totalDegree p (altitude (131071+h) H) h (∑i,μ i) row:=by
 have hdata:=DiscDone18.fits_data ρ hfit
 have run {u y v a f o t z w c r h₀ h₁ d m:ℕ} {χ:I→ℕ}
   (hp:Hexa18.Net 132145 d a v f o t z w c)
   (hd:H.totalDegree≤d+ν.degree)(hc:w*132145≤c)(ht:a+v+2*f+o+3*t+z=10000)
   (hcost:Window H.totalDegree p i j h₀ h₁ r row
    (rate H.totalDegree ν.degree a v f o t z w c u y))
   (hχ:∀i,χ i≤r)(hη:Mark ρ fam χ m)
   (hl:h₀≤m)(hr:m≤h₁)
   (hx:y+u*m≤10000*(∑i,χ i)+u*132145)
   (hline:Hexa18.Line (grid ρ) (word ρ fam) 132145 a v f o t z w c (fiber H ν)):
   Claim ρ fam H.totalDegree p (altitude (131071+h) H) h (∑i,μ i) row:=by
  have hpay:=FluxSix18.pay (E:=E) hν hw hf hu hn hn' hmin hm hp hd hline hc
  refine⟨χ,m,r,hχ,hη,hcost _ _ _ _ _ hh hh' hi hj hl hr hdeg ?_⟩
  simp only[rate,Rule.Holds,FluxSix18.bar,AffineBar.Pays,ht] at hpay ⊢
  have ht':=Nat.mul_le_mul_left w (altitude_add hh' H)
  rw[mul_add] at ht'
  have help {P Q A B C F:ℕ} (h₀:P+Q≤A+F) (h₁:A+B≤C):P+(Q+B)≤F+C:=by omega
  exact⟨help hpay ht',hx⟩
 induction hproof generalizing χ m with
 | top hp hd hc ht hfull hcost=>
  refine run hp hd hc ht hcost hχ hη hl hr hx ?_
  have hw':=hp.constant
  exact hdata.lineCap (grid_inj ρ) IRSProfile.card_index
   (by omega) (by rw[zero_add,ht];exact hfull) _
 | @step h₀ h₁ r u y d a v f o t z w c k hp hd hc ht hbound hcost hnext ih=>
  by_cases hline:Hexa18.Line (grid ρ) (word ρ fam) 132145 a v f o t z w c (fiber H ν)
  · exact run hp hd hc ht hcost hχ hη hl hr hx hline
  obtain⟨Q,hQ,h₁,hcost'⟩:=marked_fail hline
  rw[zero_add,ht] at hcost'
  have hminQ:=height_floor hQ.ne_zero 132145
  rw[h₁,mul_one] at hminQ
  have hhi:=hbound _ _ (hdata.linear (grid_inj ρ) IRSProfile.card_index hQ h₁) hcost'
  exact ih (agree_le hQ h₁ _ _) (linear_mark hQ h₁ hfit ρ) hminQ hhi
   (by rw[add_comm c];exact hcost'.le)
end Aster71.Swell.Fly18
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 500000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Fly18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Contact Disc18 High18 Koala73.Pivot7101
open MarkMove18 FluxFive18 DiscMark18 DiscDone18
open scoped Classical Pointwise
variable{b n q j p:ℕ}{row:Lane18}
open Banner Deck Plane in
theorem finish
  (hl:Reach18.High b 5 (unit18*q) j)
  (ht:Grant b 5 (unit18*q) p row)
  (hcover:∀n,2≤n→n≤5→ Cover b n p row (132024*b) j):Bound18 b 5 q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g pkt hh hb hu
 subst b
 obtain⟨_,_,_,_,_,c,h₂,h₃⟩:=pkt.chord
 obtain⟨D,S,τ⟩:=nau9 ρ c h₂ h₃
 obtain⟨L,hL,hEL,φ,hφ,hfr⟩:=field (E:=E) hh.full.prime
 obtain⟨δ,hd⟩:=has_shift hφ hfr g.d
 have htop:altitude (131071+D.natDegree) H≤j:=Reach18.High.low hh g (pkt.widebox hh.toAtom) τ (by rwa[hu])
 have hdg:(MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H).degreeOf 3=1:=by
  have hw:WeightCap Fin.val (Raw.index H) (MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H):=
   Finset.sup_le_iff.mp hh.full.index.le
  have he:(MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H).degreeOf 3≤1:=by
   refine degreeOf_le_iff.mpr fun x hx=> ?_
   have ho:Contact.ord x≤Raw.index H:=hw x hx
   rw[Contact.ord_eq] at ho
   omega
  by_contra hn
  exact hh.full.derivative (pderiv_eq_zero_of_degreeOf_eq_zero (by omega))
 choose μ hm using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨ν,hν,hw,hf,hn,hn',hmin⟩:=exists_minimal hh.prime.ne_zero hu
 have hdeg:=altitude_degree (131071+D.natDegree) hh.prime.ne_zero
 have hd₀:=Nat.mul_le_mul_right H.totalDegree (show 132024≤131071+D.natDegree by
  have:=τ.floor;omega)
 obtain⟨i,j',hi,hj,hp⟩:=(hcover _ hn hn').choose (hd₀.trans hdeg) htop
 have seed (ξ : I → ℕ) (hz : ∀ i, ξ i ≤ 0) (hfree : Mark ρ fam ξ 0) :=
  ladder_bound (E:=E) hν hw hf hu hn hn' hmin hm pkt.fits
   τ.floor τ.tight hdeg hi hj hp (χ:=ξ) hz hfree le_rfl le_rfl (Nat.zero_le _)
 obtain⟨χ,n,r,hχ,hη,hpay⟩:=seed (fun _=>0) (fun _=>le_rfl) (unmarked ρ fam)
 rw[←hu] at ht hpay
 exact solo τ hh g hφ hfr hd hdg hm hχ hη ht hpay hl.bound htop
end Aster71.Swell.Fly18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option maxRecDepth 65000
noncomputable section
namespace Aster71.Swell.Fly18.Fly12
open Contact Disc18
theorem nv6k:Hexa18.Net 132145 7 500 1750 0 0 2500 250 15000 2170735500:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨2500,1000,15000,1,by decide+kernel⟩
 · exact⟨2500,0,17000,1,by decide+kernel⟩
 · exact⟨5000,0,73500,3,by decide+kernel⟩
 · exact⟨1500,0,27000,1,by decide+kernel⟩
 · exact⟨1250,0,31500,1,by decide+kernel⟩
theorem nv6f:Hexa18.Net 132145 7 2710 1864 435 0 1371 443 15000 2073487042:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨3612,2307,32776,2,by decide+kernel⟩
 · exact⟨17661,6452,164034,9,by decide+kernel⟩
 · exact⟨5000,0,67757,3,by decide+kernel⟩
 · exact⟨1371,0,26725,1,by decide+kernel⟩
 · exact⟨1250,0,28903,1,by decide+kernel⟩
theorem nv6u:Hexa18.Net 132145 8 982 1307 1832 0 1349 0 14488 2159953207:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨3181,588,13769,1,by decide+kernel⟩
 · exact⟨7244,0,55055,3,by decide+kernel⟩
 · exact⟨5000,0,73007,3,by decide+kernel⟩
 · exact⟨7244,0,137637,5,by decide+kernel⟩
 · exact⟨3622,0,96346,3,by decide+kernel⟩
 · exact⟨7244,0,256733,7,by decide+kernel⟩
theorem nv6q:Hexa18.Net 132145 8 4142 2241 1591 435 0 0 14703 2076009383:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨1591,1338,16818,1,by decide+kernel⟩
 · exact⟨5733,2356,55602,3,by decide+kernel⟩
 · exact⟨5000,0,67801,3,by decide+kernel⟩
 · exact⟨4267,0,77836,3,by decide+kernel⟩
 · exact⟨4901,0,117975,4,by decide+kernel⟩
 · exact⟨1000,0,35125,1,by decide+kernel⟩
theorem nv6v:Hexa18.Net 132145 9 2290 0 3095 1520 0 0 16135 2159945674:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨3095,760,13810,1,by decide+kernel⟩
 · exact⟨2500,0,17710,1,by decide+kernel⟩
 · exact⟨5000,0,73130,3,by decide+kernel⟩
 · exact⟨4615,0,78520,3,by decide+kernel⟩
 · exact⟨1200,80,31925,1,by decide+kernel⟩
 · exact⟨29725,2125,1195720,31,by decide+kernel⟩
 · exact⟨34725,2125,1395570,36,by decide+kernel⟩
theorem ne79:Hexa18.Net 132145 9 2584 0 3708 0 0 0 13708 2159993489:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨3427,0,13708,1,by decide+kernel⟩
 · exact⟨6854,0,57416,3,by decide+kernel⟩
 · exact⟨5000,0,72248,3,by decide+kernel⟩
 · exact⟨1250,0,29916,1,by decide+kernel⟩
 · exact⟨3427,0,98540,3,by decide+kernel⟩
 · exact⟨6854,0,263372,7,by decide+kernel⟩
 · exact⟨3427,0,169102,4,by decide+kernel⟩
theorem nv6z:Hexa18.Net 132145 9 4534 0 2062 1342 0 0 14746 2047762274:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨2062,671,15876,1,by decide+kernel⟩
 · exact⟨15311,2839,118134,7,by decide+kernel⟩
 · exact⟨5000,0,66398,3,by decide+kernel⟩
 · exact⟨1250,0,27966,1,by decide+kernel⟩
 · exact⟨7373,0,170590,6,by decide+kernel⟩
 · exact⟨10487,855,385395,11,by decide+kernel⟩
 · exact⟨50606,6104,2705340,65,by decide+kernel⟩
theorem ne8a:Hexa18.Net 132145 9 4535 0 2076 1313 0 0 14703 2047762274:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨4152,1313,31696,2,by decide+kernel⟩
 · exact⟨30553,5631,236682,14,by decide+kernel⟩
 · exact⟨5000,0,66395,3,by decide+kernel⟩
 · exact⟨1250,0,27965,1,by decide+kernel⟩
 · exact⟨4901,0,114038,4,by decide+kernel⟩
 · exact⟨21061,1565,768263,22,by decide+kernel⟩
 · exact⟨50809,5756,2697195,65,by decide+kernel⟩
theorem ne77:Hexa18.Net 132145 10 4517 5483 0 0 0 0 15483 2159940000:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨4517,0,10966,1,by decide+kernel⟩
 · exact⟨3551,11932,92898,5,by decide+kernel⟩
 · exact⟨13551,11932,188694,9,by decide+kernel⟩
 · exact⟨4034,1449,78211,3,by decide+kernel⟩
 · exact⟨29034,8381,623184,22,by decide+kernel⟩
 · exact⟨1250,0,30966,1,by decide+kernel⟩
 · exact⟨8551,2415,404436,10,by decide+kernel⟩
 · exact⟨15483,0,619347,16,by decide+kernel⟩
 · exact⟨2500,0,131847,3,by decide+kernel⟩
theorem nc6G:Hexa18.Net 132145 10 6225 3775 0 0 0 0 14703 2047762274:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨1735,1020,16530,1,by decide+kernel⟩
 · exact⟨29009,7947,245946,14,by decide+kernel⟩
 · exact⟨5000,0,66325,3,by decide+kernel⟩
 · exact⟨3775,0,82250,3,by decide+kernel⟩
 · exact⟨4901,0,112576,4,by decide+kernel⟩
 · exact⟨1000,0,33550,1,by decide+kernel⟩
 · exact⟨2500,0,117650,3,by decide+kernel⟩
 · exact⟨4901,0,239854,6,by decide+kernel⟩
theorem nv5X:Hexa18.Net 132145 10 10000 0 0 0 0 0 10000 2159940000:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨2500,0,15000,1,by decide+kernel⟩
 · exact⟨5000,0,60000,3,by decide+kernel⟩
 · exact⟨1250,0,25000,1,by decide+kernel⟩
 · exact⟨1000,0,30000,1,by decide+kernel⟩
 · exact⟨2500,0,105000,3,by decide+kernel⟩
 · exact⟨5000,0,280000,7,by decide+kernel⟩
 · exact⟨625,0,45000,1,by decide+kernel⟩
 · exact⟨5000,0,450000,9,by decide+kernel⟩
end Aster71.Swell.Fly18.Fly12
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option maxRecDepth 65000
noncomputable section
namespace Aster71.Swell.Fly18.Fly12
open Contact Disc18
private theorem row_2_0_0:
  Window 12 37982968408 1584288 1928480 0 0 0 ⟨6,11,3,1,1,88156⟩ ⟨10000,25294322420,14703,25720502740,0,0⟩:=
 single (x:=⟨534860,227910,2909120,403616,842,0,⟨921159040914180788003,88147846472784877141,0⟩⟩) (g:=⟨1207011074999196353351571,258458026,(Aster71.Swell.mesh18 37985 1 1 56464429 39601510 [797187,201903,80828])⟩) Kq Kq
private theorem row_2_0_1:
  Window 12 37982968408 1584288 1928480 132145 155997 1 ⟨6,11,3,1,1,88156⟩ ⟨10000,27426683524,15483,26842280000,2047762274,14703⟩:=
 single (x:=⟨585454,271336,3975788,650733,11626,9,⟨4423289276476371117684,18562187818496507962,1565185817721649908385⟩⟩) (g:=⟨2341351706294132029212520,294302196,[(67834,83746911),(135668,151412558),(203502,222398935)]⟩) Kq Kq
private theorem ladder_2_0:
  Cover 12 2 37982968408 ⟨6,11,3,1,1,88156⟩ 1584288 1928480:=
 .single (Ladder.step (k:=155997) nc6G Dp Dp Dp (by intro N U h1 h2;omega) row_2_0_0 (
   Ladder.top ne77 Dp Dp Dp Dp row_2_0_1))
private theorem row_2_1_0:
  Window 12 37982968408 1928481 2099851 0 0 0 ⟨6,11,3,1,1,88156⟩ ⟨10000,25294322420,14703,25720502740,0,0⟩:=
 single (x:=⟨548813,269181,2503151,412173,724,0,⟨1246201860499474864205,141810101977446434888,0⟩⟩) (g:=⟨2562869133187871569745844,304768877,[(89727,112900662),(179454,208616862)]⟩) Kq Kq
private theorem row_2_1_1:
  Window 12 37982968408 1928481 2099851 132145 155997 1 ⟨6,11,3,1,1,88156⟩ ⟨10000,27426683524,15483,26842280000,2047762274,14703⟩:=
 single (x:=⟨653697,325257,3975788,739923,14281,7,⟨8315615087451692297511,3903261521721937,2463483520493442061062⟩⟩) (g:=⟨4447855608682388463336358,352172741,[(81314,98176437),(162628,180299340),(243942,265779622)]⟩) Kq Kq
private theorem ladder_2_1:
  Cover 12 2 37982968408 ⟨6,11,3,1,1,88156⟩ 1928481 2099851:=
 .single (Ladder.step (k:=155997) nc6G Dp Dp Dp (by intro N U h1 h2;omega) row_2_1_0 (
   Ladder.top ne77 Dp Dp Dp Dp row_2_1_1))
private theorem row_2_2_0:
  Window 12 37982968408 2099852 2271221 0 0 0 ⟨6,11,3,1,1,88156⟩ ⟨10000,25294322420,14703,25720502740,0,0⟩:=
 single (x:=⟨599720,338423,2474760,450930,773,0,⟨2238660696757076849815,285541940830140567343,0⟩⟩) (g:=⟨5511938053744467653330897,381168628,[(112807,139735616),(225615,260230979)]⟩) Kq Kq
private theorem row_2_2_1:
  Window 12 37982968408 2099852 2271221 132145 155997 1 ⟨6,11,3,1,1,88156⟩ ⟨10000,15857400000,10000,26842280000,2047762274,14703⟩:=
 single (x:=⟨690698,392140,3975788,787638,15330,6,⟨13769390462557052781287,1862896339747633434,3585366742712541489100⟩⟩) (g:=⟨8150100224018618244336780,423935318,[(98035,115963068),(196070,216088320),(294105,319563708)]⟩) Kq Kq
private theorem ladder_2_2:
  Cover 12 2 37982968408 ⟨6,11,3,1,1,88156⟩ 2099852 2271221:=
 .single (Ladder.step (k:=155997) nc6G Dp Dp Dp (by intro N U h1 h2;omega) row_2_2_0 (
   Ladder.top nv5X Dp Dp Dp Dp row_2_2_1))
theorem cover_2:Cover 12 2 37982968408 ⟨6,11,3,1,1,88156⟩ 1584288 2271221:=
 Cover.join ladder_2_0 (Cover.join ladder_2_1 (ladder_2_2))
end Aster71.Swell.Fly18.Fly12
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option maxRecDepth 65000
noncomputable section
namespace Aster71.Swell.Fly18.Fly12
open Contact Disc18
private theorem row_3_0_0:
  Window 12 37982968408 1584288 1928480 0 0 0 ⟨6,11,3,1,1,88156⟩ ⟨10000,26060336568,14746,26294180466,0,0⟩:=
 single (x:=⟨534860,230525,2693511,402951,749,0,⟨930361596760587962063,91756031777583352840,0⟩⟩) (g:=⟨1578788884333521042903900,261964999,[(76841,97763475),(153683,179648668)]⟩) Kq Kq
private theorem row_3_0_1:
  Window 12 37982968408 1584288 1928480 132145 155781 1 ⟨6,11,3,1,1,88156⟩ ⟨10000,29215298580,16135,27303831066,2047762274,14746⟩:=
 single (x:=⟨570182,259901,3975788,594955,9280,9,⟨3395413614058425955026,36091463066504731491,1113268945955849499952⟩⟩) (g:=⟨2249499035800825812187143,282030886,[(86633,101449589),(173267,190411757)]⟩) Kq Kq
private theorem ladder_3_0:
  Cover 12 3 37982968408 ⟨6,11,3,1,1,88156⟩ 1584288 1928480:=
 .single (Ladder.step (k:=155781) nv6z Dp Dp Dp (by intro N U h1 h2;omega) row_3_0_0 (
   Ladder.top nv6v Dp Dp Dp Dp row_3_0_1))
private theorem row_3_1_0:
  Window 12 37982968408 1928481 2099851 0 0 0 ⟨6,11,3,1,1,88156⟩ ⟨10000,25980353268,14703,26294180466,0,0⟩:=
 single (x:=⟨566952,281231,2388585,425062,687,0,⟨1433927177641593325223,167024538275908880829,0⟩⟩) (g:=⟨3019205700029701518797289,318466541,[(93743,118010285),(187487,218010540)]⟩) Kq Kq
private theorem row_3_1_1:
  Window 12 37982968408 1928481 2099851 132145 155997 1 ⟨6,11,3,1,1,88156⟩ ⟨10000,24653413776,13708,27304261401,2047762274,14703⟩:=
 single (x:=⟨637490,322790,3975788,720858,13887,7,⟨7753455514729385522801,3479613043943427482,2301632526335519742526⟩⟩) (g:=⟨4242270219643506315943077,349513144,[(80697,97473610),(161395,178954990),(242092,263779331)]⟩) Kq Kq
private theorem ladder_3_1:
  Cover 12 3 37982968408 ⟨6,11,3,1,1,88156⟩ 1928481 2099851:=
 .single (Ladder.step (k:=155997) ne8a Dp Dp Dp (by intro N U h1 h2;omega) row_3_1_0 (
   Ladder.top ne79 Dp Dp Dp Dp row_3_1_1))
private theorem nz8u:
  Window 12 37982968408 2099852 2271221 0 0 0 ⟨6,11,3,1,1,88156⟩ ⟨10000,25980353268,14703,26294180466,0,0⟩:=
 single (x:=⟨642913,362797,2415988,482098,728,0,⟨2921509862116111064081,379812121497944851461,0⟩⟩) (g:=⟨7302288196678231730141815,409331867,[(120932,150574914),(241864,279700003)]⟩) Kq Kq
private theorem nz8v:
  Window 12 37982968408 2099852 2271221 132145 155997 1 ⟨6,11,3,1,1,88156⟩ ⟨10000,24653413776,13708,27304261401,2047762274,14703⟩:=
 single (x:=⟨622200,351108,3573658,489479,1756,6,⟨3166513873057649905976,306405465482909853216,288724423630849582922⟩⟩) (g:=⟨6149465569153559414371427,388666225,[(117036,137663173),(234072,263065015)]⟩) Kq Kq
private theorem npx8:
  Cover 12 3 37982968408 ⟨6,11,3,1,1,88156⟩ 2099852 2271221:=
 .single (Ladder.step (k:=155997) ne8a Dp Dp Dp (by intro N U h1 h2;omega) nz8u (
   Ladder.top ne79 Dp Dp Dp Dp nz8v))
theorem cover_3:Cover 12 3 37982968408 ⟨6,11,3,1,1,88156⟩ 1584288 2271221:=
 Cover.join ladder_3_0 (Cover.join ladder_3_1 (npx8))
end Aster71.Swell.Fly18.Fly12
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option maxRecDepth 65000
noncomputable section
namespace Aster71.Swell.Fly18.Fly12
open Contact Disc18
private theorem row_4_0_0:
  Window 12 37982968408 1584288 2271221 0 0 0 ⟨6,11,3,1,1,88156⟩ ⟨10000,27201944308,14703,27093835064,0,0⟩:=
 single (x:=⟨606522,268230,2541048,455435,649,0,⟨1570139134236787650764,165975066265528300010,0⟩⟩) (g:=⟨2848390533538224977117638,306231132,[(89410,115324530),(178820,210490158)]⟩) (by decide+kernel) (by decide+kernel)
private theorem row_4_0_1:
  Window 12 37982968408 1584288 2271221 132145 149991 1 ⟨6,11,3,1,1,88156⟩ ⟨10000,27337588000,14488,27765385656,2076009383,14703⟩:=
 single (x:=⟨545899,241421,3998147,454222,2209,13,⟨1464741116655865761520,95491317239705763463,302553034342072227161⟩⟩) (g:=⟨1747171263882954675116411,266719764,[(80473,94910273),(160947,180351416)]⟩) (by decide+kernel) (by decide+kernel)
private theorem ladder_4_0:
  Cover 12 4 37982968408 ⟨6,11,3,1,1,88156⟩ 1584288 2271221:=
 .single (Ladder.step (k:=149991) nv6q Dp Dp Dp (by intro N U h1 h2;omega) row_4_0_0 (
   Ladder.top nv6u Dp Dp Dp Dp row_4_0_1))
theorem cover_4:Cover 12 4 37982968408 ⟨6,11,3,1,1,88156⟩ 1584288 2271221:=
 ladder_4_0
end Aster71.Swell.Fly18.Fly12
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option maxRecDepth 65000
noncomputable section
namespace Aster71.Swell.Fly18.Fly12
open Contact Disc18
private theorem row_5_0_0:
  Window 12 37982968408 1584288 2271221 0 0 0 ⟨6,11,3,1,1,88156⟩ ⟨10000,28085785888,15000,27621609294,0,0⟩:=
 single (x:=⟨491363,234716,2095140,372100,541,0,⟨782029796594075760727,87455320998322436785,0⟩⟩) (g:=⟨1543154744552545603519188,267523319,[(78238,100413826),(156477,183730643)]⟩) (by decide+kernel) (by decide+kernel)
private theorem row_5_0_1:
  Window 12 37982968408 1584288 2271221 132145 149435 1 ⟨6,11,3,1,1,88156⟩ ⟨10000,28766836000,15000,28302348500,2073487042,15000⟩:=
 single (x:=⟨505740,233171,2953436,395770,1038,12,⟨954928548826227239638,85019220353922653608,115710435075080407137⟩⟩) (g:=⟨1504708319255407025056345,261695153,[(77723,95284190),(155447,178352425)]⟩) (by decide+kernel) (by decide+kernel)
private theorem ladder_5_0:
  Cover 12 5 37982968408 ⟨6,11,3,1,1,88156⟩ 1584288 2271221:=
 .single (Ladder.step (k:=149435) nv6f Dp Dp Dp (by intro N U h1 h2;omega) row_5_0_0 (
   Ladder.top nv6k Dp Dp Dp Dp row_5_0_1))
theorem cover_5:Cover 12 5 37982968408 ⟨6,11,3,1,1,88156⟩ 1584288 2271221:=
 ladder_5_0
end Aster71.Swell.Fly18.Fly12
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 60000
noncomputable section
namespace Aster71.Swell.Reach18
open Contact
theorem no7m:High 12 5 38000000000000000 2271221:=by
 refine⟨by decide,by decide+kernel,[⟨7936,4908,8145,174,2272204,224532051328958⟩,⟨7932,4920,8028,165,2281303,225681430861874⟩,⟨6376,3977,6472,133,2308806,95824081333231⟩,⟨4229,2677,4330,89,2345401,19413978209156⟩,⟨7639,4889,7913,163,2413788,215815614151023⟩,⟨7235,4766,7505,149,2515789,189832037482839⟩,⟨7002,4831,7333,141,2661249,191144313891914⟩,⟨6503,4678,6944,129,2885738,164697770179942⟩,⟨6784,4970,5843,47,3031015,208804801491753⟩],?_⟩
 decide+kernel
end Aster71.Swell.Reach18
namespace Aster71.Swell.Flux18
open Contact Fly18 Fly18.Fly12
private theorem nt5z:Fly18.Grant 12 5 38000000000000000 37982968408 ⟨6,11,3,1,1,88156⟩:=by
 refine⟨?_,?_,?_,by decide,by decide,by decide⟩
 · refine⟨by decide,by decide,by decide,by decide,220,3720131,49200,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
theorem nc7A:Bound18 12 5 38000:=by
 apply Fly18.finish Reach18.no7m nt5z
 intro n hn hn'
 interval_cases n
 · exact cover_2
 · exact cover_3
 · exact cover_4
 · exact cover_5
end Aster71.Swell.Flux18
end
end
