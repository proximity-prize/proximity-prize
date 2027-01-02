import ProximityPrize.SubmissionBinaryLower.GroupOfCubicCaseS36410
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedTailInterpolation6407
set_option Elab.async false
set_option linter.all false
section UnitGroupOfBetaKernelGroupedTail
section
namespace ProximityPrize.SubmissionBinaryLower.uACw
open Polynomial ubi ubw ucq uzn
open ubl
open up5
open udD ukA umb utP ecK
open uiw BCHKSSubstitutionVanish
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 2000000
local notation (priority:=high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Poly" => ContactPoly (Polynomial Fld)
lemma hFA
  (o s:Idx->Fld) {d:ℕ} (n:d=1\/d=2)
  {F:ContactPoly (Polynomial Fld)} (g:Irreducible F) (e:F.natDegree=1)
  (wd:wdeg wY F<=10346146) (O: ∀ k j i,(((F.coeff k).coeff j).coeff i).natDegree<=468)
  (G:contactDeriv F≠0)
  (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (I: ∀ z∈S,evalContact (ubu F z) (P z)=0)
  (J: ∀ z∈S,A<=(Az z).card)
  (D: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=o i+z^d*s i)
  (V: ∀ z∈S,ut3 o s (Az z)):
  (S.card:ℚ)<=(10000000000000:ℚ):=by
 classical
 have H:1<=wY:=by norm_num[wY]
 have K: ¬ F∣contactDeriv F:=by rw[uAdu wY H g.ne_zero];exact G
 let t:=(contactDeriv F).natDegree
 have wb:t<=2:=by
  rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro k hk
  rw[uhv]
  have wf:F.coeff k=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have wg:F.coeff (k-1)=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp only[wf,wg,dXBi_zero,Polynomial.derivative_zero,ite_self,add_zero]
 let c:BiPoly (Polynomial Fld):=Polynomial.resultant F (contactDeriv F) 1 t
 have f:c≠0:=by
  have m:F.IsPrimitive:=g.isPrimitive (by omega)
  let ι:BiPoly (Polynomial Fld) →+* FractionRing (BiPoly (Polynomial Fld)):=
   algebraMap (BiPoly (Polynomial Fld)) (FractionRing (BiPoly (Polynomial Fld)))
  have wa:Function.Injective ι:=
   IsFractionRing.injective (BiPoly (Polynomial Fld)) (FractionRing (BiPoly (Polynomial Fld)))
  have l:Irreducible (F.map ι):=m.irreducible_iff_irreducible_map_fraction_map.mp g
  have E: ¬ F.map ι∣(contactDeriv F).map ι:=fun h=>
   K (m.dvd_of_fraction_map_dvd_fraction_map h)
  have W:IsCoprime (F.map ι) ((contactDeriv F).map ι):=by
   refine EuclideanDomain.isCoprime_of_dvd (x:=F.map ι) (y:=(contactDeriv F).map ι) (fun h=> l.ne_zero h.1) ?_
   intro p hp _ wj wi
   rcases wj with ⟨q,hq⟩
   rcases l.isUnit_or_isUnit hq with hu | wk
   ·exact hp hu
   ·rcases wk with ⟨u,hu⟩
    have C:F.map ι∣p:=⟨(u⁻¹:_),by rw[hq,<- hu,mul_assoc,Units.mul_inv,mul_one]⟩
    exact E (C.trans wi)
  intro h0
  have L:Polynomial.resultant (F.map ι) ((contactDeriv F).map ι)
    (F.map ι).natDegree ((contactDeriv F).map ι).natDegree=0:=by
   rw[Polynomial.natDegree_map_eq_of_injective wa,Polynomial.natDegree_map_eq_of_injective wa,
    Polynomial.resultant_map_map,e,show Polynomial.resultant F (contactDeriv F) 1 t=0 from h0,map_zero]
  exact Polynomial.resultant_ne_zero _ _ W L
 have v:c.natDegree<=36:=by
  have T:wdeg wY (contactDeriv F)<=10346146:=by
   have h1:=uAnR wY H F G;omega
  have b: ∀ (Q:ContactPoly (Polynomial Fld)),wdeg wY Q<=10346146 -> ∀ k,(Q.coeff k).natDegree<=12:=by
   intro Q we k
   by_cases hk:Q.coeff k=0
   ·simp[hk]
   ·have h1:=u5x we k
    have h2:=uu2 wY (Q.coeff k) hk
    have wh:=h2.trans h1
    have hw:wY=1048575:=rfl
    rw[hw] at wh;omega
  unfold c Polynomial.resultant
  rw[Matrix.det_apply]
  refine(Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=> ?_)
  dsimp only[Function.comp_apply]
  have M: ∀ (u:ℤˣ) (p:BiPoly (Polynomial Fld)),(u • p).natDegree<=p.natDegree:=fun u p=> by
   rw[Units.smul_def];rcases Int.units_eq_one_or u with rfl | rfl<;>simp
  refine(M _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc
   ∑ i:Fin (1+t),(Polynomial.sylvester F (contactDeriv F) 1 t (σ i) i).natDegree
    <= ∑ _i:Fin (1+t),12:=by
     apply Finset.sum_le_sum;intro i _
     simp only[Polynomial.sylvester,Matrix.of_apply]
     refine Fin.addCases (fun r=> ?_) (fun r=> ?_) i
     ·simp only[Fin.addCases_left];split_ifs
      ·exact b _ T _
      ·simp
     ·simp only[Fin.addCases_right];split_ifs
      ·exact b F wd _
      ·simp
   _=(1+t)*12:=by simp
   _<=36:=by omega
 have w: ∀ j a,((c.coeff j).coeff a).natDegree<=1404:=fun j a=>
  (luQ F (contactDeriv F) 1 t 468 O (luP O) j a).trans
   (by omega)
 have B: ∀ z∈S,triEval c z (P z)=0:=by
  intro z hz
  have R:=I z hz
  have wc:evalContact (ubu (contactDeriv F) z) (P z)=0:=by
   rw[lMK,uAdz,R,Polynomial.derivative_zero]
  exact uxP F (contactDeriv F) 1 t (le_of_eq e) le_rfl (by omega) z (P z) R wc
 have U:=un4 o s d (by rcases n with rfl | rfl<;>omega)
  c 36 1404 f v w S P Az hP B J D V
 refine U.trans (max_le (by norm_num) ?_)
 rcases n with rfl | rfl<;>(unfold uhQ;norm_num[N,wY,A])
def dt7 (a b:ℕ):Prop:=
 ∀ (u₀ u₁:Idx->Fld) (q:ℕ),(q=1\/q=2) -> ∀ (F:ContactPoly (Polynomial Fld)),
  Irreducible F->contactDeriv F=0->F.natDegree=1 ->
  wdeg wY F<=20692293->(q=2->wdeg wY F<=10346146)->wYZ q F<=468 ->
  ∀ (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx),
   (∀ z∈S,(P z).natDegree<=wY)->(∀ z∈S,evalContact (ubu F z) (P z)=0) ->
   (∀ z∈S,A<=(Az z).card) ->
   (∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) ->
   (∀ z∈S,ut3 u₀ u₁ (Az z))->(S.card:ℚ)<=(if q=1 then a else b)
lemma lvo {wh l:ℕ}
  (wN:dt7 wh l) (wu:10000000000000<=l)
  (wi wj:Idx->Fld) {F:ContactPoly (Polynomial Fld)}
  (hD:contactDeriv F=0) (wy:F.natDegree=2) (wG:F.coeff 1=0)
  (xl:wdeg wY F<=20692293) (w5:wYZ 1 F<=468)
  (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (wS: ∀ z∈S,evalContact (ubu F z) (P z)=0)
  (wm: ∀ z∈S,A<=(Az z).card)
  (wc: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=wi i+z*wj i)
  (wE: ∀ z∈S,ut3 wi wj (Az z)):
  (S.card:ℚ)<=((l+1000000000000:ℕ):ℚ):=by
 classical
 have y: ∀ g:BiPoly (Polynomial Fld),g.derivative=0 -> ∀ j,j % 2=1->g.coeff j=0:=by
  intro g hg j hj
  have J:=congrArg (fun p:BiPoly (Polynomial Fld)=> p.coeff (j-1)) hg
  rw[Polynomial.coeff_derivative,Polynomial.coeff_zero] at J
  have xt:j-1+1=j:=by omega
  have xk:(2:Polynomial (Polynomial Fld))=0:=CharTwo.two_eq_zero
  have U:((j-1:ℕ):Polynomial (Polynomial Fld))+1=1:=by
   have:((j-1:ℕ):Polynomial (Polynomial Fld))=0:=by
    rw[show j-1=2*((j-1)/2) by omega];push_cast;rw[xk,zero_mul]
   rw[this,zero_add]
  rw[xt,U,mul_one] at J;exact J
 have wF: ∀ j,j % 2=1->(F.coeff 0).coeff j=0:=by
  apply y
  have M:=congrArg (fun Q:ContactPoly (Polynomial Fld)=> Q.coeff 1) hD
  rw[uhv,Polynomial.coeff_zero] at M
  simp only[one_ne_zero, ↓reduceIte,show (1:ℕ)-1=0 by rfl,wG,dXBi_zero,zero_add] at M
  exact M
 have wM: ∀ j,j % 2=1->(F.coeff 2).coeff j=0:=by
  apply y
  have h3:=congrArg (fun Q:ContactPoly (Polynomial Fld)=> Q.coeff 3) hD
  rw[uhv,Polynomial.coeff_zero] at h3
  have xo:F.coeff 3=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp only[show (3:ℕ)≠0 by omega, ↓reduceIte,show (3:ℕ)-1=2 by rfl,xo,dXBi_zero,zero_add] at h3
  exact h3
 have wC: ∀ k j i,i % 2=1->(((F.coeff k).coeff j).coeff i)=0:=by
  intro k j i hi
  rcases(show k=0\/k=1\/k=2\/3<=k by omega) with rfl | rfl | rfl | w9
  ·have J:=congrArg (fun Q:ContactPoly (Polynomial Fld)=> ((Q.coeff 0).coeff j).coeff (i-1)) hD
   rw[uhv,Polynomial.coeff_zero,Polynomial.coeff_zero,Polynomial.coeff_zero] at J
   simp only[↓reduceIte,add_zero,coeff_dXBi,Polynomial.coeff_derivative] at J
   have wV:i-1+1=i:=by omega
   have wQ:(2:Polynomial Fld)=0:=CharTwo.two_eq_zero
   have U:((i-1:ℕ):Polynomial Fld)+1=1:=by
    have:((i-1:ℕ):Polynomial Fld)=0:=by
     rw[show i-1=2*((i-1)/2) by omega];push_cast;rw[wQ,zero_mul]
    rw[this,zero_add]
   rw[wV,U,mul_one] at J;exact J
  ·rw[wG];simp
  ·have wI:=congrArg (fun Q:ContactPoly (Polynomial Fld)=> ((Q.coeff 2).coeff j).coeff (i-1)) hD
   rw[uhv] at wI
   simp only[show (2:ℕ)≠0 by omega, ↓reduceIte,show (2:ℕ)-1=1 by rfl,wG,
    Polynomial.derivative_zero,add_zero,Polynomial.coeff_zero,coeff_dXBi,
    Polynomial.coeff_derivative] at wI
   have wV:i-1+1=i:=by omega
   have wQ:(2:Polynomial Fld)=0:=CharTwo.two_eq_zero
   have U:((i-1:ℕ):Polynomial Fld)+1=1:=by
    have:((i-1:ℕ):Polynomial Fld)=0:=by
     rw[show i-1=2*((i-1)/2) by omega];push_cast;rw[wQ,zero_mul]
    rw[this,zero_add]
   rw[wV,U,mul_one] at wI;exact wI
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=F) (by omega)];simp
 have wD: ∀ k j,j % 2=1->(F.coeff k).coeff j=0:=by
  intro k j hj
  rcases(show k=0\/k=1\/k=2\/3<=k by omega) with rfl | rfl | rfl | w9
  ·exact wF j hj
  ·rw[wG];simp
  ·exact wM j hj
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=F) (by omega)];simp
 have L:Function.Surjective (frobenius Fld 2):=
  Finite.surjective_of_injective (frobenius_inj Fld 2)
 let wd (a:Fld):Fld:=Classical.choose (L a)
 have R: ∀ a:Fld,(wd a)^2=a:=fun a=> Classical.choose_spec (L a)
 have wp:Function.Injective wd:=fun a b xm=> by
  rw[<- R a,<- R b,xm]
 let wq (p:Polynomial Fld):Polynomial Fld:=
  ∑ t∈Finset.range (p.natDegree+1),Polynomial.monomial t (wd (p.coeff t))
 have wo: ∀ p:Polynomial Fld,(wq p)^2=p.comp (X^2):=by
  intro p
  dsimp only[wq];rw[sum_pow_char 2]
  apply Polynomial.ext;intro m;rw[udi]
  by_cases hm:m % 2=0
  ·rw[show m=2*(m/2) by omega,utY]
   by_cases xv:m/2<p.natDegree+1
   ·rw[Finset.sum_eq_single (m/2)]
    ·rw[sq,Polynomial.monomial_mul_monomial,<- sq,R,show m/2+m/2=2*(m/2) by omega,
      Polynomial.coeff_monomial_same]
    ·intro t _ xb;rw[sq,Polynomial.monomial_mul_monomial]
     simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show t+t≠2*(m/2) by omega)]
    ·intro h;exact absurd (Finset.mem_range.mpr xv) h
   ·rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    intro t ht;rw[sq,Polynomial.monomial_mul_monomial]
    simp only[Polynomial.coeff_monomial,Finsupp.single_apply,
     if_neg (show t+t≠2*(m/2) by have:=Finset.mem_range.mp ht;omega)]
  ·rw[show m=2*(m/2)+1 by omega,uvd]
   apply Finset.sum_eq_zero;intro t _
   rw[sq,Polynomial.monomial_mul_monomial]
   simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show t+t≠2*(m/2)+1 by omega)]
 let u (g:BiPoly (Polynomial Fld)):BiPoly (Polynomial Fld):=
  ∑ j∈Finset.range (g.natDegree/2+1),Polynomial.monomial j
   (∑ i∈Finset.range ((g.coeff (2*j)).natDegree/2+1),
    Polynomial.monomial i (wq ((g.coeff (2*j)).coeff (2*i))))
 have V: ∀ g:BiPoly (Polynomial Fld),
   (∀ j,j % 2=1->g.coeff j=0)->(∀ j i,i % 2=1->(g.coeff j).coeff i=0) ->
   (u g)^2=g.map (Polynomial.mapRingHom (Polynomial.compRingHom (X^2))):=by
  intro g xq xp
  dsimp only[u];rw[sum_pow_char 2]
  apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
  rw[udi,udi,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
   Polynomial.coeff_map,Polynomial.coe_compRingHom]
  by_cases hj:j % 2=0
  ·by_cases wX:j/2<g.natDegree/2+1
   ·rw[Finset.sum_eq_single (j/2)]
    ·rw[sq,Polynomial.monomial_mul_monomial,<- sq,sum_pow_char 2,show j/2+j/2=j by omega,
      Polynomial.coeff_monomial_same,udi,show 2*(j/2)=j by omega]
     by_cases hi:i % 2=0
     ·by_cases wW:i/2<(g.coeff j).natDegree/2+1
      ·rw[Finset.sum_eq_single (i/2)]
       ·rw[sq,Polynomial.monomial_mul_monomial,<- sq,wo,show i/2+i/2=i by omega,
         show 2*(i/2)=i by omega,Polynomial.coeff_monomial_same]
       ·intro i' _ xb;rw[sq,Polynomial.monomial_mul_monomial]
        simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show i'+i'≠i by omega)]
       ·intro h;exact absurd (Finset.mem_range.mpr wW) h
      ·rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)];simp only[Polynomial.zero_comp]
       intro i' xr;rw[sq,Polynomial.monomial_mul_monomial]
       simp only[Polynomial.coeff_monomial,Finsupp.single_apply,
        if_neg (show i'+i'≠i by have:=Finset.mem_range.mp xr;omega)]
     ·rw[Finset.sum_eq_zero,xp j i (by omega)];simp only[Polynomial.zero_comp]
      intro i' _;rw[sq,Polynomial.monomial_mul_monomial]
      simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show i'+i'≠i by omega)]
    ·intro j' _ xb
     rw[sq,Polynomial.monomial_mul_monomial]
     simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show j'+j'≠j by omega),Polynomial.coeff_zero]
    ·intro h;exact absurd (Finset.mem_range.mpr wX) h
   ·rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (p:=g) (by omega),Polynomial.coeff_zero];simp only[Polynomial.zero_comp]
    intro j' xs;rw[sq,Polynomial.monomial_mul_monomial]
    simp only[Polynomial.coeff_monomial,Finsupp.single_apply,
     if_neg (show j'+j'≠j by have:=Finset.mem_range.mp xs;omega),Polynomial.coeff_zero]
  ·rw[Finset.sum_eq_zero,xq j (by omega),Polynomial.coeff_zero];simp only[Polynomial.zero_comp]
   intro j' _;rw[sq,Polynomial.monomial_mul_monomial]
   simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show j'+j'≠j by omega),Polynomial.coeff_zero]
 let H:ContactPoly (Polynomial Fld):=Polynomial.C (u (F.coeff 0))+Polynomial.C (u (F.coeff 2))*Polynomial.X
 let F2:ContactPoly (Polynomial Fld):=
  F.map (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.compRingHom (X^2))))
 have T:F2=H^2:=by
  have xj:(2:ContactPoly (Polynomial Fld))=0:=CharTwo.two_eq_zero
  have xx:H^2=Polynomial.C ((u (F.coeff 0))^2)+Polynomial.C ((u (F.coeff 2))^2)*Polynomial.X^2:=by
   dsimp only[H];rw[map_pow,map_pow]
   linear_combination (Polynomial.C (u (F.coeff 0))*Polynomial.C (u (F.coeff 2))*Polynomial.X)*xj
  rw[xx,V (F.coeff 0) (wD 0) (wC 0),V (F.coeff 2) (wD 2) (wC 2)]
  apply Polynomial.ext;intro k
  rw[Polynomial.coeff_map,Polynomial.coe_mapRingHom]
  rcases(show k=0\/k=1\/k=2\/3<=k by omega) with rfl | rfl | rfl | w9
  ·simp[Polynomial.coeff_C_mul_X_pow]
  ·simp[wG,Polynomial.coeff_C_mul_X_pow]
  ·simp[Polynomial.coeff_C_mul_X_pow]
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Polynomial.map_zero,
    Polynomial.coeff_add,Polynomial.coeff_C,if_neg (by omega),zero_add,
    Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
 have w2:F≠0:=fun J=> by rw[J,Polynomial.natDegree_zero] at wy;omega
 have wJ:F2≠0:=by
  have wH:Function.Injective (Polynomial.compRingHom (X^2:Polynomial Fld)):=
   fun p q h=> by
    have xe:(p-q).comp (X^2)=0:=by rw[sub_comp,sub_eq_zero];exact h
    exact sub_eq_zero.mp ((uhb (p-q)).mp xe)
  exact(Polynomial.map_ne_zero_iff (Polynomial.map_injective _ (Polynomial.map_injective _ wH))).mpr w2
 have D:H≠0:=fun J=> wJ (by rw[T,J,zero_pow (by norm_num)])
 have wK:H.natDegree=1:=by
  have wx:F2.natDegree=2:=by
   have wH:Function.Injective (Polynomial.compRingHom (X^2:Polynomial Fld)):=
    fun p q h=> sub_eq_zero.mp ((uhb (p-q)).mp (by rw[sub_comp,sub_eq_zero];exact h))
   rw[<- wy]
   exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ (Polynomial.map_injective _ wH)) F
  have M:=Polynomial.natDegree_mul D D
  rw[<- sq,<- T,wx] at M;omega
 have w4:wdeg wY H<=10346146:=by
  have w1:wdeg wY F2<=20692293:=by
   rw[ug4];intro k j i xw
   have xc:((F.coeff k).coeff j).coeff i≠0:=fun h=> xw (by simp[F2,h])
   exact(ug4 wY _ F).mp xl k j i xc
  have xa:=wdeg_mul wY D D
  rw[<- sq,<- T] at xa
  omega
 have xh:wYZ 2 H<=468:=leL T w5
 let SW:Finset Fld:=S.image wd
 let PW:Fld->Polynomial Fld:=fun w=> P (w^2)
 let wP:Fld->Finset Idx:=fun w=> Az (w^2)
 have wt:SW.card=S.card:=Finset.card_image_of_injective S wp
 have c: ∀ w∈SW,w^2∈S:=by
  intro w hw;rcases Finset.mem_image.mp hw with ⟨z,hz,rfl⟩;rwa [R]
 have wL: ∀ w∈SW,evalContact (ubu H w) (PW w)=0:=by
  intro w hw
  have xg:w^2∈S:=c w hw
  have w7:ubu F2 w=ubu F (w^2):=by
   apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
   simp only[F2,ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
    Polynomial.coe_evalRingHom,Polynomial.coe_compRingHom,Polynomial.eval_comp,
    Polynomial.eval_pow,Polynomial.eval_X]
  have xd:(evalContact (ubu H w) (PW w))^2=0:=by
   have M:(evalContact (ubu H w) (PW w))^2=evalContact (ubu (H^2) w) (PW w):=by
    rw[sq,<- upN,show ubu H w*ubu H w=ubu (H^2) w from by
     unfold ubu;rw[sq,Polynomial.map_mul]]
   rw[M,<- T,w7]
   exact wS (w^2) xg
  exact sq_eq_zero_iff.mp xd
 let ww:=UniqueFactorizationMonoid.normalizedFactors H
 let r:=ww.filter fun G=> G.natDegree=0
 let d:=ww.filter fun G=> 1<=G.natDegree
 have wb:ww=r+d:=by
  ext G;simp only[r,d,Multiset.count_add,Multiset.count_filter]
  by_cases J:G.natDegree=0
  ·simp[J]
  ·simp[J,show 1<=G.natDegree by omega]
 obtain⟨uH,xz⟩:=UniqueFactorizationMonoid.prod_normalizedFactors (a:=H) D
 have O:r.prod*d.prod*(uH:ContactPoly (Polynomial Fld))=H:=by
  rw[<- Multiset.prod_add,<- wb];exact xz
 have I:r.prod.natDegree=0:=by
  have w8: ∀ m:Multiset (ContactPoly (Polynomial Fld)),(∀ G∈m,G.natDegree=0)->m.prod.natDegree=0:=by
   intro m;induction m using Multiset.induction_on with
   | empty=> intro _;simp
   | cons a s ih=>
     intro h;rw[Multiset.prod_cons]
     exact Nat.eq_zero_of_le_zero (Polynomial.natDegree_mul_le.trans
      (by rw[h a (Multiset.mem_cons_self a s),ih (fun x hx=> h x (Multiset.mem_cons_of_mem hx))]))
  exact w8 r fun G hG=> (Multiset.mem_filter.mp hG).2
 let G0:BiPoly (Polynomial Fld):=r.prod.coeff 0
 have o:r.prod=Polynomial.C G0:=Polynomial.eq_C_of_natDegree_eq_zero I
 have f:G0≠0:=fun J=> D (by rw[<- O,o,J,map_zero,zero_mul,zero_mul])
 have wg:d.prod≠0:=fun J=> D (by rw[<- O,J,mul_zero,zero_mul])
 have K:d.prod.natDegree=1:=by
  have xy:(uH:ContactPoly (Polynomial Fld)).natDegree=0:=Polynomial.natDegree_eq_zero_of_isUnit uH.isUnit
  have M:(r.prod*d.prod*(uH:ContactPoly (Polynomial Fld))).natDegree=d.prod.natDegree:=by
   rw[Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr f |> fun h=> o ▸ h) wg) uH.ne_zero,
    Polynomial.natDegree_mul (o ▸ Polynomial.C_ne_zero.mpr f) wg,I,xy,zero_add,add_zero]
  rw[O,wK] at M;exact M.symm
 have W:d.card=1:=by
  have xA:1<=d.card:=by
   by_contra J;have he:d=0:=Multiset.card_eq_zero.mp (by omega)
   rw[he,Multiset.prod_zero,Polynomial.natDegree_one] at K;omega
  have xB:d.card<=d.prod.natDegree:=by
   have xf: ∀ m:Multiset (ContactPoly (Polynomial Fld)),(∀ G∈m,Irreducible G/\1<=G.natDegree) ->
     m.card<=m.prod.natDegree:=by
    intro m;induction m using Multiset.induction_on with
    | empty=> intro _;simp
    | cons a s ih=>
      intro h
      have ha:=h a (Multiset.mem_cons_self a s)
      have hs: ∀ x∈s,Irreducible x/\1<=x.natDegree:=fun x hx=> h x (Multiset.mem_cons_of_mem hx)
      have wZ:s.prod≠0:=Multiset.prod_ne_zero (s:=s) fun J=> (hs 0 J).1.ne_zero rfl
      rw[Multiset.card_cons,Multiset.prod_cons,Polynomial.natDegree_mul ha.1.ne_zero wZ]
      have:=ih hs;omega
   exact xf d fun G hG=> ⟨UniqueFactorizationMonoid.irreducible_of_normalized_factor G
    (Multiset.mem_filter.mp hG).1,(Multiset.mem_filter.mp hG).2⟩
  omega
 obtain⟨H1,E⟩:=Multiset.card_eq_one.mp W
 have wB:H1∈d:=by rw[E];exact Multiset.mem_singleton_self H1
 have n:Irreducible H1:=UniqueFactorizationMonoid.irreducible_of_normalized_factor H1 (Multiset.mem_filter.mp wB).1
 have we:H1.natDegree=1:=by simpa [E] using K
 have e:Polynomial.C G0*H1*(uH:ContactPoly (Polynomial Fld))=H:=by
  simpa [o,E] using O
 let wv:=SW.filter fun w=> triEval G0 w (PW w)=0
 let wr:=SW.filter fun w=> evalContact (ubu H1 w) (PW w)=0
 have wl:SW ⊆ wv ∪ wr:=by
  intro w hw
  have J:=wL w hw
  rw[<- e] at J
  have wn: ∀ A B:ContactPoly (Polynomial Fld),ubu (A*B) w=ubu A w*ubu B w:=
   fun A B=> by unfold ubu;exact Polynomial.map_mul _
  rw[wn,wn,upN,upN] at J
  have w0:evalContact (ubu (uH:ContactPoly (Polynomial Fld)) w) (PW w)≠0:=by
   rcases uH.isUnit with ⟨v,hv⟩;intro xi
   have M:=congrArg (fun q=> evalContact (ubu q w) (PW w)) v.mul_inv
   rw[wn,upN,hv,xi,zero_mul] at M
   have:evalContact (ubu (1:ContactPoly (Polynomial Fld)) w) (PW w)=1:=by
    unfold ubu evalContact;simp
   rw[this] at M;exact one_ne_zero M.symm
  rcases mul_eq_zero.mp ((mul_eq_zero.mp J).resolve_right w0) with hG | w3
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw,by simpa [ubu,evalContact,triEval] using hG⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw,w3⟩)
 have ws:wdeg wY (Polynomial.C G0)<=10346146:=by
  have M:=wdeg_mul wY (Polynomial.C_ne_zero.mpr f) (mul_ne_zero n.ne_zero uH.ne_zero)
  rw[<- mul_assoc,e] at M;omega
 have wz:G0.natDegree<=9:=by
  have M:agy wY G0<=10346146:=by simpa using u5x ws 0
  have h2:=uu2 wY G0 f
  have xu:=h2.trans M
  have hw:wY=1048575:=rfl
  rw[hw] at xu;omega
 have wA:wYZ 2 (Polynomial.C G0)<=468:=by
  have M:=bPY 2 (Polynomial.C_ne_zero.mpr f) (mul_ne_zero n.ne_zero uH.ne_zero)
  rw[<- mul_assoc,e] at M;omega
 have wT:(wv.card:ℚ)<=(1000000000000:ℚ):=by
  have w6:=un4 wi wj 2 (by omega) G0 9 468 f wz
   (fun j a=> by simpa only[Polynomial.coeff_C_zero] using unG wA 0 j a) wv PW wP
   (fun w hw=> hP (w^2) (c w (Finset.mem_filter.mp hw).1))
   (fun w hw=> (Finset.mem_filter.mp hw).2)
   (fun w hw=> wm (w^2) (c w (Finset.mem_filter.mp hw).1))
   (fun w hw i hi=> (wc (w^2) (c w (Finset.mem_filter.mp hw).1) i).mp hi)
   (fun w hw=> wE (w^2) (c w (Finset.mem_filter.mp hw).1))
  refine w6.trans (max_le (by norm_num) ?_)
  unfold uhQ;norm_num[N,wY,A]
 have wa:wdeg wY H1<=10346146:=by
  have M:=wdeg_mul wY n.ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr f) uH.ne_zero)
  have wR:H1*(Polynomial.C G0*(uH:ContactPoly (Polynomial Fld)))=H:=by rw[<- e];ring
  rw[wR] at M;omega
 have wf:wYZ 2 H1<=468:=by
  have M:=bPY 2 n.ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr f) uH.ne_zero)
  have wR:H1*(Polynomial.C G0*(uH:ContactPoly (Polynomial Fld)))=H:=by rw[<- e];ring
  rw[wR] at M;omega
 have wk:(wr.card:ℚ)<=((l:ℕ):ℚ):=by
  by_cases wO:contactDeriv H1=0
  ·simpa using wN wi wj 2 (Or.inr rfl) H1 n wO we (by omega) (fun _=> wa) wf
    wr PW wP (fun w hw=> hP (w^2) (c w (Finset.mem_filter.mp hw).1))
    (fun w hw=> (Finset.mem_filter.mp hw).2)
    (fun w hw=> wm (w^2) (c w (Finset.mem_filter.mp hw).1))
    (fun w hw i=> wc (w^2) (c w (Finset.mem_filter.mp hw).1) i)
    (fun w hw=> wE (w^2) (c w (Finset.mem_filter.mp hw).1))
  ·have xn:=hFA wi wj (Or.inr rfl) n we wa
    (fun k j i=> unG wf k j i) wO wr PW wP
    (fun w hw=> hP (w^2) (c w (Finset.mem_filter.mp hw).1))
    (fun w hw=> (Finset.mem_filter.mp hw).2)
    (fun w hw=> wm (w^2) (c w (Finset.mem_filter.mp hw).1))
    (fun w hw i hi=> (wc (w^2) (c w (Finset.mem_filter.mp hw).1) i).mp hi)
    (fun w hw=> wE (w^2) (c w (Finset.mem_filter.mp hw).1))
   exact xn.trans (by exact_mod_cast wu)
 have wU:S.card<=wv.card+wr.card:=by
  rw[<- wt];exact(Finset.card_le_card wl).trans (Finset.card_union_le _ _)
 have xC:(S.card:ℚ)<=(wv.card:ℚ)+(wr.card:ℚ):=by exact_mod_cast wU
 push_cast at wk ⊢;linarith
lemma eh7 {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  [UniqueFactorizationMonoid (ContactPoly R)]
  {Q F:ContactPoly R} (c:contactDeriv Q=0) (d:Irreducible F)
  (a:F∣Q) (b:contactDeriv F≠0):F^2∣Q:=by
 obtain⟨G,rfl⟩:=a
 have g:Prime F:=UniqueFactorizationMonoid.irreducible_iff_prime.mp d
 have f: ¬ F∣contactDeriv F:=by
  rw[uAdu 1 (by decide) d.ne_zero]
  exact b
 rw[urS] at c
 have e:F∣contactDeriv F*G:=by
  refine⟨contactDeriv G, ?_⟩
  calc
   contactDeriv F*G =
     contactDeriv F*G+(F*contactDeriv G+F*contactDeriv G):=by
    rw[CharTwo.add_self_eq_zero,add_zero]
   _=(contactDeriv F*G+F*contactDeriv G)+F*contactDeriv G:=(add_assoc _ _ _).symm
   _=F*contactDeriv G:=by rw[c,zero_add]
 obtain⟨H,rfl⟩:=(g.dvd_or_dvd e).resolve_left f
 exact⟨H,by rw[sq,mul_assoc]⟩
lemma l4N
  {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  [UniqueFactorizationMonoid (ContactPoly R)]
  {Q F:ContactPoly R} (k:Q≠0) (f:Q.natDegree<=3) (j:contactDeriv Q=0)
  (d:Irreducible F) (a:F∣Q) (g:1<=F.natDegree)
  (c:contactDeriv F≠0):F.natDegree=1:=by
 obtain⟨G,e⟩:=eh7 j d a c
 have l:G≠0:=fun h=> k (by rw[e,h,mul_zero])
 have b:=natDegree_mul (pow_ne_zero 2 d.ne_zero) l
 rw[natDegree_pow,<- e] at b
 omega
def QuadraticCount (a:ℕ):Prop:=
 ∀ (u₀ u₁:Idx->Fld) (F:Poly),Irreducible F->contactDeriv F=0 ->
  F.natDegree=2->F.coeff 1≠0->wdeg wY F<=20692293->wYZ 1 F<=195 ->
  ∀ (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx),
   (∀ z∈S,(P z).natDegree<=wY/\A<=(Az z).card/\ut3 u₀ u₁ (Az z)) ->
   (∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) ->
   (∀ z∈S,evalContact (ubu F z) (P z)=0)->S.card<=a
def CubicCount (a:ℕ):Prop:=
 ∀ (u₀ u₁:Idx->Fld) (F:Poly),Irreducible F->contactDeriv F=0 ->
  F.natDegree=3->wdeg wY F<=20692293->wYZ 1 F<=195 ->
  ∀ (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx),
   (∀ z∈S,(P z).natDegree<=wY/\A<=(Az z).card/\ut3 u₀ u₁ (Az z)) ->
   (∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) ->
   (∀ z∈S,evalContact (ubu F z) (P z)=0)->S.card<=a
noncomputable def bFX (a b d c:ℕ) (F:Poly):ℕ:=by
 classical
 exact if F.natDegree=1 then a
  else if F.natDegree=2 then
   if F.coeff 1=0 then b+1000000000000 else d
  else c
def fAe (a b d c:ℕ):Prop:=
 ∀ (u₀ u₁:Idx->Fld) (Q F:Poly),Q≠0->contactDeriv Q=0 ->
  Q.natDegree<=3->wdeg wY Q<=20692293->wYZ 1 Q<=195 ->
  F∣Q->Irreducible F->1<=F.natDegree ->
  ∀ (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx),
   (∀ z∈S,(P z).natDegree<=wY/\A<=(Az z).card/\ut3 u₀ u₁ (Az z)) ->
   (∀ z∈S,∀ i:Idx,i∈Az z ↔
    (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) ->
   (∀ z∈S,evalContact (ubu F z) (P z)=0) ->
   S.card<=bFX a b d c F
lemma lKB {b c p j:ℕ}
  (e:dt7 b c)
  (f:QuadraticCount p) (n:CubicCount j)
  (q:10000000000000<=b) (r:10000000000000<=c):
  fAe b c p j:=by
 intro k l Q F L A w R T C a D S P x B g u
 obtain⟨G,E⟩:=C
 have M:G≠0:=fun hz=> L (by rw[E,hz,mul_zero])
 have W:=natDegree_mul a.ne_zero M
 have hw:=wdeg_mul wY a.ne_zero M
 have hz:=bPY 1 a.ne_zero M
 rw[<- E] at W hw hz
 have I:wdeg wY F<=20692293:=by omega
 have K:wYZ 1 F<=468:=by omega
 have o: ∀ z∈S,∀ i,i∈x z ↔
   (P z).eval (BinaryIRSProfile.domain i)=k i+z^1*l i:=by
  simpa only[pow_one] using g
 have t:=fun z h=> (B z h).1
 have m:=fun z h=> (B z h).2.1
 have s:=fun z h=> (B z h).2.2
 by_cases v:contactDeriv F=0
 ·rcases(show F.natDegree=1\/F.natDegree=2\/F.natDegree=3 by omega) with d | d | d
  ·have y:=e k l 1 (Or.inl rfl) F a v d I (by intro h;omega) K
    S P x t u m o s
   simp only[bFX,d,if_pos rfl] at ⊢ y
   exact_mod_cast y
  ·by_cases J:F.coeff 1=0
   ·have y:=lvo e r k l v d J I K
     S P x t u m g s
    simp[bFX,d,J]
    exact_mod_cast y
   ·simpa [bFX,d,J] using
     f k l F a v d J I (by omega) S P x B g u
  ·simpa [bFX,d] using n k l F a v d I (by omega) S P x B g u
 ·have d:=l4N L w A a ⟨G,E⟩ D v
  obtain⟨H,O⟩:=eh7 A a ⟨G,E⟩ v
  have V:H≠0:=fun h=> L (by rw[O,h,mul_zero])
  have N:=wdeg_mul wY (pow_ne_zero 2 a.ne_zero) V
  rw[<- O,sq,wdeg_mul wY a.ne_zero a.ne_zero] at N
  have y:=hFA k l (Or.inl rfl) a d (by omega)
   (unG K) v S P x t u m
   (fun z h i U=> (o z h i).mp U) s
  simp[bFX,d]
  exact(show S.card<=10000000000000 by exact_mod_cast y).trans q
end ProximityPrize.SubmissionBinaryLower.uACw
section
open Lean Elab Command
namespace ProximityPrize.SubmissionBinaryLower.dgY
open Polynomial ubi utQ uwO
open urL ecL BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 2000000
local notation (priority:=high) "X" => Polynomial.X
local notation "triEval" => BCHKSSubstitutionVanish.triEval
private lemma hCj {R:Type*} [CommRing R] (P:Polynomial R[X]) (a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=> simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=> simp only[map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
private noncomputable def cVk {K:Type*} [Field K] (n:ℕ) (p:Polynomial K[X]):Polynomial K[X]:=
 (Polynomial.divX^[n]) p
private lemma dhW {K:Type*} [Field K] (n:ℕ) (p:Polynomial K[X]) (a:ℕ):
 (cVk n p).coeff a=p.coeff (a+n):=by
 unfold cVk
 induction n generalizing p with
 | zero=>simp
 | succ n ih=>
  rw[Function.iterate_succ_apply,ih,Polynomial.coeff_divX,Nat.add_assoc]
private noncomputable def hAY {K:Type*} [Field K] (n:ℕ):Polynomial K[X] →ₗ[K] Polynomial K[X] where
 toFun:=cVk n
 map_add':=by
  intro p q
  apply Polynomial.ext
  intro i
  simp only[dhW,coeff_add]
 map_smul':=by
  intro k p
  apply Polynomial.ext
  intro i
  simp only[RingHom.id_apply,dhW,Polynomial.coeff_smul]
private lemma i9s {K:Type*} [Field K] {n:ℕ} {p q:Polynomial K[X]}
    (zero:∀ j < n,p.coeff j=0) (b:q∣hAY n p):q∣p:=by
 have a:p=cVk n p*Polynomial.X^n:=by
  apply Polynomial.ext
  intro i
  by_cases h:n<=i
  ·obtain⟨j,rfl⟩:=Nat.exists_eq_add_of_le h
   rw[add_comm n,Polynomial.coeff_mul_X_pow,dhW]
  ·rw[zero i (by omega),Polynomial.coeff_mul_X_pow',if_neg h]
 rw[a]
 exact dvd_mul_of_dvd_left b _
def bhZ (T d H e s:ℕ):ℕ:=
 (∑ l:Fin s,(s-l.val))*(e*(T+1))+
 (∑ l:Fin s,(s-l.val)*(d-(e+1)*(s-l.val)+1))*H
lemma interpolate {K I:Type*} [Field K] [CharP K 2] [Fintype I] {w q W T d H:ℕ}
  (x:I-> K) (y:I-> K[X]) (hy: ∀ i,(y i).natDegree<=q) (r:I->ℕ)
  (E:Finset I) (p:I-> Polynomial K[X]) (e s:I->ℕ)
  (M: ∀ i∈E,p i≠0) (B: ∀ i∈E,aGo (p i) (e i) H)
  (R:w*d<=W) (o:q*d<=T)
  (m:ℕ) (paid:∀ i∈E,m+s i<=r i)
  (width: ∀ i∈E,m+(e i+1)*s i<=d) (height: ∀ i∈E,H*s i<=T-q*m)
  (kO:Fintype.card (bGO r q T)+(∑ i∈E,bhZ (T-q*m) (d-m) H (e i) (s i)) <
   Fintype.card (aJR w q W T d)):
  ∃ G:BiPoly (Polynomial K),G≠0/\G.natDegree<=d /\
   (∀ j i,((G.coeff j).coeff i).natDegree<=T) /\
   (∀ z (P:K[X]),P.natDegree<=w->(triEval G z P).natDegree<=W) /\
   Fe.Gl.tG G w<=W /\
   (∀ i,Fa.ahY G (x i) (y i) (r i)) /\
   ∀ i∈E,∀ l< s i,(p i)^(s i-l)∣
    (Polynomial.Bivariate.swap (Fa.ad8 G (x i) (y i))).coeff l:=by
 classical
 let c:=aJR w q W T d
 let A:=bGO r q T
 let L:=Σ i:E,Fin (s i.val)
 let b (j:L):=s j.1.val-j.2.val
 let C (j:L):=e j.1.val*b j
 let S (j:L):=H*b j
 let D (j:L):=d-m-(e j.1.val+1)*b j
 let F (j:L):=T-q*m-S j
 have bd (j:L):m+b j+C j<=d:=by
  have h:=Nat.mul_le_mul_left (e j.1.val+1) (show b j<=s j.1.val from Nat.sub_le ..)
  have h':=width _ j.1.property
  rw[add_mul,one_mul] at h
  unfold C
  omega
 have bs (j:L):S j<=T-q*m:=(Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans (height j.1 j.1.property)
 have g (j:L):D j+C j+(m+b j)=d:=by
  have h:=bd j
  unfold D
  unfold C at h ⊢
  rw[add_mul,one_mul]
  omega
 have f (j:L):F j+S j=T-q*m:=Nat.sub_add_cancel (bs j)
 let N (i:I):(c-> K)→ₗ[K]BiPoly (Polynomial K):=
  (u9i.dih (x i) (y i)).comp (ctO w q W T d)
 let O:(c-> K)→ₗ[K](A-> K):=
  {toFun:=fun v ⟨i,j,k,a⟩=> (((N i v).coeff j.val).coeff k.val).coeff a.val
   map_add':=fun u v=> by funext ⟨i,j,k,a⟩;simp[coeff_add]
   map_smul':=fun a v=> by funext ⟨i,j,k,l⟩;simp[Polynomial.coeff_smul]}
 let t (j:L):(c-> K)→ₗ[K]Polynomial K[X]:=
  ((Polynomial.lcoeff (Polynomial K[X]) j.2.val).restrictScalars K).comp
   ((fIv (x j.1) (y j.1)).comp (ctO w q W T d))
 let J (j:L):=(hAY (m+b j)).comp (t j)
 let Q (j:L):=(p j.1)^(b j)
 have we (j:L):aGo (Q j) (C j) (S j):=by
  simpa only[Q,C,S,Nat.mul_comm (e j.1.val),Nat.mul_comm H]
   using exU (B j.1 j.1.property) (b j)
 have jq (j:L) (v:c-> K):aGo (J j v) (D j+C j) (F j+S j):=by
  have wf:aGo (t j v) d T:=f2g v (x j.1) (y j.1) (hy j.1) o j.2.val
  change aGo (cVk (m+b j) (t j v)) _ _
  constructor
  ·apply natDegree_le_iff_coeff_eq_zero.mpr
   intro i hi
   rw[dhW]
   exact coeff_eq_zero_of_natDegree_lt (wf.1.trans_lt (by have:=g j;omega))
  ·intro i
   rw[dhW,f]
   change (((Polynomial.Bivariate.swap (Fa.ad8 (poly v) (x j.1) (y j.1))).coeff j.2.val).coeff
     (i+(m+b j))).natDegree<=T-q*m
   rw[hCj]
   exact(fvR v (x j.1) (y j.1) (hy j.1) o _ _).trans
     (Nat.sub_le_sub_left (Nat.mul_le_mul_left q (by omega)) T)
 have U (j:L):
   (D j+C j+1)*(F j+S j+1)<=(D j+1)*(F j+1)+
    (b j*(e j.1.val*(T-q*m+1))+b j*(D j+1)*H):=by
  rw[<-f j]
  dsimp only[C,S]
  exact le_of_eq (by ring)
 have wc:=Finset.sum_le_sum (fun j (_:j∈Finset.univ)=> U j)
 rw[Finset.sum_add_distrib] at wc
 have wd:(∑ j:L,(b j*(e j.1.val*(T-q*m+1))+b j*(D j+1)*H)) =
   ∑ i∈E,bhZ (T-q*m) (d-m) H (e i) (s i):=by
  rw[Fintype.sum_sigma,<-Finset.sum_coe_sort E]
  apply Finset.sum_congr rfl
  intro i hi
  simp only[bhZ,D,b,Finset.sum_mul,Finset.sum_add_distrib]
 rw[wd] at wc
 have sc:Fintype.card A+(∑ j:L,(D j+C j+1)*(F j+S j+1)) <
   Fintype.card c+(∑ j:L,(D j+1)*(F j+1)):=by
  have wi:Fintype.card A+(∑ i∈E,bhZ (T-q*m) (d-m) H (e i) (s i))< Fintype.card c:=kO
  omega
 obtain⟨v,wh,V,wb⟩:=fpZ O J Q D F C S
  (fun j=> pow_ne_zero _ (M _ j.1.property)) we jq sc
 have wa:poly (0:c-> K)=0:=(ctO w q W T d).map_zero
 refine⟨poly v,fun h=> wh (hOF w q W T d (h.trans wa.symm)),ehh v,
  (cLU v R).1, ?_, ?_, ?_, ?_⟩
 ·intro z P hp
  exact fvU (poly v) z P w W hp (cLU v R).2
 ·unfold Fe.Gl.tG
  apply Finset.sup_le
  intro j hj
  have wg:(poly v).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have hd:=(cLU v R).2 j ((poly v).coeff j).natDegree
   (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr wg)
  omega
 ·intro i
  apply fum v _ _ (hy i) o
  intro j k l
  exact congrFun V ⟨i,j,k,l⟩
 ·intro i hi l ls
  have ho:Fa.ahY (poly v) (x i) (y i) (r i):=by
   apply fum v _ _ (hy i) o
   intro j k a
   exact congrFun V ⟨i,j,k,a⟩
  apply i9s (n:=m+(s i-l))
  ·intro j hj
   rw[hCj]
   exact ho l j (by have:=paid i hi;omega)
  ·exact wb (⟨⟨i,hi⟩,⟨l,ls⟩⟩:L)
lemma capture {K I:Type*} [Field K] [Fintype I] [DecidableEq I]
  (x:I↪K) (y:I-> K[X]) (G:BiPoly (Polynomial K)) (z:K) (P:K[X])
  (m lI W:ℕ) (g b a:Finset I) (n:a⊆g)
  (j:I-> Polynomial K[X]) (c:I->ℕ)
  (e: ∀ i∈g,P.eval (x i)=(y i).eval z)
  (B: ∀ i,Fa.ahY G (x i) (y i)
   (m+(if i∈b then c i else 0)+(if i∈a then lI else 0)))
  (o: ∀ i∈b,∀ l< c i,(j i)^(c i-l)∣
   (Polynomial.Bivariate.swap (Fa.ad8 G (x i) (y i))).coeff l)
  (s: ∀ i∈b,i∉g ->
   ((j i).map (evalRingHom z)).eval (P.eval (x i)-(y i).eval z)=0)
  (k:(triEval G z P).natDegree<=W)
  (q:W< m*g.card+(∑ i∈b,c i)+lI*a.card):
  triEval G z P=0:=by
 classical
 by_contra A
 let d (i:I):=(if i∈g then m else 0)+(if i∈b then c i else 0)+
  (if i∈a then lI else 0)
 have w (i:I) (_:i∈(Finset.univ:Finset I)):(X-C (x i))^(d i)∣triEval G z P:=by
  by_cases h:i∈g
  ·have r:=Fa.dh9 G (x i) z (y i) P _
    (B i) (e i h) A
   apply(le_rootMultiplicity_iff (p:=triEval G z P) A).mp
   simpa only[d,ite_eq_left h] using r
  have D:i∉a:=fun f=> h (n f)
  by_cases t:i∈b
  ·rw[show d i=c i by simp[d,h,D,t]]
   exact hQo G (x i) z (y i) P (j i) (c i) (s i t h) (o i t)
  ·simp only[d,ite_eq_right h,ite_eq_right D,ite_eq_right t,zero_add,pow_zero,one_dvd]
 have v:=(lY.utE Finset.univ x x.injective
  (triEval G z P) A d w).trans k
 have u:(∑ i:I,d i)=m*g.card+(∑ i∈b,c i)+lI*a.card:=by
  simp only[d,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
 exact(not_le_of_gt q) (u ▸ v)
end ProximityPrize.SubmissionBinaryLower.dgY
end
end
end UnitGroupOfBetaKernelGroupedTail
section UnitFactorAssemblyS36410
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace ProximityPrize.SubmissionBinaryLower.cOp
open Polynomial ubi ubw lK
open up5 (A)
lemma lPc:
  (2097152:ℤ)*acu 7 3 1 1104<agu 1048575 20669893 3 1 1104:=by
 unfold agu acu
 rw[aue,aAL,bAF,eBD]
 decide +kernel
lemma lPb {K I:Type*} [Field K] [CharP K 2] [Fintype I]
  (n:Fintype.card I=2097152) (x:I ↪ K) (y:I->K[X])
  (a: ∀ i,(y i).natDegree<=1):
  ∃ Q:ContactPoly (Polynomial K),Q≠0/\contactDeriv Q=0/\Q.natDegree<=3 /\
   wdeg 1048575 Q<=20669893/\wYZ 1 Q<=1104 /\
   ∀ (z:K) (P:K[X]) (S:Finset I),P.natDegree<=1048575->A<=S.card ->
    (∀ i∈S,P.eval (x i)=(y i).eval z)->evalContact (ubu Q z) P=0:=by
 exact hBv x y a 1048575 20669893 7 3 A 1104
  (by decide) (by decide) (by decide) (by decide) (by rw[n];exact lPc)
lemma mmd:
  (2097152:ℤ)*acu 9 5 1 170<agu 1048575 26575577 5 1 170:=by
 unfold agu acu
 rw[aue,aAL,bAF,eBD]
 decide +kernel
lemma mmc {K I:Type*} [Field K] [CharP K 2] [Fintype I]
  (n:Fintype.card I=2097152) (x:I ↪ K) (y:I->K[X])
  (a: ∀ i,(y i).natDegree<=1):
  ∃ Q:ContactPoly (Polynomial K),Q≠0/\contactDeriv Q=0/\Q.natDegree<=5 /\
   wdeg 1048575 Q<=26575577/\wYZ 1 Q<=170 /\
   ∀ (z:K) (P:K[X]) (S:Finset I),P.natDegree<=1048575->A<=S.card ->
    (∀ i∈S,P.eval (x i)=(y i).eval z)->evalContact (ubu Q z) P=0:=by
 exact hBv x y a 1048575 26575577 9 5 A 170
  (by decide) (by decide) (by decide) (by decide) (by rw[n];exact mmd)
end ProximityPrize.SubmissionBinaryLower.cOp
namespace ProximityPrize.SubmissionBinaryLower.uAYS
open Polynomial ReedSolomon ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open up5 (A ut3)
open ubx (linePow ugF udz)
open ubi ubw ucq uzn uiw
open utP (agy)
open udD (u5x uu2)
open uACw
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Poly" => ContactPoly (Polynomial Fld)
private lemma lqZ {Q G F:Poly}
  (o:Q≠0) (m:contactDeriv Q=0) (r:Q.natDegree<=3) (s:wdeg wY Q<=20669893)
  (n:G≠0) (f:contactDeriv G=0) (t:wYZ 1 G<=170)
  (b:Irreducible F) (q:F∣Q) (g:F∣G):
  ∃ H:Poly,H≠0/\contactDeriv H=0/\H.natDegree<=3/\wdeg wY H<=20669893/\wYZ 1 H<=170/\F∣H:=by
 have a:∃ H:Poly,H≠0/\contactDeriv H=0/\F∣H/\H∣Q/\H∣G:=by
  by_cases h:contactDeriv F=0
  ·exact⟨F,b.ne_zero,h,dvd_refl F,q,g⟩
  ·exact⟨F^2,pow_ne_zero _ b.ne_zero,eiB F,⟨F,sq F⟩,
    eh7 m b q h,eh7 f b g h⟩
 obtain⟨H,c,k,d,⟨J,j⟩,⟨L,l⟩⟩:=a
 have e:J≠0:=fun h=>o (by rw[j,h,mul_zero])
 have p:L≠0:=fun h=>n (by rw[l,h,mul_zero])
 rw[j,natDegree_mul c e] at r
 rw[j,wdeg_mul wY c e] at s
 rw[l,bPY 1 c p] at t
 exact⟨H,c,k,by omega,by omega,by omega,d⟩
private lemma mmw (d e:Idx->Fld) {Q G F:Poly}
  (y:Q≠0) (D:Q.natDegree<=3) (I:wdeg wY Q<=20669893) (zQ:wYZ 1 Q<=1104)
  (x:G≠0) (v:G.natDegree<=5) (H:wdeg wY G<=26575577) (L:wYZ 1 G<=170)
  (b:Irreducible F) (o:1<=F.natDegree) (q:F∣Q) (g:¬F∣G)
  (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx)
  (c:∀ z∈S,(P z).natDegree<=wY/\A<=(Az z).card/\ut3 d e (Az z))
  (n:∀ z∈S,∀ i:Idx,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=d i+z*e i)
  (r:∀ z∈S,evalContact (ubu F z) (P z)=0)
  (s:∀ z∈S,evalContact (ubu G z) (P z)=0):
  S.card<=10000000000000:=by
 obtain⟨J,j⟩:=q
 have p:J≠0:=fun h=>y (by rw[j,h,mul_zero])
 rw[j,natDegree_mul b.ne_zero p] at D
 rw[j,wdeg_mul wY b.ne_zero p] at I
 rw[j,bPY 1 b.ne_zero p] at zQ
 have E:wdeg wY F<=20669893:=by omega
 have K:wYZ 1 F<=1104:=by omega
 let R:=Polynomial.resultant F G F.natDegree 5
 have C:R≠0:=by
  apply cL7 F G F.natDegree 5
   (u7W b o) rfl o v x
  exact fun h=>g (u3T.hT9 b o h)
 have w:R.natDegree<=159:=by
  have u:wY=1048575:=rfl
  have h:=uu4 F G wY 20669893 26575577 F.natDegree 5
   E H (by rw[u];omega)
  refine(egX R wY (by decide)).trans
   ((Nat.div_le_div_right h).trans ?_)
  rw[u]
  omega
 have M:∀ j a,((R.coeff j).coeff a).natDegree<=6030:=by
  intro k a
  exact(dhQ F G F.natDegree 5 1104 170
   (unG K) (unG L) k a).trans (by omega)
 have l:∀ z∈S,triEval R z (P z)=0:=fun z f=>
  uxP F G F.natDegree 5 le_rfl v (by omega) z (P z) (r z f) (s z f)
 have m:=up5.un4 d e 1 le_rfl R 159 6030 C w M S P Az
  (fun z f=>(c z f).1) l (fun z f=>(c z f).2.1)
  (fun z f i B=>by simpa only[pow_one] using (n z f i).mp B)
  (fun z f=>(c z f).2.2)
 have t:(S.card:ℚ)<=(10000000000000:ℚ):=by
  refine m.trans (max_le (by norm_num) ?_)
  unfold up5.uhQ
  norm_num[N,wY,A]
 exact_mod_cast t
private def byA (a b c e d:ℕ):ℕ:=
 if d=0 then 0
 else if d=1 then a
 else if d=2 then max (2*a) (max (b+1000000000000) c)
 else max (3*a) (max (a+max (b+1000000000000) c) e)
def lineCap (a b d c:ℕ):ℕ:=
 175919676456+byA a b d c 3
private lemma lZu {R:BiPoly (Polynomial Fld)} {U:Poly}
  (a:R≠0) (b:U≠0) (e:Polyˣ)
  (bound:wdeg wY (Polynomial.C R*U*(e:Poly))<=20669893):
  R.natDegree<=19/\(U.natDegree=3->R.natDegree<=16):=by
 rw[wdeg_mul wY (mul_ne_zero (Polynomial.C_ne_zero.mpr a) b) e.ne_zero,
    wdeg_mul wY (Polynomial.C_ne_zero.mpr a) b] at bound
 have r:R.natDegree*wY<=wdeg wY (Polynomial.C R):=by
  refine(uu2 wY R a).trans ?_
  simpa only[Polynomial.coeff_C_zero,zero_mul,Nat.sub_zero] using
   u5x (wY:=wY) (Fpoly:=Polynomial.C R) le_rfl 0
 have u:=udD.uxR (wY:=wY) (Fpoly:=U)
   le_rfl U.natDegree (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr b)
 have c:R.natDegree*1048575 + U.natDegree*1048574<=20669893:=by
  change R.natDegree*wY + U.natDegree*(wY-1)<=20669893
  omega
 omega
private lemma lZs (a b q c d:ℕ) (h:d<=3) (e:12000000000000<=a):
  (if d=3 then 175919676456 else 209968544094)+byA a b q c d<=lineCap a b q c:=by
 interval_cases d <;> simp[lineCap,byA] <;> omega
private lemma luT (d e q c:ℕ) {a b:ℕ} (h:a+b<=3):
  byA d e q c a+byA d e q c b<=byA d e q c (a+b):=by
 have f:a<=3:=by omega
 have g:b<=3:=by omega
 interval_cases a<;>interval_cases b<;>simp_all [byA]<;>omega
private lemma lOs (a b q c:ℕ) {F:Poly}
  (e:1<=F.natDegree) (d:F.natDegree<=3):
  max a (bFX a b q c F)<=byA a b q c F.natDegree:=by
 classical
 rcases(show F.natDegree=1\/F.natDegree=2\/F.natDegree=3 by omega) with h|h|h <;>
  simp[bFX,h,byA]<;>(try split_ifs)<;>omega
private lemma m1o (b d q c:ℕ) (m:Multiset Poly) (f:Poly->Finset Fld)
  (n: ∀ x∈m,x≠0) (o: ∀ x∈m,1<=x.natDegree) (j:m.prod.natDegree<=3)
  (g: ∀ x∈m,(f x).card<=max b (bFX b d q c x)):
  (m.toFinset.biUnion f).card<=byA b d q c m.prod.natDegree:=by
 classical
 induction m using Multiset.induction_on with
 | empty=> simp[byA]
 | cons x l ih=>
  have r:=n x (Multiset.mem_cons_self _ _)
  have k:=fun a e=> n a (Multiset.mem_cons_of_mem e)
  have p:l.prod≠0:=Multiset.prod_ne_zero (s:=l) fun h=> k 0 h rfl
  rw[Multiset.prod_cons,natDegree_mul r p] at j ⊢
  rw[Multiset.toFinset_cons,Finset.biUnion_insert]
  refine(Finset.card_union_le _ _).trans ((Nat.add_le_add ?_ ?_).trans (luT b d q c j))
  ·exact(g x (Multiset.mem_cons_self _ _)).trans
    (lOs b d q c (o x (Multiset.mem_cons_self _ _)) (by omega))
  ·exact ih k (fun a e=> o a (Multiset.mem_cons_of_mem e)) (by omega)
    (fun a e=> g a (Multiset.mem_cons_of_mem e))
lemma lZP {c d l e:ℕ}
  (K:12000000000000<=c)
  (wG:fAe c d l e):
  LineExactAgreementBound BinaryIRSProfile.domain (wY+1) A
   (lineCap c d l e:ℝ):=by
 intro o p
 let wc (z:Fld) (Q:Polynomial Fld):Finset Idx:=
  polynomialAgreementSet BinaryIRSProfile.domain (fun i=> o i+z*p i) Q
 let wF (z:Fld):Prop:=
  ∃ P:Polynomial Fld,P.natDegree<=wY /\
   A<=(wc z P).card/\ut3 o p (wc z P)
 classical
 let S:Finset Fld:=Set.toFinset {z:Fld | wF z}
 have O: ∀ z:Fld,z∈S↔wF z:=fun z=> by
  simp only[S,Set.mem_toFinset,Set.mem_ofPred_eq]
 have wv:(S.card:ℚ)<=((lineCap c d l e:ℕ):ℚ):=by
  let P (z:Fld):Polynomial Fld:=
   if n:z∈S then Classical.choose ((O z).mp n) else 0
  let Az (z:Fld):Finset Idx:=wc z (P z)
  have k: ∀ z∈S,(P z).natDegree<=wY/\A<=(Az z).card/\ut3 o p (Az z):=by
   intro z n;simp only[P,Az,dite_eq_left n]
   exact Classical.choose_spec ((O z).mp n)
  have E: ∀ z∈S,∀ i:Idx,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=o i+z*p i:=
   fun z _ i=> by simp only[Az,wc,mem_polynomialAgreementSet]
  let W0:ℕ:=20669893
  obtain⟨Q,J,wV,wh,w,wC,xa⟩:=
   cOp.lPb BinaryIRSProfile.card_index
    BinaryIRSProfile.domain (linePow o p 1) (fun i=> ugF o p 1 i)
  change wdeg wY Q<=W0 at w
  obtain⟨G,wq,wT,wB,wr,wg,w4⟩:=
   cOp.mmc BinaryIRSProfile.card_index
    BinaryIRSProfile.domain (linePow o p 1) (fun i=> ugF o p 1 i)
  have wp: ∀ z∈S,evalContact (ubu G z) (P z)=0:=by
   intro z n
   refine w4 z (P z) (Az z) (k z n).1 (k z n).2.1 ?_
   intro i hi;rw[udz,pow_one];exact(E z n i).mp hi
  have wu: ∀ z∈S,evalContact (ubu Q z) (P z)=0:=by
   intro z n
   refine xa z (P z) (Az z) (k z n).1 (k z n).2.1 ?_
   intro i hi;rw[udz,pow_one];exact(E z n i).mp hi
  let wm:=UniqueFactorizationMonoid.normalizedFactors Q
  let t:=wm.filter fun F=> F.natDegree=0
  let f:=wm.filter fun F=> 1<=F.natDegree
  have T:wm=t+f:=by
   ext F;simp only[t,f,Multiset.count_add,Multiset.count_filter]
   by_cases h0:F.natDegree=0
   ·simp[h0]
   ·simp[h0,show 1<=F.natDegree by omega]
  obtain⟨uQ,w8⟩:=UniqueFactorizationMonoid.prod_normalizedFactors (a:=Q) J
  have r:t.prod*f.prod*(uQ:ContactPoly (Polynomial Fld))=Q:=by
   rw[<- Multiset.prod_add,<- T];exact w8
  have R:t.prod.natDegree=0:=by
   have wx: ∀ m:Multiset (ContactPoly (Polynomial Fld)),(∀ F∈m,F.natDegree=0)->m.prod.natDegree=0:=by
    intro m;induction m using Multiset.induction_on with
    | empty=> intro _;simp
    | cons a s ih=>
      intro h;rw[Multiset.prod_cons]
      exact Nat.eq_zero_of_le_zero (Polynomial.natDegree_mul_le.trans
       (by rw[h a (Multiset.mem_cons_self a s),ih (fun x hx=> h x (Multiset.mem_cons_of_mem hx))]))
   exact wx t fun F hF=> (Multiset.mem_filter.mp hF).2
  let G0:BiPoly (Polynomial Fld):=t.prod.coeff 0
  have g:t.prod=Polynomial.C G0:=Polynomial.eq_C_of_natDegree_eq_zero R
  have u:G0≠0:=fun h0=> J (by rw[<- r,g,h0,map_zero,zero_mul,zero_mul])
  have y:f.prod≠0:=fun h0=> J (by rw[<- r,h0,mul_zero,zero_mul])
  obtain⟨wJ,wI⟩:=lZu u y uQ (by
   rw[<- g,r];exact w)
  have wo:wYZ 1 (Polynomial.C G0)<=1104:=by
   have h1:=bPY 1 (Polynomial.C_ne_zero.mpr u) (mul_ne_zero y uQ.ne_zero)
   rw[<- mul_assoc,show Polynomial.C G0*f.prod*(uQ:ContactPoly (Polynomial Fld))=Q by
    rw[<- g,r]] at h1;omega
  let S0:=S.filter fun z=> triEval G0 z (P z)=0
  have L (b:ℕ) (h:G0.natDegree<=b):
    (S0.card:ℚ)<=max (1104:ℚ) (up5.uhQ 1 b 1104):=by
   exact up5.un4 o p 1 le_rfl G0 b 1104 u h
    (fun j a=> by simpa only[Polynomial.coeff_C_zero] using unG wo 0 j a) S0 P Az
    (fun z n=> (k z (Finset.mem_filter.mp n).1).1)
    (fun z n=> (Finset.mem_filter.mp n).2)
    (fun z n=> (k z (Finset.mem_filter.mp n).1).2.1)
    (fun z n i hi=> by simpa only[pow_one] using (E z (Finset.mem_filter.mp n).1 i).mp hi)
    (fun z n=> (k z (Finset.mem_filter.mp n).1).2.2)
  have w7:S0.card<=(if f.prod.natDegree=3 then 175919676456 else 209968544094):=by
   split
   ·rename_i wR
    have V:(S0.card:ℚ)<175919676457:=by
     refine(L 16 (wI wR)).trans_lt (max_lt (by norm_num) ?_)
     unfold up5.uhQ;norm_num[N,wY,A]
    exact Nat.le_of_lt_succ (by exact_mod_cast V)
   ·have V:(S0.card:ℚ)<209968544095:=by
     refine(L 19 wJ).trans_lt (max_lt (by norm_num) ?_)
     unfold up5.uhQ;norm_num[N,wY,A]
    exact Nat.le_of_lt_succ (by exact_mod_cast V)
  let SF (F:ContactPoly (Polynomial Fld)):Finset Fld:=S.filter fun z=> evalContact (ubu F z) (P z)=0
  have wl: ∀ z∈S,z∈S0\/∃ F∈f,z∈SF F:=by
   intro z n
   have h0:=wu z n
   rw[<- r] at h0
   have U: ∀ A B:ContactPoly (Polynomial Fld),ubu (A*B) z=ubu A z*ubu B z:=
    fun A B=> by unfold ubu;exact Polynomial.map_mul _
   rw[U,U,upN,upN,g] at h0
   have wO:evalContact (ubu (uQ:ContactPoly (Polynomial Fld)) z) (P z)≠0:=by
    rcases uQ.isUnit with ⟨v,hv⟩;intro w5
    have h1:=congrArg (fun q=> evalContact (ubu q z) (P z)) v.mul_inv
    rw[U,upN,hv,w5,zero_mul] at h1
    have:evalContact (ubu (1:ContactPoly (Polynomial Fld)) z) (P z)=1:=by
     unfold ubu evalContact;simp
    rw[this] at h1;exact one_ne_zero h1.symm
   rcases mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right wO) with hG | wA
   ·left;exact Finset.mem_filter.mpr ⟨n,by simpa [ubu,evalContact,triEval] using hG⟩
   ·right
    have wx: ∀ m:Multiset (ContactPoly (Polynomial Fld)),
      evalContact (ubu m.prod z) (P z)=0 -> ∃ F∈m,evalContact (ubu F z) (P z)=0:=by
     intro m;induction m using Multiset.induction_on with
     | empty=> intro h;unfold ubu evalContact at h;simp at h
     | cons a s ih=>
       intro h;rw[Multiset.prod_cons,U,upN] at h
       rcases mul_eq_zero.mp h with ha | hs
       ·exact⟨a,Multiset.mem_cons_self a s,ha⟩
       ·obtain⟨F,hF,hv⟩:=ih hs;exact⟨F,Multiset.mem_cons_of_mem hF,hv⟩
    obtain⟨F,hF,hv⟩:=wx f wA
    exact⟨F,hF,Finset.mem_filter.mpr ⟨n,hv⟩⟩
  have hc: ∀ F∈f,(SF F).card<=max c (bFX c d l e F):=by
   intro F hF
   have w1:=(Multiset.mem_filter.mp hF).1
   have wP:=UniqueFactorizationMonoid.irreducible_of_normalized_factor F w1
   have wQ:F∣Q:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors w1
   have w3:1<=F.natDegree:=(Multiset.mem_filter.mp hF).2
   have wb:∀ z∈SF F,z∈S:=fun z n=>(Finset.mem_filter.mp n).1
   have w2:∀ z∈SF F,evalContact (ubu F z) (P z)=0:=fun z n=>(Finset.mem_filter.mp n).2
   by_cases wf:F∣G
   ·obtain⟨H,nH,dH,sH,wH,zH,fH⟩:=lqZ J wV wh w
     wq wT wg wP wQ wf
    exact(wG o p H F nH dH sH (wH.trans (by decide)) (zH.trans (by decide)) fH wP w3 (SF F) P Az
     (fun z n=> k z (wb z n)) (fun z n=> E z (wb z n)) w2).trans (le_max_right _ _)
   ·exact(mmw o p J wh w wC wq wB wr wg
     wP w3 wQ wf (SF F) P Az (fun z n=>k z (wb z n))
     (fun z n=>E z (wb z n)) w2 (fun z n=>wp z (wb z n))).trans
      ((by decide:10000000000000<=12000000000000).trans (K.trans (le_max_left _ _)))
  have hn: ∀ F∈f,F≠0:=fun F hf=>
   (UniqueFactorizationMonoid.irreducible_of_normalized_factor F (Multiset.mem_filter.mp hf).1).ne_zero
  have wE:f.prod.natDegree<=3:=by
   have wZ:=congrArg Polynomial.natDegree r
   rw[Polynomial.natDegree_mul (mul_ne_zero (g ▸ Polynomial.C_ne_zero.mpr u) y) uQ.ne_zero,
     Polynomial.natDegree_mul (g ▸ Polynomial.C_ne_zero.mpr u) y] at wZ
   omega
  have wy:S ⊆ S0 ∪ f.toFinset.biUnion SF:=by
   intro z n
   rcases wl z n with h|⟨F,hF,w9⟩
   ·exact Finset.mem_union_left _ h
   ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F,Multiset.mem_toFinset.mpr hF,w9⟩)
  have wN:=(Finset.card_le_card wy).trans (Finset.card_union_le _ _)
  have w0:=m1o c d l e f SF hn
   (fun F hF=> (Multiset.mem_filter.mp hF).2) wE hc
  have wX:=lZs c d l e _ wE K
  exact_mod_cast wN.trans ((Nat.add_le_add w7 w0).trans wX)
 have wD:S.card<=lineCap c d l e:=by exact_mod_cast wv
 refine⟨S,by exact_mod_cast wD, ?_⟩
 intro z n P wM hA
 have wt:P.natDegree<=wY:=by
  by_cases wU:P=0
  ·simp[wU]
  ·have:=(Polynomial.natDegree_lt_iff_degree_lt wU).mpr wM;omega
 have I: ¬ ut3 o p (wc z P):=by
  intro wW
  exact n ((O z).mpr ⟨P,wt,hA,wW⟩)
 unfold ut3 ubx.ufs at I;push Not at I
 obtain⟨W,wa,wd,we,wi⟩:=I
 have wj:W.degree<(wY+1:ℕ):=by
  by_cases h0:W=0
  ·simp[h0]
  ·exact(Polynomial.natDegree_lt_iff_degree_lt h0).mp (by omega)
 have wk:wa.degree<(wY+1:ℕ):=by
  by_cases h0:wa=0
  ·simp[h0]
  ·exact(Polynomial.natDegree_lt_iff_degree_lt h0).mp (by omega)
 have ws:P=W+Polynomial.C z*wa:=by
  let D:=P-(W+Polynomial.C z*wa)
  have wz:D.natDegree<=wY:=by
   refine(Polynomial.natDegree_sub_le _ _).trans (max_le wt ?_)
   exact(Polynomial.natDegree_add_le _ _).trans (max_le wd ((Polynomial.natDegree_C_mul_le _ _).trans we))
  have wn:D=0:=by
   by_contra wS
   let M:=(wc z P).image BinaryIRSProfile.domain
   have wy:M ⊆ D.roots.toFinset:=by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i,hi,rfl⟩
    rw[Multiset.mem_toFinset,Polynomial.mem_roots wS,Polynomial.IsRoot.def]
    have w6:P.eval (BinaryIRSProfile.domain i)=o i+z*p i:=
     (mem_polynomialAgreementSet _ _ _ _).mp hi
    have⟨wK,wL⟩:=wi i hi
    simp[D,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,w6,wK,wL]
   have ww:A<=D.natDegree:=by
    calc
     A<=(wc z P).card:=hA
     _=M.card:=(Finset.card_image_of_injective _ BinaryIRSProfile.domain.injective).symm
     _<=D.roots.toFinset.card:=Finset.card_le_card wy
     _<=D.roots.card:=Multiset.toFinset_card_le _
     _<=D.natDegree:=Polynomial.card_roots' D
   norm_num[A,wY] at ww wz;omega
  exact sub_eq_zero.mp wn
 refine⟨W,wa,wj,wk,ws, ?_⟩
 ext i
 rw[mem_polynomialAgreementSet,mem_commonPolynomialAgreementSet]
 constructor
 ·intro hi;exact wi i ((mem_polynomialAgreementSet _ _ _ _).mpr hi)
 ·rintro⟨wK,wL⟩;rw[ws];simp[wK,wL]
lemma uBT3 {a b h d listCap:ℕ}
  (f:dt7 a b)
  (c:QuadraticCount h) (g:CubicCount d)
  (e:12000000000000<=a) (j:10000000000000<=b)
  (k:lineCap a b h d+listCap<=2^64):
  ∃ mcaCap:ℕ,mcaCap+listCap<=2^64 /\
   LineExactAgreementBound BinaryIRSProfile.domain (wY+1) A (mcaCap:ℝ):=
 ⟨_,k,lZP e (lKB f c g ((by decide:10000000000000<=12000000000000).trans e) j)⟩
