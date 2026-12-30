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
open udD ukA umb utP uAQQ
open uiw BCHKSSubstitutionVanish
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Poly" => ContactPoly (Polynomial Fld)
lemma uAqD
  (u₀ u₁:Idx→Fld) {d:ℕ}(n:d=1∨d=2)
  {F:ContactPoly (Polynomial Fld)}(e:Irreducible F)(g:F.natDegree=1)(ar:wdeg wY F≤10345586)(t: ∀ k j i,(((F.coeff k).coeff j).coeff i).natDegree≤468)(o:contactDeriv F≠0)(S:Finset Fld)(P:Fld→Polynomial Fld)(Az:Fld→Finset Idx)(hP: ∀ z∈S,(P z).natDegree≤wY)(ah: ∀ z∈S,evalContact (ubu F z) (P z)=0)(ai: ∀ z∈S,A≤(Az z).card)(af: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^d*u₁ i)(ao: ∀ z∈S,ut3 u₀ u₁ (Az z)):
  (S.card:ℚ)≤(0x9184e72a000:ℚ):=by
 classical
 have s:1≤wY:=by norm_num[wY]
 have aj: ¬ F∣contactDeriv F:=by rw[uAdu wY s e.ne_zero];exact o
 let b:=(contactDeriv F).natDegree
 have ax:b≤2:=by
  rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro k hk
  rw[uhv]
  have au:F.coeff k=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have av:F.coeff (k-1)=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp only[au,av,dXBi_zero,Polynomial.derivative_zero,ite_self,add_zero]
 let c:BiPoly (Polynomial Fld):=Polynomial.resultant F (contactDeriv F) 1 b
 have aa:c≠0:=by
  have m:F.IsPrimitive:=e.isPrimitive (by omega)
  let ι:BiPoly (Polynomial Fld) →+* FractionRing (BiPoly (Polynomial Fld)):=
   algebraMap (BiPoly (Polynomial Fld)) (FractionRing (BiPoly (Polynomial Fld)))
  have w:Function.Injective ι:=
   IsFractionRing.injective (BiPoly (Polynomial Fld)) (FractionRing (BiPoly (Polynomial Fld)))
  have l:Irreducible (F.map ι):=m.irreducible_iff_irreducible_map_fraction_map.mp e
  have ag: ¬ F.map ι∣(contactDeriv F).map ι:=fun h=>
   aj (m.dvd_of_fraction_map_dvd_fraction_map h)
  have ap:IsCoprime (F.map ι) ((contactDeriv F).map ι):=by
   refine EuclideanDomain.isCoprime_of_dvd (x:=F.map ι) (y:=(contactDeriv F).map ι) (fun h=> l.ne_zero h.1) ?_
   intro p hp _ hpF hpD
   rcases hpF with ⟨q,hq⟩
   rcases l.isUnit_or_isUnit hq with hu | hqu
   .exact hp hu
   .rcases hqu with ⟨u,hu⟩
    have ae:F.map ι∣p:=⟨(u⁻¹:_),by rw[hq,← hu,mul_assoc,Units.mul_inv,mul_one]⟩
    exact ag (ae.trans hpD)
  intro h0
  have ak:Polynomial.resultant (F.map ι) ((contactDeriv F).map ι)
    (F.map ι).natDegree ((contactDeriv F).map ι).natDegree=0:=by
   rw[Polynomial.natDegree_map_eq_of_injective w,Polynomial.natDegree_map_eq_of_injective w,
    Polynomial.resultant_map_map,g,show Polynomial.resultant F (contactDeriv F) 1 b=0 from h0,map_zero]
  exact Polynomial.resultant_ne_zero _ _ ap ak
 have ab:c.natDegree≤36:=by
  have am:wdeg wY (contactDeriv F)≤10345586:=by
   have h1:=uAnR wY s F o;omega
  have f: ∀ (Q:ContactPoly (Polynomial Fld)),wdeg wY Q≤10345586 → ∀ k,(Q.coeff k).natDegree≤12:=by
   intro Q hWQ k
   by_cases hk:Q.coeff k=0
   .simp[hk]
   .have h1:=u5x hWQ k
    have h2:=uu2 wY (Q.coeff k) hk
    have aw:=h2.trans h1
    have hw:wY=1048575:=rfl
    rw[hw] at aw;omega
  unfold c Polynomial.resultant
  rw[Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=> ?_)
  dsimp only[Function.comp_apply]
  have al: ∀ (u:ℤˣ) (p:BiPoly (Polynomial Fld)),(u • p).natDegree≤p.natDegree:=fun u p=> by
   rw[Units.smul_def];rcases Int.units_eq_one_or u with rfl | rfl<;>simp
  refine (al _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc
   ∑ i:Fin (1+b),(Polynomial.sylvester F (contactDeriv F) 1 b (σ i) i).natDegree
    ≤ ∑ _i:Fin (1+b),12:=by
     apply Finset.sum_le_sum;intro i _
     simp only[Polynomial.sylvester,Matrix.of_apply]
     refine Fin.addCases (fun r=> ?_) (fun r=> ?_) i
     .simp only[Fin.addCases_left];split_ifs
      .exact f _ am _
      .simp
     .simp only[Fin.addCases_right];split_ifs
      .exact f F ar _
      .simp
   _=(1+b)*12:=by simp
   _≤36:=by omega
 have ac: ∀ j a,((c.coeff j).coeff a).natDegree≤1404:=fun j a=>
  (uBkk F (contactDeriv F) 1 b 468 t (uBkj t) j a).trans
   (by omega)
 have ad: ∀ z∈S,triEval c z (P z)=0:=by
  intro z hz
  have v:=ah z hz
  have aq:evalContact (ubu (contactDeriv F) z) (P z)=0:=by
   rw[uCAv,uAdz,v,Polynomial.derivative_zero]
  exact uxP F (contactDeriv F) 1 b (le_of_eq g) le_rfl (by omega) z (P z) v aq
 have an:=un4 u₀ u₁ d (by rcases n with rfl | rfl<;>omega)
  c 36 1404 aa ab ac S P Az hP ad ai af ao
 refine an.trans (max_le (by norm_num) ?_)
 rcases n with rfl | rfl<;>(unfold uhQ;norm_num[N,wY,A])
def LinearFactorBound (a b:ℕ):Prop:=
 ∀ (u₀ u₁:Idx→Fld) (q:ℕ),(q=1∨q=2) → ∀ (F:ContactPoly (Polynomial Fld)),
  Irreducible F→contactDeriv F=0→F.natDegree=1 →
  wdeg wY F≤20691173→(q=2→wdeg wY F≤10345586)→wYZ q F≤468 →
  ∀ (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx),
   (∀ z∈S,(P z).natDegree≤ wY)→(∀ z∈S,evalContact (ubu F z) (P z)=0) →
   (∀ z∈S,A≤(Az z).card) →
   (∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
   (∀ z∈S,ut3 u₀ u₁ (Az z))→(S.card:ℚ)≤(if q=1 then a else b)
lemma uBlN {aQ ai:ℕ}(a7:LinearFactorBound aQ ai)(aX:0x9184e72a000≤ai)(u₀ u₁:Idx→Fld) {F:ContactPoly (Polynomial Fld)}(hD:contactDeriv F=0)(aK:F.natDegree=2)(ah:F.coeff 1=0)(bs:wdeg wY F≤20691173)(bf:wYZ 1 F≤468)(S:Finset Fld)(P:Fld→Polynomial Fld)(Az:Fld→Finset Idx)(hP: ∀ z∈S,(P z).natDegree≤wY)(a8: ∀ z∈S,evalContact (ubu F z) (P z)=0)(ap: ∀ z∈S,A≤(Az z).card)(ao: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)(av: ∀ z∈S,ut3 u₀ u₁ (Az z)):
  (S.card:ℚ)≤((ai+1000000000000:ℕ):ℚ):=by
 classical
 have aB: ∀ g:BiPoly (Polynomial Fld),g.derivative=0 → ∀ j,j % 2=1→g.coeff j=0:=by
  intro g hg j hj;have h0:=congrArg (fun p:BiPoly (Polynomial Fld)=> p.coeff (j-1)) hg
  rw[Polynomial.coeff_derivative,Polynomial.coeff_zero] at h0;have bv:j-1+1=j:=by omega
  have br:(2:Polynomial (Polynomial Fld))=0:=CharTwo.two_eq_zero
  have af:((j-1:ℕ):Polynomial (Polynomial Fld))+1=1:=by
   have:((j-1:ℕ):Polynomial (Polynomial Fld))=0:=by
    rw[show j-1=2*((j-1)/2) by omega];push_cast;rw[br,zero_mul]
   rw[this,zero_add]
  rw[bv,af,mul_one] at h0;exact h0
 have a2: ∀ j,j % 2=1→(F.coeff 0).coeff j=0:=by
  apply aB;have h1:=congrArg (fun Q:ContactPoly (Polynomial Fld)=> Q.coeff 1) hD
  rw[uhv,Polynomial.coeff_zero] at h1;simp only[one_ne_zero,↓reduceIte,show (1:ℕ)-1=0 by rfl,ah,dXBi_zero,zero_add] at h1
  exact h1
 have a6: ∀ j,j % 2=1→(F.coeff 2).coeff j=0:=by
  apply aB;have h3:=congrArg (fun Q:ContactPoly (Polynomial Fld)=> Q.coeff 3) hD
  rw[uhv,Polynomial.coeff_zero] at h3;have bu:F.coeff 3=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp only[show (3:ℕ)≠0 by omega,↓reduceIte,show (3:ℕ)-1=2 by rfl,bu,dXBi_zero,zero_add] at h3
  exact h3
 have aL: ∀ k j i,i % 2=1→(((F.coeff k).coeff j).coeff i)=0:=by
  intro k j i hi;rcases (show k=0∨k=1∨k=2∨3≤k by omega) with rfl | rfl | rfl | hk3
  .have h0:=congrArg (fun Q:ContactPoly (Polynomial Fld)=> ((Q.coeff 0).coeff j).coeff (i-1)) hD
   rw[uhv,Polynomial.coeff_zero,Polynomial.coeff_zero,Polynomial.coeff_zero] at h0;simp only[↓reduceIte,add_zero,coeff_dXBi,Polynomial.coeff_derivative] at h0;have aA:i-1+1=i:=by omega
   have ay:(2:Polynomial Fld)=0:=CharTwo.two_eq_zero
   have af:((i-1:ℕ):Polynomial Fld)+1=1:=by
    have:((i-1:ℕ):Polynomial Fld)=0:=by
     rw[show i-1=2*((i-1)/2) by omega];push_cast;rw[ay,zero_mul]
    rw[this,zero_add]
   rw[aA,af,mul_one] at h0;exact h0
  .rw[ah];simp
  .have an:=congrArg (fun Q:ContactPoly (Polynomial Fld)=> ((Q.coeff 2).coeff j).coeff (i-1)) hD
   rw[uhv] at an
   simp only[show (2:ℕ)≠0 by omega,↓reduceIte,show (2:ℕ)-1=1 by rfl,ah,
    Polynomial.derivative_zero,add_zero,Polynomial.coeff_zero,coeff_dXBi,
    Polynomial.coeff_derivative] at an
   have aA:i-1+1=i:=by omega
   have ay:(2:Polynomial Fld)=0:=CharTwo.two_eq_zero
   have af:((i-1:ℕ):Polynomial Fld)+1=1:=by
    have:((i-1:ℕ):Polynomial Fld)=0:=by
     rw[show i-1=2*((i-1)/2) by omega];push_cast;rw[ay,zero_mul]
    rw[this,zero_add]
   rw[aA,af,mul_one] at an;exact an
  .rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=F) (by omega)];simp
 have aM: ∀ k j,j % 2=1→(F.coeff k).coeff j=0:=by
  intro k j hj;rcases (show k=0∨k=1∨k=2∨3≤k by omega) with rfl | rfl | rfl | hk3
  .exact a2 j hj
  .rw[ah];simp
  .exact a6 j hj
  .rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=F) (by omega)];simp
 have aE:Function.Surjective (frobenius Fld 2):=
  Finite.surjective_of_injective (frobenius_inj Fld 2)
 let am (a:Fld):Fld:=Classical.choose (aE a);have al: ∀ a:Fld,(am a)^2=a:=fun a=> Classical.choose_spec (aE a)
 have aU:Function.Injective am:=fun a b hab=> by
  rw[← al a,← al b,hab]
 let ar (p:Polynomial Fld):Polynomial Fld:=
  ∑ t∈Finset.range (p.natDegree+1),Polynomial.monomial t (am (p.coeff t))
 have aT: ∀ p:Polynomial Fld,(ar p)^2=p.comp (X^2):=by
  intro p;dsimp only[ar];rw[sum_pow_char 2]
  apply Polynomial.ext;intro m;rw[udi]
  by_cases hm:m % 2=0
  .rw[show m=2*(m/2) by omega,utY]
   by_cases bw:m/2<p.natDegree+1
   .rw[Finset.sum_eq_single (m/2)]
    .rw[sq,Polynomial.monomial_mul_monomial,← sq,al,show m/2+m/2=2*(m/2) by omega,
      Polynomial.coeff_monomial_same]
    .intro t _ hne;rw[sq,Polynomial.monomial_mul_monomial]
     simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show t+t≠2*(m/2) by omega)]
    .intro h;exact absurd (Finset.mem_range.mpr bw) h
   .rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    intro t ht;rw[sq,Polynomial.monomial_mul_monomial]
    simp only[Polynomial.coeff_monomial,Finsupp.single_apply,
     if_neg (show t+t≠2*(m/2) by have:=Finset.mem_range.mp ht;omega)]
  .rw[show m=2*(m/2)+1 by omega,uvd]
   apply Finset.sum_eq_zero;intro t _
   rw[sq,Polynomial.monomial_mul_monomial];simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show t+t≠2*(m/2)+1 by omega)]
 let o (g:BiPoly (Polynomial Fld)):BiPoly (Polynomial Fld):=
  ∑ j∈Finset.range (g.natDegree/2+1),Polynomial.monomial j
   (∑ i∈Finset.range ((g.coeff (2*j)).natDegree/2+1),
    Polynomial.monomial i (ar ((g.coeff (2*j)).coeff (2*i))))
 have aF: ∀ g:BiPoly (Polynomial Fld),
   (∀ j,j % 2=1→g.coeff j=0)→(∀ j i,i % 2=1→(g.coeff j).coeff i=0) →
   (o g)^2=g.map (Polynomial.mapRingHom (Polynomial.compRingHom (X^2))):=by
  intro g hgY hgX;dsimp only[o];rw[sum_pow_char 2]
  apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
  rw[udi,udi,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
   Polynomial.coeff_map,Polynomial.coe_compRingHom]
  by_cases hj:j % 2=0
  .by_cases bb:j/2<g.natDegree/2+1
   .rw[Finset.sum_eq_single (j/2)]
    .rw[sq,Polynomial.monomial_mul_monomial,← sq,sum_pow_char 2,show j/2+j/2=j by omega,
      Polynomial.coeff_monomial_same,udi,show 2*(j/2)=j by omega]
     by_cases hi:i % 2=0
     .by_cases ba:i/2<(g.coeff j).natDegree/2+1
      .rw[Finset.sum_eq_single (i/2)]
       .rw[sq,Polynomial.monomial_mul_monomial,← sq,aT,show i/2+i/2=i by omega,
         show 2*(i/2)=i by omega,Polynomial.coeff_monomial_same]
       .intro r _ hne;rw[sq,Polynomial.monomial_mul_monomial]
        simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show r+r≠i by omega)]
       .intro h;exact absurd (Finset.mem_range.mpr ba) h
      .rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)];simp only[Polynomial.zero_comp]
       intro r hi';rw[sq,Polynomial.monomial_mul_monomial]
       simp only[Polynomial.coeff_monomial,Finsupp.single_apply,
        if_neg (show r+r≠i by have:=Finset.mem_range.mp hi';omega)]
     .rw[Finset.sum_eq_zero,hgX j i (by omega)];simp only[Polynomial.zero_comp]
      intro r _;rw[sq,Polynomial.monomial_mul_monomial]
      simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show r+r≠i by omega)]
    .intro y _ hne
     rw[sq,Polynomial.monomial_mul_monomial];simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show y+y≠j by omega),Polynomial.coeff_zero]
    .intro h;exact absurd (Finset.mem_range.mpr bb) h
   .rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (p:=g) (by omega),Polynomial.coeff_zero];simp only[Polynomial.zero_comp]
    intro y hj';rw[sq,Polynomial.monomial_mul_monomial]
    simp only[Polynomial.coeff_monomial,Finsupp.single_apply,
     if_neg (show y+y≠j by have:=Finset.mem_range.mp hj';omega),Polynomial.coeff_zero]
  .rw[Finset.sum_eq_zero,hgY j (by omega),Polynomial.coeff_zero];simp only[Polynomial.zero_comp]
   intro y _;rw[sq,Polynomial.monomial_mul_monomial]
   simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show y+y≠j by omega),Polynomial.coeff_zero]
 let H:ContactPoly (Polynomial Fld):=Polynomial.C (o (F.coeff 0))+Polynomial.C (o (F.coeff 2))*Polynomial.X
 let F2:ContactPoly (Polynomial Fld):=
  F.map (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.compRingHom (X^2))))
 have ae:F2=H^2:=by
  have bq:(2:ContactPoly (Polynomial Fld))=0:=CharTwo.two_eq_zero
  have bH:H^2=Polynomial.C ((o (F.coeff 0))^2)+Polynomial.C ((o (F.coeff 2))^2)*Polynomial.X^2:=by
   dsimp only[H];rw[map_pow,map_pow]
   linear_combination (Polynomial.C (o (F.coeff 0))*Polynomial.C (o (F.coeff 2))*Polynomial.X)*bq
  rw[bH,aF (F.coeff 0) (aM 0) (aL 0),aF (F.coeff 2) (aM 2) (aL 2)];apply Polynomial.ext;intro k
  rw[Polynomial.coeff_map,Polynomial.coe_mapRingHom];rcases (show k=0∨k=1∨k=2∨3≤k by omega) with rfl | rfl | rfl | hk3
  .simp[Polynomial.coeff_C_mul_X_pow]
  .simp[ah,Polynomial.coeff_C_mul_X_pow]
  .simp[Polynomial.coeff_C_mul_X_pow]
  .rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Polynomial.map_zero,
    Polynomial.coeff_add,Polynomial.coeff_C,if_neg (by omega),zero_add,
    Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
 have be:F≠0:=fun h0=> by rw[h0,Polynomial.natDegree_zero] at aK;omega
 have a3:F2≠0:=by
  have aw:Function.Injective (Polynomial.compRingHom (X^2:Polynomial Fld)):=
   fun p q h=> by
    have bm:(p-q).comp (X^2)=0:=by rw[sub_comp,sub_eq_zero];exact h
    exact sub_eq_zero.mp ((uhb (p-q)).mp bm)
  exact (Polynomial.map_ne_zero_iff (Polynomial.map_injective _ (Polynomial.map_injective _ aw))).mpr be
 have aa:H≠0:=fun h0=> a3 (by rw[ae,h0,zero_pow (by norm_num)])
 have a4:H.natDegree=1:=by
  have aY:F2.natDegree=2:=by
   have aw:Function.Injective (Polynomial.compRingHom (X^2:Polynomial Fld)):=
    fun p q h=> sub_eq_zero.mp ((uhb (p-q)).mp (by rw[sub_comp,sub_eq_zero];exact h))
   rw[← aK];exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ (Polynomial.map_injective _ aw)) F
  have h1:=Polynomial.natDegree_mul aa aa;rw[← sq,← ae,aY] at h1;omega
 have bB:wdeg wY H≤10345586:=by
  have bA:wdeg wY F2≤20691173:=by
   rw[ug4];intro k j i hnz
   have bk:((F.coeff k).coeff j).coeff i≠0:=fun h=> hnz (by simp[F2,h])
   exact (ug4 wY _ F).mp bs k j i bk
  have bj:=wdeg_mul wY aa aa;rw[← sq,← ae] at bj;omega
 have bC:wYZ 2 H≤468:=uBP8 ae bf;let SW:Finset Fld:=S.image am;let f:Fld→Polynomial Fld:=fun w=> P (w^2)
 let ax:Fld→Finset Idx:=fun w=> Az (w^2)
 have aW:SW.card=S.card:=Finset.card_image_of_injective S aU
 have d: ∀ w∈SW,w^2∈S:=by
  intro w hw;rcases Finset.mem_image.mp hw with ⟨z,hz,rfl⟩;rwa[al]
 have a5: ∀ w∈SW,evalContact (ubu H w) (f w)=0:=by
  intro w hw;have bo:w^2∈S:=d w hw
  have bh:ubu F2 w=ubu F (w^2):=by
   apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
   simp only[F2,ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
    Polynomial.coe_evalRingHom,Polynomial.coe_compRingHom,Polynomial.eval_comp,
    Polynomial.eval_pow,Polynomial.eval_X]
  have bl:(evalContact (ubu H w) (f w))^2=0:=by
   have h1:(evalContact (ubu H w) (f w))^2=evalContact (ubu (H^2) w) (f w):=by
    rw[sq,← upN,show ubu H w*ubu H w=ubu (H^2) w from by
     unfold ubu;rw[sq,Polynomial.map_mul]]
   rw[h1,← ae,bh];exact a8 (w^2) bo
  exact sq_eq_zero_iff.mp bl
 let au:=UniqueFactorizationMonoid.normalizedFactors H;let n:=au.filter fun G=> G.natDegree=0
 let c:=au.filter fun G=> 1≤G.natDegree
 have aP:au=n+c:=by
  ext G;simp only[n,c,Multiset.count_add,Multiset.count_filter]
  by_cases h0:G.natDegree=0
  .simp[h0]
  .simp[h0,show 1≤G.natDegree by omega]
 obtain ⟨uH,huH⟩:=UniqueFactorizationMonoid.prod_normalizedFactors (a:=H) aa
 have ak:n.prod*c.prod*(uH:ContactPoly (Polynomial Fld))=H:=by
  rw[← Multiset.prod_add,← aP];exact huH
 have aC:n.prod.natDegree=0:=by
  have bi: ∀ m:Multiset (ContactPoly (Polynomial Fld)),(∀ G∈m,G.natDegree=0)→m.prod.natDegree=0:=by
   intro m;induction m using Multiset.induction_on with
   | empty=> intro _;simp
   | cons a s ih=>
     intro h;rw[Multiset.prod_cons]
     exact Nat.eq_zero_of_le_zero (Polynomial.natDegree_mul_le.trans
      (by rw[h a (Multiset.mem_cons_self a s),ih (fun x hx=> h x (Multiset.mem_cons_of_mem hx))]))
  exact bi n fun G hG=> (Multiset.mem_filter.mp hG).2
 let e:BiPoly (Polynomial Fld):=n.prod.coeff 0;have aj:n.prod=Polynomial.C e:=Polynomial.eq_C_of_natDegree_eq_zero aC;have l:e≠0:=fun h0=> aa (by rw[← ak,aj,h0,map_zero,zero_mul,zero_mul])
 have aJ:c.prod≠0:=fun h0=> aa (by rw[← ak,h0,mul_zero,zero_mul])
 have aD:c.prod.natDegree=1:=by
  have bx:(uH:ContactPoly (Polynomial Fld)).natDegree=0:=Polynomial.natDegree_eq_zero_of_isUnit uH.isUnit
  have h1:(n.prod*c.prod*(uH:ContactPoly (Polynomial Fld))).natDegree=c.prod.natDegree:=by
   rw[Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr l |> fun h=> aj ▸ h) aJ) uH.ne_zero,
    Polynomial.natDegree_mul (aj ▸ Polynomial.C_ne_zero.mpr l) aJ,aC,bx,zero_add,add_zero]
  rw[ak,a4] at h1;exact h1.symm
 have aO:c.card=1:=by
  have bD:1≤c.card:=by
   by_contra h0;have he:c=0:=Multiset.card_eq_zero.mp (by omega)
   rw[he,Multiset.prod_zero,Polynomial.natDegree_one] at aD;omega
  have bE:c.card≤c.prod.natDegree:=by
   have bn: ∀ m:Multiset (ContactPoly (Polynomial Fld)),(∀ G∈m,Irreducible G∧1≤G.natDegree) →
     m.card≤m.prod.natDegree:=by
    intro m;induction m using Multiset.induction_on with
    | empty=> intro _;simp
    | cons a s ih=>
      intro h;have ha:=h a (Multiset.mem_cons_self a s);have hs: ∀ x∈s,Irreducible x∧1≤x.natDegree:=fun x hx=> h x (Multiset.mem_cons_of_mem hx)
      have bc:s.prod≠0:=Multiset.prod_ne_zero (s:=s) fun h0=> (hs 0 h0).1.ne_zero rfl
      rw[Multiset.card_cons,Multiset.prod_cons,Polynomial.natDegree_mul ha.1.ne_zero bc];have:=ih hs;omega
   exact bn c fun G hG=> ⟨UniqueFactorizationMonoid.irreducible_of_normalized_factor G
    (Multiset.mem_filter.mp hG).1,(Multiset.mem_filter.mp hG).2⟩
  omega
 obtain ⟨H1,hfacs1_eq⟩:=Multiset.card_eq_one.mp aO;have a1:H1∈c:=by rw[hfacs1_eq];exact Multiset.mem_singleton_self H1
 have ab:Irreducible H1:=UniqueFactorizationMonoid.irreducible_of_normalized_factor H1 (Multiset.mem_filter.mp a1).1;have aH:H1.natDegree=1:=by simpa [hfacs1_eq] using aD
 have ad:Polynomial.C e*H1*(uH:ContactPoly (Polynomial Fld))=H:=by
  simpa [aj,hfacs1_eq] using ak
 let ag:=SW.filter fun w=> triEval e w (f w)=0
 let ac:=SW.filter fun w=> evalContact (ubu H1 w) (f w)=0
 have aS:SW ⊆ ag ∪ ac:=by
  intro w hw;have h0:=a5 w hw;rw[← ad] at h0
  have aq: ∀ A B:ContactPoly (Polynomial Fld),ubu (A*B) w=ubu A w*ubu B w:=
   fun A B=> by unfold ubu;exact Polynomial.map_mul _
  rw[aq,aq,upN,upN] at h0
  have bd:evalContact (ubu (uH:ContactPoly (Polynomial Fld)) w) (f w)≠0:=by
   rcases uH.isUnit with ⟨v,hv⟩;intro bp
   have h1:=congrArg (fun q=> evalContact (ubu q w) (f w)) v.mul_inv
   rw[aq,upN,hv,bp,zero_mul] at h1
   have:evalContact (ubu (1:ContactPoly (Polynomial Fld)) w) (f w)=1:=by
    unfold ubu evalContact;simp
   rw[this] at h1;exact one_ne_zero h1.symm
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right bd) with hG | hH1v
  .exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw,by simpa [ubu,evalContact,triEval] using hG⟩)
  .exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw,hH1v⟩)
 have aV:wdeg wY (Polynomial.C e)≤10345586:=by
  have h1:=wdeg_mul wY (Polynomial.C_ne_zero.mpr l) (mul_ne_zero ab.ne_zero uH.ne_zero);rw[← mul_assoc,ad] at h1;omega
 have aZ:e.natDegree≤9:=by
  have h1:wdegBiDom wY e≤10345586:=by simpa using u5x aV 0
  have h2:=uu2 wY e l;have bG:=h2.trans h1;have hw:wY=1048575:=rfl;rw[hw] at bG;omega
 have a0:wYZ 2 (Polynomial.C e)≤468:=by
  have h1:=wYZ_mul 2 (Polynomial.C_ne_zero.mpr l) (mul_ne_zero ab.ne_zero uH.ne_zero);rw[← mul_assoc,ad] at h1;omega
 have bz:(ag.card:ℚ)≤(1000000000000:ℚ):=by
  have bg:=un4 u₀ u₁ 2 (by omega) e 9 468 l aZ
   (fun j a=> by simpa only[Polynomial.coeff_C_zero] using unG a0 0 j a) ag f ax
   (fun w hw=> hP (w^2) (d w (Finset.mem_filter.mp hw).1))
   (fun w hw=> (Finset.mem_filter.mp hw).2)
   (fun w hw=> ap (w^2) (d w (Finset.mem_filter.mp hw).1))
   (fun w hw i hi=> (ao (w^2) (d w (Finset.mem_filter.mp hw).1) i).mp hi)
   (fun w hw=> av (w^2) (d w (Finset.mem_filter.mp hw).1))
  refine bg.trans (max_le (by norm_num) ?_)
  unfold uhQ;norm_num[N,wY,A]
 have aG:wdeg wY H1≤10345586:=by
  have h1:=wdeg_mul wY ab.ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr l) uH.ne_zero);have az:H1*(Polynomial.C e*(uH:ContactPoly (Polynomial Fld)))=H:=by rw[← ad];ring
  rw[az] at h1;omega
 have aI:wYZ 2 H1≤468:=by
  have h1:=wYZ_mul 2 ab.ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr l) uH.ne_zero);have az:H1*(Polynomial.C e*(uH:ContactPoly (Polynomial Fld)))=H:=by rw[← ad];ring
  rw[az] at h1;omega
 have aR:(ac.card:ℚ)≤((ai:ℕ):ℚ):=by
  by_cases aN:contactDeriv H1=0
  .simpa using a7 u₀ u₁ 2 (Or.inr rfl) H1 ab aN aH (by omega) (fun _=> aG) aI
    ac f ax (fun w hw=> hP (w^2) (d w (Finset.mem_filter.mp hw).1))
    (fun w hw=> (Finset.mem_filter.mp hw).2)
    (fun w hw=> ap (w^2) (d w (Finset.mem_filter.mp hw).1))
    (fun w hw i=> ao (w^2) (d w (Finset.mem_filter.mp hw).1) i)
    (fun w hw=> av (w^2) (d w (Finset.mem_filter.mp hw).1))
  .have bt:=uAqD u₀ u₁ (Or.inr rfl) ab aH aG
    (fun k j i=> unG aI k j i) aN ac f ax
    (fun w hw=> hP (w^2) (d w (Finset.mem_filter.mp hw).1))
    (fun w hw=> (Finset.mem_filter.mp hw).2)
    (fun w hw=> ap (w^2) (d w (Finset.mem_filter.mp hw).1))
    (fun w hw i hi=> (ao (w^2) (d w (Finset.mem_filter.mp hw).1) i).mp hi)
    (fun w hw=> av (w^2) (d w (Finset.mem_filter.mp hw).1))
   exact bt.trans (by exact_mod_cast aX)
 have a9:S.card≤ag.card+ac.card:=by
  rw[← aW];exact (Finset.card_le_card aS).trans (Finset.card_union_le _ _)
 have bF:(S.card:ℚ)≤(ag.card:ℚ)+(ac.card:ℚ):=by exact_mod_cast a9
 push_cast at aR ⊢;linarith
lemma uAXV {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  [UniqueFactorizationMonoid (ContactPoly R)]
  {Q F:ContactPoly R}(a:contactDeriv Q=0)(b:Irreducible F)(c:F∣Q)(d:contactDeriv F≠0):F^2∣Q:=by
 obtain ⟨G,rfl⟩:=c
 have f:Prime F:=UniqueFactorizationMonoid.irreducible_iff_prime.mp b
 have e: ¬ F∣contactDeriv F:=by
  rw[uAdu 1 (by decide) b.ne_zero]
  exact d
 rw[urS] at a
 have g:F∣contactDeriv F*G:=by
  refine ⟨contactDeriv G,?_⟩
  calc
   contactDeriv F*G =
     contactDeriv F*G+(F*contactDeriv G+F*contactDeriv G):=by
    rw[CharTwo.add_self_eq_zero,add_zero]
   _=(contactDeriv F*G+F*contactDeriv G)+F*contactDeriv G:=(add_assoc _ _ _).symm
   _=F*contactDeriv G:=by rw[a,zero_add]
 obtain ⟨H,rfl⟩:=(f.dvd_or_dvd g).resolve_left e
 exact ⟨H,by rw[sq,mul_assoc]⟩
lemma uCZH
  {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  [UniqueFactorizationMonoid (ContactPoly R)]
  {Q F:ContactPoly R}(f:Q≠0)(i:Q.natDegree≤3)(e:contactDeriv Q=0)(a:Irreducible F)(b:F∣Q)(j:1≤F.natDegree)(d:contactDeriv F≠0):F.natDegree=1:=by obtain ⟨G,hG⟩:=uAXV e a b d;have g:G≠0:=fun h=> f (by rw[hG,h,mul_zero]);have c:=natDegree_mul (pow_ne_zero 2 a.ne_zero) g;rw[natDegree_pow,← hG] at c;omega
def QuadraticCount (a:ℕ):Prop:=
 ∀ (u₀ u₁:Idx→Fld) (F:Poly),Irreducible F→contactDeriv F=0 →
  F.natDegree=2→F.coeff 1≠0→wdeg wY F≤20691173→wYZ 1 F≤195 →
  ∀ (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx),
   (∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧ut3 u₀ u₁ (Az z)) →
   (∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
   (∀ z∈S,evalContact (ubu F z) (P z)=0)→S.card≤a
def CubicCount (a:ℕ):Prop:=
 ∀ (u₀ u₁:Idx→Fld) (F:Poly),Irreducible F→contactDeriv F=0 →
  F.natDegree=3→wdeg wY F≤20691173→wYZ 1 F≤195 →
  ∀ (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx),
   (∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧ut3 u₀ u₁ (Az z)) →
   (∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
   (∀ z∈S,evalContact (ubu F z) (P z)=0)→S.card≤a
noncomputable def factorPrice (a b d c:ℕ)(F:Poly):ℕ:=by
 classical
 exact if F.natDegree=1 then a
  else if F.natDegree=2 then
   if F.coeff 1=0 then b+1000000000000 else d
  else c
def PositiveFactorCount (a b d c:ℕ):Prop:=
 ∀ (u₀ u₁:Idx→Fld) (Q F:Poly),Q≠0→contactDeriv Q=0 →
  Q.natDegree≤3→wdeg wY Q≤20691173→wYZ 1 Q≤195 →
  F∣Q→Irreducible F→1≤F.natDegree →
  ∀ (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx),
   (∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧ut3 u₀ u₁ (Az z)) →
   (∀ z∈S,∀ i:Idx,i∈Az z ↔
    (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
   (∀ z∈S,evalContact (ubu F z) (P z)=0) →
   S.card≤factorPrice a b d c F
lemma uC8Z {b c o m:ℕ}(l:LinearFactorBound b c)(p:QuadraticCount o)(q:CubicCount m)(r:0x9184e72a000≤b)(s:0x9184e72a000≤c):
  PositiveFactorCount b c o m:=by
 intro u₀ u₁ Q F hQ hDQ hQdeg hQW hQZ hdiv hirr hpos S P Az hP hmatch onF;obtain ⟨G,eq⟩:=hdiv;have k:G≠0:=fun hz=> hQ (by rw[eq,hz,mul_zero])
 have w:=natDegree_mul hirr.ne_zero k;have x:=wdeg_mul wY hirr.ne_zero k;have hz:=wYZ_mul 1 hirr.ne_zero k;rw[← eq] at w x hz;have a:wdeg wY F≤20691173:=by omega
 have j:wYZ 1 F≤468:=by omega
 have n: ∀ z∈S,∀ i,i∈Az z ↔
   (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^1*u₁ i:=by
  simpa only[pow_one] using hmatch
 have g:=fun z h=> (hP z h).1
 have e:=fun z h=> (hP z h).2.1
 have f:=fun z h=> (hP z h).2.2
 by_cases hD:contactDeriv F=0
 .rcases (show F.natDegree=1∨F.natDegree=2∨F.natDegree=3 by omega) with d | d | d
  .have y:=l u₀ u₁ 1 (Or.inl rfl) F hirr hD d a (by intro h;omega) j
    S P Az g onF e n f
   simp only[factorPrice,d,if_pos rfl] at ⊢ y;exact_mod_cast y
  .by_cases h1:F.coeff 1=0
   .have y:=uBlN l s u₀ u₁ hD d h1 a j
     S P Az g onF e hmatch f
    simp[factorPrice,d,h1];exact_mod_cast y
   .simpa [factorPrice,d,h1] using
     p u₀ u₁ F hirr hD d h1 a (by omega) S P Az hP hmatch onF
  .simpa [factorPrice,d] using q u₀ u₁ F hirr hD d a (by omega) S P Az hP hmatch onF
 .have d:=uCZH hQ hQdeg hDQ hirr ⟨G,eq⟩ hpos hD
  obtain ⟨H,hH⟩:=uAXV hDQ hirr ⟨G,eq⟩ hD;have v:H≠0:=fun h=> hQ (by rw[hH,h,mul_zero])
  have t:=wdeg_mul wY (pow_ne_zero 2 hirr.ne_zero) v;rw[← hH,sq,wdeg_mul wY hirr.ne_zero hirr.ne_zero] at t
  have y:=uAqD u₀ u₁ (Or.inl rfl) hirr d (by omega)
   (unG j) hD S P Az g onF e
   (fun z h i hi=> (n z h i).mp hi) f
  simp[factorPrice,d];exact (show S.card≤0x9184e72a000 by exact_mod_cast y).trans r
end ProximityPrize.SubmissionBinaryLower.uACw
section
open Lean Elab Command
namespace ProximityPrize.SubmissionBinaryLower.uACt
open Polynomial ubi utQ uwO
open urL uAQS BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
local notation "triEval" => BCHKSSubstitutionVanish.triEval
private lemma uAAD {R:Type*} [CommRing R](P:Polynomial R[X])(a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=> simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=> simp only[map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial];simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]

/-- Remove coefficients already forced to vanish by the ordinary order rows. -/
private noncomputable def drop70 {K:Type*} [Field K](n:ℕ)(p:Polynomial K[X]):Polynomial K[X]:=
 (Polynomial.divX^[n]) p
private lemma uAEl {K:Type*} [Field K](n:ℕ)(p:Polynomial K[X])(a:ℕ):
 (drop70 n p).coeff a=p.coeff (a+n):=by
 unfold drop70
 induction n generalizing p with
 | zero=>simp
 | succ n ih=>
  rw[Function.iterate_succ_apply,ih,Polynomial.coeff_divX,Nat.add_assoc]
private noncomputable def uA8X {K:Type*} [Field K](n:ℕ):Polynomial K[X] →ₗ[K] Polynomial K[X] where
 toFun:=drop70 n
 map_add':=by
  intro p q;apply Polynomial.ext;intro i;simp only[uAEl,coeff_add]
 map_smul':=by
  intro k p;apply Polynomial.ext;intro i;simp only[RingHom.id_apply,uAEl,Polynomial.coeff_smul]

private lemma lift70 {K:Type*} [Field K] {n:ℕ} {p q:Polynomial K[X]}(a:∀ j < n,p.coeff j=0)(b:q∣uA8X n p):q∣p:=by
 have back:p=drop70 n p*Polynomial.X^n:=by
  apply Polynomial.ext;intro i
  by_cases h:n ≤ i
  .obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le h
   rw[add_comm n,Polynomial.coeff_mul_X_pow,uAEl]
  .rw[a i (by omega),Polynomial.coeff_mul_X_pow',if_neg h]
 rw[back];exact dvd_mul_of_dvd_left b _

def tailCost (T d H e s:ℕ):ℕ:=
 (∑ l:Fin s,(s-l.val))*(e*(T+1))+
 (∑ l:Fin s,(s-l.val)*(d-(e+1)*(s-l.val)+1))*H
theorem interpolate {K I:Type*} [Field K] [CharP K 2] [Fintype I] {w q W T d H:ℕ}
  (x:I→ K) (y:I→ K[X]) (hy: ∀ i,(y i).natDegree≤ q) (r:I→ℕ)
  (E:Finset I) (tail:I→ Polynomial K[X]) (e s:I→ℕ)
  (nonzero: ∀ i∈E,tail i≠0) (bounded: ∀ i∈E,InBox (tail i) (e i) H)
  (span:w*d≤ W) (seed:q*d≤ T)
  (m:ℕ) (paid:∀ i∈E,m+s i≤r i)
  (width: ∀ i∈E,m+(e i+1)*s i≤ d) (height: ∀ i∈E,H*s i≤ T-q*m)
  (fee:Fintype.card (OrdRows r q T)+(∑ i∈E,tailCost (T-q*m) (d-m) H (e i) (s i)) <
   Fintype.card (Columns w q W T d)):
  ∃ G:BiPoly (Polynomial K),G≠0∧G.natDegree≤ d ∧
   (∀ j i,((G.coeff j).coeff i).natDegree≤ T) ∧
   (∀ z (P:K[X]),P.natDegree≤ w→(triEval G z P).natDegree≤ W) ∧
   ucT.Weighted.ubm G w≤ W ∧
   (∀ i,ucV.OrdGE G (x i) (y i) (r i)) ∧
   ∀ i∈E,∀ l< s i,(tail i)^(s i-l)∣
    (Polynomial.Bivariate.swap (ucV.lineShift G (x i) (y i))).coeff l:=by
 classical
 let C₀:=Columns w q W T d
 let R₀:=OrdRows r q T
 let L:=Σ i:E,Fin (s i.val)
 let b (j:L):=s j.1.val-j.2.val
 let dh (j:L):=e j.1.val*b j
 let sh (j:L):=H*b j
 let D (j:L):=d-m-(e j.1.val+1)*b j
 let ZH (j:L):=T-q*m-sh j
 have bd (j:L):m+b j+dh j≤d:=by
  have h:=Nat.mul_le_mul_left (e j.1.val+1) (show b j≤s j.1.val from Nat.sub_le ..)
  have h':=width _ j.1.property
  rw[add_mul,one_mul] at h
  unfold dh
  omega
 have bs (j:L):sh j≤ T-q*m:=(Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans (height j.1 j.1.property)
 have completeD (j:L):D j+dh j+(m+b j)=d:=by
  have h:=bd j
  unfold D
  unfold dh at h ⊢
  rw[add_mul,one_mul]
  omega
 have completeH (j:L):ZH j+sh j=T-q*m:=Nat.sub_add_cancel (bs j)
 let shifted (i:I):(C₀→ K)→ₗ[K]BiPoly (Polynomial K):=
  (u9i.uAF8 (x i) (y i)).comp (polyLinear w q W T d)
 let O:(C₀→ K)→ₗ[K](R₀→ K):=
  {toFun:=fun v ⟨i,j,k,a⟩=> (((shifted i v).coeff j.val).coeff k.val).coeff a.val
   map_add':=fun u v=> by funext ⟨i,j,k,a⟩;simp[coeff_add]
   map_smul':=fun a v=> by funext ⟨i,j,k,l⟩;simp[Polynomial.coeff_smul] }
 let J₀ (j:L):(C₀→ K)→ₗ[K]Polynomial K[X]:=
  ((Polynomial.lcoeff (Polynomial K[X]) j.2.val).restrictScalars K).comp
   ((swappedShift (x j.1) (y j.1)).comp (polyLinear w q W T d))
 let J (j:L):=(uA8X (m+b j)).comp (J₀ j)
 let Q (j:L):=(tail j.1)^(b j)
 have qcap (j:L):InBox (Q j) (dh j) (sh j):=by
  simpa only [Q,dh,sh,Nat.mul_comm (e j.1.val),Nat.mul_comm H]
   using box_pow (bounded j.1 j.1.property) (b j)
 have jq (j:L) (v:C₀→ K):InBox (J j v) (D j+dh j) (ZH j+sh j):=by
  have box:InBox (J₀ j v) d T:=jet_box v (x j.1) (y j.1) (hy j.1) seed j.2.val
  change InBox (drop70 (m+b j) (J₀ j v)) _ _
  constructor
  ·apply natDegree_le_iff_coeff_eq_zero.mpr
   intro i hi
   rw[uAEl]
   exact coeff_eq_zero_of_natDegree_lt (box.1.trans_lt (by have:=completeD j;omega))
  ·intro i
   rw[uAEl,completeH]
   -- Dropping the first m+b coefficients also lowers the seed degree.
   change (((Polynomial.Bivariate.swap (ucV.lineShift (poly v) (x j.1) (y j.1))).coeff j.2.val).coeff
     (i+(m+b j))).natDegree≤T-q*m
   rw[uAAD]
   exact (uAlx v (x j.1) (y j.1) (hy j.1) seed _ _).trans
     (Nat.sub_le_sub_left (Nat.mul_le_mul_left q (by omega)) T)
 have growth (j:L):
   (D j+dh j+1)*(ZH j+sh j+1)≤(D j+1)*(ZH j+1)+
    (b j*(e j.1.val*(T-q*m+1))+b j*(D j+1)*H):=by
  rw[←completeH j]
  dsimp only[dh,sh]
  exact le_of_eq (by ring)
 have all:=Finset.sum_le_sum (fun j (_:j∈Finset.univ)=> growth j)
 rw[Finset.sum_add_distrib] at all
 have fees:(∑ j:L,(b j*(e j.1.val*(T-q*m+1))+b j*(D j+1)*H)) =
   ∑ i∈E,tailCost (T-q*m) (d-m) H (e i) (s i):=by
  rw[Fintype.sum_sigma,←Finset.sum_coe_sort E]
  apply Finset.sum_congr rfl
  intro i hi
  simp only[tailCost,D,b,Finset.sum_mul,Finset.sum_add_distrib]
 rw[fees] at all
 have sc:Fintype.card R₀+(∑ j:L,(D j+dh j+1)*(ZH j+sh j+1)) <
   Fintype.card C₀+(∑ j:L,(D j+1)*(ZH j+1)):=by
  have fee':Fintype.card R₀+(∑ i∈E,tailCost (T-q*m) (d-m) H (e i) (s i))< Fintype.card C₀:=fee
  omega
 obtain ⟨v,vne,vord,vjets⟩:=uAd9 O J Q D ZH dh sh
  (fun j=> pow_ne_zero _ (nonzero _ j.1.property)) qcap jq sc
 have pzero:poly (0:C₀→ K)=0:=(polyLinear w q W T d).map_zero
 refine ⟨poly v,fun h=> vne (uBB1 w q W T d (h.trans pzero.symm)),uAWL v,
  (uABb v span).1, ?_, ?_, ?_, ?_⟩
 ·intro z P hp
  exact uAm3 (poly v) z P w W hp (uABb v span).2
 ·unfold ucT.Weighted.ubm
  apply Finset.sup_le
  intro j hj
  have hne:(poly v).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have hd:=(uABb v span).2 j ((poly v).coeff j).natDegree
   (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hne)
  omega
 ·intro i
  apply uAjK v _ _ (hy i) seed
  intro j k l
  exact congrFun vord ⟨i,j,k,l⟩
 ·intro i hi l ls
  have ho:ucV.OrdGE (poly v) (x i) (y i) (r i):=by
   apply uAjK v _ _ (hy i) seed
   intro j k a
   exact congrFun vord ⟨i,j,k,a⟩
  apply lift70 (n:=m+(s i-l))
  ·intro j hj
   rw[uAAD]
   exact ho l j (by have:=paid i hi;omega)
  ·exact vjets (⟨⟨i,hi⟩,⟨l,ls⟩⟩:L)
lemma capture {K I:Type*} [Field K] [Fintype I] [DecidableEq I](x:I↪K)(y:I→ K[X])(G:BiPoly (Polynomial K))(z:K)(P:K[X])(m boost W:ℕ)(c b d:Finset I)(n:d⊆c)(e:I→ Polynomial K[X])(depth:I→ℕ)(j: ∀ i∈c,P.eval (x i)=(y i).eval z)(aa: ∀ i,ucV.OrdGE G (x i) (y i)
   (m+(if i∈b then depth i else 0)+(if i∈d then boost else 0)))(o: ∀ i∈b,∀ l< depth i,(e i)^(depth i-l)∣
   (Polynomial.Bivariate.swap (ucV.lineShift G (x i) (y i))).coeff l)(s: ∀ i∈b,i∉c →
   ((e i).map (evalRingHom z)).eval (P.eval (x i)-(y i).eval z)=0)(k:(triEval G z P).natDegree≤ W)(q:W< m*c.card+(∑ i∈b,depth i)+boost*d.card):
  triEval G z P=0:=by
 classical
 by_contra ne
 let a (i:I):=(if i∈c then m else 0)+(if i∈b then depth i else 0)+
  (if i∈d then boost else 0)
 have w (i:I) (_:i∈(Finset.univ:Finset I)):(X-C (x i))^(a i)∣triEval G z P:=by
  by_cases h:i∈c
  .have r:=ucV.uAF2 G (x i) z (y i) P _
    (aa i) (j i h) ne
   apply (le_rootMultiplicity_iff (p:=triEval G z P) ne).mp;simpa only[a,ite_eq_left h] using r
  have g:i∉d:=fun f=> h (n f)
  by_cases t:i∈b
  .rw[show a i=depth i by simp[a,h,g,t]]
   exact uBE8 G (x i) z (y i) P (e i) (depth i) (s i t h) (o i t)
  .simp only[a,ite_eq_right h,ite_eq_right g,ite_eq_right t,zero_add,pow_zero,one_dvd]
 have cap:=(ubY.utE Finset.univ x x.injective
  (triEval G z P) ne a w).trans k
 have v:(∑ i:I,a i)=m*c.card+(∑ i∈b,depth i)+boost*d.card:=by
  simp only[a,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
 exact (not_le_of_gt q) (v ▸ cap)
end ProximityPrize.SubmissionBinaryLower.uACt
end
end
end UnitGroupOfBetaKernelGroupedTail

section UnitFactorAssemblyS36410
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace ProximityPrize.SubmissionBinaryLower.BinaryHeadroom
open Polynomial ubi ubw ubt
open up5 (A)
/-
The cubic limits the number of factors. A quintic of multiplicity nine
bounds the seed degree of each common factor by 166. For factors that
separate,the resultant has degree at most 159 and height at most 5078.
-/
lemma uCDf:
  (2097152:ℤ)*localSize 7 3 1 916<sourceSize 1048575 20673239 3 1 916:=by
 unfold sourceSize localSize;rw[fmE_eq,fmG_eq,fmR_eq,fmL_eq];decide +kernel
lemma uCDe {K I:Type*} [Field K] [CharP K 2] [Fintype I](n:Fintype.card I=2097152)(x:I ↪ K)(y:I→K[X])(a: ∀ i,(y i).natDegree≤1):
  ∃ Q:ContactPoly (Polynomial K),Q≠0∧contactDeriv Q=0∧Q.natDegree≤3 ∧
   wdeg 1048575 Q≤20673239∧wYZ 1 Q≤916 ∧
   ∀ (z:K)(P:K[X])(S:Finset I),P.natDegree≤1048575→A≤S.card →
    (∀ i∈S,P.eval (x i)=(y i).eval z)→evalContact (ubu Q z) P=0:=by
 exact uA9A x y a 1048575 20673239 7 3 A 916
  (by decide) (by decide) (by decide) (by decide) (by rw[n];exact uCDf)
lemma uDKc:
  (2097152:ℤ)*localSize 9 5 1 166<sourceSize 1048575 26579879 5 1 166:=by
 unfold sourceSize localSize;rw[fmE_eq,fmG_eq,fmR_eq,fmL_eq];decide +kernel
lemma uDKb {K I:Type*} [Field K] [CharP K 2] [Fintype I](n:Fintype.card I=2097152)(x:I ↪ K)(y:I→K[X])(a: ∀ i,(y i).natDegree≤1):
  ∃ Q:ContactPoly (Polynomial K),Q≠0∧contactDeriv Q=0∧Q.natDegree≤5 ∧
   wdeg 1048575 Q≤26579879∧wYZ 1 Q≤166 ∧
   ∀ (z:K)(P:K[X])(S:Finset I),P.natDegree≤1048575→A≤S.card →
    (∀ i∈S,P.eval (x i)=(y i).eval z)→evalContact (ubu Q z) P=0:=by
 exact uA9A x y a 1048575 26579879 9 5 A 166
  (by decide) (by decide) (by decide) (by decide) (by rw[n];exact uDKc)
end ProximityPrize.SubmissionBinaryLower.BinaryHeadroom
namespace ProximityPrize.SubmissionBinaryLower.uAYS
open Polynomial ReedSolomon ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open up5 (A ut3)
open ubx (linePow ugF udz)
open ubi ubw ucq uzn uiw
open utP (wdegBiDom)
open udD (u5x uu2)
open uACw
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Poly" => ContactPoly (Polynomial Fld)
/- A common irreducible factor belongs to a small invariant divisor of both
interpolants. In characteristic two a non-invariant factor occurs squared. -/
private lemma uBgW {Q G F:Poly}(i:Q≠0)(e:contactDeriv Q=0)(m:Q.natDegree≤3)(n:wdeg wY Q≤20673239)(f:G≠0)(d:contactDeriv G=0)(o:wYZ 1 G≤166)(a:Irreducible F)(q:F∣Q)(g:F∣G):
  ∃ H:Poly,H≠0∧contactDeriv H=0∧H.natDegree≤3∧wdeg wY H≤20673239∧wYZ 1 H≤166∧F∣H:=by
 have c:∃ H:Poly,H≠0∧contactDeriv H=0∧F∣H∧H∣Q∧H∣G:=by
  by_cases h:contactDeriv F=0
  .exact ⟨F,a.ne_zero,h,dvd_refl F,q,g⟩
  .exact ⟨F^2,pow_ne_zero _ a.ne_zero,uAck F,⟨F,sq F⟩,
    uAXV e a q h,uAXV d a g h⟩
 obtain ⟨H,nH,dH,dvd,⟨J,j⟩,⟨L,l⟩⟩:=c;have b:J≠0:=fun h=>i (by rw[j,h,mul_zero])
 have k:L≠0:=fun h=>f (by rw[l,h,mul_zero])
 rw[j,natDegree_mul nH b] at m;rw[j,wdeg_mul wY nH b] at n;rw[l,wYZ_mul 1 nH k] at o;exact ⟨H,nH,dH,by omega,by omega,by omega,dvd⟩
/- Factors absent from the second interpolant give a nonzero resultant. -/
private lemma uDKw (u₀ u₁:Idx→Fld) {Q G F:Poly}(v:Q≠0)(x:Q.natDegree≤3)(wQ:wdeg wY Q≤20673239)(zQ:wYZ 1 Q≤916)(t:G≠0)(l:G.natDegree≤5)(wG:wdeg wY G≤26579879)(zG:wYZ 1 G≤166)(b:Irreducible F)(d:1≤F.natDegree)(q:F∣Q)(g:¬F∣G)(S:Finset Fld)(P:Fld→Polynomial Fld)(Az:Fld→Finset Idx)(c:∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧ut3 u₀ u₁ (Az z))(o:∀ z∈S,∀ i:Idx,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)(p:∀ z∈S,evalContact (ubu F z) (P z)=0)(r:∀ z∈S,evalContact (ubu G z) (P z)=0):
  S.card≤8600000000000:=by
 obtain ⟨J,j⟩:=q;have e:J≠0:=fun h=>v (by rw[j,h,mul_zero])
 rw[j,natDegree_mul b.ne_zero e] at x;rw[j,wdeg_mul wY b.ne_zero e] at wQ;rw[j,wYZ_mul 1 b.ne_zero e] at zQ;have y:wdeg wY F≤20673239:=by omega
 have zF:wYZ 1 F≤916:=by omega
 let R:=Polynomial.resultant F G F.natDegree 5
 have w:R≠0:=by
  apply uABr F G F.natDegree 5
   (u7W b d) rfl d l t
  exact fun h=>g (u3T.uBPj b d h)
 have s:R.natDegree≤159:=by
  have f:wY=1048575:=rfl
  have h:=uu4 F G wY 20673239 26579879 F.natDegree 5
   y wG (by rw[f];omega)
  refine (uAVb R wY (by decide)).trans
   ((Nat.div_le_div_right h).trans ?_)
  rw[f];omega
 have zR:∀ j a,((R.coeff j).coeff a).natDegree≤5078:=by
  intro k a
  exact (uAEf F G F.natDegree 5 916 166
   (unG zF) (unG zG) k a).trans (by omega)
 have m:∀ z∈S,triEval R z (P z)=0:=fun z hz=>
  uxP F G F.natDegree 5 le_rfl l (by omega) z (P z) (p z hz) (r z hz)
 have n:=up5.un4 u₀ u₁ 1 le_rfl R 159 5078 w s zR S P Az
  (fun z hz=>(c z hz).1) m (fun z hz=>(c z hz).2.1)
  (fun z hz i hi=>by simpa only[pow_one] using (o z hz i).mp hi)
  (fun z hz=>(c z hz).2.2)
 have pay:(S.card:ℚ)≤(8600000000000:ℚ):=by
  refine n.trans (max_le (by norm_num) ?_)
  unfold up5.uhQ;norm_num[N,wY,A]
 exact_mod_cast pay
private def degreeBudget (a b c e d:ℕ):ℕ:=
 if d=0 then 0
 else if d=1 then a
 else if d=2 then max (2*a) (max (b+1000000000000) c)
 else max (3*a) (max (a+max (b+1000000000000) c) e)
def lineCap (a b d c:ℕ):ℕ:=
 145883714208+degreeBudget a b d c 3

/- The outer degree of the positive factors is charged against the same
   weight as the Y-degree of the remaining curve. -/
private lemma uCRb {R:BiPoly (Polynomial Fld)} {U:Poly}
  (hr:R≠0) (hu:U≠0) (e:Polyˣ)
  (bound:wdeg wY (Polynomial.C R*U*(e:Poly))≤20673239) :
  R.natDegree≤19 ∧ (U.natDegree=3 → R.natDegree≤16):=by
 rw[wdeg_mul wY (mul_ne_zero (Polynomial.C_ne_zero.mpr hr) hu) e.ne_zero,
    wdeg_mul wY (Polynomial.C_ne_zero.mpr hr) hu] at bound
 have r:R.natDegree*wY≤wdeg wY (Polynomial.C R):=by
  refine (uu2 wY R hr).trans ?_
  simpa only [Polynomial.coeff_C_zero,zero_mul,Nat.sub_zero] using
   u5x (wY:=wY) (Fpoly:=Polynomial.C R) le_rfl 0
 have u:=udD.uxR (wY:=wY) (Fpoly:=U)
   le_rfl U.natDegree (by rw[Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hu)
 -- Keep the weight expressions opaque to arithmetic.
 have total:R.natDegree*1048575 + U.natDegree*1048574≤20673239:=by
  change R.natDegree*wY + U.natDegree*(wY-1)≤20673239
  omega
 omega

private lemma uCRZ (a b q c d:ℕ)(h:d≤3)(e:0xae9f7bcc000≤a) :
  (if d=3 then 145883714208 else 174119169887)+degreeBudget a b q c d≤lineCap a b q c:=by
 interval_cases d <;> simp[lineCap,degreeBudget] <;> omega

private lemma uBkp (d e q c:ℕ) {a b:ℕ}(h:a+b≤3):
  degreeBudget d e q c a+degreeBudget d e q c b≤degreeBudget d e q c (a+b):=by
 have f:a≤3:=by omega
 have g:b≤3:=by omega
 interval_cases a<;>interval_cases b<;>simp_all [degreeBudget]<;>omega
private lemma uCCo (a b q c:ℕ) {F:Poly}(e:1≤F.natDegree)(d:F.natDegree≤3):
  max a (factorPrice a b q c F)≤degreeBudget a b q c F.natDegree:=by
 classical
 rcases (show F.natDegree=1∨F.natDegree=2∨F.natDegree=3 by omega) with h|h|h <;>
  simp[factorPrice,h,degreeBudget]<;>(try split_ifs)<;>omega
private lemma uDzS (b d q c:ℕ)(m:Multiset Poly)(f:Poly→Finset Fld)(j: ∀ x∈m,x≠0)(k: ∀ x∈m,1≤x.natDegree)(g:m.prod.natDegree≤3)(e: ∀ x∈m,(f x).card≤max b (factorPrice b d q c x)):
  (m.toFinset.biUnion f).card≤degreeBudget b d q c m.prod.natDegree:=by
 classical
 induction m using Multiset.induction_on with
 | empty=> simp[degreeBudget]
 | cons x l ih=>
  have n:=j x (Multiset.mem_cons_self _ _);have i:=fun a ha=> j a (Multiset.mem_cons_of_mem ha)
  have h0:l.prod≠0:=Multiset.prod_ne_zero (s:=l) fun h=> i 0 h rfl
  rw[Multiset.prod_cons,natDegree_mul n h0] at g ⊢;rw[Multiset.toFinset_cons,Finset.biUnion_insert];refine (Finset.card_union_le _ _).trans ((Nat.add_le_add ?_ ?_).trans (uBkp b d q c g))
  .exact (e x (Multiset.mem_cons_self _ _)).trans
    (uCCo b d q c (k x (Multiset.mem_cons_self _ _)) (by omega))
  .exact ih i (fun a ha=> k a (Multiset.mem_cons_of_mem ha)) (by omega)
    (fun a ha=> e a (Multiset.mem_cons_of_mem ha))
lemma uCS0 {d g l k:ℕ}(aj:0xae9f7bcc000≤d)(aJ:PositiveFactorCount d g l k):
  LineExactAgreementBound BinaryIRSProfile.domain (wY+1) A
   (lineCap d g l k:ℝ):=by
 intro u₀ u₁
 let o (z:Fld) (Q:Polynomial Fld):Finset Idx:=
  polynomialAgreementSet BinaryIRSProfile.domain (fun i=> u₀ i+z*u₁ i) Q
 let pred (z:Fld):Prop:=
  ∃ P:Polynomial Fld,P.natDegree≤wY ∧
   A≤(o z P).card∧ut3 u₀ u₁ (o z P)
 classical
 let S:Finset Fld:=Set.toFinset {z:Fld | pred z}
 have ad: ∀ z:Fld,z∈S↔pred z:=fun z=> by
  simp only[S,Set.mem_toFinset,Set.mem_ofPred_eq]
 have aF:(S.card:ℚ)≤((lineCap d g l k:ℕ):ℚ):=by
  let P (z:Fld):Polynomial Fld:=
   if hz:z∈S then Classical.choose ((ad z).mp hz) else 0
  let Az (z:Fld):Finset Idx:=o z (P z)
  have e: ∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧ut3 u₀ u₁ (Az z):=by
   intro z hz;simp only[P,Az,dite_eq_left hz]
   exact Classical.choose_spec ((ad z).mp hz)
  have y: ∀ z∈S,∀ i:Idx,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i:=
   fun z _ i=> by simp only[Az,o,mem_polynomialAgreementSet]
  let W0:ℕ:=20673239
  obtain ⟨Q,hQ_ne,hQ_D,hQ_deg,hQ_wdeg,hQ_wYZ,van⟩:=
   BinaryHeadroom.uCDe BinaryIRSProfile.card_index
    BinaryIRSProfile.domain (linePow u₀ u₁ 1) (fun i=> ugF u₀ u₁ 1 i)
  change wdeg wY Q≤W0 at hQ_wdeg
  obtain ⟨G,hG_ne,hG_D,hG_deg,hG_wdeg,hG_wYZ,vanG⟩:=
   BinaryHeadroom.uDKb BinaryIRSProfile.card_index
    BinaryIRSProfile.domain (linePow u₀ u₁ 1) (fun i=> ugF u₀ u₁ 1 i)
  have aD: ∀ z∈S,evalContact (ubu G z) (P z)=0:=by
   intro z hz
   refine vanG z (P z) (Az z) (e z hz).1 (e z hz).2.1 ?_
   intro i hi;rw[udz,pow_one];exact (y z hz i).mp hi
  have aE: ∀ z∈S,evalContact (ubu Q z) (P z)=0:=by
   intro z hz
   refine van z (P z) (Az z) (e z hz).1 (e z hz).2.1 ?_
   intro i hi;rw[udz,pow_one];exact (y z hz i).mp hi
  let af:=UniqueFactorizationMonoid.normalizedFactors Q
  let n:=af.filter fun F=> F.natDegree=0
  let c:=af.filter fun F=> 1≤F.natDegree
  have ax:af=n+c:=by
   ext F;simp only[n,c,Multiset.count_add,Multiset.count_filter]
   by_cases h0:F.natDegree=0
   .simp[h0]
   .simp[h0,show 1≤F.natDegree by omega]
  obtain ⟨uQ,huQ⟩:=UniqueFactorizationMonoid.prod_normalizedFactors (a:=Q) hQ_ne
  have t:n.prod*c.prod*(uQ:ContactPoly (Polynomial Fld))=Q:=by
   rw[← Multiset.prod_add,← ax];exact huQ
  have aw:n.prod.natDegree=0:=by
   have ag: ∀ m:Multiset (ContactPoly (Polynomial Fld)),(∀ F∈m,F.natDegree=0)→m.prod.natDegree=0:=by
    intro m;induction m using Multiset.induction_on with
    | empty=> intro _;simp
    | cons a s ih=>
      intro h;rw[Multiset.prod_cons]
      exact Nat.eq_zero_of_le_zero (Polynomial.natDegree_mul_le.trans
       (by rw[h a (Multiset.mem_cons_self a s),ih (fun x hx=> h x (Multiset.mem_cons_of_mem hx))]))
   exact ag n fun F hF=> (Multiset.mem_filter.mp hF).2
  let p:BiPoly (Polynomial Fld):=n.prod.coeff 0
  have r:n.prod=Polynomial.C p:=Polynomial.eq_C_of_natDegree_eq_zero aw
  have w:p≠0:=fun h0=> hQ_ne (by rw[← t,r,h0,map_zero,zero_mul,zero_mul])
  have aa:c.prod≠0:=fun h0=> hQ_ne (by rw[← t,h0,mul_zero,zero_mul])
  obtain ⟨deg19,deg16⟩:=uCRb w aa uQ (by
   rw[← r,t];exact hQ_wdeg)
  have aC:wYZ 1 (Polynomial.C p)≤916:=by
   have h1:=wYZ_mul 1 (Polynomial.C_ne_zero.mpr w) (mul_ne_zero aa uQ.ne_zero)
   rw[← mul_assoc,show Polynomial.C p*c.prod*(uQ:ContactPoly (Polynomial Fld))=Q by
    rw[← r,t]] at h1;omega
  let S0:=S.filter fun z=> triEval p z (P z)=0
  have ak (b:ℕ) (h:p.natDegree≤b) :
    (S0.card:ℚ)≤max (916:ℚ) (up5.uhQ 1 b 916):=by
   exact up5.un4 u₀ u₁ 1 le_rfl p b 916 w h
    (fun j a=> by simpa only[Polynomial.coeff_C_zero] using unG aC 0 j a) S0 P Az
    (fun z hz=> (e z (Finset.mem_filter.mp hz).1).1)
    (fun z hz=> (Finset.mem_filter.mp hz).2)
    (fun z hz=> (e z (Finset.mem_filter.mp hz).1).2.1)
    (fun z hz i hi=> by simpa only[pow_one] using (y z (Finset.mem_filter.mp hz).1 i).mp hi)
    (fun z hz=> (e z (Finset.mem_filter.mp hz).1).2.2)
  have aR:S0.card≤(if c.prod.natDegree=3 then 145883714208 else 174119169887):=by
   split
   .rename_i full
    have ae:(S0.card:ℚ)<145883714209:=by
     refine (ak 16 (deg16 full)).trans_lt (max_lt (by norm_num) ?_)
     unfold up5.uhQ;norm_num[N,wY,A]
    exact Nat.le_of_lt_succ (by exact_mod_cast ae)
   .have ae:(S0.card:ℚ)<174119169888:=by
     refine (ak 19 deg19).trans_lt (max_lt (by norm_num) ?_)
     unfold up5.uhQ;norm_num[N,wY,A]
    exact Nat.le_of_lt_succ (by exact_mod_cast ae)
  let f (F:ContactPoly (Polynomial Fld)):Finset Fld:=S.filter fun z=> evalContact (ubu F z) (P z)=0
  have aA: ∀ z∈S,z∈S0∨∃ F∈c,z∈f F:=by
   intro z hz
   have h0:=aE z hz
   rw[← t] at h0
   have ab: ∀ A B:ContactPoly (Polynomial Fld),ubu (A*B) z=ubu A z*ubu B z:=
    fun A B=> by unfold ubu;exact Polynomial.map_mul _
   rw[ab,ab,upN,upN,r] at h0
   have aL:evalContact (ubu (uQ:ContactPoly (Polynomial Fld)) z) (P z)≠0:=by
    rcases uQ.isUnit with ⟨v,hv⟩;intro aP
    have h1:=congrArg (fun q=> evalContact (ubu q z) (P z)) v.mul_inv
    rw[ab,upN,hv,aP,zero_mul] at h1
    have:evalContact (ubu (1:ContactPoly (Polynomial Fld)) z) (P z)=1:=by
     unfold ubu evalContact;simp
    rw[this] at h1;exact one_ne_zero h1.symm
   rcases mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right aL) with hG | hFprod
   .left;exact Finset.mem_filter.mpr ⟨hz,by simpa [ubu,evalContact,triEval] using hG⟩
   .right
    have ag: ∀ m:Multiset (ContactPoly (Polynomial Fld)),
      evalContact (ubu m.prod z) (P z)=0 → ∃ F∈m,evalContact (ubu F z) (P z)=0:=by
     intro m;induction m using Multiset.induction_on with
     | empty=> intro h;unfold ubu evalContact at h;simp at h
     | cons a s ih=>
       intro h;rw[Multiset.prod_cons,ab,upN] at h
       rcases mul_eq_zero.mp h with ha | hs
       .exact ⟨a,Multiset.mem_cons_self a s,ha⟩
       .obtain ⟨F,hF,hv⟩:=ih hs;exact ⟨F,Multiset.mem_cons_of_mem hF,hv⟩
    obtain ⟨F,hF,hv⟩:=ag c hFprod
    exact ⟨F,hF,Finset.mem_filter.mpr ⟨hz,hv⟩⟩
  have hc: ∀ F∈c,(f F).card≤max d (factorPrice d g l k F):=by
   intro F hF
   have mem:=(Multiset.mem_filter.mp hF).1
   have ai:=UniqueFactorizationMonoid.irreducible_of_normalized_factor F mem
   have aq:F∣Q:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors mem
   have av:1≤F.natDegree:=(Multiset.mem_filter.mp hF).2
   have back:∀ z∈f F,z∈S:=fun z hz=>(Finset.mem_filter.mp hz).1
   have au:∀ z∈f F,evalContact (ubu F z) (P z)=0:=fun z hz=>(Finset.mem_filter.mp hz).2
   by_cases am:F∣G
   .obtain ⟨H,nH,dH,sH,wH,zH,fH⟩:=uBgW hQ_ne hQ_D hQ_deg hQ_wdeg
     hG_ne hG_D hG_wYZ ai aq am
    exact (aJ u₀ u₁ H F nH dH sH (wH.trans (by decide)) (zH.trans (by decide)) fH ai av (f F) P Az
     (fun z hz=> e z (back z hz)) (fun z hz=> y z (back z hz)) au).trans (le_max_right _ _)
   .exact (uDKw u₀ u₁ hQ_ne hQ_deg hQ_wdeg hQ_wYZ hG_ne hG_deg hG_wdeg hG_wYZ
     ai av aq am (f F) P Az (fun z hz=>e z (back z hz))
     (fun z hz=>y z (back z hz)) au (fun z hz=>aD z (back z hz))).trans
      ((by decide : 8600000000000≤0xae9f7bcc000).trans (aj.trans (le_max_left _ _)))
  have hn: ∀ F∈c,F≠0:=fun F hf=>
   (UniqueFactorizationMonoid.irreducible_of_normalized_factor F (Multiset.mem_filter.mp hf).1).ne_zero
  have ap:c.prod.natDegree≤3:=by
   have aS:=congrArg Polynomial.natDegree t
   rw[Polynomial.natDegree_mul (mul_ne_zero (r ▸ Polynomial.C_ne_zero.mpr w) aa) uQ.ne_zero,
     Polynomial.natDegree_mul (r ▸ Polynomial.C_ne_zero.mpr w) aa] at aS
   omega
  have ah:S ⊆ S0 ∪ c.toFinset.biUnion f:=by
   intro z hz
   rcases aA z hz with h|⟨F,hF,hzF⟩
   .exact Finset.mem_union_left _ h
   .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F,Multiset.mem_toFinset.mpr hF,hzF⟩)
  have aK:=(Finset.card_le_card ah).trans (Finset.card_union_le _ _)
  have aO:=uDzS d g l k c f hn
   (fun F hF=> (Multiset.mem_filter.mp hF).2) ap hc
  have aN:=uCRZ d g l k _ ap aj
  exact_mod_cast aK.trans ((Nat.add_le_add aR aO).trans aN)
 have aI:S.card≤lineCap d g l k:=by exact_mod_cast aF
 refine ⟨S,by exact_mod_cast aI,?_⟩
 intro z hz P hPdeg hA
 have ao:P.natDegree≤wY:=by
  by_cases ar:P=0
  .simp[ar]
  .have:=(Polynomial.natDegree_lt_iff_degree_lt ar).mpr hPdeg;omega
 have ac: ¬ ut3 u₀ u₁ (o z P):=by
  intro aM
  exact hz ((ad z).mpr ⟨P,ao,hA,aM⟩)
 unfold ut3 ubx.ufs at ac;push Not at ac
 obtain ⟨P₀,P₁,hP₀_deg,hP₁_deg,hagree⟩:=ac
 have ay:P₀.degree<(wY+1:ℕ):=by
  by_cases h0:P₀=0
  .simp[h0]
  .exact (Polynomial.natDegree_lt_iff_degree_lt h0).mp (by omega)
 have az:P₁.degree<(wY+1:ℕ):=by
  by_cases h0:P₁=0
  .simp[h0]
  .exact (Polynomial.natDegree_lt_iff_degree_lt h0).mp (by omega)
 have an:P=P₀+Polynomial.C z*P₁:=by
  let D:=P-(P₀+Polynomial.C z*P₁)
  have aH:D.natDegree≤wY:=by
   refine (Polynomial.natDegree_sub_le _ _).trans (max_le ao ?_)
   exact (Polynomial.natDegree_add_le _ _).trans (max_le hP₀_deg ((Polynomial.natDegree_C_mul_le _ _).trans hP₁_deg))
  have aB:D=0:=by
   by_contra hDne
   let al:=(o z P).image BinaryIRSProfile.domain
   have ah:al ⊆ D.roots.toFinset:=by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i,hi,rfl⟩
    rw[Multiset.mem_toFinset,Polynomial.mem_roots hDne,Polynomial.IsRoot.def]
    have aQ:P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i:=
     (mem_polynomialAgreementSet _ _ _ _).mp hi
    have ⟨h0i,h1i⟩:=hagree i hi
    simp[D,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,aQ,h0i,h1i]
   have aG:A≤D.natDegree:=by
    calc
     A≤(o z P).card:=hA
     _=al.card:=(Finset.card_image_of_injective _ BinaryIRSProfile.domain.injective).symm
     _≤D.roots.toFinset.card:=Finset.card_le_card ah
     _≤D.roots.card:=Multiset.toFinset_card_le _
     _≤D.natDegree:=Polynomial.card_roots' D
   norm_num[A,wY] at aG aH;omega
  exact sub_eq_zero.mp aB
 refine ⟨P₀,P₁,ay,az,an,?_⟩
 ext i
 rw[mem_polynomialAgreementSet,mem_commonPolynomialAgreementSet]
 constructor
 .intro hi;exact hagree i ((mem_polynomialAgreementSet _ _ _ _).mpr hi)
 .rintro ⟨h0i,h1i⟩;rw[an];simp[h0i,h1i]
lemma uBT3 {a b e c listCap:ℕ}(g:LinearFactorBound a b)(f:QuadraticCount e)(h:CubicCount c)(d:0xae9f7bcc000≤a)(i:0x9184e72a000≤b)(j:lineCap a b e c+listCap≤2^64):
  ∃ mcaCap:ℕ,mcaCap+listCap≤2^64 ∧
   LineExactAgreementBound BinaryIRSProfile.domain (wY+1) A (mcaCap:ℝ):=
 ⟨_,j,uCS0 d (uC8Z g f h ((by decide : 0x9184e72a000≤0xae9f7bcc000).trans d) i)⟩
