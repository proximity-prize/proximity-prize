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
local notation (priority:=high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Poly" => Jf9 (Polynomial Fld)
lemma zk7
  (u₀ u₁:Idx->Fld) {q₀:ℕ} (hq₀:q₀=1\/q₀=2)
  {F:Jf9 (Polynomial Fld)} (aF:Irreducible F) (aC:F.natDegree=1)
  (b7:wdeg wY F<=10346146) (aU: ∀ k j i,(((F.coeff k).coeff j).coeff i).natDegree<=468)
  (aN:JfU F≠0)
  (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (hFvan: ∀ z∈S,Jsy (ubu F z) (P z)=0)
  (aO: ∀ z∈S,A<=(Az z).card)
  (aI: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q₀*u₁ i)
  (aV: ∀ z∈S,ut3 u₀ u₁ (Az z)):
  (S.card:ℚ)<=(0x9184e72a000:ℚ):=by
 classical
 have aM:1<=wY:=by norm_num[wY]
 have aQ: ¬ F∣JfU F:=by rw[Jp0 wY aM aF.ne_zero];exact aN
 let dD:=(JfU F).natDegree
 have hdD_le:dD<=2:=by
  rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro k hk
  rw[uhv]
  have a_:F.coeff k=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have aZ:F.coeff (k-1)=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp only[a_,aZ,kds,Polynomial.derivative_zero,ite_self,add_zero]
 let R_el:Jas (Polynomial Fld):=Polynomial.resultant F (JfU F) 1 dD
 have aD:R_el≠0:=by
  have aB:F.IsPrimitive:=aF.isPrimitive (by omega)
  let ι:Jas (Polynomial Fld) →+* FractionRing (Jas (Polynomial Fld)):=
   algebraMap (Jas (Polynomial Fld)) (FractionRing (Jas (Polynomial Fld)))
  have hι:Function.Injective ι:=
   IsFractionRing.injective (Jas (Polynomial Fld)) (FractionRing (Jas (Polynomial Fld)))
  have aA:Irreducible (F.map ι):=aB.irreducible_iff_irreducible_map_fraction_map.mp aF
  have aK: ¬ F.map ι∣(JfU F).map ι:=fun h=>
   aQ (aB.dvd_of_fraction_map_dvd_fraction_map h)
  have hcop:IsCoprime (F.map ι) ((JfU F).map ι):=by
   refine EuclideanDomain.isCoprime_of_dvd (x:=F.map ι) (y:=(JfU F).map ι) (fun h=> aA.ne_zero h.1) ?_
   intro p hp _ hpF hpD
   rcases hpF with ⟨q,hq⟩
   rcases aA.isUnit_or_isUnit hq with hu|hqu
   ·exact hp hu
   ·rcases hqu with ⟨u,hu⟩
    have aL:F.map ι∣p:=⟨(u⁻¹:_),by rw[hq,← hu,mul_assoc,Units.mul_inv,mul_one]⟩
    exact aK (aL.trans hpD)
  intro h0
  have aR:Polynomial.resultant (F.map ι) ((JfU F).map ι)
    (F.map ι).natDegree ((JfU F).map ι).natDegree=0:=by
   rw[Polynomial.natDegree_map_eq_of_injective hι,Polynomial.natDegree_map_eq_of_injective hι,
    Polynomial.resultant_map_map,aC,show Polynomial.resultant F (JfU F) 1 dD=0 from h0,map_zero]
  exact Polynomial.resultant_ne_zero _ _ hcop aR
 have aG:R_el.natDegree<=36:=by
  have aT:wdeg wY (JfU F)<=10346146:=by
   have h1:=JoT wY aM F aN;omega
  have aw: ∀ (Q:Jf9 (Polynomial Fld)),wdeg wY Q<=10346146-> ∀ k,(Q.coeff k).natDegree<=12:=by
   intro Q hWQ k
   by_cases hk:Q.coeff k=0
   ·simp[hk]
   ·have h1:=u5x hWQ k
    have h2:=uu2 wY (Q.coeff k) hk
    have aY:=h2.trans h1
    have hw:wY=1048575:=rfl
    rw[hw] at aY;omega
  unfold R_el Polynomial.resultant
  rw[Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=> ?_)
  dsimp only[Function.comp_apply]
  have aP: ∀ (u:ℤˣ) (p:Jas (Polynomial Fld)),(u • p).natDegree<=p.natDegree:=fun u p=> by
   rw[Units.smul_def];rcases Int.units_eq_one_or u with rfl|rfl<;>simp
  refine (aP _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc
   ∑ i:Fin (1+dD),(Polynomial.sylvester F (JfU F) 1 dD (σ i) i).natDegree
    <= ∑ _i:Fin (1+dD),12:=by
     apply Finset.sum_le_sum;intro i _
     simp only[Polynomial.sylvester,Matrix.of_apply]
     refine Fin.addCases (fun r=> ?_) (fun r=> ?_) i
     ·simp only[Fin.addCases_left];split_ifs
      ·exact aw _ aT _
      ·simp
     ·simp only[Fin.addCases_right];split_ifs
      ·exact aw F b7 _
      ·simp
   _=(1+dD)*12:=by simp
   _<=36:=by omega
 have aJ: ∀ j a,((R_el.coeff j).coeff a).natDegree<=1404:=fun j a=>
  (K5R F (JfU F) 1 dD 468 aU (K5Q aU) j a).trans
   (by omega)
 have aH: ∀ z∈S,triEval R_el z (P z)=0:=by
  intro z hz
  have aW:=hFvan z hz
  have b9:Jsy (ubu (JfU F) z) (P z)=0:=by
   rw[K5P,kdX,aW,Polynomial.derivative_zero]
  exact uxP F (JfU F) 1 dD (le_of_eq aC) le_rfl (by omega) z (P z) aW b9
 have aS:=un4 u₀ u₁ q₀ (by rcases hq₀ with rfl|rfl<;>omega)
  R_el 36 1404 aD aG aJ S P Az hP aH aO aI aV
 refine aS.trans (max_le (by norm_num) ?_)
 rcases hq₀ with rfl|rfl<;>(unfold uhQ;norm_num[N,wY,A])
def kFO (linearCap1 linearCap2:ℕ):Prop:=
 ∀ (u₀ u₁:Idx->Fld) (q:ℕ),(q=1\/q=2)-> ∀ (F:Jf9 (Polynomial Fld)),
  Irreducible F->JfU F=0->F.natDegree=1 →
  wdeg wY F<=20692293->(q=2->wdeg wY F<=10346146)->wYZ q F<=468 →
  ∀ (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx),
   (∀ z∈S,(P z).natDegree<=wY)->(∀ z∈S,Jsy (ubu F z) (P z)=0) →
   (∀ z∈S,A<=(Az z).card) →
   (∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
   (∀ z∈S,ut3 u₀ u₁ (Az z))->(S.card:ℚ)<=(if q=1 then linearCap1 else linearCap2)
theorem zk8 {linearCap1 aC:ℕ}
  (linear:kFO linearCap1 aC) (bj:0x9184e72a000<=aC)
  (u₀ u₁:Idx->Fld) {F:Jf9 (Polynomial Fld)}
  (hD:JfU F=0) (bE:F.natDegree=2) (bB:F.coeff 1=0)
  (cQ:wdeg wY F<=20692293) (cs:wYZ 1 F<=468)
  (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (hFvan: ∀ z∈S,Jsy (ubu F z) (P z)=0)
  (b9: ∀ z∈S,A<=(Az z).card)
  (aV: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (bH: ∀ z∈S,ut3 u₀ u₁ (Az z)):
  (S.card:ℚ)<=((aC+0xe8d4a51000:ℕ):ℚ):=by
 classical
 have aI: ∀ g:Jas (Polynomial Fld),g.derivative=0-> ∀ j,j % 2=1->g.coeff j=0:=by
  intro g hg j hj
  have h0:=congrArg (fun p:Jas (Polynomial Fld)=> p.coeff (j-1)) hg
  rw[Polynomial.coeff_derivative,Polynomial.coeff_zero] at h0
  have cy:j-1+1=j:=by omega
  have cP:(2:Polynomial (Polynomial Fld))=0:=CharTwo.two_eq_zero
  have aR:((j-1:ℕ):Polynomial (Polynomial Fld))+1=1:=by
   have:((j-1:ℕ):Polynomial (Polynomial Fld))=0:=by
    rw[show j-1=2*((j-1)/2) by omega];push_cast;rw[cP,zero_mul]
   rw[this,zero_add]
  rw[cy,aR,mul_one] at h0;exact h0
 have bA: ∀ j,j % 2=1->(F.coeff 0).coeff j=0:=by
  apply aI
  have h1:=congrArg (fun Q:Jf9 (Polynomial Fld)=> Q.coeff 1) hD
  rw[uhv,Polynomial.coeff_zero] at h1
  simp only[one_ne_zero,↓reduceIte,show (1:ℕ)-1=0 by rfl,bB,kds,zero_add] at h1
  exact h1
 have bK: ∀ j,j % 2=1->(F.coeff 2).coeff j=0:=by
  apply aI
  have h3:=congrArg (fun Q:Jf9 (Polynomial Fld)=> Q.coeff 3) hD
  rw[uhv,Polynomial.coeff_zero] at h3
  have cO:F.coeff 3=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp only[show (3:ℕ)≠0 by omega,↓reduceIte,show (3:ℕ)-1=2 by rfl,cO,kds,zero_add] at h3
  exact h3
 have bu: ∀ k j i,i % 2=1->(((F.coeff k).coeff j).coeff i)=0:=by
  intro k j i hi
  rcases (show k=0\/k=1\/k=2\/3<=k by omega) with rfl|rfl|rfl|hk3
  ·have h0:=congrArg (fun Q:Jf9 (Polynomial Fld)=> ((Q.coeff 0).coeff j).coeff (i-1)) hD
   rw[uhv,Polynomial.coeff_zero,Polynomial.coeff_zero,Polynomial.coeff_zero] at h0
   simp only[↓reduceIte,add_zero,coeff_dXBi,Polynomial.coeff_derivative] at h0
   have bN:i-1+1=i:=by omega
   have bO:(2:Polynomial Fld)=0:=CharTwo.two_eq_zero
   have aR:((i-1:ℕ):Polynomial Fld)+1=1:=by
    have:((i-1:ℕ):Polynomial Fld)=0:=by
     rw[show i-1=2*((i-1)/2) by omega];push_cast;rw[bO,zero_mul]
    rw[this,zero_add]
   rw[bN,aR,mul_one] at h0;exact h0
  ·rw[bB];simp
  ·have bM:=congrArg (fun Q:Jf9 (Polynomial Fld)=> ((Q.coeff 2).coeff j).coeff (i-1)) hD
   rw[uhv] at bM
   simp only[show (2:ℕ)≠0 by omega,↓reduceIte,show (2:ℕ)-1=1 by rfl,bB,
    Polynomial.derivative_zero,add_zero,Polynomial.coeff_zero,coeff_dXBi,
    Polynomial.coeff_derivative] at bM
   have bN:i-1+1=i:=by omega
   have bO:(2:Polynomial Fld)=0:=CharTwo.two_eq_zero
   have aR:((i-1:ℕ):Polynomial Fld)+1=1:=by
    have:((i-1:ℕ):Polynomial Fld)=0:=by
     rw[show i-1=2*((i-1)/2) by omega];push_cast;rw[bO,zero_mul]
    rw[this,zero_add]
   rw[bN,aR,mul_one] at bM;exact bM
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=F) (by omega)];simp
 have bD: ∀ k j,j % 2=1->(F.coeff k).coeff j=0:=by
  intro k j hj
  rcases (show k=0\/k=1\/k=2\/3<=k by omega) with rfl|rfl|rfl|hk3
  ·exact bA j hj
  ·rw[bB];simp
  ·exact bK j hj
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=F) (by omega)];simp
 have aN:Function.Surjective (frobenius Fld 2):=
  Finite.surjective_of_injective (frobenius_inj Fld 2)
 let kzY (a:Fld):Fld:=Classical.choose (aN a)
 have aP: ∀ a:Fld,(kzY a)^2=a:=fun a=> Classical.choose_spec (aN a)
 have b7:Function.Injective kzY:=fun a b hab=> by
  rw[← aP a,← aP b,hab]
 let sqrtP (p:Polynomial Fld):Polynomial Fld:=
  ∑ t∈Finset.range (p.natDegree+1),Polynomial.monomial t (kzY (p.coeff t))
 have a_: ∀ p:Polynomial Fld,(sqrtP p)^2=p.comp (X^2):=by
  intro p
  dsimp only[sqrtP];rw[sum_pow_char 2]
  apply Polynomial.ext;intro m;rw[udi]
  by_cases hm:m % 2=0
  ·rw[show m=2*(m/2) by omega,utY]
   by_cases hlt:m/2<p.natDegree+1
   ·rw[Finset.sum_eq_single (m/2)]
    ·rw[sq,Polynomial.monomial_mul_monomial,← sq,aP,show m/2+m/2=2*(m/2) by omega,
      Polynomial.coeff_monomial_same]
    ·intro t _ hne;rw[sq,Polynomial.monomial_mul_monomial]
     simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show t+t≠2*(m/2) by omega)]
    ·intro h;exact absurd (Finset.mem_range.mpr hlt) h
   ·rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    intro t ht;rw[sq,Polynomial.monomial_mul_monomial]
    simp only[Polynomial.coeff_monomial,Finsupp.single_apply,
     if_neg (show t+t≠2*(m/2) by have:=Finset.mem_range.mp ht;omega)]
  ·rw[show m=2*(m/2)+1 by omega,uvd]
   apply Finset.sum_eq_zero;intro t _
   rw[sq,Polynomial.monomial_mul_monomial]
   simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show t+t≠2*(m/2)+1 by omega)]
 let mkBiZ (g:Jas (Polynomial Fld)):Jas (Polynomial Fld):=
  ∑ j∈Finset.range (g.natDegree/2+1),Polynomial.monomial j
   (∑ i∈Finset.range ((g.coeff (2*j)).natDegree/2+1),
    Polynomial.monomial i (sqrtP ((g.coeff (2*j)).coeff (2*i))))
 have aS: ∀ g:Jas (Polynomial Fld),
   (∀ j,j % 2=1->g.coeff j=0)->(∀ j i,i % 2=1->(g.coeff j).coeff i=0) →
   (mkBiZ g)^2=g.map (Polynomial.mapRingHom (Polynomial.compRingHom (X^2))):=by
  intro g hgY hgX
  dsimp only[mkBiZ];rw[sum_pow_char 2]
  apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
  rw[udi,udi,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
   Polynomial.coeff_map,Polynomial.coe_compRingHom]
  by_cases hj:j % 2=0
  ·by_cases hj_le:j/2<g.natDegree/2+1
   ·rw[Finset.sum_eq_single (j/2)]
    ·rw[sq,Polynomial.monomial_mul_monomial,← sq,sum_pow_char 2,show j/2+j/2=j by omega,
      Polynomial.coeff_monomial_same,udi,show 2*(j/2)=j by omega]
     by_cases hi:i % 2=0
     ·by_cases hi_le:i/2<(g.coeff j).natDegree/2+1
      ·rw[Finset.sum_eq_single (i/2)]
       ·rw[sq,Polynomial.monomial_mul_monomial,← sq,a_,show i/2+i/2=i by omega,
         show 2*(i/2)=i by omega,Polynomial.coeff_monomial_same]
       ·intro i' _ hne;rw[sq,Polynomial.monomial_mul_monomial]
        simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show i'+i'≠i by omega)]
       ·intro h;exact absurd (Finset.mem_range.mpr hi_le) h
      ·rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)];simp only[Polynomial.zero_comp]
       intro i' hi';rw[sq,Polynomial.monomial_mul_monomial]
       simp only[Polynomial.coeff_monomial,Finsupp.single_apply,
        if_neg (show i'+i'≠i by have:=Finset.mem_range.mp hi';omega)]
     ·rw[Finset.sum_eq_zero,hgX j i (by omega)];simp only[Polynomial.zero_comp]
      intro i' _;rw[sq,Polynomial.monomial_mul_monomial]
      simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show i'+i'≠i by omega)]
    ·intro j' _ hne
     rw[sq,Polynomial.monomial_mul_monomial]
     simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show j'+j'≠j by omega),Polynomial.coeff_zero]
    ·intro h;exact absurd (Finset.mem_range.mpr hj_le) h
   ·rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (p:=g) (by omega),Polynomial.coeff_zero];simp only[Polynomial.zero_comp]
    intro j' hj';rw[sq,Polynomial.monomial_mul_monomial]
    simp only[Polynomial.coeff_monomial,Finsupp.single_apply,
     if_neg (show j'+j'≠j by have:=Finset.mem_range.mp hj';omega),Polynomial.coeff_zero]
  ·rw[Finset.sum_eq_zero,hgY j (by omega),Polynomial.coeff_zero];simp only[Polynomial.zero_comp]
   intro j' _;rw[sq,Polynomial.monomial_mul_monomial]
   simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show j'+j'≠j by omega),Polynomial.coeff_zero]
 let H:Jf9 (Polynomial Fld):=Polynomial.C (mkBiZ (F.coeff 0))+Polynomial.C (mkBiZ (F.coeff 2))*Polynomial.X
 let F2:Jf9 (Polynomial Fld):=
  F.map (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.compRingHom (X^2))))
 have aQ:F2=H^2:=by
  have cN:(2:Jf9 (Polynomial Fld))=0:=CharTwo.two_eq_zero
  have hsq:H^2=Polynomial.C ((mkBiZ (F.coeff 0))^2)+Polynomial.C ((mkBiZ (F.coeff 2))^2)*Polynomial.X^2:=by
   dsimp only[H];rw[map_pow,map_pow]
   linear_combination (Polynomial.C (mkBiZ (F.coeff 0))*Polynomial.C (mkBiZ (F.coeff 2))*Polynomial.X)*cN
  rw[hsq,aS (F.coeff 0) (bD 0) (bu 0),aS (F.coeff 2) (bD 2) (bu 2)]
  apply Polynomial.ext;intro k
  rw[Polynomial.coeff_map,Polynomial.coe_mapRingHom]
  rcases (show k=0\/k=1\/k=2\/3<=k by omega) with rfl|rfl|rfl|hk3
  ·simp[Polynomial.coeff_C_mul_X_pow]
  ·simp[bB,Polynomial.coeff_C_mul_X_pow]
  ·simp[Polynomial.coeff_C_mul_X_pow]
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Polynomial.map_zero,
    Polynomial.coeff_add,Polynomial.coeff_C,if_neg (by omega),zero_add,
    Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
 have ch:F≠0:=fun h0=> by rw[h0,Polynomial.natDegree_zero] at bE;omega
 have bI:F2≠0:=by
  have bC:Function.Injective (Polynomial.compRingHom (X^2:Polynomial Fld)):=
   fun p q h=> by
    have hsub:(p-q).comp (X^2)=0:=by rw[sub_comp,sub_eq_zero];exact h
    exact sub_eq_zero.mp ((uhb (p-q)).mp hsub)
  exact (Polynomial.map_ne_zero_iff (Polynomial.map_injective _ (Polynomial.map_injective _ bC))).mpr ch
 have aJ:H≠0:=fun h0=> bI (by rw[aQ,h0,zero_pow (by norm_num)])
 have bL:H.natDegree=1:=by
  have bt:F2.natDegree=2:=by
   have bC:Function.Injective (Polynomial.compRingHom (X^2:Polynomial Fld)):=
    fun p q h=> sub_eq_zero.mp ((uhb (p-q)).mp (by rw[sub_comp,sub_eq_zero];exact h))
   rw[← bE]
   exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ (Polynomial.map_injective _ bC)) F
  have h1:=Polynomial.natDegree_mul aJ aJ
  rw[← sq,← aQ,bt] at h1;omega
 have hH_wdeg:wdeg wY H<=10346146:=by
  have hF2_wdeg:wdeg wY F2<=20692293:=by
   rw[ug4];intro k j i hnz
   have hnz':((F.coeff k).coeff j).coeff i≠0:=fun h=> hnz (by simp[F2,h])
   exact (ug4 wY _ F).mp cQ k j i hnz'
  have hmul:=wdeg_mul wY aJ aJ
  rw[← sq,← aQ] at hmul
  omega
 have hH_wYZ:wYZ 2 H<=468:=yQr aQ cs
 let SW:Finset Fld:=S.image kzY
 let PW:Fld->Polynomial Fld:=fun w=> P (w^2)
 let AzW:Fld->Finset Idx:=fun w=> Az (w^2)
 have bo:SW.card=S.card:=Finset.card_image_of_injective S b7
 have aw: ∀ w∈SW,w^2∈S:=by
  intro w hw;rcases Finset.mem_image.mp hw with ⟨z,hz,rfl⟩;rwa [aP]
 have bJ: ∀ w∈SW,Jsy (ubu H w) (PW w)=0:=by
  intro w hw
  have cv:w^2∈S:=aw w hw
  have c9:ubu F2 w=ubu F (w^2):=by
   apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
   simp only[F2,ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
    Polynomial.coe_evalRingHom,Polynomial.coe_compRingHom,Polynomial.eval_comp,
    Polynomial.eval_pow,Polynomial.eval_X]
  have ci:(Jsy (ubu H w) (PW w))^2=0:=by
   have h1:(Jsy (ubu H w) (PW w))^2=Jsy (ubu (H^2) w) (PW w):=by
    rw[sq,← upN,show ubu H w*ubu H w=ubu (H^2) w from by
     unfold ubu;rw[sq,Polynomial.map_mul]]
   rw[h1,← aQ,c9]
   exact hFvan (w^2) cv
  exact sq_eq_zero_iff.mp ci
 let facs:=UniqueFactorizationMonoid.normalizedFactors H
 let aH:=facs.filter fun G=> G.natDegree=0
 let aA:=facs.filter fun G=> 1<=G.natDegree
 have aW:facs=aH+aA:=by
  ext G;simp only[aH,aA,Multiset.count_add,Multiset.count_filter]
  by_cases h0:G.natDegree=0
  ·simp[h0]
  ·simp[h0,show 1<=G.natDegree by omega]
 obtain ⟨uH,cx⟩:=UniqueFactorizationMonoid.prod_normalizedFactors (a:=H) aJ
 have aO:aH.prod*aA.prod*(uH:Jf9 (Polynomial Fld))=H:=by
  rw[← Multiset.prod_add,← aW];exact cx
 have aL:aH.prod.natDegree=0:=by
  have cm: ∀ m:Multiset (Jf9 (Polynomial Fld)),(∀ G∈m,G.natDegree=0)->m.prod.natDegree=0:=by
   intro m;induction m using Multiset.induction_on with
   | empty=> intro _;simp
   | cons a s ih=>
     intro h;rw[Multiset.prod_cons]
     exact Nat.eq_zero_of_le_zero (Polynomial.natDegree_mul_le.trans
      (by rw[h a (Multiset.mem_cons_self a s),ih (fun x hx=> h x (Multiset.mem_cons_of_mem hx))]))
  exact cm aH fun G hG=> (Multiset.mem_filter.mp hG).2
 let G0:Jas (Polynomial Fld):=aH.prod.coeff 0
 have aG:aH.prod=Polynomial.C G0:=Polynomial.eq_C_of_natDegree_eq_zero aL
 have aD:G0≠0:=fun h0=> aJ (by rw[← aO,aG,h0,map_zero,zero_mul,zero_mul])
 have aY:aA.prod≠0:=fun h0=> aJ (by rw[← aO,h0,mul_zero,zero_mul])
 have aM:aA.prod.natDegree=1:=by
  have cF:(uH:Jf9 (Polynomial Fld)).natDegree=0:=Polynomial.natDegree_eq_zero_of_isUnit uH.isUnit
  have h1:(aH.prod*aA.prod*(uH:Jf9 (Polynomial Fld))).natDegree=aA.prod.natDegree:=by
   rw[Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr aD |> fun h=> aG ▸ h) aY) uH.ne_zero,
    Polynomial.natDegree_mul (aG ▸ Polynomial.C_ne_zero.mpr aD) aY,aL,cF,zero_add,add_zero]
  rw[aO,bL] at h1;exact h1.symm
 have aT:aA.card=1:=by
  have hge1:1<=aA.card:=by
   by_contra h0;have he:aA=0:=Multiset.card_eq_zero.mp (by omega)
   rw[he,Multiset.prod_zero,Polynomial.natDegree_one] at aM;omega
  have hle1:aA.card<=aA.prod.natDegree:=by
   have cg: ∀ m:Multiset (Jf9 (Polynomial Fld)),(∀ G∈m,Irreducible G/\1<=G.natDegree) →
     m.card<=m.prod.natDegree:=by
    intro m;induction m using Multiset.induction_on with
    | empty=> intro _;simp
    | cons a s ih=>
      intro h
      have ha:=h a (Multiset.mem_cons_self a s)
      have hs: ∀ x∈s,Irreducible x/\1<=x.natDegree:=fun x hx=> h x (Multiset.mem_cons_of_mem hx)
      have bP:s.prod≠0:=Multiset.prod_ne_zero (s:=s) fun h0=> (hs 0 h0).1.ne_zero rfl
      rw[Multiset.card_cons,Multiset.prod_cons,Polynomial.natDegree_mul ha.1.ne_zero bP]
      have:=ih hs;omega
   exact cg aA fun G hG=> ⟨UniqueFactorizationMonoid.irreducible_of_normalized_factor G
    (Multiset.mem_filter.mp hG).1,(Multiset.mem_filter.mp hG).2⟩
  omega
 obtain ⟨H1,aK⟩:=Multiset.card_eq_one.mp aT
 have bF:H1∈aA:=by rw[aK];exact Multiset.mem_singleton_self H1
 have aF:Irreducible H1:=UniqueFactorizationMonoid.irreducible_of_normalized_factor H1 (Multiset.mem_filter.mp bF).1
 have aZ:H1.natDegree=1:=by simpa [aK] using aM
 have aB:Polynomial.C G0*H1*(uH:Jf9 (Polynomial Fld))=H:=by
  simpa [aG,aK] using aO
 let bx:=SW.filter fun w=> triEval G0 w (PW w)=0
 let bm:=SW.filter fun w=> Jsy (ubu H1 w) (PW w)=0
 have be:SW ⊆ bx ∪ bm:=by
  intro w hw
  have h0:=bJ w hw
  rw[← aB] at h0
  have bf: ∀ A B:Jf9 (Polynomial Fld),ubu (A*B) w=ubu A w*ubu B w:=
   fun A B=> by unfold ubu;exact Polynomial.map_mul _
  rw[bf,bf,upN,upN] at h0
  have bW:Jsy (ubu (uH:Jf9 (Polynomial Fld)) w) (PW w)≠0:=by
   rcases uH.isUnit with ⟨v,hv⟩;intro h0'
   have h1:=congrArg (fun q=> Jsy (ubu q w) (PW w)) v.mul_inv
   rw[bf,upN,hv,h0',zero_mul] at h1
   have:Jsy (ubu (1:Jf9 (Polynomial Fld)) w) (PW w)=1:=by
    unfold ubu Jsy;simp
   rw[this] at h1;exact one_ne_zero h1.symm
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right bW) with hG|hH1v
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw,by simpa [ubu,Jsy,triEval] using hG⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw,hH1v⟩)
 have bl:wdeg wY (Polynomial.C G0)<=10346146:=by
  have h1:=wdeg_mul wY (Polynomial.C_ne_zero.mpr aD) (mul_ne_zero aF.ne_zero uH.ne_zero)
  rw[← mul_assoc,aB] at h1;omega
 have bG:G0.natDegree<=9:=by
  have h1:wdegBiDom wY G0<=10346146:=by simpa using u5x bl 0
  have h2:=uu2 wY G0 aD
  have cH:=h2.trans h1
  have hw:wY=1048575:=rfl
  rw[hw] at cH;omega
 have bq:wYZ 2 (Polynomial.C G0)<=468:=by
  have h1:=JXz 2 (Polynomial.C_ne_zero.mpr aD) (mul_ne_zero aF.ne_zero uH.ne_zero)
  rw[← mul_assoc,aB] at h1;omega
 have hSW0_card:(bx.card:ℚ)<=(0xe8d4a51000:ℚ):=by
  have cj:=un4 u₀ u₁ 2 (by omega) G0 9 468 aD bG
   (fun j a=> by simpa only [Polynomial.coeff_C_zero] using unG bq 0 j a) bx PW AzW
   (fun w hw=> hP (w^2) (aw w (Finset.mem_filter.mp hw).1))
   (fun w hw=> (Finset.mem_filter.mp hw).2)
   (fun w hw=> b9 (w^2) (aw w (Finset.mem_filter.mp hw).1))
   (fun w hw i hi=> (aV (w^2) (aw w (Finset.mem_filter.mp hw).1) i).mp hi)
   (fun w hw=> bH (w^2) (aw w (Finset.mem_filter.mp hw).1))
  refine cj.trans (max_le (by norm_num) ?_)
  unfold uhQ;norm_num[N,wY,A]
 have aU:wdeg wY H1<=10346146:=by
  have h1:=wdeg_mul wY aF.ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr aD) uH.ne_zero)
  have hEq:H1*(Polynomial.C G0*(uH:Jf9 (Polynomial Fld)))=H:=by rw[← aB];ring
  rw[hEq] at h1;omega
 have aX:wYZ 2 H1<=468:=by
  have h1:=JXz 2 aF.ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr aD) uH.ne_zero)
  have hEq:H1*(Polynomial.C G0*(uH:Jf9 (Polynomial Fld)))=H:=by rw[← aB];ring
  rw[hEq] at h1;omega
 have ba:(bm.card:ℚ)<=((aC:ℕ):ℚ):=by
  by_cases hDH1:JfU H1=0
  ·simpa using linear u₀ u₁ 2 (Or.inr rfl) H1 aF hDH1 aZ (by omega) (fun _=> aU) aX
    bm PW AzW (fun w hw=> hP (w^2) (aw w (Finset.mem_filter.mp hw).1))
    (fun w hw=> (Finset.mem_filter.mp hw).2)
    (fun w hw=> b9 (w^2) (aw w (Finset.mem_filter.mp hw).1))
    (fun w hw i=> aV (w^2) (aw w (Finset.mem_filter.mp hw).1) i)
    (fun w hw=> bH (w^2) (aw w (Finset.mem_filter.mp hw).1))
  ·have cB:=zk7 u₀ u₁ (Or.inr rfl) aF aZ aU
    (fun k j i=> unG aX k j i) hDH1 bm PW AzW
    (fun w hw=> hP (w^2) (aw w (Finset.mem_filter.mp hw).1))
    (fun w hw=> (Finset.mem_filter.mp hw).2)
    (fun w hw=> b9 (w^2) (aw w (Finset.mem_filter.mp hw).1))
    (fun w hw i hi=> (aV (w^2) (aw w (Finset.mem_filter.mp hw).1) i).mp hi)
    (fun w hw=> bH (w^2) (aw w (Finset.mem_filter.mp hw).1))
   exact cB.trans (by exact_mod_cast bj)
 have bQ:S.card<=bx.card+bm.card:=by
  rw[← bo];exact (Finset.card_le_card be).trans (Finset.card_union_le _ _)
 have hSQ:(S.card:ℚ)<=(bx.card:ℚ)+(bm.card:ℚ):=by exact_mod_cast bQ
 push_cast at ba ⊢;linarith
theorem zk6 {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  [UniqueFactorizationMonoid (Jf9 R)]
  {Q F:Jf9 R} (hD:JfU Q=0) (hF:Irreducible F)
  (hdiv:F∣Q) (aw:JfU F≠0):F^2∣Q:=by
 obtain ⟨G,rfl⟩:=hdiv
 have hp:Prime F:=UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
 have hn: ¬ F∣JfU F:=by
  rw[Jp0 1 (by decide) hF.ne_zero]
  exact aw
 rw[urS] at hD
 have hd:F∣JfU F*G:=by
  refine ⟨JfU G,?_⟩
  calc
   JfU F*G =
     JfU F*G+(F*JfU G+F*JfU G):=by
    rw[CharTwo.add_self_eq_zero,add_zero]
   _=(JfU F*G+F*JfU G)+F*JfU G:=(add_assoc _ _ _).symm
   _=F*JfU G:=by rw[hD,zero_add]
 obtain ⟨H,rfl⟩:=(hp.dvd_or_dvd hd).resolve_left hn
 exact ⟨H,by rw[sq,mul_assoc]⟩
theorem zk9
  {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  [UniqueFactorizationMonoid (Jf9 R)]
  {Q F:Jf9 R} (hQ:Q≠0) (hdeg:Q.natDegree<=3) (hD:JfU Q=0)
  (hF:Irreducible F) (hdiv:F∣Q) (hpos:1<=F.natDegree)
  (aw:JfU F≠0):F.natDegree=1:=by
 obtain ⟨G,hG⟩:=zk6 hD hF hdiv aw
 have hg:G≠0:=fun h=> hQ (by rw[hG,h,mul_zero])
 have hmul:=natDegree_mul (pow_ne_zero 2 hF.ne_zero) hg
 rw[natDegree_pow,← hG] at hmul
 omega
def kFP (quadCap:ℕ):Prop:=
 ∀ (u₀ u₁:Idx->Fld) (F:Poly),Irreducible F->JfU F=0 →
  F.natDegree=2->F.coeff 1≠0->wdeg wY F<=20692293->wYZ 1 F<=195 →
  ∀ (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx),
   (∀ z∈S,(P z).natDegree<=wY/\A<=(Az z).card/\ut3 u₀ u₁ (Az z)) →
   (∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
   (∀ z∈S,Jsy (ubu F z) (P z)=0)->S.card<=quadCap
def kFR (cubicCap:ℕ):Prop:=
 ∀ (u₀ u₁:Idx->Fld) (F:Poly),Irreducible F->JfU F=0 →
  F.natDegree=3->wdeg wY F<=20692293->wYZ 1 F<=195 →
  ∀ (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx),
   (∀ z∈S,(P z).natDegree<=wY/\A<=(Az z).card/\ut3 u₀ u₁ (Az z)) →
   (∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
   (∀ z∈S,Jsy (ubu F z) (P z)=0)->S.card<=cubicCap
noncomputable def zk4 (linearCap1 linearCap2 quadCap cubicCap:ℕ) (F:Poly):ℕ:=by
 classical
 exact if F.natDegree=1 then linearCap1
  else if F.natDegree=2 then
   if F.coeff 1=0 then linearCap2+0xe8d4a51000 else quadCap
  else cubicCap
def zk5 (linearCap1 linearCap2 quadCap cubicCap:ℕ):Prop:=
 ∀ (u₀ u₁:Idx->Fld) (Q F:Poly),Q≠0->JfU Q=0 →
  Q.natDegree<=3->wdeg wY Q<=20692293->wYZ 1 Q<=195 →
  F∣Q->Irreducible F->1<=F.natDegree →
  ∀ (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx),
   (∀ z∈S,(P z).natDegree<=wY/\A<=(Az z).card/\ut3 u₀ u₁ (Az z)) →
   (∀ z∈S,∀ i:Idx,i∈Az z ↔
    (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
   (∀ z∈S,Jsy (ubu F z) (P z)=0) →
   S.card<=zk4 linearCap1 linearCap2 quadCap cubicCap F
theorem zka {linearCap1 linearCap2 quadCap cubicCap:ℕ}
  (linearBound:kFO linearCap1 linearCap2)
  (quadraticBound:kFP quadCap) (cubicBound:kFR cubicCap)
  (aA:0x9184e72a000<=linearCap1) (aB:0x9184e72a000<=linearCap2):
  zk5 linearCap1 linearCap2 quadCap cubicCap:=by
 intro u₀ u₁ Q F hQ hDQ hQdeg hQW hQZ hdiv hirr hpos S P Az hP hmatch onF
 obtain ⟨G,eq⟩:=hdiv
 have hr:G≠0:=fun hz=> hQ (by rw[eq,hz,mul_zero])
 have hs:=natDegree_mul hirr.ne_zero hr
 have hw:=wdeg_mul wY hirr.ne_zero hr
 have hz:=JXz 1 hirr.ne_zero hr
 rw[← eq] at hs hw hz
 have fw:wdeg wY F<=20692293:=by omega
 have fz:wYZ 1 F<=468:=by omega
 have aw: ∀ z∈S,∀ i,i∈Az z ↔
   (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^1*u₁ i:=by
  simpa only [pow_one] using hmatch
 have hdeg:=fun z h=> (hP z h).1
 have hagree:=fun z h=> (hP z h).2.1
 have aC:=fun z h=> (hP z h).2.2
 by_cases hD:JfU F=0
 ·rcases (show F.natDegree=1\/F.natDegree=2\/F.natDegree=3 by omega) with d|d | d
  ·have hl:=linearBound u₀ u₁ 1 (Or.inl rfl) F hirr hD d fw (by intro h;omega) fz
    S P Az hdeg onF hagree aw aC
   simp only[zk4,d,if_pos rfl] at ⊢ hl
   exact_mod_cast hl
  ·by_cases h1:F.coeff 1=0
   ·have hl:=zk8 linearBound aB u₀ u₁ hD d h1 fw fz
     S P Az hdeg onF hagree hmatch aC
    simp[zk4,d,h1]
    exact_mod_cast hl
   ·simpa [zk4,d,h1] using
     quadraticBound u₀ u₁ F hirr hD d h1 fw (by omega) S P Az hP hmatch onF
  ·simpa [zk4,d] using cubicBound u₀ u₁ F hirr hD d fw (by omega) S P Az hP hmatch onF
 ·have d:=zk9 hQ hQdeg hDQ hirr ⟨G,eq⟩ hpos hD
  obtain ⟨H,hH⟩:=zk6 hDQ hirr ⟨G,eq⟩ hD
  have hn:H≠0:=fun h=> hQ (by rw[hH,h,mul_zero])
  have hw':=wdeg_mul wY (pow_ne_zero 2 hirr.ne_zero) hn
  rw[← hH,sq,wdeg_mul wY hirr.ne_zero hirr.ne_zero] at hw'
  have hl:=zk7 u₀ u₁ (Or.inl rfl) hirr d (by omega)
   (unG fz) hD S P Az hdeg onF hagree
   (fun z h i hi=> (aw z h i).mp hi) aC
  simp[zk4,d]
  exact (show S.card<=0x9184e72a000 by exact_mod_cast hl).trans aA
end ProximityPrize.SubmissionBinaryLower.uACw
section
open Lean Elab Command
namespace ProximityPrize.SubmissionBinaryLower.uACt
open Polynomial ubi utQ uwO
open urL uAQS BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 2000000
local notation (priority:=high) "X" => Polynomial.X
local notation "triEval" => BCHKSSubstitutionVanish.triEval
private theorem ai {R:Type*} [CommRing R] (P:Polynomial R[X]) (a b:ℕ):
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
private noncomputable def a8 {K:Type*} [Field K] (n:ℕ) (p:Polynomial K[X]):Polynomial K[X]:=
 (Polynomial.divX^[n]) p
private theorem a9 {K:Type*} [Field K] (n:ℕ) (p:Polynomial K[X]) (a:ℕ):
 (a8 n p).coeff a=p.coeff (a+n):=by
 unfold a8
 induction n generalizing p with
 | zero=>simp
 | succ n ih=>
  rw[Function.iterate_succ_apply,ih,Polynomial.coeff_divX,Nat.add_assoc]
private noncomputable def aj {K:Type*} [Field K] (n:ℕ):Polynomial K[X] →ₗ[K] Polynomial K[X] where
 toFun:=a8 n
 map_add':=by
  intro p q
  apply Polynomial.ext
  intro i
  simp only[a9,coeff_add]
 map_smul':=by
  intro k p
  apply Polynomial.ext
  intro i
  simp only[RingHom.id_apply,a9,Polynomial.coeff_smul]
private theorem ab {K:Type*} [Field K] {n:ℕ} {p q:Polynomial K[X]}
    (zero:∀ j < n,p.coeff j=0) (div:q∣aj n p):q∣p:=by
 have back:p=a8 n p*Polynomial.X^n:=by
  apply Polynomial.ext
  intro i
  by_cases h:n<=i
  ·obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le h
   rw[add_comm n,Polynomial.coeff_mul_X_pow,a9]
  ·rw[zero i (by omega),Polynomial.coeff_mul_X_pow',if_neg h]
 rw[back]
 exact dvd_mul_of_dvd_left div _
def kFN (T d H e s:ℕ):ℕ:=
 (∑ l:Fin s,(s-l.val))*(e*(T+1))+
 (∑ l:Fin s,(s-l.val)*(d-(e+1)*(s-l.val)+1))*H
theorem interpolate {K I:Type*} [Field K] [CharP K 2] [Fintype I] {w q W T d H:ℕ}
  (x:I->K) (y:I->K[X]) (hy: ∀ i,(y i).natDegree<=q) (r:I->ℕ)
  (E:Finset I) (tail:I->Polynomial K[X]) (e s:I->ℕ)
  (nonzero: ∀ i∈E,tail i≠0) (bounded: ∀ i∈E,InBox (tail i) (e i) H)
  (span:w*d<=W) (seed:q*d<=T)
  (m:ℕ) (paid:∀ i∈E,m+s i<=r i)
  (width: ∀ i∈E,m+(e i+1)*s i<=d) (height: ∀ i∈E,H*s i<=T-q*m)
  (fee:Fintype.card (kIe r q T)+(∑ i∈E,kFN (T-q*m) (d-m) H (e i) (s i)) <
   Fintype.card (Columns w q W T d)):
  ∃ G:Jas (Polynomial K),G≠0/\G.natDegree<=d/\
   (∀ j i,((G.coeff j).coeff i).natDegree<=T)/\
   (∀ z (P:K[X]),P.natDegree<=w->(triEval G z P).natDegree<=W)/\
   ucT.Weighted.ubm G w<=W/\
   (∀ i,ucV.YQB G (x i) (y i) (r i))/\
   ∀ i∈E,∀ l< s i,(tail i)^(s i-l)∣
    (Polynomial.Bivariate.swap (ucV.YQz G (x i) (y i))).coeff l:=by
 classical
 let C₀:=Columns w q W T d
 let R₀:=kIe r q T
 let L:=Σ i:E,Fin (s i.val)
 let b (j:L):=s j.1.val-j.2.val
 let dh (j:L):=e j.1.val*b j
 let sh (j:L):=H*b j
 let D (j:L):=d-m-(e j.1.val+1)*b j
 let ZH (j:L):=T-q*m-sh j
 have bd (j:L):m+b j+dh j<=d:=by
  have h:=Nat.mul_le_mul_left (e j.1.val+1) (show b j<=s j.1.val from Nat.sub_le ..)
  have h':=width _ j.1.property
  rw[add_mul,one_mul] at h
  unfold dh
  omega
 have bs (j:L):sh j<=T-q*m:=(Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans (height j.1 j.1.property)
 have completeD (j:L):D j+dh j+(m+b j)=d:=by
  have h:=bd j
  unfold D
  unfold dh at h ⊢
  rw[add_mul,one_mul]
  omega
 have completeH (j:L):ZH j+sh j=T-q*m:=Nat.sub_add_cancel (bs j)
 let shifted (i:I):(C₀->K)→ₗ[K]Jas (Polynomial K):=
  (u9i.YNC (x i) (y i)).comp (kId w q W T d)
 let O:(C₀->K)→ₗ[K](R₀->K):=
  {toFun:=fun v ⟨i,j,k,a⟩=> (((shifted i v).coeff j.val).coeff k.val).coeff a.val
   map_add':=fun u v=> by funext ⟨i,j,k,a⟩;simp[coeff_add]
   map_smul':=fun a v=> by funext ⟨i,j,k,l⟩;simp[Polynomial.coeff_smul] }
 let J₀ (j:L):(C₀->K)→ₗ[K]Polynomial K[X]:=
  ((Polynomial.lcoeff (Polynomial K[X]) j.2.val).restrictScalars K).comp
   ((kIf (x j.1) (y j.1)).comp (kId w q W T d))
 let J (j:L):=(aj (m+b j)).comp (J₀ j)
 let Q (j:L):=(tail j.1)^(b j)
 have qcap (j:L):InBox (Q j) (dh j) (sh j):=by
  simpa only [Q,dh,sh,Nat.mul_comm (e j.1.val),Nat.mul_comm H]
   using box_pow (bounded j.1 j.1.property) (b j)
 have jq (j:L) (v:C₀->K):InBox (J j v) (D j+dh j) (ZH j+sh j):=by
  have box:InBox (J₀ j v) d T:=jet_box v (x j.1) (y j.1) (hy j.1) seed j.2.val
  change InBox (a8 (m+b j) (J₀ j v)) _ _
  constructor
  ·apply natDegree_le_iff_coeff_eq_zero.mpr
   intro i hi
   rw[a9]
   exact coeff_eq_zero_of_natDegree_lt (box.1.trans_lt (by have:=completeD j;omega))
  ·intro i
   rw[a9,completeH]
   change (((Polynomial.Bivariate.swap (ucV.YQz (poly v) (x j.1) (y j.1))).coeff j.2.val).coeff
     (i+(m+b j))).natDegree<=T-q*m
   rw[ai]
   exact (kIk v (x j.1) (y j.1) (hy j.1) seed _ _).trans
     (Nat.sub_le_sub_left (Nat.mul_le_mul_left q (by omega)) T)
 have growth (j:L):
   (D j+dh j+1)*(ZH j+sh j+1)<=(D j+1)*(ZH j+1)+
    (b j*(e j.1.val*(T-q*m+1))+b j*(D j+1)*H):=by
  rw[←completeH j]
  dsimp only[dh,sh]
  exact le_of_eq (by ring)
 have all:=Finset.sum_le_sum (fun j (_:j∈Finset.univ)=> growth j)
 rw[Finset.sum_add_distrib] at all
 have fees:(∑ j:L,(b j*(e j.1.val*(T-q*m+1))+b j*(D j+1)*H)) =
   ∑ i∈E,kFN (T-q*m) (d-m) H (e i) (s i):=by
  rw[Fintype.sum_sigma,←Finset.sum_coe_sort E]
  apply Finset.sum_congr rfl
  intro i hi
  simp only[kFN,D,b,Finset.sum_mul,Finset.sum_add_distrib]
 rw[fees] at all
 have sc:Fintype.card R₀+(∑ j:L,(D j+dh j+1)*(ZH j+sh j+1)) <
   Fintype.card C₀+(∑ j:L,(D j+1)*(ZH j+1)):=by
  have fee':Fintype.card R₀+(∑ i∈E,kFN (T-q*m) (d-m) H (e i) (s i))< Fintype.card C₀:=fee
  omega
 obtain ⟨v,vne,vord,vjets⟩:=uAd9 O J Q D ZH dh sh
  (fun j=> pow_ne_zero _ (nonzero _ j.1.property)) qcap jq sc
 have pzero:poly (0:C₀->K)=0:=(kId w q W T d).map_zero
 refine ⟨poly v,fun h=> vne (kIp w q W T d (h.trans pzero.symm)),kIi v,
  (kIg v span).1,?_,?_,?_,?_⟩
 ·intro z P hp
  exact YQS (poly v) z P w W hp (kIg v span).2
 ·unfold ucT.Weighted.ubm
  apply Finset.sup_le
  intro j hj
  have aw:(poly v).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have hd:=(kIg v span).2 j ((poly v).coeff j).natDegree
   (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr aw)
  omega
 ·intro i
  apply kIl v _ _ (hy i) seed
  intro j k l
  exact congrFun vord ⟨i,j,k,l⟩
 ·intro i hi l ls
  have ho:ucV.YQB (poly v) (x i) (y i) (r i):=by
   apply kIl v _ _ (hy i) seed
   intro j k a
   exact congrFun vord ⟨i,j,k,a⟩
  apply ab (n:=m+(s i-l))
  ·intro j hj
   rw[ai]
   exact ho l j (by have:=paid i hi;omega)
  ·exact vjets (⟨⟨i,hi⟩,⟨l,ls⟩⟩:L)
theorem capture {K I:Type*} [Field K] [Fintype I] [DecidableEq I]
  (x:I↪K) (y:I->K[X]) (G:Jas (Polynomial K)) (z:K) (P:K[X])
  (m boost W:ℕ) (fit tailSites forcedSites:Finset I) (forced:forcedSites⊆fit)
  (tails:I->Polynomial K[X]) (depth:I->ℕ)
  (agreement: ∀ i∈fit,P.eval (x i)=(y i).eval z)
  (ord: ∀ i,ucV.YQB G (x i) (y i)
   (m+(if i∈tailSites then depth i else 0)+(if i∈forcedSites then boost else 0)))
  (jets: ∀ i∈tailSites,∀ l< depth i,(tails i)^(depth i-l)∣
   (Polynomial.Bivariate.swap (ucV.YQz G (x i) (y i))).coeff l)
  (miss: ∀ i∈tailSites,i∉fit →
   ((tails i).map (evalRingHom z)).eval (P.eval (x i)-(y i).eval z)=0)
  (degree:(triEval G z P).natDegree<=W)
  (load:W< m*fit.card+(∑ i∈tailSites,depth i)+boost*forcedSites.card):
  triEval G z P=0:=by
 classical
 by_contra ne
 let power (i:I):=(if i∈fit then m else 0)+(if i∈tailSites then depth i else 0)+
  (if i∈forcedSites then boost else 0)
 have div (i:I) (_:i∈(Finset.univ:Finset I)):(X-C (x i))^(power i)∣triEval G z P:=by
  by_cases h:i∈fit
  ·have r:=ucV.YQL G (x i) z (y i) P _
    (ord i) (agreement i h) ne
   apply (le_rootMultiplicity_iff (p:=triEval G z P) ne).mp
   simpa only [power,ite_eq_left h] using r
  have hf:i∉forcedSites:=fun f=> h (forced f)
  by_cases t:i∈tailSites
  ·rw[show power i=depth i by simp[power,h,hf,t]]
   exact kIn G (x i) z (y i) P (tails i) (depth i) (miss i t h) (jets i t)
  ·simp only[power,ite_eq_right h,ite_eq_right hf,ite_eq_right t,zero_add,pow_zero,one_dvd]
 have cap:=(ubY.utE Finset.univ x x.injective
  (triEval G z P) ne power div).trans degree
 have tall:(∑ i:I,power i)=m*fit.card+(∑ i∈tailSites,depth i)+boost*forcedSites.card:=by
  simp only[power,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
 exact (not_le_of_gt load) (tall ▸ cap)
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
theorem zkb:
  (2097152:ℤ)*JXx 7 3 1 783<JXB 1048575 20676599 3 1 783:=by
 unfold JXB JXx
 rw[JXW,JY3,J_0,J_4]
 decide +kernel
theorem zkc {K I:Type*} [Field K] [CharP K 2] [Fintype I]
  (n:Fintype.card I=2097152) (x:I ↪ K) (y:I->K[X])
  (hy: ∀ i,(y i).natDegree<=1):
  ∃ Q:Jf9 (Polynomial K),Q≠0/\JfU Q=0/\Q.natDegree<=3/\
   wdeg 1048575 Q<=20676599/\wYZ 1 Q<=783/\
   ∀ (z:K) (P:K[X]) (S:Finset I),P.natDegree<=1048575->A<=S.card →
    (∀ i∈S,P.eval (x i)=(y i).eval z)->Jsy (ubu Q z) P=0:=by
 exact yQB x y hy 1048575 20676599 7 3 A 783
  (by decide) (by decide) (by decide) (by decide) (by rw[n];exact zkb)
theorem zkd:
  (2097152:ℤ)*JXx 9 5 1 162<JXB 1048575 26584199 5 1 162:=by
 unfold JXB JXx
 rw[JXW,JY3,J_0,J_4]
 decide +kernel
theorem zke {K I:Type*} [Field K] [CharP K 2] [Fintype I]
  (n:Fintype.card I=2097152) (x:I ↪ K) (y:I->K[X])
  (hy: ∀ i,(y i).natDegree<=1):
  ∃ Q:Jf9 (Polynomial K),Q≠0/\JfU Q=0/\Q.natDegree<=5/\
   wdeg 1048575 Q<=26584199/\wYZ 1 Q<=162/\
   ∀ (z:K) (P:K[X]) (S:Finset I),P.natDegree<=1048575->A<=S.card →
    (∀ i∈S,P.eval (x i)=(y i).eval z)->Jsy (ubu Q z) P=0:=by
 exact yQB x y hy 1048575 26584199 9 5 A 162
  (by decide) (by decide) (by decide) (by decide) (by rw[n];exact zkd)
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
local notation "Poly" => Jf9 (Polynomial Fld)
private theorem ak {Q G F:Poly}
  (hQ:Q≠0) (dQ:JfU Q=0) (sQ:Q.natDegree<=3) (wQ:wdeg wY Q<=20676599)
  (hG:G≠0) (dG:JfU G=0) (zG:wYZ 1 G<=162)
  (irr:Irreducible F) (q:F∣Q) (g:F∣G):
  ∃ H:Poly,H≠0/\JfU H=0/\H.natDegree<=3/\wdeg wY H<=20676599/\wYZ 1 H<=162/\F∣H:=by
 have common:∃ H:Poly,H≠0/\JfU H=0/\F∣H/\H∣Q/\H∣G:=by
  by_cases h:JfU F=0
  ·exact ⟨F,irr.ne_zero,h,dvd_refl F,q,g⟩
  ·exact ⟨F^2,pow_ne_zero _ irr.ne_zero,wlx F,⟨F,sq F⟩,
    zk6 dQ irr q h,zk6 dG irr g h⟩
 obtain ⟨H,nH,dH,dvd,⟨J,j⟩,⟨L,l⟩⟩:=common
 have nJ:J≠0:=fun h=>hQ (by rw[j,h,mul_zero])
 have nL:L≠0:=fun h=>hG (by rw[l,h,mul_zero])
 rw[j,natDegree_mul nH nJ] at sQ
 rw[j,wdeg_mul wY nH nJ] at wQ
 rw[l,JXz 1 nH nL] at zG
 exact ⟨H,nH,dH,by omega,by omega,by omega,dvd⟩
private theorem al (u₀ u₁:Idx->Fld) {Q G F:Poly}
  (hQ:Q≠0) (sQ:Q.natDegree<=3) (wQ:wdeg wY Q<=20676599) (zQ:wYZ 1 Q<=783)
  (hG:G≠0) (sG:G.natDegree<=5) (wG:wdeg wY G<=26584199) (zG:wYZ 1 G<=162)
  (irr:Irreducible F) (hp:1<=F.natDegree) (q:F∣Q) (g:¬F∣G)
  (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx)
  (spec:∀ z∈S,(P z).natDegree<=wY/\A<=(Az z).card/\ut3 u₀ u₁ (Az z))
  (fit:∀ z∈S,∀ i:Idx,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF:∀ z∈S,Jsy (ubu F z) (P z)=0)
  (onG:∀ z∈S,Jsy (ubu G z) (P z)=0):
  S.card<=7200000000000:=by
 obtain ⟨J,j⟩:=q
 have nJ:J≠0:=fun h=>hQ (by rw[j,h,mul_zero])
 rw[j,natDegree_mul irr.ne_zero nJ] at sQ
 rw[j,wdeg_mul wY irr.ne_zero nJ] at wQ
 rw[j,JXz 1 irr.ne_zero nJ] at zQ
 have wF:wdeg wY F<=20676599:=by omega
 have zF:wYZ 1 F<=783:=by omega
 let R:=Polynomial.resultant F G F.natDegree 5
 have nR:R≠0:=by
  apply kd4 F G F.natDegree 5
   (u7W irr hp) rfl hp sG hG
  exact fun h=>g (u3T.kHg irr hp h)
 have bR:R.natDegree<=159:=by
  have hw:wY=1048575:=rfl
  have h:=uu4 F G wY 20676599 26584199 F.natDegree 5
   wF wG (by rw[hw];omega)
  refine (kda R wY (by decide)).trans
   ((Nat.div_le_div_right h).trans ?_)
  rw[hw]
  omega
 have zR:∀ j a,((R.coeff j).coeff a).natDegree<=4401:=by
  intro k a
  exact (kd7 F G F.natDegree 5 783 162
   (unG zF) (unG zG) k a).trans (by omega)
 have curve:∀ z∈S,triEval R z (P z)=0:=fun z hz=>
  uxP F G F.natDegree 5 le_rfl sG (by omega) z (P z) (onF z hz) (onG z hz)
 have aw:=up5.un4 u₀ u₁ 1 le_rfl R 159 4401 nR bR zR S P Az
  (fun z hz=>(spec z hz).1) curve (fun z hz=>(spec z hz).2.1)
  (fun z hz i hi=>by simpa only [pow_one] using (fit z hz i).mp hi)
  (fun z hz=>(spec z hz).2.2)
 have pay:(S.card:ℚ)<=(7200000000000:ℚ):=by
  refine aw.trans (max_le (by norm_num) ?_)
  unfold up5.uhQ
  norm_num[N,wY,A]
 exact_mod_cast pay
private def a7 (linearCap1 linearCap2 quadCap cubicCap d:ℕ):ℕ:=
 if d=0 then 0
 else if d=1 then linearCap1
 else if d=2 then max (2*linearCap1) (max (linearCap2+0xe8d4a51000) quadCap)
 else max (3*linearCap1) (max (linearCap1+max (linearCap2+0xe8d4a51000) quadCap) cubicCap)
def kFQ (linearCap1 linearCap2 quadCap cubicCap:ℕ):ℕ:=
 124634479344+a7 linearCap1 linearCap2 quadCap cubicCap 3
private lemma am {R:Jas (Polynomial Fld)} {U:Poly}
  (hr:R≠0) (hu:U≠0) (e:Polyˣ)
  (bound:wdeg wY (Polynomial.C R*U*(e:Poly))<=20676599) :
  R.natDegree<=19/\(U.natDegree=3->R.natDegree<=16):=by
 rw[wdeg_mul wY (mul_ne_zero (Polynomial.C_ne_zero.mpr hr) hu) e.ne_zero,
    wdeg_mul wY (Polynomial.C_ne_zero.mpr hr) hu] at bound
 have r:R.natDegree*wY<=wdeg wY (Polynomial.C R):=by
  refine (uu2 wY R hr).trans ?_
  simpa only [Polynomial.coeff_C_zero,zero_mul,Nat.sub_zero] using
   u5x (wY:=wY) (Fpoly:=Polynomial.C R) le_rfl 0
 have u:=udD.uxR (wY:=wY) (Fpoly:=U)
   le_rfl U.natDegree (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hu)
 have total:R.natDegree*1048575+U.natDegree*1048574<=20676599:=by
  change R.natDegree*wY+U.natDegree*(wY-1)<=20676599
  omega
 omega
private lemma ao (l₁ l₂ q c d:ℕ) (h:d<=3) (hl:0xae9f7bcc000<=l₁) :
  (if d=3 then 124634479344 else 148757179952)+a7 l₁ l₂ q c d<=kFQ l₁ l₂ q c:=by
 interval_cases d <;> simp [kFQ,a7] <;> omega
private lemma ap (l₁ l₂ q c:ℕ) {a b:ℕ} (h:a+b<=3):
  a7 l₁ l₂ q c a+a7 l₁ l₂ q c b<=a7 l₁ l₂ q c (a+b):=by
 have ha:a<=3:=by omega
 have hb:b<=3:=by omega
 interval_cases a<;>interval_cases b<;>simp_all [a7]<;>omega
private lemma aq (l₁ l₂ q c:ℕ) {F:Poly}
  (hp:1<=F.natDegree) (hd:F.natDegree<=3):
  max l₁ (zk4 l₁ l₂ q c F)<=a7 l₁ l₂ q c F.natDegree:=by
 classical
 rcases (show F.natDegree=1\/F.natDegree=2\/F.natDegree=3 by omega) with h|h|h <;>
  simp[zk4,h,a7]<;>(try split_ifs)<;>omega
private theorem av (l₁ l₂ q c:ℕ) (m:Multiset Poly) (f:Poly->Finset Fld)
  (hn: ∀ x∈m,x≠0) (hp: ∀ x∈m,1<=x.natDegree) (hd:m.prod.natDegree<=3)
  (hc: ∀ x∈m,(f x).card<=max l₁ (zk4 l₁ l₂ q c x)):
  (m.toFinset.biUnion f).card<=a7 l₁ l₂ q c m.prod.natDegree:=by
 classical
 induction m using Multiset.induction_on with
 | empty=> simp[a7]
 | cons x l ih=>
  have hx:=hn x (Multiset.mem_cons_self _ _)
  have hl:=fun a ha=> hn a (Multiset.mem_cons_of_mem ha)
  have h0:l.prod≠0:=Multiset.prod_ne_zero (s:=l) fun h=> hl 0 h rfl
  rw[Multiset.prod_cons,natDegree_mul hx h0] at hd ⊢
  rw[Multiset.toFinset_cons,Finset.biUnion_insert]
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add ?_ ?_).trans (ap l₁ l₂ q c hd))
  ·exact (hc x (Multiset.mem_cons_self _ _)).trans
    (aq l₁ l₂ q c (hp x (Multiset.mem_cons_self _ _)) (by omega))
  ·exact ih hl (fun a ha=> hp a (Multiset.mem_cons_of_mem ha)) (by omega)
    (fun a ha=> hc a (Multiset.mem_cons_of_mem ha))
theorem zkf {linearCap1 linearCap2 quadCap cubicCap:ℕ}
  (aL:0xae9f7bcc000<=linearCap1)
  (count:zk5 linearCap1 linearCap2 quadCap cubicCap):
  LineExactAgreementBound BinaryIRSProfile.domain (wY+1) A
   (kFQ linearCap1 linearCap2 quadCap cubicCap:ℝ):=by
 intro u₀ u₁
 let agr (z:Fld) (Q:Polynomial Fld):Finset Idx:=
  polynomialAgreementSet BinaryIRSProfile.domain (fun i=> u₀ i+z*u₁ i) Q
 let pred (z:Fld):Prop:=
  ∃ P:Polynomial Fld,P.natDegree<=wY/\
   A<=(agr z P).card/\ut3 u₀ u₁ (agr z P)
 classical
 let S:Finset Fld:=Set.toFinset {z:Fld|pred z}
 have aO: ∀ z:Fld,z∈S↔pred z:=fun z=> by
  simp only[S,Set.mem_toFinset,Set.mem_ofPred_eq]
 have aY:(S.card:ℚ)<=((kFQ linearCap1 linearCap2 quadCap cubicCap:ℕ):ℚ):=by
  let P (z:Fld):Polynomial Fld:=
   if hz:z∈S then Classical.choose ((aO z).mp hz) else 0
  let Az (z:Fld):Finset Idx:=agr z (P z)
  have aB: ∀ z∈S,(P z).natDegree<=wY/\A<=(Az z).card/\ut3 u₀ u₁ (Az z):=by
   intro z hz;simp only[P,Az,dite_eq_left hz]
   exact Classical.choose_spec ((aO z).mp hz)
  have aH: ∀ z∈S,∀ i:Idx,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i:=
   fun z _ i=> by simp only[Az,agr,mem_polynomialAgreementSet]
  let W0:ℕ:=20676599
  obtain ⟨Q,aK,bA,aR,aI,bl,van⟩:=
   BinaryHeadroom.zkc BinaryIRSProfile.card_index
    BinaryIRSProfile.domain (linePow u₀ u₁ 1) (fun i=> ugF u₀ u₁ 1 i)
  change wdeg wY Q<=W0 at aI
  obtain ⟨G,ba,bx,bj,b9,aQ,vanG⟩:=
   BinaryHeadroom.zke BinaryIRSProfile.card_index
    BinaryIRSProfile.domain (linePow u₀ u₁ 1) (fun i=> ugF u₀ u₁ 1 i)
  have aV: ∀ z∈S,Jsy (ubu G z) (P z)=0:=by
   intro z hz
   refine vanG z (P z) (Az z) (aB z hz).1 (aB z hz).2.1 ?_
   intro i hi;rw[udz,pow_one];exact (aH z hz i).mp hi
  have aT: ∀ z∈S,Jsy (ubu Q z) (P z)=0:=by
   intro z hz
   refine van z (P z) (Az z) (aB z hz).1 (aB z hz).2.1 ?_
   intro i hi;rw[udz,pow_one];exact (aH z hz i).mp hi
  let facs:=UniqueFactorizationMonoid.normalizedFactors Q
  let aD:=facs.filter fun F=> F.natDegree=0
  let aA:=facs.filter fun F=> 1<=F.natDegree
  have aM:facs=aD+aA:=by
   ext F;simp only[aD,aA,Multiset.count_add,Multiset.count_filter]
   by_cases h0:F.natDegree=0
   ·simp[h0]
   ·simp[h0,show 1<=F.natDegree by omega]
  obtain ⟨uQ,bC⟩:=UniqueFactorizationMonoid.prod_normalizedFactors (a:=Q) aK
  have aC:aD.prod*aA.prod*(uQ:Jf9 (Polynomial Fld))=Q:=by
   rw[← Multiset.prod_add,← aM];exact bC
  have aN:aD.prod.natDegree=0:=by
   have b7: ∀ m:Multiset (Jf9 (Polynomial Fld)),(∀ F∈m,F.natDegree=0)->m.prod.natDegree=0:=by
    intro m;induction m using Multiset.induction_on with
    | empty=> intro _;simp
    | cons a s ih=>
      intro h;rw[Multiset.prod_cons]
      exact Nat.eq_zero_of_le_zero (Polynomial.natDegree_mul_le.trans
       (by rw[h a (Multiset.mem_cons_self a s),ih (fun x hx=> h x (Multiset.mem_cons_of_mem hx))]))
   exact b7 aD fun F hF=> (Multiset.mem_filter.mp hF).2
  let G0:Jas (Polynomial Fld):=aD.prod.coeff 0
  have aw:aD.prod=Polynomial.C G0:=Polynomial.eq_C_of_natDegree_eq_zero aN
  have aG:G0≠0:=fun h0=> aK (by rw[← aC,aw,h0,map_zero,zero_mul,zero_mul])
  have aF:aA.prod≠0:=fun h0=> aK (by rw[← aC,h0,mul_zero,zero_mul])
  obtain ⟨bt,bq⟩:=am aG aF uQ (by
   rw[← aw,aC];exact aI)
  have aW:wYZ 1 (Polynomial.C G0)<=783:=by
   have h1:=JXz 1 (Polynomial.C_ne_zero.mpr aG) (mul_ne_zero aF uQ.ne_zero)
   rw[← mul_assoc,show Polynomial.C G0*aA.prod*(uQ:Jf9 (Polynomial Fld))=Q by
    rw[← aw,aC]] at h1;omega
  let S0:=S.filter fun z=> triEval G0 z (P z)=0
  have residual (b:ℕ) (h:G0.natDegree<=b) :
    (S0.card:ℚ)<=max (783:ℚ) (up5.uhQ 1 b 783):=by
   exact up5.un4 u₀ u₁ 1 le_rfl G0 b 783 aG h
    (fun j a=> by simpa only [Polynomial.coeff_C_zero] using unG aW 0 j a) S0 P Az
    (fun z hz=> (aB z (Finset.mem_filter.mp hz).1).1)
    (fun z hz=> (Finset.mem_filter.mp hz).2)
    (fun z hz=> (aB z (Finset.mem_filter.mp hz).1).2.1)
    (fun z hz i hi=> by simpa only [pow_one] using (aH z (Finset.mem_filter.mp hz).1 i).mp hi)
    (fun z hz=> (aB z (Finset.mem_filter.mp hz).1).2.2)
  have bB:S0.card<=(if aA.prod.natDegree=3 then 124634479344 else 148757179952):=by
   split
   ·rename_i full
    have strict:(S0.card:ℚ)<124634479345:=by
     refine (residual 16 (bq full)).trans_lt (max_lt (by norm_num) ?_)
     unfold up5.uhQ;norm_num[N,wY,A]
    exact Nat.le_of_lt_succ (by exact_mod_cast strict)
   ·have strict:(S0.card:ℚ)<148757179953:=by
     refine (residual 19 bt).trans_lt (max_lt (by norm_num) ?_)
     unfold up5.uhQ;norm_num[N,wY,A]
    exact Nat.le_of_lt_succ (by exact_mod_cast strict)
  let SF (F:Jf9 (Polynomial Fld)):Finset Fld:=S.filter fun z=> Jsy (ubu F z) (P z)=0
  have aS: ∀ z∈S,z∈S0\/∃ F∈aA,z∈SF F:=by
   intro z hz
   have h0:=aT z hz
   rw[← aC] at h0
   have aP: ∀ A B:Jf9 (Polynomial Fld),ubu (A*B) z=ubu A z*ubu B z:=
    fun A B=> by unfold ubu;exact Polynomial.map_mul _
   rw[aP,aP,upN,upN,aw] at h0
   have bo:Jsy (ubu (uQ:Jf9 (Polynomial Fld)) z) (P z)≠0:=by
    rcases uQ.isUnit with ⟨v,hv⟩;intro h0'
    have h1:=congrArg (fun q=> Jsy (ubu q z) (P z)) v.mul_inv
    rw[aP,upN,hv,h0',zero_mul] at h1
    have:Jsy (ubu (1:Jf9 (Polynomial Fld)) z) (P z)=1:=by
     unfold ubu Jsy;simp
    rw[this] at h1;exact one_ne_zero h1.symm
   rcases mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right bo) with hG|hFprod
   ·left;exact Finset.mem_filter.mpr ⟨hz,by simpa [ubu,Jsy,triEval] using hG⟩
   ·right
    have b7: ∀ m:Multiset (Jf9 (Polynomial Fld)),
      Jsy (ubu m.prod z) (P z)=0-> ∃ F∈m,Jsy (ubu F z) (P z)=0:=by
     intro m;induction m using Multiset.induction_on with
     | empty=> intro h;unfold ubu Jsy at h;simp at h
     | cons a s ih=>
       intro h;rw[Multiset.prod_cons,aP,upN] at h
       rcases mul_eq_zero.mp h with ha|hs
       ·exact ⟨a,Multiset.mem_cons_self a s,ha⟩
       ·obtain ⟨F,hF,hv⟩:=ih hs;exact ⟨F,Multiset.mem_cons_of_mem hF,hv⟩
    obtain ⟨F,hF,hv⟩:=b7 aA hFprod
    exact ⟨F,hF,Finset.mem_filter.mpr ⟨hz,hv⟩⟩
  have hc: ∀ F∈aA,(SF F).card<=max linearCap1 (zk4 linearCap1 linearCap2 quadCap cubicCap F):=by
   intro F hF
   have mem:=(Multiset.mem_filter.mp hF).1
   have irr:=UniqueFactorizationMonoid.irreducible_of_normalized_factor F mem
   have dvd:F∣Q:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors mem
   have pos:1<=F.natDegree:=(Multiset.mem_filter.mp hF).2
   have back:∀ z∈SF F,z∈S:=fun z hz=>(Finset.mem_filter.mp hz).1
   have onF:∀ z∈SF F,Jsy (ubu F z) (P z)=0:=fun z hz=>(Finset.mem_filter.mp hz).2
   by_cases common:F∣G
   ·obtain ⟨H,nH,dH,sH,wH,zH,fH⟩:=ak aK bA aR aI
     ba bx aQ irr dvd common
    exact (count u₀ u₁ H F nH dH sH (wH.trans (by decide)) (zH.trans (by decide)) fH irr pos (SF F) P Az
     (fun z hz=> aB z (back z hz)) (fun z hz=> aH z (back z hz)) onF).trans (le_max_right _ _)
   ·exact (al u₀ u₁ aK aR aI bl ba bj b9 aQ
     irr pos dvd common (SF F) P Az (fun z hz=>aB z (back z hz))
     (fun z hz=>aH z (back z hz)) onF (fun z hz=>aV z (back z hz))).trans
      ((by decide:7200000000000<=0xae9f7bcc000).trans (aL.trans (le_max_left _ _)))
  have hn: ∀ F∈aA,F≠0:=fun F hf=>
   (UniqueFactorizationMonoid.irreducible_of_normalized_factor F (Multiset.mem_filter.mp hf).1).ne_zero
  have hdeg:aA.prod.natDegree<=3:=by
   have hmul:=congrArg Polynomial.natDegree aC
   rw[Polynomial.natDegree_mul (mul_ne_zero (aw ▸ Polynomial.C_ne_zero.mpr aG) aF) uQ.ne_zero,
     Polynomial.natDegree_mul (aw ▸ Polynomial.C_ne_zero.mpr aG) aF] at hmul
   omega
  have hsub:S ⊆ S0 ∪ aA.toFinset.biUnion SF:=by
   intro z hz
   rcases aS z hz with h|⟨F,hF,hzF⟩
   ·exact Finset.mem_union_left _ h
   ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F,Multiset.mem_toFinset.mpr hF,hzF⟩)
  have bm:=(Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have bu:=av linearCap1 linearCap2 quadCap cubicCap aA SF hn
   (fun F hF=> (Multiset.mem_filter.mp hF).2) hdeg hc
  have hcap:=ao linearCap1 linearCap2 quadCap cubicCap _ hdeg aL
  exact_mod_cast bm.trans ((Nat.add_le_add bB bu).trans hcap)
 have be:S.card<=kFQ linearCap1 linearCap2 quadCap cubicCap:=by exact_mod_cast aY
 refine ⟨S,by exact_mod_cast be,?_⟩
 intro z hz P hPdeg hA
 have aX:P.natDegree<=wY:=by
  by_cases hP0:P=0
  ·simp[hP0]
  ·have:=(Polynomial.natDegree_lt_iff_degree_lt hP0).mpr hPdeg;omega
 have aJ: ¬ ut3 u₀ u₁ (agr z P):=by
  intro hbad
  exact hz ((aO z).mpr ⟨P,aX,hA,hbad⟩)
 unfold ut3 ubx.ufs at aJ;push Not at aJ
 obtain ⟨P₀,P₁,hP₀_deg,hP₁_deg,hagree⟩:=aJ
 have hP₀_lt:P₀.degree<(wY+1:ℕ):=by
  by_cases h0:P₀=0
  ·simp[h0]
  ·exact (Polynomial.natDegree_lt_iff_degree_lt h0).mp (by omega)
 have hP₁_lt:P₁.degree<(wY+1:ℕ):=by
  by_cases h0:P₁=0
  ·simp[h0]
  ·exact (Polynomial.natDegree_lt_iff_degree_lt h0).mp (by omega)
 have aZ:P=P₀+Polynomial.C z*P₁:=by
  let D:=P-(P₀+Polynomial.C z*P₁)
  have bf:D.natDegree<=wY:=by
   refine (Polynomial.natDegree_sub_le _ _).trans (max_le aX ?_)
   exact (Polynomial.natDegree_add_le _ _).trans (max_le hP₀_deg ((Polynomial.natDegree_C_mul_le _ _).trans hP₁_deg))
  have a_:D=0:=by
   by_contra hDne
   let roots_im:=(agr z P).image BinaryIRSProfile.domain
   have hsub:roots_im ⊆ D.roots.toFinset:=by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i,hi,rfl⟩
    rw[Multiset.mem_toFinset,Polynomial.mem_roots hDne,Polynomial.IsRoot.def]
    have bD:P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i:=
     (mem_polynomialAgreementSet _ _ _ _).mp hi
    have ⟨h0i,h1i⟩:=hagree i hi
    simp[D,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,bD,h0i,h1i]
   have aU:A<=D.natDegree:=by
    calc
     A<=(agr z P).card:=hA
     _=roots_im.card:=(Finset.card_image_of_injective _ BinaryIRSProfile.domain.injective).symm
     _<=D.roots.toFinset.card:=Finset.card_le_card hsub
     _<=D.roots.card:=Multiset.toFinset_card_le _
     _<=D.natDegree:=Polynomial.card_roots' D
   norm_num[A,wY] at aU bf;omega
  exact sub_eq_zero.mp a_
 refine ⟨P₀,P₁,hP₀_lt,hP₁_lt,aZ,?_⟩
 ext i
 rw[mem_polynomialAgreementSet,mem_commonPolynomialAgreementSet]
 constructor
 ·intro hi;exact hagree i ((mem_polynomialAgreementSet _ _ _ _).mpr hi)
 ·rintro ⟨h0i,h1i⟩;rw[aZ];simp[h0i,h1i]
theorem kFS {linearCap1 linearCap2 quadCap cubicCap listCap:ℕ}
  (linearBound:kFO linearCap1 linearCap2)
  (quadraticBound:kFP quadCap) (cubicBound:kFR cubicCap)
  (aw:0xae9f7bcc000<=linearCap1) (aA:0x9184e72a000<=linearCap2)
  (aB:kFQ linearCap1 linearCap2 quadCap cubicCap+listCap<=2^64):
  ∃ mcaCap:ℕ,mcaCap+listCap<=2^64/\
   LineExactAgreementBound BinaryIRSProfile.domain (wY+1) A (mcaCap:ℝ):=
 ⟨_,aB,zkf aw (zka linearBound quadraticBound cubicBound ((by decide:0x9184e72a000<=0xae9f7bcc000).trans aw) aA)⟩
end ProximityPrize.SubmissionBinaryLower.uAYS
end UnitFactorAssemblyS36410
