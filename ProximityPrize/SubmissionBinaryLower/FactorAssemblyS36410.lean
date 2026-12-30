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
local notation "Poly" => Wa (Polynomial Fld)
lemma MuJ
  (Kc Kl:Idx→Fld) {q₀:ℕ} (B9X:q₀=1∨q₀=2)
  {F:Wa (Polynomial Fld)} (ADE:Irreducible F) (Bhf:F.natDegree=1)
  (hWF:AAE wY F≤10346146) (hDZ:∀ k j i,(((F.coeff k).coeff j).coeff i).natDegree≤468)
  (Ed5:ADM F≠0)
  (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
  (hP:∀ z∈S,(P z).natDegree≤wY)
  (A1m:∀ z∈S,ABm (ZG F z) (P z)=0)
  (AeP:∀ z∈S,A≤(Az z).card)
  (AV1:∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q₀*Kl i)
  (Ar4:∀ z∈S,ut3 Kc Kl (Az z)):
  (S.card:ℚ)≤(10000000000000:ℚ):=by
 classical
 have B6k:1≤wY:=by norm_num[wY]
 have CDI:¬ F∣ADM F:=by rw[Jmg wY B6k ADE.ne_zero];exact Ed5
 let dD:=(ADM F).natDegree
 have O1h:dD≤2:=by
  rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro k hk
  rw[uhv]
  have hk1:F.coeff k=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hk2:F.coeff (k-1)=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp only[hk1,hk2,FEe,Polynomial.derivative_zero,ite_self,add_zero]
 let DRF:Nd (Polynomial Fld):=Polynomial.resultant F (ADM F) 1 dD
 have IiM:DRF≠0:=by
  have CMj:F.IsPrimitive:=ADE.isPrimitive (by omega)
  let ι:Nd (Polynomial Fld)→+*FractionRing (Nd (Polynomial Fld)):=
   algebraMap (Nd (Polynomial Fld)) (FractionRing (Nd (Polynomial Fld)))
  have hι:Function.Injective ι:=
   IsFractionRing.injective (Nd (Polynomial Fld)) (FractionRing (Nd (Polynomial Fld)))
  have Ai0:Irreducible (F.map ι):=CMj.irreducible_iff_irreducible_map_fraction_map.mp ADE
  have GYb:¬ F.map ι∣(ADM F).map ι:=fun h=>
   CDI (CMj.dvd_of_fraction_map_dvd_fraction_map h)
  have BHW:IsCoprime (F.map ι) ((ADM F).map ι):=by
   refine EuclideanDomain.isCoprime_of_dvd (x:=F.map ι) (y:=(ADM F).map ι) (fun h=>Ai0.ne_zero h.1) ?_
   intro p hp _ hpF hpD
   rcases hpF with ⟨q,hq⟩
   rcases Ai0.isUnit_or_isUnit hq with hu | hqu
   ·exact hp hu
   ·rcases hqu with ⟨u,hu⟩
    have On:F.map ι∣p:=⟨(u⁻¹:_),by rw[hq,← hu,mul_assoc,Units.mul_inv,mul_one]⟩
    exact GYb (On.trans hpD)
  intro h0
  have FKV:Polynomial.resultant (F.map ι) ((ADM F).map ι)
    (F.map ι).natDegree ((ADM F).map ι).natDegree=0:=by
   rw[Polynomial.natDegree_map_eq_of_injective hι,Polynomial.natDegree_map_eq_of_injective hι,
    Polynomial.resultant_map_map,Bhf,show Polynomial.resultant F (ADM F) 1 dD=0 from h0,map_zero]
  exact Polynomial.resultant_ne_zero _ _ BHW FKV
 have Nz:DRF.natDegree≤36:=by
  have I77:AAE wY (ADM F)≤10346146:=by
   have h1:=Jsc wY B6k F Ed5;omega
  have GS1:∀ (Q:Wa (Polynomial Fld)),AAE wY Q≤10346146→∀ k,(Q.coeff k).natDegree≤12:=by
   intro Q hWQ k
   by_cases hk:Q.coeff k=0
   ·simp[hk]
   ·have h1:=u5x hWQ k
    have h2:=uu2 wY (Q.coeff k) hk
    have hle:=h2.trans h1
    have hw:wY=1048575:=rfl
    rw[hw] at hle;omega
  unfold DRF Polynomial.resultant
  rw[Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=>?_)
  dsimp only[Function.comp_apply]
  have hsmul:∀ (u:ℤˣ) (p:Nd (Polynomial Fld)),(u • p).natDegree≤p.natDegree:=fun u p=>by
   rw[Units.smul_def];rcases Int.units_eq_one_or u with rfl | rfl<;>simp
  refine (hsmul _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc
   ∑ i:Fin (1+dD),(Polynomial.sylvester F (ADM F) 1 dD (σ i) i).natDegree
    ≤∑ _i:Fin (1+dD),12:=by
     apply Finset.sum_le_sum;intro i _
     simp only[Polynomial.sylvester,Matrix.of_apply]
     refine Fin.addCases (fun r=>?_) (fun r=>?_) i
     ·simp only[Fin.addCases_left];split_ifs
      ·exact GS1 _ I77 _
      ·simp
     ·simp only[Fin.addCases_right];split_ifs
      ·exact GS1 F hWF _
      ·simp
   _=(1+dD)*12:=by simp
   _≤36:=by omega
 have O0:∀ j a,((DRF.coeff j).coeff a).natDegree≤1404:=fun j a=>
  (RtE F (ADM F) 1 dD 468 hDZ (RtD hDZ) j a).trans
   (by omega)
 have Asl:∀ z∈S,triEval DRF z (P z)=0:=by
  intro z hz
  have hFP:=A1m z hz
  have hDP:ABm (ZG (ADM F) z) (P z)=0:=by
   rw[SBq,Jmk,hFP,Polynomial.derivative_zero]
  exact uxP F (ADM F) 1 dD (le_of_eq Bhf) le_rfl (by omega) z (P z) hFP hDP
 have C9i:=un4 Kc Kl q₀ (by rcases B9X with rfl | rfl<;>omega)
  DRF 36 1404 IiM Nz O0 S P Az hP Asl AeP AV1 Ar4
 refine C9i.trans (max_le (by norm_num) ?_)
 rcases B9X with rfl | rfl<;>(unfold uhQ;norm_num[N,wY,A])
def HRg (linearCap1 K2:ℕ):Prop:=
 ∀ (Kc Kl:Idx→Fld) (q:ℕ),(q=1∨q=2)→∀ (F:Wa (Polynomial Fld)),
  Irreducible F→ADM F=0→F.natDegree=1→
  AAE wY F≤20692293→(q=2→AAE wY F≤10346146)→wYZ q F≤468→
  ∀ (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx),
   (∀ z∈S,(P z).natDegree≤wY)→(∀ z∈S,ABm (ZG F z) (P z)=0)→
   (∀ z∈S,A≤(Az z).card)→
   (∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)→
   (∀ z∈S,ut3 Kc Kl (Az z))→(S.card:ℚ)≤(if q=1 then linearCap1 else K2)
theorem Rtd {linearCap1 K2:ℕ}
  (linear:HRg linearCap1 K2) (L7:10000000000000≤K2)
  (Kc Kl:Idx→Fld) {F:Wa (Polynomial Fld)}
  (hD:ADM F=0) (Bhf:F.natDegree=2) (hf1:F.coeff 1=0)
  (hWF:AAE wY F≤20692293) (P7:wYZ 1 F≤468)
  (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
  (hP:∀ z∈S,(P z).natDegree≤wY)
  (A1m:∀ z∈S,ABm (ZG F z) (P z)=0)
  (AeP:∀ z∈S,A≤(Az z).card)
  (AV1:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i)
  (Ar4:∀ z∈S,ut3 Kc Kl (Az z)):
  (S.card:ℚ)≤((K2+1000000000000:ℕ):ℚ):=by
 classical
 have Lw:∀ g:Nd (Polynomial Fld),g.derivative=0→∀ j,j % 2=1→g.coeff j=0:=by
  intro g hg j hj
  have h0:=congrArg (fun p:Nd (Polynomial Fld)=>p.coeff (j-1)) hg
  rw[Polynomial.coeff_derivative,Polynomial.coeff_zero] at h0
  have hj1:j-1+1=j:=by omega
  have Py:(2:Polynomial (Polynomial Fld))=0:=CharTwo.two_eq_zero
  have BHC:((j-1:ℕ):Polynomial (Polynomial Fld))+1=1:=by
   have:((j-1:ℕ):Polynomial (Polynomial Fld))=0:=by
    rw[show j-1=2*((j-1)/2) by omega];push_cast;rw[Py,zero_mul]
   rw[this,zero_add]
  rw[hj1,BHC,mul_one] at h0;exact h0
 have IiR:∀ j,j % 2=1→(F.coeff 0).coeff j=0:=by
  apply Lw
  have h1:=congrArg (fun Q:Wa (Polynomial Fld)=>Q.coeff 1) hD
  rw[uhv,Polynomial.coeff_zero] at h1
  simp only[one_ne_zero,↓reduceIte,show (1:ℕ)-1=0 by rfl,hf1,FEe,zero_add] at h1
  exact h1
 have Foy:∀ j,j % 2=1→(F.coeff 2).coeff j=0:=by
  apply Lw
  have h3:=congrArg (fun Q:Wa (Polynomial Fld)=>Q.coeff 3) hD
  rw[uhv,Polynomial.coeff_zero] at h3
  have hf3:F.coeff 3=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp only[show (3:ℕ)≠0 by omega,↓reduceIte,show (3:ℕ)-1=2 by rfl,hf3,FEe,zero_add] at h3
  exact h3
 have GcB:∀ k j i,i % 2=1→(((F.coeff k).coeff j).coeff i)=0:=by
  intro k j i hi
  rcases (show k=0∨k=1∨k=2∨3≤k by omega) with rfl | rfl | rfl | hk3
  ·have h0:=congrArg (fun Q:Wa (Polynomial Fld)=>((Q.coeff 0).coeff j).coeff (i-1)) hD
   rw[uhv,Polynomial.coeff_zero,Polynomial.coeff_zero,Polynomial.coeff_zero] at h0
   simp only[↓reduceIte,add_zero,ATa,Polynomial.coeff_derivative] at h0
   have hi1:i-1+1=i:=by omega
   have h2P:(2:Polynomial Fld)=0:=CharTwo.two_eq_zero
   have BHC:((i-1:ℕ):Polynomial Fld)+1=1:=by
    have:((i-1:ℕ):Polynomial Fld)=0:=by
     rw[show i-1=2*((i-1)/2) by omega];push_cast;rw[h2P,zero_mul]
    rw[this,zero_add]
   rw[hi1,BHC,mul_one] at h0;exact h0
  ·rw[hf1];simp
  ·have h2d:=congrArg (fun Q:Wa (Polynomial Fld)=>((Q.coeff 2).coeff j).coeff (i-1)) hD
   rw[uhv] at h2d
   simp only[show (2:ℕ)≠0 by omega,↓reduceIte,show (2:ℕ)-1=1 by rfl,hf1,
    Polynomial.derivative_zero,add_zero,Polynomial.coeff_zero,ATa,
    Polynomial.coeff_derivative] at h2d
   have hi1:i-1+1=i:=by omega
   have h2P:(2:Polynomial Fld)=0:=CharTwo.two_eq_zero
   have BHC:((i-1:ℕ):Polynomial Fld)+1=1:=by
    have:((i-1:ℕ):Polynomial Fld)=0:=by
     rw[show i-1=2*((i-1)/2) by omega];push_cast;rw[h2P,zero_mul]
    rw[this,zero_add]
   rw[hi1,BHC,mul_one] at h2d;exact h2d
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=F) (by omega)];simp
 have GcC:∀ k j,j % 2=1→(F.coeff k).coeff j=0:=by
  intro k j hj
  rcases (show k=0∨k=1∨k=2∨3≤k by omega) with rfl | rfl | rfl | hk3
  ·exact IiR j hj
  ·rw[hf1];simp
  ·exact Foy j hj
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=F) (by omega)];simp
 have GS2:Function.Surjective (frobenius Fld 2):=
  Finite.surjective_of_injective (frobenius_inj Fld 2)
 let Cyl (a:Fld):Fld:=Classical.choose (GS2 a)
 have Fo5:∀ a:Fld,(Cyl a)^2=a:=fun a=>Classical.choose_spec (GS2 a)
 have Mp:Function.Injective Cyl:=fun a b hab=>by
  rw[← Fo5 a,← Fo5 b,hab]
 let sqrtP (p:Polynomial Fld):Polynomial Fld:=
  ∑ t∈Finset.range (p.natDegree+1),Polynomial.monomial t (Cyl (p.coeff t))
 have Mo:∀ p:Polynomial Fld,(sqrtP p)^2=p.comp (X^2):=by
  intro p
  dsimp only[sqrtP];rw[sum_pow_char 2]
  apply Polynomial.ext;intro m;rw[udi]
  by_cases hm:m % 2=0
  ·rw[show m=2*(m/2) by omega,utY]
   by_cases hlt:m/2<p.natDegree+1
   ·rw[Finset.sum_eq_single (m/2)]
    ·rw[sq,Polynomial.monomial_mul_monomial,← sq,Fo5,show m/2+m/2=2*(m/2) by omega,
      Polynomial.coeff_monomial_same]
    ·intro t _ UA;rw[sq,Polynomial.monomial_mul_monomial]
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
 let mkBiZ (g:Nd (Polynomial Fld)):Nd (Polynomial Fld):=
  ∑ j∈Finset.range (g.natDegree/2+1),Polynomial.monomial j
   (∑ i∈Finset.range ((g.coeff (2*j)).natDegree/2+1),
    Polynomial.monomial i (sqrtP ((g.coeff (2*j)).coeff (2*i))))
 have M5:∀ g:Nd (Polynomial Fld),
   (∀ j,j % 2=1→g.coeff j=0)→(∀ j i,i % 2=1→(g.coeff j).coeff i=0)→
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
       ·rw[sq,Polynomial.monomial_mul_monomial,← sq,Mo,show i/2+i/2=i by omega,
         show 2*(i/2)=i by omega,Polynomial.coeff_monomial_same]
       ·intro i' _ UA;rw[sq,Polynomial.monomial_mul_monomial]
        simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show i'+i'≠i by omega)]
       ·intro h;exact absurd (Finset.mem_range.mpr hi_le) h
      ·rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)];simp only[Polynomial.zero_comp]
       intro i' hi';rw[sq,Polynomial.monomial_mul_monomial]
       simp only[Polynomial.coeff_monomial,Finsupp.single_apply,
        if_neg (show i'+i'≠i by have:=Finset.mem_range.mp hi';omega)]
     ·rw[Finset.sum_eq_zero,hgX j i (by omega)];simp only[Polynomial.zero_comp]
      intro i' _;rw[sq,Polynomial.monomial_mul_monomial]
      simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show i'+i'≠i by omega)]
    ·intro j' _ UA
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
 let H:Wa (Polynomial Fld):=Polynomial.C (mkBiZ (F.coeff 0))+Polynomial.C (mkBiZ (F.coeff 2))*Polynomial.X
 let F2:Wa (Polynomial Fld):=
  F.map (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.compRingHom (X^2))))
 have L9:F2=H^2:=by
  have h2C:(2:Wa (Polynomial Fld))=0:=CharTwo.two_eq_zero
  have hsq:H^2=Polynomial.C ((mkBiZ (F.coeff 0))^2)+Polynomial.C ((mkBiZ (F.coeff 2))^2)*Polynomial.X^2:=by
   dsimp only[H];rw[map_pow,map_pow]
   linear_combination (Polynomial.C (mkBiZ (F.coeff 0))*Polynomial.C (mkBiZ (F.coeff 2))*Polynomial.X)*h2C
  rw[hsq,M5 (F.coeff 0) (GcC 0) (GcB 0),M5 (F.coeff 2) (GcC 2) (GcB 2)]
  apply Polynomial.ext;intro k
  rw[Polynomial.coeff_map,Polynomial.coe_mapRingHom]
  rcases (show k=0∨k=1∨k=2∨3≤k by omega) with rfl | rfl | rfl | hk3
  ·simp[Polynomial.coeff_C_mul_X_pow]
  ·simp[hf1,Polynomial.coeff_C_mul_X_pow]
  ·simp[Polynomial.coeff_C_mul_X_pow]
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Polynomial.map_zero,
    Polynomial.coeff_add,Polynomial.coeff_C,if_neg (by omega),zero_add,
    Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
 have Bp2:F≠0:=fun h0=>by rw[h0,Polynomial.natDegree_zero] at Bhf;omega
 have Nr:F2≠0:=by
  have hinj:Function.Injective (Polynomial.compRingHom (X^2:Polynomial Fld)):=
   fun p q h=>by
    have AQ2:(p-q).comp (X^2)=0:=by rw[sub_comp,sub_eq_zero];exact h
    exact sub_eq_zero.mp ((uhb (p-q)).mp AQ2)
  exact (Polynomial.map_ne_zero_iff (Polynomial.map_injective _ (Polynomial.map_injective _ hinj))).mpr Bp2
 have K8:H≠0:=fun h0=>Nr (by rw[L9,h0,zero_pow (by norm_num)])
 have HZ5:H.natDegree=1:=by
  have N5:F2.natDegree=2:=by
   have hinj:Function.Injective (Polynomial.compRingHom (X^2:Polynomial Fld)):=
    fun p q h=>sub_eq_zero.mp ((uhb (p-q)).mp (by rw[sub_comp,sub_eq_zero];exact h))
   rw[← Bhf]
   exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ (Polynomial.map_injective _ hinj)) F
  have h1:=Polynomial.natDegree_mul K8 K8
  rw[← sq,← L9,N5] at h1;omega
 have Q6:AAE wY H≤10346146:=by
  have Q4:AAE wY F2≤20692293:=by
   rw[ug4];intro k j i hnz
   have CZO:((F.coeff k).coeff j).coeff i≠0:=fun h=>hnz (by simp[F2,h])
   exact (ug4 wY _ F).mp hWF k j i CZO
  have hmul:=CCt wY K8 K8
  rw[← sq,← L9] at hmul
  omega
 have Q7:wYZ 2 H≤468:=Rfm L9 P7
 let SW:Finset Fld:=S.image Cyl
 let PW:Fld→Polynomial Fld:=fun w=>P (w^2)
 let Ls:Fld→Finset Idx:=fun w=>Az (w^2)
 have N1:SW.card=S.card:=Finset.card_image_of_injective S Mp
 have K5:∀ w∈SW,w^2∈S:=by
  intro w hw;rcases Finset.mem_image.mp hw with ⟨z,hz,rfl⟩;rwa [Fo5]
 have Nt:∀ w∈SW,ABm (ZG H w) (PW w)=0:=by
  intro w hw
  have P8:w^2∈S:=K5 w hw
  have MDv:ZG F2 w=ZG F (w^2):=by
   apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
   simp only[F2,ZG,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
    Polynomial.coe_evalRingHom,Polynomial.coe_compRingHom,Polynomial.eval_comp,
    Polynomial.eval_pow,Polynomial.eval_X]
  have FRx:(ABm (ZG H w) (PW w))^2=0:=by
   have h1:(ABm (ZG H w) (PW w))^2=ABm (ZG (H^2) w) (PW w):=by
    rw[sq,← upN,show ZG H w*ZG H w=ZG (H^2) w from by
     unfold ZG;rw[sq,Polynomial.map_mul]]
   rw[h1,← L9,MDv]
   exact A1m (w^2) P8
  exact sq_eq_zero_iff.mp FRx
 let CTm:=UniqueFactorizationMonoid.normalizedFactors H
 let CDG:=CTm.filter fun G=>G.natDegree=0
 let BVF:=CTm.filter fun G=>1≤G.natDegree
 have GSU:CTm=CDG+BVF:=by
  ext G;simp only[CDG,BVF,Multiset.count_add,Multiset.count_filter]
  by_cases h0:G.natDegree=0
  ·simp[h0]
  ·simp[h0,show 1≤G.natDegree by omega]
 obtain ⟨uH,huH⟩:=UniqueFactorizationMonoid.prod_normalizedFactors (a:=H) K8
 have LP:CDG.prod*BVF.prod*(uH:Wa (Polynomial Fld))=H:=by
  rw[← Multiset.prod_add,← GSU];exact huH
 have Fkf:CDG.prod.natDegree=0:=by
  have DIf:∀ m:Multiset (Wa (Polynomial Fld)),(∀ G∈m,G.natDegree=0)→m.prod.natDegree=0:=by
   intro m;induction m using Multiset.induction_on with
   | empty=>intro _;simp
   | cons a s ih=>
     intro h;rw[Multiset.prod_cons]
     exact Nat.eq_zero_of_le_zero (Polynomial.natDegree_mul_le.trans
      (by rw[h a (Multiset.mem_cons_self a s),ih (fun x hx=>h x (Multiset.mem_cons_of_mem hx))]))
  exact DIf CDG fun G hG=>(Multiset.mem_filter.mp hG).2
 let G0:Nd (Polynomial Fld):=CDG.prod.coeff 0
 have DD7:CDG.prod=Polynomial.C G0:=Polynomial.eq_C_of_natDegree_eq_zero Fkf
 have CqG:G0≠0:=fun h0=>K8 (by rw[← LP,DD7,h0,map_zero,zero_mul,zero_mul])
 have K7:BVF.prod≠0:=fun h0=>K8 (by rw[← LP,h0,mul_zero,zero_mul])
 have Lx:BVF.prod.natDegree=1:=by
  have hu0:(uH:Wa (Polynomial Fld)).natDegree=0:=Polynomial.natDegree_eq_zero_of_isUnit uH.isUnit
  have h1:(CDG.prod*BVF.prod*(uH:Wa (Polynomial Fld))).natDegree=BVF.prod.natDegree:=by
   rw[Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr CqG |>fun h=>DD7 ▸ h) K7) uH.ne_zero,
    Polynomial.natDegree_mul (DD7 ▸ Polynomial.C_ne_zero.mpr CqG) K7,Fkf,hu0,zero_add,add_zero]
  rw[LP,HZ5] at h1;exact h1.symm
 have MZ:BVF.card=1:=by
  have Pjk:1≤BVF.card:=by
   by_contra h0;have he:BVF=0:=Multiset.card_eq_zero.mp (by omega)
   rw[he,Multiset.prod_zero,Polynomial.natDegree_one] at Lx;omega
  have B6h:BVF.card≤BVF.prod.natDegree:=by
   have ACa:∀ m:Multiset (Wa (Polynomial Fld)),(∀ G∈m,Irreducible G∧1≤G.natDegree)→
     m.card≤m.prod.natDegree:=by
    intro m;induction m using Multiset.induction_on with
    | empty=>intro _;simp
    | cons a s ih=>
      intro h
      have ha:=h a (Multiset.mem_cons_self a s)
      have hs:∀ x∈s,Irreducible x∧1≤x.natDegree:=fun x hx=>h x (Multiset.mem_cons_of_mem hx)
      have Iui:s.prod≠0:=Multiset.prod_ne_zero (s:=s) fun h0=>(hs 0 h0).1.ne_zero rfl
      rw[Multiset.card_cons,Multiset.prod_cons,Polynomial.natDegree_mul ha.1.ne_zero Iui]
      have:=ih hs;omega
   exact ACa BVF fun G hG=>⟨UniqueFactorizationMonoid.irreducible_of_normalized_factor G
    (Multiset.mem_filter.mp hG).1,(Multiset.mem_filter.mp hG).2⟩
  omega
 obtain ⟨H1,hfacs1_eq⟩:=Multiset.card_eq_one.mp MZ
 have N8:H1∈BVF:=by rw[hfacs1_eq];exact Multiset.mem_singleton_self H1
 have K9:Irreducible H1:=UniqueFactorizationMonoid.irreducible_of_normalized_factor H1 (Multiset.mem_filter.mp N8).1
 have MM:H1.natDegree=1:=by simpa [hfacs1_eq] using Lx
 have L6:Polynomial.C G0*H1*(uH:Wa (Polynomial Fld))=H:=by
  simpa [DD7,hfacs1_eq] using LP
 let LI:=SW.filter fun w=>triEval G0 w (PW w)=0
 let L5:=SW.filter fun w=>ABm (ZG H1 w) (PW w)=0
 have Md:SW ⊆ LI ∪ L5:=by
  intro w hw
  have h0:=Nt w hw
  rw[← L6] at h0
  have EI4:∀ A B:Wa (Polynomial Fld),ZG (A*B) w=ZG A w*ZG B w:=
   fun A B=>by unfold ZG;exact Polynomial.map_mul _
  rw[EI4,EI4,upN,upN] at h0
  have DQX:ABm (ZG (uH:Wa (Polynomial Fld)) w) (PW w)≠0:=by
   rcases uH.isUnit with ⟨v,hv⟩;intro h0'
   have h1:=congrArg (fun q=>ABm (ZG q w) (PW w)) v.mul_inv
   rw[EI4,upN,hv,h0',zero_mul] at h1
   have:ABm (ZG (1:Wa (Polynomial Fld)) w) (PW w)=1:=by
    unfold ZG ABm;simp
   rw[this] at h1;exact one_ne_zero h1.symm
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right DQX) with hG | hH1v
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw,by simpa [ZG,ABm,triEval] using hG⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw,hH1v⟩)
 have Mr:AAE wY (Polynomial.C G0)≤10346146:=by
  have h1:=CCt wY (Polynomial.C_ne_zero.mpr CqG) (mul_ne_zero K9.ne_zero uH.ne_zero)
  rw[← mul_assoc,L6] at h1;omega
 have N6:G0.natDegree≤9:=by
  have h1:AiB wY G0≤10346146:=by simpa using u5x Mr 0
  have h2:=uu2 wY G0 CqG
  have hle:=h2.trans h1
  have hw:wY=1048575:=rfl
  rw[hw] at hle;omega
 have Lo:wYZ 2 (Polynomial.C G0)≤468:=by
  have h1:=EXu 2 (Polynomial.C_ne_zero.mpr CqG) (mul_ne_zero K9.ne_zero uH.ne_zero)
  rw[← mul_assoc,L6] at h1;omega
 have Q3:(LI.card:ℚ)≤(1000000000000:ℚ):=by
  have C9i:=un4 Kc Kl 2 (by omega) G0 9 468 CqG N6
   (fun j a=>by simpa only [Polynomial.coeff_C_zero] using unG Lo 0 j a) LI PW Ls
   (fun w hw=>hP (w^2) (K5 w (Finset.mem_filter.mp hw).1))
   (fun w hw=>(Finset.mem_filter.mp hw).2)
   (fun w hw=>AeP (w^2) (K5 w (Finset.mem_filter.mp hw).1))
   (fun w hw i hi=>(AV1 (w^2) (K5 w (Finset.mem_filter.mp hw).1) i).mp hi)
   (fun w hw=>Ar4 (w^2) (K5 w (Finset.mem_filter.mp hw).1))
  refine C9i.trans (max_le (by norm_num) ?_)
  unfold uhQ;norm_num[N,wY,A]
 have M8:AAE wY H1≤10346146:=by
  have h1:=CCt wY K9.ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr CqG) uH.ne_zero)
  have hEq:H1*(Polynomial.C G0*(uH:Wa (Polynomial Fld)))=H:=by rw[← L6];ring
  rw[hEq] at h1;omega
 have MN:wYZ 2 H1≤468:=by
  have h1:=EXu 2 K9.ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr CqG) uH.ne_zero)
  have hEq:H1*(Polynomial.C G0*(uH:Wa (Polynomial Fld)))=H:=by rw[← L6];ring
  rw[hEq] at h1;omega
 have Mc:(L5.card:ℚ)≤((K2:ℕ):ℚ):=by
  by_cases hDH1:ADM H1=0
  ·simpa using linear Kc Kl 2 (Or.inr rfl) H1 K9 hDH1 MM (by omega) (fun _=>M8) MN
    L5 PW Ls (fun w hw=>hP (w^2) (K5 w (Finset.mem_filter.mp hw).1))
    (fun w hw=>(Finset.mem_filter.mp hw).2)
    (fun w hw=>AeP (w^2) (K5 w (Finset.mem_filter.mp hw).1))
    (fun w hw i=>AV1 (w^2) (K5 w (Finset.mem_filter.mp hw).1) i)
    (fun w hw=>Ar4 (w^2) (K5 w (Finset.mem_filter.mp hw).1))
  ·have hcd:=MuJ Kc Kl (Or.inr rfl) K9 MM M8
    (fun k j i=>unG MN k j i) hDH1 L5 PW Ls
    (fun w hw=>hP (w^2) (K5 w (Finset.mem_filter.mp hw).1))
    (fun w hw=>(Finset.mem_filter.mp hw).2)
    (fun w hw=>AeP (w^2) (K5 w (Finset.mem_filter.mp hw).1))
    (fun w hw i hi=>(AV1 (w^2) (K5 w (Finset.mem_filter.mp hw).1) i).mp hi)
    (fun w hw=>Ar4 (w^2) (K5 w (Finset.mem_filter.mp hw).1))
   exact hcd.trans (by exact_mod_cast L7)
 have P6:S.card≤LI.card+L5.card:=by
  rw[← N1];exact (Finset.card_le_card Md).trans (Finset.card_union_le _ _)
 have Q8:(S.card:ℚ)≤(LI.card:ℚ)+(L5.card:ℚ):=by exact_mod_cast P6
 push_cast at Mc ⊢;linarith
theorem IDz {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  [UniqueFactorizationMonoid (Wa R)]
  {Q F:Wa R} (hD:ADM Q=0) (hF:Irreducible F)
  (hdiv:F∣Q) (hDF:ADM F≠0):F^2∣Q:=by
 obtain ⟨G,rfl⟩:=hdiv
 have hp:Prime F:=UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
 have hn:¬ F∣ADM F:=by
  rw[Jmg 1 (by decide) hF.ne_zero]
  exact hDF
 rw[urS] at hD
 have hd:F∣ADM F*G:=by
  refine ⟨ADM G,?_⟩
  calc
   ADM F*G=
     ADM F*G+(F*ADM G+F*ADM G):=by
    rw[CharTwo.add_self_eq_zero,add_zero]
   _=(ADM F*G+F*ADM G)+F*ADM G:=(add_assoc _ _ _).symm
   _=F*ADM G:=by rw[hD,zero_add]
 obtain ⟨H,rfl⟩:=(hp.dvd_or_dvd hd).resolve_left hn
 exact ⟨H,by rw[sq,mul_assoc]⟩
theorem SRs
  {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  [UniqueFactorizationMonoid (Wa R)]
  {Q F:Wa R} (hQ:Q≠0) (AOH:Q.natDegree≤3) (hD:ADM Q=0)
  (hF:Irreducible F) (hdiv:F∣Q) (AGG:1≤F.natDegree)
  (hDF:ADM F≠0):F.natDegree=1:=by
 obtain ⟨G,hG⟩:=IDz hD hF hdiv hDF
 have hg:G≠0:=fun h=>hQ (by rw[hG,h,mul_zero])
 have hmul:=natDegree_mul (pow_ne_zero 2 hF.ne_zero) hg
 rw[natDegree_pow,← hG] at hmul
 omega
def IZz (K3:ℕ):Prop:=
 ∀ (Kc Kl:Idx→Fld) (F:Poly),Irreducible F→ADM F=0→
  F.natDegree=2→F.coeff 1≠0→AAE wY F≤20692293→wYZ 1 F≤195→
  ∀ (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx),
   (∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧ut3 Kc Kl (Az z))→
   (∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i)→
   (∀ z∈S,ABm (ZG F z) (P z)=0)→S.card≤K3
def Ibe (K4:ℕ):Prop:=
 ∀ (Kc Kl:Idx→Fld) (F:Poly),Irreducible F→ADM F=0→
  F.natDegree=3→AAE wY F≤20692293→wYZ 1 F≤195→
  ∀ (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx),
   (∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧ut3 Kc Kl (Az z))→
   (∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i)→
   (∀ z∈S,ABm (ZG F z) (P z)=0)→S.card≤K4
noncomputable def EGU (linearCap1 K2 K3 K4:ℕ) (F:Poly):ℕ:=by
 classical
 exact if F.natDegree=1 then linearCap1
  else if F.natDegree=2 then
   if F.coeff 1=0 then K2+1000000000000 else K3
  else K4
def LD4 (linearCap1 K2 K3 K4:ℕ):Prop:=
 ∀ (Kc Kl:Idx→Fld) (Q F:Poly),Q≠0→ADM Q=0→
  Q.natDegree≤3→AAE wY Q≤20692293→wYZ 1 Q≤195→
  F∣Q→Irreducible F→1≤F.natDegree→
  ∀ (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx),
   (∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧ut3 Kc Kl (Az z))→
   (∀ z∈S,∀ i:Idx,i∈Az z↔
    (P z).eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i)→
   (∀ z∈S,ABm (ZG F z) (P z)=0)→
   S.card≤EGU linearCap1 K2 K3 K4 F
theorem R9x {linearCap1 K2 K3 K4:ℕ}
  (LL:HRg linearCap1 K2)
  (LR:IZz K3) (Lg:Ibe K4)
  (K6:10000000000000≤linearCap1) (L7:10000000000000≤K2):
  LD4 linearCap1 K2 K3 K4:=by
 intro Kc Kl Q F hQ hDQ IuB hQW hQZ hdiv ADE AGG S P Az hP AV1 onF
 obtain ⟨G,eq⟩:=hdiv
 have hr:G≠0:=fun hz=>hQ (by rw[eq,hz,mul_zero])
 have hs:=natDegree_mul ADE.ne_zero hr
 have hw:=CCt wY ADE.ne_zero hr
 have hz:=EXu 1 ADE.ne_zero hr
 rw[← eq] at hs hw hz
 have fw:AAE wY F≤20692293:=by omega
 have fz:wYZ 1 F≤468:=by omega
 have GWh:∀ z∈S,∀ i,i∈Az z↔
   (P z).eval (BinaryIRSProfile.domain i)=Kc i+z^1*Kl i:=by
  simpa only [pow_one] using AV1
 have AOH:=fun z h=>(hP z h).1
 have BSG:=fun z h=>(hP z h).2.1
 have Ar4:=fun z h=>(hP z h).2.2
 by_cases hD:ADM F=0
 ·rcases (show F.natDegree=1∨F.natDegree=2∨F.natDegree=3 by omega) with d | d | d
  ·have hl:=LL Kc Kl 1 (Or.inl rfl) F ADE hD d fw (by intro h;omega) fz
    S P Az AOH onF BSG GWh Ar4
   simp only[EGU,d,if_pos rfl] at ⊢ hl
   exact_mod_cast hl
  ·by_cases h1:F.coeff 1=0
   ·have hl:=Rtd LL L7 Kc Kl hD d h1 fw fz
     S P Az AOH onF BSG AV1 Ar4
    simp[EGU,d,h1]
    exact_mod_cast hl
   ·simpa [EGU,d,h1] using
     LR Kc Kl F ADE hD d h1 fw (by omega) S P Az hP AV1 onF
  ·simpa [EGU,d] using Lg Kc Kl F ADE hD d fw (by omega) S P Az hP AV1 onF
 ·have d:=SRs hQ IuB hDQ ADE ⟨G,eq⟩ AGG hD
  obtain ⟨H,hH⟩:=IDz hDQ ADE ⟨G,eq⟩ hD
  have hn:H≠0:=fun h=>hQ (by rw[hH,h,mul_zero])
  have hw':=CCt wY (pow_ne_zero 2 ADE.ne_zero) hn
  rw[← hH,sq,CCt wY ADE.ne_zero ADE.ne_zero] at hw'
  have hl:=MuJ Kc Kl (Or.inl rfl) ADE d (by omega)
   (unG fz) hD S P Az AOH onF BSG
   (fun z h i hi=>(GWh z h i).mp hi) Ar4
  simp[EGU,d]
  exact (show S.card≤10000000000000 by exact_mod_cast hl).trans K6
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
private theorem F9T {R:Type*} [CommRing R] (P:Polynomial R[X]) (a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=>simp only[map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]

/--Remove coefficients already ACC to Adi by the BmN order rows. -/
private noncomputable def L8 {K:Type*} [Field K] (n:ℕ) (p:Polynomial K[X]):Polynomial K[X]:=
 (Polynomial.divX^[n]) p
private theorem LC {K:Type*} [Field K] (n:ℕ) (p:Polynomial K[X]) (a:ℕ):
 (L8 n p).coeff a=p.coeff (a+n):=by
 unfold L8
 induction n generalizing p with
 | zero=>simp
 | succ n ih=>
  rw[Function.iterate_succ_apply,ih,Polynomial.coeff_divX,Nat.add_assoc]
private noncomputable def MT {K:Type*} [Field K] (n:ℕ):Polynomial K[X] →ₗ[K] Polynomial K[X] where
 toFun:=L8 n
 map_add':=by
  intro p q
  apply Polynomial.ext
  intro i
  simp only[LC,coeff_add]
 map_smul':=by
  intro k p
  apply Polynomial.ext
  intro i
  simp only[RingHom.id_apply,LC,Polynomial.coeff_smul]

private theorem P5 {K:Type*} [Field K] {n:ℕ} {p q:Polynomial K[X]}
    (zero:∀ j<n,p.coeff j=0) (div:q∣MT n p):q∣p:=by
 have back:p=L8 n p*Polynomial.X^n:=by
  apply Polynomial.ext
  intro i
  by_cases h:n≤ i
  ·obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le h
   rw[add_comm n,Polynomial.coeff_mul_X_pow,LC]
  ·rw[zero i (by omega),Polynomial.coeff_mul_X_pow',if_neg h]
 rw[back]
 exact dvd_mul_of_dvd_left div _

def DPT (T d H e s:ℕ):ℕ:=
 (∑ l:Fin s,(s-l.val))*(e*(T+1))+
 (∑ l:Fin s,(s-l.val)*(d-(e+1)*(s-l.val)+1))*H
theorem interpolate {K I:Type*} [Field K] [CharP K 2] [Fintype I] {w q W T d H:ℕ}
  (x:I→K) (y:I→K[X]) (hy:∀ i,(y i).natDegree≤q) (r:I→ℕ)
  (E:Finset I) (tail:I→Polynomial K[X]) (e s:I→ℕ)
  (nonzero:∀ i∈E,tail i≠0) (bounded:∀ i∈E,Buv (tail i) (e i) H)
  (span:w*d≤W) (AAq:q*d≤T)
  (m:ℕ) (RA:∀ i∈E,m+s i≤r i)
  (width:∀ i∈E,m+(e i+1)*s i≤d) (height:∀ i∈E,H*s i≤T-q*m)
  (MO:Fintype.card (EHD r q T)+(∑ i∈E,DPT (T-q*m) (d-m) H (e i) (s i))<
   Fintype.card (B41 w q W T d)):
  ∃ G:Nd (Polynomial K),G≠0∧G.natDegree≤d∧
   (∀ j i,((G.coeff j).coeff i).natDegree≤T)∧
   (∀ z (P:K[X]),P.natDegree≤w→(triEval G z P).natDegree≤W)∧
   ucT.Weighted.Vi G w≤W∧
   (∀ i,ucV.Asn G (x i) (y i) (r i))∧
   ∀ i∈E,∀ l<s i,(tail i)^(s i-l)∣
    (Polynomial.Bivariate.swap (ucV.AaO G (x i) (y i))).coeff l:=by
 classical
 let XP:=B41 w q W T d
 let AIv:=EHD r q T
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
 have bs (j:L):sh j≤T-q*m:=(Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans (height j.1 j.1.property)
 have completeD (j:L):D j+dh j+(m+b j)=d:=by
  have h:=bd j
  unfold D
  unfold dh at h ⊢
  rw[add_mul,one_mul]
  omega
 have completeH (j:L):ZH j+sh j=T-q*m:=Nat.sub_add_cancel (bs j)
 let AHX (i:I):(XP→K)→ₗ[K]Nd (Polynomial K):=
  (u9i.G2Z (x i) (y i)).comp (FlH w q W T d)
 let O:(XP→K)→ₗ[K](AIv→K):=
  {toFun:=fun v ⟨i,j,k,a⟩=>(((AHX i v).coeff j.val).coeff k.val).coeff a.val
   map_add':=fun u v=>by funext ⟨i,j,k,a⟩;simp[coeff_add]
   map_smul':=fun a v=>by funext ⟨i,j,k,l⟩;simp[Polynomial.coeff_smul]}
 let AQ5 (j:L):(XP→K)→ₗ[K]Polynomial K[X]:=
  ((Polynomial.lcoeff (Polynomial K[X]) j.2.val).restrictScalars K).comp
   ((LFt (x j.1) (y j.1)).comp (FlH w q W T d))
 let J (j:L):=(MT (m+b j)).comp (AQ5 j)
 let Q (j:L):=(tail j.1)^(b j)
 have AjB (j:L):Buv (Q j) (dh j) (sh j):=by
  simpa only [Q,dh,sh,Nat.mul_comm (e j.1.val),Nat.mul_comm H]
   using Ihz (bounded j.1 j.1.property) (b j)
 have jq (j:L) (v:XP→K):Buv (J j v) (D j+dh j) (ZH j+sh j):=by
  have box:Buv (AQ5 j v) d T:=LRo v (x j.1) (y j.1) (hy j.1) AAq j.2.val
  change Buv (L8 (m+b j) (AQ5 j v)) _ _
  constructor
  ·apply natDegree_le_iff_coeff_eq_zero.mpr
   intro i hi
   rw[LC]
   exact coeff_eq_zero_of_natDegree_lt (box.1.trans_lt (by have:=completeD j;omega))
  ·intro i
   rw[LC,completeH]
   --Dropping the first m+b coefficients also lowers the AAq degree.
   change (((Polynomial.Bivariate.swap (ucV.AaO (poly v) (x j.1) (y j.1))).coeff j.2.val).coeff
     (i+(m+b j))).natDegree≤T-q*m
   rw[F9T]
   exact (Jro v (x j.1) (y j.1) (hy j.1) AAq _ _).trans
     (Nat.sub_le_sub_left (Nat.mul_le_mul_left q (by omega)) T)
 have Dnu (j:L):
   (D j+dh j+1)*(ZH j+sh j+1)≤(D j+1)*(ZH j+1)+
    (b j*(e j.1.val*(T-q*m+1))+b j*(D j+1)*H):=by
  rw[←completeH j]
  dsimp only[dh,sh]
  exact le_of_eq (by ring)
 have all:=Finset.sum_le_sum (fun j (_:j∈Finset.univ)=>Dnu j)
 rw[Finset.sum_add_distrib] at all
 have CfB:(∑ j:L,(b j*(e j.1.val*(T-q*m+1))+b j*(D j+1)*H))=
   ∑ i∈E,DPT (T-q*m) (d-m) H (e i) (s i):=by
  rw[Fintype.sum_sigma,←Finset.sum_coe_sort E]
  apply Finset.sum_congr rfl
  intro i hi
  simp only[DPT,D,b,Finset.sum_mul,Finset.sum_add_distrib]
 rw[CfB] at all
 have sc:Fintype.card AIv+(∑ j:L,(D j+dh j+1)*(ZH j+sh j+1))<
   Fintype.card XP+(∑ j:L,(D j+1)*(ZH j+1)):=by
  have Pjh:Fintype.card AIv+(∑ i∈E,DPT (T-q*m) (d-m) H (e i) (s i))<Fintype.card XP:=MO
  omega
 obtain ⟨v,vne,Dgs,vjets⟩:=Jlw O J Q D ZH dh sh
  (fun j=>pow_ne_zero _ (nonzero _ j.1.property)) AjB jq sc
 have BLD:poly (0:XP→K)=0:=(FlH w q W T d).map_zero
 refine ⟨poly v,fun h=>vne (M2H w q W T d (h.trans BLD.symm)),IDA v,
  (GAO v span).1,?_,?_,?_,?_⟩
 ·intro z P hp
  exact Jrs (poly v) z P w W hp (GAO v span).2
 ·unfold ucT.Weighted.Vi
  apply Finset.sup_le
  intro j hj
  have UA:(poly v).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have hd:=(GAO v span).2 j ((poly v).coeff j).natDegree
   (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr UA)
  omega
 ·intro i
  apply Jp6 v _ _ (hy i) AAq
  intro j k l
  exact congrFun Dgs ⟨i,j,k,l⟩
 ·intro i hi l ls
  have ho:ucV.Asn (poly v) (x i) (y i) (r i):=by
   apply Jp6 v _ _ (hy i) AAq
   intro j k a
   exact congrFun Dgs ⟨i,j,k,a⟩
  apply P5 (n:=m+(s i-l))
  ·intro j hj
   rw[F9T]
   exact ho l j (by have:=RA i hi;omega)
  ·exact vjets (⟨⟨i,hi⟩,⟨l,ls⟩⟩:L)
theorem Bx1 {K I:Type*} [Field K] [Fintype I] [DecidableEq I]
  (x:I↪K) (y:I→K[X]) (G:Nd (Polynomial K)) (z:K) (P:K[X])
  (m Ov W:ℕ) (SP tailSites forcedSites:Finset I) (ACC:forcedSites⊆SP)
  (tails:I→Polynomial K[X]) (depth:I→ℕ)
  (BAu:∀ i∈SP,P.eval (x i)=(y i).eval z)
  (ord:∀ i,ucV.Asn G (x i) (y i)
   (m+(if i∈tailSites then depth i else 0)+(if i∈forcedSites then Ov else 0)))
  (Bkz:∀ i∈tailSites,∀ l<depth i,(tails i)^(depth i-l)∣
   (Polynomial.Bivariate.swap (ucV.AaO G (x i) (y i))).coeff l)
  (AUr:∀ i∈tailSites,i∉SP→
   ((tails i).map (evalRingHom z)).eval (P.eval (x i)-(y i).eval z)=0)
  (degree:(triEval G z P).natDegree≤W)
  (load:W<m*SP.card+(∑ i∈tailSites,depth i)+Ov*forcedSites.card):
  triEval G z P=0:=by
 classical
 by_contra ne
 let AEK (i:I):=(if i∈SP then m else 0)+(if i∈tailSites then depth i else 0)+
  (if i∈forcedSites then Ov else 0)
 have div (i:I) (_:i∈(Finset.univ:Finset I)):(X-C (x i))^(AEK i)∣triEval G z P:=by
  by_cases h:i∈SP
  ·have r:=ucV.G2V G (x i) z (y i) P _
    (ord i) (BAu i h) ne
   apply (le_rootMultiplicity_iff (p:=triEval G z P) ne).mp
   simpa only [AEK,ite_eq_left h] using r
  have hf:i∉forcedSites:=fun f=>h (ACC f)
  by_cases t:i∈tailSites
  ·rw[show AEK i=depth i by simp[AEK,h,hf,t]]
   exact M3k G (x i) z (y i) P (tails i) (depth i) (AUr i t h) (Bkz i t)
  ·simp only[AEK,ite_eq_right h,ite_eq_right hf,ite_eq_right t,zero_add,pow_zero,one_dvd]
 have Kw:=(ubY.utE Finset.univ x x.injective
  (triEval G z P) ne AEK div).trans degree
 have Avx:(∑ i:I,AEK i)=m*SP.card+(∑ i∈tailSites,depth i)+Ov*forcedSites.card:=by
  simp only[AEK,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
 exact (not_le_of_gt load) (Avx ▸ Kw)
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
The Frq Dn1 the number of factors. A quintic of multiplicity nine
AoU the AAq degree of AwS common factor by 166. For factors that
C6L,the resultant has degree at most 159 and height at most 5078.
-/
theorem SDp:
  (2097152:ℤ)*AWo 7 3 1 916<ArJ 1048575 20673239 3 1 916:=by
 unfold ArJ AWo
 rw[Bjv,B1J,EYN,IlD]
 decide+kernel
theorem SDo {K I:Type*} [Field K] [CharP K 2] [Fintype I]
  (n:Fintype.card I=2097152) (x:I ↪ K) (y:I→K[X])
  (hy:∀ i,(y i).natDegree≤1):
  ∃ Q:Wa (Polynomial K),Q≠0∧ADM Q=0∧Q.natDegree≤3∧
   AAE 1048575 Q≤20673239∧wYZ 1 Q≤916∧
   ∀ (z:K) (P:K[X]) (S:Finset I),P.natDegree≤1048575→A≤S.card→
    (∀ i∈S,P.eval (x i)=(y i).eval z)→ABm (ZG Q z) P=0:=by
 exact Mrj x y hy 1048575 20673239 7 3 A 916
  (by decide) (by decide) (by decide) (by decide) (by rw[n];exact SDp)
theorem Skl:
  (2097152:ℤ)*AWo 9 5 1 166<ArJ 1048575 26579879 5 1 166:=by
 unfold ArJ AWo
 rw[Bjv,B1J,EYN,IlD]
 decide+kernel
theorem Skk {K I:Type*} [Field K] [CharP K 2] [Fintype I]
  (n:Fintype.card I=2097152) (x:I ↪ K) (y:I→K[X])
  (hy:∀ i,(y i).natDegree≤1):
  ∃ Q:Wa (Polynomial K),Q≠0∧ADM Q=0∧Q.natDegree≤5∧
   AAE 1048575 Q≤26579879∧wYZ 1 Q≤166∧
   ∀ (z:K) (P:K[X]) (S:Finset I),P.natDegree≤1048575→A≤S.card→
    (∀ i∈S,P.eval (x i)=(y i).eval z)→ABm (ZG Q z) P=0:=by
 exact Mrj x y hy 1048575 26579879 9 5 A 166
  (by decide) (by decide) (by decide) (by decide) (by rw[n];exact Skl)
end ProximityPrize.SubmissionBinaryLower.BinaryHeadroom
namespace ProximityPrize.SubmissionBinaryLower.uAYS
open Polynomial ReedSolomon ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open up5 (A ut3)
open ubx (Tg ugF udz)
open ubi ubw ucq uzn uiw
open utP (AiB)
open udD (u5x uu2)
open uACw
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Poly" => Wa (Polynomial Fld)
/-A common irreducible factor belongs to a small invariant divisor of both
interpolants. In characteristic two a non-invariant factor occurs Fng. -/
private theorem P9 {Q G F:Poly}
  (hQ:Q≠0) (dQ:ADM Q=0) (sQ:Q.natDegree≤3) (wQ:AAE wY Q≤20673239)
  (hG:G≠0) (dG:ADM G=0) (zG:wYZ 1 G≤166)
  (irr:Irreducible F) (q:F∣Q) (g:F∣G):
  ∃ H:Poly,H≠0∧ADM H=0∧H.natDegree≤3∧AAE wY H≤20673239∧wYZ 1 H≤166∧F∣H:=by
 have common:∃ H:Poly,H≠0∧ADM H=0∧F∣H∧H∣Q∧H∣G:=by
  by_cases h:ADM F=0
  ·exact ⟨F,irr.ne_zero,h,dvd_refl F,q,g⟩
  ·exact ⟨F^2,pow_ne_zero _ irr.ne_zero,Jlb F,⟨F,sq F⟩,
    IDz dQ irr q h,IDz dG irr g h⟩
 obtain ⟨H,nH,dH,dvd,⟨J,j⟩,⟨L,l⟩⟩:=common
 have nJ:J≠0:=fun h=>hQ (by rw[j,h,mul_zero])
 have nL:L≠0:=fun h=>hG (by rw[l,h,mul_zero])
 rw[j,natDegree_mul nH nJ] at sQ
 rw[j,CCt wY nH nJ] at wQ
 rw[l,EXu 1 nH nL] at zG
 exact ⟨H,nH,dH,by omega,by omega,by omega,dvd⟩
/-Factors D1o from the second interpolant give a nonzero resultant. -/
private theorem Po (Kc Kl:Idx→Fld) {Q G F:Poly}
  (hQ:Q≠0) (sQ:Q.natDegree≤3) (wQ:AAE wY Q≤20673239) (zQ:wYZ 1 Q≤916)
  (hG:G≠0) (sG:G.natDegree≤5) (wG:AAE wY G≤26579879) (zG:wYZ 1 G≤166)
  (irr:Irreducible F) (hp:1≤F.natDegree) (q:F∣Q) (g:¬F∣G)
  (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
  (spec:∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧ut3 Kc Kl (Az z))
  (SP:∀ z∈S,∀ i:Idx,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i)
  (onF:∀ z∈S,ABm (ZG F z) (P z)=0)
  (Q1:∀ z∈S,ABm (ZG G z) (P z)=0):
  S.card≤8300000000000:=by
 obtain ⟨J,j⟩:=q
 have nJ:J≠0:=fun h=>hQ (by rw[j,h,mul_zero])
 rw[j,natDegree_mul irr.ne_zero nJ] at sQ
 rw[j,CCt wY irr.ne_zero nJ] at wQ
 rw[j,EXu 1 irr.ne_zero nJ] at zQ
 have wF:AAE wY F≤20673239:=by omega
 have zF:wYZ 1 F≤916:=by omega
 let R:=Polynomial.resultant F G F.natDegree 5
 have nR:R≠0:=by
  apply GAb F G F.natDegree 5
   (u7W irr hp) rfl hp sG hG
  exact fun h=>g (u3T.M6j irr hp h)
 have bR:R.natDegree≤159:=by
  have hw:wY=1048575:=rfl
  have h:=uu4 F G wY 20673239 26579879 F.natDegree 5
   wF wG (by rw[hw];omega)
  refine (ICn R wY (by decide)).trans
   ((Nat.div_le_div_right h).trans ?_)
  rw[hw]
  omega
 have zR:∀ j a,((R.coeff j).coeff a).natDegree≤5078:=by
  intro k a
  exact (G2B F G F.natDegree 5 916 166
   (unG zF) (unG zG) k a).trans (by omega)
 have CXG:∀ z∈S,triEval R z (P z)=0:=fun z hz=>
  uxP F G F.natDegree 5 le_rfl sG (by omega) z (P z) (onF z hz) (Q1 z hz)
 have C9i:=up5.un4 Kc Kl 1 le_rfl R 159 5078 nR bR zR S P Az
  (fun z hz=>(spec z hz).1) CXG (fun z hz=>(spec z hz).2.1)
  (fun z hz i hi=>by simpa only [pow_one] using (SP z hz i).mp hi)
  (fun z hz=>(spec z hz).2.2)
 have KX:(S.card:ℚ)≤(8300000000000:ℚ):=by
  refine C9i.trans (max_le (by norm_num) ?_)
  unfold up5.uhQ
  norm_num[N,wY,A]
 exact_mod_cast KX
private def DZF (linearCap1 K2 K3 K4 d:ℕ):ℕ:=
 if d=0 then 0
 else if d=1 then linearCap1
 else if d=2 then max (2*linearCap1) (max (K2+1000000000000) K3)
 else max (3*linearCap1) (max (linearCap1+max (K2+1000000000000) K3) K4)
def FGu (linearCap1 K2 K3 K4:ℕ):ℕ:=
 145883714208+DZF linearCap1 K2 K3 K4 3

/-The outer degree of the positive factors is HWz against the oY
   weight as the Y-degree of the remaining CXG. -/
private lemma Pn {R:Nd (Polynomial Fld)} {U:Poly}
  (hr:R≠0) (hu:U≠0) (e:Polyˣ)
  (bound:AAE wY (Polynomial.C R*U*(e:Poly))≤20673239):
  R.natDegree≤19∧(U.natDegree=3→R.natDegree≤16):=by
 rw[CCt wY (mul_ne_zero (Polynomial.C_ne_zero.mpr hr) hu) e.ne_zero,
    CCt wY (Polynomial.C_ne_zero.mpr hr) hu] at bound
 have r:R.natDegree*wY≤AAE wY (Polynomial.C R):=by
  refine (uu2 wY R hr).trans ?_
  simpa only [Polynomial.coeff_C_zero,zero_mul,Nat.sub_zero] using
   u5x (wY:=wY) (XB:=Polynomial.C R) le_rfl 0
 have u:=udD.uxR (wY:=wY) (XB:=U)
   le_rfl U.natDegree (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hu)
 --Keep the weight expressions opaque to Ibj.
 have total:R.natDegree*1048575+U.natDegree*1048574≤20673239:=by
  change R.natDegree*wY+U.natDegree*(wY-1)≤20673239
  omega
 omega

private lemma Pe (l₁ l₂ q c d:ℕ) (h:d≤3) (hl:12000000000000≤l₁):
  (if d=3 then 145883714208 else 174119169887)+DZF l₁ l₂ q c d≤FGu l₁ l₂ q c:=by
 interval_cases d<;>simp [FGu,DZF]<;>omega

private lemma PL (l₁ l₂ q c:ℕ) {a b:ℕ} (h:a+b≤3):
  DZF l₁ l₂ q c a+DZF l₁ l₂ q c b≤DZF l₁ l₂ q c (a+b):=by
 have ha:a≤3:=by omega
 have hb:b≤3:=by omega
 interval_cases a<;>interval_cases b<;>simp_all [DZF]<;>omega
private lemma PR (l₁ l₂ q c:ℕ) {F:Poly}
  (hp:1≤F.natDegree) (hd:F.natDegree≤3):
  max l₁ (EGU l₁ l₂ q c F)≤DZF l₁ l₂ q c F.natDegree:=by
 classical
 rcases (show F.natDegree=1∨F.natDegree=2∨F.natDegree=3 by omega) with h|h|h<;>
  simp[EGU,h,DZF]<;>(try split_ifs)<;>omega
private theorem Pq (l₁ l₂ q c:ℕ) (m:Multiset Poly) (f:Poly→Finset Fld)
  (hn:∀ x∈m,x≠0) (hp:∀ x∈m,1≤x.natDegree) (hd:m.prod.natDegree≤3)
  (hc:∀ x∈m,(f x).card≤max l₁ (EGU l₁ l₂ q c x)):
  (m.toFinset.biUnion f).card≤DZF l₁ l₂ q c m.prod.natDegree:=by
 classical
 induction m using Multiset.induction_on with
 | empty=>simp[DZF]
 | cons x l ih=>
  have hx:=hn x (Multiset.mem_cons_self _ _)
  have hl:=fun a ha=>hn a (Multiset.mem_cons_of_mem ha)
  have h0:l.prod≠0:=Multiset.prod_ne_zero (s:=l) fun h=>hl 0 h rfl
  rw[Multiset.prod_cons,natDegree_mul hx h0] at hd ⊢
  rw[Multiset.toFinset_cons,Finset.biUnion_insert]
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add ?_ ?_).trans (PL l₁ l₂ q c hd))
  ·exact (hc x (Multiset.mem_cons_self _ _)).trans
    (PR l₁ l₂ q c (hp x (Multiset.mem_cons_self _ _)) (by omega))
  ·exact ih hl (fun a ha=>hp a (Multiset.mem_cons_of_mem ha)) (by omega)
    (fun a ha=>hc a (Multiset.mem_cons_of_mem ha))
theorem SNt {linearCap1 K2 K3 K4:ℕ}
  (K6:12000000000000≤linearCap1)
  (count:LD4 linearCap1 K2 K3 K4):
  LineExactAgreementBound BinaryIRSProfile.domain (wY+1) A
   (FGu linearCap1 K2 K3 K4:ℝ):=by
 intro Kc Kl
 let agr (z:Fld) (Q:Polynomial Fld):Finset Idx:=
  polynomialAgreementSet BinaryIRSProfile.domain (fun i=>Kc i+z*Kl i) Q
 let pred (z:Fld):Prop:=
  ∃ P:Polynomial Fld,P.natDegree≤wY∧
   A≤(agr z P).card∧ut3 Kc Kl (agr z P)
 classical
 let S:Finset Fld:=Set.toFinset {z:Fld | pred z}
 have Lq:∀ z:Fld,z∈S↔pred z:=fun z=>by
  simp only[S,Set.mem_toFinset,Set.mem_ofPred_eq]
 have N9:(S.card:ℚ)≤((FGu linearCap1 K2 K3 K4:ℕ):ℚ):=by
  let P (z:Fld):Polynomial Fld:=
   if hz:z∈S then Classical.choose ((Lq z).mp hz) else 0
  let Az (z:Fld):Finset Idx:=agr z (P z)
  have DPy:∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧ut3 Kc Kl (Az z):=by
   intro z hz;simp only[P,Az,dite_eq_left hz]
   exact Classical.choose_spec ((Lq z).mp hz)
  have AV1:∀ z∈S,∀ i:Idx,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i:=
   fun z _ i=>by simp only[Az,agr,mem_polynomialAgreementSet]
  let W0:ℕ:=20673239
  obtain ⟨Q,hQ_ne,hQ_D,Fou,hQ_wdeg,hQ_wYZ,van⟩:=
   BinaryHeadroom.SDo BinaryIRSProfile.card_index
    BinaryIRSProfile.domain (Tg Kc Kl 1) (fun i=>ugF Kc Kl 1 i)
  change AAE wY Q≤W0 at hQ_wdeg
  obtain ⟨G,hG_ne,hG_D,hG_deg,hG_wdeg,hG_wYZ,HDe⟩:=
   BinaryHeadroom.Skk BinaryIRSProfile.card_index
    BinaryIRSProfile.domain (Tg Kc Kl 1) (fun i=>ugF Kc Kl 1 i)
  have N7:∀ z∈S,ABm (ZG G z) (P z)=0:=by
   intro z hz
   refine HDe z (P z) (Az z) (DPy z hz).1 (DPy z hz).2.1 ?_
   intro i hi;rw[udz,pow_one];exact (AV1 z hz i).mp hi
  have IiL:∀ z∈S,ABm (ZG Q z) (P z)=0:=by
   intro z hz
   refine van z (P z) (Az z) (DPy z hz).1 (DPy z hz).2.1 ?_
   intro i hi;rw[udz,pow_one];exact (AV1 z hz i).mp hi
  let CTm:=UniqueFactorizationMonoid.normalizedFactors Q
  let CDG:=CTm.filter fun F=>F.natDegree=0
  let BVF:=CTm.filter fun F=>1≤F.natDegree
  have GSU:CTm=CDG+BVF:=by
   ext F;simp only[CDG,BVF,Multiset.count_add,Multiset.count_filter]
   by_cases h0:F.natDegree=0
   ·simp[h0]
   ·simp[h0,show 1≤F.natDegree by omega]
  obtain ⟨uQ,huQ⟩:=UniqueFactorizationMonoid.prod_normalizedFactors (a:=Q) hQ_ne
  have Kj:CDG.prod*BVF.prod*(uQ:Wa (Polynomial Fld))=Q:=by
   rw[← Multiset.prod_add,← GSU];exact huQ
  have Fkf:CDG.prod.natDegree=0:=by
   have DIf:∀ m:Multiset (Wa (Polynomial Fld)),(∀ F∈m,F.natDegree=0)→m.prod.natDegree=0:=by
    intro m;induction m using Multiset.induction_on with
    | empty=>intro _;simp
    | cons a s ih=>
      intro h;rw[Multiset.prod_cons]
      exact Nat.eq_zero_of_le_zero (Polynomial.natDegree_mul_le.trans
       (by rw[h a (Multiset.mem_cons_self a s),ih (fun x hx=>h x (Multiset.mem_cons_of_mem hx))]))
   exact DIf CDG fun F hF=>(Multiset.mem_filter.mp hF).2
  let G0:Nd (Polynomial Fld):=CDG.prod.coeff 0
  have DD7:CDG.prod=Polynomial.C G0:=Polynomial.eq_C_of_natDegree_eq_zero Fkf
  have CqG:G0≠0:=fun h0=>hQ_ne (by rw[← Kj,DD7,h0,map_zero,zero_mul,zero_mul])
  have K7:BVF.prod≠0:=fun h0=>hQ_ne (by rw[← Kj,h0,mul_zero,zero_mul])
  obtain ⟨deg19,deg16⟩:=Pn CqG K7 uQ (by
   rw[← DD7,Kj];exact hQ_wdeg)
  have Lo:wYZ 1 (Polynomial.C G0)≤916:=by
   have h1:=EXu 1 (Polynomial.C_ne_zero.mpr CqG) (mul_ne_zero K7 uQ.ne_zero)
   rw[← mul_assoc,show Polynomial.C G0*BVF.prod*(uQ:Wa (Polynomial Fld))=Q by
    rw[← DD7,Kj]] at h1;omega
  let S0:=S.filter fun z=>triEval G0 z (P z)=0
  have residual (b:ℕ) (h:G0.natDegree≤b):
    (S0.card:ℚ)≤max (916:ℚ) (up5.uhQ 1 b 916):=by
   exact up5.un4 Kc Kl 1 le_rfl G0 b 916 CqG h
    (fun j a=>by simpa only [Polynomial.coeff_C_zero] using unG Lo 0 j a) S0 P Az
    (fun z hz=>(DPy z (Finset.mem_filter.mp hz).1).1)
    (fun z hz=>(Finset.mem_filter.mp hz).2)
    (fun z hz=>(DPy z (Finset.mem_filter.mp hz).1).2.1)
    (fun z hz i hi=>by simpa only [pow_one] using (AV1 z (Finset.mem_filter.mp hz).1 i).mp hi)
    (fun z hz=>(DPy z (Finset.mem_filter.mp hz).1).2.2)
  have hs0:S0.card≤(if BVF.prod.natDegree=3 then 145883714208 else 174119169887):=by
   split
   ·rename_i full
    have strict:(S0.card:ℚ)<145883714209:=by
     refine (residual 16 (deg16 full)).trans_lt (max_lt (by norm_num) ?_)
     unfold up5.uhQ;norm_num[N,wY,A]
    exact Nat.le_of_lt_succ (by exact_mod_cast strict)
   ·have strict:(S0.card:ℚ)<174119169888:=by
     refine (residual 19 deg19).trans_lt (max_lt (by norm_num) ?_)
     unfold up5.uhQ;norm_num[N,wY,A]
    exact Nat.le_of_lt_succ (by exact_mod_cast strict)
  let SF (F:Wa (Polynomial Fld)):Finset Fld:=S.filter fun z=>ABm (ZG F z) (P z)=0
  have N2:∀ z∈S,z∈S0∨∃ F∈BVF,z∈SF F:=by
   intro z hz
   have h0:=IiL z hz
   rw[← Kj] at h0
   have EI4:∀ A B:Wa (Polynomial Fld),ZG (A*B) z=ZG A z*ZG B z:=
    fun A B=>by unfold ZG;exact Polynomial.map_mul _
   rw[EI4,EI4,upN,upN,DD7] at h0
   have DQX:ABm (ZG (uQ:Wa (Polynomial Fld)) z) (P z)≠0:=by
    rcases uQ.isUnit with ⟨v,hv⟩;intro h0'
    have h1:=congrArg (fun q=>ABm (ZG q z) (P z)) v.mul_inv
    rw[EI4,upN,hv,h0',zero_mul] at h1
    have:ABm (ZG (1:Wa (Polynomial Fld)) z) (P z)=1:=by
     unfold ZG ABm;simp
    rw[this] at h1;exact one_ne_zero h1.symm
   rcases mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right DQX) with hG | hFprod
   ·left;exact Finset.mem_filter.mpr ⟨hz,by simpa [ZG,ABm,triEval] using hG⟩
   ·right
    have DIf:∀ m:Multiset (Wa (Polynomial Fld)),
      ABm (ZG m.prod z) (P z)=0→∃ F∈m,ABm (ZG F z) (P z)=0:=by
     intro m;induction m using Multiset.induction_on with
     | empty=>intro h;unfold ZG ABm at h;simp at h
     | cons a s ih=>
       intro h;rw[Multiset.prod_cons,EI4,upN] at h
       rcases mul_eq_zero.mp h with ha | hs
       ·exact ⟨a,Multiset.mem_cons_self a s,ha⟩
       ·obtain ⟨F,hF,hv⟩:=ih hs;exact ⟨F,Multiset.mem_cons_of_mem hF,hv⟩
    obtain ⟨F,hF,hv⟩:=DIf BVF hFprod
    exact ⟨F,hF,Finset.mem_filter.mpr ⟨hz,hv⟩⟩
  have hc:∀ F∈BVF,(SF F).card≤max linearCap1 (EGU linearCap1 K2 K3 K4 F):=by
   intro F hF
   have mem:=(Multiset.mem_filter.mp hF).1
   have irr:=UniqueFactorizationMonoid.irreducible_of_normalized_factor F mem
   have dvd:F∣Q:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors mem
   have pos:1≤F.natDegree:=(Multiset.mem_filter.mp hF).2
   have back:∀ z∈SF F,z∈S:=fun z hz=>(Finset.mem_filter.mp hz).1
   have onF:∀ z∈SF F,ABm (ZG F z) (P z)=0:=fun z hz=>(Finset.mem_filter.mp hz).2
   by_cases common:F∣G
   ·obtain ⟨H,nH,dH,sH,wH,zH,fH⟩:=P9 hQ_ne hQ_D Fou hQ_wdeg
     hG_ne hG_D hG_wYZ irr dvd common
    exact (count Kc Kl H F nH dH sH (wH.trans (by decide)) (zH.trans (by decide)) fH irr pos (SF F) P Az
     (fun z hz=>DPy z (back z hz)) (fun z hz=>AV1 z (back z hz)) onF).trans (le_max_right _ _)
   ·exact (Po Kc Kl hQ_ne Fou hQ_wdeg hQ_wYZ hG_ne hG_deg hG_wdeg hG_wYZ
     irr pos dvd common (SF F) P Az (fun z hz=>DPy z (back z hz))
     (fun z hz=>AV1 z (back z hz)) onF (fun z hz=>N7 z (back z hz))).trans
      ((by decide:8300000000000≤12000000000000).trans (K6.trans (le_max_left _ _)))
  have hn:∀ F∈BVF,F≠0:=fun F hf=>
   (UniqueFactorizationMonoid.irreducible_of_normalized_factor F (Multiset.mem_filter.mp hf).1).ne_zero
  have AOH:BVF.prod.natDegree≤3:=by
   have hmul:=congrArg Polynomial.natDegree Kj
   rw[Polynomial.natDegree_mul (mul_ne_zero (DD7 ▸ Polynomial.C_ne_zero.mpr CqG) K7) uQ.ne_zero,
     Polynomial.natDegree_mul (DD7 ▸ Polynomial.C_ne_zero.mpr CqG) K7] at hmul
   omega
  have AQ2:S ⊆ S0 ∪ BVF.toFinset.biUnion SF:=by
   intro z hz
   rcases N2 z hz with h|⟨F,hF,hzF⟩
   ·exact Finset.mem_union_left _ h
   ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F,Multiset.mem_toFinset.mpr hF,hzF⟩)
  have AeP:=(Finset.card_le_card AQ2).trans (Finset.card_union_le _ _)
  have AGG:=Pq linearCap1 K2 K3 K4 BVF SF hn
   (fun F hF=>(Multiset.mem_filter.mp hF).2) AOH hc
  have Abb:=Pe linearCap1 K2 K3 K4 _ AOH K6
  exact_mod_cast AeP.trans ((Nat.add_le_add hs0 AGG).trans Abb)
 have O2:S.card≤FGu linearCap1 K2 K3 K4:=by exact_mod_cast N9
 refine ⟨S,by exact_mod_cast O2,?_⟩
 intro z hz P Azg hA
 have MP:P.natDegree≤wY:=by
  by_cases hP0:P=0
  ·simp[hP0]
  ·have:=(Polynomial.natDegree_lt_iff_degree_lt hP0).mpr Azg;omega
 have Ln:¬ ut3 Kc Kl (agr z P):=by
  intro Ar4
  exact hz ((Lq z).mpr ⟨P,MP,hA,Ar4⟩)
 unfold ut3 ubx.ufs at Ln;push Not at Ln
 obtain ⟨lN,P₁,hP₀_deg,hP₁_deg,BSG⟩:=Ln
 have Mx:lN.degree<(wY+1:ℕ):=by
  by_cases h0:lN=0
  ·simp[h0]
  ·exact (Polynomial.natDegree_lt_iff_degree_lt h0).mp (by omega)
 have N0:P₁.degree<(wY+1:ℕ):=by
  by_cases h0:P₁=0
  ·simp[h0]
  ·exact (Polynomial.natDegree_lt_iff_degree_lt h0).mp (by omega)
 have EZr:P=lN+Polynomial.C z*P₁:=by
  let D:=P-(lN+Polynomial.C z*P₁)
  have Nn:D.natDegree≤wY:=by
   refine (Polynomial.natDegree_sub_le _ _).trans (max_le MP ?_)
   exact (Polynomial.natDegree_add_le _ _).trans (max_le hP₀_deg ((Polynomial.natDegree_C_mul_le _ _).trans hP₁_deg))
  have N4:D=0:=by
   by_contra Ed5
   let M9:=(agr z P).image BinaryIRSProfile.domain
   have AQ2:M9 ⊆ D.roots.toFinset:=by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i,hi,rfl⟩
    rw[Multiset.mem_toFinset,Polynomial.mem_roots Ed5,Polynomial.IsRoot.def]
    have Q0:P.eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i:=
     (mem_polynomialAgreementSet _ _ _ _).mp hi
    have ⟨h0i,h1i⟩:=BSG i hi
    simp[D,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Q0,h0i,h1i]
   have NL:A≤D.natDegree:=by
    calc
     A≤(agr z P).card:=hA
     _=M9.card:=(Finset.card_image_of_injective _ BinaryIRSProfile.domain.injective).symm
     _≤D.roots.toFinset.card:=Finset.card_le_card AQ2
     _≤D.roots.card:=Multiset.toFinset_card_le _
     _≤D.natDegree:=Polynomial.card_roots' D
   norm_num[A,wY] at NL Nn;omega
  exact sub_eq_zero.mp N4
 refine ⟨lN,P₁,Mx,N0,EZr,?_⟩
 ext i
 rw[mem_polynomialAgreementSet,mem_commonPolynomialAgreementSet]
 constructor
 ·intro hi;exact BSG i ((mem_polynomialAgreementSet _ _ _ _).mpr hi)
 ·rintro ⟨h0i,h1i⟩;rw[EZr];simp[h0i,h1i]
theorem Rho {linearCap1 K2 K3 K4 DEm:ℕ}
  (LL:HRg linearCap1 K2)
  (LR:IZz K3) (Lg:Ibe K4)
  (K6:12000000000000≤linearCap1) (L7:10000000000000≤K2)
  (C6V:FGu linearCap1 K2 K3 K4+DEm≤2^64):
  ∃ C6s:ℕ,C6s+DEm≤2^64∧
   LineExactAgreementBound BinaryIRSProfile.domain (wY+1) A (C6s:ℝ):=
 ⟨_,C6V,SNt K6 (R9x LL LR Lg ((by decide:10000000000000≤12000000000000).trans K6) L7)⟩
end ProximityPrize.SubmissionBinaryLower.uAYS
end UnitFactorAssemblyS36410
