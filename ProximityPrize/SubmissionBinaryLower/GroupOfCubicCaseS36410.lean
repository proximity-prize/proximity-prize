import ProximityPrize.SubmissionBinaryLower.CubicPolar67
import ProximityPrize.SubmissionBinaryLower.GroupOfCubicMiss45
import ProximityPrize.SubmissionBinaryLower.TotalDegreeColumns6407
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
namespace ProximityPrize.SubmissionBinaryLower
namespace uzn
open Polynomial ubl ubi ubw umb
open ucn ukp
open utP ucq u9M ukB
open uAQQ ukA udD
open ReedSolomon ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
lemma u7W {F:Wa (Polynomial Fld)}
  (ADE:Irreducible F) (AOH:1<=F.natDegree):
  Irreducible (AZy F):=by
 classical
 let alg:Polynomial Fld→+*RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have DPQ:Function.Injective alg:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have K6:Function.Injective (AZy (F:=Fld)):=
  Polynomial.map_injective _ (Polynomial.map_injective _ (Polynomial.map_injective _ DPQ))
 have K8:Prime F:=UniqueFactorizationMonoid.irreducible_iff_prime.mp ADE
 have EHw:∀ R:Wa (RatFunc Fld),
   ∃ (d:Polynomial Fld) (R':Wa (Polynomial Fld)),d≠0/\cC (alg d)*R=AZy R':=by
  intro R
  let coords:Finset (ℕ × ℕ × ℕ):=
   R.support.biUnion fun k=>(R.coeff k).support.biUnion fun j=>
    ((R.coeff k).coeff j).support.image fun i=>(k,j,i)
  have FKX:∀ c:ℕ × ℕ × ℕ,∃ (n d:Polynomial Fld),d≠0/\
    alg d*(((R.coeff c.1).coeff c.2.1).coeff c.2.2)=alg n:=fun c=>by
   obtain ⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial Fld)) (((R.coeff c.1).coeff c.2.1).coeff c.2.2)
   exact ⟨n,d,nonZeroDivisors.ne_zero d.2,by simpa [mul_comm] using hd⟩
  choose nC dC hdC_ne hndC using FKX
  let d:Polynomial Fld:=∏ c∈coords,dC c
  have GcG:d≠0:=Finset.prod_ne_zero_iff.mpr fun c _=>hdC_ne c
  have Drr:∀ k j i,∃ p:Polynomial Fld,alg d*(((R.coeff k).coeff j).coeff i)=alg p:=by
   intro k j i
   by_cases hnz:((R.coeff k).coeff j).coeff i=0
   .exact ⟨0,by simp[hnz]⟩
   .have AEr:(k,j,i)∈coords:=by
     simp only[coords,Finset.mem_biUnion,Finset.mem_image,Polynomial.mem_support_iff,Prod.mk.injEq]
     exact ⟨k,fun h=>hnz (by simp[h]),j,fun h=>hnz (by simp[h]),i,hnz,rfl,rfl,rfl⟩
    refine ⟨(∏ c∈coords.erase (k,j,i),dC c)*nC (k,j,i),?_⟩
    have D20:d=(∏ c∈coords.erase (k,j,i),dC c)*dC (k,j,i):=
     (Finset.mul_prod_erase coords dC AEr).symm.trans (mul_comm _ _)
    rw[D20,map_mul,map_mul,mul_assoc,hndC (k,j,i)]
  choose pC hpC using Drr
  let R':Wa (Polynomial Fld):=
   ∑ k∈R.support,Polynomial.monomial k (∑ j∈(R.coeff k).support,
    Polynomial.monomial j (∑ i∈((R.coeff k).coeff j).support,Polynomial.monomial i (pC k j i)))
  refine ⟨d,R',GcG,?_⟩
  apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
  have hL:(((cC (alg d)*R).coeff k).coeff j).coeff i=alg d*(((R.coeff k).coeff j).coeff i):=by
   unfold cC;simp[Polynomial.coeff_C_mul]
  rw[hL,hpC k j i]
  have hR:(((AZy R').coeff k).coeff j).coeff i=alg (((R'.coeff k).coeff j).coeff i):=by
   dsimp only[alg];simp[AZy,CLw]
  rw[hR];congr 1
  dsimp only[R'];rw[udi]
  by_cases hk:k∈R.support
  .rw[Finset.sum_eq_single k]
   .rw[Polynomial.coeff_monomial_same,udi]
    by_cases hj:j∈(R.coeff k).support
    .rw[Finset.sum_eq_single j]
     .rw[Polynomial.coeff_monomial_same,udi]
      by_cases hi:i∈((R.coeff k).coeff j).support
      .rw[Finset.sum_eq_single i]
       .rw[Polynomial.coeff_monomial_same]
       .intro i' _ UA;simp[Polynomial.coeff_monomial,UA]
       .intro h;exact absurd hi h
      .rw[Finset.sum_eq_zero]
       .apply DPQ;rw[<-hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hi),mul_zero]
       .intro i' hi';simp[Polynomial.coeff_monomial,show i'≠i from fun h=>hi (h ▸ hi')]
     .intro j' _ UA;simp[Polynomial.coeff_monomial,UA]
     .intro h;exact absurd hj h
    .rw[Finset.sum_eq_zero]
     .rw[Polynomial.coeff_zero];apply DPQ
      rw[<-hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hj),Polynomial.coeff_zero,mul_zero]
     .intro j' hj';simp[Polynomial.coeff_monomial,show j'≠j from fun h=>hj (h ▸ hj')]
   .intro k' _ UA;simp[Polynomial.coeff_monomial,UA]
   .intro h;exact absurd hk h
  .rw[Finset.sum_eq_zero]
   .rw[Polynomial.coeff_zero,Polynomial.coeff_zero];apply DPQ
    rw[<-hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hk),Polynomial.coeff_zero,Polynomial.coeff_zero,mul_zero]
   .intro k' hk';simp[Polynomial.coeff_monomial,show k'≠k from fun h=>hk (h ▸ hk')]
 refine ⟨?_,?_⟩
 .intro hu
  have h0:=Polynomial.natDegree_eq_zero_of_isUnit hu
  have h1:(AZy F).natDegree=F.natDegree:=
   Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ (Polynomial.map_injective _ DPQ)) F
  omega
 .intro a b hab
  obtain ⟨da,A,hda,hA⟩:=EHw a
  obtain ⟨db,B,hdb,hB⟩:=EHw b
  have K7:AZy (cC (da*db)*F)=AZy (A*B):=by
   rw[map_mul,map_mul,<-hA,<-hB,show AZy (cC (da*db))=cC (alg da)*cC (alg db) by
    dsimp only[alg];unfold AZy CLw cC;simp[map_mul,Polynomial.map_C]]
   rw[hab];ring
  have BCl:cC (da*db)*F=A*B:=K6 K7
  have K4:∀ (d1:Polynomial Fld) (X1 Y1:Wa (Polynomial Fld)) (y1:Wa (RatFunc Fld)),
    d1≠0->cC (alg d1)*y1=AZy Y1->cC (da*db)*F=X1*Y1->F∣X1 ->
    IsUnit y1:=by
   intro d1 X1 Y1 y1 hd1 hy1 heq ⟨U,hU⟩
   rw[hU] at heq
   have GWX:cC (da*db)=U*Y1:=mul_left_cancel₀ ADE.ne_zero (by
    calc
     F*cC (da*db)=cC (da*db)*F:=by ring
     _=F*U*Y1:=heq
     _=F*(U*Y1):=by ring)
   have K3:=congrArg AZy GWX
   rw[map_mul,<-hy1] at K3
   have BLB:AZy (cC (da*db))=cC (alg (da*db)):=by
    dsimp only[alg];unfold AZy CLw cC;simp[Polynomial.map_C]
   rw[BLB] at K3
   have L7:IsUnit (cC (alg (da*db)):Wa (RatFunc Fld)):=by
    have UA:alg (da*db)≠0:=fun h0=>mul_ne_zero hda hdb (DPQ (h0.trans (map_zero alg).symm))
    exact Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ UA)))
   rcases L7 with ⟨u,hu⟩
   refine isUnit_iff_exists_inv.mpr ⟨AZy U*cC (alg d1)*(u⁻¹:_),?_⟩
   calc
    y1*(AZy U*cC (alg d1)*(u⁻¹:_))
     =(AZy U*(cC (alg d1)*y1))*(u⁻¹:_):=by ring
    _=cC (alg (da*db))*(u⁻¹:_):=by rw[<-K3]
    _=(u:_)*(u⁻¹:_):=by rw[hu]
    _=1:=Units.mul_inv u
  have K5:F∣A*B:=⟨cC (da*db),by rw[<-BCl];ring⟩
  rcases K8.dvd_or_dvd K5 with hFA | hFB
  .right;exact K4 db A B b hdb hB BCl hFA
  .left;exact K4 da B A a hda hA (BCl.trans (by ring)) hFB
lemma SBq (F:Wa (Polynomial Fld)) (z:Fld):
  ZG (ADM F) z=ADM (ZG F z):=by
 apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
 have hev:∀ (Q:Wa (Polynomial Fld)) k' j' i',
   (((ZG Q z).coeff k').coeff j').coeff i'=((((Q.coeff k').coeff j').coeff i').eval z):=by
  intro Q k' j' i'
  unfold ZG
  simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom]
 rw[hev,uhv,uhv,Polynomial.coeff_add,Polynomial.coeff_add,
  Polynomial.coeff_add,Polynomial.coeff_add,ATa,ATa,
  Polynomial.coeff_derivative,Polynomial.coeff_derivative,Polynomial.eval_add]
 have h1:((((F.coeff k).coeff j).coeff (i+1))*(((i:ℕ):Polynomial Fld)+1)).eval z=
   (((ZG F z).coeff k).coeff j).coeff (i+1)*((i:Fld)+1):=by
  rw[Polynomial.eval_mul,hev]
  simp only[Polynomial.eval_add,Polynomial.eval_natCast,Polynomial.eval_one]
 refine congrArg₂ (·+·) h1 ?_
 cases k with
 | zero=>simp only[↓reduceIte,Polynomial.coeff_zero,Polynomial.eval_zero]
 | succ k'=>
   simp only[Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one,Polynomial.coeff_derivative]
   have hC1:((j:ℕ):Polynomial (Polynomial Fld))+1=Polynomial.C (((j:ℕ):Polynomial Fld)+1):=by
    simp only[map_add,map_natCast,map_one]
   have hC2:((j:ℕ):Polynomial Fld)+1=Polynomial.C ((j:Fld)+1):=by
    simp only[map_add,map_natCast,map_one]
   rw[hC1,hC2,Polynomial.coeff_mul_C,Polynomial.coeff_mul_C,Polynomial.eval_mul,hev]
   simp only[Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_natCast,Polynomial.eval_one]
lemma RtD {F:Wa (Polynomial Fld)} {D:ℕ}
  (hD:∀ k j i,(((F.coeff k).coeff j).coeff i).natDegree<=D) (k j i:ℕ):
  ((((ADM F).coeff k).coeff j).coeff i).natDegree<=D:=by
 rw[uhv,Polynomial.coeff_add,Polynomial.coeff_add,ATa,Polynomial.coeff_derivative]
 refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
 .exact Polynomial.natDegree_mul_le.trans (by
   have h1:(((i:ℕ):Polynomial Fld)+1).natDegree=0:=by
    rw[show ((i:ℕ):Polynomial Fld)+1=Polynomial.C ((i:Fld)+1) by simp]
    exact Polynomial.natDegree_C _
   rw[h1,add_zero];exact hD k j (i+1))
 .cases k with
  | zero=>simp
  | succ k'=>
    simp only[Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one,Polynomial.coeff_derivative]
    rw[show ((j:ℕ):Polynomial (Polynomial Fld))+1=Polynomial.C (((j:ℕ):Polynomial Fld)+1) by simp,
     Polynomial.coeff_mul_C]
    exact Polynomial.natDegree_mul_le.trans (by
     have h1:(((j:ℕ):Polynomial Fld)+1).natDegree=0:=by
      rw[show ((j:ℕ):Polynomial Fld)+1=Polynomial.C ((j:Fld)+1) by simp]
      exact Polynomial.natDegree_C _
     rw[h1,add_zero];exact hD k' (j+1) i)
lemma RtE (F G:Wa (Polynomial Fld)) (dF dG D:ℕ)
  (hF:∀ k j i,(((F.coeff k).coeff j).coeff i).natDegree<=D)
  (hG:∀ k j i,(((G.coeff k).coeff j).coeff i).natDegree<=D) (j i:ℕ):
  ((((Polynomial.resultant F G dF dG).coeff j).coeff i).natDegree)<=(dF+dG)*D:=by
 have hmul:∀ (A B:Nd (Polynomial Fld)) (DA DB:ℕ),
   (∀ j' i',((A.coeff j').coeff i').natDegree<=DA) ->
   (∀ j' i',((B.coeff j').coeff i').natDegree<=DB) ->
   ∀ j' i',(((A*B).coeff j').coeff i').natDegree<=DA+DB:=by
  intro A B DA DB hA hB j' i'
  rw[Polynomial.coeff_mul,udi]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun x _=>?_)
  dsimp only[Function.comp_apply]
  exact ur6 (hA x.1) (hB x.2) i'
 have BCl:∀ {ι:Type} (s:Finset ι) (f:ι->Nd (Polynomial Fld)),
   (∀ t∈s,∀ j' i',(((f t).coeff j').coeff i').natDegree<=D) ->
   ∀ j' i',((((∏ t∈s,f t).coeff j').coeff i').natDegree)<=s.card*D:=by
  classical
  intro ι s f hf
  induction s using Finset.induction_on with
  | empty=>
    intro j' i'
    simp only[Finset.prod_empty,Polynomial.coeff_one,Finset.card_empty,zero_mul]
    split_ifs
    .simp only[Polynomial.coeff_one];split_ifs
     .exact Nat.le_of_eq Polynomial.natDegree_one
     .exact Nat.le_of_eq Polynomial.natDegree_zero
    .simp only[Polynomial.coeff_zero,Polynomial.natDegree_zero,le_refl]
  | insert a s ha ih=>
    intro j' i'
    rw[Finset.prod_insert ha,Finset.card_insert_of_notMem ha,Nat.add_one_mul]
    have h1:=hmul (f a) (∏ t∈s,f t) D (s.card*D) (hf a (Finset.mem_insert_self a s))
     (ih fun t ht=>hf t (Finset.mem_insert_of_mem ht)) j' i'
    omega
 unfold Polynomial.resultant
 rw[Matrix.det_apply,udi,udi]
 refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=>?_)
 dsimp only[Function.comp_apply]
 have hsmul:∀ (u:ℤˣ) (p:Nd (Polynomial Fld)),
   (((u • p).coeff j).coeff i).natDegree<=((p.coeff j).coeff i).natDegree:=fun u p=>by
  rw[Units.smul_def]
  rcases Int.units_eq_one_or u with rfl | rfl
  .simp only[Units.val_one,one_zsmul,le_refl]
  .simp only[Units.val_neg,Units.val_one,neg_zsmul,one_zsmul,Polynomial.coeff_neg,Polynomial.natDegree_neg,le_refl]
 refine (hsmul _ _).trans ?_
 refine (BCl Finset.univ (fun t=>Polynomial.sylvester F G dF dG (σ t) t) (fun t _ j' i'=>?_) j i).trans
  (by simp only[Finset.card_univ,Fintype.card_fin,le_refl])
 simp only[Polynomial.sylvester,Matrix.of_apply]
 refine Fin.addCases (fun r=>?_) (fun r=>?_) t
 .simp only[Fin.addCases_left];split_ifs
  .exact hG _ j' i'
  .simp only[Polynomial.coeff_zero,Polynomial.natDegree_zero,Nat.zero_le]
 .simp only[Fin.addCases_right];split_ifs
  .exact hF _ j' i'
  .simp only[Polynomial.coeff_zero,Polynomial.natDegree_zero,Nat.zero_le]
end uzn
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.up5
open Polynomial ReedSolomon PolynomialDifferential
open ubl
open ubi ubw ukA BCHKSSubstitutionVanish
open uBQ1 ubt ukp ucn
open ukB ucq utP
open udD (u3t uxR
 uu2)
section
open ubx (Tg ugF udz)
open uiw
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Nd (Polynomial Fld)
abbrev A:ℕ:=1476660
abbrev ut3:=ubx.ufs
def uhQ (q B H:ℕ):ℚ:=
 let BY1:ℚ:=((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)
 let WV:ℚ:=1+(2*(wY:ℚ)-1)*(2*(B:ℚ)-1)+2*((B-(2*wY+1):ℕ):ℚ)
 (2*(B:ℚ)-1)*(H:ℚ)+BY1*((q:ℚ)*(B:ℚ)+(H:ℚ)*WV)+
  (q:ℚ)*((N-wY-1:ℕ):ℚ)*(B:ℚ)
lemma G3W (q B H:ℕ):
  ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY+1)<=
   max (H:ℚ) (uhQ q B H):=by
 rcases Nat.eq_zero_or_pos B with rfl | hB
 .rw[ordinaryUnifiedPowerFactorAtOrHeight_zero]
  exact le_max_left _ _
 .rw[ordinaryUnifiedPowerFactorAtOrHeight_of_pos N wY q B H A (wY+1) hB]
  rw[ordinaryUnifiedPowerFactorAt_succ_eq N wY q B H A (by norm_num[wY,A]) (by norm_num[N,A])]
  have heq:ordinaryUnifiedPowerFactorRaw (((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) N wY q B H=
    uhQ q B H:=by
   unfold ordinaryUnifiedPowerFactorRaw uhQ ordinaryPsi
   have AQ2:B-2*wY-1=B-(2*wY+1):=by omega
   have hB1:1<=2*B:=by omega
   have hw1:1<=2*wY:=by norm_num[wY]
   rw[AQ2]
   push_cast
   rw[Nat.cast_sub hB1,Nat.cast_sub hw1]
   push_cast
   ring
  rw[heq]
  exact le_max_right _ _
theorem un4
  (Kc Kl:Idx->Fld) (q:ℕ) (hq:1<=q)
  (R:Tri) (B H:ℕ) (hR:R≠0) (hB:R.natDegree<=B)
  (hH:∀ j a,((R.coeff j).coeff a).natDegree<=H)
  (Vs:Finset Fld) (P:Fld->Fld[X]) (Az:Fld->Finset Idx)
  (hP:∀ z∈Vs,(P z).natDegree<=wY)
  (Asl:∀ z∈Vs,triEval R z (P z)=0)
  (AeP:∀ z∈Vs,A<=(Az z).card)
  (AV1:∀ z∈Vs,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i)
  (Ar4:∀ z∈Vs,ut3 Kc Kl (Az z)):
  (Vs.card:ℚ)<=max (H:ℚ) (uhQ q B H):=by
 let dom:Fin BinaryIRSProfile.domainSize ↪ Fld:=BinaryIRSProfile.domain
 let Eum:Fin BinaryIRSProfile.domainSize->Fld:=Kc
 let Eun:Fin BinaryIRSProfile.domainSize->Fld:=Kl
 let values:Fin (q+1)->Fin BinaryIRSProfile.domainSize->Fld:=
  fun t=>if t.val=0 then Eum else if t.val=q then Eun else 0
 have Et5:∀ z:Fld,powerBatchedWord (ℓ:=q) values z=fun i=>Eum i+z^q*Eun i:=by
  intro z
  funext i
  unfold powerBatchedWord
  rw[Fin.sum_univ_succ]
  simp only[values,Fin.val_zero,↓reduceIte,pow_zero,one_mul,Fin.val_succ,Nat.succ_ne_zero]
  congr 1
  let last:Fin q:=⟨q-1,by omega⟩
  rw[Finset.sum_eq_single last]
  .have AeF:last.val+1=q:=by dsimp[last];omega
   simp[AeF]
  .intro b _ hb
   have UA:b.val+1≠q:=by
    intro h;apply hb;exact Fin.ext (by dsimp[last];omega)
   simp[UA]
  .intro h;exact absurd (Finset.mem_univ last) h
 have FRi:ulR R≠0:=Jia hR
 have AOH:(ulR R).degreeOf (some 0)<=B:=
  (Jlj R).trans hB
 have hht:MvPolynomial.CoeffNatDegreeLE (ulR R) H:=
  Jjo R hH
 obtain ⟨ex,hexcard,Dof⟩:=ReedSolomon.exists_baseExceptional_ordinaryPowerEquation
  (n:=BinaryIRSProfile.domainSize) (ℓ:=q) dom values
  (ulR R) wY H B (wY+1) A
  FRi (by norm_num[wY]) (by norm_num[wY]) (by norm_num[wY,A]) hht AOH
 have AQ2:Vs ⊆ ex:=by
  intro z hz
  by_contra hzex
  have Azg:(P z).degree<(wY+1:ℕ):=by
   by_cases h0:P z=0
   .simp[h0]
   .exact (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm=>
     Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP z hz) (by omega))
  have CRv:differentialSpecialization (challengeSpecialization (ulR R) z) (P z)=0:=by
   rw[Jk1]
   exact Asl z hz
  have BSG:A<=(polynomialAgreementSet dom
    (powerBatchedWord (ℓ:=q) values z) (P z)).card:=by
   refine (AeP z hz).trans (Finset.card_le_card ?_)
   intro i hi
   exact (ReedSolomon.mem_polynomialAgreementSet dom
    (powerBatchedWord (ℓ:=q) values z) (P z) i).mpr (by rw[Et5];exact AV1 z hz i hi)
  obtain ⟨Pvec,hPvec_deg,_,hPvec_ag⟩:=Dof z hzex (P z) Azg CRv BSG
  apply Ar4 z hz
  refine ⟨Pvec 0,Pvec ⟨q,by omega⟩,?_,?_,?_⟩
  .exact uzz.u4u (hPvec_deg 0) le_rfl
  .exact uzz.u4u (hPvec_deg ⟨q,by omega⟩) le_rfl
  .intro i hi
   have AEr:(i:Fin BinaryIRSProfile.domainSize)∈polynomialAgreementSet dom
     (powerBatchedWord (ℓ:=q) values z) (P z):=
    (ReedSolomon.mem_polynomialAgreementSet dom
     (powerBatchedWord (ℓ:=q) values z) (P z) i).mpr (by rw[Et5];exact AV1 z hz i hi)
   have GWa:∀ h,dom.trans ⟨RingHom.id Fld,h⟩=dom:=fun _=>by ext j;rfl
   have GWp:(fun t j=>(RingHom.id Fld) (values t j))=values:=rfl
   rw[GWa,GWp] at hPvec_ag
   rw[hPvec_ag] at AEr
   have C7S:=(ReedSolomon.mem_commonCurveAgreementSet dom values Pvec i).mp AEr
   have h0:=C7S 0
   have hq':=C7S ⟨q,by omega⟩
   simp only[values,Fin.val_zero,↓reduceIte,show q≠0 by omega] at h0 hq'
   exact ⟨h0,hq'⟩
 have hle:(Vs.card:ℚ)<=(ex.card:ℚ):=by exact_mod_cast Finset.card_le_card AQ2
 have GU5:(ex.card:ℚ)<=ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY+1):=by
  simpa only [show BinaryIRSProfile.domainSize=N from rfl] using hexcard
 exact hle.trans (GU5.trans (G3W q B H))
abbrev EXn:ℕ:=49_999_000_000_000_000
structure Bju where
 m:ℕ
 s:ℕ
 Aap:ℕ
 height:ℕ
 weight:ℕ
 Ayv:ℕ
def Bju.BQo (t:Bju):ℕ:=2*t.m-t.Aap%2
def Bju.mu (t:Bju) (k:ℕ):ℕ:=
 t.m-(t.Aap%2+t.Aap*(4*min k t.m-3))/2
def Bju.degree (t:Bju) (upper:ℕ):ℕ:=
 (3*t.weight+t.s*(upper-3*(wY-1)))/wY
def Bju.resultantHeight (t:Bju):ℕ:=3*t.height+t.s*198
def Bju.orderCost (t:Bju) (k:ℕ):ℕ:=
 t.height*(fmR (t.mu k) t.s-fmR (t.mu k-k) (t.s-3))
def Bju.base (t:Bju) (lower:ℕ):ℤ:=
 (fmE wY t.weight t.s:ℤ)*(t.height+1-(t.weight/(wY-1):ℕ)) -
 (fmE wY (t.weight-lower) (t.s-3):ℤ)*(t.height+1) -
 N*((fmR t.m t.s:ℤ)+fmR t.m (t.s-3)*((198+(t.s-3)+2*t.m:ℕ):ℤ))
def Bju.valid (upper:ℕ) (t:Bju):Bool:=
 decide (0<t.m/\3<=t.s/\198+t.s+2*t.m+t.weight/(wY-1)<=t.height/\
  t.weight+t.Aap*(2*upper-3*(wY-1))<t.BQo*A/\
  max (t.resultantHeight:ℚ) (uhQ 1 (t.degree upper) t.resultantHeight)<=EXn)
structure Interval where
 lower:ℕ
 upper:ℕ
 B43:ℤ
 ALi:List Bju
def Interval.cutoff (c:Interval):ℕ:=
 c.ALi.foldr (fun t n=>max t.m n) 0
def Interval.orderCost (c:Interval) (k:ℕ):ℤ:=
 (c.ALi.map (fun t=>(t.Ayv:ℤ)*t.orderCost k)).sum
def Interval.base (c:Interval):ℤ:=
 (c.ALi.map (fun t=>(t.Ayv:ℤ)*t.base c.lower)).sum
def Interval.valid (c:Interval):Prop:=
 c.ALi.all (Bju.valid c.upper)=true/\
 (List.range (c.cutoff+1)).all (fun k=>decide (c.orderCost k<=c.B43))=true/\
 (N:ℤ)*c.B43<c.base
instance (c:Interval):Decidable c.valid:=by
 unfold Interval.valid
 infer_instance
theorem Oi7 {c:Interval} {t:Bju} (ht:t∈c.ALi):t.m<=c.cutoff:=by
 unfold Interval.cutoff
 revert ht
 induction c.ALi with
 | nil=>simp
 | cons t' ts ih=>
  simp only[List.mem_cons,List.foldr_cons]
  rintro (rfl | hh)
  .exact le_max_left _ _
  .exact (ih hh).trans (le_max_right _ _)
theorem RpF (c:Interval) (k:ℕ):
  c.orderCost (min k c.cutoff)=c.orderCost k:=by
 unfold Interval.orderCost
 congr 1
 apply List.map_congr_left
 intro t ht
 have hl:=Oi7 ht
 have hv:t.mu (min k c.cutoff)=t.mu k:=by
  unfold Bju.mu
  rw[min_assoc,Nat.min_eq_right hl]
 have hm:t.mu k<=t.m:=Nat.sub_le _ _
 simp only[Bju.orderCost,hv,show t.mu k-min k c.cutoff=t.mu k-k by omega]
theorem S0e {ι:Type*} [Fintype ι] (ALi:List Bju) (k:ι->ℕ):
  (∑ i,(ALi.map (fun t=>(t.Ayv:ℤ)*t.orderCost (k i))).sum)=
  (ALi.map (fun t=>(t.Ayv:ℤ)*↑(∑ i,t.orderCost (k i)))).sum:=by
 induction ALi with
 | nil=>simp
 | cons t ts ih=>
  simp only[List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih,Nat.cast_sum,Finset.mul_sum]
theorem Mx0 {ι:Type*} [Fintype ι] (c:Interval) (hc:c.valid) (k:ι->ℕ)
  (hN:Fintype.card ι=N):
  ∃ t∈c.ALi,(↑(∑ i,t.orderCost (k i)):ℤ)<t.base c.lower:=by
 classical
 by_contra! hnone
 have per (i:ι) (_:i∈Finset.univ):c.orderCost (k i)<=c.B43:=by
  rw[<-RpF c (k i)]
  exact of_decide_eq_true (List.all_eq_true.mp hc.2.1 _ (List.mem_range.mpr (by omega)))
 have Eae:=Finset.sum_le_sum per
 rw[Finset.sum_const,Finset.card_univ,hN,nsmul_eq_mul] at Eae
 have Bmh:c.base<=∑ i:ι,c.orderCost (k i):=by
  unfold Interval.base Interval.orderCost
  rw[S0e]
  generalize c.ALi=ts at*
  induction ts with
  | nil=>simp
  | cons t ts ih=>
   simp only[List.map_cons,List.sum_cons]
   exact add_le_add (mul_le_mul_of_nonneg_left (hnone t (by simp)) (by positivity))
    (ih fun v hv=>hnone v (by simp[hv]))
 exact (not_lt_of_ge (Bmh.trans Eae)) hc.2.2
def LWG:Interval:=⟨3145722,3280001,7442531339316853818,[⟨12,3,0,16141317,35439839,886293686⟩,⟨25,5,1,8255254,68942059,113706314⟩]⟩
theorem OhU:LWG.valid:=by decide+kernel
def LWH:Interval:=⟨3280002,3414280,7382915969924979904,[⟨12,3,0,15982288,35439839,886293686⟩,⟨25,5,1,8255254,68673501,113706314⟩]⟩
theorem OhV:LWH.valid:=by decide+kernel
def LWI:Interval:=⟨3414281,3550723,7315480839417232304,[⟨12,3,0,15982288,35439839,886143162⟩,⟨24,5,1,8605624,65447295,113856838⟩]⟩
theorem OhW:LWI.valid:=by decide+kernel
def LWJ:Interval:=⟨3550724,3687166,7315480839417232304,[⟨12,3,0,15982288,35439839,886143162⟩,⟨24,5,1,8605624,65174409,113856838⟩]⟩
theorem OhX:LWJ.valid:=by decide+kernel
def LWK:Interval:=⟨3687167,3826644,7256503112866820568,[⟨12,3,0,15826361,35439839,887661352⟩,⟨24,5,1,8651522,64895453,112338648⟩]⟩
theorem OhY:LWK.valid:=by decide+kernel
def LWL:Interval:=⟨3826645,3966122,7256503112866820568,[⟨12,3,0,15826361,35439839,887661352⟩,⟨24,5,1,8651522,64616497,112338648⟩]⟩
theorem OhZ:LWL.valid:=by decide+kernel
def LWM:Interval:=⟨3966123,4107715,7322377940619585705,[⟨12,3,0,15673447,35439839,888387463⟩,⟨26,5,1,7932297,70239951,111612537⟩]⟩
theorem Oha:LWM.valid:=by decide+kernel
def LWN:Interval:=⟨4107716,4249307,7322377940619585705,[⟨12,3,0,15673447,35439839,888387463⟩,⟨26,5,1,7932297,69956767,111612537⟩]⟩
theorem Ohb:LWN.valid:=by decide+kernel
def LWO:Interval:=⟨4249308,4388503,7316474404991495970,[⟨12,3,0,15673447,35439839,889338942⟩,⟨26,5,1,7932297,69678375,110661058⟩]⟩
theorem Ohc:LWO.valid:=by decide+kernel
def LWP:Interval:=⟨4388504,4527698,7260050739596438028,[⟨12,3,0,15523460,35439839,889338942⟩,⟨26,5,1,7932297,69399985,110661058⟩]⟩
theorem Ohd:LWP.valid:=by decide+kernel
def LQA:Interval:=⟨4527699,4663612,7251094867538056806,[⟨12,3,0,15523460,35439839,890767759⟩,⟨26,5,1,7932297,69128157,109232241⟩]⟩
theorem OcJ:LQA.valid:=by decide+kernel
def LQB:Interval:=⟨4663613,4799526,7202541570718732833,[⟨12,3,0,15376317,35439839,890767759⟩,⟨26,5,1,7971278,68856329,109232241⟩]⟩
theorem OcK:LQB.valid:=by decide+kernel
def LQC:Interval:=⟨4799527,4935338,7354264534439453640,[⟨13,3,0,14292509,38393159,911444520⟩,⟨21,4,1,10170408,53818105,88555480⟩]⟩
theorem OcL:LQC.valid:=by decide+kernel
def LQD:Interval:=⟨4935339,5071149,7297719410545727760,[⟨13,3,0,14167682,38393159,911444520⟩,⟨21,4,1,10170408,53546483,88555480⟩]⟩
theorem OcM:LQD.valid:=by decide+kernel
def LQE:Interval:=⟨5071150,5205951,7298373364186398534,[⟨13,3,0,14167682,38393159,911299203⟩,⟨21,4,1,10170408,53276879,88700797⟩]⟩
theorem OcN:LQE.valid:=by decide+kernel
def LQF:Interval:=⟨5205952,5340752,7232885173123420708,[⟨13,3,0,14045017,38393159,914579876⟩,⟨21,4,1,10170408,53007277,85420124⟩]⟩
theorem OcO:LQF.valid:=by decide+kernel
def LQG:Interval:=⟨5340753,5478499,6967512345368987226,[⟨12,3,0,15090242,35439839,902233947⟩,⟨25,5,1,8340144,64545063,97766053⟩]⟩
theorem OcP:LQG.valid:=by decide+kernel
def LQH:Interval:=⟨5478500,5616245,6967512345368987226,[⟨12,3,0,15090242,35439839,902233947⟩,⟨25,5,1,8340144,64269571,97766053⟩]⟩
theorem OcQ:LQH.valid:=by decide+kernel
def LQI:Interval:=⟨5616246,5759112,6963898975838720228,[⟨12,3,0,15090242,35439839,903044578⟩,⟨25,5,1,8340144,63983837,96955422⟩]⟩
theorem OcR:LQI.valid:=by decide+kernel
def LQJ:Interval:=⟨5759113,5901978,6909539250843034722,[⟨12,3,0,14951159,35439839,903044578⟩,⟨25,5,1,8340144,63698105,96955422⟩]⟩
theorem OcS:LQJ.valid:=by decide+kernel
def LQK:Interval:=⟨5901979,6050940,6852063962503492186,[⟨12,3,0,14951159,35439839,904248966⟩,⟨24,5,1,8744803,60446861,95751034⟩]⟩
theorem OcT:LQK.valid:=by decide+kernel
def LQL:Interval:=⟨6050941,6199901,6798613142481697610,[⟨12,3,0,14814617,35439839,904248966⟩,⟨24,5,1,8744803,60148939,95751034⟩]⟩
theorem OcU:LQL.valid:=by decide+kernel
def LQM:Interval:=⟨6199902,6352607,6852199251878706608,[⟨12,3,0,14814617,35439839,905088468⟩,⟨25,5,1,8383247,62796847,94911532⟩]⟩
theorem OcV:LQM.valid:=by decide+kernel
def LQN:Interval:=⟨6352608,6505313,6799661195876661036,[⟨12,3,0,14680547,35439839,905088468⟩,⟨25,5,1,8383247,62491435,94911532⟩]⟩
theorem OcW:LQN.valid:=by decide+kernel
def LQO:Interval:=⟨6505314,6657400,6742887802071843950,[⟨12,3,0,14680547,35439839,905040874⟩,⟨24,5,1,8744803,59233941,94959126⟩]⟩
theorem OcX:LQO.valid:=by decide+kernel
def LQP:Interval:=⟨6657401,6809486,6742887802071843950,[⟨12,3,0,14680547,35439839,905040874⟩,⟨24,5,1,8744803,58929769,94959126⟩]⟩
theorem OcY:LQP.valid:=by decide+kernel
def LQQ:Interval:=⟨6809487,6961172,6744395306796447232,[⟨12,3,0,14548881,35439839,905863424⟩,⟨25,5,1,8383247,61579717,94136576⟩]⟩
theorem OcZ:LQQ.valid:=by decide+kernel
def LQR:Interval:=⟨6961173,7112858,6744395306796447232,[⟨12,3,0,14548881,35439839,905863424⟩,⟨25,5,1,8383247,61276345,94136576⟩]⟩
theorem Oca:LQR.valid:=by decide+kernel
def LQS:Interval:=⟨7112859,7262887,7292972191845238520,[⟨13,3,0,13462228,38393159,905105834⟩,⟨26,5,1,8050401,63929607,94894166⟩]⟩
theorem Ocb:LQS.valid:=by decide+kernel
def LQT:Interval:=⟨7262888,7412916,7242026123242853576,[⟨13,3,0,13351426,38393159,905105834⟩,⟨26,5,1,8050401,63629549,94894166⟩]⟩
theorem Ocd:LQT.valid:=by decide+kernel
def LQU:Interval:=⟨7412917,7562265,6639715925045597120,[⟨12,3,0,14292509,35439839,907807510⟩,⟨25,5,1,8426799,60377531,92192490⟩]⟩
theorem Oce:LQU.valid:=by decide+kernel
def LQV:Interval:=⟨7562266,7711613,6639715925045597120,[⟨12,3,0,14292509,35439839,907807510⟩,⟨25,5,1,8426799,60078835,92192490⟩]⟩
theorem Ocf:LQV.valid:=by decide+kernel
def LQW:Interval:=⟨7711614,7860970,6413819884976979825,[⟨12,3,0,14292509,35439839,923813981⟩,⟨22,4,1,9982642,50920161,76186019⟩]⟩
theorem Ocg:LQW.valid:=by decide+kernel
def LQX:Interval:=⟨7860971,8010327,6363887655236857554,[⟨12,3,0,14167682,35439839,923813981⟩,⟨22,4,1,9982642,50621447,76186019⟩]⟩
theorem Och:LQX.valid:=by decide+kernel
def LQY:Interval:=⟨8010328,8163311,6313507982699526624,[⟨12,3,0,14167682,35439839,927894156⟩,⟨21,4,1,10567959,47362159,72105844⟩]⟩
theorem Oci:LQY.valid:=by decide+kernel
def LQZ:Interval:=⟨8163312,8316294,6263258666415192660,[⟨12,3,0,14045017,35439839,927894156⟩,⟨21,4,1,10567959,47056193,72105844⟩]⟩
theorem Ocj:LQZ.valid:=by decide+kernel
def LQa:Interval:=⟨8316295,8474653,6491840621668808278,[⟨12,3,0,14045017,35439839,919061053⟩,⟨25,5,1,8470804,58552755,80938947⟩]⟩
theorem Ock:LQa.valid:=by decide+kernel
def LQb:Interval:=⟨8474654,8633011,6442873119018559913,[⟨12,3,0,13924457,35439839,919061053⟩,⟨25,5,1,8470804,58236039,80938947⟩]⟩
theorem Ocl:LQb.valid:=by decide+kernel
def LQc:Interval:=⟨8633012,8796795,5407378258134394438,[⟨10,3,0,16303544,29533199,926433613⟩,⟨26,5,1,8090554,60861791,73566387⟩]⟩
theorem Ocm:LQc.valid:=by decide+kernel
def LQd:Interval:=⟨8796796,8960579,5364878146632763701,[⟨10,3,0,16141317,29533199,926433613⟩,⟨26,5,1,8131110,60534223,73566387⟩]⟩
theorem Ocn:LQd.valid:=by decide+kernel
def LQe:Interval:=⟨8960580,9126270,5317342255739804304,[⟨10,3,0,16141317,29533199,927111898⟩,⟨25,5,1,8470804,57249521,72888102⟩]⟩
theorem Oco:LQe.valid:=by decide+kernel
def LQf:Interval:=⟨9126271,9291961,5271936564136670344,[⟨10,3,0,15982288,29533199,927111898⟩,⟨25,5,1,8470804,56918139,72888102⟩]⟩
theorem Ocp:LQf.valid:=by decide+kernel
def LQg:Interval:=⟨9291962,9459148,5267206814608706660,[⟨10,3,0,15982288,29533199,928124764⟩,⟨25,5,1,8472387,56583765,71875236⟩]⟩
theorem Ocq:LQg.valid:=by decide+kernel
def LQh:Interval:=⟨9459149,9626335,5226169005753757484,[⟨10,3,0,15826361,29533199,928124764⟩,⟨25,5,1,8515272,56249391,71875236⟩]⟩
theorem Ocr:LQh.valid:=by decide+kernel
def LQi:Interval:=⟨9626336,9795374,6341545574426005372,[⟨12,3,0,13574884,35439839,920929894⟩,⟨26,5,1,8131110,58864633,79070106⟩]⟩
theorem Ocs:LQi.valid:=by decide+kernel
def LQj:Interval:=⟨9795375,9964413,6346221434932188904,[⟨12,3,0,13574884,35439839,920929894⟩,⟨26,5,1,8172074,58526555,79070106⟩]⟩
theorem Oct:LQj.valid:=by decide+kernel
def LQk:Interval:=⟨9964414,10136801,6248311672876867424,[⟨12,3,0,13462228,35439839,921920522⟩,⟨25,5,1,8515272,55228459,78079478⟩]⟩
theorem Ocu:LQk.valid:=by decide+kernel
def LQl:Interval:=⟨10136802,10309189,6248311672876867424,[⟨12,3,0,13462228,35439839,921920522⟩,⟨25,5,1,8515272,54883683,78079478⟩]⟩
theorem Ocv:LQl.valid:=by decide+kernel
def LQm:Interval:=⟨10309190,10483880,6199416303682199076,[⟨12,3,0,13351426,35439839,922889247⟩,⟨25,5,1,8515272,54534301,77110753⟩]⟩
theorem Ocw:LQm.valid:=by decide+kernel
def LQn:Interval:=⟨10483881,10658571,6203390891544205234,[⟨12,3,0,13351426,35439839,922889247⟩,⟨25,5,1,8560210,54184919,77110753⟩]⟩
theorem Ocx:LQn.valid:=by decide+kernel
def LQo:Interval:=⟨10658572,10833127,4791077970118131966,[⟨10,3,0,15376317,29533199,946554598⟩,⟨19,3,1,13029700,36115887,53445402⟩]⟩
theorem Ocy:LQo.valid:=by decide+kernel
def LQp:Interval:=⟨10833128,11007683,4794191936339807694,[⟨10,3,0,15376317,29533199,947691958⟩,⟨19,3,1,13135205,35766775,52308042⟩]⟩
theorem Ocz:LQp.valid:=by decide+kernel
def LQq:Interval:=⟨11007684,11180231,4996168137278322188,[⟨10,3,0,15231936,29533199,940564766⟩,⟨25,5,1,8560210,53141599,59435234⟩]⟩
theorem Oc0:LQq.valid:=by decide+kernel
def LQr:Interval:=⟨11180232,11352778,4996168137278322188,[⟨10,3,0,15231936,29533199,940564766⟩,⟨25,5,1,8560210,52796505,59435234⟩]⟩
theorem Oc1:LQr.valid:=by decide+kernel
def LQs:Interval:=⟨11352779,11533217,4949442936706830000,[⟨10,3,0,15090242,29533199,941900625⟩,⟨25,5,1,8560210,52435627,58099375⟩]⟩
theorem Oc2:LQs.valid:=by decide+kernel
def LQt:Interval:=⟨11533218,11713655,4910890488165002500,[⟨10,3,0,14951159,29533199,941900625⟩,⟨25,5,1,8605624,52074751,58099375⟩]⟩
theorem Oc3:LQt.valid:=by decide+kernel
def LQu:Interval:=⟨11713656,11902537,4840470400729469554,[⟨10,3,0,14951159,29533199,942836551⟩,⟨23,5,1,9458692,45790347,57163449⟩]⟩
theorem Oc4:LQu.valid:=by decide+kernel
def LQv:Interval:=⟨11902538,12091419,4800047650759677904,[⟨10,3,0,14814617,29533199,942836551⟩,⟨23,5,1,9458692,45412583,57163449⟩]⟩
theorem Oc5:LQv.valid:=by decide+kernel
def LQw:Interval:=⟨12091420,12289616,4798780448969895058,[⟨10,3,0,14814617,29533199,943324913⟩,⟨23,5,1,9458692,45016189,56675087⟩]⟩
theorem Oc6:LQw.valid:=by decide+kernel
def LQx:Interval:=⟨12289617,12487812,4759068411080476472,[⟨10,3,0,14680547,29533199,943324913⟩,⟨23,5,1,9458692,44619797,56675087⟩]⟩
theorem Oc7:LQx.valid:=by decide+kernel
def LQy:Interval:=⟨12487813,12695782,4756987967792956012,[⟨10,3,0,14680547,29533199,944114242⟩,⟨23,5,1,9458692,44203857,55885758⟩]⟩
theorem Oc8:LQy.valid:=by decide+kernel
def LQz:Interval:=⟨12695783,12903751,4720330265058844188,[⟨10,3,0,14548881,29533199,944114242⟩,⟨23,5,1,9514170,43787919,55885758⟩]⟩
theorem Oc9:LQz.valid:=by decide+kernel
def LQ0:Interval:=⟨12903752,13115323,4747475533180423080,[⟨10,3,0,14419556,29533199,944136810⟩,⟨25,5,1,8651522,49271415,55863190⟩]⟩
theorem OdA:LQ0.valid:=by decide+kernel
def LQ1:Interval:=⟨13115324,13326895,4747475533180423080,[⟨10,3,0,14419556,29533199,944136810⟩,⟨25,5,1,8651522,48848271,55863190⟩]⟩
theorem OdB:LQ1.valid:=by decide+kernel
def LQ3:Interval:=⟨13326896,13529784,4706805257161137460,[⟨10,3,0,14292509,29533199,944893366⟩,⟨25,5,1,8651522,48442493,55106634⟩]⟩
theorem OdC:LQ3.valid:=by decide+kernel
def LQ4:Interval:=⟨13529785,13732673,4709305467078157792,[⟨10,3,0,14292509,29533199,944893366⟩,⟨25,5,1,8697913,48036715,55106634⟩]⟩
theorem OdD:LQ4.valid:=by decide+kernel
def LQ5:Interval:=⟨13732674,13929485,4022408304142209630,[⟨9,3,0,15376317,26579879,959304070⟩,⟨22,4,1,10707474,38783131,40695930⟩]⟩
theorem OdE:LQ5.valid:=by decide+kernel
def LQ6:Interval:=⟨13929486,14126296,3988823798110583070,[⟨9,3,0,15231936,26579879,959304070⟩,⟨22,4,1,10778621,38389509,40695930⟩]⟩
theorem OdF:LQ6.valid:=by decide+kernel
def LQ7:Interval:=⟨14126297,14348453,3944771450429741120,[⟨9,3,0,15090242,26579879,963051480⟩,⟨22,4,1,10778621,37945195,36948520⟩]⟩
theorem OdG:LQ7.valid:=by decide+kernel
def LQ8:Interval:=⟨14348454,14570609,3945983303420699880,[⟨9,3,0,15090242,26579879,963051480⟩,⟨22,4,1,10850721,37500883,36948520⟩]⟩
theorem OdH:LQ8.valid:=by decide+kernel
def LQ9:Interval:=⟨14570610,14811649,4503343419024421177,[⟨10,3,0,13924457,29533199,956055519⟩,⟨23,5,1,9573880,39972123,43944481⟩]⟩
theorem OdI:LQ9.valid:=by decide+kernel
def LRA:Interval:=⟨14811650,15052689,4468628101963346226,[⟨10,3,0,13805949,29533199,956055519⟩,⟨23,5,1,9627102,39490043,43944481⟩]⟩
theorem OdJ:LRA.valid:=by decide+kernel
def LRB:Interval:=⟨15052690,15309524,4405030184195239379,[⟨10,3,0,13689441,29533199,957129821⟩,⟨22,5,1,10106974,36023053,42870179⟩]⟩
theorem OdK:LRB.valid:=by decide+kernel
def LRC:Interval:=⟨15309525,15566358,4371465787585834738,[⟨10,3,0,13574884,29533199,957129821⟩,⟨22,5,1,10170342,35509385,42870179⟩]⟩
theorem OdL:LRC.valid:=by decide+kernel
def LRD:Interval:=⟨15566359,15830314,3779272543464879579,[⟨9,3,0,14548881,26579879,963826869⟩,⟨20,5,1,11383686,29074833,36173131⟩]⟩
theorem OdM:LRD.valid:=by decide+kernel
def LRE:Interval:=⟨15830315,16094270,3746988993818022504,[⟨9,3,0,14419556,26579879,963826869⟩,⟨20,5,1,11383686,28546921,36173131⟩]⟩
theorem OdN:LRE.valid:=by decide+kernel
def LRF:Interval:=⟨16094271,16375611,3725467857608169152,[⟨9,3,0,14419556,26579879,964549552⟩,⟨19,5,1,12151148,25030919,35450448⟩]⟩
theorem OdO:LRF.valid:=by decide+kernel
def LRG:Interval:=⟨16375612,16656951,3693729187732536656,[⟨9,3,0,14292509,26579879,964549552⟩,⟨19,5,1,12151148,24468239,35450448⟩]⟩
theorem OdP:LRG.valid:=by decide+kernel
def LRH:Interval:=⟨16656952,16918149,1451762885975903540,[⟨9,4,0,12723048,26579879,336027729⟩,⟨21,5,1,10778555,29852483,26901199⟩]⟩
def LJq:Interval:=⟨16918150,17179347,3738520772031568900,[⟨9,4,0,12624034,26579879,873808057⟩,⟨21,5,1,10850655,29330087,67411514⟩]⟩
theorem OVN:LJq.valid:=by decide+kernel
theorem OdQ:LRH.valid:=by decide+kernel
def LRI:Interval:=⟨17179348,17683496,2747415578171585186,[⟨7,4,0,14292443,20673239,977534773⟩,⟨20,5,1,11545736,25368469,22465227⟩]⟩
theorem OdR:LRI.valid:=by decide+kernel
def LRJ:Interval:=⟨17683497,18177645,2694472269068624086,[⟨7,4,0,14044951,20673239,982297243⟩,⟨20,5,1,11545736,24380171,17702757⟩]⟩
theorem OdS:LRJ.valid:=by decide+kernel
def LRK:Interval:=⟨18177646,20693413,1935490349,[⟨6,4,0,13924391,17719919,1⟩]⟩
theorem OdT:LRK.valid:=by decide+kernel
theorem MpQ (W:ℕ) (hlo:3*(wY-1)<=W) (hhi:W<=20693413):
  ∃ c:Interval,c.valid/\c.lower<=W/\W<=c.upper:=by
 norm_num[wY] at hlo
 by_cases cut41:W<=9126270
 .by_cases cut20:W<=5901978
  .by_cases cut10:W<=4527698
   .by_cases cut5:W<=3826644
    .by_cases Ckg:W<=3414280
     .by_cases CEC:W<=3280001
      .exact ⟨LWG,OhU,by change 3145722<=W;omega,by change W<=3280001;omega⟩
      .exact ⟨LWH,OhV,by change 3280002<=W;omega,by change W<=3414280;omega⟩
     .by_cases cut3:W<=3550723
      .exact ⟨LWI,OhW,by change 3414281<=W;omega,by change W<=3550723;omega⟩
      .by_cases cut4:W<=3687166
       .exact ⟨LWJ,OhX,by change 3550724<=W;omega,by change W<=3687166;omega⟩
       .exact ⟨LWK,OhY,by change 3687167<=W;omega,by change W<=3826644;omega⟩
    .by_cases cut7:W<=4107715
     .by_cases cut6:W<=3966122
      .exact ⟨LWL,OhZ,by change 3826645<=W;omega,by change W<=3966122;omega⟩
      .exact ⟨LWM,Oha,by change 3966123<=W;omega,by change W<=4107715;omega⟩
     .by_cases cut8:W<=4249307
      .exact ⟨LWN,Ohb,by change 4107716<=W;omega,by change W<=4249307;omega⟩
      .by_cases cut9:W<=4388503
       .exact ⟨LWO,Ohc,by change 4249308<=W;omega,by change W<=4388503;omega⟩
       .exact ⟨LWP,Ohd,by change 4388504<=W;omega,by change W<=4527698;omega⟩
   .by_cases cut15:W<=5205951
    .by_cases cut12:W<=4799526
     .by_cases cut11:W<=4663612
      .exact ⟨LQA,OcJ,by change 4527699<=W;omega,by change W<=4663612;omega⟩
      .exact ⟨LQB,OcK,by change 4663613<=W;omega,by change W<=4799526;omega⟩
     .by_cases cut13:W<=4935338
      .exact ⟨LQC,OcL,by change 4799527<=W;omega,by change W<=4935338;omega⟩
      .by_cases cut14:W<=5071149
       .exact ⟨LQD,OcM,by change 4935339<=W;omega,by change W<=5071149;omega⟩
       .exact ⟨LQE,OcN,by change 5071150<=W;omega,by change W<=5205951;omega⟩
    .by_cases cut17:W<=5478499
     .by_cases cut16:W<=5340752
      .exact ⟨LQF,OcO,by change 5205952<=W;omega,by change W<=5340752;omega⟩
      .exact ⟨LQG,OcP,by change 5340753<=W;omega,by change W<=5478499;omega⟩
     .by_cases cut18:W<=5616245
      .exact ⟨LQH,OcQ,by change 5478500<=W;omega,by change W<=5616245;omega⟩
      .by_cases cut19:W<=5759112
       .exact ⟨LQI,OcR,by change 5616246<=W;omega,by change W<=5759112;omega⟩
       .exact ⟨LQJ,OcS,by change 5759113<=W;omega,by change W<=5901978;omega⟩
  .by_cases cut30:W<=7412916
   .by_cases cut25:W<=6657400
    .by_cases cut22:W<=6199901
     .by_cases cut21:W<=6050940
      .exact ⟨LQK,OcT,by change 5901979<=W;omega,by change W<=6050940;omega⟩
      .exact ⟨LQL,OcU,by change 6050941<=W;omega,by change W<=6199901;omega⟩
     .by_cases cut23:W<=6352607
      .exact ⟨LQM,OcV,by change 6199902<=W;omega,by change W<=6352607;omega⟩
      .by_cases cut24:W<=6505313
       .exact ⟨LQN,OcW,by change 6352608<=W;omega,by change W<=6505313;omega⟩
       .exact ⟨LQO,OcX,by change 6505314<=W;omega,by change W<=6657400;omega⟩
    .by_cases cut27:W<=6961172
     .by_cases cut26:W<=6809486
      .exact ⟨LQP,OcY,by change 6657401<=W;omega,by change W<=6809486;omega⟩
      .exact ⟨LQQ,OcZ,by change 6809487<=W;omega,by change W<=6961172;omega⟩
     .by_cases cut28:W<=7112858
      .exact ⟨LQR,Oca,by change 6961173<=W;omega,by change W<=7112858;omega⟩
      .by_cases cut29:W<=7262887
       .exact ⟨LQS,Ocb,by change 7112859<=W;omega,by change W<=7262887;omega⟩
       .exact ⟨LQT,Ocd,by change 7262888<=W;omega,by change W<=7412916;omega⟩
   .by_cases cut35:W<=8163311
    .by_cases cut32:W<=7711613
     .by_cases cut31:W<=7562265
      .exact ⟨LQU,Oce,by change 7412917<=W;omega,by change W<=7562265;omega⟩
      .exact ⟨LQV,Ocf,by change 7562266<=W;omega,by change W<=7711613;omega⟩
     .by_cases cut33:W<=7860970
      .exact ⟨LQW,Ocg,by change 7711614<=W;omega,by change W<=7860970;omega⟩
      .by_cases cut34:W<=8010327
       .exact ⟨LQX,Och,by change 7860971<=W;omega,by change W<=8010327;omega⟩
       .exact ⟨LQY,Oci,by change 8010328<=W;omega,by change W<=8163311;omega⟩
    .by_cases cut38:W<=8633011
     .by_cases cut36:W<=8316294
      .exact ⟨LQZ,Ocj,by change 8163312<=W;omega,by change W<=8316294;omega⟩
      .by_cases cut37:W<=8474653
       .exact ⟨LQa,Ock,by change 8316295<=W;omega,by change W<=8474653;omega⟩
       .exact ⟨LQb,Ocl,by change 8474654<=W;omega,by change W<=8633011;omega⟩
     .by_cases cut39:W<=8796795
      .exact ⟨LQc,Ocm,by change 8633012<=W;omega,by change W<=8796795;omega⟩
      .by_cases cut40:W<=8960579
       .exact ⟨LQd,Ocn,by change 8796796<=W;omega,by change W<=8960579;omega⟩
       .exact ⟨LQe,Oco,by change 8960580<=W;omega,by change W<=9126270;omega⟩
 .by_cases cut61:W<=12695782
  .by_cases cut51:W<=10833127
   .by_cases cut46:W<=9964413
    .by_cases cut43:W<=9459148
     .by_cases cut42:W<=9291961
      .exact ⟨LQf,Ocp,by change 9126271<=W;omega,by change W<=9291961;omega⟩
      .exact ⟨LQg,Ocq,by change 9291962<=W;omega,by change W<=9459148;omega⟩
     .by_cases D2p:W<=9626335
      .exact ⟨LQh,Ocr,by change 9459149<=W;omega,by change W<=9626335;omega⟩
      .by_cases cut45:W<=9795374
       .exact ⟨LQi,Ocs,by change 9626336<=W;omega,by change W<=9795374;omega⟩
       .exact ⟨LQj,Oct,by change 9795375<=W;omega,by change W<=9964413;omega⟩
    .by_cases cut48:W<=10309189
     .by_cases cut47:W<=10136801
      .exact ⟨LQk,Ocu,by change 9964414<=W;omega,by change W<=10136801;omega⟩
      .exact ⟨LQl,Ocv,by change 10136802<=W;omega,by change W<=10309189;omega⟩
     .by_cases cut49:W<=10483880
      .exact ⟨LQm,Ocw,by change 10309190<=W;omega,by change W<=10483880;omega⟩
      .by_cases cut50:W<=10658571
       .exact ⟨LQn,Ocx,by change 10483881<=W;omega,by change W<=10658571;omega⟩
       .exact ⟨LQo,Ocy,by change 10658572<=W;omega,by change W<=10833127;omega⟩
   .by_cases cut56:W<=11713655
    .by_cases cut53:W<=11180231
     .by_cases cut52:W<=11007683
      .exact ⟨LQp,Ocz,by change 10833128<=W;omega,by change W<=11007683;omega⟩
      .exact ⟨LQq,Oc0,by change 11007684<=W;omega,by change W<=11180231;omega⟩
     .by_cases cut54:W<=11352778
      .exact ⟨LQr,Oc1,by change 11180232<=W;omega,by change W<=11352778;omega⟩
      .by_cases cut55:W<=11533217
       .exact ⟨LQs,Oc2,by change 11352779<=W;omega,by change W<=11533217;omega⟩
       .exact ⟨LQt,Oc3,by change 11533218<=W;omega,by change W<=11713655;omega⟩
    .by_cases cut58:W<=12091419
     .by_cases cut57:W<=11902537
      .exact ⟨LQu,Oc4,by change 11713656<=W;omega,by change W<=11902537;omega⟩
      .exact ⟨LQv,Oc5,by change 11902538<=W;omega,by change W<=12091419;omega⟩
     .by_cases cut59:W<=12289616
      .exact ⟨LQw,Oc6,by change 12091420<=W;omega,by change W<=12289616;omega⟩
      .by_cases Lc9:W<=12487812
       .exact ⟨LQx,Oc7,by change 12289617<=W;omega,by change W<=12487812;omega⟩
       .exact ⟨LQy,Oc8,by change 12487813<=W;omega,by change W<=12695782;omega⟩
  .by_cases cut71:W<=14811649
   .by_cases cut66:W<=13732673
    .by_cases cut63:W<=13115323
     .by_cases cut62:W<=12903751
      .exact ⟨LQz,Oc9,by change 12695783<=W;omega,by change W<=12903751;omega⟩
      .exact ⟨LQ0,OdA,by change 12903752<=W;omega,by change W<=13115323;omega⟩
     .by_cases cut64:W<=13326895
      .exact ⟨LQ1,OdB,by change 13115324<=W;omega,by change W<=13326895;omega⟩
      .by_cases cut65:W<=13529784
       .exact ⟨LQ3,OdC,by change 13326896<=W;omega,by change W<=13529784;omega⟩
       .exact ⟨LQ4,OdD,by change 13529785<=W;omega,by change W<=13732673;omega⟩
    .by_cases cut68:W<=14126296
     .by_cases cut67:W<=13929485
      .exact ⟨LQ5,OdE,by change 13732674<=W;omega,by change W<=13929485;omega⟩
      .exact ⟨LQ6,OdF,by change 13929486<=W;omega,by change W<=14126296;omega⟩
     .by_cases cut69:W<=14348453
      .exact ⟨LQ7,OdG,by change 14126297<=W;omega,by change W<=14348453;omega⟩
      .by_cases cut70:W<=14570609
       .exact ⟨LQ8,OdH,by change 14348454<=W;omega,by change W<=14570609;omega⟩
       .exact ⟨LQ9,OdI,by change 14570610<=W;omega,by change W<=14811649;omega⟩
   .by_cases cut76:W<=16094270
    .by_cases cut73:W<=15309524
     .by_cases LdA:W<=15052689
      .exact ⟨LRA,OdJ,by change 14811650<=W;omega,by change W<=15052689;omega⟩
      .exact ⟨LRB,OdK,by change 15052690<=W;omega,by change W<=15309524;omega⟩
     .by_cases A3T:W<=15566358
      .exact ⟨LRC,OdL,by change 15309525<=W;omega,by change W<=15566358;omega⟩
      .by_cases cut75:W<=15830314
       .exact ⟨LRD,OdM,by change 15566359<=W;omega,by change W<=15830314;omega⟩
       .exact ⟨LRE,OdN,by change 15830315<=W;omega,by change W<=16094270;omega⟩
    .by_cases cut79:W<=17179347
     .by_cases cut77:W<=16375611
      .exact ⟨LRF,OdO,by change 16094271<=W;omega,by change W<=16375611;omega⟩
      .by_cases cut78:W<=16656951
       .exact ⟨LRG,OdP,by change 16375612<=W;omega,by change W<=16656951;omega⟩
       .by_cases split78:W<=16918149
        .exact ⟨LRH,OdQ,by change 16656952<=W;omega,by change W<=16918149;omega⟩
        .exact ⟨LJq,OVN,by change 16918150<=W;omega,by change W<=17179347;omega⟩
     .by_cases cut80:W<=17683496
      .exact ⟨LRI,OdR,by change 17179348<=W;omega,by change W<=17683496;omega⟩
      .by_cases cut81:W<=18177645
       .exact ⟨LRJ,OdS,by change 17683497<=W;omega,by change W<=18177645;omega⟩
       .exact ⟨LRK,OdT,by change 18177646<=W;omega,by change W<=20693413;omega⟩
open unw ueS uck ucK
open ukq (A1d)
open ucz uf8 urK
private theorem GBY (W s:ℕ):
  BK5 wY W s<=udw wY W s*(W/(wY-1)):=by
 unfold BK5
 rw[<-Jnw _ _ _ (by decide)]
 calc
  (∑ e:UK wY W s,ABY e.1)<=∑ _e:UK wY W s,W/(wY-1):=
  Finset.sum_le_sum fun e _=>u7P _ _ _ (by decide) e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,u3u _ _ _ (by decide),Nat.cast_id]
private theorem FlD (m s:ℕ):Sv m s<=Qc m s*(s+2*m):=by
 rw[<-ICG]
 calc
  (∑ e:AAY m s,A1d e.1)<=∑ _e:AAY m s,(s+2*m):=
  Finset.sum_le_sum fun e _=>ICF _ _ e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,u3v,Nat.cast_id]
private theorem Jiq {E:Type*} [Fintype E] (μ k:E->ℕ)
  (W WF s T H:ℕ)
  (cG:1*(W/(wY-1))<=T+1) (cF:1*((W-WF)/(wY-1))<=T-H+1)
  (AF5:∀ i,1*(s+2*μ i)<=T+1) (c₁:∀ i,1*(s-3+2*(μ i-k i))<=T-H+1)
  (budget:(∑ i,(AWo (μ i) s 1 T-AWo (μ i-k i) (s-3) 1 (T-H)))<
   ArJ wY W s 1 T-ArJ wY (W-WF) (s-3) 1 (T-H)):
  (∑ i,Fintype.card (sS (μ i) s 1 T))+Fintype.card (Bmd wY (W-WF) (s-3) 1 (T-H))<
  Fintype.card (Bmd wY W s 1 T)+(∑ i,Fintype.card (sS (μ i-k i) (s-3) 1 (T-H))):=by
 have dim₀ (i:E):=u7k (μ i) s 1 T (AF5 i)
 have dim₁ (i:E):=u7k (μ i-k i) (s-3) 1 (T-H) (c₁ i)
 simp_rw[<-dim₀,<-dim₁] at budget
 rw[Finset.sum_sub_distrib,<-u25 _ _ _ _ _ (by decide) cG,
  <-u25 _ _ _ _ _ (by decide) cF] at budget
 apply Int.ofNat_lt.mp
 push_cast
 omega
private theorem Itt (t:Bju) (k H:ℕ) (ht:H<=t.height) (hh:H<=198):
 AWo (t.mu k) t.s 1 t.height-AWo (t.mu k-k) (t.s-3) 1 (t.height-H)<=
 (t.orderCost k:ℤ)+((Qc t.m t.s:ℤ)+Qc t.m (t.s-3)*((198+(t.s-3)+2*t.m:ℕ):ℤ)):=by
 let μ:=t.mu k
 let a:=Qc (μ-k) (t.s-3)
 have EJk:μ<=t.m:=Nat.sub_le _ _
 have rle:a<=Qc μ t.s:=
  (u04 _ (Nat.sub_le _ _)).trans (FW2 _ (Nat.sub_le _ _))
 have le:Qc μ t.s<=Qc t.m t.s:=u04 _ EJk
 have L6:a<=Qc t.m (t.s-3):=
  u04 _ ((Nat.sub_le μ k).trans EJk)
 have pow:Sv (μ-k) (t.s-3)+a*H<=Qc t.m (t.s-3)*(198+(t.s-3)+2*t.m):=by
  have ACX:t.s-3+2*(μ-k)+H<=198+(t.s-3)+2*t.m:=by omega
  have AM1:=Nat.mul_le_mul L6 ACX
  rw[Nat.mul_add] at AM1
  exact (Nat.add_le_add_right (FlD _ _) _).trans AM1
 have q:(t.orderCost k:ℤ)=(t.height:ℤ)*((Qc μ t.s:ℤ)-a):=by
  rw[Bju.orderCost,<-EYN,<-EYN,Nat.cast_mul,Nat.cast_sub rle]
 have lc:(Sv (μ-k) (t.s-3):ℤ)+a*H<=
  (Qc t.m (t.s-3):ℤ)*((198+(t.s-3)+2*t.m:ℕ):ℤ):=by exact_mod_cast pow
 have nn:(0:ℤ)<=Sv μ t.s:=Int.natCast_nonneg _
 have na:(0:ℤ)<=a:=by positivity
 have rat:(Qc μ t.s:ℤ)<=Qc t.m t.s:=by exact_mod_cast le
 change AWo μ t.s 1 t.height-AWo (μ-k) (t.s-3) 1 (t.height-H)<=_
 unfold AWo
 rw[q,Nat.cast_sub ht]
 simp only[Nat.cast_one,one_mul]
 dsimp only[a] at lc na ⊢
 nlinarith only[lc,nn,na,rat]
private theorem L8 {ι:Type*} [Fintype ι] (t:Bju) {lower W H:ℕ} (k:ι->ℕ)
 (hlo:lower<=W) (hN:Fintype.card ι=N) (ht:H<=t.height) (hh:H<=198)
 (h:(↑(∑ i,t.orderCost (k i)):ℤ)<t.base lower):
 (∑ i,(AWo (t.mu (k i)) t.s 1 t.height -
  AWo (t.mu (k i)-k i) (t.s-3) 1 (t.height-H)))<
 ArJ wY t.weight t.s 1 t.height-ArJ wY (t.weight-W) (t.s-3) 1 (t.height-H):=by
 have lc:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset ι))=>
  Itt t (k i) H ht hh)
 simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,hN,nsmul_eq_mul] at lc
 apply lt_of_le_of_lt lc
 have v:udw wY (t.weight-W) (t.s-3)<=udw wY (t.weight-lower) (t.s-3):=
  u9M.E1w wY (t.s-3) (by decide) (Nat.sub_le_sub_left hlo _)
 have cm:(0:ℤ)<=BK5 wY (t.weight-W) (t.s-3):=by positivity
 have cf:((udw wY (t.weight-W) (t.s-3):ℤ)*((t.height-H:ℕ)+1)<=
  (udw wY (t.weight-lower) (t.s-3):ℤ)*(t.height+1)):=by
  exact_mod_cast Nat.mul_le_mul v (Nat.add_le_add_right (Nat.sub_le t.height H) 1)
 have gm:(BK5 wY t.weight t.s:ℤ)<=(udw wY t.weight t.s:ℤ)*↑(t.weight/(wY-1)):=by
  exact_mod_cast GBY _ _
 unfold Bju.base at h
 rw[<-Bjv,<-Bjv,<-EYN,<-EYN,Nat.cast_sum] at h
 unfold ArJ
 simp only[Nat.cast_one,one_mul]
 nlinarith only[h,cm,cf,gm]
end
section
open ucK uck ucz uf8 urK
open ubx (Tg ugF udz)
open uiw
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Nd (Polynomial Fld)
theorem MwW (Kc Kl:Idx->Fld) {W:ℕ}
  (f:UK wY W 3->Polynomial Fld)
  (F:Wa (Polynomial Fld)) (hF:F=∑ e,cC (f e)*ucS e.1)
  (ADE:Irreducible F) (hD:F.natDegree=3)
  (hW:AAE wY F=W) (hZ:wYZ 1 F<=195)
  (k:Idx->ℕ)
  (hk:∀ i:Idx,let L:=∑ e,YS (f e)*udF (C (BinaryIRSProfile.domain i)) (Tg Kc Kl 1 i) e.1
   AHM L (k i)/\∃ p q,p+q=k i/\AVm L p q≠0)
  (c:Interval) (t:Bju) (ht:t.valid c.upper=true)
  (hlo:c.lower<=W) (hhi:W<=c.upper) (Ety:3*(wY-1)<=W)
  (hs:(↑(∑ i,t.orderCost (k i)):ℤ)<t.base c.lower)
:
 ∃ R:Tri,R≠0/\R.natDegree<=t.degree c.upper/\
  (∀ j a,((R.coeff j).coeff a).natDegree<=t.resultantHeight)/\
  ∀(z:Fld) (P:Fld[X]) (S:Finset Idx),P.natDegree<=wY→A<=S.card ->
   (∀ i∈S,P.eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i) ->
   ABm (ZG F z) P=0 ->
   triEval (upb.polar F) z P≠0 ->triEval R z P=0:=by
 classical
 unfold Bju.valid at ht
 obtain ⟨_,AOH,Kw,load,_⟩:=of_decide_eq_true ht
 let H:=UT 1 F
 let μ (i:Idx):=t.mu (k i)
 let ApB:=BinaryIRSProfile.domain
 let y:=Tg Kc Kl 1
 have AAq:H<=198:=by have h:=G1Z 1 F;dsimp[H];omega
 have ht:H<=t.height:=AAq.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans Kw)))
 have μle i:μ i<=t.m:=Nat.sub_le _ _
 have cG:1*(t.weight/(wY-1))<=t.height+1:=by omega
 have cF:1*((t.weight-W)/(wY-1))<=t.height-H+1:=by
  simp only[one_mul]
  exact (Nat.div_le_div_right (Nat.sub_le t.weight W)).trans (by omega)
 have AF5 i:1*(t.s+2*μ i)<=t.height+1:=by have:=μle i;omega
 have c₁ i:1*(t.s-3+2*(μ i-k i))<=t.height-H+1:=by have:=μle i;omega
 have dim:=Jiq μ k t.weight W t.s t.height H cG cF AF5 c₁
  (L8 t k hlo BinaryIRSProfile.card_index ht AAq hs)
 have inv:ADM F=0:=by
  rw[hF]
  suffices ∀s:Finset (UK wY W 3),ADM (∑e∈s,cC (f e)*ucS e.1)=0 from this _
  intro s
  induction s using Finset.induction_on with
  | empty=>ext n j i;simp[uhv,ATa]
  | insert a s ha ih=>rw[Finset.sum_insert ha,u37,ih,urS,
     IBA,Jla,zero_mul,mul_zero,add_zero,add_zero]
 obtain ⟨u,v,_,_,proper,ABd,_,gS,gW,gT⟩:=uACr.interpolate
  (β:=Fin 0) (ε:=Fin 0) (by decide:0<wY) AOH ht μ k ApB y
  (ugF Kc Kl 1) f F hF le_rfl ADE (by omega) inv
  (uzn.u7W ADE (by omega)) (fun i=>(hk i).1) (fun i=>(hk i).2)
  0 (fun z _=>funext fun j=>Fin.elim0 j)
  (by simpa only [hW,hD,Fintype.card_fin,add_zero] using dim)
 let G:=source 1 t.height u
 let R:=resultant F G 3 t.s
 rw[hD] at proper
 have weight:=uu4 F G wY W t.weight 3 t.s hW.le gW Ety
 have degree:R.natDegree<=t.degree c.upper:=by
  apply (ICn R wY (by decide)).trans
  apply Nat.div_le_div_right
  exact weight.trans (Nat.add_le_add_left (Nat.mul_le_mul_left t.s (Nat.sub_le_sub_right hhi _)) _)
 have L9:∀ j a,((R.coeff j).coeff a).natDegree<=t.resultantHeight:=by
  have IfW:∀ j a b,(((G.coeff j).coeff a).coeff b).natDegree<=t.height:=by
   change UT 1 G<=t.height at gT
   rw[ujW] at gT
   intro j a b
   by_cases zero:((G.coeff j).coeff a).coeff b=0
   .simp[zero]
   exact (Nat.le_add_right _ _).trans (gT j a b zero)
  exact G2B F G 3 t.s 198 t.height
   (fun j a b=>(unG hZ j a b).trans (by decide)) IfW
 refine ⟨R,proper,degree,L9,?_⟩
 intro z P S deg many UZ van nonzero
 have hv:(upb.polar (ZG F z)).eval P ≠ 0:=by
  rw [upb.A3R]
  exact nonzero
 have L5:(ZG F z).natDegree<=3:=
  (natDegree_map_le).trans hD.le
 have O1:(∑ i,if i∈S then 4*k i-3 else 0)<=2*W-3*(wY-1):=by
  refine upb.Oiy BinaryIRSProfile.domain (fun i=>(Tg Kc Kl 1 i).eval z)
   S deg (fun i hi=>by simpa [udz] using UZ i hi)
   (fun e=>(f e).eval z) (ZG F z) ?_ L5
   (uzR wY W F hW.le z) Ety hv k
   (fun i=>u1H (BinaryIRSProfile.domain i) (Tg Kc Kl 1 i) f z (hk i).1)
  rw [hF,usp]
 have C6V:t.weight<∑ i∈S,2*μ i:=by
  have pt (i:Idx):(if i∈S then t.BQo else 0)<=
    (if i∈S then 2*μ i else 0)+t.Aap*(if i∈S then 4*k i-3 else 0):=by
   by_cases hi:i∈S
   .simp only [if_pos hi]
    have q:=Nat.mul_le_mul_left t.Aap (show 4*min (k i) t.m-3<=4*k i-3 by omega)
    unfold μ Bju.mu Bju.BQo
    omega
   .simp[hi]
  have pts:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pt i)
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.sum_filter,<-Finset.sum_filter] at pts
  have fs:(Finset.univ:Finset Idx).filter (·∈S)=S:=by ext i;simp
  rw[fs,Finset.sum_const,smul_eq_mul,mul_comm] at pts
  have aa:=Nat.mul_le_mul_left t.BQo many
  have bb:=Nat.mul_le_mul_left t.Aap (O1.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hhi) (3*(wY-1))))
  clear * - pts aa bb load
  omega
 have HDe:ABm (ZG G z) P=0:=by
  by_contra no
  have AVO (i:Idx) (hi:i∈S):(Polynomial.X-C (ApB i))^(2*μ i)∣ABm (ZG G z) P:=by
   apply A6W (ApB i) (y i) z P f (decode (width 1 t.height) u) _ _ (ABd i) (hF ▸ van)
   simpa only [y,ApB,udz,pow_one] using UZ i hi
  have le:=uxL ApB S _ no _ AVO
  have Kw:=uy6 wY t.weight (by decide) (ZG G z) P deg (uzR _ _ _ gW z)
  exact (not_lt_of_ge (le.trans Kw)) C6V
 exact uxP F G 3 t.s hD.le gS (by omega) z P van HDe
theorem Frq
  (Kc Kl:Idx->Fld) (F:Wa (Polynomial Fld))
  (ADE:Irreducible F) (hD:ADM F=0)
  (AOH:F.natDegree=3) (hW:AAE wY F<=20693413) (hZ:wYZ 1 F<=195)
  (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx)
  (hP:∀ z∈S,(P z).natDegree<=wY/\A<=(Az z).card/\ut3 Kc Kl (Az z))
  (AV1:∀ z∈S,∀ i,i∈Az z↔
   (P z).eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i)
  (Amv:∀ z∈S,ABm (ZG F z) (P z)=0):
  S.card<=50_000_100_000_000_000:=by
 let W:=AAE wY F
 let f3:=F.coeff 3
 have hf3:f3≠0:=by
  have h1:f3=F.leadingCoeff:=by
   dsimp only[f3]
   rw[<-AOH,Polynomial.coeff_natDegree]
  rw[h1]
  exact Polynomial.leadingCoeff_ne_zero.mpr ADE.ne_zero
 have:CharP (Polynomial Fld) 2:=Polynomial.charP
 have:CharP (Polynomial (Polynomial Fld)) 2:=Polynomial.charP
 have LRn:=uxR (W:=W) (le_refl (AAE wY F)) 3 hf3
 have Ety:3*(wY-1)<=W:=by omega
 classical
 let DQn:=S.filter fun z=>triEval (upb.polar F) z (P z)=0
 let clean:=S.filter fun z=>triEval (upb.polar F) z (P z)≠0
 have K2:∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i:=
  fun z hz i hi=>(AV1 z hz i).mp hi
 have K9:upb.polar F ≠ 0:=
  upb.HUs F ADE AOH ADE.prime
 have free:(DQn.card:ℚ)<=1000000000000:=by
  refine (un4 Kc Kl 1 le_rfl (upb.polar F) 38 390 K9
    (upb.LTB (B:=19) F hW (by decide)) (upb.OfZ F hZ)
    DQn P Az (fun z hz=>(hP z (Finset.mem_filter.mp hz).1).1) (fun z hz=>(Finset.mem_filter.mp hz).2)
    (fun z hz=>(hP z (Finset.mem_filter.mp hz).1).2.1)
    (fun z hz i hi=>by simpa only [pow_one] using K2 z (Finset.mem_filter.mp hz).1 i hi)
    (fun z hz=>(hP z (Finset.mem_filter.mp hz).1).2.2)).trans ?_
  unfold uhQ
  norm_num[N,wY,A]
 have Fox:(clean.card:ℚ)<=EXn:=by
   obtain ⟨f,hF,_⟩:=(upr (wY:=wY) (W:=W) (s:=3) (by decide) F).mp
    ⟨hD,AOH.le,le_rfl⟩
   let L (i:Idx):=∑ e,YS (f e)*udF (C (BinaryIRSProfile.domain i)) (Tg Kc Kl 1 i) e.1
   let k (i:Idx):=C57 (L i)
   have hL (i:Idx):L i≠0:=u4m _ _ f (hF ▸ ADE.ne_zero)
   have hk (i:Idx):AHM (L i) (k i)/\∃ p q,p+q=k i/\AVm (L i) p q≠0:=
    ⟨u5r (hL i),uyc (hL i)⟩
   obtain ⟨c,hc,hcl,hcu⟩:=MpQ W Ety hW
   obtain ⟨t,ht,hs⟩:=Mx0 c hc k BinaryIRSProfile.card_index
   have ht':=List.all_eq_true.mp hc.1 t ht
   obtain ⟨R,ne,deg,high,van⟩:=MwW Kc Kl f F hF ADE AOH rfl (hZ.trans (by decide)) k hk c t ht'
    hcl hcu Ety hs
   unfold Bju.valid at ht'
   have Kw:=(of_decide_eq_true ht').2.2.2.2
   exact (un4 Kc Kl 1 le_rfl R (t.degree c.upper) t.resultantHeight ne deg high
    clean P Az (fun z hz=>(hP z (Finset.mem_filter.mp hz).1).1)
    (fun z hz=>by
     obtain ⟨hzS,UA⟩:=Finset.mem_filter.mp hz
     exact van z (P z) (Az z) (hP z hzS).1 (hP z hzS).2.1 (K2 z hzS) (Amv z hzS) UA)
    (fun z hz=>(hP z (Finset.mem_filter.mp hz).1).2.1)
    (fun z hz i hi=>by simpa only [pow_one] using K2 z (Finset.mem_filter.mp hz).1 i hi)
    (fun z hz=>(hP z (Finset.mem_filter.mp hz).1).2.2)).trans Kw
 have AQ2:S ⊆ clean ∪ DQn:=by
  intro z hz
  by_cases test:triEval (upb.polar F) z (P z)=0<;>simp[clean,DQn,hz,test]
 have A4x:=(Finset.card_le_card AQ2).trans (Finset.card_union_le _ _)
 have hzn:DQn.card<=1000000000000:=by exact_mod_cast free
 have Kj:clean.card<=EXn:=by exact_mod_cast Fox
 unfold EXn at Kj
 omega
