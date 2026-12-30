import ProximityPrize.SubmissionBinaryLower.GroupOfB6401KerDOrders
import ProximityPrize.SubmissionBinaryLower.ProtocolBridge6410
import ProximityPrize.SubmissionBinaryLower.P64C7ProfileArithmetic
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower
namespace ucq
open Polynomial ubi ubw ucn
open BCHKSSubstitutionVanish ucV uiw
open scoped BigOperators
noncomputable def CLw {F:Type*} [Field F]:
  Nd (Polynomial F)→+*Nd (RatFunc F):=
 Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F)))
noncomputable def AZy {F:Type*} [Field F]:
  Wa (Polynomial F)→+*Wa (RatFunc F):=
 Polynomial.mapRingHom CLw
lemma JpF {F:Type*} [Field F]:
  Function.Injective (CLw (F:=F)):=
 Polynomial.map_injective _ (Polynomial.map_injective _
  (IsFractionRing.injective (Polynomial F) (RatFunc F)))
lemma SN8 {F:Type*} [Field F]:
  Function.Injective (AZy (F:=F)):=
 Polynomial.map_injective _ JpF
theorem GAb {F:Type*} [Field F]
  (XB AlR:Wa (Polynomial F)) (d s:ℕ)
  (ADE:Irreducible (AZy XB))
  (N2:XB.natDegree=d) (hd:1<=d)
  (N4:AlR.natDegree<=s) (DIb:AlR≠0)
  (CDI:¬ ∃ Q':Wa (RatFunc F),AZy AlR=AZy XB*Q'):
  Polynomial.resultant XB AlR d s≠0:=by
 classical
 let A:=Nd (RatFunc F)
 let K:=FractionRing A
 have O0:Function.Injective (algebraMap A K):=IsFractionRing.injective A K
 let LL:A[X]:=AZy XB
 let Lq:A[X]:=AZy AlR
 have Nr:LL.natDegree=d:=by
  rw[show LL=XB.map CLw from rfl,
   Polynomial.natDegree_map_eq_of_injective JpF,N2]
 have Po:Lq.natDegree<=s:=by
  rw[show Lq=AlR.map CLw from rfl,
   Polynomial.natDegree_map_eq_of_injective JpF]
  exact N4
 have CMj:LL.IsPrimitive:=ADE.isPrimitive (by rw[Nr];omega)
 let FK:K[X]:=LL.map (algebraMap A K)
 let GK:K[X]:=Lq.map (algebraMap A K)
 have Ai0:Irreducible FK:=CMj.irreducible_iff_irreducible_map_fraction_map.mp ADE
 have Pq:¬ LL∣Lq:=fun ⟨Q',hQ'⟩=>CDI ⟨Q',hQ'⟩
 have GYb:¬ FK∣GK:=fun h=>Pq (CMj.dvd_of_fraction_map_dvd_fraction_map h)
 have BHW:IsCoprime FK GK:=by
  let g:=EuclideanDomain.gcd FK GK
  have Td:IsUnit g:=by
   rcases EuclideanDomain.gcd_dvd_left FK GK with ⟨v,hv⟩
   rcases Ai0.isUnit_or_isUnit hv with hu | hu
   .exact hu
   .exfalso;apply GYb
    rcases EuclideanDomain.gcd_dvd_right FK GK with ⟨w,hw⟩
    obtain ⟨u,rfl⟩:=hu
    exact ⟨(u⁻¹:K[X]ˣ)*w,by
     calc
      GK=g*w:=hw
      _=(g*↑u)*(↑u⁻¹*w):=by rw[mul_assoc,Units.mul_inv_cancel_left]
      _=FK*(↑u⁻¹*w):=by rw[<-hv]⟩
  obtain ⟨u,hu⟩:=Td
  refine ⟨EuclideanDomain.gcdA FK GK*(u⁻¹:K[X]ˣ),EuclideanDomain.gcdB FK GK*(u⁻¹:K[X]ˣ),?_⟩
  have CAi:=EuclideanDomain.gcd_eq_gcd_ab FK GK
  change g=_ at CAi
  rw[<-hu] at CAi
  calc
   EuclideanDomain.gcdA FK GK*↑u⁻¹*FK+EuclideanDomain.gcdB FK GK*↑u⁻¹*GK
    =(FK*EuclideanDomain.gcdA FK GK+GK*EuclideanDomain.gcdB FK GK)*↑u⁻¹:=by ring
   _=↑u*↑u⁻¹:=by rw[<-CAi]
   _=1:=Units.mul_inv u
 have Py:FK.resultant GK≠0:=Polynomial.resultant_ne_zero FK GK BHW
 have Nz:FK.natDegree=d:=by
  rw[Polynomial.natDegree_map_eq_of_injective O0,Nr]
 have Pn:GK.natDegree<=s:=by
  rw[Polynomial.natDegree_map_eq_of_injective O0];exact Po
 have T7:FK≠0:=Ai0.ne_zero
 have Q0:FK.coeff d≠0:=by
  rw[<-Nz,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr T7
 have FKV:FK.resultant GK d s≠0:=by
  have Mx:GK.natDegree+(s-GK.natDegree)=s:=Nat.add_sub_of_le Pn
  rw[<-Mx,Polynomial.resultant_add_right_deg]
  .refine mul_ne_zero (pow_ne_zero _ Q0) ?_
   rw[<-Nz]
   exact Py
  .exact le_rfl
 intro h0
 apply FKV
 let φ:Nd (Polynomial F)→+*K:=(algebraMap A K).comp CLw
 have Clf:=Polynomial.resultant_map_map XB AlR d s φ
 rw[h0,map_zero] at Clf
 have Mc:XB.map φ=FK:=by
  dsimp only[φ,FK,LL,AZy];rw[<-Polynomial.map_map];rfl
 have Gb5:AlR.map φ=GK:=by
  dsimp only[φ,GK,Lq,AZy];rw[<-Polynomial.map_map];rfl
 rw[Mc,Gb5] at Clf
 exact Clf
section WeightedDeg
variable {A:Type*} [CommRing A] [IsDomain A]
lemma IDg (k:ℕ):
  ucT.Weighted.Vi (0:Polynomial (Polynomial A)) k=0:=by
 simp[ucT.Weighted.Vi]
lemma Sen (k:ℕ):
  ucT.Weighted.Vi (1:Polynomial (Polynomial A)) k=0:=by
 classical
 apply Nat.le_zero.mp
 unfold ucT.Weighted.Vi
 apply Finset.sup_le;intro j hj
 have hj0:j=0:=by
  by_contra UA
  have:(1:Polynomial (Polynomial A)).coeff j=0:=by simp[coeff_one,UA]
  exact (Polynomial.mem_support_iff.mp hj) this
 subst hj0;simp
lemma Sel (p:Polynomial (Polynomial A)) (k:ℕ):
  ucT.Weighted.Vi (-p) k=
   ucT.Weighted.Vi p k:=by
 unfold ucT.Weighted.Vi
 rw[Polynomial.support_neg]
 apply Finset.sup_congr rfl;intro j _
 simp[Polynomial.coeff_neg,Polynomial.natDegree_neg]
lemma Sei (p q:Polynomial (Polynomial A)) (k:ℕ):
  ucT.Weighted.Vi (p+q) k<=
   max (ucT.Weighted.Vi p k)
     (ucT.Weighted.Vi q k):=by
 classical
 conv_lhs=>unfold ucT.Weighted.Vi
 apply Finset.sup_le;intro j hj
 have hnz:p.coeff j+q.coeff j≠0:=by
  rw[<-Polynomial.coeff_add];exact Polynomial.mem_support_iff.mp hj
 rw[Polynomial.coeff_add]
 by_cases hp:p.coeff j=0
 .rw[hp,zero_add]
  have hq:q.coeff j≠0:=by simpa [hp] using hnz
  exact (ucT.Weighted.ukg q k j hq).trans (le_max_right _ _)
 .by_cases hq:q.coeff j=0
  .rw[hq,add_zero]
   exact (ucT.Weighted.ukg p k j hp).trans (le_max_left _ _)
  .have AyQ:(p.coeff j+q.coeff j).natDegree<=max (p.coeff j).natDegree (q.coeff j).natDegree:=
    Polynomial.natDegree_add_le _ _
   have hp':=ucT.Weighted.ukg p k j hp
   have hq':=ucT.Weighted.ukg q k j hq
   omega
lemma Ser (u:ℤˣ) (p:Polynomial (Polynomial A)) (k:ℕ):
  ucT.Weighted.Vi (u • p) k<=
   ucT.Weighted.Vi p k:=by
 rw[Units.smul_def]
 rcases Int.units_eq_one_or u with rfl | rfl
 .simp
 .simp[Sel]
lemma Seo {α:Type*} (S:Finset α)
  (f:α ->Polynomial (Polynomial A)) (k B:ℕ)
  (hf:∀ x∈S,ucT.Weighted.Vi (f x) k<=B):
  ucT.Weighted.Vi (∑ x∈S,f x) k<=B:=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp[IDg]
 | insert a s ha ih=>
   rw[Finset.sum_insert ha]
   exact (Sei _ _ k).trans
    (max_le (hf a (Finset.mem_insert_self a s))
     (ih fun x hx=>hf x (Finset.mem_insert_of_mem hx)))
lemma M6x (p q:Polynomial (Polynomial A)) (k:ℕ):
  ucT.Weighted.Vi (p*q) k<=
   ucT.Weighted.Vi p k+ucT.Weighted.Vi q k:=by
 by_cases hp:p=0
 .simp[hp,IDg]
 by_cases hq:q=0
 .simp[hq,IDg]
 exact ucT.Weighted.Jsi p q k hp hq
lemma M6y {α:Type*} (S:Finset α)
  (f:α ->Polynomial (Polynomial A)) (k:ℕ):
  ucT.Weighted.Vi (∏ x∈S,f x) k<=
   ∑ x∈S,ucT.Weighted.Vi (f x) k:=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp[Sen]
 | insert a s ha ih=>
   rw[Finset.prod_insert ha,Finset.sum_insert ha]
   exact (M6x _ _ k).trans (Nat.add_le_add_left ih _)
lemma M6w (Q:Wa A) (wY W k:ℕ)
  (hw:AAE wY Q<=W) (hk:Q.coeff k≠0):
  ucT.Weighted.Vi (Q.coeff k) wY+k*(wY-1)<=W:=by
 classical
 have FRy:ucT.Weighted.Vi (Q.coeff k) wY<=W-k*(wY-1)/\
   k*(wY-1)<=W:=by
  have V1:k*(wY-1)<=W:=by
   have hj0:(Q.coeff k).coeff (Q.coeff k).natDegree≠0:=
    Polynomial.leadingCoeff_ne_zero.mpr hk
   have ha0:((Q.coeff k).coeff (Q.coeff k).natDegree).coeff
     ((Q.coeff k).coeff (Q.coeff k).natDegree).natDegree≠0:=
    Polynomial.leadingCoeff_ne_zero.mpr hj0
   have hbound:=(ug4 wY W Q).mp hw k (Q.coeff k).natDegree _ ha0
   omega
  refine ⟨?_,V1⟩
  unfold ucT.Weighted.Vi
  apply Finset.sup_le;intro j hj
  have LP:(Q.coeff k).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have EeC:((Q.coeff k).coeff j).coeff ((Q.coeff k).coeff j).natDegree≠0:=
   Polynomial.leadingCoeff_ne_zero.mpr LP
  have hbound:=(ug4 wY W Q).mp hw k j _ EeC
  have hmul:wY*j=j*wY:=Nat.mul_comm wY j
  omega
 omega
theorem uu4 (XB AlR:Wa A)
  (wY Mg W d s:ℕ)
  (Uv:AAE wY XB<=Mg) (hGw:AAE wY AlR<=W)
  (Sm:d*(wY-1)<=Mg):
  ucT.Weighted.Vi (Polynomial.resultant XB AlR d s) wY<=
   d*W+s*(Mg-d*(wY-1)):=by
 classical
 rw[Polynomial.resultant,Matrix.det_apply]
 apply Seo
 intro σ _
 refine (Ser _ _ wY).trans ?_
 by_cases hzero:∃ j:Fin (d+s),Polynomial.sylvester XB AlR d s (σ j) j=0
 .obtain ⟨j,hj⟩:=hzero
  have h0:(∏ i:Fin (d+s),Polynomial.sylvester XB AlR d s (σ i) i)=0:=
   Finset.prod_eq_zero (Finset.mem_univ j) hj
  rw[h0,IDg];exact Nat.zero_le _
 .push Not at hzero
  let jr:Fin d ->ℕ:=fun r'=>(σ (Fin.castAdd s r')).val-r'.val
  let ir:Fin s ->ℕ:=fun r=>(σ (Fin.natAdd d r)).val-r.val
  have BTk:
   (∀ r':Fin d,r'.val<=(σ (Fin.castAdd s r')).val/\
    (σ (Fin.castAdd s r')).val<=r'.val+s/\
    Polynomial.sylvester XB AlR d s (σ (Fin.castAdd s r')) (Fin.castAdd s r')=
     AlR.coeff (jr r'))/\
   (∀ r:Fin s,r.val<=(σ (Fin.natAdd d r)).val/\
    (σ (Fin.natAdd d r)).val<=r.val+d/\
    Polynomial.sylvester XB AlR d s (σ (Fin.natAdd d r)) (Fin.natAdd d r)=
     XB.coeff (ir r)):=by
   constructor
   .intro r'
    have UA:=hzero (Fin.castAdd s r')
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc] at UA ⊢
    split_ifs at UA ⊢ with hc
    .exact ⟨hc.1,hc.2,rfl⟩
    .exact absurd rfl UA
   .intro r
    have UA:=hzero (Fin.natAdd d r)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at UA ⊢
    split_ifs at UA ⊢ with hc
    .exact ⟨hc.1,hc.2,rfl⟩
    .exact absurd rfl UA
  have ACa:(∑ r:Fin s,ir r)+(∑ r':Fin d,jr r')=d*s:=by
   have LIm:∑ k:Fin (d+s),(σ k).val=∑ k:Fin (d+s),k.val:=
    Equiv.sum_comp σ (fun k:Fin (d+s)=>k.val)
   have LIo:∑ k:Fin (d+s),(σ k).val=
     (∑ r':Fin d,(σ (Fin.castAdd s r')).val)+
     (∑ r:Fin s,(σ (Fin.natAdd d r)).val):=Fin.sum_univ_add _
   have LIn:∑ k:Fin (d+s),k.val=
     (∑ r':Fin d,r'.val)+(∑ r:Fin s,(d+r.val)):=by
    rw[Fin.sum_univ_add];rfl
   have hG:(∑ r':Fin d,jr r')+(∑ r':Fin d,r'.val)=
     ∑ r':Fin d,(σ (Fin.castAdd s r')).val:=by
    rw[<-Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro r' _
    have h1:=(BTk.1 r').1;dsimp[jr];omega
   have hF:(∑ r:Fin s,ir r)+(∑ r:Fin s,r.val)=
     ∑ r:Fin s,(σ (Fin.natAdd d r)).val:=by
    rw[<-Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro r _
    have h1:=(BTk.2 r).1;dsimp[ir];omega
   have LRk:∑ r:Fin s,(d+r.val)=s*d+∑ r:Fin s,r.val:=by
    rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   have Bhj:s*d=d*s:=mul_comm s d
   omega
  have LKD:ucT.Weighted.Vi
     (∏ j:Fin (d+s),Polynomial.sylvester XB AlR d s (σ j) j) wY<=
    (∑ r':Fin d,ucT.Weighted.Vi (AlR.coeff (jr r')) wY)+
    (∑ r:Fin s,ucT.Weighted.Vi (XB.coeff (ir r)) wY):=by
   rw[Fin.prod_univ_add]
   refine (M6x _ _ wY).trans ?_
   apply Nat.add_le_add
   .refine (M6y _ _ wY).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl;intro r' _;rw[(BTk.1 r').2.2]
   .refine (M6y _ _ wY).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl;intro r _;rw[(BTk.2 r).2.2]
  have Ldf:(∑ r':Fin d,ucT.Weighted.Vi (AlR.coeff (jr r')) wY)+
    (∑ r':Fin d,jr r')*(wY-1)<=d*W:=by
   rw[Finset.sum_mul,<-Finset.sum_add_distrib]
   calc
    _≤∑ _r':Fin d,W:=Finset.sum_le_sum fun r' _=>by
       have UA:AlR.coeff (jr r')≠0:=by
        rw[<-(BTk.1 r').2.2];exact hzero (Fin.castAdd s r')
       exact M6w AlR wY W (jr r') hGw UA
    _=d*W:=by simp
  have Lde:(∑ r:Fin s,ucT.Weighted.Vi (XB.coeff (ir r)) wY)+
    (∑ r:Fin s,ir r)*(wY-1)<=s*Mg:=by
   rw[Finset.sum_mul,<-Finset.sum_add_distrib]
   calc
    _≤∑ _r:Fin s,Mg:=Finset.sum_le_sum fun r _=>by
       have UA:XB.coeff (ir r)≠0:=by
        rw[<-(BTk.2 r).2.2];exact hzero (Fin.natAdd d r)
       exact M6w XB wY Mg (ir r) Uv UA
    _=s*Mg:=by simp
  have Ve:s*(Mg-d*(wY-1))+d*s*(wY-1)=s*Mg:=by
   have h1:s*(Mg-d*(wY-1))=s*Mg-s*(d*(wY-1)):=Nat.mul_sub_left_distrib s _ _
   have h2:s*(d*(wY-1))<=s*Mg:=Nat.mul_le_mul_left s Sm
   have h3:d*s*(wY-1)=s*(d*(wY-1)):=by ring
   omega
  have S3:((∑ r:Fin s,ir r)+(∑ r':Fin d,jr r'))*(wY-1)=d*s*(wY-1):=by
   rw[ACa]
  rw[Nat.add_mul] at S3
  omega
theorem ICn (Φ:Polynomial (Polynomial A)) (wY:ℕ)
  (hwY:0<wY):
  Φ.natDegree<=ucT.Weighted.Vi Φ wY/wY:=by
 by_cases hΦ:Φ=0
 .simp[hΦ]
 .have CjL:Φ.coeff Φ.natDegree≠0:=by
   rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hΦ
  have hw:=ucT.Weighted.ukg Φ wY Φ.natDegree CjL
  rw[Nat.le_div_iff_mul_le hwY]
  have:Φ.natDegree*wY=wY*Φ.natDegree:=Nat.mul_comm _ _
  omega
end WeightedDeg
section DegZ
variable {F:Type*} [Field F]
def Cxt (Q:Nd (Polynomial F)) (D:ℕ):Prop:=
 ∀ j a,((Q.coeff j).coeff a).natDegree<=D
lemma Jli (D:ℕ):Cxt (F:=F) 0 D:=by
 intro j a;simp
lemma Odj:Cxt (F:=F) 1 0:=by
 intro j a
 by_cases hj:j=0
 .subst hj;by_cases ha:a=0
  .subst ha;simp
  .simp[Polynomial.coeff_one,ha]
 .simp[Polynomial.coeff_one,hj]
lemma Odh {P Q:Nd (Polynomial F)} {D:ℕ}
  (hP:Cxt P D) (hQ:Cxt Q D):Cxt (P+Q) D:=by
 intro j a
 rw[Polynomial.coeff_add,Polynomial.coeff_add]
 exact (Polynomial.natDegree_add_le _ _).trans (max_le (hP j a) (hQ j a))
lemma Odi {P:Nd (Polynomial F)} {D:ℕ} (hP:Cxt P D):Cxt (-P) D:=by
 intro j a
 rw[Polynomial.coeff_neg,Polynomial.coeff_neg,Polynomial.natDegree_neg]
 exact hP j a
lemma RtC (u:ℤˣ) {P:Nd (Polynomial F)} {D:ℕ} (hP:Cxt P D):
  Cxt (u • P) D:=by
 rw[Units.smul_def]
 rcases Int.units_eq_one_or u with rfl | rfl
 .simpa using hP
 .simpa using Odi hP
lemma Odk {α:Type*} (S:Finset α) (f:α ->Nd (Polynomial F)) (D:ℕ)
  (hf:∀ x∈S,Cxt (f x) D):Cxt (∑ x∈S,f x) D:=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp[Jli]
 | insert a s ha ih=>
   rw[Finset.sum_insert ha]
   exact Odh (hf a (Finset.mem_insert_self a s))
    (ih fun x hx=>hf x (Finset.mem_insert_of_mem hx))
lemma LHH {P Q:Nd (Polynomial F)} {D1 D2:ℕ}
  (hP:Cxt P D1) (hQ:Cxt Q D2):Cxt (P*Q) (D1+D2):=by
 intro j a
 rw[Polynomial.coeff_mul,udi]
 refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun xy _=>?_)
 dsimp only[Function.comp_apply]
 rw[Polynomial.coeff_mul]
 refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun uv _=>?_)
 dsimp only[Function.comp_apply]
 exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hP xy.1 uv.1) (hQ xy.2 uv.2))
lemma Mwe {α:Type*} (S:Finset α) (f:α ->Nd (Polynomial F)) (D:ℕ)
  (hf:∀ x∈S,Cxt (f x) D):Cxt (∏ x∈S,f x) (S.card*D):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simpa using Odj (F:=F)
 | insert a s ha ih=>
   rw[Finset.prod_insert ha,Finset.card_insert_of_notMem ha,Nat.succ_mul,add_comm]
   exact LHH (hf a (Finset.mem_insert_self a s))
    (ih fun x hx=>hf x (Finset.mem_insert_of_mem hx))
theorem G2B (XB AlR:Wa (Polynomial F)) (d s AXI AWW:ℕ)
  (Ut:∀ k j a,(((XB.coeff k).coeff j).coeff a).natDegree<=AXI)
  (hGZ:∀ k j a,(((AlR.coeff k).coeff j).coeff a).natDegree<=AWW):
  ∀ j a,(((Polynomial.resultant XB AlR d s).coeff j).coeff a).natDegree<=
   d*AWW+s*AXI:=by
 classical
 change Cxt (Polynomial.resultant XB AlR d s) (d*AWW+s*AXI)
 rw[Polynomial.resultant,Matrix.det_apply]
 apply Odk
 intro σ _
 apply RtC
 rw[Fin.prod_univ_add]
 apply LHH
 .have BCl:=Mwe (Finset.univ:Finset (Fin d))
   (fun r':Fin d=>Polynomial.sylvester XB AlR d s (σ (Fin.castAdd s r')) (Fin.castAdd s r')) AWW
   (fun r' _=>by
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc]
    split_ifs
    .exact hGZ _
    .exact Jli AWW)
  simpa only [Finset.card_univ,Fintype.card_fin] using BCl
 .have BCl:=Mwe (Finset.univ:Finset (Fin s))
   (fun r:Fin s=>Polynomial.sylvester XB AlR d s (σ (Fin.natAdd d r)) (Fin.natAdd d r)) AXI
   (fun r _=>by
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc]
    split_ifs
    .exact Ut _
    .exact Jli AXI)
  simpa only [Finset.card_univ,Fintype.card_fin] using BCl
end DegZ
lemma Mxn {F:Type*} [Field F]
  (H:Wa (Polynomial F)) (z:F) (P:Polynomial F):
  (H.map (uiw.EV8 z P)).eval P.derivative=
   ABm (ZG H z) P:=by
 unfold ABm ZG uiw.EV8
 rw[Polynomial.map_map]
theorem uxP {F:Type*} [Field F]
  (XB AlR:Wa (Polynomial F)) (d s:ℕ)
  (N2:XB.natDegree<=d) (N4:AlR.natDegree<=s) (AGG:0<d+s)
  (z:F) (P:Polynomial F)
  (A1m:ABm (ZG XB z) P=0)
  (D2t:ABm (ZG AlR z) P=0):
  triEval (Polynomial.resultant XB AlR d s) z P=0:=by
 let ψ:Polynomial F→+*RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 let φ:Nd (Polynomial F)→+*Polynomial F:=uiw.EV8 z P
 let χ:Nd (Polynomial F)→+*RatFunc F:=ψ.comp φ
 have Mc:(XB.map χ).eval (ψ P.derivative)=0:=by
  dsimp only[χ]
  rw[<-Polynomial.map_map,Polynomial.eval_map_apply,Mxn,A1m,map_zero]
 have Gb5:(AlR.map χ).eval (ψ P.derivative)=0:=by
  dsimp only[χ]
  rw[<-Polynomial.map_map,Polynomial.eval_map_apply,Mxn,D2t,map_zero]
 have C7V:Polynomial.resultant (XB.map χ) (AlR.map χ) d s=0:=by
  have Azg:(XB.map χ).natDegree<=d:=Polynomial.natDegree_map_le.trans N2
  have DFg:(AlR.map χ).natDegree<=s:=Polynomial.natDegree_map_le.trans N4
  by_cases UA:XB.map χ≠0\/AlR.map χ≠0
  .have I8Z:Polynomial.resultant (XB.map χ) (AlR.map χ)=0:=by
    rw[Polynomial.resultant_eq_zero_iff]
    refine ⟨UA,?_⟩
    rintro ⟨a,b,hab⟩
    have FKJ:=congrArg (fun q:(RatFunc F)[X]=>q.eval (ψ P.derivative)) hab
    simp[Polynomial.eval_add,Polynomial.eval_mul,Mc,Gb5] at FKJ
   have hm:(XB.map χ).natDegree+(d-(XB.map χ).natDegree)=d:=Nat.add_sub_of_le Azg
   have hn:(AlR.map χ).natDegree+(s-(AlR.map χ).natDegree)=s:=Nat.add_sub_of_le DFg
   rw[<-hm,<-hn,Polynomial.resultant_add_left_deg]
   .rw[Polynomial.resultant_add_right_deg]
    .simp[I8Z]
    .exact le_rfl
   .exact le_rfl
  .push Not at UA
   rcases UA with ⟨h0F,h0G⟩
   rw[h0F,h0G]
   rcases d with _ | d'<;>rcases s with _ | s'<;>simp_all
 have Bhj:=Polynomial.resultant_map_map XB AlR d s χ
 rw[C7V] at Bhj
 have hψ:ψ (triEval (Polynomial.resultant XB AlR d s) z P)=0:=by
  exact Bhj.symm
 exact (IsFractionRing.injective (Polynomial F) (RatFunc F)) (by rw[map_zero];exact hψ)
section Deg1LineOrd
variable {F:Type*} [Field F] [CharP F 2]
noncomputable def uiq (x0:F) (y0:Polynomial F):
  Nd (Polynomial F)→+*Nd (Polynomial F):=
 (Polynomial.mapRingHom (Polynomial.compRingHom (Polynomial.X+Polynomial.C (Polynomial.C x0)))).comp
  (Polynomial.compRingHom (Polynomial.X+Polynomial.C (Polynomial.C y0)))
lemma u0S (x0:F) (y0:Polynomial F) (Q:Nd (Polynomial F)):
  uiq x0 y0 Q=AaO Q x0 y0:=rfl
lemma Mpd (x0:F) (y0:Polynomial F) (p:Polynomial (Polynomial F)):
  uiq x0 y0 (Polynomial.C p)=Polynomial.C (p.comp (Polynomial.X+Polynomial.C (Polynomial.C x0))):=by
 simp[uiq]
lemma u7h (x0:F) (y0 c:Polynomial F):
  uiq x0 y0 (Polynomial.C (Polynomial.C c))=Polynomial.C (Polynomial.C c):=by
 simp[uiq]
lemma ICC (x0:F) (y0:Polynomial F):
  uiq x0 y0 Polynomial.X=Polynomial.X+Polynomial.C (Polynomial.C y0):=by
 simp[uiq]
lemma ICB (x0:F) (y0:Polynomial F):
  uiq x0 y0 (Polynomial.C Polynomial.X)=
   Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0)):=by
 simp[uiq]
theorem unr {B:Type*} [CommRing B] [CharP B 2]
  (XB AlR:B[X]) (s:ℕ):
  Polynomial.resultant XB AlR 1 s=
   ∑ j∈Finset.range (s+1),AlR.coeff j*XB.coeff 0 ^ j*XB.coeff 1 ^ (s-j):=by
 classical
 have Dbq:(-1:B)=1:=by
  have h2:(2:B)=0:=CharTwo.two_eq_zero
  calc
   (-1:B)= -1+2:=by rw[h2,add_zero]
   _=1:=by ring
 have Pe:∀ (u:ℤˣ) (x:B),u • x=x:=by
  intro u x
  rcases Int.units_eq_one_or u with rfl | rfl
  .simp
  .rw[Units.smul_def,Units.val_neg,Units.val_one,neg_one_zsmul,<-neg_one_mul,Dbq,one_mul]
 let mkPerm (j:Fin (s+1)):Equiv.Perm (Fin (1+s)):=
  {toFun:=fun k=>
    if hk:k.val=0 then ⟨j.val,by omega⟩
    else if k.val-1<j.val then ⟨k.val-1,by omega⟩
    else ⟨k.val,by omega⟩
   invFun:=fun i=>
    if i.val=j.val then ⟨0,by omega⟩
    else if hij:i.val<j.val then ⟨i.val+1,by have:=j.isLt;omega⟩
    else ⟨i.val,by omega⟩
   left_inv:=fun k=>by
    ext;dsimp only
    by_cases hk:k.val=0
    .simp[hk]
    .by_cases hlt:k.val-1<j.val
     .have UA:k.val-1≠j.val:=by omega
      simp only[hk,hlt,↓reduceDIte,↓reduceIte,UA];omega
     .have UA:k.val≠j.val:=by omega
      have MN:¬ k.val<j.val:=by omega
      simp only[hk,hlt,↓reduceDIte,↓reduceIte,UA,MN]
   right_inv:=fun i=>by
    ext;dsimp only
    by_cases heq:i.val=j.val
    .simp[heq]
    .by_cases hlt:i.val<j.val
     .have DS0:i.val+1≠0:=by omega
      have Hr5:i.val+1-1<j.val:=by omega
      simp only[heq,hlt,↓reduceIte,DS0,↓reduceDIte,Hr5];omega
     .have DS0:i.val≠0:=by omega
      have MN:¬ i.val-1<j.val:=by omega
      simp only[heq,hlt,↓reduceIte,DS0,↓reduceDIte,MN]}
 have Rf:Function.Injective mkPerm:=by
  intro j1 j2 h
  have h0:=congrArg (fun p:Equiv.Perm (Fin (1+s))=>(p ⟨0,by omega⟩).val) h
  simp[mkPerm] at h0
  exact Fin.ext h0
 have Q8:∀ j:Fin (s+1),
   (∏ k:Fin (1+s),Polynomial.sylvester XB AlR 1 s (mkPerm j k) k)=
    AlR.coeff j.val*XB.coeff 0 ^ j.val*XB.coeff 1 ^ (s-j.val):=by
  intro j
  rw[Fin.prod_univ_add,Fin.prod_univ_one]
  have h0:Polynomial.sylvester XB AlR 1 s (mkPerm j (Fin.castAdd s 0)) (Fin.castAdd s 0)=
    AlR.coeff j.val:=by
   simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc,mkPerm,
    Equiv.coe_fn_mk,Fin.val_castAdd,Fin.val_zero,↓reduceDIte,Nat.zero_le,zero_add,
    Nat.le_of_lt_succ j.isLt,and_self,↓reduceIte,Nat.sub_zero]
  rw[h0]
  have Il1:(∏ r:Fin s,
    Polynomial.sylvester XB AlR 1 s (mkPerm j (Fin.natAdd 1 r)) (Fin.natAdd 1 r))=
    XB.coeff 0 ^ j.val*XB.coeff 1 ^ (s-j.val):=by
   have hpt:∀ r:Fin s,
     Polynomial.sylvester XB AlR 1 s (mkPerm j (Fin.natAdd 1 r)) (Fin.natAdd 1 r)=
      if r.val<j.val then XB.coeff 0 else XB.coeff 1:=by
    intro r
    have DS0:(Fin.natAdd 1 r).val≠0:=by simp
    have EZw:(Fin.natAdd 1 r).val-1=r.val:=by simp
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc,
     mkPerm,Equiv.coe_fn_mk,DS0,↓reduceDIte,EZw]
    by_cases hlt:r.val<j.val
    .have hb:r.val<=r.val/\r.val<=r.val+1:=by omega
     simp only[hlt,↓reduceIte,hb,and_self,Nat.sub_self]
    .have hb:r.val<=(Fin.natAdd 1 r).val/\(Fin.natAdd 1 r).val<=r.val+1:=by simp;omega
     have AQ2:(Fin.natAdd 1 r).val-r.val=1:=by simp
     simp only[hlt,↓reduceIte,hb,and_self,AQ2]
   simp_rw[hpt]
   rw[Finset.prod_ite,Finset.prod_const,Finset.prod_const]
   have hc1:(Finset.univ.filter fun r:Fin s=>r.val<j.val).card=j.val:=by
    have I8C:(Finset.univ.filter fun r:Fin s=>r.val<j.val)=
      (Finset.range j.val).attach.image fun x=>⟨x.1,by have:=Finset.mem_range.mp x.2;omega⟩:=by
     ext r;simp only[Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,
      Finset.mem_attach,Subtype.exists,Finset.mem_range]
     constructor
     .intro hlt;exact ⟨r.val,hlt,Fin.ext rfl⟩
     .rintro ⟨a,ha,hEq⟩;rw[<-congrArg Fin.val hEq];exact ha
    rw[I8C,Finset.card_image_of_injective]
    .simp
    .intro a b h;exact Subtype.ext (congrArg Fin.val h)
   have hc2:(Finset.univ.filter fun r:Fin s=>¬ r.val<j.val).card=s-j.val:=by
    have ACa:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset (Fin s)))
     (p:=fun r:Fin s=>r.val<j.val)
    simp only[Finset.card_univ,Fintype.card_fin,hc1] at ACa
    omega
   rw[hc1,hc2]
  rw[Il1,mul_assoc]
 have P9:∀ σ:Equiv.Perm (Fin (1+s)),(∀ j:Fin (s+1),σ≠mkPerm j) ->
   (∏ k:Fin (1+s),Polynomial.sylvester XB AlR 1 s (σ k) k)=0:=by
  intro σ UA
  by_contra Ie2
  have hnz:∀ k:Fin (1+s),Polynomial.sylvester XB AlR 1 s (σ k) k≠0:=
   fun k hk=>Ie2 (Finset.prod_eq_zero (Finset.mem_univ k) hk)
  have Hee:∀ r:Fin s,r.val<=(σ (Fin.natAdd 1 r)).val/\(σ (Fin.natAdd 1 r)).val<=r.val+1:=by
   intro r
   have h:=hnz (Fin.natAdd 1 r)
   simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at h
   split_ifs at h with hc
   .exact hc
   .exact absurd rfl h
  let j0:Fin (s+1):=⟨(σ ⟨0,by omega⟩).val,by have:=(σ ⟨0,by omega⟩).isLt;omega⟩
  have BPj:∀ r:ℕ,(hr:r<s) ->r<j0.val ->(σ (Fin.natAdd 1 ⟨r,hr⟩)).val=r:=by
   intro r
   induction r using Nat.strong_induction_on with
   | _ r ih=>
     intro hr hlt
     let tgt:Fin (1+s):=⟨r,by omega⟩
     let k:=σ.symm tgt
     have hk0:k.val≠0:=by
      intro h0
      have GcO:k=⟨0,by omega⟩:=Fin.ext h0
      have h1:=congrArg (fun x:Fin (1+s)=>x.val) (σ.apply_symm_apply tgt)
      rw[show σ (σ.symm tgt)=σ k from rfl,GcO] at h1
      dsimp[tgt,j0] at h1 hlt
      omega
     let r':Fin s:=⟨k.val-1,by have:=k.isLt;omega⟩
     have Lo:k=Fin.natAdd 1 r':=Fin.ext (by simp[r'];omega)
     have LC:(σ (Fin.natAdd 1 r')).val=r:=by
      rw[<-Lo];exact congrArg Fin.val (σ.apply_symm_apply tgt)
     have hb:=Hee r'
     rw[LC] at hb
     by_cases heq:r'.val=r
     .have Fo4:r'=⟨r,hr⟩:=Fin.ext heq
      rwa [Fo4] at LC
     .have Hr5:r'.val<r:=by omega
      have FKU:=ih r'.val Hr5 r'.isLt (by omega)
      rw[show (⟨r'.val,r'.isLt⟩:Fin s)=r' from rfl,LC] at FKU
      omega
  have BY0:∀ d':ℕ,(hd':d'<s) ->j0.val<=s-1-d' ->
    (σ (Fin.natAdd 1 ⟨s-1-d',by omega⟩)).val=(s-1-d')+1:=by
   intro d'
   induction d' using Nat.strong_induction_on with
   | _ d' ih=>
     intro hd' hge
     let r:=s-1-d'
     let tgt:Fin (1+s):=⟨r+1,by omega⟩
     let k:=σ.symm tgt
     have hk0:k.val≠0:=by
      intro h0
      have GcO:k=⟨0,by omega⟩:=Fin.ext h0
      have h1:=congrArg (fun x:Fin (1+s)=>x.val) (σ.apply_symm_apply tgt)
      rw[show σ (σ.symm tgt)=σ k from rfl,GcO] at h1
      dsimp[tgt,j0,r] at h1 hge
      omega
     let r':Fin s:=⟨k.val-1,by have:=k.isLt;omega⟩
     have Lo:k=Fin.natAdd 1 r':=Fin.ext (by simp[r'];omega)
     have LC:(σ (Fin.natAdd 1 r')).val=r+1:=by
      rw[<-Lo];exact congrArg Fin.val (σ.apply_symm_apply tgt)
     have hb:=Hee r'
     rw[LC] at hb
     by_cases heq:r'.val=r
     .have Fo4:r'=⟨r,by omega⟩:=Fin.ext heq
      rwa [Fo4] at LC
     .have P5:r<r'.val:=by omega
      let L8:=s-1-r'.val
      have Re:L8<d':=by dsimp[L8,r];omega
      have FKU:=ih L8 Re (by dsimp[L8];omega) (by dsimp[L8,r] at P5 ⊢;omega)
      have Rh:(⟨s-1-L8,by omega⟩:Fin s)=r':=Fin.ext (by dsimp[L8];omega)
      rw[Rh,LC] at FKU
      dsimp[L8,r] at FKU P5;omega
  apply UA j0
  ext k
  by_cases hk:k.val=0
  .have hk0:k=⟨0,by omega⟩:=Fin.ext hk
   rw[hk0];simp[mkPerm,j0]
  .let r:Fin s:=⟨k.val-1,by have:=k.isLt;omega⟩
   have Lo:k=Fin.natAdd 1 r:=Fin.ext (by simp[r];omega)
   rw[Lo]
   have DS0:(Fin.natAdd 1 r).val≠0:=by simp
   have EZw:(Fin.natAdd 1 r).val-1=r.val:=by simp
   simp only[mkPerm,Equiv.coe_fn_mk,DS0,↓reduceDIte,EZw]
   by_cases hlt:r.val<j0.val
   .simp only[hlt,↓reduceIte]
    exact BPj r.val r.isLt hlt
   .simp only[hlt,↓reduceIte]
    have Vv:=r.isLt
    have h1:=BY0 (s-1-r.val) (by omega) (by omega)
    have Tf:(⟨s-1-(s-1-r.val),by omega⟩:Fin s)=r:=Fin.ext (by dsimp only;omega)
    rw[Tf] at h1
    have AeF:(Fin.natAdd 1 r).val=r.val+1:=by simp;omega
    omega
 rw[Polynomial.resultant,Matrix.det_apply]
 simp_rw[Pe]
 have hS:(Finset.univ.image mkPerm:Finset (Equiv.Perm (Fin (1+s)))) ⊆ Finset.univ:=
  Finset.subset_univ _
 rw[<-Finset.sum_subset hS]
 .rw[Finset.sum_image (fun a _ b _ h=>Rf h)]
  simp_rw[Q8]
  rw[Fin.sum_univ_eq_sum_range (fun j=>AlR.coeff j*XB.coeff 0 ^ j*XB.coeff 1 ^ (s-j)) (s+1)]
 .intro σ _ hnot
  apply P9 σ
  intro j hj
  exact hnot (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,hj.symm⟩)
def BK3 {A:Type*} [CommRing A] (S:Nd A) (r:ℕ):Prop:=
 ∀ a b,a+b<r ->(S.coeff b).coeff a=0
lemma Mt0 {A:Type*} [CommRing A] (S:Nd A):BK3 S 0:=by
 intro a b hab;omega
lemma JiZ {A:Type*} [CommRing A] (r:ℕ):BK3 (0:Nd A) r:=by
 intro a b _;simp
lemma Mty {A:Type*} [CommRing A] {S:Nd A} {r1 r2:ℕ}
  (h:r1<=r2) (hS:BK3 S r2):BK3 S r1:=
 fun a b hab=>hS a b (lt_of_lt_of_le hab h)
lemma IAf {A:Type*} [CommRing A] {S1 S2:Nd A} {r:ℕ}
  (h1:BK3 S1 r) (h2:BK3 S2 r):BK3 (S1+S2) r:=by
 intro a b hab
 rw[Polynomial.coeff_add,Polynomial.coeff_add,h1 a b hab,h2 a b hab,add_zero]
lemma u6N {A α:Type*} [CommRing A] (T:Finset α) (f:α ->Nd A) (r:ℕ)
  (hf:∀ x∈T,BK3 (f x) r):BK3 (∑ x∈T,f x) r:=by
 classical
 induction T using Finset.induction_on with
 | empty=>simp[JiZ]
 | insert a s ha ih=>
   rw[Finset.sum_insert ha]
   exact IAf (hf a (Finset.mem_insert_self a s))
    (ih fun x hx=>hf x (Finset.mem_insert_of_mem hx))
lemma u6M {A:Type*} [CommRing A] {S1 S2:Nd A} {r1 r2:ℕ}
  (h1:BK3 S1 r1) (h2:BK3 S2 r2):BK3 (S1*S2) (r1+r2):=by
 intro a b hab
 rw[Polynomial.coeff_mul,udi]
 apply Finset.sum_eq_zero;intro xy hxy
 have W2:xy.1+xy.2=b:=Finset.mem_antidiagonal.mp hxy
 rw[Polynomial.coeff_mul]
 apply Finset.sum_eq_zero;intro uv huv
 have W1:uv.1+uv.2=a:=Finset.mem_antidiagonal.mp huv
 by_cases EeG:uv.1+xy.1<r1
 .rw[h1 uv.1 xy.1 EeG,zero_mul]
 .rw[h2 uv.2 xy.2 (by omega),mul_zero]
lemma G1e {A:Type*} [CommRing A] {S:Nd A} {r:ℕ}
  (hS:BK3 S r) (n:ℕ):BK3 (S ^ n) (n*r):=by
 induction n with
 | zero=>simp[Mt0]
 | succ n ih=>
   rw[pow_succ,Nat.succ_mul]
   exact u6M ih hS
lemma u6L {A:Type*} [CommRing A] (c:A) {S:Nd A} {r:ℕ}
  (hS:BK3 S r):BK3 (Polynomial.C (Polynomial.C c)*S) r:=by
 simpa using u6M (Mt0 (Polynomial.C (Polynomial.C c))) hS
lemma RjS {A:Type*} [CommRing A]:BK3 (Polynomial.C (Polynomial.X ^ 2):Nd A) 2:=by
 intro a b hab
 by_cases hb:b=0
 .subst hb
  rw[Polynomial.coeff_C,if_pos rfl,Polynomial.coeff_X_pow]
  simp[show a≠2 by omega]
 .rw[Polynomial.coeff_C,if_neg hb,Polynomial.coeff_zero]
lemma RjT {A:Type*} [CommRing A]:BK3 (Polynomial.X ^ 2:Nd A) 2:=by
 intro a b hab
 rw[Polynomial.coeff_X_pow]
 split_ifs with hb
 .omega
 .simp
def B86 {A:Type*} [CommRing A] (H:AHu A) (d:ℕ):Prop:=
 ∀ p q j,(((H.coeff p).coeff q).coeff j)≠0 ->j<=2*p+d
lemma GAW {A:Type*} [CommRing A] (c:A):B86 (YS c) 0:=by
 intro p q j hnz
 unfold YS at hnz
 by_cases hp:p=0<;>by_cases hq:q=0<;>by_cases hj:j=0<;>
  simp_all [Polynomial.coeff_C]
lemma M2w {A:Type*} [CommRing A]:B86 (AkW (A:=A)) 0:=by
 intro p q j hnz
 unfold AkW at hnz
 rw[Polynomial.coeff_X] at hnz
 split_ifs at hnz with hp
 .subst hp
  by_cases hq:q=0<;>by_cases hj:j=0<;>simp_all [Polynomial.coeff_one]
 .simp at hnz
lemma M2x {A:Type*} [CommRing A]:B86 (Ahq (A:=A)) 0:=by
 intro p q j hnz
 unfold Ahq at hnz
 by_cases hp:p=0
 .subst hp
  rw[Polynomial.coeff_C,if_pos rfl,Polynomial.coeff_X] at hnz
  split_ifs at hnz with hq
  .by_cases hj:j=0<;>simp_all [Polynomial.coeff_one]
  .simp at hnz
 .rw[Polynomial.coeff_C,if_neg hp] at hnz;simp at hnz
lemma Jq7 {A:Type*} [CommRing A]:B86 (Afd (A:=A)) 1:=by
 intro p q j hnz
 unfold Afd at hnz
 by_cases hp:p=0
 .subst hp;rw[Polynomial.coeff_C,if_pos rfl] at hnz
  by_cases hq:q=0
  .subst hq;rw[Polynomial.coeff_C,if_pos rfl,Polynomial.coeff_X] at hnz
   split_ifs at hnz with hj<;>[omega;simp at hnz]
  .rw[Polynomial.coeff_C,if_neg hq] at hnz;simp at hnz
 .rw[Polynomial.coeff_C,if_neg hp] at hnz;simp at hnz
lemma Jq8 {A:Type*} [CommRing A] {H:AHu A} {d1 d2:ℕ}
  (hd:d1<=d2) (hH:B86 H d1):B86 H d2:=
 fun p q j hnz=>(hH p q j hnz).trans (by omega)
lemma GAV {A:Type*} [CommRing A] {H1 H2:AHu A} {d:ℕ}
  (h1:B86 H1 d) (h2:B86 H2 d):B86 (H1+H2) d:=by
 intro p q j hnz
 rw[Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_add] at hnz
 by_cases c1:((H1.coeff p).coeff q).coeff j=0
 .apply h2 p q j;simpa [c1] using hnz
 .exact h1 p q j c1
lemma u8L {A:Type*} [CommRing A] {H1 H2:AHu A} {d1 d2:ℕ}
  (h1:B86 H1 d1) (h2:B86 H2 d2):B86 (H1*H2) (d1+d2):=by
 intro p q j hnz
 rw[Polynomial.coeff_mul,udi,udi] at hnz
 obtain ⟨pp,hpp,hne1⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
 have Vq:pp.1+pp.2=p:=Finset.mem_antidiagonal.mp hpp
 rw[Polynomial.coeff_mul,udi] at hne1
 obtain ⟨qq,_,EMy⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne1
 rw[Polynomial.coeff_mul] at EMy
 obtain ⟨jj,hjj,D7L⟩:=Finset.exists_ne_zero_of_sum_ne_zero EMy
 have Vn:jj.1+jj.2=j:=Finset.mem_antidiagonal.mp hjj
 have TH:((H1.coeff pp.1).coeff qq.1).coeff jj.1≠0:=left_ne_zero_of_mul D7L
 have TR:((H2.coeff pp.2).coeff qq.2).coeff jj.2≠0:=right_ne_zero_of_mul D7L
 have hb1:=h1 pp.1 qq.1 jj.1 TH
 have hb2:=h2 pp.2 qq.2 jj.2 TR
 omega
lemma GAX {A:Type*} [CommRing A] {H:AHu A} {d:ℕ}
  (hH:B86 H d) (n:ℕ):B86 (H ^ n) (n*d):=by
 induction n with
 | zero=>
   rw[pow_zero,Nat.zero_mul]
   simpa [YS] using GAW (1:A)
 | succ n ih=>
   rw[pow_succ,Nat.succ_mul]
   exact u8L ih hH
lemma ShA {A:Type*} [CommRing A]:B86 (localU (A:=A)) 0:=by
 unfold localU
 apply GAV
 .simpa using GAX (M2x (A:=A)) 2
 .intro p q j hnz
  have hmul:=u8L (M2w (A:=A)) (GAX (Jq7 (A:=A)) 2)
  have A2R:(((AkW (A:=A)*Afd ^ 2).coeff p).coeff q).coeff j=
    if p=1/\q=0/\j=2 then 1 else 0:=by
   unfold AkW Afd
   rw[<-map_pow,<-map_pow]
   cases p with
   | zero=>simp[Polynomial.coeff_X_mul_zero]
   | succ p'=>
     rw[Polynomial.coeff_X_mul]
     by_cases hp:p'=0
     .subst hp
      simp only[Nat.reduceEqDiff,↓reduceIte,true_and,Polynomial.coeff_C_zero,
       Polynomial.coeff_C,Polynomial.coeff_X_pow]
      by_cases hq:q=0
      .subst hq;simp only[↓reduceIte,true_and];by_cases hj:j=2<;>simp[hj,eq_comm]
      .simp[hq]
     .have hp1:p'+1≠1:=by omega
      simp only[hp,hp1,↓reduceIte,false_and,Polynomial.coeff_C,Polynomial.coeff_zero]
  rw[A2R] at hnz
  split_ifs at hnz with h
  .omega
  .exact absurd rfl hnz
lemma ShB {A α:Type*} [CommRing A] (T:Finset α) (f:α ->AHu A) (d:ℕ)
  (hf:∀ x∈T,B86 (f x) d):B86 (∑ x∈T,f x) d:=by
 classical
 induction T using Finset.induction_on with
 | empty=>intro p q j hnz;simp at hnz
 | insert a s ha ih=>
   rw[Finset.sum_insert ha]
   exact GAV (hf a (Finset.mem_insert_self a s))
    (ih fun x hx=>hf x (Finset.mem_insert_of_mem hx))
lemma Sg9 {A:Type*} [CommRing A] (x0 y0:A) (e:ℕ × ℕ × ℕ × ℕ):
  B86 (udF x0 y0 e) (e.1+e.2.1):=by
 unfold udF
 have h1:B86 (Afd (A:=A) ^ e.1) e.1:=by simpa using GAX Jq7 e.1
 have h2:B86 ((YS y0+YS x0*Afd+Ahq) ^ e.2.1) e.2.1:=by
  have ATm:B86 (YS y0+YS x0*Afd+Ahq) 1:=by
   apply GAV
   .apply GAV (Jq8 (by omega) (GAW y0))
    simpa using u8L (GAW x0) Jq7
   .exact Jq8 (by omega) M2x
  simpa using GAX ATm e.2.1
 have h3:B86 ((YS (x0 ^ 2)+AkW) ^ e.2.2.2) 0:=by
  simpa using GAX (GAV (GAW _) M2w) e.2.2.2
 have h4:B86 ((YS (y0 ^ 2)+localU) ^ e.2.2.1) 0:=by
  simpa using GAX (GAV (GAW _) ShA) e.2.2.1
 simpa using u8L (u8L (u8L h1 h2) h3) h4
private lemma Ua {K:Type*} [Field K] (c v s:K) (hs:s≠0) (p j:ℕ)
  (hj:j<=2*p+1):
  c*s ^ (2*p+1-j)*v ^ j=s*(c*(v ^ j/s ^ j)*(s ^ 2) ^ p):=by
 have BUH:s ^ (2*p+1-j)*s ^ j=s*(s ^ 2) ^ p:=by
  rw[<-pow_mul,<-pow_succ',<-pow_add];congr 1;omega
 have P8:s ^ j≠0:=pow_ne_zero j hs
 apply mul_right_cancel₀ P8
 calc
  c*s ^ (2*p+1-j)*v ^ j*s ^ j
   =c*v ^ j*(s ^ (2*p+1-j)*s ^ j):=by ring
  _=c*v ^ j*(s*(s ^ 2) ^ p):=by rw[BUH]
  _=s*(c*(v ^ j/s ^ j*s ^ j)*(s ^ 2) ^ p):=by rw[div_mul_cancel₀ _ P8];ring
  _=s*(c*(v ^ j/s ^ j)*(s ^ 2) ^ p)*s ^ j:=by ring
private lemma UR {K:Type*} [Field K] (s v f0 f1:K) (hs:s≠0):
  s*(f0+f1*(v/s))=v*f1+s*f0:=by
 calc
  s*(f0+f1*(v/s))
   =f1*(v/s*s)+s*f0:=by ring
  _=v*f1+s*f0:=by rw[div_mul_cancel₀ _ hs];ring
private lemma P7 {R:Type*} [CommRing R] (h2:(2:R)=0) (u v:R):
  (u+v) ^ 2=u ^ 2+v ^ 2:=by
 linear_combination u*v*h2
private lemma Uo {R:Type*} [CommRing R] (h2:(2:R)=0) (y0 x0 v rvs:R):
  y0+x0*rvs=(v+y0)+(v+x0*rvs):=by
 linear_combination -v*h2
private noncomputable def K6 {K:Type*} [Field K] (ι:Nd (Polynomial F)→+*K):
  AHu (Polynomial F)→+*K:=
 Polynomial.eval₂RingHom
  (Polynomial.eval₂RingHom
   (Polynomial.eval₂RingHom (ι.comp (Polynomial.C.comp Polynomial.C))
    (ι Polynomial.X/ι (Polynomial.C Polynomial.X)))
   (0:K))
  (ι (Polynomial.C (Polynomial.X ^ 2)))
private noncomputable def K8 {K:Type*} [Field K] (ι:Nd (Polynomial F)→+*K)
  (x0:F) (y0:Polynomial F):Wa (Polynomial F)→+*K:=
 Polynomial.eval₂RingHom (ι.comp (uiq x0 y0))
  (ι Polynomial.X/ι (Polynomial.C Polynomial.X))
private noncomputable def Lg (K4:AHu (Polynomial F)):Nd (Polynomial F):=
 ∑ p∈K4.support,∑ j∈((K4.coeff p).coeff 0).support,
  Polynomial.C (Polynomial.C (((K4.coeff p).coeff 0).coeff j))*
   Polynomial.C (Polynomial.X ^ (2*p+1-j))*Polynomial.X ^ j
private lemma N8 {K:Type*} [Field K] (ι:Nd (Polynomial F)→+*K)
  (c:Polynomial F):K6 ι (YS c)=ι (Polynomial.C (Polynomial.C c)):=by
 simp only[K6,YS,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply]
private lemma N9 {K:Type*} [Field K] (ι:Nd (Polynomial F)→+*K):
  K6 ι Afd=ι Polynomial.X/ι (Polynomial.C Polynomial.X):=by
 simp only[K6,Afd,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]
private lemma Nn {K:Type*} [Field K] (ι:Nd (Polynomial F)→+*K):
  K6 ι Ahq=0:=by
 simp only[K6,Ahq,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]
private lemma NL {K:Type*} [Field K] (ι:Nd (Polynomial F)→+*K):
  K6 ι AkW=ι (Polynomial.C (Polynomial.X ^ 2)):=by
 simp only[K6,AkW,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
private lemma Uk {K:Type*} [Field K] (ι:Nd (Polynomial F)→+*K)
  (K7:ι (Polynomial.C Polynomial.X)≠0):
  K6 ι localU=ι (Polynomial.X ^ 2):=by
 unfold localU
 rw[map_add,map_pow,map_mul,map_pow,Nn,NL,N9]
 simp only[zero_pow (by norm_num:2≠0),zero_add,div_pow,map_pow]
 exact mul_div_cancel₀ _ (pow_ne_zero 2 K7)
private lemma Uj {K:Type*} [Field K] [CharP K 2]
  (ι:Nd (Polynomial F)→+*K) (K7:ι (Polynomial.C Polynomial.X)≠0)
  (x0:F) (y0:Polynomial F) (e:ℕ × ℕ × ℕ × ℕ):
  K6 ι (udF (C x0) y0 e)=K8 ι x0 y0 (ucS e):=by
 have h2K:(2:K)=0:=CharTwo.two_eq_zero
 rcases e with ⟨k1,r1,b1,a1⟩
 unfold udF ucS
 simp only[map_mul,map_pow,map_add,N9,N8,Nn,NL,
  Uk ι K7,add_zero]
 have MP:K8 ι x0 y0 cR=ι Polynomial.X/ι (Polynomial.C Polynomial.X):=by
  simp only[K8,cR,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
 have MT:K8 ι x0 y0 cX=ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0))):=by
  unfold K8 cX
  rw[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,ICB]
 have MZ:K8 ι x0 y0 cY=ι (Polynomial.X+Polynomial.C (Polynomial.C y0)):=by
  unfold K8 cY
  rw[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,ICC]
 rw[MP,MT,MZ]
 have Ls:∀ u v:K,(u+v) ^ 2=u ^ 2+v ^ 2:=P7 h2K
 have hX2:ι (Polynomial.C (Polynomial.C (C x0))) ^ 2+ι (Polynomial.C Polynomial.X) ^ 2=
   ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0))) ^ 2:=by
  rw[Polynomial.C_add,map_add,Ls,add_comm]
 have hY2:ι (Polynomial.C (Polynomial.C y0)) ^ 2+ι Polynomial.X ^ 2=
   ι (Polynomial.X+Polynomial.C (Polynomial.C y0)) ^ 2:=by
  rw[map_add,Ls,add_comm]
 have Gpu:ι (Polynomial.C (Polynomial.C y0))+
   ι (Polynomial.C (Polynomial.C (C x0)))*(ι Polynomial.X/ι (Polynomial.C Polynomial.X))=
   ι (Polynomial.X+Polynomial.C (Polynomial.C y0))+
    ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0)))*
     (ι Polynomial.X/ι (Polynomial.C Polynomial.X)):=by
  rw[Polynomial.C_add,map_add,map_add,add_mul]
  rw[mul_div_cancel₀ _ K7]
  exact Uo h2K _ _ (ι Polynomial.X) (ι Polynomial.X/ι (Polynomial.C Polynomial.X))
 rw[hX2,hY2,Gpu]
private lemma U6 {K:Type*} [Field K]
  (ι:Nd (Polynomial F)→+*K) (K7:ι (Polynomial.C Polynomial.X)≠0)
  (x0:F) (y0:Polynomial F) (XB:Wa (Polynomial F)) (Ln:XB.natDegree<=1):
  ι (Polynomial.C Polynomial.X)*K8 ι x0 y0 XB=
   ι (Polynomial.X*AaO (XB.coeff 1) x0 y0+
    Polynomial.C Polynomial.X*AaO (XB.coeff 0) x0 y0):=by
 have EZq:XB=Polynomial.C (XB.coeff 0)+Polynomial.C (XB.coeff 1)*Polynomial.X:=by
  ext m
  cases m with
  | zero=>simp
  | succ m'=>
    cases m' with
    | zero=>simp
    | succ m''=>
      have hlt:XB.natDegree<m''.succ.succ:=lt_of_le_of_lt Ln (by omega)
      rw[Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      simp[Polynomial.coeff_mul_X]
 conv_lhs=>rw[EZq]
 simp only[K8,map_add,map_mul,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
  Polynomial.eval₂_X,RingHom.comp_apply,u0S]
 exact UR (ι (Polynomial.C Polynomial.X)) (ι Polynomial.X)
  (ι (AaO (XB.coeff 0) x0 y0)) (ι (AaO (XB.coeff 1) x0 y0)) K7
private lemma Ud {K:Type*} [Field K]
  (ι:Nd (Polynomial F)→+*K) (K7:ι (Polynomial.C Polynomial.X)≠0)
  (K4:AHu (Polynomial F)) (LI:B86 K4 1):
  ι (Lg K4)=ι (Polynomial.C Polynomial.X)*K6 ι K4:=by
 have Qv:K6 ι K4=
   ∑ p∈K4.support,∑ j∈((K4.coeff p).coeff 0).support,
    ι (Polynomial.C (Polynomial.C (((K4.coeff p).coeff 0).coeff j)))*
     (ι Polynomial.X/ι (Polynomial.C Polynomial.X)) ^ j*
     ι (Polynomial.C (Polynomial.X ^ 2)) ^ p:=by
  unfold K6
  change Polynomial.eval₂ _ _ K4=_
  rw[Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  apply Finset.sum_congr rfl;intro p _
  change Polynomial.eval₂ _ (0:K) (K4.coeff p)*_=_
  rw[Polynomial.eval₂_at_zero]
  change Polynomial.eval₂ _ (ι Polynomial.X/ι (Polynomial.C Polynomial.X)) ((K4.coeff p).coeff 0)*_=_
  rw[Polynomial.eval₂_eq_sum,Polynomial.sum_def,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro j _
  rfl
 rw[Qv,Finset.mul_sum]
 unfold Lg;rw[map_sum]
 apply Finset.sum_congr rfl;intro p _
 rw[map_sum,Finset.mul_sum]
 apply Finset.sum_congr rfl;intro j hj
 have LP:((K4.coeff p).coeff 0).coeff j≠0:=Polynomial.mem_support_iff.mp hj
 have F1p:j<=2*p+1:=LI p 0 j LP
 have hC2:ι (Polynomial.C (Polynomial.X ^ 2))=ι (Polynomial.C Polynomial.X) ^ 2:=by
  rw[<-map_pow,Polynomial.C_pow]
 have Us:ι (Polynomial.C (Polynomial.X ^ (2*p+1-j)))=
   ι (Polynomial.C Polynomial.X) ^ (2*p+1-j):=by
  rw[<-map_pow,Polynomial.C_pow]
 rw[map_mul,map_mul,Us,map_pow,hC2,div_pow]
 exact Ua (ι (Polynomial.C (Polynomial.C (((K4.coeff p).coeff 0).coeff j))))
  (ι Polynomial.X) (ι (Polynomial.C Polynomial.X)) K7 p j F1p
private lemma Tu {k:ℕ} (K4:AHu (Polynomial F))
  (LI:B86 K4 1) (Amv:AHM K4 k):
  BK3 (Lg K4) (2*k+1):=by
 unfold Lg
 apply u6N;intro p _
 apply u6N;intro j hj
 have LP:((K4.coeff p).coeff 0).coeff j≠0:=Polynomial.mem_support_iff.mp hj
 have F1p:j<=2*p+1:=LI p 0 j LP
 have WC:k<=p:=by
  by_contra hlt
  have h0:=Amv p 0 (by omega)
  exact LP (by rw[show (K4.coeff p).coeff 0=0 from h0,Polynomial.coeff_zero])
 rw[mul_assoc]
 apply u6L
 have Axc:BK3 (Polynomial.C (Polynomial.X ^ (2*p+1-j))*Polynomial.X ^ j:Nd (Polynomial F))
   ((2*p+1-j)+j):=by
  apply u6M
  .intro a b hab
   by_cases hb:b=0
   .subst hb;rw[Polynomial.coeff_C,if_pos rfl,Polynomial.coeff_X_pow]
    simp[show a≠2*p+1-j by omega]
   .rw[Polynomial.coeff_C,if_neg hb,Polynomial.coeff_zero]
  .intro a b hab
   rw[Polynomial.coeff_X_pow]
   split_ifs with hb
   .omega
   .simp
 exact Mty (by omega) Axc
private lemma Ug (e:ℕ × ℕ × ℕ × ℕ):
  (ucS (A:=Polynomial F) e).natDegree<=e.1+e.2.1:=by
 unfold ucS cR cY cX
 refine Polynomial.natDegree_mul_le.trans ?_
 have hb:((Polynomial.C Polynomial.X ^ 2:Wa (Polynomial F)) ^ e.2.2.1).natDegree=0:=by
  rw[<-map_pow,<-map_pow,Polynomial.natDegree_C]
 rw[hb,add_zero]
 refine Polynomial.natDegree_mul_le.trans ?_
 have ha:((Polynomial.C (Polynomial.C Polynomial.X) ^ 2:Wa (Polynomial F)) ^ e.2.2.2).natDegree=0:=by
  rw[<-map_pow,<-map_pow,Polynomial.natDegree_C]
 rw[ha,add_zero]
 have hmul:=Polynomial.natDegree_mul_le (p:=(Polynomial.X:Wa (Polynomial F)) ^ e.1)
  (q:=(Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X) ^ e.2.1)
 have hx:((Polynomial.X:Wa (Polynomial F)) ^ e.1).natDegree<=e.1:=
  Polynomial.natDegree_X_pow_le _
 have ASi:(Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X:
   Wa (Polynomial F)).natDegree<=1:=by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact Polynomial.natDegree_mul_le.trans (by simp)
 have hp:((Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X:
   Wa (Polynomial F)) ^ e.2.1).natDegree<=e.2.1:=
  Polynomial.natDegree_pow_le.trans (by nlinarith)
 omega
private lemma U4 {K:Type*} [Field K] [CharP K 2]
  (ι:Nd (Polynomial F)→+*K) (K9:Function.Injective ι)
  {wY Mg k:ℕ} (hwY:0<wY)
  (x0:F) (y0:Polynomial F)
  (WZ:UK wY Mg 1 ->Polynomial F)
  (Amv:AHM (∑ e:UK wY Mg 1,YS (WZ e)*udF (C x0) y0 e.1) k):
  let XB:Wa (Polynomial F):=∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1
  let K3:=AaO (XB.coeff 0) x0 y0
  let K2:=AaO (XB.coeff 1) x0 y0
  BK3 (Polynomial.X*K2+Polynomial.C Polynomial.X*K3) (2*k+1):=by
 classical
 intro XB K3 K2
 have SF:(Polynomial.C Polynomial.X:Nd (Polynomial F))≠0:=by
  intro h0;exact Polynomial.X_ne_zero (Polynomial.C_eq_zero.mp h0)
 have K7:ι (Polynomial.C Polynomial.X)≠0:=by
  intro h0;exact SF (K9 (by rw[map_zero];exact h0))
 set K4:AHu (Polynomial F):=∑ e:UK wY Mg 1,YS (WZ e)*udF (C x0) y0 e.1
 have Q1:K6 ι K4=K8 ι x0 y0 XB:=by
  dsimp only[K4,XB]
  rw[map_sum,map_sum]
  apply Finset.sum_congr rfl;intro e _
  rw[map_mul,map_mul,N8,Uj ι K7 x0 y0 e.1]
  have T4:K8 ι x0 y0 (cC (WZ e))=ι (Polynomial.C (Polynomial.C (WZ e))):=by
   unfold K8 cC
   rw[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,u7h]
  rw[T4]
 have Ln:XB.natDegree<=1:=by
  dsimp only[XB]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e _=>?_)
  dsimp only[Function.comp_apply]
  have AEr:=(uew wY Mg 1 hwY e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1:(cC (WZ e)).natDegree=0:=by unfold cC;simp
  have h2:=Ug (F:=F) e.1
  omega
 have LI:B86 K4 1:=by
  apply ShB;intro e _
  have AEr:=(uew wY Mg 1 hwY e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  have h1:=u8L (GAW (WZ e)) (Sg9 (C x0) y0 e.1)
  rw[zero_add] at h1
  exact Jq8 AEr.2.1 h1
 have To:=U6 ι K7 x0 y0 XB Ln
 have T9:=Ud ι K7 K4 LI
 have TT:Polynomial.X*K2+Polynomial.C Polynomial.X*K3=Lg K4:=
  K9 (by rw[<-To,<-Q1,T9])
 rw[TT]
 exact Tu K4 LI Amv
theorem Mtz {wY Mg k:ℕ} (hwY:0<wY)
  (x0:F) (y0:Polynomial F)
  (WZ:UK wY Mg 1 ->Polynomial F)
  (Amv:AHM (∑ e:UK wY Mg 1,YS (WZ e)*udF (C x0) y0 e.1) k):
  let XB:Wa (Polynomial F):=∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1
  let K3:=AaO (XB.coeff 0) x0 y0
  let K2:=AaO (XB.coeff 1) x0 y0
  BK3 (Polynomial.X*K2+Polynomial.C Polynomial.X*K3) (2*k+1):=by
 let K:=FractionRing (Nd (Polynomial F))
 let ι:Nd (Polynomial F)→+*K:=algebraMap (Nd (Polynomial F)) K
 have K9:Function.Injective ι:=IsFractionRing.injective (Nd (Polynomial F)) K
 haveI:CharP K 2:=charP_of_injective_ringHom K9 2
 exact U4 ι K9 hwY x0 y0 WZ Amv
theorem G1f {wY Mg k:ℕ} (hwY:0<wY)
  (x0:F) (y0:Polynomial F)
  (WZ:UK wY Mg 1 ->Polynomial F)
  (Amv:AHM (∑ e:UK wY Mg 1,YS (WZ e)*udF (C x0) y0 e.1) k):
  let XB:Wa (Polynomial F):=∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1
  BK3 (AaO (XB.coeff 0) x0 y0) (2*k-1)/\
  BK3 (AaO (XB.coeff 1) x0 y0) (2*k-1):=by
 intro XB
 let alg:Polynomial F→+*RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 have DPQ:Function.Injective alg:=IsFractionRing.injective (Polynomial F) (RatFunc F)
 haveI:CharP (RatFunc F) 2:=charP_of_injective_ringHom DPQ 2
 let mapL:AHu (Polynomial F)→+*AHu (RatFunc F):=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom alg))
 have Qn:AHM (∑ e:UK wY Mg 1,
   YS (alg (WZ e))*udF (alg (C x0)) (alg y0) e.1) k:=by
  have Q7:mapL (∑ e:UK wY Mg 1,YS (WZ e)*udF (C x0) y0 e.1)=
    ∑ e:UK wY Mg 1,YS (alg (WZ e))*udF (alg (C x0)) (alg y0) e.1:=by
   rw[map_sum]
   apply Finset.sum_congr rfl;intro e _
   rw[map_mul];congr 1
   .unfold YS;simp[mapL]
   .unfold udF localU Afd Ahq AkW YS
    simp[mapL,map_mul,map_pow,map_add]
  intro p q hpq
  rw[<-Q7]
  unfold AVm mapL
  simp only[Polynomial.coe_mapRingHom,Polynomial.coeff_map]
  rw[show ((∑ e:UK wY Mg 1,YS (WZ e)*udF (C x0) y0 e.1).coeff p).coeff q=0
   from Amv p q hpq,Polynomial.map_zero]
 have On:=ucn.G2T (F:=RatFunc F) hwY (alg (C x0)) (alg y0)
  (fun e=>alg (WZ e)) Qn
 have N7:∀ r:ℕ,
   CLw (AaO (XB.coeff r) x0 y0)=
    VZ (alg (C x0)) (alg y0)
     ((∑ e:UK wY Mg 1,cC (alg (WZ e))*ucS e.1).coeff r):=by
  intro r
  have SW:AZy XB=∑ e:UK wY Mg 1,cC (alg (WZ e))*ucS e.1:=by
   dsimp only[XB]
   rw[map_sum]
   apply Finset.sum_congr rfl;intro e _
   rw[map_mul];congr 1
   .unfold cC AZy CLw
    simp only[Polynomial.coe_mapRingHom,Polynomial.map_C]
    rfl
   .unfold ucS cR cY cX AZy CLw
    simp only[Polynomial.coe_mapRingHom,Polynomial.map_mul,Polynomial.map_pow,
     Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  have Q6:CLw (XB.coeff r)=
    (∑ e:UK wY Mg 1,cC (alg (WZ e))*ucS e.1).coeff r:=by
   rw[<-SW];simp[AZy]
  rw[<-Q6]
  generalize XB.coeff r=Q
  have GYW:(Polynomial.mapRingHom alg).comp (Polynomial.compRingHom (Polynomial.X+Polynomial.C (Polynomial.C x0)))=
    (Polynomial.compRingHom (Polynomial.C (alg (Polynomial.C x0))+Polynomial.X)).comp (Polynomial.mapRingHom alg):=by
   apply RingHom.ext;intro p
   simp only[RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.coe_compRingHom,
    Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,add_comm]
  unfold AaO Polynomial.Bivariate.shift VZ CLw
  simp only[Polynomial.coe_mapRingHom,Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,
   Polynomial.map_C,Polynomial.map_map]
  rw[GYW,add_comm (Polynomial.C (Polynomial.C (alg y0))) Polynomial.X]
  simp only[Polynomial.coe_compRingHom,Polynomial.C_comp,Polynomial.map_C]
  rfl
 constructor
 .intro a b hab
  have h0:=On.1 a b hab
  rw[<-N7 0] at h0
  simp only[CLw,Polynomial.coe_mapRingHom,Polynomial.coeff_map] at h0
  exact DPQ (h0.trans (map_zero alg).symm)
 .intro a b hab
  have h0:=On.2 a b hab
  rw[<-N7 1] at h0
  simp only[CLw,Polynomial.coe_mapRingHom,Polynomial.coeff_map] at h0
  exact DPQ (h0.trans (map_zero alg).symm)
noncomputable def uio (K3 K2:Nd (Polynomial F)) (s:ℕ)
  (e:ℕ × ℕ × ℕ × ℕ):Nd (Polynomial F):=
 let (q,j,a,b):=e
 (Polynomial.X*K2+Polynomial.C Polynomial.X*K3) ^ q*
  K3 ^ j*K2 ^ (s-q-j)*(Polynomial.C (Polynomial.X ^ 2)) ^ a*(Polynomial.X ^ 2) ^ b
lemma Mtx (K3 K2:Nd (Polynomial F)) (k m s q j a b:ℕ)
  (hqs:q+j<=s) (hge:m<=q+a+b)
  (hW:BK3 (Polynomial.X*K2+Polynomial.C Polynomial.X*K3) (2*k+1))
  (h0:BK3 K3 (2*k-1)) (h1:BK3 K2 (2*k-1)):
  BK3 (uio K3 K2 s (q,j,a,b))
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 unfold uio
 have hp1:=G1e hW q
 have hp2:=G1e h0 j
 have hp3:=G1e h1 (s-q-j)
 have V2:=G1e (RjS (A:=Polynomial F)) a
 have V3:=G1e (RjT (A:=Polynomial F)) b
 have BCl:=u6M (u6M (u6M (u6M hp1 hp2) hp3) V2) V3
 apply Mty _ BCl
 split_ifs with hk0
 .subst hk0;simp only[Nat.mul_zero,Nat.zero_add,mul_one,Nat.zero_sub,mul_zero,add_zero]
  omega
 .have h2k:2*k+1=(2*k-1)+2:=by omega
  have Bko:q*(2*k+1)+j*(2*k-1)+(s-q-j)*(2*k-1)+a*2+b*2=
    2*(q+a+b)+s*(2*k-1):=by
   have Mx:q+j+(s-q-j)=s:=by omega
   rw[h2k]
   calc
    q*((2*k-1)+2)+j*(2*k-1)+(s-q-j)*(2*k-1)+a*2+b*2
     =2*(q+a+b)+(q+j+(s-q-j))*(2*k-1):=by ring
    _=2*(q+a+b)+s*(2*k-1):=by rw[Mx]
  rw[Bko]
  omega
private lemma Um {R:Type*} [CommRing R] (h2:(2:R)=0) (v s s0 s1:R):
  s ^ 2*s0 ^ 2=v ^ 2*s1 ^ 2+(v*s1+s*s0) ^ 2:=by
 linear_combination -(v*s1*s*s0+v ^ 2*s1 ^ 2)*h2
private lemma Un {R:Type*} [CommRing R] (W s0 s1 x2 y2:R)
  (q j2 a b t:ℕ) (hid:x2*s0 ^ 2=y2*s1 ^ 2+W ^ 2):
  W ^ q*s0 ^ (j2+2)*s1 ^ t*x2 ^ (a+1)*y2 ^ b=
   W ^ q*s0 ^ j2*s1 ^ (t+2)*x2 ^ a*y2 ^ (b+1)+
   W ^ (q+2)*s0 ^ j2*s1 ^ t*x2 ^ a*y2 ^ b:=by
 rw[pow_add s0 j2 2,pow_succ x2 a,pow_add s1 t 2,pow_succ y2 b,pow_add W q 2]
 linear_combination (W ^ q*s0 ^ j2*s1 ^ t*x2 ^ a*y2 ^ b)*hid
lemma SBk (K3 K2:Nd (Polynomial F)) (s q j a b:ℕ)
  (hqs:q+j<=s) (hj:2<=j):
  uio K3 K2 s (q,j,a+1,b)=
   uio K3 K2 s (q,j-2,a,b+1)+
   uio K3 K2 s (q+2,j-2,a,b):=by
 unfold uio
 dsimp only
 have h2B:(2:Nd (Polynomial F))=0:=by
  have:(2:Polynomial F)=0:=by simp[CharTwo.two_eq_zero]
  rw[show (2:Nd (Polynomial F))=Polynomial.C (Polynomial.C (2:Polynomial F)) by
   rw[show (2:Nd (Polynomial F))=1+1 by norm_num,
    show (2:Polynomial F)=1+1 by norm_num,map_add,map_one,map_add,map_one],
   this,map_zero,map_zero]
 have hid:Polynomial.C (Polynomial.X ^ 2)*K3 ^ 2=
   Polynomial.X ^ 2*K2 ^ 2+(Polynomial.X*K2+Polynomial.C Polynomial.X*K3) ^ 2:=by
  rw[Polynomial.C_pow]
  exact Um h2B Polynomial.X (Polynomial.C Polynomial.X) K3 K2
 have Sn:K3 ^ j=K3 ^ (j-2+2):=congrArg (K3 ^ ·) (by omega)
 have Rt:s-q-(j-2)=(s-q-j)+2:=by omega
 have Q9:s-(q+2)-(j-2)=s-q-j:=by omega
 rw[Sn,Rt,Q9]
 exact Un (Polynomial.X*K2+Polynomial.C Polynomial.X*K3)
  K3 K2 (Polynomial.C (Polynomial.X ^ 2)) (Polynomial.X ^ 2) q (j-2) a b (s-q-j) hid
lemma IAg (K3 K2:Nd (Polynomial F))
  (k m s q j a b:ℕ) (hqs:q+j<=s)
  (hW:BK3 (Polynomial.X*K2+Polynomial.C Polynomial.X*K3) (2*k+1))
  (h0:BK3 K3 (2*k-1)) (h1:BK3 K2 (2*k-1)):
  BK3 (uio K3 K2 s (q,j,a,b) -
   ∑ idx:AAY m s,
    Polynomial.C (Polynomial.C ((ufB m s q j a b idx:ℕ):Polynomial F))*
     uio K3 K2 s idx.1)
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 induction a generalizing q j b with
 | zero=>
   by_cases hlt:q+0+b<m
   .have AEr:(q,j,0,b)∈uvv m s:=
     (ujg m s q j 0 b).mpr ⟨hqs,hlt,Or.inr rfl⟩
    have ACa:(∑ idx:AAY m s,
      Polynomial.C (Polynomial.C ((ufB m s q j 0 b idx:ℕ):Polynomial F))*
       uio K3 K2 s idx.1)=uio K3 K2 s (q,j,0,b):=by
     rw[Finset.sum_eq_single ⟨(q,j,0,b),AEr⟩]
     .simp[ufB]
     .intro idx _ UA
      have COk:idx.1≠(q,j,0,b):=fun h=>UA (Subtype.ext h)
      simp[ufB,COk]
     .intro h;exact absurd (Finset.mem_univ _) h
    rw[ACa,sub_self];exact JiZ _
   .have ACa:(∑ idx:AAY m s,
      Polynomial.C (Polynomial.C ((ufB m s q j 0 b idx:ℕ):Polynomial F))*
       uio K3 K2 s idx.1)=0:=by
     apply Finset.sum_eq_zero;intro idx _
     rcases idx with ⟨⟨q',j',a',b'⟩,CEo⟩
     have COk:(q',j',a',b')≠(q,j,0,b):=by
      intro h;simp only[Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl,rfl,rfl⟩
      have:=((ujg m s q' j' 0 b').mp CEo).2.1;omega
     simp[ufB,COk]
    rw[ACa,sub_zero]
    exact Mtx K3 K2 k m s q j 0 b hqs (by omega) hW h0 h1
 | succ a ih=>
   by_cases hge:m<=q+(a+1)+b
   .have ACa:(∑ idx:AAY m s,
      Polynomial.C (Polynomial.C ((ufB m s q j (a+1) b idx:ℕ):Polynomial F))*
       uio K3 K2 s idx.1)=0:=by
     apply Finset.sum_eq_zero;intro idx _
     simp[ufB,hge]
    rw[ACa,sub_zero]
    exact Mtx K3 K2 k m s q j (a+1) b hqs hge hW h0 h1
   .by_cases hj2:j<2
    .have AEr:(q,j,a+1,b)∈uvv m s:=
      (ujg m s q j (a+1) b).mpr ⟨hqs,by omega,Or.inl hj2⟩
     have ACa:(∑ idx:AAY m s,
       Polynomial.C (Polynomial.C ((ufB m s q j (a+1) b idx:ℕ):Polynomial F))*
        uio K3 K2 s idx.1)=uio K3 K2 s (q,j,a+1,b):=by
      rw[Finset.sum_eq_single ⟨(q,j,a+1,b),AEr⟩]
      .simp[ufB,hge,hj2]
      .intro idx _ UA
       have COk:idx.1≠(q,j,a+1,b):=fun h=>UA (Subtype.ext h)
       simp[ufB,hge,hj2,COk]
      .intro h;exact absurd (Finset.mem_univ _) h
     rw[ACa,sub_self];exact JiZ _
    .have A96:=SBk K3 K2 s q j a b hqs (by omega)
     have Ie6:(∑ idx:AAY m s,
       Polynomial.C (Polynomial.C ((ufB m s q j (a+1) b idx:ℕ):Polynomial F))*
        uio K3 K2 s idx.1)=
       (∑ idx:AAY m s,
        Polynomial.C (Polynomial.C ((ufB m s q (j-2) a (b+1) idx:ℕ):Polynomial F))*
         uio K3 K2 s idx.1)+
       (∑ idx:AAY m s,
        Polynomial.C (Polynomial.C ((ufB m s (q+2) (j-2) a b idx:ℕ):Polynomial F))*
         uio K3 K2 s idx.1):=by
      rw[<-Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro idx _
      simp only[ufB,hge,hj2,↓reduceIte,Nat.cast_add,map_add,add_mul]
     rw[A96,Ie6,show ∀ x1 x2 y1 y2:Nd (Polynomial F),
      (x1+x2)-(y1+y2)=(x1-y1)+(x2-y2) by intros;ring]
     exact IAf (ih q (j-2) (b+1) (by omega)) (ih (q+2) (j-2) b (by omega))
noncomputable def ur8 (K3 K2:Nd (Polynomial F)) (s:ℕ)
  (x0:F) (y0:Polynomial F) (e1 e2:ℕ × ℕ × ℕ × ℕ):Nd (Polynomial F):=
 let (k1,r1,b1,a1):=e1
 let (q2,j2,a2,b2):=e2
 ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
  Polynomial.C (Polynomial.C ((Nat.choose a1 a':Polynomial F)*((Polynomial.C x0) ^ 2) ^ (a1-a')*
   ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b'))))*
  (if r1=0 then
   uio K3 K2 s (q2,k1+j2,a'+a2,b'+b2)
   else
   Polynomial.C (Polynomial.C y0)*uio K3 K2 s (q2,k1+j2,a'+a2,b'+b2)+
   Polynomial.C (Polynomial.C (Polynomial.C x0))*uio K3 K2 s (q2,k1+1+j2,a'+a2,b'+b2)+
   uio K3 K2 s (q2+1,k1+j2,a'+a2,b'+b2))
private lemma UN {K:Type*} [Field K]
  (x y f0 f1:K) (hf1:f1≠0) (s q j a b:ℕ) (hqs:q+j<=s):
  (y*f1+x*f0) ^ q*f0 ^ j*f1 ^ (s-q-j)*(x ^ 2) ^ a*(y ^ 2) ^ b=
   f1 ^ s*((y+x*(f0/f1)) ^ q*(f0/f1) ^ j*(x ^ 2) ^ a*(y ^ 2) ^ b):=by
 have h1:y*f1+x*f0=f1*(y+x*(f0/f1)):=by field_simp[hf1]
 have h2:f1 ^ q*f1 ^ (s-q-j)*f1 ^ j=f1 ^ s:=by
  rw[<-pow_add,<-pow_add,show q+(s-q-j)+j=s by omega]
 rw[h1,mul_pow,div_pow,<-h2]
 field_simp[hf1]
private lemma Ul {K:Type*} [Field K]
  (c f0 f1:K) (hf1:f1≠0) (s j:ℕ) (hj:j<=s):
  c*f0 ^ j*f1 ^ (s-j)=f1 ^ s*(c*(f0 ^ j/f1 ^ j)):=by
 have BUH:f1 ^ (s-j)*f1 ^ j=f1 ^ s:=by rw[<-pow_add,Nat.sub_add_cancel hj]
 rw[<-BUH]
 field_simp[hf1]
private lemma Uc {K:Type*} [Field K] [CharP K 2]
  (ι:Nd (Polynomial F)→+*K) (K9:Function.Injective ι)
  {wY Mg W m s k:ℕ} (hwY:0<wY) (hs:1<=s)
  (x0:F) (y0:Polynomial F)
  (WZ:UK wY Mg 1 ->Polynomial F)
  (BCe:UK wY W s ->Polynomial F)
  (BIf:AAY (m-k) (s-1) ->Polynomial F)
  (hf1:(∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1).coeff 1≠0):
  let XB:Wa (Polynomial F):=∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1
  let AlR:Wa (Polynomial F):=∑ e:UK wY W s,cC (BCe e)*ucS e.1
  let K3:Nd (Polynomial F):=AaO (XB.coeff 0) x0 y0
  let K2:Nd (Polynomial F):=AaO (XB.coeff 1) x0 y0
  let M8:Nd (Polynomial F):=∑ e:UK wY W s,
   Polynomial.C (Polynomial.C (BCe e))*ur8 K3 K2 s x0 y0 e.1 (0,0,0,0)
  let M5:Nd (Polynomial F):=∑ b:AAY (m-k) (s-1),
   Polynomial.C (Polynomial.C (BIf b))*
    (∑ e1:UK wY Mg 1,
     Polynomial.C (Polynomial.C (WZ e1))*ur8 K3 K2 s x0 y0 e1.1 b.1)
  AaO (Polynomial.resultant XB AlR 1 s) x0 y0=M8-M5:=by
 classical
 intro XB AlR K3 K2 M8 M5
 have h2K:(2:K)=0:=CharTwo.two_eq_zero
 have Rv:K2≠0:=(u4k (XB.coeff 1) x0 y0).not.mpr hf1
 have M9:ι K2≠0:=fun h0=>Rv (K9 (by rw[map_zero];exact h0))
 let rK:K:=ι K3/ι K2
 let Ccm:AHu (Polynomial F)→+*K:=
  Polynomial.eval₂RingHom
   (Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (ι.comp (Polynomial.C.comp Polynomial.C)) rK)
    (ι Polynomial.X+ι (Polynomial.C Polynomial.X)*rK))
   (ι (Polynomial.C (Polynomial.X ^ 2)))
 have Md:∀ c:Polynomial F,Ccm (YS c)=ι (Polynomial.C (Polynomial.C c)):=fun c=>by
  simp[Ccm,YS]
 have Mo:Ccm Afd=rK:=by simp[Ccm,Afd]
 have Mr:Ccm Ahq=ι Polynomial.X+ι (Polynomial.C Polynomial.X)*rK:=by simp[Ccm,Ahq]
 have Mp:Ccm AkW=ι (Polynomial.C (Polynomial.X ^ 2)):=by simp[Ccm,AkW]
 have O2:Ccm localU=ι (Polynomial.X ^ 2):=by
  unfold localU
  rw[map_add,map_pow,map_mul,map_pow,Mr,Mp,Mo]
  have hsq:(ι Polynomial.X+ι (Polynomial.C Polynomial.X)*rK) ^ 2=
    ι (Polynomial.X ^ 2)+ι (Polynomial.C (Polynomial.X ^ 2))*rK ^ 2:=by
   have:ι (Polynomial.C Polynomial.X) ^ 2=ι (Polynomial.C (Polynomial.X ^ 2)):=by
    simp only[<-map_pow]
   calc
    (ι Polynomial.X+ι (Polynomial.C Polynomial.X)*rK) ^ 2
     =ι Polynomial.X ^ 2+2*(ι Polynomial.X*(ι (Polynomial.C Polynomial.X)*rK))+
       ι (Polynomial.C Polynomial.X) ^ 2*rK ^ 2:=by ring
    _=ι (Polynomial.X ^ 2)+ι (Polynomial.C (Polynomial.X ^ 2))*rK ^ 2:=by
       rw[h2K,this,<-map_pow];ring
  rw[hsq]
  have AyQ:ι (Polynomial.C (Polynomial.X ^ 2))*rK ^ 2+
    ι (Polynomial.C (Polynomial.X ^ 2))*rK ^ 2=0:=by
   calc
    _=(2:K)*(ι (Polynomial.C (Polynomial.X ^ 2))*rK ^ 2):=by ring
    _=0:=by rw[h2K,zero_mul]
  rw[add_assoc,AyQ,add_zero]
 have Lw:∀ e:ℕ × ℕ × ℕ × ℕ,e.1+e.2.1<=s ->
   ι (uio K3 K2 s e)=(ι K2) ^ s*Ccm (udE e):=by
  rintro ⟨q,j,a,b⟩ hqs
  dsimp only at hqs
  unfold uio udE
  simp only[map_mul,map_pow,map_add,Mr,Mo,Mp,O2]
  exact UN (ι (Polynomial.C Polynomial.X)) (ι Polynomial.X)
   (ι K3) (ι K2) M9 s q j a b hqs
 have N5:∀ (e1 e2:ℕ × ℕ × ℕ × ℕ),e1.2.1<2 ->e1.1+e1.2.1+e2.1+e2.2.1<=s ->
   ι (ur8 K3 K2 s x0 y0 e1 e2)=
    (ι K2) ^ s*Ccm (udF (C x0) y0 e1*udE e2):=by
  rintro ⟨k1,r1,b1,a1⟩ ⟨q2,j2,a2,b2⟩ hr1 hqs
  dsimp only at hr1 hqs ⊢
  unfold ur8 udF
  have Fo1:(YS ((C x0) ^ 2)+AkW) ^ a1=
    ∑ a'∈Finset.range (a1+1),YS ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a'))*AkW ^ a':=by
   rw[add_comm,add_pow (R:=AHu (Polynomial F))]
   apply Finset.sum_congr rfl;intro a' _
   have hc:YS ((C x0) ^ 2) ^ (a1-a')*(Nat.choose a1 a':AHu (Polynomial F))=
     YS ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a')):=by
    unfold YS;simp only[map_mul,map_pow,map_natCast];ring
   rw[mul_assoc,hc];ring
  have Fo2:(YS (y0 ^ 2)+localU) ^ b1=
    ∑ b'∈Finset.range (b1+1),YS ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b'))*localU ^ b':=by
   rw[add_comm,add_pow (R:=AHu (Polynomial F))]
   apply Finset.sum_congr rfl;intro b' _
   have hc:YS (y0 ^ 2) ^ (b1-b')*(Nat.choose b1 b':AHu (Polynomial F))=
     YS ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b')):=by
    unfold YS;simp only[map_mul,map_pow,map_natCast];ring
   rw[mul_assoc,hc];ring
  rw[Fo1,Fo2]
  rcases (show r1=0\/r1=1 by omega) with rfl | rfl
  .simp only[↓reduceIte,pow_zero,mul_one]
   have MM:Afd ^ k1*
     (∑ a'∈Finset.range (a1+1),YS ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a'))*AkW ^ a')*
     (∑ b'∈Finset.range (b1+1),YS ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b'))*localU ^ b')*
     udE (q2,j2,a2,b2)=
     ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
      YS ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a')*
       ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b')))*
       udE (q2,k1+j2,a'+a2,b'+b2):=by
    conv_lhs=>arg 1;arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro a' _
    conv_lhs=>arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul]
    apply Finset.sum_congr rfl;intro b' _
    unfold udE YS;simp only[map_mul,pow_add];ring
   rw[MM,map_sum,map_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro a' _
   rw[map_sum,map_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro b' _
   simp only[map_mul,Md]
   rw[Lw (q2,k1+j2,a'+a2,b'+b2) (by dsimp;omega)]
   ring
  .simp only[one_ne_zero,↓reduceIte,pow_one]
   have MM:Afd ^ k1*(YS y0+YS (C x0)*Afd+Ahq)*
     (∑ a'∈Finset.range (a1+1),YS ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a'))*AkW ^ a')*
     (∑ b'∈Finset.range (b1+1),YS ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b'))*localU ^ b')*
     udE (q2,j2,a2,b2)=
     ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
      YS ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a')*
       ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b')))*
      (YS y0*udE (q2,k1+j2,a'+a2,b'+b2)+
       YS (C x0)*udE (q2,k1+1+j2,a'+a2,b'+b2)+
       udE (q2+1,k1+j2,a'+a2,b'+b2)):=by
    conv_lhs=>arg 1;arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro a' _
    conv_lhs=>arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul]
    apply Finset.sum_congr rfl;intro b' _
    unfold udE YS;simp only[map_mul,pow_add,pow_succ];ring
   rw[MM,map_sum,map_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro a' _
   rw[map_sum,map_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro b' _
   simp only[map_mul,map_add,Md]
   rw[Lw (q2,k1+j2,a'+a2,b'+b2) (by dsimp;omega),
     Lw (q2,k1+1+j2,a'+a2,b'+b2) (by dsimp;omega),
     Lw (q2+1,k1+j2,a'+a2,b'+b2) (by dsimp;omega)]
   ring
 let K5:Wa (Polynomial F)→+*K:=
  Polynomial.eval₂RingHom (ι.comp (uiq x0 y0)) rK
 have N6:∀ e:ℕ × ℕ × ℕ × ℕ,Ccm (udF (C x0) y0 e)=K5 (ucS e):=by
  intro ⟨k1,r1,b1,a1⟩
  unfold udF ucS
  simp only[map_mul,map_pow,map_add,Mo,Md,Mr,Mp,O2]
  have MP:K5 cR=rK:=by simp[K5,cR]
  have MT:K5 cX=ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0))):=by
   simp[K5,cX,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,ICB]
  have MZ:K5 cY=ι (Polynomial.X+Polynomial.C (Polynomial.C y0)):=by
   simp[K5,cY,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,ICC]
  rw[MP,MT,MZ]
  have Ls:∀ u v:K,(u+v) ^ 2=u ^ 2+v ^ 2:=P7 h2K
  have hX2:ι (Polynomial.C (Polynomial.C (C x0))) ^ 2+ι (Polynomial.C Polynomial.X) ^ 2=
    ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0))) ^ 2:=by
   rw[Polynomial.C_add,map_add,Ls,add_comm]
  have hY2:ι (Polynomial.C (Polynomial.C y0)) ^ 2+ι Polynomial.X ^ 2=
    ι (Polynomial.X+Polynomial.C (Polynomial.C y0)) ^ 2:=by
   rw[map_add,Ls,add_comm]
  have Gpu:ι (Polynomial.C (Polynomial.C y0))+ι (Polynomial.C (Polynomial.C (C x0)))*rK+
     (ι Polynomial.X+ι (Polynomial.C Polynomial.X)*rK)=
    ι (Polynomial.X+Polynomial.C (Polynomial.C y0))+
     ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0)))*rK:=by
   rw[Polynomial.C_add,map_add,map_add];ring
  rw[hX2,hY2,Gpu]
 have Ln:XB.natDegree<=1:=by
  dsimp[XB]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e _=>?_)
  dsimp only[Function.comp_apply]
  have AEr:=(uew wY Mg 1 hwY e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1:(cC (WZ e)).natDegree=0:=by unfold cC;simp
  have h2:(ucS (A:=Polynomial F) e.1).natDegree<=e.1.1+e.1.2.1:=by
   unfold ucS cR cY cX
   refine Polynomial.natDegree_mul_le.trans ?_
   have hb:((Polynomial.C Polynomial.X ^ 2:Wa (Polynomial F)) ^ e.1.2.2.1).natDegree=0:=by
    rw[<-map_pow,<-map_pow,Polynomial.natDegree_C]
   rw[hb,add_zero]
   refine Polynomial.natDegree_mul_le.trans ?_
   have ha:((Polynomial.C (Polynomial.C Polynomial.X) ^ 2:Wa (Polynomial F)) ^ e.1.2.2.2).natDegree=0:=by
    rw[<-map_pow,<-map_pow,Polynomial.natDegree_C]
   rw[ha,add_zero]
   have hmul:=Polynomial.natDegree_mul_le (p:=(Polynomial.X:Wa (Polynomial F)) ^ e.1.1)
    (q:=(Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X) ^ e.1.2.1)
   have hx:((Polynomial.X:Wa (Polynomial F)) ^ e.1.1).natDegree<=e.1.1:=
    Polynomial.natDegree_X_pow_le _
   have ASi:(Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X:
     Wa (Polynomial F)).natDegree<=1:=by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans (by simp)
   have hp:((Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X:
     Wa (Polynomial F)) ^ e.1.2.1).natDegree<=e.1.2.1:=
    Polynomial.natDegree_pow_le.trans (by nlinarith)
   omega
  omega
 have T2:K5 XB=0:=by
  have EZq:XB=Polynomial.C (XB.coeff 0)+Polynomial.C (XB.coeff 1)*Polynomial.X:=by
   ext m
   cases m with
   | zero=>simp
   | succ m'=>
     cases m' with
     | zero=>simp
     | succ m''=>
       have hlt:XB.natDegree<m''.succ.succ:=lt_of_le_of_lt Ln (by omega)
       rw[Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
       simp[Polynomial.coeff_mul_X]
  rw[EZq]
  simp only[K5,map_add,map_mul,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X,
   RingHom.comp_apply,u0S,rK]
  change ι K3+ι K2*(ι K3/ι K2)=0
  rw[mul_div_cancel₀ _ M9]
  calc
   ι K3+ι K3=(2:K)*ι K3:=by ring
   _=0:=by rw[h2K,zero_mul]
 have S5:ι M5=0:=by
  dsimp only[M5];rw[map_sum]
  apply Finset.sum_eq_zero;intro b _
  rw[map_mul,map_sum]
  have GYW:(∑ e1:UK wY Mg 1,
    ι (Polynomial.C (Polynomial.C (WZ e1))*ur8 K3 K2 s x0 y0 e1.1 b.1))=0:=by
   have h1:∀ e1:UK wY Mg 1,
     ι (Polynomial.C (Polynomial.C (WZ e1))*ur8 K3 K2 s x0 y0 e1.1 b.1)=
     (ι K2) ^ s*Ccm (udE b.1)*
      (K5 (cC (WZ e1)*ucS e1.1)):=by
    intro e1
    have D23:=(uew wY Mg 1 hwY e1.1.1 e1.1.2.1 e1.1.2.2.1 e1.1.2.2.2).mp e1.2
    have FKO:=((ujg (m-k) (s-1) b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2).mp b.2).1
    rw[map_mul,N5 e1.1 b.1 D23.1 (by omega),map_mul,N6,map_mul]
    have N1:K5 (cC (WZ e1))=ι (Polynomial.C (Polynomial.C (WZ e1))):=by
     simp[K5,cC,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,u7h]
    rw[N1];ring
   simp_rw[h1,<-Finset.mul_sum,<-map_sum]
   change (ι K2) ^ s*Ccm (udE b.1)*K5 XB=0
   rw[T2,mul_zero]
  rw[GYW,mul_zero]
 have Sz:ι M8=(ι K2) ^ s*K5 AlR:=by
  dsimp only[M8,AlR];rw[map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro e _
  have AEr:=(uew wY W s hwY e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  rw[map_mul,N5 e.1 (0,0,0,0) AEr.1 (by dsimp;omega),
   show udE (A:=Polynomial F) (0,0,0,0)=1 by simp[udE],
   mul_one,N6,map_mul]
  have N1:K5 (cC (BCe e))=ι (Polynomial.C (Polynomial.C (BCe e))):=by
   simp[K5,cC,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,u7h]
  rw[N1];ring
 have Q3:AlR.natDegree<=s:=by
  dsimp[AlR]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e _=>?_)
  dsimp only[Function.comp_apply]
  have AEr:=(uew wY W s hwY e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1:(cC (BCe e)).natDegree=0:=by unfold cC;simp
  have h2:(ucS (A:=Polynomial F) e.1).natDegree<=e.1.1+e.1.2.1:=by
   unfold ucS cR cY cX
   refine Polynomial.natDegree_mul_le.trans ?_
   have hb:((Polynomial.C Polynomial.X ^ 2:Wa (Polynomial F)) ^ e.1.2.2.1).natDegree=0:=by
    rw[<-map_pow,<-map_pow,Polynomial.natDegree_C]
   rw[hb,add_zero]
   refine Polynomial.natDegree_mul_le.trans ?_
   have ha:((Polynomial.C (Polynomial.C Polynomial.X) ^ 2:Wa (Polynomial F)) ^ e.1.2.2.2).natDegree=0:=by
    rw[<-map_pow,<-map_pow,Polynomial.natDegree_C]
   rw[ha,add_zero]
   have hmul:=Polynomial.natDegree_mul_le (p:=(Polynomial.X:Wa (Polynomial F)) ^ e.1.1)
    (q:=(Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X) ^ e.1.2.1)
   have hx:((Polynomial.X:Wa (Polynomial F)) ^ e.1.1).natDegree<=e.1.1:=
    Polynomial.natDegree_X_pow_le _
   have ASi:(Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X:
     Wa (Polynomial F)).natDegree<=1:=by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans (by simp)
   have hp:((Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X:
     Wa (Polynomial F)) ^ e.1.2.1).natDegree<=e.1.2.1:=
    Polynomial.natDegree_pow_le.trans (by nlinarith)
   omega
  omega
 have SE:ι (AaO (Polynomial.resultant XB AlR 1 s) x0 y0)=(ι K2) ^ s*K5 AlR:=by
  rw[unr XB AlR s,<-u0S,map_sum,map_sum]
  have Tq:K5 AlR=∑ j∈Finset.range (s+1),ι (AaO (AlR.coeff j) x0 y0)*rK ^ j:=by
   unfold K5
   change Polynomial.eval₂ _ rK AlR=_
   rw[Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le Q3)]
   apply Finset.sum_congr rfl;intro j _;rfl
  rw[Tq,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j hj
  have F1p:j<=s:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only[map_mul,map_pow,u0S,rK,div_pow]
  change ι (AaO (AlR.coeff j) x0 y0)*ι K3 ^ j*ι K2 ^ (s-j)=
   ι K2 ^ s*(ι (AaO (AlR.coeff j) x0 y0)*(ι K3 ^ j/ι K2 ^ j))
  exact Ul (ι (AaO (AlR.coeff j) x0 y0)) (ι K3) (ι K2) M9 s j F1p
 exact K9 (by rw[map_sub,Sz,S5,sub_zero,SE])
private lemma Up {R:Type*} [CommRing R] (c a1 a2 x1 x2 x3 y1 y2 y3:R):
  c*(a1*x1+a2*x2+x3)-(c*a1*y1+c*a2*y2+c*y3)=
  c*(a1*(x1-y1)+a2*(x2-y2)+(x3-y3)):=by ring
private lemma Ue {R:Type*} [CommRing R] (c a1 a2 r1 r2 r3 e:R):
  c*(a1*r1+a2*r2+r3)*e=
  c*a1*(r1*e)+c*a2*(r2*e)+c*(r3*e):=by ring
private lemma Ur {R:Type*} [CommRing R] (a b c d:R):
  (a-b)-((a-c)-(b-d))=c-d:=by ring
private lemma L9 {ι R:Type*} [CommRing R] (s:Finset ι) (f g:ι ->R):
  (∑ i∈s,(f i-g i))=(∑ i∈s,f i)-(∑ i∈s,g i):=
 Finset.sum_sub_distrib f g
private lemma LR {R:Type*} [CommRing R] (a b c:R):
  a*(b-c)=a*b-a*c:=mul_sub a b c
private lemma Uq {R:Type*} [CommRing R] (a b c:R):
  (a-b)*c=a*c-b*c:=sub_mul a b c
private noncomputable def L5 (m s:ℕ) (x0:F) (y0:Polynomial F)
  (e1 e2:ℕ × ℕ × ℕ × ℕ) (idx:AAY m s):Polynomial F:=
 let (k1,r1,b1,a1):=e1
 let (q2,j2,a2,b2):=e2
 ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
  (Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a')*
  ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b'))*
  (if r1=0 then
   ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)
   else
   y0*((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)+
   C x0*((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)+
   ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F))
private lemma Uh {wY Mg m s:ℕ} (x0:F) (y0:Polynomial F)
  (WZ:UK wY Mg 1 ->Polynomial F) (e2:ℕ × ℕ × ℕ × ℕ) (idx:AAY m s):
  uhA (C x0) y0 WZ e2 idx=
   ∑ e1:UK wY Mg 1,WZ e1*L5 m s x0 y0 e1.1 e2 idx:=by
 rcases e2 with ⟨q2,j2,a2,b2⟩
 unfold uhA
 apply Finset.sum_congr rfl;intro e1 _
 rcases e1 with ⟨⟨k1,r1,b1,a1⟩,_⟩
 rfl
private lemma UE {wY Mg W m s k:ℕ} (hwY:0<wY) (hs:1<=s)
  (x0:F) (y0:Polynomial F)
  (WZ:UK wY Mg 1 ->Polynomial F)
  (BCe:UK wY W s ->Polynomial F)
  (BIf:AAY (m-k) (s-1) ->Polynomial F)
  (Amv:AHM
   ((∑ e:UK wY W s,YS (BCe e)*udF (C x0) y0 e.1) -
    (∑ e1:UK wY Mg 1,YS (WZ e1)*udF (C x0) y0 e1.1)*
    (∑ b:AAY (m-k) (s-1),YS (BIf b)*udE b.1)) m):
  ∀ idx:AAY m s,
   (∑ e:UK wY W s,BCe e*ugP m s (C x0) y0 e.1 idx)=
   (∑ b:AAY (m-k) (s-1),BIf b*uhA (C x0) y0 WZ b.1 idx):=by
 classical
 have PR:∀ idx:AAY m s,
   (∑ e:UK wY W s,BCe e*ugP m s (C x0) y0 e.1 idx) -
   (∑ b:AAY (m-k) (s-1),BIf b*uhA (C x0) y0 WZ b.1 idx)=0:=by
  apply u4l m s
  have T8:AHM ((∑ e:UK wY W s,YS (BCe e)*udF (C x0) y0 e.1) -
    ∑ idx:AAY m s,YS (∑ e:UK wY W s,
     BCe e*ugP m s (C x0) y0 e.1 idx)*udE idx.1) m:=by
   have Ahi:(∑ e:UK wY W s,YS (BCe e)*udF (C x0) y0 e.1) -
     ∑ idx:AAY m s,YS (∑ e:UK wY W s,
      BCe e*ugP m s (C x0) y0 e.1 idx)*udE idx.1=
     ∑ e:UK wY W s,YS (BCe e)*
      (udF (C x0) y0 e.1 -
       ∑ idx:AAY m s,YS (ugP m s (C x0) y0 e.1 idx)*udE idx.1):=by
    simp_rw[YS,map_sum,Finset.sum_mul]
    rw[Finset.sum_comm,<-L9 (R:=AHu (Polynomial F))]
    apply Finset.sum_congr rfl;intro e _
    rw[LR (R:=AHu (Polynomial F))];congr 1
    refine (Finset.sum_congr rfl fun idx _=>?_).trans (Finset.mul_sum _ _ _).symm
    simp only[map_mul,mul_assoc]
   rw[Ahi];apply upx;intro e _
   have AEr:=(uew wY W s hwY e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   simpa using ulc (unY _)
    (u1I m s (C x0) y0 e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 AEr.1 AEr.2.1)
  have SS:AHM ((∑ e1:UK wY Mg 1,YS (WZ e1)*udF (C x0) y0 e1.1)*
    (∑ b:AAY (m-k) (s-1),YS (BIf b)*udE b.1) -
    ∑ idx:AAY m s,YS (∑ b:AAY (m-k) (s-1),
     BIf b*uhA (C x0) y0 WZ b.1 idx)*udE idx.1) m:=by
   have Ahi:(∑ e1:UK wY Mg 1,YS (WZ e1)*udF (C x0) y0 e1.1)*
     (∑ b:AAY (m-k) (s-1),YS (BIf b)*udE b.1) -
     ∑ idx:AAY m s,YS (∑ b:AAY (m-k) (s-1),
      BIf b*uhA (C x0) y0 WZ b.1 idx)*udE idx.1=
     ∑ b:AAY (m-k) (s-1),YS (BIf b)*
      ((∑ e1:UK wY Mg 1,YS (WZ e1)*udF (C x0) y0 e1.1)*udE b.1 -
       ∑ idx:AAY m s,YS (uhA (C x0) y0 WZ b.1 idx)*udE idx.1):=by
    rw[Finset.mul_sum]
    have h2b:(∑ idx:AAY m s,YS (∑ b:AAY (m-k) (s-1),
       BIf b*uhA (C x0) y0 WZ b.1 idx)*udE idx.1)=
      ∑ b:AAY (m-k) (s-1),∑ idx:AAY m s,
       YS (BIf b*uhA (C x0) y0 WZ b.1 idx)*udE idx.1:=by
     trans ∑ idx:AAY m s,∑ b:AAY (m-k) (s-1),
       YS (BIf b*uhA (C x0) y0 WZ b.1 idx)*udE idx.1
     .apply Finset.sum_congr rfl;intro idx _;unfold YS;simp only[map_sum,Finset.sum_mul]
     .exact Finset.sum_comm
    rw[h2b,<-L9 (R:=AHu (Polynomial F))]
    apply Finset.sum_congr rfl;intro b _
    rw[LR (R:=AHu (Polynomial F))]
    refine congrArg₂ (· -·) (by rw[<-mul_assoc,mul_comm _ (YS (BIf b)),mul_assoc]) ?_
    refine (Finset.sum_congr rfl fun idx _=>?_).trans (Finset.mul_sum _ _ _).symm
    unfold YS;simp only[map_mul,mul_assoc]
   rw[Ahi];apply upx;intro b _
   have hb:=((ujg (m-k) (s-1) _ _ _ _).mp b.2).1
   simpa using ulc (unY _)
    (GAz hwY hs (C x0) y0 WZ b.1 hb)
  have AZ0:=uxQ Amv (uxQ T8 SS)
  rw[Ur (R:=AHu (Polynomial F))] at AZ0
  have QL:(∑ idx:AAY m s,
    YS ((∑ e:UK wY W s,BCe e*ugP m s (C x0) y0 e.1 idx) -
     (∑ b:AAY (m-k) (s-1),BIf b*uhA (C x0) y0 WZ b.1 idx))*
     udE idx.1)=
    (∑ idx:AAY m s,YS (∑ e:UK wY W s,
     BCe e*ugP m s (C x0) y0 e.1 idx)*udE idx.1) -
    (∑ idx:AAY m s,YS (∑ b:AAY (m-k) (s-1),
     BIf b*uhA (C x0) y0 WZ b.1 idx)*udE idx.1):=by
   rw[<-L9 (R:=AHu (Polynomial F))]
   apply Finset.sum_congr rfl;intro idx _
   unfold YS;simp only[map_sub];exact Uq (R:=AHu (Polynomial F)) _ _ _
  rw[QL];exact AZ0
 intro idx;exact sub_eq_zero.mp (PR idx)
private lemma P6
  (K3 K2:Nd (Polynomial F)) (m s:ℕ) {k:ℕ} (x0:F) (y0:Polynomial F)
  (Kj:BK3 (Polynomial.X*K2+Polynomial.C Polynomial.X*K3) (2*k+1))
  (L6:BK3 K3 (2*k-1))
  (L7:BK3 K2 (2*k-1))
  (e1 e2:ℕ × ℕ × ℕ × ℕ) (hr1:e1.2.1<2) (hqs:e1.1+e1.2.1+e2.1+e2.2.1<=s):
  BK3 (ur8 K3 K2 s x0 y0 e1 e2 -
   ∑ idx:AAY m s,Polynomial.C (Polynomial.C (L5 m s x0 y0 e1 e2 idx))*
    uio K3 K2 s idx.1)
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 classical
 rcases e1 with ⟨k1,r1,b1,a1⟩
 rcases e2 with ⟨q2,j2,a2,b2⟩
 dsimp only at hr1 hqs ⊢
 have Bhj:∀ (f:ℕ ->ℕ ->AAY m s ->Nd (Polynomial F)),
   (∑ idx:AAY m s,∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),f a' b' idx)=
   ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),∑ idx:AAY m s,f a' b' idx:=by
  intro f;rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro a' _;rw[Finset.sum_comm]
 have Ahi:ur8 K3 K2 s x0 y0 (k1,r1,b1,a1) (q2,j2,a2,b2) -
   ∑ idx:AAY m s,
    Polynomial.C (Polynomial.C (L5 m s x0 y0 (k1,r1,b1,a1) (q2,j2,a2,b2) idx))*
    uio K3 K2 s idx.1=
   ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
    Polynomial.C (Polynomial.C ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a')*
     ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b'))))*
    (if r1=0 then
     (uio K3 K2 s (q2,k1+j2,a'+a2,b'+b2) -
      ∑ idx:AAY m s,
       Polynomial.C (Polynomial.C ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F))*
        uio K3 K2 s idx.1)
     else
     Polynomial.C (Polynomial.C y0)*(uio K3 K2 s (q2,k1+j2,a'+a2,b'+b2) -
      ∑ idx:AAY m s,
       Polynomial.C (Polynomial.C ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F))*
        uio K3 K2 s idx.1)+
     Polynomial.C (Polynomial.C (C x0))*(uio K3 K2 s (q2,k1+1+j2,a'+a2,b'+b2) -
      ∑ idx:AAY m s,
       Polynomial.C (Polynomial.C ((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F))*
        uio K3 K2 s idx.1)+
     (uio K3 K2 s (q2+1,k1+j2,a'+a2,b'+b2) -
      ∑ idx:AAY m s,
       Polynomial.C (Polynomial.C ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F))*
        uio K3 K2 s idx.1)):=by
  unfold ur8 L5
  simp_rw[map_sum,Finset.sum_mul]
  rw[Bhj,<-L9 (R:=Nd (Polynomial F))]
  apply Finset.sum_congr rfl;intro a' _
  rw[<-L9 (R:=Nd (Polynomial F))]
  apply Finset.sum_congr rfl;intro b' _
  rcases (show r1=0\/r1=1 by omega) with rfl | rfl
  .simp only[↓reduceIte]
   have Gcg:(∑ idx:AAY m s,
     Polynomial.C (Polynomial.C (
      (Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a')*
      ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b'))*
      ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)))*
     uio K3 K2 s idx.1)=
     Polynomial.C (Polynomial.C ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a')*
      ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b'))))*
     ∑ idx:AAY m s,
      Polynomial.C (Polynomial.C ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F))*
       uio K3 K2 s idx.1:=by
    rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro idx _
    simp only[map_mul,mul_assoc]
   rw[Gcg];exact (LR (R:=Nd (Polynomial F)) _ _ _).symm
  .simp only[one_ne_zero,↓reduceIte]
   have h3:∀ (f1 f2 f3:AAY m s ->Nd (Polynomial F)),
     (∑ idx,f1 idx)+(∑ idx,f2 idx)+(∑ idx,f3 idx)=∑ idx,(f1 idx+f2 idx+f3 idx):=by
    intro f1 f2 f3;rw[<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
   set cc:Nd (Polynomial F):=
    Polynomial.C (Polynomial.C ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a')*
     ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b'))))
   set s1:Nd (Polynomial F):=∑ idx:AAY m s,
    Polynomial.C (Polynomial.C ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F))*
     uio K3 K2 s idx.1
   set s2:Nd (Polynomial F):=∑ idx:AAY m s,
    Polynomial.C (Polynomial.C ((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F))*
     uio K3 K2 s idx.1
   set s3:Nd (Polynomial F):=∑ idx:AAY m s,
    Polynomial.C (Polynomial.C ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F))*
     uio K3 K2 s idx.1
   have DnY:
     (∑ idx:AAY m s,
      Polynomial.C (Polynomial.C (
       (Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a')*
       ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b'))*
       (y0*((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)+
        C x0*((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)+
        ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F))))*
       uio K3 K2 s idx.1)=
     cc*Polynomial.C (Polynomial.C y0)*s1+
      cc*Polynomial.C (Polynomial.C (C x0))*s2+cc*s3:=by
    dsimp only[cc,s1,s2,s3]
    simp_rw[Finset.mul_sum];rw[h3]
    apply Finset.sum_congr rfl;intro idx _
    simp only[map_mul,map_add]
    exact Ue (R:=Nd (Polynomial F)) _ _ _ _ _ _ _
   rw[DnY]
   exact Up cc (Polynomial.C (Polynomial.C y0)) (Polynomial.C (Polynomial.C (C x0))) _ _ _ s1 s2 s3
 rw[Ahi]
 apply u6N;intro a' _;apply u6N;intro b' _;apply u6L
 rcases (show r1=0\/r1=1 by omega) with rfl | rfl
 .simp only[↓reduceIte]
  exact IAg K3 K2 k m s q2 (k1+j2) (a'+a2) (b'+b2)
   (by omega) Kj L6 L7
 .simp only[one_ne_zero,↓reduceIte]
  apply IAf
  .apply IAf
   .exact u6L _ (IAg K3 K2 k m s q2 (k1+j2) (a'+a2) (b'+b2)
     (by omega) Kj L6 L7)
   .exact u6L _ (IAg K3 K2 k m s q2 (k1+1+j2) (a'+a2) (b'+b2)
     (by omega) Kj L6 L7)
  .exact IAg K3 K2 k m s (q2+1) (k1+j2) (a'+a2) (b'+b2)
    (by omega) Kj L6 L7
private lemma Ub {wY Mg W m s k:ℕ} (hwY:0<wY) (hs:1<=s)
  (x0:F) (y0:Polynomial F)
  (WZ:UK wY Mg 1 ->Polynomial F)
  (BCe:UK wY W s ->Polynomial F)
  (BIf:AAY (m-k) (s-1) ->Polynomial F)
  (hf1:(∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1).coeff 1≠0):
  let XB:Wa (Polynomial F):=∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1
  let AlR:Wa (Polynomial F):=∑ e:UK wY W s,cC (BCe e)*ucS e.1
  let K3:Nd (Polynomial F):=AaO (XB.coeff 0) x0 y0
  let K2:Nd (Polynomial F):=AaO (XB.coeff 1) x0 y0
  AaO (Polynomial.resultant XB AlR 1 s) x0 y0=
   (∑ e:UK wY W s,
    Polynomial.C (Polynomial.C (BCe e))*ur8 K3 K2 s x0 y0 e.1 (0,0,0,0)) -
   (∑ b:AAY (m-k) (s-1),
    Polynomial.C (Polynomial.C (BIf b))*
     (∑ e1:UK wY Mg 1,
      Polynomial.C (Polynomial.C (WZ e1))*ur8 K3 K2 s x0 y0 e1.1 b.1)):=by
 let K:=FractionRing (Nd (Polynomial F))
 let ι:Nd (Polynomial F)→+*K:=algebraMap (Nd (Polynomial F)) K
 have K9:Function.Injective ι:=IsFractionRing.injective (Nd (Polynomial F)) K
 have:CharP K 2:=charP_of_injective_ringHom K9 2
 exact Uc ι K9 hwY hs x0 y0 WZ BCe BIf hf1
private lemma UD {wY W m s k:ℕ} (hwY:0<wY)
  (K3 K2:Nd (Polynomial F)) (x0:F) (y0:Polynomial F)
  (BCe:UK wY W s ->Polynomial F)
  (Kj:BK3 (Polynomial.X*K2+Polynomial.C Polynomial.X*K3) (2*k+1))
  (L6:BK3 K3 (2*k-1))
  (L7:BK3 K2 (2*k-1)):
  BK3
   ((∑ e:UK wY W s,
     Polynomial.C (Polynomial.C (BCe e))*ur8 K3 K2 s x0 y0 e.1 (0,0,0,0)) -
    (∑ idx:AAY m s,
     Polynomial.C (Polynomial.C (∑ e:UK wY W s,BCe e*ugP m s (C x0) y0 e.1 idx))*
      uio K3 K2 s idx.1))
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 classical
 have Ahi:
   (∑ e:UK wY W s,
     Polynomial.C (Polynomial.C (BCe e))*ur8 K3 K2 s x0 y0 e.1 (0,0,0,0)) -
   (∑ idx:AAY m s,
     Polynomial.C (Polynomial.C (∑ e:UK wY W s,BCe e*ugP m s (C x0) y0 e.1 idx))*
      uio K3 K2 s idx.1)=
   ∑ e:UK wY W s,Polynomial.C (Polynomial.C (BCe e))*
    (ur8 K3 K2 s x0 y0 e.1 (0,0,0,0) -
     ∑ idx:AAY m s,Polynomial.C (Polynomial.C (ugP m s (C x0) y0 e.1 idx))*
      uio K3 K2 s idx.1):=by
  simp_rw[map_sum,Finset.sum_mul]
  rw[Finset.sum_comm,<-L9 (R:=Nd (Polynomial F))]
  apply Finset.sum_congr rfl;intro e _
  have Su:(∑ idx:AAY m s,
     Polynomial.C (Polynomial.C (BCe e*ugP m s (C x0) y0 e.1 idx))*
      uio K3 K2 s idx.1)=
    Polynomial.C (Polynomial.C (BCe e))*
     ∑ idx:AAY m s,Polynomial.C (Polynomial.C (ugP m s (C x0) y0 e.1 idx))*
      uio K3 K2 s idx.1:=by
   rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro idx _
   simp only[map_mul,mul_assoc]
  rw[Su]
  exact (LR (R:=Nd (Polynomial F)) _ _ _).symm
 rw[Ahi];apply u6N;intro e _;apply u6L
 have AEr:=(uew wY W s hwY e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
 have h:=P6 K3 K2 m s x0 y0 Kj L6 L7
  e.1 (0,0,0,0) AEr.1 (by dsimp;omega)
 have Te:∀ idx:AAY m s,
   L5 m s x0 y0 e.1 (0,0,0,0) idx=ugP m s (C x0) y0 e.1 idx:=by
  intro idx;rcases e.1 with ⟨k1,r1,b1,a1⟩
  simp only[L5,ugP,add_zero,zero_add]
 simp_rw[Te] at h
 exact h
private lemma U7 {wY Mg m s k:ℕ} (hwY:0<wY) (hs:1<=s)
  (K3 K2:Nd (Polynomial F)) (x0:F) (y0:Polynomial F)
  (WZ:UK wY Mg 1 ->Polynomial F)
  (BIf:AAY (m-k) (s-1) ->Polynomial F)
  (Kj:BK3 (Polynomial.X*K2+Polynomial.C Polynomial.X*K3) (2*k+1))
  (L6:BK3 K3 (2*k-1))
  (L7:BK3 K2 (2*k-1)):
  BK3
   ((∑ b:AAY (m-k) (s-1),
     Polynomial.C (Polynomial.C (BIf b))*
      (∑ e1:UK wY Mg 1,
       Polynomial.C (Polynomial.C (WZ e1))*ur8 K3 K2 s x0 y0 e1.1 b.1)) -
    (∑ idx:AAY m s,
     Polynomial.C (Polynomial.C (∑ b:AAY (m-k) (s-1),
      BIf b*uhA (C x0) y0 WZ b.1 idx))*
      uio K3 K2 s idx.1))
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 classical
 have Ahi:
   (∑ b:AAY (m-k) (s-1),
     Polynomial.C (Polynomial.C (BIf b))*
      (∑ e1:UK wY Mg 1,
       Polynomial.C (Polynomial.C (WZ e1))*ur8 K3 K2 s x0 y0 e1.1 b.1)) -
   (∑ idx:AAY m s,
     Polynomial.C (Polynomial.C (∑ b:AAY (m-k) (s-1),
      BIf b*uhA (C x0) y0 WZ b.1 idx))*
      uio K3 K2 s idx.1)=
   ∑ b:AAY (m-k) (s-1),Polynomial.C (Polynomial.C (BIf b))*
    (∑ e1:UK wY Mg 1,Polynomial.C (Polynomial.C (WZ e1))*
     (ur8 K3 K2 s x0 y0 e1.1 b.1 -
      ∑ idx:AAY m s,
       Polynomial.C (Polynomial.C (L5 m s x0 y0 e1.1 b.1 idx))*
       uio K3 K2 s idx.1)):=by
  have Q4:(∑ idx:AAY m s,
     Polynomial.C (Polynomial.C (∑ b:AAY (m-k) (s-1),
      BIf b*uhA (C x0) y0 WZ b.1 idx))*uio K3 K2 s idx.1)=
    ∑ b:AAY (m-k) (s-1),
     ∑ idx:AAY m s,
      Polynomial.C (Polynomial.C (BIf b*uhA (C x0) y0 WZ b.1 idx))*uio K3 K2 s idx.1:=by
   trans ∑ idx:AAY m s,∑ b:AAY (m-k) (s-1),
     Polynomial.C (Polynomial.C (BIf b*uhA (C x0) y0 WZ b.1 idx))*uio K3 K2 s idx.1
   .apply Finset.sum_congr rfl;intro idx _
    simp only[map_sum,Finset.sum_mul]
   .exact Finset.sum_comm
  rw[Q4,<-L9 (R:=Nd (Polynomial F))]
  apply Finset.sum_congr rfl;intro b _
  simp_rw[Uh]
  rw[Finset.mul_sum,Finset.mul_sum]
  have Sq:(∑ idx:AAY m s,
    Polynomial.C (Polynomial.C (BIf b*
     ∑ e1:UK wY Mg 1,WZ e1*L5 m s x0 y0 e1.1 b.1 idx))*
    uio K3 K2 s idx.1)=
    ∑ e1:UK wY Mg 1,Polynomial.C (Polynomial.C (BIf b))*
     (Polynomial.C (Polynomial.C (WZ e1))*
      ∑ idx:AAY m s,
       Polynomial.C (Polynomial.C (L5 m s x0 y0 e1.1 b.1 idx))*
        uio K3 K2 s idx.1):=by
   trans ∑ idx:AAY m s,∑ e1:UK wY Mg 1,
     Polynomial.C (Polynomial.C (BIf b))*
      (Polynomial.C (Polynomial.C (WZ e1))*
       (Polynomial.C (Polynomial.C (L5 m s x0 y0 e1.1 b.1 idx))*
        uio K3 K2 s idx.1))
   .apply Finset.sum_congr rfl;intro idx _
    simp only[map_mul,map_sum,Finset.mul_sum,Finset.sum_mul,mul_assoc]
   .rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro e1 _
    rw[<-Finset.mul_sum,<-Finset.mul_sum]
  rw[Sq,<-L9 (R:=Nd (Polynomial F))]
  apply Finset.sum_congr rfl;intro e1 _
  rw[<-LR (R:=Nd (Polynomial F)),<-LR (R:=Nd (Polynomial F))]
 rw[Ahi];apply u6N;intro b _;apply u6L
 apply u6N;intro e1 _;apply u6L
 have D23:=(uew wY Mg 1 hwY e1.1.1 e1.1.2.1 e1.1.2.2.1 e1.1.2.2.2).mp e1.2
 have FKO:=((ujg (m-k) (s-1) b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2).mp b.2).1
 exact P6 K3 K2 m s x0 y0 Kj L6 L7
  e1.1 b.1 D23.1 (by omega)
private lemma U1 {A:Type*} [CommRing A] {S1 S2 C:Nd A} {r:ℕ}
  (h1:BK3 (S1-C) r) (h2:BK3 (S2-C) r):BK3 (S1-S2) r:=by
 intro a b hab
 have h1':=h1 a b hab
 have h2':=h2 a b hab
 rw[Polynomial.coeff_sub,Polynomial.coeff_sub,sub_eq_zero] at h1' h2'
 rw[Polynomial.coeff_sub,Polynomial.coeff_sub,h1',h2',sub_self]
set_option maxHeartbeats 2400000 in
theorem u2Y {wY Mg W m s k:ℕ} (hwY:0<wY) (hs:1<=s)
  (x0:F) (y0:Polynomial F)
  (WZ:UK wY Mg 1 ->Polynomial F)
  (BCe:UK wY W s ->Polynomial F)
  (BIf:AAY (m-k) (s-1) ->Polynomial F)
  (hf1:(∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1).coeff 1≠0)
  (hk:AHM (∑ e:UK wY Mg 1,YS (WZ e)*udF (C x0) y0 e.1) k)
  (Amv:AHM
   ((∑ e:UK wY W s,YS (BCe e)*udF (C x0) y0 e.1) -
    (∑ e1:UK wY Mg 1,YS (WZ e1)*udF (C x0) y0 e1.1)*
    (∑ b:AAY (m-k) (s-1),YS (BIf b)*udE b.1)) m):
  let XB:Wa (Polynomial F):=∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1
  let AlR:Wa (Polynomial F):=∑ e:UK wY W s,cC (BCe e)*ucS e.1
  Asn (Polynomial.resultant XB AlR 1 s) x0 y0
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 classical
 intro XB AlR
 let K3:Nd (Polynomial F):=AaO (XB.coeff 0) x0 y0
 let K2:Nd (Polynomial F):=AaO (XB.coeff 1) x0 y0
 have Kj:BK3 (Polynomial.X*K2+Polynomial.C Polynomial.X*K3) (2*k+1):=
  Mtz hwY x0 y0 WZ hk
 have Lx:=G1f hwY x0 y0 WZ hk
 have EYQ:=UE (m:=m) (k:=k) hwY hs x0 y0 WZ BCe BIf Amv
 have RK:=UD (m:=m) (k:=k) hwY K3 K2 x0 y0 BCe Kj Lx.1 Lx.2
 have Nt:=U7 (m:=m) (k:=k) hwY hs K3 K2 x0 y0 WZ BIf Kj Lx.1 Lx.2
 have Rd:
   (∑ idx:AAY m s,
     Polynomial.C (Polynomial.C (∑ e:UK wY W s,BCe e*ugP m s (C x0) y0 e.1 idx))*
      uio K3 K2 s idx.1)=
   (∑ idx:AAY m s,
     Polynomial.C (Polynomial.C (∑ b:AAY (m-k) (s-1),
      BIf b*uhA (C x0) y0 WZ b.1 idx))*
      uio K3 K2 s idx.1):=by
  apply Finset.sum_congr rfl;intro idx _;rw[EYQ idx]
 rw[<-Rd] at Nt
 have PL:=U1 RK Nt
 have S0:=Ub (m:=m) (k:=k) hwY hs x0 y0 WZ BCe BIf hf1
 intro a b hab
 rw[S0]
 exact PL a b hab
theorem SOR {wY Mg W m s k:ℕ} (hwY:0<wY) (hs:1<=s)
  (x0:F) (y0:Polynomial F)
  (WZ:UK wY Mg 1 ->Polynomial F)
  (BCe:UK wY W s ->Polynomial F)
  (BIf:AAY (m-k) (s-1) ->Polynomial F)
  (hf1:(∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1).coeff 1≠0)
  (hk:AHM (∑ e:UK wY Mg 1,YS (WZ e)*udF (C x0) y0 e.1) k)
  (Amv:AHM
   ((∑ e:UK wY W s,YS (BCe e)*udF (C x0) y0 e.1) -
    (∑ e1:UK wY Mg 1,YS (WZ e1)*udF (C x0) y0 e1.1)*
    (∑ b:AAY (m-k) (s-1),YS (BIf b)*udE b.1)) m)
  (hΦ:Polynomial.resultant
   (∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1)
   (∑ e:UK wY W s,cC (BCe e)*ucS e.1) 1 s≠0):
  let XB:Wa (Polynomial F):=∑ e:UK wY Mg 1,cC (WZ e)*ucS e.1
  let AlR:Wa (Polynomial F):=∑ e:UK wY W s,cC (BCe e)*ucS e.1
  (2*(m:ℤ))+(s:ℤ)*(2*(k:ℤ)-1)<=
   (YJ (Polynomial.resultant XB AlR 1 s) x0 y0:ℤ):=by
 intro XB AlR
 have AdN:=u2Y hwY hs x0 y0 WZ BCe BIf hf1 hk Amv
 have hle:(if k=0 then 2*m-s else 2*m+s*(2*k-1))<=
   YJ (Polynomial.resultant XB AlR 1 s) x0 y0:=
  (CRI hΦ x0 y0 _).mp AdN
 by_cases hk0:k=0
 .subst hk0
  simp only[↓reduceIte] at hle
  have N0:((2*m-s:ℕ):ℤ)<=(YJ (Polynomial.resultant XB AlR 1 s) x0 y0:ℤ):=by
   exact_mod_cast hle
  omega
 .simp only[hk0,↓reduceIte] at hle
  have N0:((2*m+s*(2*k-1):ℕ):ℤ)<=
    (YJ (Polynomial.resultant XB AlR 1 s) x0 y0:ℤ):=by
   exact_mod_cast hle
  have h2k:1<=2*k:=by omega
  rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h2k] at N0
  push_cast at N0
  linarith
end Deg1LineOrd
section Concrete6401
open ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
