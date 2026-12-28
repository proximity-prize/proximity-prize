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
noncomputable def kd3 {F:Type*} [Field F] :
  Jas (Polynomial F) →+* Jas (RatFunc F):=
 Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F)))
noncomputable def kd2 {F:Type*} [Field F] :
  Jf9 (Polynomial F) →+* Jf9 (RatFunc F):=
 Polynomial.mapRingHom kd3
lemma fY {F:Type*} [Field F] :
  Function.Injective (kd3 (F:=F)):=
 Polynomial.map_injective _ (Polynomial.map_injective _
  (IsFractionRing.injective (Polynomial F) (RatFunc F)))
lemma kdh {F:Type*} [Field F] :
  Function.Injective (kd2 (F:=F)):=
 Polynomial.map_injective _ fY
theorem kd4 {F:Type*} [Field F]
  (Fpoly Gpoly:Jf9 (Polynomial F)) (d s:ℕ)
  (bt:Irreducible (kd2 Fpoly))
  (bG:Fpoly.natDegree=d) (hd:1<=d)
  (bF:Gpoly.natDegree<=s) (hGne:Gpoly≠0)
  (bB:¬ ∃ Q':Jf9 (RatFunc F),kd2 Gpoly=kd2 Fpoly*Q') :
  Polynomial.resultant Fpoly Gpoly d s≠0:=by
 classical
 let A:=Jas (RatFunc F)
 let K:=FractionRing A
 have be:Function.Injective (algebraMap A K):=IsFractionRing.injective A K
 let Frat:A[X]:=kd2 Fpoly
 let Grat:A[X]:=kd2 Gpoly
 have aY:Frat.natDegree=d:=by
  rw[show Frat=Fpoly.map kd3 from rfl,
   Polynomial.natDegree_map_eq_of_injective fY,bG]
 have aZ:Grat.natDegree<=s:=by
  rw[show Grat=Gpoly.map kd3 from rfl,
   Polynomial.natDegree_map_eq_of_injective fY]
  exact bF
 have bl:Frat.IsPrimitive:=bt.isPrimitive (by rw[aY];omega)
 let FK:K[X]:=Frat.map (algebraMap A K)
 let GK:K[X]:=Grat.map (algebraMap A K)
 have bj:Irreducible FK:=bl.irreducible_iff_irreducible_map_fraction_map.mp bt
 have b7:¬ Frat∣Grat:=fun ⟨Q',hQ'⟩ => bB ⟨Q',hQ'⟩
 have bq:¬ FK∣GK:=fun h => b7 (bl.dvd_of_fraction_map_dvd_fraction_map h)
 have hcop:IsCoprime FK GK:=by
  let g:=EuclideanDomain.gcd FK GK
  have bE:IsUnit g:=by
   rcases EuclideanDomain.gcd_dvd_left FK GK with ⟨v,hv⟩
   rcases bj.isUnit_or_isUnit hv with hu|hu
   ·exact hu
   ·exfalso;apply bq
    rcases EuclideanDomain.gcd_dvd_right FK GK with ⟨w,hw⟩
    obtain ⟨u,rfl⟩:=hu
    exact ⟨(u⁻¹:K[X]ˣ)*w,by
     calc
      GK=g*w:=hw
      _=(g * ↑u)*(↑u⁻¹*w):=by rw[mul_assoc,Units.mul_inv_cancel_left]
      _=FK*(↑u⁻¹*w):=by rw[← hv]⟩
  obtain ⟨u,hu⟩:=bE
  refine ⟨EuclideanDomain.gcdA FK GK*(u⁻¹:K[X]ˣ),EuclideanDomain.gcdB FK GK*(u⁻¹:K[X]ˣ),?_⟩
  have bm:=EuclideanDomain.gcd_eq_gcd_ab FK GK
  change g=_ at bm
  rw[← hu] at bm
  calc
   EuclideanDomain.gcdA FK GK * ↑u⁻¹*FK+EuclideanDomain.gcdB FK GK * ↑u⁻¹*GK
    = (FK*EuclideanDomain.gcdA FK GK+GK*EuclideanDomain.gcdB FK GK) * ↑u⁻¹:=by ring
   _=↑u * ↑u⁻¹:=by rw[← bm]
   _=1:=Units.mul_inv u
 have b9:FK.resultant GK≠0:=Polynomial.resultant_ne_zero FK GK hcop
 have ba:FK.natDegree=d:=by
  rw[Polynomial.natDegree_map_eq_of_injective be,aY]
 have a_:GK.natDegree<=s:=by
  rw[Polynomial.natDegree_map_eq_of_injective be];exact aZ
 have bu:FK≠0:=bj.ne_zero
 have bf:FK.coeff d≠0:=by
  rw[← ba,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr bu
 have bD:FK.resultant GK d s≠0:=by
  have bx:GK.natDegree+(s-GK.natDegree)=s:=Nat.add_sub_of_le a_
  rw[← bx,Polynomial.resultant_add_right_deg]
  ·refine mul_ne_zero (pow_ne_zero _ bf) ?_
   rw[← ba]
   exact b9
  ·exact le_rfl
 intro h0
 apply bD
 let φ:Jas (Polynomial F) →+* K:=(algebraMap A K).comp kd3
 have bo:=Polynomial.resultant_map_map Fpoly Gpoly d s φ
 rw[h0,map_zero] at bo
 have bA:Fpoly.map φ=FK:=by
  dsimp only[φ,FK,Frat,kd2];rw[← Polynomial.map_map];rfl
 have bC:Gpoly.map φ=GK:=by
  dsimp only[φ,GK,Grat,kd2];rw[← Polynomial.map_map];rfl
 rw[bA,bC] at bo
 exact bo
section WeightedDeg
variable {A:Type*} [CommRing A] [IsDomain A]
lemma fU (k:ℕ) :
  ucT.Weighted.ubm (0:Polynomial (Polynomial A)) k=0:=by
 simp[ucT.Weighted.ubm]
lemma gZ (k:ℕ) :
  ucT.Weighted.ubm (1:Polynomial (Polynomial A)) k=0:=by
 classical
 apply Nat.le_zero.mp
 unfold ucT.Weighted.ubm
 apply Finset.sup_le;intro j hj
 have aY:j=0:=by
  by_contra hne
  have:(1:Polynomial (Polynomial A)).coeff j=0:=by simp[coeff_one,hne]
  exact (Polynomial.mem_support_iff.mp hj) this
 subst aY;simp
lemma g_ (p:Polynomial (Polynomial A)) (k:ℕ) :
  ucT.Weighted.ubm (-p) k =
   ucT.Weighted.ubm p k:=by
 unfold ucT.Weighted.ubm
 rw[Polynomial.support_neg]
 apply Finset.sup_congr rfl;intro j _
 simp[Polynomial.coeff_neg,Polynomial.natDegree_neg]
lemma h_ (p q:Polynomial (Polynomial A)) (k:ℕ) :
  ucT.Weighted.ubm (p+q) k<=
   max (ucT.Weighted.ubm p k)
     (ucT.Weighted.ubm q k):=by
 classical
 conv_lhs => unfold ucT.Weighted.ubm
 apply Finset.sup_le;intro j hj
 have aY:p.coeff j+q.coeff j≠0:=by
  rw[← Polynomial.coeff_add];exact Polynomial.mem_support_iff.mp hj
 rw[Polynomial.coeff_add]
 by_cases hp:p.coeff j=0
 ·rw[hp,zero_add]
  have hq:q.coeff j≠0:=by simpa [hp] using aY
  exact (ucT.Weighted.ukg q k j hq).trans (le_max_right _ _)
 ·by_cases hq:q.coeff j=0
  ·rw[hq,add_zero]
   exact (ucT.Weighted.ukg p k j hp).trans (le_max_left _ _)
  ·have hadd:(p.coeff j+q.coeff j).natDegree<=max (p.coeff j).natDegree (q.coeff j).natDegree:=
    Polynomial.natDegree_add_le _ _
   have hp':=ucT.Weighted.ukg p k j hp
   have hq':=ucT.Weighted.ukg q k j hq
   omega
lemma iq (u:ℤˣ) (p:Polynomial (Polynomial A)) (k:ℕ) :
  ucT.Weighted.ubm (u • p) k<=
   ucT.Weighted.ubm p k:=by
 rw[Units.smul_def]
 rcases Int.units_eq_one_or u with rfl|rfl
 ·simp
 ·simp[g_]
lemma iA {α:Type*} (S:Finset α)
  (f:α ->Polynomial (Polynomial A)) (k B:ℕ)
  (hf:∀ x∈S,ucT.Weighted.ubm (f x) k<=B) :
  ucT.Weighted.ubm (∑ x∈S,f x) k<=B:=by
 classical
 induction S using Finset.induction_on with
 | empty => simp[fU]
 | insert a s ha ih =>
   rw[Finset.sum_insert ha]
   exact (h_ _ _ k).trans
    (max_le (hf a (Finset.mem_insert_self a s))
     (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))
lemma gJ (p q:Polynomial (Polynomial A)) (k:ℕ) :
  ucT.Weighted.ubm (p*q) k<=
   ucT.Weighted.ubm p k+ucT.Weighted.ubm q k:=by
 by_cases hp:p=0
 ·simp[hp,fU]
 by_cases hq:q=0
 ·simp[hq,fU]
 exact ucT.Weighted.YQX p q k hp hq
lemma gL {α:Type*} (S:Finset α)
  (f:α ->Polynomial (Polynomial A)) (k:ℕ) :
  ucT.Weighted.ubm (∏ x∈S,f x) k<=
   ∑ x∈S,ucT.Weighted.ubm (f x) k:=by
 classical
 induction S using Finset.induction_on with
 | empty => simp[gZ]
 | insert a s ha ih =>
   rw[Finset.prod_insert ha,Finset.sum_insert ha]
   exact (gJ _ _ k).trans (Nat.add_le_add_left ih _)
lemma gM (Q:Jf9 A) (wY W k:ℕ)
  (hw:wdeg wY Q<=W) (hk:Q.coeff k≠0) :
  ucT.Weighted.ubm (Q.coeff k) wY+k*(wY-1)<=W:=by
 classical
 have hsup:ucT.Weighted.ubm (Q.coeff k) wY<=W-k*(wY-1)/\
   k*(wY-1)<=W:=by
  have b9:k*(wY-1)<=W:=by
   have b7:(Q.coeff k).coeff (Q.coeff k).natDegree≠0:=
    Polynomial.leadingCoeff_ne_zero.mpr hk
   have ba:((Q.coeff k).coeff (Q.coeff k).natDegree).coeff
     ((Q.coeff k).coeff (Q.coeff k).natDegree).natDegree≠0:=
    Polynomial.leadingCoeff_ne_zero.mpr b7
   have aY:=(ug4 wY W Q).mp hw k (Q.coeff k).natDegree _ ba
   omega
  refine ⟨?_,b9⟩
  unfold ucT.Weighted.ubm
  apply Finset.sup_le;intro j hj
  have a_:(Q.coeff k).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have aZ:((Q.coeff k).coeff j).coeff ((Q.coeff k).coeff j).natDegree≠0:=
   Polynomial.leadingCoeff_ne_zero.mpr a_
  have aY:=(ug4 wY W Q).mp hw k j _ aZ
  have hmul:wY*j=j*wY:=Nat.mul_comm wY j
  omega
 omega
theorem uu4 (Fpoly Gpoly:Jf9 A)
  (wY W_F W d s:ℕ)
  (bt:wdeg wY Fpoly<=W_F) (bm:wdeg wY Gpoly<=W)
  (b7:d*(wY-1)<=W_F) :
  ucT.Weighted.ubm (Polynomial.resultant Fpoly Gpoly d s) wY<=
   d*W+s*(W_F-d*(wY-1)):=by
 classical
 rw[Polynomial.resultant,Matrix.det_apply]
 apply iA
 intro σ _
 refine (iq _ _ wY).trans ?_
 by_cases hzero:∃ j:Fin (d+s),Polynomial.sylvester Fpoly Gpoly d s (σ j) j=0
 ·obtain ⟨j,hj⟩:=hzero
  have h0:(∏ i:Fin (d+s),Polynomial.sylvester Fpoly Gpoly d s (σ i) i)=0:=
   Finset.prod_eq_zero (Finset.mem_univ j) hj
  rw[h0,fU];exact Nat.zero_le _
 ·push Not at hzero
  let jr:Fin d-> ℕ:=fun r' => (σ (Fin.castAdd s r')).val-r'.val
  let ir:Fin s-> ℕ:=fun r => (σ (Fin.natAdd d r)).val-r.val
  have aY :
   (∀ r':Fin d,r'.val<=(σ (Fin.castAdd s r')).val/\
    (σ (Fin.castAdd s r')).val<=r'.val+s/\
    Polynomial.sylvester Fpoly Gpoly d s (σ (Fin.castAdd s r')) (Fin.castAdd s r') =
     Gpoly.coeff (jr r'))/\
   (∀ r:Fin s,r.val<=(σ (Fin.natAdd d r)).val/\
    (σ (Fin.natAdd d r)).val<=r.val+d/\
    Polynomial.sylvester Fpoly Gpoly d s (σ (Fin.natAdd d r)) (Fin.natAdd d r) =
     Fpoly.coeff (ir r)):=by
   constructor
   ·intro r'
    have aZ:=hzero (Fin.castAdd s r')
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc] at aZ ⊢
    split_ifs at aZ ⊢ with hc
    ·exact ⟨hc.1,hc.2,rfl⟩
    ·exact absurd rfl aZ
   ·intro r
    have aZ:=hzero (Fin.natAdd d r)
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at aZ ⊢
    split_ifs at aZ ⊢ with hc
    ·exact ⟨hc.1,hc.2,rfl⟩
    ·exact absurd rfl aZ
  have bl:(∑ r:Fin s,ir r)+(∑ r':Fin d,jr r')=d*s:=by
   have hperm_sum : ∑ k:Fin (d+s),(σ k).val = ∑ k:Fin (d+s),k.val:=
    Equiv.sum_comp σ (fun k:Fin (d+s) => k.val)
   have hsplit_σ : ∑ k:Fin (d+s),(σ k).val =
     (∑ r':Fin d,(σ (Fin.castAdd s r')).val) +
     (∑ r:Fin s,(σ (Fin.natAdd d r)).val):=Fin.sum_univ_add _
   have hsplit_id : ∑ k:Fin (d+s),k.val =
     (∑ r':Fin d,r'.val)+(∑ r:Fin s,(d+r.val)):=by
    rw[Fin.sum_univ_add];rfl
   have hG:(∑ r':Fin d,jr r')+(∑ r':Fin d,r'.val) =
     ∑ r':Fin d,(σ (Fin.castAdd s r')).val:=by
    rw[← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro r' _
    have h1:=(aY.1 r').1;dsimp[jr];omega
   have hF:(∑ r:Fin s,ir r)+(∑ r:Fin s,r.val) =
     ∑ r:Fin s,(σ (Fin.natAdd d r)).val:=by
    rw[← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro r _
    have h1:=(aY.2 r).1;dsimp[ir];omega
   have hadd_id : ∑ r:Fin s,(d+r.val)=s*d + ∑ r:Fin s,r.val:=by
    rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   have hcomm:s*d=d*s:=mul_comm s d
   omega
  have hprod_le:ucT.Weighted.ubm
     (∏ j:Fin (d+s),Polynomial.sylvester Fpoly Gpoly d s (σ j) j) wY<=
    (∑ r':Fin d,ucT.Weighted.ubm (Gpoly.coeff (jr r')) wY) +
    (∑ r:Fin s,ucT.Weighted.ubm (Fpoly.coeff (ir r)) wY):=by
   rw[Fin.prod_univ_add]
   refine (gJ _ _ wY).trans ?_
   apply Nat.add_le_add
   ·refine (gL _ _ wY).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl;intro r' _;rw[(aY.1 r').2.2]
   ·refine (gL _ _ wY).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl;intro r _;rw[(aY.2 r).2.2]
  have hsumG:(∑ r':Fin d,ucT.Weighted.ubm (Gpoly.coeff (jr r')) wY) +
    (∑ r':Fin d,jr r')*(wY-1)<=d*W:=by
   rw[Finset.sum_mul,← Finset.sum_add_distrib]
   calc
    _<= ∑ _r':Fin d,W:=Finset.sum_le_sum fun r' _ => by
       have aZ:Gpoly.coeff (jr r')≠0:=by
        rw[← (aY.1 r').2.2];exact hzero (Fin.castAdd s r')
       exact gM Gpoly wY W (jr r') bm aZ
    _=d*W:=by simp
  have hsumF:(∑ r:Fin s,ucT.Weighted.ubm (Fpoly.coeff (ir r)) wY) +
    (∑ r:Fin s,ir r)*(wY-1)<=s*W_F:=by
   rw[Finset.sum_mul,← Finset.sum_add_distrib]
   calc
    _<= ∑ _r:Fin s,W_F:=Finset.sum_le_sum fun r _ => by
       have aZ:Fpoly.coeff (ir r)≠0:=by
        rw[← (aY.2 r).2.2];exact hzero (Fin.natAdd d r)
       exact gM Fpoly wY W_F (ir r) bt aZ
    _=s*W_F:=by simp
  have hmul_sub:s*(W_F-d*(wY-1))+d*s*(wY-1)=s*W_F:=by
   have h1:s*(W_F-d*(wY-1))=s*W_F-s*(d*(wY-1)):=Nat.mul_sub_left_distrib s _ _
   have h2:s*(d*(wY-1))<=s*W_F:=Nat.mul_le_mul_left s b7
   have h3:d*s*(wY-1)=s*(d*(wY-1)):=by ring
   omega
  have a_:((∑ r:Fin s,ir r)+(∑ r':Fin d,jr r'))*(wY-1)=d*s*(wY-1):=by
   rw[bl]
  rw[Nat.add_mul] at a_
  omega
theorem kda (Φ:Polynomial (Polynomial A)) (wY:ℕ)
  (aZ:0<wY) :
  Φ.natDegree<=ucT.Weighted.ubm Φ wY/wY:=by
 by_cases hΦ:Φ=0
 ·simp[hΦ]
 ·have aY:Φ.coeff Φ.natDegree≠0:=by
   rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hΦ
  have hw:=ucT.Weighted.ukg Φ wY Φ.natDegree aY
  rw[Nat.le_div_iff_mul_le aZ]
  have:Φ.natDegree*wY=wY*Φ.natDegree:=Nat.mul_comm _ _
  omega
end WeightedDeg
section DegZ
variable {F:Type*} [Field F]
def fF (Q:Jas (Polynomial F)) (D:ℕ):Prop:=
 ∀ j a,((Q.coeff j).coeff a).natDegree<=D
lemma fZ (D:ℕ):fF (F:=F) 0 D:=by
 intro j a;simp
lemma fJ:fF (F:=F) 1 0:=by
 intro j a
 by_cases hj:j=0
 ·subst hj;by_cases ha:a=0
  ·subst ha;simp
  ·simp[Polynomial.coeff_one,ha]
 ·simp[Polynomial.coeff_one,hj]
lemma fK {P Q:Jas (Polynomial F)} {D:ℕ}
  (hP:fF P D) (hQ:fF Q D):fF (P+Q) D:=by
 intro j a
 rw[Polynomial.coeff_add,Polynomial.coeff_add]
 exact (Polynomial.natDegree_add_le _ _).trans (max_le (hP j a) (hQ j a))
lemma fL {P:Jas (Polynomial F)} {D:ℕ} (hP:fF P D):fF (-P) D:=by
 intro j a
 rw[Polynomial.coeff_neg,Polynomial.coeff_neg,Polynomial.natDegree_neg]
 exact hP j a
lemma iB (u:ℤˣ) {P:Jas (Polynomial F)} {D:ℕ} (hP:fF P D) :
  fF (u • P) D:=by
 rw[Units.smul_def]
 rcases Int.units_eq_one_or u with rfl|rfl
 ·simpa using hP
 ·simpa using fL hP
lemma fO {α:Type*} (S:Finset α) (f:α ->Jas (Polynomial F)) (D:ℕ)
  (hf:∀ x∈S,fF (f x) D):fF (∑ x∈S,f x) D:=by
 classical
 induction S using Finset.induction_on with
 | empty => simp[fZ]
 | insert a s ha ih =>
   rw[Finset.sum_insert ha]
   exact fK (hf a (Finset.mem_insert_self a s))
    (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
lemma fG {P Q:Jas (Polynomial F)} {D1 D2:ℕ}
  (hP:fF P D1) (hQ:fF Q D2):fF (P*Q) (D1+D2):=by
 intro j a
 rw[Polynomial.coeff_mul,udi]
 refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun xy _ => ?_)
 dsimp only[Function.comp_apply]
 rw[Polynomial.coeff_mul]
 refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun uv _ => ?_)
 dsimp only[Function.comp_apply]
 exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hP xy.1 uv.1) (hQ xy.2 uv.2))
lemma gO {α:Type*} (S:Finset α) (f:α ->Jas (Polynomial F)) (D:ℕ)
  (hf:∀ x∈S,fF (f x) D):fF (∏ x∈S,f x) (S.card*D):=by
 classical
 induction S using Finset.induction_on with
 | empty => simpa using fJ (F:=F)
 | insert a s ha ih =>
   rw[Finset.prod_insert ha,Finset.card_insert_of_notMem ha,Nat.succ_mul,add_comm]
   exact fG (hf a (Finset.mem_insert_self a s))
    (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
theorem kd7 (Fpoly Gpoly:Jf9 (Polynomial F)) (d s D_ZF D_Z':ℕ)
  (aZ:∀ k j a,(((Fpoly.coeff k).coeff j).coeff a).natDegree<=D_ZF)
  (a_:∀ k j a,(((Gpoly.coeff k).coeff j).coeff a).natDegree<=D_Z') :
  ∀ j a,(((Polynomial.resultant Fpoly Gpoly d s).coeff j).coeff a).natDegree<=
   d*D_Z'+s*D_ZF:=by
 classical
 change fF (Polynomial.resultant Fpoly Gpoly d s) (d*D_Z'+s*D_ZF)
 rw[Polynomial.resultant,Matrix.det_apply]
 apply fO
 intro σ _
 apply iB
 rw[Fin.prod_univ_add]
 apply fG
 ·have aY:=gO (Finset.univ:Finset (Fin d))
   (fun r':Fin d => Polynomial.sylvester Fpoly Gpoly d s (σ (Fin.castAdd s r')) (Fin.castAdd s r')) D_Z'
   (fun r' _ => by
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc]
    split_ifs
    ·exact a_ _
    ·exact fZ D_Z')
  simpa only [Finset.card_univ,Fintype.card_fin] using aY
 ·have aY:=gO (Finset.univ:Finset (Fin s))
   (fun r:Fin s => Polynomial.sylvester Fpoly Gpoly d s (σ (Fin.natAdd d r)) (Fin.natAdd d r)) D_ZF
   (fun r _ => by
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc]
    split_ifs
    ·exact aZ _
    ·exact fZ D_ZF)
  simpa only [Finset.card_univ,Fintype.card_fin] using aY
end DegZ
lemma gP {F:Type*} [Field F]
  (H:Jf9 (Polynomial F)) (z:F) (P:Polynomial F) :
  (H.map (uiw.YQF z P)).eval P.derivative =
   Jsy (ubu H z) P:=by
 unfold Jsy ubu uiw.YQF
 rw[Polynomial.map_map]
theorem uxP {F:Type*} [Field F]
  (Fpoly Gpoly:Jf9 (Polynomial F)) (d s:ℕ)
  (bf:Fpoly.natDegree<=d) (be:Gpoly.natDegree<=s) (hpos:0<d+s)
  (z:F) (P:Polynomial F)
  (hFvan:Jsy (ubu Fpoly z) P=0)
  (a_:Jsy (ubu Gpoly z) P=0) :
  triEval (Polynomial.resultant Fpoly Gpoly d s) z P=0:=by
 let ψ:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 let φ:Jas (Polynomial F) →+* Polynomial F:=uiw.YQF z P
 let χ:Jas (Polynomial F) →+* RatFunc F:=ψ.comp φ
 have aZ:(Fpoly.map χ).eval (ψ P.derivative)=0:=by
  dsimp only[χ]
  rw[← Polynomial.map_map,Polynomial.eval_map_apply,gP,hFvan,map_zero]
 have b9:(Gpoly.map χ).eval (ψ P.derivative)=0:=by
  dsimp only[χ]
  rw[← Polynomial.map_map,Polynomial.eval_map_apply,gP,a_,map_zero]
 have b7:Polynomial.resultant (Fpoly.map χ) (Gpoly.map χ) d s=0:=by
  have hPdeg:(Fpoly.map χ).natDegree<=d:=Polynomial.natDegree_map_le.trans bf
  have aY:(Gpoly.map χ).natDegree<=s:=Polynomial.natDegree_map_le.trans be
  by_cases hne:Fpoly.map χ≠0\/Gpoly.map χ≠0
  ·have ba:Polynomial.resultant (Fpoly.map χ) (Gpoly.map χ)=0:=by
    rw[Polynomial.resultant_eq_zero_iff]
    refine ⟨hne,?_⟩
    rintro ⟨a,b,hab⟩
    have heval:=congrArg (fun q:(RatFunc F)[X] => q.eval (ψ P.derivative)) hab
    simp[Polynomial.eval_add,Polynomial.eval_mul,aZ,b9] at heval
   have hm:(Fpoly.map χ).natDegree+(d-(Fpoly.map χ).natDegree)=d:=Nat.add_sub_of_le hPdeg
   have hn:(Gpoly.map χ).natDegree+(s-(Gpoly.map χ).natDegree)=s:=Nat.add_sub_of_le aY
   rw[← hm,← hn,Polynomial.resultant_add_left_deg]
   ·rw[Polynomial.resultant_add_right_deg]
    ·simp[ba]
    ·exact le_rfl
   ·exact le_rfl
  ·push Not at hne
   rcases hne with ⟨h0F,h0G⟩
   rw[h0F,h0G]
   rcases d with _|d'<;>rcases s with _|s'<;>simp_all
 have hcomm:=Polynomial.resultant_map_map Fpoly Gpoly d s χ
 rw[b7] at hcomm
 have hψ:ψ (triEval (Polynomial.resultant Fpoly Gpoly d s) z P)=0:=by
  exact hcomm.symm
 exact (IsFractionRing.injective (Polynomial F) (RatFunc F)) (by rw[map_zero];exact hψ)
section Deg1LineOrd
variable {F:Type*} [Field F] [CharP F 2]
noncomputable def uiq (x0:F) (y0:Polynomial F) :
  Jas (Polynomial F) →+* Jas (Polynomial F):=
 (Polynomial.mapRingHom (Polynomial.compRingHom (Polynomial.X+Polynomial.C (Polynomial.C x0)))).comp
  (Polynomial.compRingHom (Polynomial.X+Polynomial.C (Polynomial.C y0)))
lemma u0S (x0:F) (y0:Polynomial F) (Q:Jas (Polynomial F)) :
 uiq x0 y0 Q=YQz Q x0 y0:=rfl
lemma kdf (x0:F) (y0:Polynomial F) (p:Polynomial (Polynomial F)) :
  uiq x0 y0 (Polynomial.C p)=Polynomial.C (p.comp (Polynomial.X+Polynomial.C (Polynomial.C x0))):=by
 simp[uiq]
lemma u7h (x0:F) (y0 c:Polynomial F) :
  uiq x0 y0 (Polynomial.C (Polynomial.C c))=Polynomial.C (Polynomial.C c):=by
 simp[uiq]
lemma kdb (x0:F) (y0:Polynomial F) :
  uiq x0 y0 Polynomial.X=Polynomial.X+Polynomial.C (Polynomial.C y0):=by
 simp[uiq]
lemma kdc (x0:F) (y0:Polynomial F) :
  uiq x0 y0 (Polynomial.C Polynomial.X) =
   Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0)):=by
 simp[uiq]
theorem unr {B:Type*} [CommRing B] [CharP B 2]
  (Fpoly Gpoly:B[X]) (s:ℕ) :
  Polynomial.resultant Fpoly Gpoly 1 s =
   ∑ j∈Finset.range (s+1),Gpoly.coeff j*Fpoly.coeff 0 ^ j*Fpoly.coeff 1 ^ (s-j):=by
 classical
 have bu:(-1:B)=1:=by
  have h2:(2:B)=0:=CharTwo.two_eq_zero
  calc
   (-1:B) = -1+2:=by rw[h2,add_zero]
   _=1:=by ring
 have ba:∀ (u:ℤˣ) (x:B),u • x=x:=by
  intro u x
  rcases Int.units_eq_one_or u with rfl|rfl
  ·simp
  ·rw[Units.smul_def,Units.val_neg,Units.val_one,neg_one_zsmul,← neg_one_mul,bu,one_mul]
 let mkPerm (j:Fin (s+1)):Equiv.Perm (Fin (1+s)):=
  {toFun:=fun k =>
    if hk:k.val=0 then ⟨j.val,by omega⟩
    else if k.val-1<j.val then ⟨k.val-1,by omega⟩
    else ⟨k.val,by omega⟩
   invFun:=fun i =>
    if i.val=j.val then ⟨0,by omega⟩
    else if hij:i.val<j.val then ⟨i.val+1,by have:=j.isLt;omega⟩
    else ⟨i.val,by omega⟩
   left_inv:=fun k => by
    ext;dsimp only
    by_cases hk:k.val=0
    ·simp[hk]
    ·by_cases hlt:k.val-1<j.val
     ·have bm:k.val-1≠j.val:=by omega
      simp only[hk,hlt,↓reduceDIte,↓reduceIte,bm];omega
     ·have bm:k.val≠j.val:=by omega
      have a_:¬ k.val<j.val:=by omega
      simp only[hk,hlt,↓reduceDIte,↓reduceIte,bm,a_]
   right_inv:=fun i => by
    ext;dsimp only
    by_cases heq:i.val=j.val
    ·simp[heq]
    ·by_cases hlt:i.val<j.val
     ·have aZ:i.val+1≠0:=by omega
      have hlt':i.val+1-1<j.val:=by omega
      simp only[heq,hlt,↓reduceIte,aZ,↓reduceDIte,hlt'];omega
     ·have aZ:i.val≠0:=by omega
      have a_:¬ i.val-1<j.val:=by omega
      simp only[heq,hlt,↓reduceIte,aZ,↓reduceDIte,a_] }
 have bo:Function.Injective mkPerm:=by
  intro j1 j2 h
  have h0:=congrArg (fun p:Equiv.Perm (Fin (1+s)) => (p ⟨0,by omega⟩).val) h
  simp[mkPerm] at h0
  exact Fin.ext h0
 have bj:∀ j:Fin (s+1),
   (∏ k:Fin (1+s),Polynomial.sylvester Fpoly Gpoly 1 s (mkPerm j k) k) =
    Gpoly.coeff j.val*Fpoly.coeff 0 ^ j.val*Fpoly.coeff 1 ^ (s-j.val):=by
  intro j
  rw[Fin.prod_univ_add,Fin.prod_univ_one]
  have h0:Polynomial.sylvester Fpoly Gpoly 1 s (mkPerm j (Fin.castAdd s 0)) (Fin.castAdd s 0) =
    Gpoly.coeff j.val:=by
   simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc,mkPerm,
    Equiv.coe_fn_mk,Fin.val_castAdd,Fin.val_zero,↓reduceDIte,Nat.zero_le,zero_add,
    Nat.le_of_lt_succ j.isLt,and_self,↓reduceIte,Nat.sub_zero]
  rw[h0]
  have bq:(∏ r:Fin s,
    Polynomial.sylvester Fpoly Gpoly 1 s (mkPerm j (Fin.natAdd 1 r)) (Fin.natAdd 1 r)) =
    Fpoly.coeff 0 ^ j.val*Fpoly.coeff 1 ^ (s-j.val):=by
   have bF:∀ r:Fin s,
     Polynomial.sylvester Fpoly Gpoly 1 s (mkPerm j (Fin.natAdd 1 r)) (Fin.natAdd 1 r) =
      if r.val<j.val then Fpoly.coeff 0 else Fpoly.coeff 1:=by
    intro r
    have aZ:(Fin.natAdd 1 r).val≠0:=by simp
    have bf:(Fin.natAdd 1 r).val-1=r.val:=by simp
    simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc,
     mkPerm,Equiv.coe_fn_mk,aZ,↓reduceDIte,bf]
    by_cases hlt:r.val<j.val
    ·have hb:r.val<=r.val/\r.val<=r.val+1:=by omega
     simp only[hlt,↓reduceIte,hb,and_self,Nat.sub_self]
    ·have hb:r.val<=(Fin.natAdd 1 r).val/\(Fin.natAdd 1 r).val<=r.val+1:=by simp;omega
     have hsub:(Fin.natAdd 1 r).val-r.val=1:=by simp
     simp only[hlt,↓reduceIte,hb,and_self,hsub]
   simp_rw[bF]
   rw[Finset.prod_ite,Finset.prod_const,Finset.prod_const]
   have bC:(Finset.univ.filter fun r:Fin s => r.val<j.val).card=j.val:=by
    have bE:(Finset.univ.filter fun r:Fin s => r.val<j.val) =
      (Finset.range j.val).attach.image fun x => ⟨x.1,by have:=Finset.mem_range.mp x.2;omega⟩:=by
     ext r;simp only[Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,
      Finset.mem_attach,Subtype.exists,Finset.mem_range]
     constructor
     ·intro hlt;exact ⟨r.val,hlt,Fin.ext rfl⟩
     ·rintro ⟨a,ha,hEq⟩;rw[← congrArg Fin.val hEq];exact ha
    rw[bE,Finset.card_image_of_injective]
    ·simp
    ·intro a b h;exact Subtype.ext (congrArg Fin.val h)
   have bG:(Finset.univ.filter fun r:Fin s => ¬ r.val<j.val).card=s-j.val:=by
    have bD:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset (Fin s)))
     (p:=fun r:Fin s => r.val<j.val)
    simp only[Finset.card_univ,Fintype.card_fin,bC] at bD
    omega
   rw[bC,bG]
  rw[bq,mul_assoc]
 have b7:∀ σ:Equiv.Perm (Fin (1+s)),(∀ j:Fin (s+1),σ≠mkPerm j) →
   (∏ k:Fin (1+s),Polynomial.sylvester Fpoly Gpoly 1 s (σ k) k)=0:=by
  intro σ bm
  by_contra hprod_ne
  have bH:∀ k:Fin (1+s),Polynomial.sylvester Fpoly Gpoly 1 s (σ k) k≠0:=
   fun k hk => hprod_ne (Finset.prod_eq_zero (Finset.mem_univ k) hk)
  have bl:∀ r:Fin s,r.val<=(σ (Fin.natAdd 1 r)).val/\(σ (Fin.natAdd 1 r)).val<=r.val+1:=by
   intro r
   have h:=bH (Fin.natAdd 1 r)
   simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc] at h
   split_ifs at h with hc
   ·exact hc
   ·exact absurd rfl h
  let j0:Fin (s+1):=⟨(σ ⟨0,by omega⟩).val,by have:=(σ ⟨0,by omega⟩).isLt;omega⟩
  have bA:∀ r:ℕ,(hr:r<s)->r<j0.val->(σ (Fin.natAdd 1 ⟨r,hr⟩)).val=r:=by
   intro r
   induction r using Nat.strong_induction_on with
   | _ r ih =>
     intro hr hlt
     let tgt:Fin (1+s):=⟨r,by omega⟩
     let k:=σ.symm tgt
     have bt:k.val≠0:=by
      intro h0
      have be:k=⟨0,by omega⟩:=Fin.ext h0
      have h1:=congrArg (fun x:Fin (1+s) => x.val) (σ.apply_symm_apply tgt)
      rw[show σ (σ.symm tgt)=σ k from rfl,be] at h1
      dsimp[tgt,j0] at h1 hlt
      omega
     let r':Fin s:=⟨k.val-1,by have:=k.isLt;omega⟩
     have aY:k=Fin.natAdd 1 r':=Fin.ext (by simp[r'];omega)
     have hσr':(σ (Fin.natAdd 1 r')).val=r:=by
      rw[← aY];exact congrArg Fin.val (σ.apply_symm_apply tgt)
     have hb:=bl r'
     rw[hσr'] at hb
     by_cases heq:r'.val=r
     ·have hr'_eq:r'=⟨r,hr⟩:=Fin.ext heq
      rwa [hr'_eq] at hσr'
     ·have hlt':r'.val < r:=by omega
      have b9:=ih r'.val hlt' r'.isLt (by omega)
      rw[show (⟨r'.val,r'.isLt⟩:Fin s)=r' from rfl,hσr'] at b9
      omega
  have bx:∀ d':ℕ,(hd':d'<s)->j0.val<=s-1-d' →
    (σ (Fin.natAdd 1 ⟨s-1-d',by omega⟩)).val=(s-1-d')+1:=by
   intro d'
   induction d' using Nat.strong_induction_on with
   | _ d' ih =>
     intro hd' hge
     let r:=s-1-d'
     let tgt:Fin (1+s):=⟨r+1,by omega⟩
     let k:=σ.symm tgt
     have bt:k.val≠0:=by
      intro h0
      have be:k=⟨0,by omega⟩:=Fin.ext h0
      have h1:=congrArg (fun x:Fin (1+s) => x.val) (σ.apply_symm_apply tgt)
      rw[show σ (σ.symm tgt)=σ k from rfl,be] at h1
      dsimp[tgt,j0,r] at h1 hge
      omega
     let r':Fin s:=⟨k.val-1,by have:=k.isLt;omega⟩
     have aY:k=Fin.natAdd 1 r':=Fin.ext (by simp[r'];omega)
     have hσr':(σ (Fin.natAdd 1 r')).val=r+1:=by
      rw[← aY];exact congrArg Fin.val (σ.apply_symm_apply tgt)
     have hb:=bl r'
     rw[hσr'] at hb
     by_cases heq:r'.val=r
     ·have hr'_eq:r'=⟨r,by omega⟩:=Fin.ext heq
      rwa [hr'_eq] at hσr'
     ·have hgt':r < r'.val:=by omega
      let d'':=s-1-r'.val
      have hd''_lt:d''<d':=by dsimp[d'',r];omega
      have b9:=ih d'' hd''_lt (by dsimp[d''];omega) (by dsimp[d'',r] at hgt' ⊢;omega)
      have hr''_eq:(⟨s-1-d'',by omega⟩:Fin s)=r':=Fin.ext (by dsimp[d''];omega)
      rw[hr''_eq,hσr'] at b9
      dsimp[d'',r] at b9 hgt';omega
  apply bm j0
  ext k
  by_cases hk:k.val=0
  ·have bt:k=⟨0,by omega⟩:=Fin.ext hk
   rw[bt];simp[mkPerm,j0]
  ·let r:Fin s:=⟨k.val-1,by have:=k.isLt;omega⟩
   have aY:k=Fin.natAdd 1 r:=Fin.ext (by simp[r];omega)
   rw[aY]
   have aZ:(Fin.natAdd 1 r).val≠0:=by simp
   have bf:(Fin.natAdd 1 r).val-1=r.val:=by simp
   simp only[mkPerm,Equiv.coe_fn_mk,aZ,↓reduceDIte,bf]
   by_cases hlt:r.val<j0.val
   ·simp only[hlt,↓reduceIte]
    exact bA r.val r.isLt hlt
   ·simp only[hlt,↓reduceIte]
    have hrlt:=r.isLt
    have h1:=bx (s-1-r.val) (by omega) (by omega)
    have bB:(⟨s-1-(s-1-r.val),by omega⟩:Fin s)=r:=Fin.ext (by dsimp only;omega)
    rw[bB] at h1
    have hval:(Fin.natAdd 1 r).val=r.val+1:=by simp;omega
    omega
 rw[Polynomial.resultant,Matrix.det_apply]
 simp_rw[ba]
 have hS:(Finset.univ.image mkPerm:Finset (Equiv.Perm (Fin (1+s)))) ⊆ Finset.univ:=
  Finset.subset_univ _
 rw[← Finset.sum_subset hS]
 ·rw[Finset.sum_image (fun a _ b _ h => bo h)]
  simp_rw[bj]
  rw[Fin.sum_univ_eq_sum_range (fun j => Gpoly.coeff j*Fpoly.coeff 0 ^ j*Fpoly.coeff 1 ^ (s-j)) (s+1)]
 ·intro σ _ hnot
  apply b7 σ
  intro j hj
  exact hnot (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,hj.symm⟩)
def fC {A:Type*} [CommRing A] (S:Jas A) (r:ℕ):Prop:=
 ∀ a b,a+b < r->(S.coeff b).coeff a=0
lemma gQ {A:Type*} [CommRing A] (S:Jas A):fC S 0:=by
 intro a b hab;omega
lemma f_ {A:Type*} [CommRing A] (r:ℕ):fC (0:Jas A) r:=by
 intro a b _;simp
lemma gR {A:Type*} [CommRing A] {S:Jas A} {r1 r2:ℕ}
  (h:r1<=r2) (hS:fC S r2):fC S r1:=
 fun a b hab => hS a b (lt_of_lt_of_le hab h)
lemma fV {A:Type*} [CommRing A] {S1 S2:Jas A} {r:ℕ}
  (h1:fC S1 r) (h2:fC S2 r):fC (S1+S2) r:=by
 intro a b hab
 rw[Polynomial.coeff_add,Polynomial.coeff_add,h1 a b hab,h2 a b hab,add_zero]
lemma gk {A α:Type*} [CommRing A] (T:Finset α) (f:α ->Jas A) (r:ℕ)
  (hf:∀ x∈T,fC (f x) r):fC (∑ x∈T,f x) r:=by
 classical
 induction T using Finset.induction_on with
 | empty => simp[f_]
 | insert a s ha ih =>
   rw[Finset.sum_insert ha]
   exact fV (hf a (Finset.mem_insert_self a s))
    (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
lemma gA {A:Type*} [CommRing A] {S1 S2:Jas A} {r1 r2:ℕ}
  (h1:fC S1 r1) (h2:fC S2 r2):fC (S1*S2) (r1+r2):=by
 intro a b hab
 rw[Polynomial.coeff_mul,udi]
 apply Finset.sum_eq_zero;intro xy hxy
 have hxy':xy.1+xy.2=b:=Finset.mem_antidiagonal.mp hxy
 rw[Polynomial.coeff_mul]
 apply Finset.sum_eq_zero;intro uv huv
 have huv':uv.1+uv.2=a:=Finset.mem_antidiagonal.mp huv
 by_cases hlt1:uv.1+xy.1 < r1
 ·rw[h1 uv.1 xy.1 hlt1,zero_mul]
 ·rw[h2 uv.2 xy.2 (by omega),mul_zero]
lemma fT {A:Type*} [CommRing A] {S:Jas A} {r:ℕ}
  (hS:fC S r) (n:ℕ):fC (S ^ n) (n*r):=by
 induction n with
 | zero => simp[gQ]
 | succ n ih =>
   rw[pow_succ,Nat.succ_mul]
   exact gA ih hS
lemma gC {A:Type*} [CommRing A] (c:A) {S:Jas A} {r:ℕ}
  (hS:fC S r):fC (Polynomial.C (Polynomial.C c)*S) r:=by
 simpa using gA (gQ (Polynomial.C (Polynomial.C c))) hS
lemma iC {A:Type*} [CommRing A]:fC (Polynomial.C (Polynomial.X ^ 2):Jas A) 2:=by
 intro a b hab
 by_cases hb:b=0
 ·subst hb
  rw[Polynomial.coeff_C,if_pos rfl,Polynomial.coeff_X_pow]
  simp[show a≠2 by omega]
 ·rw[Polynomial.coeff_C,if_neg hb,Polynomial.coeff_zero]
lemma iD {A:Type*} [CommRing A]:fC (Polynomial.X ^ 2:Jas A) 2:=by
 intro a b hab
 rw[Polynomial.coeff_X_pow]
 split_ifs with hb
 ·omega
 ·simp
def fE {A:Type*} [CommRing A] (H:JsD A) (d:ℕ):Prop:=
 ∀ p q j,(((H.coeff p).coeff q).coeff j)≠0->j<=2*p+d
lemma fP {A:Type*} [CommRing A] (c:A):fE (JQF c) 0:=by
 intro p q j hnz
 unfold JQF at hnz
 by_cases hp:p=0<;>by_cases hq:q=0<;>by_cases hj:j=0 <;>
  simp_all [Polynomial.coeff_C]
lemma gU {A:Type*} [CommRing A]:fE (JQZ (A:=A)) 0:=by
 intro p q j hnz
 unfold JQZ at hnz
 rw[Polynomial.coeff_X] at hnz
 split_ifs at hnz with hp
 ·subst hp
  by_cases hq:q=0<;>by_cases hj:j=0<;>simp_all [Polynomial.coeff_one]
 ·simp at hnz
lemma gX {A:Type*} [CommRing A]:fE (JQY (A:=A)) 0:=by
 intro p q j hnz
 unfold JQY at hnz
 by_cases hp:p=0
 ·subst hp
  rw[Polynomial.coeff_C,if_pos rfl,Polynomial.coeff_X] at hnz
  split_ifs at hnz with hq
  ·by_cases hj:j=0<;>simp_all [Polynomial.coeff_one]
  ·simp at hnz
 ·rw[Polynomial.coeff_C,if_neg hp] at hnz;simp at hnz
lemma gE {A:Type*} [CommRing A]:fE (JQX (A:=A)) 1:=by
 intro p q j hnz
 unfold JQX at hnz
 by_cases hp:p=0
 ·subst hp;rw[Polynomial.coeff_C,if_pos rfl] at hnz
  by_cases hq:q=0
  ·subst hq;rw[Polynomial.coeff_C,if_pos rfl,Polynomial.coeff_X] at hnz
   split_ifs at hnz with hj<;>[omega;simp at hnz]
  ·rw[Polynomial.coeff_C,if_neg hq] at hnz;simp at hnz
 ·rw[Polynomial.coeff_C,if_neg hp] at hnz;simp at hnz
lemma gG {A:Type*} [CommRing A] {H:JsD A} {d1 d2:ℕ}
  (hd:d1<=d2) (hH:fE H d1):fE H d2:=
 fun p q j hnz => (hH p q j hnz).trans (by omega)
lemma fR {A:Type*} [CommRing A] {H1 H2:JsD A} {d:ℕ}
  (h1:fE H1 d) (h2:fE H2 d):fE (H1+H2) d:=by
 intro p q j hnz
 rw[Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_add] at hnz
 by_cases c1:((H1.coeff p).coeff q).coeff j=0
 ·apply h2 p q j;simpa [c1] using hnz
 ·exact h1 p q j c1
lemma gI {A:Type*} [CommRing A] {H1 H2:JsD A} {d1 d2:ℕ}
  (h1:fE H1 d1) (h2:fE H2 d2):fE (H1*H2) (d1+d2):=by
 intro p q j hnz
 rw[Polynomial.coeff_mul,udi,udi] at hnz
 obtain ⟨pp,ba,a_⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
 have ba':pp.1+pp.2=p:=Finset.mem_antidiagonal.mp ba
 rw[Polynomial.coeff_mul,udi] at a_
 obtain ⟨qq,_,aZ⟩:=Finset.exists_ne_zero_of_sum_ne_zero a_
 rw[Polynomial.coeff_mul] at aZ
 obtain ⟨jj,be,aY⟩:=Finset.exists_ne_zero_of_sum_ne_zero aZ
 have be':jj.1+jj.2=j:=Finset.mem_antidiagonal.mp be
 have b9:((H1.coeff pp.1).coeff qq.1).coeff jj.1≠0:=left_ne_zero_of_mul aY
 have b7:((H2.coeff pp.2).coeff qq.2).coeff jj.2≠0:=right_ne_zero_of_mul aY
 have hb1:=h1 pp.1 qq.1 jj.1 b9
 have hb2:=h2 pp.2 qq.2 jj.2 b7
 omega
lemma fS {A:Type*} [CommRing A] {H:JsD A} {d:ℕ}
  (hH:fE H d) (n:ℕ):fE (H ^ n) (n*d):=by
 induction n with
 | zero =>
   rw[pow_zero,Nat.zero_mul]
   simpa [JQF] using fP (1:A)
 | succ n ih =>
   rw[pow_succ,Nat.succ_mul]
   exact gI ih hH
lemma iE {A:Type*} [CommRing A]:fE (JQT (A:=A)) 0:=by
 unfold JQT
 apply fR
 ·simpa using fS (gX (A:=A)) 2
 ·intro p q j hnz
  have hmul:=gI (gU (A:=A)) (fS (gE (A:=A)) 2)
  have aY:(((JQZ (A:=A)*JQX ^ 2).coeff p).coeff q).coeff j =
    if p=1/\q=0/\j=2 then 1 else 0:=by
   unfold JQZ JQX
   rw[← map_pow,← map_pow]
   cases p with
   | zero => simp[Polynomial.coeff_X_mul_zero]
   | succ p' =>
     rw[Polynomial.coeff_X_mul]
     by_cases hp:p'=0
     ·subst hp
      simp only[Nat.reduceEqDiff,↓reduceIte,true_and,Polynomial.coeff_C_zero,
       Polynomial.coeff_C,Polynomial.coeff_X_pow]
      by_cases hq:q=0
      ·subst hq;simp only[↓reduceIte,true_and];by_cases hj:j=2<;>simp[hj,eq_comm]
      ·simp[hq]
     ·have aZ:p'+1≠1:=by omega
      simp only[hp,aZ,↓reduceIte,false_and,Polynomial.coeff_C,Polynomial.coeff_zero]
  rw[aY] at hnz
  split_ifs at hnz with h
  ·omega
  ·exact absurd rfl hnz
lemma iF {A α:Type*} [CommRing A] (T:Finset α) (f:α ->JsD A) (d:ℕ)
  (hf:∀ x∈T,fE (f x) d):fE (∑ x∈T,f x) d:=by
 classical
 induction T using Finset.induction_on with
 | empty => intro p q j hnz;simp at hnz
 | insert a s ha ih =>
   rw[Finset.sum_insert ha]
   exact fR (hf a (Finset.mem_insert_self a s))
    (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
lemma iG {A:Type*} [CommRing A] (x0 y0:A) (e:ℕ × ℕ × ℕ × ℕ) :
  fE (udF x0 y0 e) (e.1+e.2.1):=by
 unfold udF
 have h1:fE (JQX (A:=A) ^ e.1) e.1:=by simpa using fS gE e.1
 have h2:fE ((JQF y0+JQF x0*JQX+JQY) ^ e.2.1) e.2.1:=by
  have hbase:fE (JQF y0+JQF x0*JQX+JQY) 1:=by
   apply fR
   ·apply fR (gG (by omega) (fP y0))
    simpa using gI (fP x0) gE
   ·exact gG (by omega) gX
  simpa using fS hbase e.2.1
 have h3:fE ((JQF (x0 ^ 2)+JQZ) ^ e.2.2.2) 0:=by
  simpa using fS (fR (fP _) gU) e.2.2.2
 have h4:fE ((JQF (y0 ^ 2)+JQT) ^ e.2.2.1) 0:=by
  simpa using fS (fR (fP _) iE) e.2.2.1
 simpa using gI (gI (gI h1 h2) h3) h4
private lemma av {K:Type*} [Field K] (c v s:K) (hs:s≠0) (p j:ℕ)
  (hj:j<=2*p+1) :
  c*s ^ (2*p+1-j)*v ^ j=s*(c*(v ^ j/s ^ j)*(s ^ 2) ^ p):=by
 have aZ:s ^ (2*p+1-j)*s ^ j=s*(s ^ 2) ^ p:=by
  rw[← pow_mul,← pow_succ',← pow_add];congr 1;omega
 have aY:s ^ j≠0:=pow_ne_zero j hs
 apply mul_right_cancel₀ aY
 calc
  c*s ^ (2*p+1-j)*v ^ j*s ^ j
   = c*v ^ j*(s ^ (2*p+1-j)*s ^ j):=by ring
  _=c*v ^ j*(s*(s ^ 2) ^ p):=by rw[aZ]
  _=s*(c*(v ^ j/s ^ j*s ^ j)*(s ^ 2) ^ p):=by rw[div_mul_cancel₀ _ aY];ring
  _=s*(c*(v ^ j/s ^ j)*(s ^ 2) ^ p)*s ^ j:=by ring
private lemma aw {K:Type*} [Field K] (s v f0 f1:K) (hs:s≠0) :
  s*(f0+f1*(v/s))=v*f1+s*f0:=by
 calc
  s*(f0+f1*(v/s))
   = f1*(v/s*s)+s*f0:=by ring
  _=v*f1+s*f0:=by rw[div_mul_cancel₀ _ hs];ring
private lemma ap {R:Type*} [CommRing R] (h2:(2:R)=0) (u v:R) :
  (u+v) ^ 2=u ^ 2+v ^ 2:=by
 linear_combination u*v*h2
private lemma aA {R:Type*} [CommRing R] (h2:(2:R)=0) (y0 x0 v rvs:R) :
  y0+x0*rvs=(v+y0)+(v+x0*rvs):=by
 linear_combination -v*h2
private noncomputable def a8 {K:Type*} [Field K] (ι:Jas (Polynomial F) →+* K) :
  JsD (Polynomial F) →+* K:=
 Polynomial.eval₂RingHom
  (Polynomial.eval₂RingHom
   (Polynomial.eval₂RingHom (ι.comp (Polynomial.C.comp Polynomial.C))
    (ι Polynomial.X/ι (Polynomial.C Polynomial.X)))
   (0:K))
  (ι (Polynomial.C (Polynomial.X ^ 2)))
private noncomputable def ab {K:Type*} [Field K] (ι:Jas (Polynomial F) →+* K)
  (x0:F) (y0:Polynomial F):Jf9 (Polynomial F) →+* K:=
 Polynomial.eval₂RingHom (ι.comp (uiq x0 y0))
  (ι Polynomial.X/ι (Polynomial.C Polynomial.X))
private noncomputable def a9 (Floc:JsD (Polynomial F)):Jas (Polynomial F):=
 ∑ p∈Floc.support,∑ j∈((Floc.coeff p).coeff 0).support,
  Polynomial.C (Polynomial.C (((Floc.coeff p).coeff 0).coeff j)) *
   Polynomial.C (Polynomial.X ^ (2*p+1-j))*Polynomial.X ^ j
private lemma ai {K:Type*} [Field K] (ι:Jas (Polynomial F) →+* K)
  (c:Polynomial F):a8 ι (JQF c)=ι (Polynomial.C (Polynomial.C c)):=by
 simp only[a8,JQF,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply]
private lemma aj {K:Type*} [Field K] (ι:Jas (Polynomial F) →+* K) :
  a8 ι JQX=ι Polynomial.X/ι (Polynomial.C Polynomial.X):=by
 simp only[a8,JQX,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]
private lemma ak {K:Type*} [Field K] (ι:Jas (Polynomial F) →+* K) :
  a8 ι JQY=0:=by
 simp only[a8,JQY,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]
private lemma al {K:Type*} [Field K] (ι:Jas (Polynomial F) →+* K) :
  a8 ι JQZ=ι (Polynomial.C (Polynomial.X ^ 2)):=by
 simp only[a8,JQZ,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
private lemma aB {K:Type*} [Field K] (ι:Jas (Polynomial F) →+* K)
  (hιCX_ne:ι (Polynomial.C Polynomial.X)≠0) :
  a8 ι JQT=ι (Polynomial.X ^ 2):=by
 unfold JQT
 rw[map_add,map_pow,map_mul,map_pow,ak,al,aj]
 simp only[zero_pow (by norm_num:2≠0),zero_add,div_pow,map_pow]
 exact mul_div_cancel₀ _ (pow_ne_zero 2 hιCX_ne)
private lemma aC {K:Type*} [Field K] [CharP K 2]
  (ι:Jas (Polynomial F) →+* K) (hιCX_ne:ι (Polynomial.C Polynomial.X)≠0)
  (x0:F) (y0:Polynomial F) (e:ℕ × ℕ × ℕ × ℕ) :
  a8 ι (udF (C x0) y0 e)=ab ι x0 y0 (ucS e):=by
 have a_:(2:K)=0:=CharTwo.two_eq_zero
 rcases e with ⟨k1,r1,b1,a1⟩
 unfold udF ucS
 simp only[map_mul,map_pow,map_add,aj,ai,ak,al,
  aB ι hιCX_ne,add_zero]
 have hχ_cR:ab ι x0 y0 cR=ι Polynomial.X/ι (Polynomial.C Polynomial.X):=by
  simp only[ab,cR,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
 have hχ_cX:ab ι x0 y0 cX=ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0))):=by
  unfold ab cX
  rw[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,kdc]
 have hχ_cY:ab ι x0 y0 cY=ι (Polynomial.X+Polynomial.C (Polynomial.C y0)):=by
  unfold ab cY
  rw[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,kdb]
 rw[hχ_cR,hχ_cX,hχ_cY]
 have aY:∀ u v:K,(u+v) ^ 2=u ^ 2+v ^ 2:=ap a_
 have b9:ι (Polynomial.C (Polynomial.C (C x0))) ^ 2+ι (Polynomial.C Polynomial.X) ^ 2 =
   ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0))) ^ 2:=by
  rw[Polynomial.C_add,map_add,aY,add_comm]
 have b7:ι (Polynomial.C (Polynomial.C y0)) ^ 2+ι Polynomial.X ^ 2 =
   ι (Polynomial.X+Polynomial.C (Polynomial.C y0)) ^ 2:=by
  rw[map_add,aY,add_comm]
 have aZ:ι (Polynomial.C (Polynomial.C y0)) +
   ι (Polynomial.C (Polynomial.C (C x0)))*(ι Polynomial.X/ι (Polynomial.C Polynomial.X)) =
   ι (Polynomial.X+Polynomial.C (Polynomial.C y0)) +
    ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0))) *
     (ι Polynomial.X/ι (Polynomial.C Polynomial.X)):=by
  rw[Polynomial.C_add,map_add,map_add,add_mul]
  rw[mul_div_cancel₀ _ hιCX_ne]
  exact aA a_ _ _ (ι Polynomial.X) (ι Polynomial.X/ι (Polynomial.C Polynomial.X))
 rw[b9,b7,aZ]
private lemma aD {K:Type*} [Field K]
  (ι:Jas (Polynomial F) →+* K) (hιCX_ne:ι (Polynomial.C Polynomial.X)≠0)
  (x0:F) (y0:Polynomial F) (Fpoly:Jf9 (Polynomial F)) (aY:Fpoly.natDegree<=1) :
  ι (Polynomial.C Polynomial.X)*ab ι x0 y0 Fpoly =
   ι (Polynomial.X*YQz (Fpoly.coeff 1) x0 y0 +
    Polynomial.C Polynomial.X*YQz (Fpoly.coeff 0) x0 y0):=by
 have aZ:Fpoly=Polynomial.C (Fpoly.coeff 0)+Polynomial.C (Fpoly.coeff 1)*Polynomial.X:=by
  ext m
  cases m with
  | zero => simp
  | succ m' =>
    cases m' with
    | zero => simp
    | succ m'' =>
      have a_:Fpoly.natDegree < m''.succ.succ:=lt_of_le_of_lt aY (by omega)
      rw[Polynomial.coeff_eq_zero_of_natDegree_lt a_]
      simp[Polynomial.coeff_mul_X]
 conv_lhs => rw[aZ]
 simp only[ab,map_add,map_mul,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
  Polynomial.eval₂_X,RingHom.comp_apply,u0S]
 exact aw (ι (Polynomial.C Polynomial.X)) (ι Polynomial.X)
  (ι (YQz (Fpoly.coeff 0) x0 y0)) (ι (YQz (Fpoly.coeff 1) x0 y0)) hιCX_ne
private lemma aF {K:Type*} [Field K]
  (ι:Jas (Polynomial F) →+* K) (hιCX_ne:ι (Polynomial.C Polynomial.X)≠0)
  (Floc:JsD (Polynomial F)) (aY:fE Floc 1) :
  ι (a9 Floc)=ι (Polynomial.C Polynomial.X)*a8 ι Floc:=by
 have hψ_eval:a8 ι Floc =
   ∑ p∈Floc.support,∑ j∈((Floc.coeff p).coeff 0).support,
    ι (Polynomial.C (Polynomial.C (((Floc.coeff p).coeff 0).coeff j))) *
     (ι Polynomial.X/ι (Polynomial.C Polynomial.X)) ^ j *
     ι (Polynomial.C (Polynomial.X ^ 2)) ^ p:=by
  unfold a8
  change Polynomial.eval₂ _ _ Floc=_
  rw[Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  apply Finset.sum_congr rfl;intro p _
  change Polynomial.eval₂ _ (0:K) (Floc.coeff p)*_=_
  rw[Polynomial.eval₂_at_zero]
  change Polynomial.eval₂ _ (ι Polynomial.X/ι (Polynomial.C Polynomial.X)) ((Floc.coeff p).coeff 0)*_=_
  rw[Polynomial.eval₂_eq_sum,Polynomial.sum_def,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro j _
  rfl
 rw[hψ_eval,Finset.mul_sum]
 unfold a9;rw[map_sum]
 apply Finset.sum_congr rfl;intro p _
 rw[map_sum,Finset.mul_sum]
 apply Finset.sum_congr rfl;intro j hj
 have a_:((Floc.coeff p).coeff 0).coeff j≠0:=Polynomial.mem_support_iff.mp hj
 have aZ:j<=2*p+1:=aY p 0 j a_
 have b9:ι (Polynomial.C (Polynomial.X ^ 2))=ι (Polynomial.C Polynomial.X) ^ 2:=by
  rw[← map_pow,Polynomial.C_pow]
 have b7:ι (Polynomial.C (Polynomial.X ^ (2*p+1-j))) =
   ι (Polynomial.C Polynomial.X) ^ (2*p+1-j):=by
  rw[← map_pow,Polynomial.C_pow]
 rw[map_mul,map_mul,b7,map_pow,b9,div_pow]
 exact av (ι (Polynomial.C (Polynomial.C (((Floc.coeff p).coeff 0).coeff j))))
  (ι Polynomial.X) (ι (Polynomial.C Polynomial.X)) hιCX_ne p j aZ
private lemma aG {k:ℕ} (Floc:JsD (Polynomial F))
  (aY:fE Floc 1) (hvan:JsG Floc k) :
  fC (a9 Floc) (2*k+1):=by
 unfold a9
 apply gk;intro p _
 apply gk;intro j hj
 have aZ:((Floc.coeff p).coeff 0).coeff j≠0:=Polynomial.mem_support_iff.mp hj
 have hjle:j<=2*p+1:=aY p 0 j aZ
 have hpk:k<=p:=by
  by_contra hlt
  have h0:=hvan p 0 (by omega)
  exact aZ (by rw[show (Floc.coeff p).coeff 0=0 from h0,Polynomial.coeff_zero])
 rw[mul_assoc]
 apply gC
 have a_:fC (Polynomial.C (Polynomial.X ^ (2*p+1-j))*Polynomial.X ^ j:Jas (Polynomial F))
   ((2*p+1-j)+j):=by
  apply gA
  ·intro a b hab
   by_cases hb:b=0
   ·subst hb;rw[Polynomial.coeff_C,if_pos rfl,Polynomial.coeff_X_pow]
    simp[show a≠2*p+1-j by omega]
   ·rw[Polynomial.coeff_C,if_neg hb,Polynomial.coeff_zero]
  ·intro a b hab
   rw[Polynomial.coeff_X_pow]
   split_ifs with hb
   ·omega
   ·simp
 exact gR (by omega) a_
private lemma aH (e:ℕ × ℕ × ℕ × ℕ) :
  (ucS (A:=Polynomial F) e).natDegree<=e.1+e.2.1:=by
 unfold ucS cR cY cX
 refine Polynomial.natDegree_mul_le.trans ?_
 have hb:((Polynomial.C Polynomial.X ^ 2:Jf9 (Polynomial F)) ^ e.2.2.1).natDegree=0:=by
  rw[← map_pow,← map_pow,Polynomial.natDegree_C]
 rw[hb,add_zero]
 refine Polynomial.natDegree_mul_le.trans ?_
 have ha:((Polynomial.C (Polynomial.C Polynomial.X) ^ 2:Jf9 (Polynomial F)) ^ e.2.2.2).natDegree=0:=by
  rw[← map_pow,← map_pow,Polynomial.natDegree_C]
 rw[ha,add_zero]
 have hmul:=Polynomial.natDegree_mul_le (p:=(Polynomial.X:Jf9 (Polynomial F)) ^ e.1)
  (q:=(Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X) ^ e.2.1)
 have hx:((Polynomial.X:Jf9 (Polynomial F)) ^ e.1).natDegree<=e.1:=
  Polynomial.natDegree_X_pow_le _
 have hlin:(Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X :
   Jf9 (Polynomial F)).natDegree<=1:=by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact Polynomial.natDegree_mul_le.trans (by simp)
 have hp:((Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X :
   Jf9 (Polynomial F)) ^ e.2.1).natDegree<=e.2.1:=
  Polynomial.natDegree_pow_le.trans (by nlinarith)
 omega
private lemma aI {K:Type*} [Field K] [CharP K 2]
  (ι:Jas (Polynomial F) →+* K) (hι_inj:Function.Injective ι)
  {wY W_F k:ℕ} (bl:0<wY)
  (x0:F) (y0:Polynomial F)
  (f_coord:Jsx wY W_F 1->Polynomial F)
  (hvan:JsG (∑ e:Jsx wY W_F 1,JQF (f_coord e)*udF (C x0) y0 e.1) k) :
  let Fpoly:Jf9 (Polynomial F):= ∑ e:Jsx wY W_F 1,cC (f_coord e)*ucS e.1
  let be:=YQz (Fpoly.coeff 0) x0 y0
  let ba:=YQz (Fpoly.coeff 1) x0 y0
  fC (Polynomial.X*ba+Polynomial.C Polynomial.X*be) (2*k+1):=by
 classical
 intro Fpoly be ba
 have b7:(Polynomial.C Polynomial.X:Jas (Polynomial F))≠0:=by
  intro h0;exact Polynomial.X_ne_zero (Polynomial.C_eq_zero.mp h0)
 have hιCX_ne:ι (Polynomial.C Polynomial.X)≠0:=by
  intro h0;exact b7 (hι_inj (by rw[map_zero];exact h0))
 set Floc:JsD (Polynomial F):= ∑ e:Jsx wY W_F 1,JQF (f_coord e)*udF (C x0) y0 e.1
 have a_:a8 ι Floc=ab ι x0 y0 Fpoly:=by
  dsimp only[Floc,Fpoly]
  rw[map_sum,map_sum]
  apply Finset.sum_congr rfl;intro e _
  rw[map_mul,map_mul,ai,aC ι hιCX_ne x0 y0 e.1]
  have hχ_cC:ab ι x0 y0 (cC (f_coord e))=ι (Polynomial.C (Polynomial.C (f_coord e))):=by
   unfold ab cC
   rw[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,u7h]
  rw[hχ_cC]
 have aZ:Fpoly.natDegree<=1:=by
  dsimp only[Fpoly]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e _ => ?_)
  dsimp only[Function.comp_apply]
  have b9:=(uew wY W_F 1 bl e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1:(cC (f_coord e)).natDegree=0:=by unfold cC;simp
  have h2:=aH (F:=F) e.1
  omega
 have aY:fE Floc 1:=by
  apply iF;intro e _
  have b9:=(uew wY W_F 1 bl e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  have h1:=gI (fP (f_coord e)) (iG (C x0) y0 e.1)
  rw[zero_add] at h1
  exact gG b9.2.1 h1
 have hχF:=aD ι hιCX_ne x0 y0 Fpoly aZ
 have bf:=aF ι hιCX_ne Floc aY
 have bj:Polynomial.X*ba+Polynomial.C Polynomial.X*be=a9 Floc:=
  hι_inj (by rw[← hχF,← a_,bf])
 rw[bj]
 exact aG Floc aY hvan
theorem kdg {wY W_F k:ℕ} (a_:0<wY)
  (x0:F) (y0:Polynomial F)
  (f_coord:Jsx wY W_F 1->Polynomial F)
  (hvan:JsG (∑ e:Jsx wY W_F 1,JQF (f_coord e)*udF (C x0) y0 e.1) k) :
  let Fpoly:Jf9 (Polynomial F):= ∑ e:Jsx wY W_F 1,cC (f_coord e)*ucS e.1
  let aZ:=YQz (Fpoly.coeff 0) x0 y0
  let aY:=YQz (Fpoly.coeff 1) x0 y0
  fC (Polynomial.X*aY+Polynomial.C Polynomial.X*aZ) (2*k+1):=by
 let K:=FractionRing (Jas (Polynomial F))
 let ι:Jas (Polynomial F) →+* K:=algebraMap (Jas (Polynomial F)) K
 have hι_inj:Function.Injective ι:=IsFractionRing.injective (Jas (Polynomial F)) K
 haveI:CharP K 2:=charP_of_injective_ringHom hι_inj 2
 exact aI ι hι_inj a_ x0 y0 f_coord hvan
theorem kd8 {wY W_F k:ℕ} (bj:0<wY)
  (x0:F) (y0:Polynomial F)
  (f_coord:Jsx wY W_F 1->Polynomial F)
  (hvan:JsG (∑ e:Jsx wY W_F 1,JQF (f_coord e)*udF (C x0) y0 e.1) k) :
  let Fpoly:Jf9 (Polynomial F):= ∑ e:Jsx wY W_F 1,cC (f_coord e)*ucS e.1
  fC (YQz (Fpoly.coeff 0) x0 y0) (2*k-1)/\
  fC (YQz (Fpoly.coeff 1) x0 y0) (2*k-1):=by
 intro Fpoly
 let alg:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 have aY:Function.Injective alg:=IsFractionRing.injective (Polynomial F) (RatFunc F)
 haveI:CharP (RatFunc F) 2:=charP_of_injective_ringHom aY 2
 let mapL:JsD (Polynomial F) →+* JsD (RatFunc F):=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom alg))
 have b9:JsG (∑ e:Jsx wY W_F 1,
   JQF (alg (f_coord e))*udF (alg (C x0)) (alg y0) e.1) k:=by
  have a_:mapL (∑ e:Jsx wY W_F 1,JQF (f_coord e)*udF (C x0) y0 e.1) =
    ∑ e:Jsx wY W_F 1,JQF (alg (f_coord e))*udF (alg (C x0)) (alg y0) e.1:=by
   rw[map_sum]
   apply Finset.sum_congr rfl;intro e _
   rw[map_mul];congr 1
   ·unfold JQF;simp[mapL]
   ·unfold udF JQT JQX JQY JQZ JQF
    simp[mapL,map_mul,map_pow,map_add]
  intro p q hpq
  rw[← a_]
  unfold JQK mapL
  simp only[Polynomial.coe_mapRingHom,Polynomial.coeff_map]
  rw[show ((∑ e:Jsx wY W_F 1,JQF (f_coord e)*udF (C x0) y0 e.1).coeff p).coeff q=0
   from hvan p q hpq,Polynomial.map_zero]
 have ba:=ucn.YMZ (F:=RatFunc F) bj (alg (C x0)) (alg y0)
  (fun e => alg (f_coord e)) b9
 have aZ:∀ r:ℕ,
   kd3 (YQz (Fpoly.coeff r) x0 y0) =
    YKV (alg (C x0)) (alg y0)
     ((∑ e:Jsx wY W_F 1,cC (alg (f_coord e))*ucS e.1).coeff r):=by
  intro r
  have be:kd2 Fpoly = ∑ e:Jsx wY W_F 1,cC (alg (f_coord e))*ucS e.1:=by
   dsimp only[Fpoly]
   rw[map_sum]
   apply Finset.sum_congr rfl;intro e _
   rw[map_mul];congr 1
   ·unfold cC kd2 kd3
    simp only[Polynomial.coe_mapRingHom,Polynomial.map_C]
    rfl
   ·unfold ucS cR cY cX kd2 kd3
    simp only[Polynomial.coe_mapRingHom,Polynomial.map_mul,Polynomial.map_pow,
     Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  have b7:kd3 (Fpoly.coeff r) =
    (∑ e:Jsx wY W_F 1,cC (alg (f_coord e))*ucS e.1).coeff r:=by
   rw[← be];simp[kd2]
  rw[← b7]
  generalize Fpoly.coeff r=Q
  have bf:(Polynomial.mapRingHom alg).comp (Polynomial.compRingHom (Polynomial.X+Polynomial.C (Polynomial.C x0))) =
    (Polynomial.compRingHom (Polynomial.C (alg (Polynomial.C x0))+Polynomial.X)).comp (Polynomial.mapRingHom alg):=by
   apply RingHom.ext;intro p
   simp only[RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.coe_compRingHom,
    Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,add_comm]
  unfold YQz Polynomial.Bivariate.shift YKV kd3
  simp only[Polynomial.coe_mapRingHom,Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,
   Polynomial.map_C,Polynomial.map_map]
  rw[bf,add_comm (Polynomial.C (Polynomial.C (alg y0))) Polynomial.X]
  simp only[Polynomial.coe_compRingHom,Polynomial.C_comp,Polynomial.map_C]
  rfl
 constructor
 ·intro a b hab
  have h0:=ba.1 a b hab
  rw[← aZ 0] at h0
  simp only[kd3,Polynomial.coe_mapRingHom,Polynomial.coeff_map] at h0
  exact aY (h0.trans (map_zero alg).symm)
 ·intro a b hab
  have h0:=ba.2 a b hab
  rw[← aZ 1] at h0
  simp only[kd3,Polynomial.coe_mapRingHom,Polynomial.coeff_map] at h0
  exact aY (h0.trans (map_zero alg).symm)
noncomputable def uio (sf0 sf1:Jas (Polynomial F)) (s:ℕ)
  (e:ℕ × ℕ × ℕ × ℕ):Jas (Polynomial F):=
 let (q,j,a,b):=e
 (Polynomial.X*sf1+Polynomial.C Polynomial.X*sf0) ^ q *
  sf0 ^ j*sf1 ^ (s-q-j)*(Polynomial.C (Polynomial.X ^ 2)) ^ a*(Polynomial.X ^ 2) ^ b
lemma gY (sf0 sf1:Jas (Polynomial F)) (k m s q j a b:ℕ)
  (hqs:q+j<=s) (hge:m<=q+a+b)
  (hW:fC (Polynomial.X*sf1+Polynomial.C Polynomial.X*sf0) (2*k+1))
  (h0:fC sf0 (2*k-1)) (h1:fC sf1 (2*k-1)) :
  fC (uio sf0 sf1 s (q,j,a,b))
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 unfold uio
 have bf:=fT hW q
 have ba:=fT h0 j
 have b9:=fT h1 (s-q-j)
 have bj:=fT (iC (A:=Polynomial F)) a
 have be:=fT (iD (A:=Polynomial F)) b
 have aY:=gA (gA (gA (gA bf ba) b9) bj) be
 apply gR _ aY
 split_ifs with hk0
 ·subst hk0;simp only[Nat.mul_zero,Nat.zero_add,mul_one,Nat.zero_sub,mul_zero,add_zero]
  omega
 ·have b7:2*k+1=(2*k-1)+2:=by omega
  have a_:q*(2*k+1)+j*(2*k-1)+(s-q-j)*(2*k-1)+a*2+b*2 =
    2*(q+a+b)+s*(2*k-1):=by
   have aZ:q+j+(s-q-j)=s:=by omega
   rw[b7]
   calc
    q*((2*k-1)+2)+j*(2*k-1)+(s-q-j)*(2*k-1)+a*2+b*2
     = 2*(q+a+b)+(q+j+(s-q-j))*(2*k-1):=by ring
    _=2*(q+a+b)+s*(2*k-1):=by rw[aZ]
  rw[a_]
  omega
private lemma aJ {R:Type*} [CommRing R] (h2:(2:R)=0) (v s s0 s1:R) :
  s ^ 2*s0 ^ 2=v ^ 2*s1 ^ 2+(v*s1+s*s0) ^ 2:=by
 linear_combination -(v*s1*s*s0+v ^ 2*s1 ^ 2)*h2
private lemma aK {R:Type*} [CommRing R] (W s0 s1 x2 y2:R)
  (q j2 a b t:ℕ) (aY:x2*s0 ^ 2=y2*s1 ^ 2+W ^ 2) :
  W ^ q*s0 ^ (j2+2)*s1 ^ t*x2 ^ (a+1)*y2 ^ b =
   W ^ q*s0 ^ j2*s1 ^ (t+2)*x2 ^ a*y2 ^ (b+1) +
   W ^ (q+2)*s0 ^ j2*s1 ^ t*x2 ^ a*y2 ^ b:=by
 rw[pow_add s0 j2 2,pow_succ x2 a,pow_add s1 t 2,pow_succ y2 b,pow_add W q 2]
 linear_combination (W ^ q*s0 ^ j2*s1 ^ t*x2 ^ a*y2 ^ b)*aY
lemma iH (sf0 sf1:Jas (Polynomial F)) (s q j a b:ℕ)
  (hqs:q+j<=s) (hj:2<=j) :
  uio sf0 sf1 s (q,j,a+1,b) =
   uio sf0 sf1 s (q,j-2,a,b+1) +
   uio sf0 sf1 s (q+2,j-2,a,b):=by
 unfold uio
 dsimp only
 have b7:(2:Jas (Polynomial F))=0:=by
  have:(2:Polynomial F)=0:=by simp[CharTwo.two_eq_zero]
  rw[show (2:Jas (Polynomial F))=Polynomial.C (Polynomial.C (2:Polynomial F)) by
   rw[show (2:Jas (Polynomial F))=1+1 by norm_num,
    show (2:Polynomial F)=1+1 by norm_num,map_add,map_one,map_add,map_one],
   this,map_zero,map_zero]
 have b9:Polynomial.C (Polynomial.X ^ 2)*sf0 ^ 2 =
   Polynomial.X ^ 2*sf1 ^ 2+(Polynomial.X*sf1+Polynomial.C Polynomial.X*sf0) ^ 2:=by
  rw[Polynomial.C_pow]
  exact aJ b7 Polynomial.X (Polynomial.C Polynomial.X) sf0 sf1
 have a_:sf0 ^ j=sf0 ^ (j-2+2):=congrArg (sf0 ^ ·) (by omega)
 have aZ:s-q-(j-2)=(s-q-j)+2:=by omega
 have aY:s-(q+2)-(j-2)=s-q-j:=by omega
 rw[a_,aZ,aY]
 exact aK (Polynomial.X*sf1+Polynomial.C Polynomial.X*sf0)
  sf0 sf1 (Polynomial.C (Polynomial.X ^ 2)) (Polynomial.X ^ 2) q (j-2) a b (s-q-j) b9
lemma fX (sf0 sf1:Jas (Polynomial F))
  (k m s q j a b:ℕ) (b7:q+j<=s)
  (hW:fC (Polynomial.X*sf1+Polynomial.C Polynomial.X*sf0) (2*k+1))
  (h0:fC sf0 (2*k-1)) (h1:fC sf1 (2*k-1)) :
  fC (uio sf0 sf1 s (q,j,a,b) -
   ∑ idx:Jsr m s,
    Polynomial.C (Polynomial.C ((ufB m s q j a b idx:ℕ):Polynomial F)) *
     uio sf0 sf1 s idx.1)
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 induction a generalizing q j b with
 | zero =>
   by_cases hlt:q+0+b < m
   ·have a_:(q,j,0,b)∈uvv m s:=
     (ujg m s q j 0 b).mpr ⟨b7,hlt,Or.inr rfl⟩
    have aY:(∑ idx:Jsr m s,
      Polynomial.C (Polynomial.C ((ufB m s q j 0 b idx:ℕ):Polynomial F)) *
       uio sf0 sf1 s idx.1)=uio sf0 sf1 s (q,j,0,b):=by
     rw[Finset.sum_eq_single ⟨(q,j,0,b),a_⟩]
     ·simp[ufB]
     ·intro idx _ hne
      have hne':idx.1≠(q,j,0,b):=fun h => hne (Subtype.ext h)
      simp[ufB,hne']
     ·intro h;exact absurd (Finset.mem_univ _) h
    rw[aY,sub_self];exact f_ _
   ·have aY:(∑ idx:Jsr m s,
      Polynomial.C (Polynomial.C ((ufB m s q j 0 b idx:ℕ):Polynomial F)) *
       uio sf0 sf1 s idx.1)=0:=by
     apply Finset.sum_eq_zero;intro idx _
     rcases idx with ⟨⟨q',j',a',b'⟩,hidx⟩
     have hne':(q',j',a',b')≠(q,j,0,b):=by
      intro h;simp only[Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl,rfl,rfl⟩
      have:=((ujg m s q' j' 0 b').mp hidx).2.1;omega
     simp[ufB,hne']
    rw[aY,sub_zero]
    exact gY sf0 sf1 k m s q j 0 b b7 (by omega) hW h0 h1
 | succ a ih =>
   by_cases hge:m<=q+(a+1)+b
   ·have aY:(∑ idx:Jsr m s,
      Polynomial.C (Polynomial.C ((ufB m s q j (a+1) b idx:ℕ):Polynomial F)) *
       uio sf0 sf1 s idx.1)=0:=by
     apply Finset.sum_eq_zero;intro idx _
     simp[ufB,hge]
    rw[aY,sub_zero]
    exact gY sf0 sf1 k m s q j (a+1) b b7 hge hW h0 h1
   ·by_cases hj2:j<2
    ·have a_:(q,j,a+1,b)∈uvv m s:=
      (ujg m s q j (a+1) b).mpr ⟨b7,by omega,Or.inl hj2⟩
     have aY:(∑ idx:Jsr m s,
       Polynomial.C (Polynomial.C ((ufB m s q j (a+1) b idx:ℕ):Polynomial F)) *
        uio sf0 sf1 s idx.1)=uio sf0 sf1 s (q,j,a+1,b):=by
      rw[Finset.sum_eq_single ⟨(q,j,a+1,b),a_⟩]
      ·simp[ufB,hge,hj2]
      ·intro idx _ hne
       have hne':idx.1≠(q,j,a+1,b):=fun h => hne (Subtype.ext h)
       simp[ufB,hge,hj2,hne']
      ·intro h;exact absurd (Finset.mem_univ _) h
     rw[aY,sub_self];exact f_ _
    ·have b9:=iH sf0 sf1 s q j a b b7 (by omega)
     have aZ:(∑ idx:Jsr m s,
       Polynomial.C (Polynomial.C ((ufB m s q j (a+1) b idx:ℕ):Polynomial F)) *
        uio sf0 sf1 s idx.1) =
       (∑ idx:Jsr m s,
        Polynomial.C (Polynomial.C ((ufB m s q (j-2) a (b+1) idx:ℕ):Polynomial F)) *
         uio sf0 sf1 s idx.1) +
       (∑ idx:Jsr m s,
        Polynomial.C (Polynomial.C ((ufB m s (q+2) (j-2) a b idx:ℕ):Polynomial F)) *
         uio sf0 sf1 s idx.1):=by
      rw[← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro idx _
      simp only[ufB,hge,hj2,↓reduceIte,Nat.cast_add,map_add,add_mul]
     rw[b9,aZ,show ∀ x1 x2 y1 y2:Jas (Polynomial F),
      (x1+x2)-(y1+y2)=(x1-y1)+(x2-y2) by intros;ring]
     exact fV (ih q (j-2) (b+1) (by omega)) (ih (q+2) (j-2) b (by omega))
noncomputable def fI (sf0 sf1:Jas (Polynomial F)) (s:ℕ)
  (x0:F) (y0:Polynomial F) (e1 e2:ℕ × ℕ × ℕ × ℕ):Jas (Polynomial F):=
 let (k1,r1,b1,a1):=e1
 let (q2,j2,a2,b2):=e2
 ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
  Polynomial.C (Polynomial.C ((Nat.choose a1 a':Polynomial F)*((Polynomial.C x0) ^ 2) ^ (a1-a') *
   ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b')))) *
  (if r1=0 then
   uio sf0 sf1 s (q2,k1+j2,a'+a2,b'+b2)
   else
   Polynomial.C (Polynomial.C y0)*uio sf0 sf1 s (q2,k1+j2,a'+a2,b'+b2) +
   Polynomial.C (Polynomial.C (Polynomial.C x0))*uio sf0 sf1 s (q2,k1+1+j2,a'+a2,b'+b2) +
   uio sf0 sf1 s (q2+1,k1+j2,a'+a2,b'+b2))
private lemma aL {K:Type*} [Field K]
  (x y f0 f1:K) (aY:f1≠0) (s q j a b:ℕ) (hqs:q+j<=s) :
  (y*f1+x*f0) ^ q*f0 ^ j*f1 ^ (s-q-j)*(x ^ 2) ^ a*(y ^ 2) ^ b =
   f1 ^ s*((y+x*(f0/f1)) ^ q*(f0/f1) ^ j*(x ^ 2) ^ a*(y ^ 2) ^ b):=by
 have h1:y*f1+x*f0=f1*(y+x*(f0/f1)):=by field_simp[aY]
 have h2:f1 ^ q*f1 ^ (s-q-j)*f1 ^ j=f1 ^ s:=by
  rw[← pow_add,← pow_add,show q+(s-q-j)+j=s by omega]
 rw[h1,mul_pow,div_pow,← h2]
 field_simp[aY]
private lemma aM {K:Type*} [Field K]
  (c f0 f1:K) (aZ:f1≠0) (s j:ℕ) (hj:j<=s) :
  c*f0 ^ j*f1 ^ (s-j)=f1 ^ s*(c*(f0 ^ j/f1 ^ j)):=by
 have aY:f1 ^ (s-j)*f1 ^ j=f1 ^ s:=by rw[← pow_add,Nat.sub_add_cancel hj]
 rw[← aY]
 field_simp[aZ]
private lemma aN {K:Type*} [Field K] [CharP K 2]
  (ι:Jas (Polynomial F) →+* K) (hι_inj:Function.Injective ι)
  {wY W_F W m s k:ℕ} (bC:0<wY) (hs:1<=s)
  (x0:F) (y0:Polynomial F)
  (f_coord:Jsx wY W_F 1->Polynomial F)
  (g_coord:Jsx wY W s->Polynomial F)
  (v_coord:Jsr (m-k) (s-1)->Polynomial F)
  (bM:(∑ e:Jsx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 1≠0) :
  let Fpoly:Jf9 (Polynomial F):= ∑ e:Jsx wY W_F 1,cC (f_coord e)*ucS e.1
  let Gpoly:Jf9 (Polynomial F):= ∑ e:Jsx wY W s,cC (g_coord e)*ucS e.1
  let a_:Jas (Polynomial F):=YQz (Fpoly.coeff 0) x0 y0
  let aY:Jas (Polynomial F):=YQz (Fpoly.coeff 1) x0 y0
  let S_G:Jas (Polynomial F):= ∑ e:Jsx wY W s,
   Polynomial.C (Polynomial.C (g_coord e))*fI a_ aY s x0 y0 e.1 (0,0,0,0)
  let S_FV:Jas (Polynomial F):= ∑ b:Jsr (m-k) (s-1),
   Polynomial.C (Polynomial.C (v_coord b)) *
    (∑ e1:Jsx wY W_F 1,
     Polynomial.C (Polynomial.C (f_coord e1))*fI a_ aY s x0 y0 e1.1 b.1)
  YQz (Polynomial.resultant Fpoly Gpoly 1 s) x0 y0=S_G-S_FV:=by
 classical
 intro Fpoly Gpoly a_ aY S_G S_FV
 have bB:(2:K)=0:=CharTwo.two_eq_zero
 have bq:aY≠0:=(u4k (Fpoly.coeff 1) x0 y0).not.mpr bM
 have hιsf1_ne:ι aY≠0:=fun h0 => bq (hι_inj (by rw[map_zero];exact h0))
 let rK:K:=ι a_/ι aY
 let evalLoc:JsD (Polynomial F) →+* K:=
  Polynomial.eval₂RingHom
   (Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (ι.comp (Polynomial.C.comp Polynomial.C)) rK)
    (ι Polynomial.X+ι (Polynomial.C Polynomial.X)*rK))
   (ι (Polynomial.C (Polynomial.X ^ 2)))
 have ba:∀ c:Polynomial F,evalLoc (JQF c)=ι (Polynomial.C (Polynomial.C c)):=fun c => by
  simp[evalLoc,JQF]
 have be:evalLoc JQX=rK:=by simp[evalLoc,JQX]
 have bj:evalLoc JQY=ι Polynomial.X+ι (Polynomial.C Polynomial.X)*rK:=by simp[evalLoc,JQY]
 have bf:evalLoc JQZ=ι (Polynomial.C (Polynomial.X ^ 2)):=by simp[evalLoc,JQZ]
 have bt:evalLoc JQT=ι (Polynomial.X ^ 2):=by
  unfold JQT
  rw[map_add,map_pow,map_mul,map_pow,bj,bf,be]
  have hsq:(ι Polynomial.X+ι (Polynomial.C Polynomial.X)*rK) ^ 2 =
    ι (Polynomial.X ^ 2)+ι (Polynomial.C (Polynomial.X ^ 2))*rK ^ 2:=by
   have:ι (Polynomial.C Polynomial.X) ^ 2=ι (Polynomial.C (Polynomial.X ^ 2)):=by
    simp only[← map_pow]
   calc
    (ι Polynomial.X+ι (Polynomial.C Polynomial.X)*rK) ^ 2
     = ι Polynomial.X ^ 2+2*(ι Polynomial.X*(ι (Polynomial.C Polynomial.X)*rK)) +
       ι (Polynomial.C Polynomial.X) ^ 2*rK ^ 2:=by ring
    _=ι (Polynomial.X ^ 2)+ι (Polynomial.C (Polynomial.X ^ 2))*rK ^ 2:=by
       rw[bB,this,← map_pow];ring
  rw[hsq]
  have hadd:ι (Polynomial.C (Polynomial.X ^ 2))*rK ^ 2 +
    ι (Polynomial.C (Polynomial.X ^ 2))*rK ^ 2=0:=by
   calc
    _=(2:K)*(ι (Polynomial.C (Polynomial.X ^ 2))*rK ^ 2):=by ring
    _=0:=by rw[bB,zero_mul]
  rw[add_assoc,hadd,add_zero]
 have aZ:∀ e:ℕ × ℕ × ℕ × ℕ,e.1+e.2.1<=s →
   ι (uio a_ aY s e)=(ι aY) ^ s*evalLoc (udE e):=by
  rintro ⟨q,j,a,b⟩ hqs
  dsimp only at hqs
  unfold uio udE
  simp only[map_mul,map_pow,map_add,bj,be,bf,bt]
  exact aL (ι (Polynomial.C Polynomial.X)) (ι Polynomial.X)
   (ι a_) (ι aY) hιsf1_ne s q j a b hqs
 have b7:∀ (e1 e2:ℕ × ℕ × ℕ × ℕ),e1.2.1<2->e1.1+e1.2.1+e2.1+e2.2.1<=s →
   ι (fI a_ aY s x0 y0 e1 e2) =
    (ι aY) ^ s*evalLoc (udF (C x0) y0 e1*udE e2):=by
  rintro ⟨k1,r1,b1,a1⟩ ⟨q2,j2,a2,b2⟩ hr1 hqs
  dsimp only at hr1 hqs ⊢
  unfold fI udF
  have bA:(JQF ((C x0) ^ 2)+JQZ) ^ a1 =
    ∑ a'∈Finset.range (a1+1),JQF ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a'))*JQZ ^ a':=by
   rw[add_comm,add_pow (R:=JsD (Polynomial F))]
   apply Finset.sum_congr rfl;intro a' _
   have hc:JQF ((C x0) ^ 2) ^ (a1-a')*(Nat.choose a1 a':JsD (Polynomial F)) =
     JQF ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a')):=by
    unfold JQF;simp only[map_mul,map_pow,map_natCast];ring
   rw[mul_assoc,hc];ring
  have bu:(JQF (y0 ^ 2)+JQT) ^ b1 =
    ∑ b'∈Finset.range (b1+1),JQF ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b'))*JQT ^ b':=by
   rw[add_comm,add_pow (R:=JsD (Polynomial F))]
   apply Finset.sum_congr rfl;intro b' _
   have hc:JQF (y0 ^ 2) ^ (b1-b')*(Nat.choose b1 b':JsD (Polynomial F)) =
     JQF ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b')):=by
    unfold JQF;simp only[map_mul,map_pow,map_natCast];ring
   rw[mul_assoc,hc];ring
  rw[bA,bu]
  rcases (show r1=0\/r1=1 by omega) with rfl|rfl
  ·simp only[↓reduceIte,pow_zero,mul_one]
   have b9:JQX ^ k1 *
     (∑ a'∈Finset.range (a1+1),JQF ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a'))*JQZ ^ a') *
     (∑ b'∈Finset.range (b1+1),JQF ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b'))*JQT ^ b') *
     udE (q2,j2,a2,b2) =
     ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
      JQF ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a') *
       ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b'))) *
       udE (q2,k1+j2,a'+a2,b'+b2):=by
    conv_lhs => arg 1;arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro a' _
    conv_lhs => arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul]
    apply Finset.sum_congr rfl;intro b' _
    unfold udE JQF;simp only[map_mul,pow_add];ring
   rw[b9,map_sum,map_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro a' _
   rw[map_sum,map_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro b' _
   simp only[map_mul,ba]
   rw[aZ (q2,k1+j2,a'+a2,b'+b2) (by dsimp;omega)]
   ring
  ·simp only[one_ne_zero,↓reduceIte,pow_one]
   have b9:JQX ^ k1*(JQF y0+JQF (C x0)*JQX+JQY) *
     (∑ a'∈Finset.range (a1+1),JQF ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a'))*JQZ ^ a') *
     (∑ b'∈Finset.range (b1+1),JQF ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b'))*JQT ^ b') *
     udE (q2,j2,a2,b2) =
     ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
      JQF ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a') *
       ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b'))) *
      (JQF y0*udE (q2,k1+j2,a'+a2,b'+b2) +
       JQF (C x0)*udE (q2,k1+1+j2,a'+a2,b'+b2) +
       udE (q2+1,k1+j2,a'+a2,b'+b2)):=by
    conv_lhs => arg 1;arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro a' _
    conv_lhs => arg 1;rw[Finset.mul_sum]
    rw[Finset.sum_mul]
    apply Finset.sum_congr rfl;intro b' _
    unfold udE JQF;simp only[map_mul,pow_add,pow_succ];ring
   rw[b9,map_sum,map_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro a' _
   rw[map_sum,map_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro b' _
   simp only[map_mul,map_add,ba]
   rw[aZ (q2,k1+j2,a'+a2,b'+b2) (by dsimp;omega),
     aZ (q2,k1+1+j2,a'+a2,b'+b2) (by dsimp;omega),
     aZ (q2+1,k1+j2,a'+a2,b'+b2) (by dsimp;omega)]
   ring
 let χK:Jf9 (Polynomial F) →+* K:=
  Polynomial.eval₂RingHom (ι.comp (uiq x0 y0)) rK
 have heL_eq_χK:∀ e:ℕ × ℕ × ℕ × ℕ,evalLoc (udF (C x0) y0 e)=χK (ucS e):=by
  intro ⟨k1,r1,b1,a1⟩
  unfold udF ucS
  simp only[map_mul,map_pow,map_add,be,ba,bj,bf,bt]
  have hχ_cR:χK cR=rK:=by simp[χK,cR]
  have hχ_cX:χK cX=ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0))):=by
   simp[χK,cX,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,kdc]
  have hχ_cY:χK cY=ι (Polynomial.X+Polynomial.C (Polynomial.C y0)):=by
   simp[χK,cY,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,kdb]
  rw[hχ_cR,hχ_cX,hχ_cY]
  have bD:∀ u v:K,(u+v) ^ 2=u ^ 2+v ^ 2:=ap bB
  have bK:ι (Polynomial.C (Polynomial.C (C x0))) ^ 2+ι (Polynomial.C Polynomial.X) ^ 2 =
    ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0))) ^ 2:=by
   rw[Polynomial.C_add,map_add,bD,add_comm]
  have bJ:ι (Polynomial.C (Polynomial.C y0)) ^ 2+ι Polynomial.X ^ 2 =
    ι (Polynomial.X+Polynomial.C (Polynomial.C y0)) ^ 2:=by
   rw[map_add,bD,add_comm]
  have bG:ι (Polynomial.C (Polynomial.C y0))+ι (Polynomial.C (Polynomial.C (C x0)))*rK +
     (ι Polynomial.X+ι (Polynomial.C Polynomial.X)*rK) =
    ι (Polynomial.X+Polynomial.C (Polynomial.C y0)) +
     ι (Polynomial.C (Polynomial.X+Polynomial.C (Polynomial.C x0)))*rK:=by
   rw[Polynomial.C_add,map_add,map_add];ring
  rw[bK,bJ,bG]
 have bl:Fpoly.natDegree<=1:=by
  dsimp[Fpoly]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e _ => ?_)
  dsimp only[Function.comp_apply]
  have bo:=(uew wY W_F 1 bC e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1:(cC (f_coord e)).natDegree=0:=by unfold cC;simp
  have h2:(ucS (A:=Polynomial F) e.1).natDegree<=e.1.1+e.1.2.1:=by
   unfold ucS cR cY cX
   refine Polynomial.natDegree_mul_le.trans ?_
   have hb:((Polynomial.C Polynomial.X ^ 2:Jf9 (Polynomial F)) ^ e.1.2.2.1).natDegree=0:=by
    rw[← map_pow,← map_pow,Polynomial.natDegree_C]
   rw[hb,add_zero]
   refine Polynomial.natDegree_mul_le.trans ?_
   have ha:((Polynomial.C (Polynomial.C Polynomial.X) ^ 2:Jf9 (Polynomial F)) ^ e.1.2.2.2).natDegree=0:=by
    rw[← map_pow,← map_pow,Polynomial.natDegree_C]
   rw[ha,add_zero]
   have hmul:=Polynomial.natDegree_mul_le (p:=(Polynomial.X:Jf9 (Polynomial F)) ^ e.1.1)
    (q:=(Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X) ^ e.1.2.1)
   have hx:((Polynomial.X:Jf9 (Polynomial F)) ^ e.1.1).natDegree<=e.1.1:=
    Polynomial.natDegree_X_pow_le _
   have hlin:(Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X :
     Jf9 (Polynomial F)).natDegree<=1:=by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans (by simp)
   have hp:((Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X :
     Jf9 (Polynomial F)) ^ e.1.2.1).natDegree<=e.1.2.1:=
    Polynomial.natDegree_pow_le.trans (by nlinarith)
   omega
  omega
 have hχK_F:χK Fpoly=0:=by
  have bE:Fpoly=Polynomial.C (Fpoly.coeff 0)+Polynomial.C (Fpoly.coeff 1)*Polynomial.X:=by
   ext m
   cases m with
   | zero => simp
   | succ m' =>
     cases m' with
     | zero => simp
     | succ m'' =>
       have bL:Fpoly.natDegree < m''.succ.succ:=lt_of_le_of_lt bl (by omega)
       rw[Polynomial.coeff_eq_zero_of_natDegree_lt bL]
       simp[Polynomial.coeff_mul_X]
  rw[bE]
  simp only[χK,map_add,map_mul,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X,
   RingHom.comp_apply,u0S,rK]
  change ι a_+ι aY*(ι a_/ι aY)=0
  rw[mul_div_cancel₀ _ hιsf1_ne]
  calc
   ι a_+ι a_=(2:K)*ι a_:=by ring
   _=0:=by rw[bB,zero_mul]
 have hι_SFV:ι S_FV=0:=by
  dsimp only[S_FV];rw[map_sum]
  apply Finset.sum_eq_zero;intro b _
  rw[map_mul,map_sum]
  have bx:(∑ e1:Jsx wY W_F 1,
    ι (Polynomial.C (Polynomial.C (f_coord e1))*fI a_ aY s x0 y0 e1.1 b.1))=0:=by
   have h1:∀ e1:Jsx wY W_F 1,
     ι (Polynomial.C (Polynomial.C (f_coord e1))*fI a_ aY s x0 y0 e1.1 b.1) =
     (ι aY) ^ s*evalLoc (udE b.1) *
      (χK (cC (f_coord e1)*ucS e1.1)):=by
    intro e1
    have bF:=(uew wY W_F 1 bC e1.1.1 e1.1.2.1 e1.1.2.2.1 e1.1.2.2.2).mp e1.2
    have hmem2:=((ujg (m-k) (s-1) b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2).mp b.2).1
    rw[map_mul,b7 e1.1 b.1 bF.1 (by omega),map_mul,heL_eq_χK,map_mul]
    have hχc:χK (cC (f_coord e1))=ι (Polynomial.C (Polynomial.C (f_coord e1))):=by
     simp[χK,cC,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,u7h]
    rw[hχc];ring
   simp_rw[h1,← Finset.mul_sum,← map_sum]
   change (ι aY) ^ s*evalLoc (udE b.1)*χK Fpoly=0
   rw[hχK_F,mul_zero]
  rw[bx,mul_zero]
 have hι_SG:ι S_G=(ι aY) ^ s*χK Gpoly:=by
  dsimp only[S_G,Gpoly];rw[map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro e _
  have bo:=(uew wY W s bC e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  rw[map_mul,b7 e.1 (0,0,0,0) bo.1 (by dsimp;omega),
   show udE (A:=Polynomial F) (0,0,0,0)=1 by simp[udE],
   mul_one,heL_eq_χK,map_mul]
  have hχc:χK (cC (g_coord e))=ι (Polynomial.C (Polynomial.C (g_coord e))):=by
   simp[χK,cC,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,RingHom.comp_apply,u7h]
  rw[hχc];ring
 have bm:Gpoly.natDegree<=s:=by
  dsimp[Gpoly]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e _ => ?_)
  dsimp only[Function.comp_apply]
  have bo:=(uew wY W s bC e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1:(cC (g_coord e)).natDegree=0:=by unfold cC;simp
  have h2:(ucS (A:=Polynomial F) e.1).natDegree<=e.1.1+e.1.2.1:=by
   unfold ucS cR cY cX
   refine Polynomial.natDegree_mul_le.trans ?_
   have hb:((Polynomial.C Polynomial.X ^ 2:Jf9 (Polynomial F)) ^ e.1.2.2.1).natDegree=0:=by
    rw[← map_pow,← map_pow,Polynomial.natDegree_C]
   rw[hb,add_zero]
   refine Polynomial.natDegree_mul_le.trans ?_
   have ha:((Polynomial.C (Polynomial.C Polynomial.X) ^ 2:Jf9 (Polynomial F)) ^ e.1.2.2.2).natDegree=0:=by
    rw[← map_pow,← map_pow,Polynomial.natDegree_C]
   rw[ha,add_zero]
   have hmul:=Polynomial.natDegree_mul_le (p:=(Polynomial.X:Jf9 (Polynomial F)) ^ e.1.1)
    (q:=(Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X) ^ e.1.2.1)
   have hx:((Polynomial.X:Jf9 (Polynomial F)) ^ e.1.1).natDegree<=e.1.1:=
    Polynomial.natDegree_X_pow_le _
   have hlin:(Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X :
     Jf9 (Polynomial F)).natDegree<=1:=by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans (by simp)
   have hp:((Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C Polynomial.X)*Polynomial.X :
     Jf9 (Polynomial F)) ^ e.1.2.1).natDegree<=e.1.2.1:=
    Polynomial.natDegree_pow_le.trans (by nlinarith)
   omega
  omega
 have hι_res:ι (YQz (Polynomial.resultant Fpoly Gpoly 1 s) x0 y0)=(ι aY) ^ s*χK Gpoly:=by
  rw[unr Fpoly Gpoly s,← u0S,map_sum,map_sum]
  have hχG:χK Gpoly = ∑ j∈Finset.range (s+1),ι (YQz (Gpoly.coeff j) x0 y0)*rK ^ j:=by
   unfold χK
   change Polynomial.eval₂ _ rK Gpoly=_
   rw[Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le bm)]
   apply Finset.sum_congr rfl;intro j _;rfl
  rw[hχG,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j hj
  have bH:j<=s:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only[map_mul,map_pow,u0S,rK,div_pow]
  change ι (YQz (Gpoly.coeff j) x0 y0)*ι a_ ^ j*ι aY ^ (s-j) =
   ι aY ^ s*(ι (YQz (Gpoly.coeff j) x0 y0)*(ι a_ ^ j/ι aY ^ j))
  exact aM (ι (YQz (Gpoly.coeff j) x0 y0)) (ι a_) (ι aY) hιsf1_ne s j bH
 exact hι_inj (by rw[map_sub,hι_SG,hι_SFV,sub_zero,hι_res])
private lemma aO {R:Type*} [CommRing R] (c a1 a2 x1 x2 x3 y1 y2 y3:R) :
 c*(a1*x1+a2*x2+x3)-(c*a1*y1+c*a2*y2+c*y3) =
 c*(a1*(x1-y1)+a2*(x2-y2)+(x3-y3)):=by ring
private lemma aP {R:Type*} [CommRing R] (c a1 a2 r1 r2 r3 e:R) :
 c*(a1*r1+a2*r2+r3)*e =
 c*a1*(r1*e)+c*a2*(r2*e)+c*(r3*e):=by ring
private lemma aQ {R:Type*} [CommRing R] (a b c d:R) :
 (a-b)-((a-c)-(b-d))=c-d:=by ring
private lemma ao {ι R:Type*} [CommRing R] (s:Finset ι) (f g:ι ->R) :
  (∑ i∈s,(f i-g i))=(∑ i∈s,f i)-(∑ i∈s,g i):=
 Finset.sum_sub_distrib f g
private lemma am {R:Type*} [CommRing R] (a b c:R) :
 a*(b-c)=a*b-a*c:=mul_sub a b c
private lemma aR {R:Type*} [CommRing R] (a b c:R) :
 (a-b)*c=a*c-b*c:=sub_mul a b c
private noncomputable def a7 (m s:ℕ) (x0:F) (y0:Polynomial F)
  (e1 e2:ℕ × ℕ × ℕ × ℕ) (idx:Jsr m s):Polynomial F:=
 let (k1,r1,b1,a1):=e1
 let (q2,j2,a2,b2):=e2
 ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
  (Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a') *
  ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b')) *
  (if r1=0 then
   ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)
   else
   y0*((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F) +
   C x0*((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F) +
   ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F))
private lemma aS {wY W_F m s:ℕ} (x0:F) (y0:Polynomial F)
  (f_coord:Jsx wY W_F 1->Polynomial F) (e2:ℕ × ℕ × ℕ × ℕ) (idx:Jsr m s) :
  uhA (C x0) y0 f_coord e2 idx =
   ∑ e1:Jsx wY W_F 1,f_coord e1*a7 m s x0 y0 e1.1 e2 idx:=by
 rcases e2 with ⟨q2,j2,a2,b2⟩
 unfold uhA
 apply Finset.sum_congr rfl;intro e1 _
 rcases e1 with ⟨⟨k1,r1,b1,a1⟩,_⟩
 rfl
private lemma aT {wY W_F W m s k:ℕ} (bf:0<wY) (hs:1<=s)
  (x0:F) (y0:Polynomial F)
  (f_coord:Jsx wY W_F 1->Polynomial F)
  (g_coord:Jsx wY W s->Polynomial F)
  (v_coord:Jsr (m-k) (s-1)->Polynomial F)
  (hvan:JsG
   ((∑ e:Jsx wY W s,JQF (g_coord e)*udF (C x0) y0 e.1) -
    (∑ e1:Jsx wY W_F 1,JQF (f_coord e1)*udF (C x0) y0 e1.1) *
    (∑ b:Jsr (m-k) (s-1),JQF (v_coord b)*udE b.1)) m) :
  ∀ idx:Jsr m s,
   (∑ e:Jsx wY W s,g_coord e*ugP m s (C x0) y0 e.1 idx) =
   (∑ b:Jsr (m-k) (s-1),v_coord b*uhA (C x0) y0 f_coord b.1 idx):=by
 classical
 have aY:∀ idx:Jsr m s,
   (∑ e:Jsx wY W s,g_coord e*ugP m s (C x0) y0 e.1 idx) -
   (∑ b:Jsr (m-k) (s-1),v_coord b*uhA (C x0) y0 f_coord b.1 idx)=0:=by
  apply u4l m s
  have be:JsG ((∑ e:Jsx wY W s,JQF (g_coord e)*udF (C x0) y0 e.1) -
    ∑ idx:Jsr m s,JQF (∑ e:Jsx wY W s,
     g_coord e*ugP m s (C x0) y0 e.1 idx)*udE idx.1) m:=by
   have b7:(∑ e:Jsx wY W s,JQF (g_coord e)*udF (C x0) y0 e.1) -
     ∑ idx:Jsr m s,JQF (∑ e:Jsx wY W s,
      g_coord e*ugP m s (C x0) y0 e.1 idx)*udE idx.1 =
     ∑ e:Jsx wY W s,JQF (g_coord e) *
      (udF (C x0) y0 e.1 -
       ∑ idx:Jsr m s,JQF (ugP m s (C x0) y0 e.1 idx)*udE idx.1):=by
    simp_rw[JQF,map_sum,Finset.sum_mul]
    rw[Finset.sum_comm,← ao (R:=JsD (Polynomial F))]
    apply Finset.sum_congr rfl;intro e _
    rw[am (R:=JsD (Polynomial F))];congr 1
    refine (Finset.sum_congr rfl fun idx _ => ?_).trans (Finset.mul_sum _ _ _).symm
    simp only[map_mul,mul_assoc]
   rw[b7];apply upx;intro e _
   have ba:=(uew wY W s bf e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   simpa using ulc (unY _)
    (u1I m s (C x0) y0 e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 ba.1 ba.2.1)
  have b9:JsG ((∑ e1:Jsx wY W_F 1,JQF (f_coord e1)*udF (C x0) y0 e1.1) *
    (∑ b:Jsr (m-k) (s-1),JQF (v_coord b)*udE b.1) -
    ∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k) (s-1),
     v_coord b*uhA (C x0) y0 f_coord b.1 idx)*udE idx.1) m:=by
   have b7:(∑ e1:Jsx wY W_F 1,JQF (f_coord e1)*udF (C x0) y0 e1.1) *
     (∑ b:Jsr (m-k) (s-1),JQF (v_coord b)*udE b.1) -
     ∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k) (s-1),
      v_coord b*uhA (C x0) y0 f_coord b.1 idx)*udE idx.1 =
     ∑ b:Jsr (m-k) (s-1),JQF (v_coord b) *
      ((∑ e1:Jsx wY W_F 1,JQF (f_coord e1)*udF (C x0) y0 e1.1)*udE b.1 -
       ∑ idx:Jsr m s,JQF (uhA (C x0) y0 f_coord b.1 idx)*udE idx.1):=by
    rw[Finset.mul_sum]
    have bj:(∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k) (s-1),
       v_coord b*uhA (C x0) y0 f_coord b.1 idx)*udE idx.1) =
      ∑ b:Jsr (m-k) (s-1),∑ idx:Jsr m s,
       JQF (v_coord b*uhA (C x0) y0 f_coord b.1 idx)*udE idx.1:=by
     trans ∑ idx:Jsr m s,∑ b:Jsr (m-k) (s-1),
       JQF (v_coord b*uhA (C x0) y0 f_coord b.1 idx)*udE idx.1
     ·apply Finset.sum_congr rfl;intro idx _;unfold JQF;simp only[map_sum,Finset.sum_mul]
     ·exact Finset.sum_comm
    rw[bj,← ao (R:=JsD (Polynomial F))]
    apply Finset.sum_congr rfl;intro b _
    rw[am (R:=JsD (Polynomial F))]
    refine congrArg₂ (· - ·) (by rw[← mul_assoc,mul_comm _ (JQF (v_coord b)),mul_assoc]) ?_
    refine (Finset.sum_congr rfl fun idx _ => ?_).trans (Finset.mul_sum _ _ _).symm
    unfold JQF;simp only[map_mul,mul_assoc]
   rw[b7];apply upx;intro b _
   have hb:=((ujg (m-k) (s-1) _ _ _ _).mp b.2).1
   simpa using ulc (unY _)
    (JXS bf hs (C x0) y0 f_coord b.1 hb)
  have a_:=uxQ hvan (uxQ be b9)
  rw[aQ (R:=JsD (Polynomial F))] at a_
  have aZ:(∑ idx:Jsr m s,
    JQF ((∑ e:Jsx wY W s,g_coord e*ugP m s (C x0) y0 e.1 idx) -
     (∑ b:Jsr (m-k) (s-1),v_coord b*uhA (C x0) y0 f_coord b.1 idx)) *
     udE idx.1) =
    (∑ idx:Jsr m s,JQF (∑ e:Jsx wY W s,
     g_coord e*ugP m s (C x0) y0 e.1 idx)*udE idx.1) -
    (∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k) (s-1),
     v_coord b*uhA (C x0) y0 f_coord b.1 idx)*udE idx.1):=by
   rw[← ao (R:=JsD (Polynomial F))]
   apply Finset.sum_congr rfl;intro idx _
   unfold JQF;simp only[map_sub];exact aR (R:=JsD (Polynomial F)) _ _ _
  rw[aZ];exact a_
 intro idx;exact sub_eq_zero.mp (aY idx)
private lemma aq
  (sf0 sf1:Jas (Polynomial F)) (m s:ℕ) {k:ℕ} (x0:F) (y0:Polynomial F)
  (a_:fC (Polynomial.X*sf1+Polynomial.C Polynomial.X*sf0) (2*k+1))
  (aY:fC sf0 (2*k-1))
  (aZ:fC sf1 (2*k-1))
  (e1 e2:ℕ × ℕ × ℕ × ℕ) (be:e1.2.1<2) (bf:e1.1+e1.2.1+e2.1+e2.2.1<=s) :
  fC (fI sf0 sf1 s x0 y0 e1 e2 -
   ∑ idx:Jsr m s,Polynomial.C (Polynomial.C (a7 m s x0 y0 e1 e2 idx)) *
    uio sf0 sf1 s idx.1)
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 classical
 rcases e1 with ⟨k1,r1,b1,a1⟩
 rcases e2 with ⟨q2,j2,a2,b2⟩
 dsimp only at be bf ⊢
 have hcomm:∀ (f:ℕ -> ℕ ->Jsr m s->Jas (Polynomial F)),
   (∑ idx:Jsr m s,∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),f a' b' idx) =
   ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),∑ idx:Jsr m s,f a' b' idx:=by
  intro f;rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro a' _;rw[Finset.sum_comm]
 have ba:fI sf0 sf1 s x0 y0 (k1,r1,b1,a1) (q2,j2,a2,b2) -
   ∑ idx:Jsr m s,
    Polynomial.C (Polynomial.C (a7 m s x0 y0 (k1,r1,b1,a1) (q2,j2,a2,b2) idx)) *
    uio sf0 sf1 s idx.1 =
   ∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
    Polynomial.C (Polynomial.C ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a') *
     ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b')))) *
    (if r1=0 then
     (uio sf0 sf1 s (q2,k1+j2,a'+a2,b'+b2) -
      ∑ idx:Jsr m s,
       Polynomial.C (Polynomial.C ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)) *
        uio sf0 sf1 s idx.1)
     else
     Polynomial.C (Polynomial.C y0)*(uio sf0 sf1 s (q2,k1+j2,a'+a2,b'+b2) -
      ∑ idx:Jsr m s,
       Polynomial.C (Polynomial.C ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)) *
        uio sf0 sf1 s idx.1) +
     Polynomial.C (Polynomial.C (C x0))*(uio sf0 sf1 s (q2,k1+1+j2,a'+a2,b'+b2) -
      ∑ idx:Jsr m s,
       Polynomial.C (Polynomial.C ((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)) *
        uio sf0 sf1 s idx.1) +
     (uio sf0 sf1 s (q2+1,k1+j2,a'+a2,b'+b2) -
      ∑ idx:Jsr m s,
       Polynomial.C (Polynomial.C ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)) *
        uio sf0 sf1 s idx.1)):=by
  unfold fI a7
  simp_rw[map_sum,Finset.sum_mul]
  rw[hcomm,← ao (R:=Jas (Polynomial F))]
  apply Finset.sum_congr rfl;intro a' _
  rw[← ao (R:=Jas (Polynomial F))]
  apply Finset.sum_congr rfl;intro b' _
  rcases (show r1=0\/r1=1 by omega) with rfl|rfl
  ·simp only[↓reduceIte]
   have b9:(∑ idx:Jsr m s,
     Polynomial.C (Polynomial.C (
      (Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a') *
      ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b')) *
      ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F))) *
     uio sf0 sf1 s idx.1) =
     Polynomial.C (Polynomial.C ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a') *
      ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b')))) *
     ∑ idx:Jsr m s,
      Polynomial.C (Polynomial.C ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)) *
       uio sf0 sf1 s idx.1:=by
    rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro idx _
    simp only[map_mul,mul_assoc]
   rw[b9];exact (am (R:=Jas (Polynomial F)) _ _ _).symm
  ·simp only[one_ne_zero,↓reduceIte]
   have h3:∀ (f1 f2 f3:Jsr m s->Jas (Polynomial F)),
     (∑ idx,f1 idx)+(∑ idx,f2 idx)+(∑ idx,f3 idx) = ∑ idx,(f1 idx+f2 idx+f3 idx):=by
    intro f1 f2 f3;rw[← Finset.sum_add_distrib,← Finset.sum_add_distrib]
   set cc:Jas (Polynomial F):=
    Polynomial.C (Polynomial.C ((Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a') *
     ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b'))))
   set s1:Jas (Polynomial F):= ∑ idx:Jsr m s,
    Polynomial.C (Polynomial.C ((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)) *
     uio sf0 sf1 s idx.1
   set s2:Jas (Polynomial F):= ∑ idx:Jsr m s,
    Polynomial.C (Polynomial.C ((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)) *
     uio sf0 sf1 s idx.1
   set s3:Jas (Polynomial F):= ∑ idx:Jsr m s,
    Polynomial.C (Polynomial.C ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)) *
     uio sf0 sf1 s idx.1
   have b7 :
     (∑ idx:Jsr m s,
      Polynomial.C (Polynomial.C (
       (Nat.choose a1 a':Polynomial F)*((C x0) ^ 2) ^ (a1-a') *
       ((Nat.choose b1 b':Polynomial F)*(y0 ^ 2) ^ (b1-b')) *
       (y0*((ufB m s q2 (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F) +
        C x0*((ufB m s q2 (k1+1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F) +
        ((ufB m s (q2+1) (k1+j2) (a'+a2) (b'+b2) idx:ℕ):Polynomial F)))) *
       uio sf0 sf1 s idx.1) =
     cc*Polynomial.C (Polynomial.C y0)*s1 +
      cc*Polynomial.C (Polynomial.C (C x0))*s2+cc*s3:=by
    dsimp only[cc,s1,s2,s3]
    simp_rw[Finset.mul_sum];rw[h3]
    apply Finset.sum_congr rfl;intro idx _
    simp only[map_mul,map_add]
    exact aP (R:=Jas (Polynomial F)) _ _ _ _ _ _ _
   rw[b7]
   exact aO cc (Polynomial.C (Polynomial.C y0)) (Polynomial.C (Polynomial.C (C x0))) _ _ _ s1 s2 s3
 rw[ba]
 apply gk;intro a' _;apply gk;intro b' _;apply gC
 rcases (show r1=0\/r1=1 by omega) with rfl|rfl
 ·simp only[↓reduceIte]
  exact fX sf0 sf1 k m s q2 (k1+j2) (a'+a2) (b'+b2)
   (by omega) a_ aY aZ
 ·simp only[one_ne_zero,↓reduceIte]
  apply fV
  ·apply fV
   ·exact gC _ (fX sf0 sf1 k m s q2 (k1+j2) (a'+a2) (b'+b2)
     (by omega) a_ aY aZ)
   ·exact gC _ (fX sf0 sf1 k m s q2 (k1+1+j2) (a'+a2) (b'+b2)
     (by omega) a_ aY aZ)
  ·exact fX sf0 sf1 k m s (q2+1) (k1+j2) (a'+a2) (b'+b2)
    (by omega) a_ aY aZ
private lemma aU {wY W_F W m s k:ℕ} (a_:0<wY) (hs:1<=s)
  (x0:F) (y0:Polynomial F)
  (f_coord:Jsx wY W_F 1->Polynomial F)
  (g_coord:Jsx wY W s->Polynomial F)
  (v_coord:Jsr (m-k) (s-1)->Polynomial F)
  (b7:(∑ e:Jsx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 1≠0) :
  let Fpoly:Jf9 (Polynomial F):= ∑ e:Jsx wY W_F 1,cC (f_coord e)*ucS e.1
  let Gpoly:Jf9 (Polynomial F):= ∑ e:Jsx wY W s,cC (g_coord e)*ucS e.1
  let aZ:Jas (Polynomial F):=YQz (Fpoly.coeff 0) x0 y0
  let aY:Jas (Polynomial F):=YQz (Fpoly.coeff 1) x0 y0
  YQz (Polynomial.resultant Fpoly Gpoly 1 s) x0 y0 =
   (∑ e:Jsx wY W s,
    Polynomial.C (Polynomial.C (g_coord e))*fI aZ aY s x0 y0 e.1 (0,0,0,0)) -
   (∑ b:Jsr (m-k) (s-1),
    Polynomial.C (Polynomial.C (v_coord b)) *
     (∑ e1:Jsx wY W_F 1,
      Polynomial.C (Polynomial.C (f_coord e1))*fI aZ aY s x0 y0 e1.1 b.1)):=by
 let K:=FractionRing (Jas (Polynomial F))
 let ι:Jas (Polynomial F) →+* K:=algebraMap (Jas (Polynomial F)) K
 have hι_inj:Function.Injective ι:=IsFractionRing.injective (Jas (Polynomial F)) K
 have:CharP K 2:=charP_of_injective_ringHom hι_inj 2
 exact aN ι hι_inj a_ hs x0 y0 f_coord g_coord v_coord b7
private lemma aV {wY W m s k:ℕ} (bf:0<wY)
  (sf0 sf1:Jas (Polynomial F)) (x0:F) (y0:Polynomial F)
  (g_coord:Jsx wY W s->Polynomial F)
  (a_:fC (Polynomial.X*sf1+Polynomial.C Polynomial.X*sf0) (2*k+1))
  (aY:fC sf0 (2*k-1))
  (aZ:fC sf1 (2*k-1)) :
  fC
   ((∑ e:Jsx wY W s,
     Polynomial.C (Polynomial.C (g_coord e))*fI sf0 sf1 s x0 y0 e.1 (0,0,0,0)) -
    (∑ idx:Jsr m s,
     Polynomial.C (Polynomial.C (∑ e:Jsx wY W s,g_coord e*ugP m s (C x0) y0 e.1 idx)) *
      uio sf0 sf1 s idx.1))
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 classical
 have ba :
   (∑ e:Jsx wY W s,
     Polynomial.C (Polynomial.C (g_coord e))*fI sf0 sf1 s x0 y0 e.1 (0,0,0,0)) -
   (∑ idx:Jsr m s,
     Polynomial.C (Polynomial.C (∑ e:Jsx wY W s,g_coord e*ugP m s (C x0) y0 e.1 idx)) *
      uio sf0 sf1 s idx.1) =
   ∑ e:Jsx wY W s,Polynomial.C (Polynomial.C (g_coord e)) *
    (fI sf0 sf1 s x0 y0 e.1 (0,0,0,0) -
     ∑ idx:Jsr m s,Polynomial.C (Polynomial.C (ugP m s (C x0) y0 e.1 idx)) *
      uio sf0 sf1 s idx.1):=by
  simp_rw[map_sum,Finset.sum_mul]
  rw[Finset.sum_comm,← ao (R:=Jas (Polynomial F))]
  apply Finset.sum_congr rfl;intro e _
  have b7:(∑ idx:Jsr m s,
     Polynomial.C (Polynomial.C (g_coord e*ugP m s (C x0) y0 e.1 idx)) *
      uio sf0 sf1 s idx.1) =
    Polynomial.C (Polynomial.C (g_coord e)) *
     ∑ idx:Jsr m s,Polynomial.C (Polynomial.C (ugP m s (C x0) y0 e.1 idx)) *
      uio sf0 sf1 s idx.1:=by
   rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro idx _
   simp only[map_mul,mul_assoc]
  rw[b7]
  exact (am (R:=Jas (Polynomial F)) _ _ _).symm
 rw[ba];apply gk;intro e _;apply gC
 have b9:=(uew wY W s bf e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
 have h:=aq sf0 sf1 m s x0 y0 a_ aY aZ
  e.1 (0,0,0,0) b9.1 (by dsimp;omega)
 have be:∀ idx:Jsr m s,
   a7 m s x0 y0 e.1 (0,0,0,0) idx=ugP m s (C x0) y0 e.1 idx:=by
  intro idx;rcases e.1 with ⟨k1,r1,b1,a1⟩
  simp only[a7,ugP,add_zero,zero_add]
 simp_rw[be] at h
 exact h
private lemma aW {wY W_F m s k:ℕ} (bj:0<wY) (hs:1<=s)
  (sf0 sf1:Jas (Polynomial F)) (x0:F) (y0:Polynomial F)
  (f_coord:Jsx wY W_F 1->Polynomial F)
  (v_coord:Jsr (m-k) (s-1)->Polynomial F)
  (b7:fC (Polynomial.X*sf1+Polynomial.C Polynomial.X*sf0) (2*k+1))
  (aY:fC sf0 (2*k-1))
  (aZ:fC sf1 (2*k-1)) :
  fC
   ((∑ b:Jsr (m-k) (s-1),
     Polynomial.C (Polynomial.C (v_coord b)) *
      (∑ e1:Jsx wY W_F 1,
       Polynomial.C (Polynomial.C (f_coord e1))*fI sf0 sf1 s x0 y0 e1.1 b.1)) -
    (∑ idx:Jsr m s,
     Polynomial.C (Polynomial.C (∑ b:Jsr (m-k) (s-1),
      v_coord b*uhA (C x0) y0 f_coord b.1 idx)) *
      uio sf0 sf1 s idx.1))
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 classical
 have be :
   (∑ b:Jsr (m-k) (s-1),
     Polynomial.C (Polynomial.C (v_coord b)) *
      (∑ e1:Jsx wY W_F 1,
       Polynomial.C (Polynomial.C (f_coord e1))*fI sf0 sf1 s x0 y0 e1.1 b.1)) -
   (∑ idx:Jsr m s,
     Polynomial.C (Polynomial.C (∑ b:Jsr (m-k) (s-1),
      v_coord b*uhA (C x0) y0 f_coord b.1 idx)) *
      uio sf0 sf1 s idx.1) =
   ∑ b:Jsr (m-k) (s-1),Polynomial.C (Polynomial.C (v_coord b)) *
    (∑ e1:Jsx wY W_F 1,Polynomial.C (Polynomial.C (f_coord e1)) *
     (fI sf0 sf1 s x0 y0 e1.1 b.1 -
      ∑ idx:Jsr m s,
       Polynomial.C (Polynomial.C (a7 m s x0 y0 e1.1 b.1 idx)) *
       uio sf0 sf1 s idx.1)):=by
  have a_:(∑ idx:Jsr m s,
     Polynomial.C (Polynomial.C (∑ b:Jsr (m-k) (s-1),
      v_coord b*uhA (C x0) y0 f_coord b.1 idx))*uio sf0 sf1 s idx.1) =
    ∑ b:Jsr (m-k) (s-1),
     ∑ idx:Jsr m s,
      Polynomial.C (Polynomial.C (v_coord b*uhA (C x0) y0 f_coord b.1 idx))*uio sf0 sf1 s idx.1:=by
   trans ∑ idx:Jsr m s,∑ b:Jsr (m-k) (s-1),
     Polynomial.C (Polynomial.C (v_coord b*uhA (C x0) y0 f_coord b.1 idx))*uio sf0 sf1 s idx.1
   ·apply Finset.sum_congr rfl;intro idx _
    simp only[map_sum,Finset.sum_mul]
   ·exact Finset.sum_comm
  rw[a_,← ao (R:=Jas (Polynomial F))]
  apply Finset.sum_congr rfl;intro b _
  simp_rw[aS]
  rw[Finset.mul_sum,Finset.mul_sum]
  have b9:(∑ idx:Jsr m s,
    Polynomial.C (Polynomial.C (v_coord b *
     ∑ e1:Jsx wY W_F 1,f_coord e1*a7 m s x0 y0 e1.1 b.1 idx)) *
    uio sf0 sf1 s idx.1) =
    ∑ e1:Jsx wY W_F 1,Polynomial.C (Polynomial.C (v_coord b)) *
     (Polynomial.C (Polynomial.C (f_coord e1)) *
      ∑ idx:Jsr m s,
       Polynomial.C (Polynomial.C (a7 m s x0 y0 e1.1 b.1 idx)) *
        uio sf0 sf1 s idx.1):=by
   trans ∑ idx:Jsr m s,∑ e1:Jsx wY W_F 1,
     Polynomial.C (Polynomial.C (v_coord b)) *
      (Polynomial.C (Polynomial.C (f_coord e1)) *
       (Polynomial.C (Polynomial.C (a7 m s x0 y0 e1.1 b.1 idx)) *
        uio sf0 sf1 s idx.1))
   ·apply Finset.sum_congr rfl;intro idx _
    simp only[map_mul,map_sum,Finset.mul_sum,Finset.sum_mul,mul_assoc]
   ·rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro e1 _
    rw[← Finset.mul_sum,← Finset.mul_sum]
  rw[b9,← ao (R:=Jas (Polynomial F))]
  apply Finset.sum_congr rfl;intro e1 _
  rw[← am (R:=Jas (Polynomial F)),← am (R:=Jas (Polynomial F))]
 rw[be];apply gk;intro b _;apply gC
 apply gk;intro e1 _;apply gC
 have ba:=(uew wY W_F 1 bj e1.1.1 e1.1.2.1 e1.1.2.2.1 e1.1.2.2.2).mp e1.2
 have hmem2:=((ujg (m-k) (s-1) b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2).mp b.2).1
 exact aq sf0 sf1 m s x0 y0 b7 aY aZ
  e1.1 b.1 ba.1 (by omega)
private lemma aX {A:Type*} [CommRing A] {S1 S2 C:Jas A} {r:ℕ}
  (h1:fC (S1-C) r) (h2:fC (S2-C) r):fC (S1-S2) r:=by
 intro a b hab
 have h1':=h1 a b hab
 have h2':=h2 a b hab
 rw[Polynomial.coeff_sub,Polynomial.coeff_sub,sub_eq_zero] at h1' h2'
 rw[Polynomial.coeff_sub,Polynomial.coeff_sub,h1',h2',sub_self]
set_option maxHeartbeats 2400000 in
theorem u2Y {wY W_F W m s k:ℕ} (b9:0<wY) (hs:1<=s)
  (x0:F) (y0:Polynomial F)
  (f_coord:Jsx wY W_F 1->Polynomial F)
  (g_coord:Jsx wY W s->Polynomial F)
  (v_coord:Jsr (m-k) (s-1)->Polynomial F)
  (bm:(∑ e:Jsx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 1≠0)
  (hk:JsG (∑ e:Jsx wY W_F 1,JQF (f_coord e)*udF (C x0) y0 e.1) k)
  (hvan:JsG
   ((∑ e:Jsx wY W s,JQF (g_coord e)*udF (C x0) y0 e.1) -
    (∑ e1:Jsx wY W_F 1,JQF (f_coord e1)*udF (C x0) y0 e1.1) *
    (∑ b:Jsr (m-k) (s-1),JQF (v_coord b)*udE b.1)) m) :
  let Fpoly:Jf9 (Polynomial F):= ∑ e:Jsx wY W_F 1,cC (f_coord e)*ucS e.1
  let Gpoly:Jf9 (Polynomial F):= ∑ e:Jsx wY W s,cC (g_coord e)*ucS e.1
  YQB (Polynomial.resultant Fpoly Gpoly 1 s) x0 y0
   (if k=0 then 2*m-s else 2*m+s*(2*k-1)):=by
 classical
 intro Fpoly Gpoly
 let be:Jas (Polynomial F):=YQz (Fpoly.coeff 0) x0 y0
 let ba:Jas (Polynomial F):=YQz (Fpoly.coeff 1) x0 y0
 have b7:fC (Polynomial.X*ba+Polynomial.C Polynomial.X*be) (2*k+1):=
  kdg b9 x0 y0 f_coord hk
 have aY:=kd8 b9 x0 y0 f_coord hk
 have bl:=aT (m:=m) (k:=k) b9 hs x0 y0 f_coord g_coord v_coord hvan
 have bj:=aV (m:=m) (k:=k) b9 be ba x0 y0 g_coord b7 aY.1 aY.2
 have aZ:=aW (m:=m) (k:=k) b9 hs be ba x0 y0 f_coord v_coord b7 aY.1 aY.2
 have bf :
   (∑ idx:Jsr m s,
     Polynomial.C (Polynomial.C (∑ e:Jsx wY W s,g_coord e*ugP m s (C x0) y0 e.1 idx)) *
      uio be ba s idx.1) =
   (∑ idx:Jsr m s,
     Polynomial.C (Polynomial.C (∑ b:Jsr (m-k) (s-1),
      v_coord b*uhA (C x0) y0 f_coord b.1 idx)) *
      uio be ba s idx.1):=by
  apply Finset.sum_congr rfl;intro idx _;rw[bl idx]
 rw[← bf] at aZ
 have a_:=aX bj aZ
 have hsΦ_eq:=aU (m:=m) (k:=k) b9 hs x0 y0 f_coord g_coord v_coord bm
 intro a b hab
 rw[hsΦ_eq]
 exact a_ a b hab
theorem kdi {wY W_F W m s k:ℕ} (ba:0<wY) (hs:1<=s)
  (x0:F) (y0:Polynomial F)
  (f_coord:Jsx wY W_F 1->Polynomial F)
  (g_coord:Jsx wY W s->Polynomial F)
  (v_coord:Jsr (m-k) (s-1)->Polynomial F)
  (b7:(∑ e:Jsx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 1≠0)
  (hk:JsG (∑ e:Jsx wY W_F 1,JQF (f_coord e)*udF (C x0) y0 e.1) k)
  (hvan:JsG
   ((∑ e:Jsx wY W s,JQF (g_coord e)*udF (C x0) y0 e.1) -
    (∑ e1:Jsx wY W_F 1,JQF (f_coord e1)*udF (C x0) y0 e1.1) *
    (∑ b:Jsr (m-k) (s-1),JQF (v_coord b)*udE b.1)) m)
  (hΦ:Polynomial.resultant
   (∑ e:Jsx wY W_F 1,cC (f_coord e)*ucS e.1)
   (∑ e:Jsx wY W s,cC (g_coord e)*ucS e.1) 1 s≠0) :
  let Fpoly:Jf9 (Polynomial F):= ∑ e:Jsx wY W_F 1,cC (f_coord e)*ucS e.1
  let Gpoly:Jf9 (Polynomial F):= ∑ e:Jsx wY W s,cC (g_coord e)*ucS e.1
  (2*(m:ℤ))+(s:ℤ)*(2*(k:ℤ)-1)<=
   (lineOrd (Polynomial.resultant Fpoly Gpoly 1 s) x0 y0:ℤ):=by
 intro Fpoly Gpoly
 have a_:=u2Y ba hs x0 y0 f_coord g_coord v_coord b7 hk hvan
 have aZ:(if k=0 then 2*m-s else 2*m+s*(2*k-1))<=
   lineOrd (Polynomial.resultant Fpoly Gpoly 1 s) x0 y0:=
  (YQC hΦ x0 y0 _).mp a_
 by_cases hk0:k=0
 ·subst hk0
  simp only[↓reduceIte] at aZ
  have aY:((2*m-s:ℕ):ℤ)<=(lineOrd (Polynomial.resultant Fpoly Gpoly 1 s) x0 y0:ℤ):=by
   exact_mod_cast aZ
  omega
 ·simp only[hk0,↓reduceIte] at aZ
  have aY:((2*m+s*(2*k-1):ℕ):ℤ)<=
    (lineOrd (Polynomial.resultant Fpoly Gpoly 1 s) x0 y0:ℤ):=by
   exact_mod_cast aZ
  have b9:1<=2*k:=by omega
  rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub b9] at aY
  push_cast at aY
  linarith
end Deg1LineOrd
section Concrete6401
open ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
