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
local notation (priority:=high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
lemma u7W {F:Jf9 (Polynomial Fld)}
  (aA:Irreducible F) (hdeg:1<=F.natDegree):
  Irreducible (kd2 F):=by
 classical
 let alg:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have ab:Function.Injective alg:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have al:Function.Injective (kd2 (F:=Fld)):=
  Polynomial.map_injective _ (Polynomial.map_injective _ (Polynomial.map_injective _ ab))
 have av:Prime F:=UniqueFactorizationMonoid.irreducible_iff_prime.mp aA
 have aq: ∀ R:Jf9 (RatFunc Fld),
   ∃ (d:Polynomial Fld) (R':Jf9 (Polynomial Fld)),d≠0/\cC (alg d)*R=kd2 R':=by
  intro R
  let coords:Finset (ℕ × ℕ × ℕ):=
   R.support.biUnion fun k=> (R.coeff k).support.biUnion fun j=>
    ((R.coeff k).coeff j).support.image fun i=> (k,j,i)
  have aB: ∀ c:ℕ × ℕ × ℕ,∃ (n d:Polynomial Fld),d≠0/\
    alg d*(((R.coeff c.1).coeff c.2.1).coeff c.2.2)=alg n:=fun c=> by
   obtain ⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial Fld)) (((R.coeff c.1).coeff c.2.1).coeff c.2.2)
   exact ⟨n,d,nonZeroDivisors.ne_zero d.2,by simpa [mul_comm] using hd⟩
  choose nC dC hdC_ne hndC using aB
  let d:Polynomial Fld:= ∏ c∈coords,dC c
  have aF:d≠0:=Finset.prod_ne_zero_iff.mpr fun c _=> hdC_ne c
  have aI: ∀ k j i,∃ p:Polynomial Fld,alg d*(((R.coeff k).coeff j).coeff i)=alg p:=by
   intro k j i
   by_cases hnz:((R.coeff k).coeff j).coeff i=0
   ·exact ⟨0,by simp[hnz]⟩
   ·have aG:(k,j,i)∈coords:=by
     simp only[coords,Finset.mem_biUnion,Finset.mem_image,Polynomial.mem_support_iff,Prod.mk.injEq]
     exact ⟨k,fun h=> hnz (by simp[h]),j,fun h=> hnz (by simp[h]),i,hnz,rfl,rfl,rfl⟩
    refine ⟨(∏ c∈coords.erase (k,j,i),dC c)*nC (k,j,i),?_⟩
    have aC:d=(∏ c∈coords.erase (k,j,i),dC c)*dC (k,j,i):=
     (Finset.mul_prod_erase coords dC aG).symm.trans (mul_comm _ _)
    rw[aC,map_mul,map_mul,mul_assoc,hndC (k,j,i)]
  choose pC hpC using aI
  let R':Jf9 (Polynomial Fld):=
   ∑ k∈R.support,Polynomial.monomial k (∑ j∈(R.coeff k).support,
    Polynomial.monomial j (∑ i∈((R.coeff k).coeff j).support,Polynomial.monomial i (pC k j i)))
  refine ⟨d,R',aF,?_⟩
  apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
  have hL:(((cC (alg d)*R).coeff k).coeff j).coeff i=alg d*(((R.coeff k).coeff j).coeff i):=by
   unfold cC;simp[Polynomial.coeff_C_mul]
  rw[hL,hpC k j i]
  have hR:(((kd2 R').coeff k).coeff j).coeff i=alg (((R'.coeff k).coeff j).coeff i):=by
   dsimp only[alg];simp[kd2,kd3]
  rw[hR];congr 1
  dsimp only[R'];rw[udi]
  by_cases hk:k∈R.support
  ·rw[Finset.sum_eq_single k]
   ·rw[Polynomial.coeff_monomial_same,udi]
    by_cases hj:j∈(R.coeff k).support
    ·rw[Finset.sum_eq_single j]
     ·rw[Polynomial.coeff_monomial_same,udi]
      by_cases hi:i∈((R.coeff k).coeff j).support
      ·rw[Finset.sum_eq_single i]
       ·rw[Polynomial.coeff_monomial_same]
       ·intro i' _ ao;simp[Polynomial.coeff_monomial,ao]
       ·intro h;exact absurd hi h
      ·rw[Finset.sum_eq_zero]
       ·apply ab;rw[← hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hi),mul_zero]
       ·intro i' hi';simp[Polynomial.coeff_monomial,show i'≠i from fun h=> hi (h ▸ hi')]
     ·intro j' _ ao;simp[Polynomial.coeff_monomial,ao]
     ·intro h;exact absurd hj h
    ·rw[Finset.sum_eq_zero]
     ·rw[Polynomial.coeff_zero];apply ab
      rw[← hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hj),Polynomial.coeff_zero,mul_zero]
     ·intro j' hj';simp[Polynomial.coeff_monomial,show j'≠j from fun h=> hj (h ▸ hj')]
   ·intro k' _ ao;simp[Polynomial.coeff_monomial,ao]
   ·intro h;exact absurd hk h
  ·rw[Finset.sum_eq_zero]
   ·rw[Polynomial.coeff_zero,Polynomial.coeff_zero];apply ab
    rw[← hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hk),Polynomial.coeff_zero,Polynomial.coeff_zero,mul_zero]
   ·intro k' hk';simp[Polynomial.coeff_monomial,show k'≠k from fun h=> hk (h ▸ hk')]
 refine ⟨?_,?_⟩
 ·intro hu
  have h0:=Polynomial.natDegree_eq_zero_of_isUnit hu
  have h1:(kd2 F).natDegree=F.natDegree:=
   Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ (Polynomial.map_injective _ ab)) F
  omega
 ·intro a b hab
  obtain ⟨da,A,aJ,hA⟩:=aq a
  obtain ⟨db,B,aH,hB⟩:=aq b
  have ap:kd2 (cC (da*db)*F)=kd2 (A*B):=by
   rw[map_mul,map_mul,← hA,← hB,show kd2 (cC (da*db))=cC (alg da)*cC (alg db) by
    dsimp only[alg];unfold kd2 kd3 cC;simp[map_mul,Polynomial.map_C]]
   rw[hab];ring
  have ak:cC (da*db)*F=A*B:=al ap
  have ai: ∀ (d1:Polynomial Fld) (X1 Y1:Jf9 (Polynomial Fld)) (y1:Jf9 (RatFunc Fld)),
    d1≠0->cC (alg d1)*y1=kd2 Y1->cC (da*db)*F=X1*Y1->F∣X1 →
    IsUnit y1:=by
   intro d1 X1 Y1 y1 hd1 hy1 heq ⟨U,hU⟩
   rw[hU] at heq
   have aw:cC (da*db)=U*Y1:=mul_left_cancel₀ aA.ne_zero (by
    calc
     F*cC (da*db)=cC (da*db)*F:=by ring
     _=F*U*Y1:=heq
     _=F*(U*Y1):=by ring)
   have aj:=congrArg kd2 aw
   rw[map_mul,← hy1] at aj
   have aD:kd2 (cC (da*db))=cC (alg (da*db)):=by
    dsimp only[alg];unfold kd2 kd3 cC;simp[Polynomial.map_C]
   rw[aD] at aj
   have aK:IsUnit (cC (alg (da*db)):Jf9 (RatFunc Fld)):=by
    have ao:alg (da*db)≠0:=fun h0=> mul_ne_zero aJ aH (ab (h0.trans (map_zero alg).symm))
    exact Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ ao)))
   rcases aK with ⟨u,hu⟩
   refine isUnit_iff_exists_inv.mpr ⟨kd2 U*cC (alg d1)*(u⁻¹:_),?_⟩
   calc
    y1*(kd2 U*cC (alg d1)*(u⁻¹:_))
     = (kd2 U*(cC (alg d1)*y1))*(u⁻¹:_):=by ring
    _=cC (alg (da*db))*(u⁻¹:_):=by rw[← aj]
    _=(u:_)*(u⁻¹:_):=by rw[hu]
    _=1:=Units.mul_inv u
  have am:F∣A*B:=⟨cC (da*db),by rw[← ak];ring⟩
  rcases av.dvd_or_dvd am with hFA|hFB
  ·right;exact ai db A B b aH hB ak hFA
  ·left;exact ai da B A a aJ hA (ak.trans (by ring)) hFB
lemma K5P (F:Jf9 (Polynomial Fld)) (z:Fld):
  ubu (JfU F) z=JfU (ubu F z):=by
 apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
 have ab: ∀ (Q:Jf9 (Polynomial Fld)) k' j' i',
   (((ubu Q z).coeff k').coeff j').coeff i'=((((Q.coeff k').coeff j').coeff i').eval z):=by
  intro Q k' j' i'
  unfold ubu
  simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom]
 rw[ab,uhv,uhv,Polynomial.coeff_add,Polynomial.coeff_add,
  Polynomial.coeff_add,Polynomial.coeff_add,coeff_dXBi,coeff_dXBi,
  Polynomial.coeff_derivative,Polynomial.coeff_derivative,Polynomial.eval_add]
 have h1:((((F.coeff k).coeff j).coeff (i+1))*(((i:ℕ):Polynomial Fld)+1)).eval z =
   (((ubu F z).coeff k).coeff j).coeff (i+1)*((i:Fld)+1):=by
  rw[Polynomial.eval_mul,ab]
  simp only[Polynomial.eval_add,Polynomial.eval_natCast,Polynomial.eval_one]
 refine congrArg₂ (· + ·) h1 ?_
 cases k with
 | zero=> simp only[↓reduceIte,Polynomial.coeff_zero,Polynomial.eval_zero]
 | succ k'=>
   simp only[Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one,Polynomial.coeff_derivative]
   have aj:((j:ℕ):Polynomial (Polynomial Fld))+1=Polynomial.C (((j:ℕ):Polynomial Fld)+1):=by
    simp only[map_add,map_natCast,map_one]
   have ai:((j:ℕ):Polynomial Fld)+1=Polynomial.C ((j:Fld)+1):=by
    simp only[map_add,map_natCast,map_one]
   rw[aj,ai,Polynomial.coeff_mul_C,Polynomial.coeff_mul_C,Polynomial.eval_mul,ab]
   simp only[Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_natCast,Polynomial.eval_one]
lemma K5Q {F:Jf9 (Polynomial Fld)} {D:ℕ}
  (hD: ∀ k j i,(((F.coeff k).coeff j).coeff i).natDegree<=D) (k j i:ℕ):
  ((((JfU F).coeff k).coeff j).coeff i).natDegree<=D:=by
 rw[uhv,Polynomial.coeff_add,Polynomial.coeff_add,coeff_dXBi,Polynomial.coeff_derivative]
 refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
 ·exact Polynomial.natDegree_mul_le.trans (by
   have h1:(((i:ℕ):Polynomial Fld)+1).natDegree=0:=by
    rw[show ((i:ℕ):Polynomial Fld)+1=Polynomial.C ((i:Fld)+1) by simp]
    exact Polynomial.natDegree_C _
   rw[h1,add_zero];exact hD k j (i+1))
 ·cases k with
  | zero=> simp
  | succ k'=>
    simp only[Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one,Polynomial.coeff_derivative]
    rw[show ((j:ℕ):Polynomial (Polynomial Fld))+1=Polynomial.C (((j:ℕ):Polynomial Fld)+1) by simp,
     Polynomial.coeff_mul_C]
    exact Polynomial.natDegree_mul_le.trans (by
     have h1:(((j:ℕ):Polynomial Fld)+1).natDegree=0:=by
      rw[show ((j:ℕ):Polynomial Fld)+1=Polynomial.C ((j:Fld)+1) by simp]
      exact Polynomial.natDegree_C _
     rw[h1,add_zero];exact hD k' (j+1) i)
lemma K5R (F G:Jf9 (Polynomial Fld)) (dF dG D:ℕ)
  (hF: ∀ k j i,(((F.coeff k).coeff j).coeff i).natDegree<=D)
  (hG: ∀ k j i,(((G.coeff k).coeff j).coeff i).natDegree<=D) (j i:ℕ):
  ((((Polynomial.resultant F G dF dG).coeff j).coeff i).natDegree)<=(dF+dG)*D:=by
 have hmul: ∀ (A B:Jas (Polynomial Fld)) (DA DB:ℕ),
   (∀ j' i',((A.coeff j').coeff i').natDegree<=DA) →
   (∀ j' i',((B.coeff j').coeff i').natDegree<=DB) →
   ∀ j' i',(((A*B).coeff j').coeff i').natDegree<=DA+DB:=by
  intro A B DA DB hA hB j' i'
  rw[Polynomial.coeff_mul,udi]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun x _=> ?_)
  dsimp only[Function.comp_apply]
  exact ur6 (hA x.1) (hB x.2) i'
 have ab: ∀ {ι:Type} (s:Finset ι) (f:ι->Jas (Polynomial Fld)),
   (∀ t∈s,∀ j' i',(((f t).coeff j').coeff i').natDegree<=D) →
   ∀ j' i',((((∏ t∈s,f t).coeff j').coeff i').natDegree)<=s.card*D:=by
  classical
  intro ι s f hf
  induction s using Finset.induction_on with
  | empty=>
    intro j' i'
    simp only[Finset.prod_empty,Polynomial.coeff_one,Finset.card_empty,zero_mul]
    split_ifs
    ·simp only[Polynomial.coeff_one];split_ifs
     ·exact Nat.le_of_eq Polynomial.natDegree_one
     ·exact Nat.le_of_eq Polynomial.natDegree_zero
    ·simp only[Polynomial.coeff_zero,Polynomial.natDegree_zero,le_refl]
  | insert a s ha ih=>
    intro j' i'
    rw[Finset.prod_insert ha,Finset.card_insert_of_notMem ha,Nat.add_one_mul]
    have h1:=hmul (f a) (∏ t∈s,f t) D (s.card*D) (hf a (Finset.mem_insert_self a s))
     (ih fun t ht=> hf t (Finset.mem_insert_of_mem ht)) j' i'
    omega
 unfold Polynomial.resultant
 rw[Matrix.det_apply,udi,udi]
 refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=> ?_)
 dsimp only[Function.comp_apply]
 have ai: ∀ (u:ℤˣ) (p:Jas (Polynomial Fld)),
   (((u • p).coeff j).coeff i).natDegree<=((p.coeff j).coeff i).natDegree:=fun u p=> by
  rw[Units.smul_def]
  rcases Int.units_eq_one_or u with rfl|rfl
  ·simp only[Units.val_one,one_zsmul,le_refl]
  ·simp only[Units.val_neg,Units.val_one,neg_zsmul,one_zsmul,Polynomial.coeff_neg,Polynomial.natDegree_neg,le_refl]
 refine (ai _ _).trans ?_
 refine (ab Finset.univ (fun t=> Polynomial.sylvester F G dF dG (σ t) t) (fun t _ j' i'=> ?_) j i).trans
  (by simp only[Finset.card_univ,Fintype.card_fin,le_refl])
 simp only[Polynomial.sylvester,Matrix.of_apply]
 refine Fin.addCases (fun r=> ?_) (fun r=> ?_) t
 ·simp only[Fin.addCases_left];split_ifs
  ·exact hG _ j' i'
  ·simp only[Polynomial.coeff_zero,Polynomial.natDegree_zero,Nat.zero_le]
 ·simp only[Fin.addCases_right];split_ifs
  ·exact hF _ j' i'
  ·simp only[Polynomial.coeff_zero,Polynomial.natDegree_zero,Nat.zero_le]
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
open ubx (linePow ugF udz)
open uiw
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Jas (Polynomial Fld)
abbrev A:ℕ:=1476900
abbrev ut3:=ubx.ufs
def uhQ (q B H:ℕ):ℚ:=
 let theta:ℚ:=((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)
 let psi:ℚ:=1+(2*(wY:ℚ)-1)*(2*(B:ℚ)-1)+2*((B-(2*wY+1):ℕ):ℚ)
 (2*(B:ℚ)-1)*(H:ℚ)+theta*((q:ℚ)*(B:ℚ)+(H:ℚ)*psi) +
  (q:ℚ)*((N-wY-1:ℕ):ℚ)*(B:ℚ)
lemma uAGy (q B H:ℕ):
  ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY+1)<=
   max (H:ℚ) (uhQ q B H):=by
 rcases Nat.eq_zero_or_pos B with rfl|hB
 ·rw[ordinaryUnifiedPowerFactorAtOrHeight_zero]
  exact le_max_left _ _
 ·rw[ordinaryUnifiedPowerFactorAtOrHeight_of_pos N wY q B H A (wY+1) hB]
  rw[ordinaryUnifiedPowerFactorAt_succ_eq N wY q B H A (by norm_num[wY,A]) (by norm_num[N,A])]
  have ai:ordinaryUnifiedPowerFactorRaw (((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) N wY q B H =
    uhQ q B H:=by
   unfold ordinaryUnifiedPowerFactorRaw uhQ ordinaryPsi
   have hsub:B-2*wY-1=B-(2*wY+1):=by omega
   have ab:1<=2*B:=by omega
   have aj:1<=2*wY:=by norm_num[wY]
   rw[hsub]
   push_cast
   rw[Nat.cast_sub ab,Nat.cast_sub aj]
   push_cast
   ring
  rw[ai]
  exact le_max_right _ _
theorem un4
  (u₀ u₁:Idx->Fld) (q:ℕ) (hq:1<=q)
  (R:Tri) (B H:ℕ) (hR:R≠0) (hB:R.natDegree<=B)
  (hH: ∀ j a,((R.coeff j).coeff a).natDegree<=H)
  (Vs:Finset Fld) (P:Fld->Fld[X]) (Az:Fld->Finset Idx)
  (hP: ∀ z∈Vs,(P z).natDegree<=wY)
  (aq: ∀ z∈Vs,triEval R z (P z)=0)
  (aw: ∀ z∈Vs,A<=(Az z).card)
  (al: ∀ z∈Vs,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (aC: ∀ z∈Vs,ut3 u₀ u₁ (Az z)):
  (Vs.card:ℚ)<=max (H:ℚ) (uhQ q B H):=by
 let dom:Fin BinaryIRSProfile.domainSize ↪ Fld:=BinaryIRSProfile.domain
 let u₀':Fin BinaryIRSProfile.domainSize->Fld:=u₀
 let u₁':Fin BinaryIRSProfile.domainSize->Fld:=u₁
 let values:Fin (q+1)->Fin BinaryIRSProfile.domainSize->Fld:=
  fun t=> if t.val=0 then u₀' else if t.val=q then u₁' else 0
 have am: ∀ z:Fld,powerBatchedWord (ℓ:=q) values z=fun i=> u₀' i+z^q*u₁' i:=by
  intro z
  funext i
  unfold powerBatchedWord
  rw[Fin.sum_univ_succ]
  simp only[values,Fin.val_zero,↓reduceIte,pow_zero,one_mul,Fin.val_succ,Nat.succ_ne_zero]
  congr 1
  let last:Fin q:=⟨q-1,by omega⟩
  rw[Finset.sum_eq_single last]
  ·have hval:last.val+1=q:=by dsimp[last];omega
   simp[hval]
  ·intro b _ hb
   have aD:b.val+1≠q:=by
    intro h;apply hb;exact Fin.ext (by dsimp[last];omega)
   simp[aD]
  ·intro h;exact absurd (Finset.mem_univ last) h
 have aB:ulR R≠0:=kVJ hR
 have hdeg:(ulR R).degreeOf (some 0)<=B:=
  (kVK R).trans hB
 have aG:MvPolynomial.CoeffNatDegreeLE (ulR R) H:=
  kVL R hH
 obtain ⟨ex,ai,aA⟩:=ReedSolomon.exists_baseExceptional_ordinaryPowerEquation
  (n:=BinaryIRSProfile.domainSize) (ℓ:=q) dom values
  (ulR R) wY H B (wY+1) A
  aB (by norm_num[wY]) (by norm_num[wY]) (by norm_num[wY,A]) aG hdeg
 have hsub:Vs ⊆ ex:=by
  intro z hz
  by_contra hzex
  have hPdeg:(P z).degree<(wY+1:ℕ):=by
   by_cases h0:P z=0
   ·simp[h0]
   ·exact (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm=>
     Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP z hz) (by omega))
  have av:differentialSpecialization (challengeSpecialization (ulR R) z) (P z)=0:=by
   rw[kVM]
   exact aq z hz
  have hagree:A<=(polynomialAgreementSet dom
    (powerBatchedWord (ℓ:=q) values z) (P z)).card:=by
   refine (aw z hz).trans (Finset.card_le_card ?_)
   intro i hi
   exact (ReedSolomon.mem_polynomialAgreementSet dom
    (powerBatchedWord (ℓ:=q) values z) (P z) i).mpr (by rw[am];exact al z hz i hi)
  obtain ⟨Pvec,ab,_,aj⟩:=aA z hzex (P z) hPdeg av hagree
  apply aC z hz
  refine ⟨Pvec 0,Pvec ⟨q,by omega⟩,?_,?_,?_⟩
  ·exact uzz.u4u (ab 0) le_rfl
  ·exact uzz.u4u (ab ⟨q,by omega⟩) le_rfl
  ·intro i hi
   have ak:(i:Fin BinaryIRSProfile.domainSize)∈polynomialAgreementSet dom
     (powerBatchedWord (ℓ:=q) values z) (P z):=
    (ReedSolomon.mem_polynomialAgreementSet dom
     (powerBatchedWord (ℓ:=q) values z) (P z) i).mpr (by rw[am];exact al z hz i hi)
   have ap: ∀ h,dom.trans ⟨RingHom.id Fld,h⟩=dom:=fun _=> by ext j;rfl
   have ao:(fun t j=> (RingHom.id Fld) (values t j))=values:=rfl
   rw[ap,ao] at aj
   rw[aj] at ak
   have ak':=(ReedSolomon.mem_commonCurveAgreementSet dom values Pvec i).mp ak
   have h0:=ak' 0
   have hq':=ak' ⟨q,by omega⟩
   simp only[values,Fin.val_zero,↓reduceIte,show q≠0 by omega] at h0 hq'
   exact ⟨h0,hq'⟩
 have aF:(Vs.card:ℚ)<=(ex.card:ℚ):=by exact_mod_cast Finset.card_le_card hsub
 have ai':(ex.card:ℚ)<=ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY+1):=by
  simpa only [show BinaryIRSProfile.domainSize=N from rfl] using ai
 exact aF.trans (ai'.trans (uAGy q B H))
abbrev quotCap:ℕ:=49_999_000_000_000_000
structure Ticket where
 m:ℕ
 s:ℕ
 tilt:ℕ
 height:ℕ
 weight:ℕ
 multiplier:ℕ
def Ticket.demand (t:Ticket):ℕ:=2*t.m-t.tilt%2
def Ticket.mu (t:Ticket) (k:ℕ):ℕ:=
 t.m-(t.tilt%2+t.tilt*(4*min k t.m-3))/2
def Ticket.degree (t:Ticket) (upper:ℕ):ℕ:=
 (3*t.weight+t.s*(upper-3*(wY-1)))/wY
def Ticket.resultantHeight (t:Ticket):ℕ:=3*t.height+t.s*198
def Ticket.orderCost (t:Ticket) (k:ℕ):ℕ:=
 t.height*(fmR (t.mu k) t.s-fmR (t.mu k-k) (t.s-3))
def Ticket.base (t:Ticket) (lower:ℕ):ℤ:=
 (fmE wY t.weight t.s:ℤ)*(t.height+1-(t.weight/(wY-1):ℕ)) -
 (fmE wY (t.weight-lower) (t.s-3):ℤ)*(t.height+1) -
 N*((fmR t.m t.s:ℤ)+fmR t.m (t.s-3)*((198+(t.s-3)+2*t.m:ℕ):ℤ))
def Ticket.valid (upper:ℕ) (t:Ticket):Bool:=
 decide (0<t.m/\3<=t.s/\198+t.s+2*t.m+t.weight/(wY-1)<=t.height/\
  t.weight+t.tilt*(2*upper-3*(wY-1))<t.demand*A/\
  max (t.resultantHeight:ℚ) (uhQ 1 (t.degree upper) t.resultantHeight)<=quotCap)
structure Interval where
 lower:ℕ
 upper:ℕ
 ceiling:ℤ
 tickets:List Ticket
def Interval.cutoff (c:Interval):ℕ:=
 c.tickets.foldr (fun t n=> max t.m n) 0
def Interval.orderCost (c:Interval) (k:ℕ):ℤ:=
 (c.tickets.map (fun t=> (t.multiplier:ℤ)*t.orderCost k)).sum
def Interval.base (c:Interval):ℤ:=
 (c.tickets.map (fun t=> (t.multiplier:ℤ)*t.base c.lower)).sum
def Interval.valid (c:Interval):Prop:=
 c.tickets.all (Ticket.valid c.upper)=true/\
 (List.range (c.cutoff+1)).all (fun k=>decide (c.orderCost k<=c.ceiling))=true/\
 (N:ℤ)*c.ceiling<c.base
instance (c:Interval):Decidable c.valid:=by
 unfold Interval.valid
 infer_instance
theorem le_cutoff {c:Interval} {t:Ticket} (ht:t∈c.tickets):t.m<=c.cutoff:=by
 unfold Interval.cutoff
 revert ht
 induction c.tickets with
 | nil=> simp
 | cons t' ts ih=>
  simp only[List.mem_cons,List.foldr_cons]
  rintro (rfl|hh)
  ·exact le_max_left _ _
  ·exact (ih hh).trans (le_max_right _ _)
theorem zqM (c:Interval) (k:ℕ):
  c.orderCost (min k c.cutoff)=c.orderCost k:=by
 unfold Interval.orderCost
 congr 1
 apply List.map_congr_left
 intro t ht
 have hl:=le_cutoff ht
 have hv:t.mu (min k c.cutoff)=t.mu k:=by
  unfold Ticket.mu
  rw[min_assoc,Nat.min_eq_right hl]
 have hm:t.mu k<=t.m:=Nat.sub_le _ _
 simp only[Ticket.orderCost,hv,show t.mu k-min k c.cutoff=t.mu k-k by omega]
theorem zqN {ι:Type*} [Fintype ι] (tickets:List Ticket) (k:ι->ℕ):
  (∑ i,(tickets.map (fun t=> (t.multiplier:ℤ)*t.orderCost (k i))).sum) =
  (tickets.map (fun t=> (t.multiplier:ℤ) * ↑(∑ i,t.orderCost (k i)))).sum:=by
 induction tickets with
 | nil=> simp
 | cons t ts ih=>
  simp only[List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih,Nat.cast_sum,Finset.mul_sum]
theorem uAuh {ι:Type*} [Fintype ι] (c:Interval) (hc:c.valid) (k:ι->ℕ)
  (hN:Fintype.card ι=N):
  ∃ t∈c.tickets,(↑(∑ i,t.orderCost (k i)):ℤ)<t.base c.lower:=by
 classical
 by_contra! hnone
 have per (i:ι) (_:i∈Finset.univ): c.orderCost (k i)<=c.ceiling:=by
  rw[← zqM c (k i)]
  exact of_decide_eq_true (List.all_eq_true.mp hc.2.1 _ (List.mem_range.mpr (by omega)))
 have tally:=Finset.sum_le_sum per
 rw[Finset.sum_const,Finset.card_univ,hN,nsmul_eq_mul] at tally
 have ab:c.base<= ∑ i:ι,c.orderCost (k i):=by
  unfold Interval.base Interval.orderCost
  rw[zqN]
  generalize c.tickets=ts at *
  induction ts with
  | nil=> simp
  | cons t ts ih=>
   simp only[List.map_cons,List.sum_cons]
   exact add_le_add (mul_le_mul_of_nonneg_left (hnone t (by simp)) (by positivity))
    (ih fun v hv=> hnone v (by simp[hv]))
 exact (not_lt_of_ge (ab.trans tally)) hc.2.2
def v0:Interval:=⟨3145722,3405042,0x66840969ebd3f2e0,[⟨12,3,0,15991248,35445599,886295869⟩,⟨25,5,1,8259882,68703737,113704131⟩]⟩
theorem vv0:v0.valid:=by decide +kernel
def v1:Interval:=⟨3405043,3668709,0x6594623990195cf0,[⟨12,3,0,15991248,35445599,886142955⟩,⟨24,5,1,8610448,65222603,113857045⟩]⟩
theorem vv1:v1.valid:=by decide +kernel
def v2:Interval:=⟨3668710,3937966,0x65a0cf7f7e2dbc54,[⟨12,3,0,15835234,35445599,887282146⟩,⟨25,5,1,8259882,67637889,112717854⟩]⟩
theorem vv2:v2.valid:=by decide +kernel
def v3:Interval:=⟨3937967,4210762,0x65acd1c702fda52c,[⟨12,3,0,15682234,35445599,888390962⟩,⟨26,5,1,7936744,70046097,111609038⟩]⟩
theorem vv3:v3.valid:=by decide +kernel
def v4:Interval:=⟨4210763,4480376,0x63f4665f394cb189,[⟨12,3,0,15532163,35445599,889705777⟩,⟨25,5,1,8302134,66553069,110294223⟩]⟩
theorem vv4:v4.valid:=by decide +kernel
def v5:Interval:=⟨4480377,4743847,0x630b889329dced40,[⟨12,3,0,15532163,35445599,889575488⟩,⟨24,5,1,8656372,63072327,110424512⟩]⟩
theorem vv5:v5.valid:=by decide +kernel
def v6:Interval:=⟨4743848,5003279,0x65557127ace2c0bb,[⟨13,3,0,14175625,38399399,911425201⟩,⟨21,4,1,10176110,53692063,88574799⟩]⟩
theorem vv6:v6.valid:=by decide +kernel
def v7:Interval:=⟨5003280,5260407,0x654848edcf1b27b9,[⟨13,3,0,14175625,38399399,912703659⟩,⟨21,4,1,10176110,53177807,87296341⟩]⟩
theorem vv7:v7.valid:=by decide +kernel
def v8:Interval:=⟨5260408,5522034,0x60bfe74882a9ef72,[⟨12,3,0,15098702,35445599,902212797⟩,⟨25,5,1,8344820,64469753,97787203⟩]⟩
theorem vv8:v8.valid:=by decide +kernel
def v9:Interval:=⟨5522035,5793579,0x618f01898bc001a8,[⟨12,3,0,15098702,35445599,902292018⟩,⟨26,5,1,8015135,66880463,97707982⟩]⟩
theorem vv9:v9.valid:=by decide +kernel
def v10:Interval:=⟨5793580,6077315,0x5f305587025501b6,[⟨12,3,0,14959542,35445599,903450127⟩,⟨24,5,1,8749706,60405391,96549873⟩]⟩
theorem zqO:v10.valid:=by decide +kernel
def v11:Interval:=⟨6077316,6372152,0x5f32735c2e57a591,[⟨12,3,0,14822923,35445599,904302765⟩,⟨25,5,1,8387948,62769517,95697235⟩]⟩
theorem zqP:v11.valid:=by decide +kernel
def v12:Interval:=⟨6372153,6665630,0x5da0feefd30e8b3d,[⟨12,3,0,14688777,35445599,905039859⟩,⟨24,5,1,8749706,59228761,94960141⟩]⟩
theorem zqQ:v12.valid:=by decide +kernel
def v13:Interval:=⟨6665631,6957376,0x5da65a9f9a68f0c7,[⟨12,3,0,14557037,35445599,905862495⟩,⟨25,5,1,8387948,61599069,94137505⟩]⟩
theorem zqR:v13.valid:=by decide +kernel
def v14:Interval:=⟨6957377,7247455,0x5ce51994894697bc,[⟨12,3,0,14427640,35445599,906623883⟩,⟨25,5,1,8387948,61018911,93376117⟩]⟩
theorem zqS:v14.valid:=by decide +kernel
def v15:Interval:=⟨7247456,7536127,0x5cf06c0cbaaaa2c3,[⟨12,3,0,14427640,35445599,907070893⟩,⟨25,5,1,8431523,60441567,92929107⟩]⟩
theorem zqT:v15.valid:=by decide +kernel
def v16:Interval:=⟨7536128,7822617,0x5b6da45e9aefcb72,[⟨12,3,0,14300522,35445599,907784949⟩,⟨24,5,1,8797132,56914787,92215051⟩]⟩
theorem zqU:v16.valid:=by decide +kernel
def v17:Interval:=⟨7822618,8109545,0x57c91d8827189ab9,[⟨12,3,0,14175625,35445599,924031305⟩,⟨21,4,1,10573884,47479531,75968695⟩]⟩
theorem zqV:v17.valid:=by decide +kernel
def v18:Interval:=⟨8109546,8409087,0x56f7d2c839ae0070,[⟨12,3,0,14052891,35445599,927918288⟩,⟨21,4,1,10573884,46880447,72081712⟩]⟩
theorem zqW:v18.valid:=by decide +kernel
def v19:Interval:=⟨8409088,8714807,0x59767a6117b0d1ad,[⟨12,3,0,13932263,35445599,919063133⟩,⟨25,5,1,8475554,58084207,80936867⟩]⟩
theorem zqX:v19.valid:=by decide +kernel
def v20:Interval:=⟨8714808,9031928,0x4a7e9c380810ad17,[⟨10,3,0,16150367,29537999,926431657⟩,⟨26,5,1,8135669,60403765,73568343⟩]⟩
theorem zqY:v20.valid:=by decide +kernel
def v21:Interval:=⟨9031929,9351864,0x49341d515c57a7e6,[⟨10,3,0,15991248,29537999,927114887⟩,⟨25,5,1,8475554,56810093,72885113⟩]⟩
theorem zqZ:v21.valid:=by decide +kernel
def v22:Interval:=⟨9351865,9675136,0x48917cb25f4736c0,[⟨10,3,0,15835234,29537999,928124964⟩,⟨25,5,1,8520046,56163549,71875036⟩]⟩
theorem zs0:v22.valid:=by decide +kernel
def v23:Interval:=⟨9675137,10001803,0x576abc0af2cf4128,[⟨12,3,0,13469775,35445599,921897020⟩,⟨26,5,1,8176656,58464015,78102980⟩]⟩
theorem zs1:v23.valid:=by decide +kernel
def v24:Interval:=⟨10001804,10334283,0x56c2e00dabb58be4,[⟨12,3,0,13469775,35445599,921922867⟩,⟨25,5,1,8520046,54845255,78077133⟩]⟩
theorem zs2:v24.valid:=by decide +kernel
def v25:Interval:=⟨10334284,10669702,0x562319cb9168ed58,[⟨12,3,0,13358911,35445599,922898312⟩,⟨25,5,1,8565009,54174417,77101688⟩]⟩
theorem zs3:v25.valid:=by decide +kernel
def v26:Interval:=⟨10669703,11003590,0x428b8823c81cac7c,[⟨10,3,0,15384937,29537999,947204390⟩,⟨19,3,1,13142569,35783841,52795610⟩]⟩
theorem zs4:v26.valid:=by decide +kernel
def v27:Interval:=⟨11003591,11334931,0x455fe781d34571f8,[⟨10,3,0,15240476,29537999,940564888⟩,⟨25,5,1,8565009,52843959,59435112⟩]⟩
theorem zs5:v27.valid:=by decide +kernel
def v28:Interval:=⟨11334932,11681075,0x44c9ba25baf227b0,[⟨10,3,0,15098702,29537999,941387294⟩,⟨25,5,1,8610448,52151671,58612706⟩]⟩
theorem zs6:v28.valid:=by decide +kernel
def v29:Interval:=⟨11681076,12043158,0x433af258098e78cc,[⟨10,3,0,14959542,29537999,942340380⟩,⟨23,5,1,9463995,45519905,57659620⟩]⟩
theorem zs7:v29.valid:=by decide +kernel
def v30:Interval:=⟨12043159,12423032,0x4306d4bf0215e340,[⟨10,3,0,14688777,29537999,942893136⟩,⟨25,5,1,8610448,50667757,57106864⟩]⟩
theorem zs8:v30.valid:=by decide +kernel
def v31:Interval:=⟨12423033,12821431,0x427ac234ca730598,[⟨10,3,0,14557037,29537999,943660124⟩,⟨25,5,1,8656372,49870959,56339876⟩]⟩
theorem zs9:v31.valid:=by decide +kernel
def v32:Interval:=⟨12821432,13233672,0x4085a85aa04c33e1,[⟨10,3,0,14427640,29537999,944684519⟩,⟨22,5,1,9988173,40185077,55315481⟩]⟩
theorem zsa:v32.valid:=by decide +kernel
def v33:Interval:=⟨13233673,13629787,0x4073eadf3cbd0138,[⟨10,3,0,14300522,29537999,945048798⟩,⟨23,5,1,9519504,42346647,54951202⟩]⟩
theorem zsb:v33.valid:=by decide +kernel
def v34:Interval:=⟨13629788,14008965,0x40d99ba395172f40,[⟨10,3,0,14175625,29537999,945374124⟩,⟨25,5,1,8702789,47495891,54625876⟩]⟩
theorem zsc:v34.valid:=by decide +kernel
def v35:Interval:=⟨14008966,14429190,0x36c7633a499d6c44,[⟨9,3,0,15098702,26584199,962808634⟩,⟨22,4,1,10784664,37794041,37191366⟩]⟩
theorem zsd:v35.valid:=by decide +kernel
def v36:Interval:=⟨14429191,14876524,0x3ecb24a695e7800c,[⟨10,3,0,13813689,29537999,955624434⟩,⟨25,5,1,8749706,45760773,44375566⟩]⟩
theorem zse:v36.valid:=by decide +kernel
def v37:Interval:=⟨14876525,15374104,0x3d2c7f91a6881f68,[⟨10,3,0,13697116,29537999,956524391⟩,⟨22,5,1,10112640,35904213,43475609⟩]⟩
theorem zsf:v37.valid:=by decide +kernel
def v38:Interval:=⟨15374105,15872789,0x347a8abfd49320f1,[⟨9,3,0,14557037,26584199,963513855⟩,⟨20,5,1,11390068,28999243,36486145⟩]⟩
theorem zsg:v38.valid:=by decide +kernel
def v39:Interval:=⟨15872790,16400338,0x34077138df0460b0,[⟨9,3,0,14427640,26584199,963826737⟩,⟨20,5,1,11390068,27944145,36173263⟩]⟩
theorem zsh:v39.valid:=by decide +kernel
def v40:Interval:=⟨16400339,16914700,0x332a51cae555f48d,[⟨9,3,0,14175625,26584199,964682395⟩,⟨20,5,1,11470566,26915421,35317605⟩]⟩
theorem zsi:v40.valid:=by decide +kernel
def v41:Interval:=⟨16914701,17585844,0x260e8bd240a64c64,[⟨7,4,0,14300456,20676599,981865011⟩,⟨20,5,1,11470566,25573133,18134989⟩]⟩
theorem zsj:v41.valid:=by decide +kernel
def v42:Interval:=⟨17585845,20693413,1936575383,[⟨6,4,0,13932197,17722799,1⟩]⟩
theorem zsk:v42.valid:=by decide +kernel
theorem uA0E (W:ℕ) (ab:3*(wY-1)<=W) (hhi:W<=20693413):
  ∃ c:Interval,c.valid/\c.lower<=W/\W<=c.upper:=by
 norm_num[wY] at ab
 by_cases cut21:W<=9351864
 ·by_cases cut10:W<=6077315
  ·by_cases cut5:W<=4743847
   ·by_cases cut2:W<=3937966
    ·by_cases cut1:W<=3668709
     ·by_cases cut0:W<=3405042
      ·exact ⟨v0,vv0,by change 3145722<=W;omega,by change W<=3405042;omega⟩
      ·exact ⟨v1,vv1,by change 3405043<=W;omega,by change W<=3668709;omega⟩
     ·exact ⟨v2,vv2,by change 3668710<=W;omega,by change W<=3937966;omega⟩
    ·by_cases cut4:W<=4480376
     ·by_cases cut3:W<=4210762
      ·exact ⟨v3,vv3,by change 3937967<=W;omega,by change W<=4210762;omega⟩
      ·exact ⟨v4,vv4,by change 4210763<=W;omega,by change W<=4480376;omega⟩
     ·exact ⟨v5,vv5,by change 4480377<=W;omega,by change W<=4743847;omega⟩
   ·by_cases cut8:W<=5522034
    ·by_cases cut7:W<=5260407
     ·by_cases cut6:W<=5003279
      ·exact ⟨v6,vv6,by change 4743848<=W;omega,by change W<=5003279;omega⟩
      ·exact ⟨v7,vv7,by change 5003280<=W;omega,by change W<=5260407;omega⟩
     ·exact ⟨v8,vv8,by change 5260408<=W;omega,by change W<=5522034;omega⟩
    ·by_cases cut9:W<=5793579
     ·exact ⟨v9,vv9,by change 5522035<=W;omega,by change W<=5793579;omega⟩
     ·exact ⟨v10,zqO,by change 5793580<=W;omega,by change W<=6077315;omega⟩
  ·by_cases cut16:W<=7822617
   ·by_cases cut13:W<=6957376
    ·by_cases cut12:W<=6665630
     ·by_cases cut11:W<=6372152
      ·exact ⟨v11,zqP,by change 6077316<=W;omega,by change W<=6372152;omega⟩
      ·exact ⟨v12,zqQ,by change 6372153<=W;omega,by change W<=6665630;omega⟩
     ·exact ⟨v13,zqR,by change 6665631<=W;omega,by change W<=6957376;omega⟩
    ·by_cases cut15:W<=7536127
     ·by_cases cut14:W<=7247455
      ·exact ⟨v14,zqS,by change 6957377<=W;omega,by change W<=7247455;omega⟩
      ·exact ⟨v15,zqT,by change 7247456<=W;omega,by change W<=7536127;omega⟩
     ·exact ⟨v16,zqU,by change 7536128<=W;omega,by change W<=7822617;omega⟩
   ·by_cases cut19:W<=8714807
    ·by_cases cut18:W<=8409087
     ·by_cases cut17:W<=8109545
      ·exact ⟨v17,zqV,by change 7822618<=W;omega,by change W<=8109545;omega⟩
      ·exact ⟨v18,zqW,by change 8109546<=W;omega,by change W<=8409087;omega⟩
     ·exact ⟨v19,zqX,by change 8409088<=W;omega,by change W<=8714807;omega⟩
    ·by_cases cut20:W<=9031928
     ·exact ⟨v20,zqY,by change 8714808<=W;omega,by change W<=9031928;omega⟩
     ·exact ⟨v21,zqZ,by change 9031929<=W;omega,by change W<=9351864;omega⟩
 ·by_cases cut32:W<=13233672
  ·by_cases cut27:W<=11334931
   ·by_cases cut24:W<=10334283
    ·by_cases cut23:W<=10001803
     ·by_cases cut22:W<=9675136
      ·exact ⟨v22,zs0,by change 9351865<=W;omega,by change W<=9675136;omega⟩
      ·exact ⟨v23,zs1,by change 9675137<=W;omega,by change W<=10001803;omega⟩
     ·exact ⟨v24,zs2,by change 10001804<=W;omega,by change W<=10334283;omega⟩
    ·by_cases cut26:W<=11003590
     ·by_cases cut25:W<=10669702
      ·exact ⟨v25,zs3,by change 10334284<=W;omega,by change W<=10669702;omega⟩
      ·exact ⟨v26,zs4,by change 10669703<=W;omega,by change W<=11003590;omega⟩
     ·exact ⟨v27,zs5,by change 11003591<=W;omega,by change W<=11334931;omega⟩
   ·by_cases cut30:W<=12423032
    ·by_cases cut29:W<=12043158
     ·by_cases cut28:W<=11681075
      ·exact ⟨v28,zs6,by change 11334932<=W;omega,by change W<=11681075;omega⟩
      ·exact ⟨v29,zs7,by change 11681076<=W;omega,by change W<=12043158;omega⟩
     ·exact ⟨v30,zs8,by change 12043159<=W;omega,by change W<=12423032;omega⟩
    ·by_cases cut31:W<=12821431
     ·exact ⟨v31,zs9,by change 12423033<=W;omega,by change W<=12821431;omega⟩
     ·exact ⟨v32,zsa,by change 12821432<=W;omega,by change W<=13233672;omega⟩
  ·by_cases cut37:W<=15374104
   ·by_cases cut35:W<=14429190
    ·by_cases cut34:W<=14008965
     ·by_cases cut33:W<=13629787
      ·exact ⟨v33,zsb,by change 13233673<=W;omega,by change W<=13629787;omega⟩
      ·exact ⟨v34,zsc,by change 13629788<=W;omega,by change W<=14008965;omega⟩
     ·exact ⟨v35,zsd,by change 14008966<=W;omega,by change W<=14429190;omega⟩
    ·by_cases cut36:W<=14876524
     ·exact ⟨v36,zse,by change 14429191<=W;omega,by change W<=14876524;omega⟩
     ·exact ⟨v37,zsf,by change 14876525<=W;omega,by change W<=15374104;omega⟩
   ·by_cases cut40:W<=16914700
    ·by_cases cut39:W<=16400338
     ·by_cases cut38:W<=15872789
      ·exact ⟨v38,zsg,by change 15374105<=W;omega,by change W<=15872789;omega⟩
      ·exact ⟨v39,zsh,by change 15872790<=W;omega,by change W<=16400338;omega⟩
     ·exact ⟨v40,zsi,by change 16400339<=W;omega,by change W<=16914700;omega⟩
    ·by_cases cut41:W<=17585844
     ·exact ⟨v41,zsj,by change 16914701<=W;omega,by change W<=17585844;omega⟩
     ·exact ⟨v42,zsk,by change 17585845<=W;omega,by change W<=20693413;omega⟩
open unw ueS uck ucK
open ukq (localWeight)
open ucz uf8 urK
private theorem a7 (W s:ℕ):
  JXN wY W s<=udw wY W s*(W/(wY-1)):=by
 unfold JXN
 rw[←YNe _ _ _ (by decide)]
 calc
  (∑ e:Jsx wY W s,grade e.1)<= ∑ _e:Jsx wY W s,W/(wY-1):=
  Finset.sum_le_sum fun e _=> u7P _ _ _ (by decide) e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,u3u _ _ _ (by decide),Nat.cast_id]
private theorem local_cost (m s:ℕ):JQS m s<=Jcl m s*(s+2*m):=by
 rw[←wlQ]
 calc
  (∑ e:Jsr m s,localWeight e.1)<= ∑ _e:Jsr m s,(s+2*m):=
  Finset.sum_le_sum fun e _=> YNa _ _ e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,u3v,Nat.cast_id]
private theorem a8 {E:Type*} [Fintype E] (μ k:E->ℕ)
  (W WF s T H:ℕ)
  (cG:1*(W/(wY-1))<=T+1) (cF:1*((W-WF)/(wY-1))<=T-H+1)
  (c₀: ∀ i,1*(s+2*μ i)<=T+1) (c₁: ∀ i,1*(s-3+2*(μ i-k i))<=T-H+1)
  (budget:(∑ i,(JXx (μ i) s 1 T-JXx (μ i-k i) (s-3) 1 (T-H))) <
   JXB wY W s 1 T-JXB wY (W-WF) (s-3) 1 (T-H)):
  (∑ i,Fintype.card (YMB (μ i) s 1 T))+Fintype.card (YMX wY (W-WF) (s-3) 1 (T-H)) <
  Fintype.card (YMX wY W s 1 T)+(∑ i,Fintype.card (YMB (μ i-k i) (s-3) 1 (T-H))):=by
 have dim₀ (i:E):=u7k (μ i) s 1 T (c₀ i)
 have dim₁ (i:E):=u7k (μ i-k i) (s-3) 1 (T-H) (c₁ i)
 simp_rw[←dim₀,←dim₁] at budget
 rw[Finset.sum_sub_distrib,←u25 _ _ _ _ _ (by decide) cG,
  ←u25 _ _ _ _ _ (by decide) cF] at budget
 apply Int.ofNat_lt.mp
 push_cast
 omega
private theorem fee60 (t:Ticket) (k H:ℕ) (ht:H<=t.height) (hh:H<=198):
 JXx (t.mu k) t.s 1 t.height-JXx (t.mu k-k) (t.s-3) 1 (t.height-H)<=
 (t.orderCost k:ℤ)+((Jcl t.m t.s:ℤ)+Jcl t.m (t.s-3)*((198+(t.s-3)+2*t.m:ℕ):ℤ)):=by
 let μ:=t.mu k
 let a:=Jcl (μ-k) (t.s-3)
 have μmax:μ<=t.m:=Nat.sub_le _ _
 have rle:a<=Jcl μ t.s:=
  (u04 _ (Nat.sub_le _ _)).trans (Jor _ (Nat.sub_le _ _))
 have le:Jcl μ t.s<=Jcl t.m t.s:=u04 _ μmax
 have amax:a<=Jcl t.m (t.s-3):=
  u04 _ ((Nat.sub_le μ k).trans μmax)
 have pow:JQS (μ-k) (t.s-3)+a*H<=Jcl t.m (t.s-3)*(198+(t.s-3)+2*t.m):=by
  have h₁:t.s-3+2*(μ-k)+H<=198+(t.s-3)+2*t.m:=by omega
  have h₂:=Nat.mul_le_mul amax h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right (local_cost _ _) _).trans h₂
 have q:(t.orderCost k:ℤ)=(t.height:ℤ)*((Jcl μ t.s:ℤ)-a):=by
  rw[Ticket.orderCost,←J_0,←J_0,Nat.cast_mul,Nat.cast_sub rle]
 have lc:(JQS (μ-k) (t.s-3):ℤ)+a*H<=
  (Jcl t.m (t.s-3):ℤ)*((198+(t.s-3)+2*t.m:ℕ):ℤ):=by exact_mod_cast pow
 have nn:(0:ℤ)<=JQS μ t.s:=Int.natCast_nonneg _
 have na:(0:ℤ)<=a:=by positivity
 have rat:(Jcl μ t.s:ℤ)<=Jcl t.m t.s:=by exact_mod_cast le
 change JXx μ t.s 1 t.height-JXx (μ-k) (t.s-3) 1 (t.height-H)<=_
 unfold JXx
 rw[q,Nat.cast_sub ht]
 simp only[Nat.cast_one,one_mul]
 dsimp only[a] at lc na ⊢
 nlinarith only[lc,nn,na,rat]
private theorem a9 {ι:Type*} [Fintype ι] (t:Ticket) {lower W H:ℕ} (k:ι->ℕ)
 (ab:lower<=W) (hN:Fintype.card ι=N) (ht:H<=t.height) (hh:H<=198)
 (h:(↑(∑ i,t.orderCost (k i)):ℤ)<t.base lower):
 (∑ i,(JXx (t.mu (k i)) t.s 1 t.height -
  JXx (t.mu (k i)-k i) (t.s-3) 1 (t.height-H))) <
 JXB wY t.weight t.s 1 t.height-JXB wY (t.weight-W) (t.s-3) 1 (t.height-H):=by
 have lc:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset ι))=>
  fee60 t (k i) H ht hh)
 simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,hN,nsmul_eq_mul] at lc
 apply lt_of_le_of_lt lc
 have v:udw wY (t.weight-W) (t.s-3)<=udw wY (t.weight-lower) (t.s-3):=
  u9M.uACd wY (t.s-3) (by decide) (Nat.sub_le_sub_left ab _)
 have cm:(0:ℤ)<=JXN wY (t.weight-W) (t.s-3):=by positivity
 have cf:((udw wY (t.weight-W) (t.s-3):ℤ)*((t.height-H:ℕ)+1)<=
  (udw wY (t.weight-lower) (t.s-3):ℤ)*(t.height+1)):=by
  exact_mod_cast Nat.mul_le_mul v (Nat.add_le_add_right (Nat.sub_le t.height H) 1)
 have gm:(JXN wY t.weight t.s:ℤ)<=(udw wY t.weight t.s:ℤ)*↑(t.weight/(wY-1)):=by
  exact_mod_cast a7 _ _
 unfold Ticket.base at h
 rw[←JXW,←JXW,←J_0,←J_0,Nat.cast_sum] at h
 unfold JXB
 simp only[Nat.cast_one,one_mul]
 nlinarith only[h,cm,cf,gm]
end
section
open ucK uck ucz uf8 urK
open ubx (linePow ugF udz)
open uiw
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Jas (Polynomial Fld)
theorem uAso (u₀ u₁:Idx->Fld) {W:ℕ}
 (f:Jsx wY W 3->Polynomial Fld)
 (F:Jf9 (Polynomial Fld)) (hF:F = ∑ e,cC (f e)*ucS e.1)
 (aj:Irreducible F) (hD:F.natDegree=3)
 (hW:wdeg wY F=W) (hZ:wYZ 1 F<=195)
 (k:Idx->ℕ)
 (hk: ∀ i:Idx,let L:= ∑ e,JQF (f e)*udF (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ 1 i) e.1
  JsG L (k i)/\∃ p q,p+q=k i/\JQK L p q≠0)
 (c:Interval) (t:Ticket) (ht:t.valid c.upper=true)
 (am:c.lower<=W) (al:W<=c.upper) (ab:3*(wY-1)<=W)
 (hs:(↑(∑ i,t.orderCost (k i)):ℤ)<t.base c.lower)
:
 ∃ R:Tri,R≠0/\R.natDegree<=t.degree c.upper/\
  (∀ j a,((R.coeff j).coeff a).natDegree<=t.resultantHeight)/\
  ∀(z:Fld) (P:Fld[X]) (S:Finset Idx),P.natDegree<=wY->A<=S.card →
   (∀ i∈S,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
   Jsy (ubu F z) P=0 →
   triEval (upb.polar F) z P≠0->triEval R z P=0:=by
 classical
 unfold Ticket.valid at ht
 obtain ⟨_,hdeg,cap,load,_⟩:=of_decide_eq_true ht
 let H:=mixed 1 F
 let μ (i:Idx):=t.mu (k i)
 let axis:=BinaryIRSProfile.domain
 let y:=linePow u₀ u₁ 1
 have seed:H<=198:=by have h:=kGX 1 F;dsimp[H];omega
 have ht:H<=t.height:=seed.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans cap)))
 have μle i:μ i<=t.m:=Nat.sub_le _ _
 have cG:1*(t.weight/(wY-1))<=t.height+1:=by omega
 have cF:1*((t.weight-W)/(wY-1))<=t.height-H+1:=by
  simp only[one_mul]
  exact (Nat.div_le_div_right (Nat.sub_le t.weight W)).trans (by omega)
 have c₀ i:1*(t.s+2*μ i)<=t.height+1:=by have:=μle i;omega
 have c₁ i:1*(t.s-3+2*(μ i-k i))<=t.height-H+1:=by have:=μle i;omega
 have dim:=a8 μ k t.weight W t.s t.height H cG cF c₀ c₁
  (a9 t k am BinaryIRSProfile.card_index ht seed hs)
 have inv:JfU F=0:=by
  rw[hF]
  suffices ∀s:Finset (Jsx wY W 3),JfU (∑e∈s,cC (f e)*ucS e.1)=0 from this _
  intro s
  induction s using Finset.induction_on with
  | empty=> ext n j i;simp[uhv,coeff_dXBi]
  | insert a s ha ih=>rw[Finset.sum_insert ha,u37,ih,urS,
     JZZ,wly,zero_mul,mul_zero,add_zero,add_zero]
 obtain ⟨u,v,_,_,proper,primary,_,gS,gW,gT⟩:=uACr.interpolate
  (β:=Fin 0) (ε:=Fin 0) (by decide:0< wY) hdeg ht μ k axis y
  (ugF u₀ u₁ 1) f F hF le_rfl aj (by omega) inv
  (uzn.u7W aj (by omega)) (fun i=> (hk i).1) (fun i=> (hk i).2)
  0 (fun z _=> funext fun j=> Fin.elim0 j)
  (by simpa only [hW,hD,Fintype.card_fin,add_zero] using dim)
 let G:=source 1 t.height u
 let R:=resultant F G 3 t.s
 rw[hD] at proper
 have weight:=uu4 F G wY W t.weight 3 t.s hW.le gW ab
 have degree:R.natDegree<=t.degree c.upper:=by
  apply (kda R wY (by decide)).trans
  apply Nat.div_le_div_right
  exact weight.trans (Nat.add_le_add_left (Nat.mul_le_mul_left t.s (Nat.sub_le_sub_right al _)) _)
 have ao:∀ j a,((R.coeff j).coeff a).natDegree<=t.resultantHeight:=by
  have rightCap:∀ j a b,(((G.coeff j).coeff a).coeff b).natDegree<=t.height:=by
   change mixed 1 G<=t.height at gT
   rw[ujW] at gT
   intro j a b
   by_cases zero:((G.coeff j).coeff a).coeff b=0
   ·simp[zero]
   exact (Nat.le_add_right _ _).trans (gT j a b zero)
  exact kd7 F G 3 t.s 198 t.height
   (fun j a b=> (unG hZ j a b).trans (by decide)) rightCap
 refine ⟨R,proper,degree,ao,?_⟩
 intro z P S deg many hit van nonzero
 have hv:(upb.polar (ubu F z)).eval P ≠ 0:=by
  rw [upb.special]
  exact nonzero
 have ak:(ubu F z).natDegree<=3:=
  (natDegree_map_le).trans hD.le
 have gap:(∑ i,if i∈S then 4*k i-3 else 0)<=2*W-3*(wY-1):=by
  refine upb.hit_bound BinaryIRSProfile.domain (fun i=> (linePow u₀ u₁ 1 i).eval z)
   S deg (fun i hi=> by simpa [udz] using hit i hi)
   (fun e=> (f e).eval z) (ubu F z) ?_ ak
   (uzR wY W F hW.le z) ab hv k
   (fun i=>u1H (BinaryIRSProfile.domain i) (linePow u₀ u₁ 1 i) f z (hk i).1)
  rw [hF,usp]
 have ai: t.weight<∑ i∈S,2*μ i:=by
  have pt (i:Idx): (if i∈S then t.demand else 0)<=
    (if i∈S then 2*μ i else 0)+t.tilt*(if i∈S then 4*k i-3 else 0):=by
   by_cases hi:i∈S
   ·simp only [if_pos hi]
    have q:=Nat.mul_le_mul_left t.tilt (show 4*min (k i) t.m-3<=4*k i-3 by omega)
    unfold μ Ticket.mu Ticket.demand
    omega
   ·simp[hi]
  have pts:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pt i)
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter,←Finset.sum_filter] at pts
  have fs:(Finset.univ:Finset Idx).filter (·∈S)=S:=by ext i;simp
  rw[fs,Finset.sum_const,smul_eq_mul,mul_comm] at pts
  have aa:=Nat.mul_le_mul_left t.demand many
  have bb:=Nat.mul_le_mul_left t.tilt (gap.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 al) (3*(wY-1))))
  clear * - pts aa bb load
  omega
 have vanG:Jsy (ubu G z) P=0:=by
  by_contra no
  have ords (i:Idx) (hi:i∈S):(Polynomial.X-C (axis i))^(2*μ i)∣Jsy (ubu G z) P:=by
   apply fitted (axis i) (y i) z P f (decode (width 1 t.height) u) _ _ (primary i) (hF ▸ van)
   simpa only [y,axis,udz,pow_one] using hit i hi
  have le:=uxL axis S _ no _ ords
  have cap:=uy6 wY t.weight (by decide) (ubu G z) P deg (uzR _ _ _ gW z)
  exact (not_lt_of_ge (le.trans cap)) ai
 exact uxP F G 3 t.s hD.le gS (by omega) z P van vanG
theorem cubic
  (u₀ u₁:Idx->Fld) (F:Jf9 (Polynomial Fld))
  (ab:Irreducible F) (hD:JfU F=0)
  (hdeg:F.natDegree=3) (hW:wdeg wY F<=20693413) (hZ:wYZ 1 F<=195)
  (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY/\A<=(Az z).card/\ut3 u₀ u₁ (Az z))
  (ak: ∀ z∈S,∀ i,i∈Az z ↔
   (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (hvan: ∀ z∈S,Jsy (ubu F z) (P z)=0):
  S.card<=50_000_100_000_000_000:=by
 let W:=wdeg wY F
 let f3:=F.coeff 3
 have aw:f3≠0:=by
  have h1:f3=F.leadingCoeff:=by
   dsimp only[f3]
   rw[← hdeg,Polynomial.coeff_natDegree]
  rw[h1]
  exact Polynomial.leadingCoeff_ne_zero.mpr ab.ne_zero
 have:CharP (Polynomial Fld) 2:=Polynomial.charP
 have:CharP (Polynomial (Polynomial Fld)) 2:=Polynomial.charP
 have hweight:=uxR (W:=W) (le_refl (wdeg wY F)) 3 aw
 have ai:3*(wY-1)<=W:=by omega
 classical
 let zeros:=S.filter fun z=>triEval (upb.polar F) z (P z)=0
 let clean:=S.filter fun z=>triEval (upb.polar F) z (P z)≠0
 have liftMatch: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i:=
  fun z hz i hi=> (ak z hz i).mp hi
 have pNonzero:upb.polar F ≠ 0:=
  upb.polar_ne F ab hdeg ab.prime
 have free:(zeros.card:ℚ)<=0xe8d4a51000:=by
  refine (un4 u₀ u₁ 1 le_rfl (upb.polar F) 38 390 pNonzero
    (upb.y_bound (B:=19) F hW (by decide)) (upb.seed_bound F hZ)
    zeros P Az (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).1) (fun z hz=>(Finset.mem_filter.mp hz).2)
    (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.1)
    (fun z hz i hi=> by simpa only [pow_one] using liftMatch z (Finset.mem_filter.mp hz).1 i hi)
    (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.2)).trans ?_
  unfold uhQ
  norm_num[N,wY,A]
 have am:(clean.card:ℚ)<=quotCap:=by
   obtain ⟨f,hF,_⟩:=(upr (wY:=wY) (W:=W) (s:=3) (by decide) F).mp
    ⟨hD,hdeg.le,le_rfl⟩
   let L (i:Idx):= ∑ e,JQF (f e)*udF (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ 1 i) e.1
   let k (i:Idx):=exactTwOrd (L i)
   have hL (i:Idx):L i≠0:=u4m _ _ f (hF ▸ ab.ne_zero)
   have hk (i:Idx):JsG (L i) (k i)/\∃ p q,p+q=k i/\JQK (L i) p q≠0:=
    ⟨u5r (hL i),uyc (hL i)⟩
   obtain ⟨c,hc,aA,av⟩:=uA0E W ai hW
   obtain ⟨t,ht,hs⟩:=uAuh c hc k BinaryIRSProfile.card_index
   have ht':=List.all_eq_true.mp hc.1 t ht
   obtain ⟨R,ne,deg,high,van⟩:=uAso u₀ u₁ f F hF ab hdeg rfl (hZ.trans (by decide)) k hk c t ht'
    aA av ai hs
   unfold Ticket.valid at ht'
   have cap:=(of_decide_eq_true ht').2.2.2.2
   exact (un4 u₀ u₁ 1 le_rfl R (t.degree c.upper) t.resultantHeight ne deg high
    clean P Az (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).1)
    (fun z hz=> by
     obtain ⟨al,aq⟩:=Finset.mem_filter.mp hz
     exact van z (P z) (Az z) (hP z al).1 (hP z al).2.1 (liftMatch z al) (hvan z al) aq)
    (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.1)
    (fun z hz i hi=>by simpa only [pow_one] using liftMatch z (Finset.mem_filter.mp hz).1 i hi)
    (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.2)).trans cap
 have hsub:S ⊆ clean ∪ zeros:=by
  intro z hz
  by_cases test:triEval (upb.polar F) z (P z)=0 <;> simp[clean,zeros,hz,test]
 have hsplit:=(Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
 have hzn:zeros.card<=0xe8d4a51000:=by exact_mod_cast free
 have aj:clean.card<=quotCap:=by exact_mod_cast am
 unfold quotCap at aj
 omega
