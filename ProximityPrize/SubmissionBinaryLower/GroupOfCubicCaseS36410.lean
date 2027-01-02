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
open NQ ukp
open utP ucq u9M ukB
open ecK ukA udD
open ReedSolomon ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation (priority:=high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
lemma u7W{F:ContactPoly (Polynomial Fld)}
  (y:Irreducible F)(wc:1<=F.natDegree):
  Irreducible (adY F):=by
 classical
 let f:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have e:Function.Injective f:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have q:Function.Injective (adY (F:=Fld)):=
  Polynomial.map_injective _ (Polynomial.map_injective _ (Polynomial.map_injective _ e))
 have v:Prime F:=UniqueFactorizationMonoid.irreducible_iff_prime.mp y
 have t: ∀ R:ContactPoly (RatFunc Fld),
   ∃ (d:Polynomial Fld)(R':ContactPoly (Polynomial Fld)),d≠0/\cC (f d)*R=adY R':=by
  intro R
  let g:Finset (ℕ×ℕ×ℕ):=
   R.support.biUnion fun k=>(R.coeff k).support.biUnion fun j=>
    ((R.coeff k).coeff j).support.image fun i=>(k,j,i)
  have E: ∀ c:ℕ×ℕ×ℕ,∃ (n d:Polynomial Fld),d≠0 /\
    f d*(((R.coeff c.1).coeff c.2.1).coeff c.2.2)=f n:=fun c=>by
   obtain⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial Fld)) (((R.coeff c.1).coeff c.2.1).coeff c.2.2)
   exact⟨n,d,nonZeroDivisors.ne_zero d.2,by simpa [mul_comm] using hd⟩
  choose nC dC hdC_ne hndC using E
  let d:Polynomial Fld:= ∏ c∈g,dC c
  have D:d≠0:=Finset.prod_ne_zero_iff.mpr fun c _=>hdC_ne c
  have K: ∀ k j i,∃ p:Polynomial Fld,f d*(((R.coeff k).coeff j).coeff i)=f p:=by
   intro k j i
   by_cases x:((R.coeff k).coeff j).coeff i=0
   ·exact⟨0,by simp[x]⟩
   ·have J:(k,j,i)∈g:=by
     simp only[g,Finset.mem_biUnion,Finset.mem_image,Polynomial.mem_support_iff,Prod.mk.injEq]
     exact⟨k,fun h=>x (by simp[h]),j,fun h=>x (by simp[h]),i,x,rfl,rfl,rfl⟩
    refine⟨(∏ c∈g.erase (k,j,i),dC c)*nC (k,j,i), ?_⟩
    have C:d=(∏ c∈g.erase (k,j,i),dC c)*dC (k,j,i):=
     (Finset.mul_prod_erase g dC J).symm.trans (mul_comm _ _)
    rw[C,map_mul,map_mul,mul_assoc,hndC (k,j,i)]
  choose pC hpC using K
  let R':ContactPoly (Polynomial Fld):=
   ∑ k∈R.support,Polynomial.monomial k (∑ j∈(R.coeff k).support,
    Polynomial.monomial j (∑ i∈((R.coeff k).coeff j).support,Polynomial.monomial i (pC k j i)))
  refine⟨d,R',D, ?_⟩
  apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
  have hL:(((cC (f d)*R).coeff k).coeff j).coeff i=f d*(((R.coeff k).coeff j).coeff i):=by
   unfold cC;simp[Polynomial.coeff_C_mul]
  rw[hL,hpC k j i]
  have hR:(((adY R').coeff k).coeff j).coeff i=f (((R'.coeff k).coeff j).coeff i):=by
   dsimp only[f];simp[adY,aQ4]
  rw[hR];congr 1
  dsimp only[R'];rw[udi]
  by_cases hk:k∈R.support
  ·rw[Finset.sum_eq_single k]
   ·rw[Polynomial.coeff_monomial_same,udi]
    by_cases V:j∈(R.coeff k).support
    ·rw[Finset.sum_eq_single j]
     ·rw[Polynomial.coeff_monomial_same,udi]
      by_cases S:i∈((R.coeff k).coeff j).support
      ·rw[Finset.sum_eq_single i]
       ·rw[Polynomial.coeff_monomial_same]
       ·intro i' _ hne;simp[Polynomial.coeff_monomial,hne]
       ·intro h;exact absurd S h
      ·rw[Finset.sum_eq_zero]
       ·apply e;rw[<- hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp S),mul_zero]
       ·intro i' T;simp[Polynomial.coeff_monomial,show i'≠i from fun h=>S (h ▸ T)]
     ·intro j' _ hne;simp[Polynomial.coeff_monomial,hne]
     ·intro h;exact absurd V h
    ·rw[Finset.sum_eq_zero]
     ·rw[Polynomial.coeff_zero];apply e
      rw[<- hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp V),Polynomial.coeff_zero,mul_zero]
     ·intro j' W;simp[Polynomial.coeff_monomial,show j'≠j from fun h=>V (h ▸ W)]
   ·intro k' _ hne;simp[Polynomial.coeff_monomial,hne]
   ·intro h;exact absurd hk h
  ·rw[Finset.sum_eq_zero]
   ·rw[Polynomial.coeff_zero,Polynomial.coeff_zero];apply e
    rw[<- hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hk),Polynomial.coeff_zero,Polynomial.coeff_zero,mul_zero]
   ·intro k' wa;simp[Polynomial.coeff_monomial,show k'≠k from fun h=>hk (h ▸ wa)]
 refine⟨?_, ?_⟩
 ·intro hu
  have h0:=Polynomial.natDegree_eq_zero_of_isUnit hu
  have h1:(adY F).natDegree=F.natDegree:=
   Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ (Polynomial.map_injective _ e)) F
  omega
 ·intro a b Q
  obtain⟨da,A,hda,hA⟩:=t a
  obtain⟨db,B,hdb,hB⟩:=t b
  have s:adY (cC (da*db)*F)=adY (A*B):=by
   rw[map_mul,map_mul,<- hA,<- hB,show adY (cC (da*db))=cC (f da)*cC (f db) by
    dsimp only[f];unfold adY aQ4 cC;simp[map_mul,Polynomial.map_C]]
   rw[Q];ring
  have r:cC (da*db)*F=A*B:=q s
  have l: ∀ (H:Polynomial Fld)(N G:ContactPoly (Polynomial Fld))(M:ContactPoly (RatFunc Fld)),
    H≠0->cC (f H)*M=adY G->cC (da*db)*F=N*G->F∣N ->
    IsUnit M:=by
   intro H N G M wd wb I ⟨U,hU⟩
   rw[hU] at I
   have w:cC (da*db)=U*G:=mul_left_cancel₀ y.ne_zero (by
    calc
     F*cC (da*db)=cC (da*db)*F:=by ring
     _=F*U*G:=I
     _=F*(U*G):=by ring)
   have m:=congrArg adY w
   rw[map_mul,<- wb] at m
   have z:adY (cC (da*db))=cC (f (da*db)):=by
    dsimp only[f];unfold adY aQ4 cC;simp[Polynomial.map_C]
   rw[z] at m
   have L:IsUnit (cC (f (da*db)):ContactPoly (RatFunc Fld)):=by
    have hne:f (da*db)≠0:=fun h0=>mul_ne_zero hda hdb (e (h0.trans (map_zero f).symm))
    exact Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hne)))
   rcases L with ⟨u,hu⟩
   refine isUnit_iff_exists_inv.mpr ⟨adY U*cC (f H)*(u⁻¹:_), ?_⟩
   calc
    M*(adY U*cC (f H)*(u⁻¹:_))
     = (adY U*(cC (f H)*M))*(u⁻¹:_):=by ring
    _=cC (f (da*db))*(u⁻¹:_):=by rw[<- m]
    _=(u:_)*(u⁻¹:_):=by rw[hu]
    _=1:=Units.mul_inv u
  have o:F∣A*B:=⟨cC (da*db),by rw[<- r];ring⟩
  rcases v.dvd_or_dvd o with O | P
  ·right;exact l db A B b hdb hB r O
  ·left;exact l da B A a hda hA (r.trans (by ring)) P
lemma lMK(F:ContactPoly (Polynomial Fld))(z:Fld):
  ubu (contactDeriv F) z=contactDeriv (ubu F z):=by
 apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
 have a: ∀ (Q:ContactPoly (Polynomial Fld)) b f e,
   (((ubu Q z).coeff b).coeff f).coeff e=((((Q.coeff b).coeff f).coeff e).eval z):=by
  intro Q b f e
  unfold ubu
  simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom]
 rw[a,uhv,uhv,Polynomial.coeff_add,Polynomial.coeff_add,
  Polynomial.coeff_add,Polynomial.coeff_add,coeff_dXBi,coeff_dXBi,
  Polynomial.coeff_derivative,Polynomial.coeff_derivative,Polynomial.eval_add]
 have g:((((F.coeff k).coeff j).coeff (i+1))*(((i:ℕ):Polynomial Fld)+1)).eval z =
   (((ubu F z).coeff k).coeff j).coeff (i+1)*((i:Fld)+1):=by
  rw[Polynomial.eval_mul,a]
  simp only[Polynomial.eval_add,Polynomial.eval_natCast,Polynomial.eval_one]
 refine congrArg₂ (· + ·) g ?_
 cases k with
 | zero=>simp only[↓reduceIte,Polynomial.coeff_zero,Polynomial.eval_zero]
 | succ b=>
   simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.succ_sub_one,Polynomial.coeff_derivative]
   have c:((j:ℕ):Polynomial (Polynomial Fld))+1=Polynomial.C (((j:ℕ):Polynomial Fld)+1):=by
    simp only[map_add,map_natCast,map_one]
   have d:((j:ℕ):Polynomial Fld)+1=Polynomial.C ((j:Fld)+1):=by
    simp only[map_add,map_natCast,map_one]
   rw[c,d,Polynomial.coeff_mul_C,Polynomial.coeff_mul_C,Polynomial.eval_mul,a]
   simp only[Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_natCast,Polynomial.eval_one]
lemma luP{F:ContactPoly (Polynomial Fld)}{D:ℕ}
  (b: ∀ k j i,(((F.coeff k).coeff j).coeff i).natDegree<=D)(k j i:ℕ):
  ((((contactDeriv F).coeff k).coeff j).coeff i).natDegree<=D:=by
 rw[uhv,Polynomial.coeff_add,Polynomial.coeff_add,coeff_dXBi,Polynomial.coeff_derivative]
 refine(Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
 ·exact Polynomial.natDegree_mul_le.trans (by
   have a:(((i:ℕ):Polynomial Fld)+1).natDegree=0:=by
    rw[show ((i:ℕ):Polynomial Fld)+1=Polynomial.C ((i:Fld)+1) by simp]
    exact Polynomial.natDegree_C _
   rw[a,add_zero];exact b k j (i+1))
 ·cases k with
  | zero=>simp
  | succ k'=>
    simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.succ_sub_one,Polynomial.coeff_derivative]
    rw[show ((j:ℕ):Polynomial (Polynomial Fld))+1=Polynomial.C (((j:ℕ):Polynomial Fld)+1) by simp,
     Polynomial.coeff_mul_C]
    exact Polynomial.natDegree_mul_le.trans (by
     have a:(((j:ℕ):Polynomial Fld)+1).natDegree=0:=by
      rw[show ((j:ℕ):Polynomial Fld)+1=Polynomial.C ((j:Fld)+1) by simp]
      exact Polynomial.natDegree_C _
     rw[a,add_zero];exact b k' (j+1) i)
lemma luQ(F G:ContactPoly (Polynomial Fld))(m n D:ℕ)
  (w: ∀ k j i,(((F.coeff k).coeff j).coeff i).natDegree<=D)
  (y: ∀ k j i,(((G.coeff k).coeff j).coeff i).natDegree<=D)(j i:ℕ):
  ((((Polynomial.resultant F G m n).coeff j).coeff i).natDegree)<=(m+n)*D:=by
 have g: ∀ (A B:BiPoly (Polynomial Fld))(h l:ℕ),
   (∀ c b,((A.coeff c).coeff b).natDegree<=h) ->
   (∀ c b,((B.coeff c).coeff b).natDegree<=l) ->
   ∀ c b,(((A*B).coeff c).coeff b).natDegree<=h+l:=by
  intro A B h l q v c b
  rw[Polynomial.coeff_mul,udi]
  refine(Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun x _=> ?_)
  dsimp only[Function.comp_apply]
  exact ur6 (q x.1) (v x.2) b
 have d: ∀ {ι:Type}(s:Finset ι)(f:ι->BiPoly (Polynomial Fld)),
   (∀ t∈s,∀ c b,(((f t).coeff c).coeff b).natDegree<=D) ->
   ∀ c b,((((∏ t∈s,f t).coeff c).coeff b).natDegree)<=s.card*D:=by
  classical
  intro ι s f o
  induction s using Finset.induction_on with
  | empty=>
    intro c b
    simp only[Finset.prod_empty,Polynomial.coeff_one,Finset.card_empty,zero_mul]
    split_ifs
    ·simp only[Polynomial.coeff_one];split_ifs
     ·exact Nat.le_of_eq Polynomial.natDegree_one
     ·exact Nat.le_of_eq Polynomial.natDegree_zero
    ·simp only[Polynomial.coeff_zero,Polynomial.natDegree_zero,le_refl]
  | insert a s ha ih=>
    intro c b
    rw[Finset.prod_insert ha,Finset.card_insert_of_notMem ha,Nat.add_one_mul]
    have C:=g (f a) (∏ t∈s,f t) D (s.card*D) (o a (Finset.mem_insert_self a s))
     (ih fun t z=>o t (Finset.mem_insert_of_mem z)) c b
    omega
 unfold Polynomial.resultant
 rw[Matrix.det_apply,udi,udi]
 refine(Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=> ?_)
 dsimp only[Function.comp_apply]
 have e: ∀ (u:ℤˣ)(p:BiPoly (Polynomial Fld)),
   (((u • p).coeff j).coeff i).natDegree<=((p.coeff j).coeff i).natDegree:=fun u p=>by
  rw[Units.smul_def]
  rcases Int.units_eq_one_or u with rfl | rfl
  ·simp only[Units.val_one,one_zsmul,le_refl]
  ·simp only[Units.val_neg,Units.val_one,neg_zsmul,one_zsmul,Polynomial.coeff_neg,Polynomial.natDegree_neg,le_refl]
 refine(e _ _).trans ?_
 refine(d Finset.univ (fun t=>Polynomial.sylvester F G m n (σ t) t) (fun t _ c b=> ?_) j i).trans
  (by simp only[Finset.card_univ,Fintype.card_fin,le_refl])
 simp only[Polynomial.sylvester,Matrix.of_apply]
 refine Fin.addCases (fun r=> ?_) (fun r=> ?_) t
 ·simp only[Fin.addCases_left];split_ifs
  ·exact y _ c b
  ·simp only[Polynomial.coeff_zero,Polynomial.natDegree_zero,Nat.zero_le]
 ·simp only[Fin.addCases_right];split_ifs
  ·exact w _ c b
  ·simp only[Polynomial.coeff_zero,Polynomial.natDegree_zero,Nat.zero_le]
end uzn
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.up5
open Polynomial ReedSolomon PolynomialDifferential
open ubl
open ubi ubw ukA BCHKSSubstitutionVanish
open leQ lK ukp NQ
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
local notation "Tri" => BiPoly (Polynomial Fld)
abbrev A:ℕ:=1476421
abbrev ut3:=ubx.ufs
def uhQ(q B H:ℕ):ℚ:=
 let a:ℚ:=((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)
 let b:ℚ:=1+(2*(wY:ℚ)-1)*(2*(B:ℚ)-1)+2*((B-(2*wY+1):ℕ):ℚ)
 (2*(B:ℚ)-1)*(H:ℚ)+a*((q:ℚ)*(B:ℚ)+(H:ℚ)*b) +
  (q:ℚ)*((N-wY-1:ℕ):ℚ)*(B:ℚ)
lemma djo(q B H:ℕ):
  ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY+1) <=
   max (H:ℚ) (uhQ q B H):=by
 rcases Nat.eq_zero_or_pos B with rfl | e
 ·rw[ordinaryUnifiedPowerFactorAtOrHeight_zero]
  exact le_max_left _ _
 ·rw[ordinaryUnifiedPowerFactorAtOrHeight_of_pos N wY q B H A (wY+1) e]
  rw[ordinaryUnifiedPowerFactorAt_succ_eq N wY q B H A (by norm_num[wY,A]) (by norm_num[N,A])]
  have c:ordinaryUnifiedPowerFactorRaw (((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) N wY q B H =
    uhQ q B H:=by
   unfold ordinaryUnifiedPowerFactorRaw uhQ ordinaryPsi
   have a:B-2*wY-1=B-(2*wY+1):=by omega
   have b:1<=2*B:=by omega
   have d:1<=2*wY:=by norm_num[wY]
   rw[a]
   push_cast
   rw[Nat.cast_sub b,Nat.cast_sub d]
   push_cast
   ring
  rw[c]
  exact le_max_right _ _
lemma un4
  (p s:Idx->Fld)(q:ℕ)(hq:1<=q)
  (R:Tri)(B H:ℕ)(hR:R≠0)(F:R.natDegree<=B)
  (hH: ∀ j a,((R.coeff j).coeff a).natDegree<=H)
  (x:Finset Fld)(P:Fld->Fld[X])(Az:Fld->Finset Idx)
  (hP: ∀ z∈x,(P z).natDegree<=wY)
  (w: ∀ z∈x,triEval R z (P z)=0)
  (D: ∀ z∈x,A<=(Az z).card)
  (e: ∀ z∈x,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=p i+z^q*s i)
  (J: ∀ z∈x,ut3 p s (Az z)):
  (x.card:ℚ)<=max (H:ℚ) (uhQ q B H):=by
 let d:Fin BinaryIRSProfile.domainSize ↪ Fld:=BinaryIRSProfile.domain
 let r:Fin BinaryIRSProfile.domainSize->Fld:=p
 let u:Fin BinaryIRSProfile.domainSize->Fld:=s
 let c:Fin (q+1)->Fin BinaryIRSProfile.domainSize->Fld:=
  fun t=>if t.val=0 then r else if t.val=q then u else 0
 have o: ∀ z:Fld,powerBatchedWord (ℓ:=q) c z=fun i=>r i+z^q*u i:=by
  intro z
  funext i
  unfold powerBatchedWord
  rw[Fin.sum_univ_succ]
  simp only[c,Fin.val_zero, ↓reduceIte,pow_zero,one_mul,Fin.val_succ,Nat.succ_ne_zero]
  congr 1
  let last:Fin q:=⟨q-1,by omega⟩
  rw[Finset.sum_eq_single last]
  ·have O:last.val+1=q:=by dsimp[last];omega
   simp[O]
  ·intro b _ hb
   have W:b.val+1≠q:=by
    intro h;apply hb;exact Fin.ext (by dsimp[last];omega)
   simp[W]
  ·intro h;exact absurd (Finset.mem_univ last) h
 have I:ulR R≠0:=fmz hR
 have K:(ulR R).degreeOf (some 0)<=B:=
  (fpM R).trans F
 have T:MvPolynomial.CoeffNatDegreeLE (ulR R) H:=
  fnQ R hH
 obtain⟨ex,hexcard,hgood⟩:=ReedSolomon.exists_baseExceptional_ordinaryPowerEquation
  (n:=BinaryIRSProfile.domainSize) (ℓ:=q) d c
  (ulR R) wY H B (wY+1) A
  I (by norm_num[wY]) (by norm_num[wY]) (by norm_num[wY,A]) T K
 have M:x⊆ex:=by
  intro z G
  by_contra Q
  have C:(P z).degree<(wY+1:ℕ):=by
   by_cases S:P z=0
   ·simp[S]
   ·exact(Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm=>
     Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP z G) (by omega))
  have E:differentialSpecialization (challengeSpecialization (ulR R) z) (P z)=0:=by
   rw[fo5]
   exact w z G
  have v:A<=(polynomialAgreementSet d
    (powerBatchedWord (ℓ:=q) c z) (P z)).card:=by
   refine(D z G).trans (Finset.card_le_card ?_)
   intro i U
   exact(ReedSolomon.mem_polynomialAgreementSet d
    (powerBatchedWord (ℓ:=q) c z) (P z) i).mpr (by rw[o];exact e z G i U)
  obtain⟨Pvec,hPvec_deg,_,hPvec_ag⟩:=hgood z Q (P z) C E v
  apply J z G
  refine⟨Pvec 0,Pvec ⟨q,by omega⟩, ?_, ?_, ?_⟩
  ·exact uzz.u4u (hPvec_deg 0) le_rfl
  ·exact uzz.u4u (hPvec_deg ⟨q,by omega⟩) le_rfl
  ·intro i U
   have y:(i:Fin BinaryIRSProfile.domainSize)∈polynomialAgreementSet d
     (powerBatchedWord (ℓ:=q) c z) (P z):=
    (ReedSolomon.mem_polynomialAgreementSet d
     (powerBatchedWord (ℓ:=q) c z) (P z) i).mpr (by rw[o];exact e z G i U)
   have g: ∀ h,d.trans ⟨RingHom.id Fld,h⟩=d:=fun _=>by ext j;rfl
   have l:(fun t j=>(RingHom.id Fld) (c t j))=c:=rfl
   rw[g,l] at hPvec_ag
   rw[hPvec_ag] at y
   have k:=(ReedSolomon.mem_commonCurveAgreementSet d c Pvec i).mp y
   have S:=k 0
   have L:=k ⟨q,by omega⟩
   simp only[c,Fin.val_zero, ↓reduceIte,show q≠0 by omega] at S L
   exact⟨S,L⟩
 have V:(x.card:ℚ)<=(ex.card:ℚ):=by exact_mod_cast Finset.card_le_card M
 have f:(ex.card:ℚ)<=ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY+1):=by
  simpa only[show BinaryIRSProfile.domainSize=N from rfl] using hexcard
 exact V.trans (f.trans (djo q B H))
abbrev bPS:ℕ:=49_999_000_000_000_000
structure aBW where
 m:ℕ
 s:ℕ
 ag3:ℕ
 height:ℕ
 weight:ℕ
 akf:ℕ
def aBW.azl(t:aBW):ℕ:=2*t.m-t.ag3%2
def aBW.mu(t:aBW)(k:ℕ):ℕ:=
 t.m-(t.ag3%2+t.ag3*(4*min k t.m-3))/2
def aBW.degree(t:aBW)(a:ℕ):ℕ:=
 (3*t.weight+t.s*(a-3*(wY-1)))/wY
def aBW.brA(t:aBW):ℕ:=3*t.height+t.s*198
def aBW.a2e(t:aBW)(k:ℕ):ℕ:=
 t.height*(fmR (t.mu k) t.s-fmR (t.mu k-k) (t.s-3))
def aBW.base(t:aBW)(a:ℕ):ℤ:=
 (fmE wY t.weight t.s:ℤ)*(t.height+1-(t.weight/(wY-1):ℕ)) -
 (fmE wY (t.weight-a) (t.s-3):ℤ)*(t.height+1) -
 N*((fmR t.m t.s:ℤ)+fmR t.m (t.s-3)*((198+(t.s-3)+2*t.m:ℕ):ℤ))
def aBW.valid(a:ℕ)(t:aBW):Bool:=
 decide (0<t.m/\3<=t.s/\198+t.s+2*t.m+t.weight/(wY-1)<=t.height/\
  t.weight+t.ag3*(2*a-3*(wY-1))<t.azl*A /\
  max (t.brA:ℚ) (uhQ 1 (t.degree a) t.brA)<=bPS)
structure Interval where
 lower:ℕ
 upper:ℕ
 bdw:ℤ
 tickets:List aBW
def Interval.cxm(c:Interval):ℕ:=
 c.tickets.foldr (fun t n=>max t.m n) 0
def Interval.a2e(c:Interval)(k:ℕ):ℤ:=
 (c.tickets.map (fun t=>(t.akf:ℤ)*t.a2e k)).sum
def Interval.base(c:Interval):ℤ:=
 (c.tickets.map (fun t=>(t.akf:ℤ)*t.base c.lower)).sum
def Interval.valid(c:Interval):Prop:=
 c.tickets.all (aBW.valid c.upper)=true /\
 (List.range (c.cxm+1)).all (fun k=>decide (c.a2e k<=c.bdw))=true /\
 (N:ℤ)*c.bdw<c.base
instance (c:Interval):Decidable c.valid:=by
 unfold Interval.valid
 infer_instance
lemma iGs{c:Interval}{t:aBW}(a:t∈c.tickets):t.m<=c.cxm:=by
 unfold Interval.cxm
 revert a
 induction c.tickets with
 | nil=>simp
 | cons t' ts ih=>
  simp only[List.mem_cons,List.foldr_cons]
  rintro(rfl | hh)
  ·exact le_max_left _ _
  ·exact(ih hh).trans (le_max_right _ _)
lemma lpS(c:Interval)(k:ℕ):
  c.a2e (min k c.cxm)=c.a2e k:=by
 unfold Interval.a2e
 congr 1
 apply List.map_congr_left
 intro t b
 have a:=iGs b
 have d:t.mu (min k c.cxm)=t.mu k:=by
  unfold aBW.mu
  rw[min_assoc,Nat.min_eq_right a]
 have e:t.mu k<=t.m:=Nat.sub_le _ _
 simp only[aBW.a2e,d,show t.mu k-min k c.cxm=t.mu k-k by omega]
lemma mJp{ι:Type*} [Fintype ι](a:List aBW)(k:ι->ℕ):
  (∑ i,(a.map (fun t=>(t.akf:ℤ)*t.a2e (k i))).sum) =
  (a.map (fun t=>(t.akf:ℤ) * ↑(∑ i,t.a2e (k i)))).sum:=by
 induction a with
 | nil=>simp
 | cons t ts ih=>
  simp only[List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih,Nat.cast_sum,Finset.mul_sum]
lemma hJS{ι:Type*} [Fintype ι](c:Interval)(f:c.valid)(k:ι->ℕ)
  (g:Fintype.card ι=N):
  ∃ t∈c.tickets,(↑(∑ i,t.a2e (k i)):ℤ)<t.base c.lower:=by
 classical
 by_contra! a
 have e (i:ι)(_:i∈Finset.univ):c.a2e (k i)<=c.bdw:=by
  rw[<- lpS c (k i)]
  exact of_decide_eq_true (List.all_eq_true.mp f.2.1 _ (List.mem_range.mpr (by omega)))
 have b:=Finset.sum_le_sum e
 rw[Finset.sum_const,Finset.card_univ,g,nsmul_eq_mul] at b
 have d:c.base <= ∑ i:ι,c.a2e (k i):=by
  unfold Interval.base Interval.a2e
  rw[mJp]
  generalize c.tickets=ts at *
  induction ts with
  | nil=>simp
  | cons t ts ih=>
   simp only[List.map_cons,List.sum_cons]
   exact add_le_add (mul_le_mul_of_nonneg_left (a t (by simp)) (by positivity))
    (ih fun v h=>a v (by simp[h]))
 exact(not_lt_of_ge (d.trans b)) f.2.2
def f8F:Interval:=⟨3145722,3280001,60122630580,[⟨12,3,0,16132305,35434103,7⟩,⟨25,5,1,8250645,68930348,1⟩]⟩
lemma iEC:f8F.valid:=by decide+kernel
def f8G:Interval:=⟨3280002,3414280,66281323050,[⟨12,3,0,15973365,35434103,8⟩,⟨25,5,1,8250645,68661790,1⟩]⟩
lemma iED:f8G.valid:=by decide+kernel
def f8H:Interval:=⟨3414281,3550723,65682174448,[⟨12,3,0,15973365,35434103,8⟩,⟨24,5,1,8600819,65436062,1⟩]⟩
lemma iEE:f8H.valid:=by decide+kernel
def f8I:Interval:=⟨3550724,3687166,65682174448,[⟨12,3,0,15973365,35434103,8⟩,⟨24,5,1,8600819,65163176,1⟩]⟩
lemma iEF:f8I.valid:=by decide+kernel
def f8J:Interval:=⟨3687167,3826644,65216832184,[⟨12,3,0,15817525,35434103,8⟩,⟨24,5,1,8646692,64884220,1⟩]⟩
lemma iEG:f8J.valid:=by decide+kernel
def f8K:Interval:=⟨3826645,3966122,65216832184,[⟨12,3,0,15817525,35434103,8⟩,⟨24,5,1,8646692,64605264,1⟩]⟩
lemma iEH:f8K.valid:=by decide+kernel
def f8L:Interval:=⟨3966123,4107715,65836625072,[⟨12,3,0,15664697,35434103,8⟩,⟨26,5,1,7927868,70227762,1⟩]⟩
lemma iEI:f8L.valid:=by decide+kernel
def f8M:Interval:=⟨4107716,4249307,65836625072,[⟨12,3,0,15664697,35434103,8⟩,⟨26,5,1,7927868,69944578,1⟩]⟩
lemma iEJ:f8M.valid:=by decide+kernel
def f8N:Interval:=⟨4249308,4388503,65836625072,[⟨12,3,0,15664697,35434103,8⟩,⟨26,5,1,7927868,69666186,1⟩]⟩
lemma iEK:f8N.valid:=by decide+kernel
def f8O:Interval:=⟨4388504,4527698,65335569316,[⟨12,3,0,15514793,35434103,8⟩,⟨26,5,1,7927868,69387796,1⟩]⟩
lemma iEL:f8O.valid:=by decide+kernel
def f0u:Interval:=⟨4527699,4663612,65405344885,[⟨12,3,0,15514793,35434103,8⟩,⟨26,5,1,7966827,69115968,1⟩]⟩
lemma ixl:f0u.valid:=by decide+kernel
def f0v:Interval:=⟨4663613,4799526,64920631829,[⟨12,3,0,15367732,35434103,8⟩,⟨26,5,1,7966827,68844140,1⟩]⟩
lemma ixm:f0v.valid:=by decide+kernel
def f0w:Interval:=⟨4799527,4935338,80959245270,[⟨13,3,0,14284530,38386945,10⟩,⟨21,4,1,10164730,53808306,1⟩]⟩
lemma ixo:f0w.valid:=by decide+kernel
def f0x:Interval:=⟨4935339,5071149,167647422784,[⟨13,3,0,14159772,38386945,21⟩,⟨21,4,1,10164730,53536684,2⟩]⟩
lemma ixp:f0x.valid:=by decide+kernel
def f0y:Interval:=⟨5071150,5205951,167647422784,[⟨13,3,0,14159772,38386945,21⟩,⟨21,4,1,10164730,53267080,2⟩]⟩
lemma ixq:f0y.valid:=by decide+kernel
def f0z:Interval:=⟨5205952,5340752,166367877895,[⟨13,3,0,14037175,38386945,21⟩,⟨21,4,1,10164730,52997478,2⟩]⟩
lemma ixr:f0z.valid:=by decide+kernel
def f0A:Interval:=⟨5340753,5478499,69769670535,[⟨12,3,0,15081817,35434103,9⟩,⟨25,5,1,8335488,64533352,1⟩]⟩
lemma ixs:f0A.valid:=by decide+kernel
def f0B:Interval:=⟨5478500,5616245,69769670535,[⟨12,3,0,15081817,35434103,9⟩,⟨25,5,1,8335488,64257860,1⟩]⟩
lemma ixt:f0B.valid:=by decide+kernel
def f0C:Interval:=⟨5616246,5759112,69769670535,[⟨12,3,0,15081817,35434103,9⟩,⟨25,5,1,8335488,63972126,1⟩]⟩
lemma ixu:f0C.valid:=by decide+kernel
def f0D:Interval:=⟨5759113,5901978,69240478500,[⟨12,3,0,14942812,35434103,9⟩,⟨25,5,1,8335488,63686394,1⟩]⟩
lemma ixv:f0D.valid:=by decide+kernel
def f0E:Interval:=⟨5901979,6050940,68703658476,[⟨12,3,0,14942812,35434103,9⟩,⟨24,5,1,8739921,60435628,1⟩]⟩
lemma ixw:f0E.valid:=by decide+kernel
def f0F:Interval:=⟨6050941,6199901,68184132414,[⟨12,3,0,14806346,35434103,9⟩,⟨24,5,1,8739921,60137706,1⟩]⟩
lemma ixx:f0F.valid:=by decide+kernel
def f0G:Interval:=⟨6199902,6352607,68784795516,[⟨12,3,0,14806346,35434103,9⟩,⟨25,5,1,8378567,62785136,1⟩]⟩
lemma ixy:f0G.valid:=by decide+kernel
def f0H:Interval:=⟨6352608,6505313,68784795516,[⟨12,3,0,14806346,35434103,9⟩,⟨25,5,1,8378567,62479724,1⟩]⟩
lemma ixz:f0H.valid:=by decide+kernel
def f0I:Interval:=⟨6505314,6657400,67674009642,[⟨12,3,0,14672350,35434103,9⟩,⟨24,5,1,8739921,59222708,1⟩]⟩
lemma ixA:f0I.valid:=by decide+kernel
def f0J:Interval:=⟨6657401,6809486,67674009642,[⟨12,3,0,14672350,35434103,9⟩,⟨24,5,1,8739921,58918536,1⟩]⟩
lemma ixB:f0J.valid:=by decide+kernel
def f0K:Interval:=⟨6809487,6961172,67773702000,[⟨12,3,0,14540758,35434103,9⟩,⟨25,5,1,8378567,61568006,1⟩]⟩
lemma ixC:f0K.valid:=by decide+kernel
def f0L:Interval:=⟨6961173,7112858,73979297745,[⟨12,3,0,14540758,35434103,10⟩,⟨25,5,1,8378567,61264634,1⟩]⟩
lemma ixD:f0L.valid:=by decide+kernel
def f0M:Interval:=⟨7112859,7262887,73201198211,[⟨13,3,0,13454711,38386945,9⟩,⟨26,5,1,8045906,63917418,1⟩]⟩
lemma ixE:f0M.valid:=by decide+kernel
def f0N:Interval:=⟨7262888,7412916,79405660944,[⟨13,3,0,13343971,38386945,10⟩,⟨26,5,1,8045906,63617360,1⟩]⟩
lemma ixF:f0N.valid:=by decide+kernel
def f0O:Interval:=⟨7412917,7562265,72927068510,[⟨12,3,0,14284530,35434103,10⟩,⟨25,5,1,8422094,60365820,1⟩]⟩
lemma ixG:f0O.valid:=by decide+kernel
def f0P:Interval:=⟨7562266,7711613,72927068510,[⟨12,3,0,14284530,35434103,10⟩,⟨25,5,1,8422094,60067124,1⟩]⟩
lemma ixH:f0P.valid:=by decide+kernel
def f0Q:Interval:=⟨7711614,7860970,83363325352,[⟨12,3,0,14284530,35434103,12⟩,⟨22,4,1,9977069,50909884,1⟩]⟩
lemma ixI:f0Q.valid:=by decide+kernel
def f0R:Interval:=⟨7860971,8010327,82730053744,[⟨12,3,0,14159772,35434103,12⟩,⟨22,4,1,9977069,50611170,1⟩]⟩
lemma ixJ:f0R.valid:=by decide+kernel
def f0S:Interval:=⟨8010328,8163311,82194134315,[⟨12,3,0,14159772,35434103,12⟩,⟨21,4,1,10562059,47352360,1⟩]⟩
lemma ixK:f0S.valid:=by decide+kernel
def f0T:Interval:=⟨8163312,8316294,81571831943,[⟨12,3,0,14037175,35434103,12⟩,⟨21,4,1,10562059,47046394,1⟩]⟩
lemma ixL:f0T.valid:=by decide+kernel
def f0U:Interval:=⟨8316295,8474653,71923973400,[⟨12,3,0,14037175,35434103,10⟩,⟨25,5,1,8466075,58541044,1⟩]⟩
lemma ixM:f0U.valid:=by decide+kernel
def f0V:Interval:=⟨8474654,8633011,71414292240,[⟨12,3,0,13916683,35434103,10⟩,⟨25,5,1,8466075,58224328,1⟩]⟩
lemma ixN:f0V.valid:=by decide+kernel
def f0W:Interval:=⟨8633012,8796795,65627131579,[⟨10,3,0,16294441,29528419,11⟩,⟨26,5,1,8086037,60849602,1⟩]⟩
lemma ixO:f0W.valid:=by decide+kernel
def f0X:Interval:=⟨8796796,8960579,65148828935,[⟨10,3,0,16132305,29528419,11⟩,⟨26,5,1,8126570,60522034,1⟩]⟩
lemma ixP:f0X.valid:=by decide+kernel
def f0Y:Interval:=⟨8960580,9126270,64546950480,[⟨10,3,0,16132305,29528419,11⟩,⟨25,5,1,8466075,57237810,1⟩]⟩
lemma ixQ:f0Y.valid:=by decide+kernel
def f0Z:Interval:=⟨9126271,9291961,68828683005,[⟨10,3,0,15973365,29528419,12⟩,⟨25,5,1,8466075,56906428,1⟩]⟩
lemma ixR:f0Z.valid:=by decide+kernel
def f00:Interval:=⟨9291962,9459148,68887125550,[⟨10,3,0,15973365,29528419,12⟩,⟨25,5,1,8510518,56572054,1⟩]⟩
lemma ixS:f00.valid:=by decide+kernel
def f01:Interval:=⟨9459149,9626335,68324231470,[⟨10,3,0,15817525,29528419,12⟩,⟨25,5,1,8510518,56237680,1⟩]⟩
lemma ixT:f01.valid:=by decide+kernel
def f02:Interval:=⟨9626336,9795374,76355840795,[⟨12,3,0,13567305,35434103,11⟩,⟨26,5,1,8126570,58852444,1⟩]⟩
lemma ixU:f02.valid:=by decide+kernel
def f03:Interval:=⟨9795375,9964413,76414961043,[⟨12,3,0,13567305,35434103,11⟩,⟨26,5,1,8167512,58514366,1⟩]⟩
lemma ixV:f03.valid:=by decide+kernel
def f04:Interval:=⟨9964414,10136801,81125351290,[⟨12,3,0,13454711,35434103,12⟩,⟨25,5,1,8510518,55216748,1⟩]⟩
lemma ixW:f04.valid:=by decide+kernel
def f05:Interval:=⟨10136802,10309189,81125351290,[⟨12,3,0,13454711,35434103,12⟩,⟨25,5,1,8510518,54871972,1⟩]⟩
lemma ixX:f05.valid:=by decide+kernel
def f06:Interval:=⟨10309190,10483880,80589500394,[⟨12,3,0,13343971,35434103,12⟩,⟨25,5,1,8555430,54522590,1⟩]⟩
lemma ixY:f06.valid:=by decide+kernel
def f07:Interval:=⟨10483881,10658571,80589500394,[⟨12,3,0,13343971,35434103,12⟩,⟨25,5,1,8555430,54173208,1⟩]⟩
lemma ixZ:f07.valid:=by decide+kernel
def f08:Interval:=⟨10658572,10833127,177259953410,[⟨10,3,0,15367732,29528419,35⟩,⟨19,3,1,13022425,36107044,2⟩]⟩
lemma cb75_50_ok:f08.valid:=by decide+kernel
def f09:Interval:=⟨10833128,11007683,91007708904,[⟨10,3,0,15367732,29528419,18⟩,⟨19,3,1,13127872,35757932,1⟩]⟩
lemma ix1:f09.valid:=by decide+kernel
def f1a:Interval:=⟨11007684,11180231,75456516994,[⟨10,3,0,15223432,29528419,14⟩,⟨25,5,1,8555430,53129888,1⟩]⟩
lemma ix2:f1a.valid:=by decide+kernel
def f1b:Interval:=⟨11180232,11352778,75456516994,[⟨10,3,0,15223432,29528419,14⟩,⟨25,5,1,8555430,52784794,1⟩]⟩
lemma ix3:f1b.valid:=by decide+kernel
def f1c:Interval:=⟨11352779,11533217,74897934297,[⟨10,3,0,15081817,29528419,14⟩,⟨25,5,1,8600819,52423916,1⟩]⟩
lemma ix4:f1c.valid:=by decide+kernel
def f1d:Interval:=⟨11533218,11713655,74897934297,[⟨10,3,0,15081817,29528419,14⟩,⟨25,5,1,8600819,52063040,1⟩]⟩
lemma ix5:f1d.valid:=by decide+kernel
def f1e:Interval:=⟨11713656,11902537,73139996875,[⟨10,3,0,14942812,29528419,14⟩,⟨23,5,1,9453411,45779592,1⟩]⟩
lemma ix6:f1e.valid:=by decide+kernel
def f1f:Interval:=⟨11902538,12091419,77111910051,[⟨10,3,0,14806346,29528419,15⟩,⟨23,5,1,9453411,45401828,1⟩]⟩
lemma ix7:f1f.valid:=by decide+kernel
def f1g:Interval:=⟨12091420,12289616,77111910051,[⟨10,3,0,14806346,29528419,15⟩,⟨23,5,1,9453411,45005434,1⟩]⟩
lemma ix8:f1g.valid:=by decide+kernel
def f1h:Interval:=⟨12289617,12487812,76492848531,[⟨10,3,0,14672350,29528419,15⟩,⟨23,5,1,9453411,44609042,1⟩]⟩
lemma ix9:f1h.valid:=by decide+kernel
def f1i:Interval:=⟨12487813,12695782,81062999018,[⟨10,3,0,14672350,29528419,16⟩,⟨23,5,1,9508858,44193102,1⟩]⟩
lemma iya:f1i.valid:=by decide+kernel
def f1j:Interval:=⟨12695783,12903751,80414513642,[⟨10,3,0,14540758,29528419,16⟩,⟨23,5,1,9508858,43777164,1⟩]⟩
lemma iyb:f1j.valid:=by decide+kernel
def f1k:Interval:=⟨12903752,13115323,80937652364,[⟨10,3,0,14411505,29528419,16⟩,⟨25,5,1,8646692,49259704,1⟩]⟩
lemma iyc:f1k.valid:=by decide+kernel
def f1l:Interval:=⟨13115324,13326895,80937652364,[⟨10,3,0,14411505,29528419,16⟩,⟨25,5,1,8646692,48836560,1⟩]⟩
lemma iyd:f1l.valid:=by decide+kernel
def f1m:Interval:=⟨13326896,13529784,84711554804,[⟨10,3,0,14284530,29528419,17⟩,⟨25,5,1,8646692,48430782,1⟩]⟩
lemma iye:f1m.valid:=by decide+kernel
def f1n:Interval:=⟨13529785,13732673,84764734312,[⟨10,3,0,14284530,29528419,17⟩,⟨25,5,1,8693056,48025004,1⟩]⟩
lemma iyf:f1n.valid:=by decide+kernel
def f1o:Interval:=⟨13732674,13929485,88738819488,[⟨9,3,0,15367732,26575577,21⟩,⟨22,4,1,10701496,38772854,1⟩]⟩
lemma iyg:f1o.valid:=by decide+kernel
def f1p:Interval:=⟨13929486,14126296,91856243316,[⟨9,3,0,15223432,26575577,22⟩,⟨22,4,1,10772604,38379232,1⟩]⟩
lemma iyh:f1p.valid:=by decide+kernel
def f1q:Interval:=⟨14126297,14348453,91061783166,[⟨9,3,0,15081817,26575577,22⟩,⟨22,4,1,10772604,37934918,1⟩]⟩
lemma iyi:f1q.valid:=by decide+kernel
def f1r:Interval:=⟨14348454,14570609,91116024739,[⟨9,3,0,15081817,26575577,22⟩,⟨22,4,1,10844663,37490606,1⟩]⟩
lemma iyj:f1r.valid:=by decide+kernel
def f1s:Interval:=⟨14570610,14811649,86027335198,[⟨10,3,0,13916683,29528419,18⟩,⟨23,5,1,9621727,39961368,1⟩]⟩
lemma iyk:f1s.valid:=by decide+kernel
def f1t:Interval:=⟨14811650,15052689,89690548688,[⟨10,3,0,13798241,29528419,19⟩,⟨23,5,1,9621727,39479288,1⟩]⟩
lemma iyl:f1t.valid:=by decide+kernel
def f1u:Interval:=⟨15052690,15309524,92679488159,[⟨10,3,0,13681799,29528419,20⟩,⟨22,5,1,10101331,36012776,1⟩]⟩
lemma iym:f1u.valid:=by decide+kernel
def f1v:Interval:=⟨15309525,15566358,96262969386,[⟨10,3,0,13567305,29528419,21⟩,⟨22,5,1,10164664,35499108,1⟩]⟩
lemma iyn:f1v.valid:=by decide+kernel
def f1w:Interval:=⟨15566359,15830314,98306355940,[⟨9,3,0,14540758,26575577,25⟩,⟨20,5,1,11377330,29065512,1⟩]⟩
lemma iyo:f1w.valid:=by decide+kernel
def f1x:Interval:=⟨15830315,16094270,97482368065,[⟨9,3,0,14411505,26575577,25⟩,⟨20,5,1,11377330,28537600,1⟩]⟩
lemma iyp:f1x.valid:=by decide+kernel
def f1y:Interval:=⟨16094271,16375611,100576044432,[⟨9,3,0,14411505,26575577,26⟩,⟨19,5,1,12144363,25022076,1⟩]⟩
lemma iyq:f1y.valid:=by decide+kernel
def f1z:Interval:=⟨16375612,16709451,103376755332,[⟨9,3,0,14284530,26575577,27⟩,⟨19,5,1,12144363,24354396,1⟩]⟩
lemma iyr:f1z.valid:=by decide+kernel
def f1A:Interval:=⟨16709452,17179347,55574697872,[⟨9,4,0,12616986,26575577,13⟩,⟨21,5,1,10844597,29320288,1⟩]⟩
lemma iys:f1A.valid:=by decide+kernel
def f1B:Interval:=⟨17179348,17683496,104550847740,[⟨7,4,0,14284464,20669893,37⟩,⟨20,5,1,11539290,25359148,1⟩]⟩
lemma iyt:f1B.valid:=by decide+kernel
def f1C:Interval:=⟨17683497,18645000,132621689188,[⟨7,4,0,13798175,20669893,49⟩,⟨20,5,1,11622011,23436140,1⟩]⟩
lemma iyu:f1C.valid:=by decide+kernel
def f1D:Interval:=⟨18645001,20693413,2480369856,[⟨7,4,0,12918593,20669893,1⟩]⟩
lemma iyv:f1D.valid:=by decide+kernel
lemma hyI(W:ℕ)(wz:3*(wY-1)<=W)(wJ:W<=20693413):
  ∃ c:Interval,c.valid/\c.lower<=W/\W<=c.upper:=by
 norm_num[wY] at wz
 by_cases I:W<=9126270
 ·by_cases m:W<=5901978
  ·by_cases a:W<=4527698
   ·by_cases wE:W<=3826644
    ·by_cases wB:W<=3414280
     ·by_cases wA:W<=3280001
      ·exact⟨f8F,iEC,by change 3145722<=W;omega,by change W<=3280001;omega⟩
      ·exact⟨f8G,iED,by change 3280002<=W;omega,by change W<=3414280;omega⟩
     ·by_cases wC:W<=3550723
      ·exact⟨f8H,iEE,by change 3414281<=W;omega,by change W<=3550723;omega⟩
      ·by_cases wD:W<=3687166
       ·exact⟨f8I,iEF,by change 3550724<=W;omega,by change W<=3687166;omega⟩
       ·exact⟨f8J,iEG,by change 3687167<=W;omega,by change W<=3826644;omega⟩
    ·by_cases wG:W<=4107715
     ·by_cases wF:W<=3966122
      ·exact⟨f8K,iEH,by change 3826645<=W;omega,by change W<=3966122;omega⟩
      ·exact⟨f8L,iEI,by change 3966123<=W;omega,by change W<=4107715;omega⟩
     ·by_cases wH:W<=4249307
      ·exact⟨f8M,iEJ,by change 4107716<=W;omega,by change W<=4249307;omega⟩
      ·by_cases wI:W<=4388503
       ·exact⟨f8N,iEK,by change 4249308<=W;omega,by change W<=4388503;omega⟩
       ·exact⟨f8O,iEL,by change 4388504<=W;omega,by change W<=4527698;omega⟩
   ·by_cases g:W<=5205951
    ·by_cases d:W<=4799526
     ·by_cases b:W<=4663612
      ·exact⟨f0u,ixl,by change 4527699<=W;omega,by change W<=4663612;omega⟩
      ·exact⟨f0v,ixm,by change 4663613<=W;omega,by change W<=4799526;omega⟩
     ·by_cases e:W<=4935338
      ·exact⟨f0w,ixo,by change 4799527<=W;omega,by change W<=4935338;omega⟩
      ·by_cases f:W<=5071149
       ·exact⟨f0x,ixp,by change 4935339<=W;omega,by change W<=5071149;omega⟩
       ·exact⟨f0y,ixq,by change 5071150<=W;omega,by change W<=5205951;omega⟩
    ·by_cases j:W<=5478499
     ·by_cases h:W<=5340752
      ·exact⟨f0z,ixr,by change 5205952<=W;omega,by change W<=5340752;omega⟩
      ·exact⟨f0A,ixs,by change 5340753<=W;omega,by change W<=5478499;omega⟩
     ·by_cases k:W<=5616245
      ·exact⟨f0B,ixt,by change 5478500<=W;omega,by change W<=5616245;omega⟩
      ·by_cases l:W<=5759112
       ·exact⟨f0C,ixu,by change 5616246<=W;omega,by change W<=5759112;omega⟩
       ·exact⟨f0D,ixv,by change 5759113<=W;omega,by change W<=5901978;omega⟩
  ·by_cases w:W<=7412916
   ·by_cases r:W<=6657400
    ·by_cases o:W<=6199901
     ·by_cases n:W<=6050940
      ·exact⟨f0E,ixw,by change 5901979<=W;omega,by change W<=6050940;omega⟩
      ·exact⟨f0F,ixx,by change 6050941<=W;omega,by change W<=6199901;omega⟩
     ·by_cases p:W<=6352607
      ·exact⟨f0G,ixy,by change 6199902<=W;omega,by change W<=6352607;omega⟩
      ·by_cases q:W<=6505313
       ·exact⟨f0H,ixz,by change 6352608<=W;omega,by change W<=6505313;omega⟩
       ·exact⟨f0I,ixA,by change 6505314<=W;omega,by change W<=6657400;omega⟩
    ·by_cases t:W<=6961172
     ·by_cases s:W<=6809486
      ·exact⟨f0J,ixB,by change 6657401<=W;omega,by change W<=6809486;omega⟩
      ·exact⟨f0K,ixC,by change 6809487<=W;omega,by change W<=6961172;omega⟩
     ·by_cases u:W<=7112858
      ·exact⟨f0L,ixD,by change 6961173<=W;omega,by change W<=7112858;omega⟩
      ·by_cases v:W<=7262887
       ·exact⟨f0M,ixE,by change 7112859<=W;omega,by change W<=7262887;omega⟩
       ·exact⟨f0N,ixF,by change 7262888<=W;omega,by change W<=7412916;omega⟩
   ·by_cases B:W<=8163311
    ·by_cases y:W<=7711613
     ·by_cases x:W<=7562265
      ·exact⟨f0O,ixG,by change 7412917<=W;omega,by change W<=7562265;omega⟩
      ·exact⟨f0P,ixH,by change 7562266<=W;omega,by change W<=7711613;omega⟩
     ·by_cases z:W<=7860970
      ·exact⟨f0Q,ixI,by change 7711614<=W;omega,by change W<=7860970;omega⟩
      ·by_cases A:W<=8010327
       ·exact⟨f0R,ixJ,by change 7860971<=W;omega,by change W<=8010327;omega⟩
       ·exact⟨f0S,ixK,by change 8010328<=W;omega,by change W<=8163311;omega⟩
    ·by_cases E:W<=8633011
     ·by_cases C:W<=8316294
      ·exact⟨f0T,ixL,by change 8163312<=W;omega,by change W<=8316294;omega⟩
      ·by_cases D:W<=8474653
       ·exact⟨f0U,ixM,by change 8316295<=W;omega,by change W<=8474653;omega⟩
       ·exact⟨f0V,ixN,by change 8474654<=W;omega,by change W<=8633011;omega⟩
     ·by_cases G:W<=8796795
      ·exact⟨f0W,ixO,by change 8633012<=W;omega,by change W<=8796795;omega⟩
      ·by_cases H:W<=8960579
       ·exact⟨f0X,ixP,by change 8796796<=W;omega,by change W<=8960579;omega⟩
       ·exact⟨f0Y,ixQ,by change 8960580<=W;omega,by change W<=9126270;omega⟩
 ·by_cases we:W<=12695782
  ·by_cases S:W<=10833127
   ·by_cases N:W<=9964413
    ·by_cases K:W<=9459148
     ·by_cases J:W<=9291961
      ·exact⟨f0Z,ixR,by change 9126271<=W;omega,by change W<=9291961;omega⟩
      ·exact⟨f00,ixS,by change 9291962<=W;omega,by change W<=9459148;omega⟩
     ·by_cases L:W<=9626335
      ·exact⟨f01,ixT,by change 9459149<=W;omega,by change W<=9626335;omega⟩
      ·by_cases M:W<=9795374
       ·exact⟨f02,ixU,by change 9626336<=W;omega,by change W<=9795374;omega⟩
       ·exact⟨f03,ixV,by change 9795375<=W;omega,by change W<=9964413;omega⟩
    ·by_cases P:W<=10309189
     ·by_cases O:W<=10136801
      ·exact⟨f04,ixW,by change 9964414<=W;omega,by change W<=10136801;omega⟩
      ·exact⟨f05,ixX,by change 10136802<=W;omega,by change W<=10309189;omega⟩
     ·by_cases Q:W<=10483880
      ·exact⟨f06,ixY,by change 10309190<=W;omega,by change W<=10483880;omega⟩
      ·by_cases R:W<=10658571
       ·exact⟨f07,ixZ,by change 10483881<=W;omega,by change W<=10658571;omega⟩
       ·exact⟨f08,cb75_50_ok,by change 10658572<=W;omega,by change W<=10833127;omega⟩
   ·by_cases F:W<=11713655
    ·by_cases U:W<=11180231
     ·by_cases T:W<=11007683
      ·exact⟨f09,ix1,by change 10833128<=W;omega,by change W<=11007683;omega⟩
      ·exact⟨f1a,ix2,by change 11007684<=W;omega,by change W<=11180231;omega⟩
     ·by_cases V:W<=11352778
      ·exact⟨f1b,ix3,by change 11180232<=W;omega,by change W<=11352778;omega⟩
      ·by_cases i:W<=11533217
       ·exact⟨f1c,ix4,by change 11352779<=W;omega,by change W<=11533217;omega⟩
       ·exact⟨f1d,ix5,by change 11533218<=W;omega,by change W<=11713655;omega⟩
    ·by_cases wb:W<=12091419
     ·by_cases wa:W<=11902537
      ·exact⟨f1e,ix6,by change 11713656<=W;omega,by change W<=11902537;omega⟩
      ·exact⟨f1f,ix7,by change 11902538<=W;omega,by change W<=12091419;omega⟩
     ·by_cases wc:W<=12289616
      ·exact⟨f1g,ix8,by change 12091420<=W;omega,by change W<=12289616;omega⟩
      ·by_cases wd:W<=12487812
       ·exact⟨f1h,ix9,by change 12289617<=W;omega,by change W<=12487812;omega⟩
       ·exact⟨f1i,iya,by change 12487813<=W;omega,by change W<=12695782;omega⟩
  ·by_cases wo:W<=14811649
   ·by_cases wj:W<=13732673
    ·by_cases wg:W<=13115323
     ·by_cases wf:W<=12903751
      ·exact⟨f1j,iyb,by change 12695783<=W;omega,by change W<=12903751;omega⟩
      ·exact⟨f1k,iyc,by change 12903752<=W;omega,by change W<=13115323;omega⟩
     ·by_cases wh:W<=13326895
      ·exact⟨f1l,iyd,by change 13115324<=W;omega,by change W<=13326895;omega⟩
      ·by_cases wi:W<=13529784
       ·exact⟨f1m,iye,by change 13326896<=W;omega,by change W<=13529784;omega⟩
       ·exact⟨f1n,iyf,by change 13529785<=W;omega,by change W<=13732673;omega⟩
    ·by_cases wl:W<=14126296
     ·by_cases wk:W<=13929485
      ·exact⟨f1o,iyg,by change 13732674<=W;omega,by change W<=13929485;omega⟩
      ·exact⟨f1p,iyh,by change 13929486<=W;omega,by change W<=14126296;omega⟩
     ·by_cases wm:W<=14348453
      ·exact⟨f1q,iyi,by change 14126297<=W;omega,by change W<=14348453;omega⟩
      ·by_cases wn:W<=14570609
       ·exact⟨f1r,iyj,by change 14348454<=W;omega,by change W<=14570609;omega⟩
       ·exact⟨f1s,iyk,by change 14570610<=W;omega,by change W<=14811649;omega⟩
   ·by_cases wt:W<=16094270
    ·by_cases wq:W<=15309524
     ·by_cases wp:W<=15052689
      ·exact⟨f1t,iyl,by change 14811650<=W;omega,by change W<=15052689;omega⟩
      ·exact⟨f1u,iym,by change 15052690<=W;omega,by change W<=15309524;omega⟩
     ·by_cases wr:W<=15566358
      ·exact⟨f1v,iyn,by change 15309525<=W;omega,by change W<=15566358;omega⟩
      ·by_cases ws:W<=15830314
       ·exact⟨f1w,iyo,by change 15566359<=W;omega,by change W<=15830314;omega⟩
       ·exact⟨f1x,iyp,by change 15830315<=W;omega,by change W<=16094270;omega⟩
    ·by_cases ww:W<=17179347
     ·by_cases wu:W<=16375611
      ·exact⟨f1y,iyq,by change 16094271<=W;omega,by change W<=16375611;omega⟩
      ·by_cases wv:W<=16709451
       ·exact⟨f1z,iyr,by change 16375612<=W;omega,by change W<=16709451;omega⟩
       ·exact⟨f1A,iys,by change 16709452<=W;omega,by change W<=17179347;omega⟩
     ·by_cases wx:W<=17683496
      ·exact⟨f1B,iyt,by change 17179348<=W;omega,by change W<=17683496;omega⟩
      ·by_cases wy:W<=18645000
       ·exact⟨f1C,iyu,by change 17683497<=W;omega,by change W<=18645000;omega⟩
       ·exact⟨f1D,iyv,by change 18645001<=W;omega,by change W<=20693413;omega⟩
open unw Sf uck ucK
open ukq (akE)
open ucz uf8 urK
private lemma b92(W s:ℕ):
  aoK wY W s<=udw wY W s*(W/(wY-1)):=by
 unfold aoK
 rw[<-fsh _ _ _ (by decide)]
 calc
  (∑ e:KerDIdx wY W s,grade e.1) <= ∑ _e:KerDIdx wY W s,W/(wY-1):=
  Finset.sum_le_sum fun e _=>u7P _ _ _ (by decide) e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,u3u _ _ _ (by decide),Nat.cast_id]
private lemma ctK(m s:ℕ):tH m s<=rankKerD m s*(s+2*m):=by
 rw[<-ego]
 calc
  (∑ e:IL m s,akE e.1) <= ∑ _e:IL m s,(s+2*m):=
  Finset.sum_le_sum fun e _=>egn _ _ e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,u3v,Nat.cast_id]
private lemma fmW{E:Type*} [Fintype E](μ k:E->ℕ)
  (W WF s T H:ℕ)
  (g:1*(W/(wY-1))<=T+1)(f:1*((W-WF)/(wY-1))<=T-H+1)
  (d: ∀ i,1*(s+2*μ i)<=T+1)(e: ∀ i,1*(s-3+2*(μ i-k i))<=T-H+1)
  (a:(∑ i,(acu (μ i) s 1 T-acu (μ i-k i) (s-3) 1 (T-H))) <
   agu wY W s 1 T-agu wY (W-WF) (s-3) 1 (T-H)):
  (∑ i,Fintype.card (FC (μ i) s 1 T))+Fintype.card (aCU wY (W-WF) (s-3) 1 (T-H)) <
  Fintype.card (aCU wY W s 1 T)+(∑ i,Fintype.card (FC (μ i-k i) (s-3) 1 (T-H))):=by
 have b (i:E):=u7k (μ i) s 1 T (d i)
 have c (i:E):=u7k (μ i-k i) (s-3) 1 (T-H) (e i)
 simp_rw[<-b,<-c] at a
 rw[Finset.sum_sub_distrib,<-u25 _ _ _ _ _ (by decide) g,
  <-u25 _ _ _ _ _ (by decide) f] at a
 apply Int.ofNat_lt.mp
 push_cast
 omega
private lemma eKH(t:aBW)(k H:ℕ)(l:H<=t.height)(p:H<=198):
 acu (t.mu k) t.s 1 t.height-acu (t.mu k-k) (t.s-3) 1 (t.height-H) <=
 (t.a2e k:ℤ)+((rankKerD t.m t.s:ℤ)+rankKerD t.m (t.s-3)*((198+(t.s-3)+2*t.m:ℕ):ℤ)):=by
 let μ:=t.mu k
 let a:=rankKerD (μ-k) (t.s-3)
 have μmax:μ<=t.m:=Nat.sub_le _ _
 have g:a<=rankKerD μ t.s:=
  (u04 _ (Nat.sub_le _ _)).trans (cpu _ (Nat.sub_le _ _))
 have n:rankKerD μ t.s<=rankKerD t.m t.s:=u04 _ μmax
 have c:a<=rankKerD t.m (t.s-3):=
  u04 _ ((Nat.sub_le μ k).trans μmax)
 have e:tH (μ-k) (t.s-3)+a*H<=rankKerD t.m (t.s-3)*(198+(t.s-3)+2*t.m):=by
  have d:t.s-3+2*(μ-k)+H<=198+(t.s-3)+2*t.m:=by omega
  have b:=Nat.mul_le_mul c d
  rw[Nat.mul_add] at b
  exact(Nat.add_le_add_right (ctK _ _) _).trans b
 have q:(t.a2e k:ℤ)=(t.height:ℤ)*((rankKerD μ t.s:ℤ)-a):=by
  rw[aBW.a2e,<-bAF,<-bAF,Nat.cast_mul,Nat.cast_sub g]
 have h:(tH (μ-k) (t.s-3):ℤ)+a*H<=
  (rankKerD t.m (t.s-3):ℤ)*((198+(t.s-3)+2*t.m:ℕ):ℤ):=by exact_mod_cast e
 have o:(0:ℤ)<=tH μ t.s:=Int.natCast_nonneg _
 have j:(0:ℤ)<=a:=by positivity
 have f:(rankKerD μ t.s:ℤ)<=rankKerD t.m t.s:=by exact_mod_cast n
 change acu μ t.s 1 t.height-acu (μ-k) (t.s-3) 1 (t.height-H)<=_
 unfold acu
 rw[q,Nat.cast_sub l]
 simp only[Nat.cast_one,one_mul]
 dsimp only[a] at h j ⊢
 nlinarith only[h,o,j,f]
private lemma liR{ι:Type*} [Fintype ι](t:aBW){a W H:ℕ}(k:ι->ℕ)
 (b:a<=W)(g:Fintype.card ι=N)(l:H<=t.height)(j:H<=198)
 (h:(↑(∑ i,t.a2e (k i)):ℤ)<t.base a):
 (∑ i,(acu (t.mu (k i)) t.s 1 t.height -
  acu (t.mu (k i)-k i) (t.s-3) 1 (t.height-H))) <
 agu wY t.weight t.s 1 t.height-agu wY (t.weight-W) (t.s-3) 1 (t.height-H):=by
 have c:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset ι))=>
  eKH t (k i) H l j)
 simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,g,nsmul_eq_mul] at c
 apply lt_of_le_of_lt c
 have v:udw wY (t.weight-W) (t.s-3)<=udw wY (t.weight-a) (t.s-3):=
  u9M.bNf wY (t.s-3) (by decide) (Nat.sub_le_sub_left b _)
 have e:(0:ℤ)<=aoK wY (t.weight-W) (t.s-3):=by positivity
 have d:((udw wY (t.weight-W) (t.s-3):ℤ)*((t.height-H:ℕ)+1)<=
  (udw wY (t.weight-a) (t.s-3):ℤ)*(t.height+1)):=by
  exact_mod_cast Nat.mul_le_mul v (Nat.add_le_add_right (Nat.sub_le t.height H) 1)
 have f:(aoK wY t.weight t.s:ℤ)<=(udw wY t.weight t.s:ℤ)*↑(t.weight/(wY-1)):=by
  exact_mod_cast b92 _ _
 unfold aBW.base at h
 rw[<-aue,<-aue,<-bAF,<-bAF,Nat.cast_sum] at h
 unfold agu
 simp only[Nat.cast_one,one_mul]
 nlinarith only[h,e,d,f]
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
local notation "Tri" => BiPoly (Polynomial Fld)
lemma hIa(d g:Idx->Fld){W:ℕ}
  (f:KerDIdx wY W 3->Polynomial Fld)
  (F:ContactPoly (Polynomial Fld))(hF:F = ∑ e,cC (f e)*ucS e.1)
  (B:Irreducible F)(hD:F.natDegree=3)
  (hW:wdeg wY F=W)(hZ:wYZ 1 F<=195)
  (k:Idx->ℕ)
  (hk: ∀ i:Idx,let L:= ∑ e,locC (f e)*udF (C (BinaryIRSProfile.domain i)) (linePow d g 1 i) e.1
   twOrdGE L (k i)/\∃ p q,p+q=k i/\acO L p q≠0)
  (c:Interval)(t:aBW)(ht:t.valid c.upper=true)
  (wd:c.lower<=W)(N:W<=c.upper)(r:3*(wY-1)<=W)
  (hs:(↑(∑ i,t.a2e (k i)):ℤ)<t.base c.lower)
:
 ∃ R:Tri,R≠0/\R.natDegree<=t.degree c.upper/\
  (∀ j a,((R.coeff j).coeff a).natDegree<=t.brA) /\
  ∀(z:Fld)(P:Fld[X])(S:Finset Idx),P.natDegree<=wY->A<=S.card ->
   (∀ i∈S,P.eval (BinaryIRSProfile.domain i)=d i+z*g i) ->
   evalContact (ubu F z) P=0 ->
   triEval (upb.polar F) z P≠0->triEval R z P=0:=by
 classical
 unfold aBW.valid at ht
 obtain⟨_,hdeg,cap,load,_⟩:=of_decide_eq_true ht
 let H:=mixed 1 F
 let μ (i:Idx):=t.mu (k i)
 let l:=BinaryIRSProfile.domain
 let y:=linePow d g 1
 have D:H<=198:=by have h:=dhx 1 F;dsimp[H];omega
 have ht:H<=t.height:=D.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans cap)))
 have μle i:μ i<=t.m:=Nat.sub_le _ _
 have cG:1*(t.weight/(wY-1))<=t.height+1:=by omega
 have cF:1*((t.weight-W)/(wY-1))<=t.height-H+1:=by
  simp only[one_mul]
  exact(Nat.div_le_div_right (Nat.sub_le t.weight W)).trans (by omega)
 have J i:1*(t.s+2*μ i)<=t.height+1:=by have:=μle i;omega
 have K i:1*(t.s-3+2*(μ i-k i))<=t.height-H+1:=by have:=μle i;omega
 have wa:=fmW μ k t.weight W t.s t.height H cG cF J K
  (liR t k wd BinaryIRSProfile.card_index ht D hs)
 have we:contactDeriv F=0:=by
  rw[hF]
  suffices ∀s:Finset (KerDIdx wY W 3),contactDeriv (∑e∈s,cC (f e)*ucS e.1)=0 from this _
  intro s
  induction s using Finset.induction_on with
  | empty=>ext n j i;simp[uhv,coeff_dXBi]
  | insert a s ha ih=>rw[Finset.sum_insert ha,u37,ih,urS,
     uASp,uAcj,zero_mul,mul_zero,add_zero,add_zero]
 obtain⟨u,v,_,_,proper,primary,_,gS,gW,gT⟩:=dgW.interpolate
  (β:=Fin 0) (ε:=Fin 0) (by decide:0< wY) hdeg ht μ k l y
  (ugF d g 1) f F hF le_rfl B (by omega) we
  (uzn.u7W B (by omega)) (fun i=>(hk i).1) (fun i=>(hk i).2)
  0 (fun z _=>funext fun j=>Fin.elim0 j)
  (by simpa only[hW,hD,Fintype.card_fin,add_zero] using wa)
 let G:=source 1 t.height u
 let R:=resultant F G 3 t.s
 rw[hD] at proper
 have weight:=uu4 F G wY W t.weight 3 t.s hW.le gW r
 have degree:R.natDegree<=t.degree c.upper:=by
  apply(egX R wY (by decide)).trans
  apply Nat.div_le_div_right
  exact weight.trans (Nat.add_le_add_left (Nat.mul_le_mul_left t.s (Nat.sub_le_sub_right N _)) _)
 have wc:∀ j a,((R.coeff j).coeff a).natDegree<=t.brA:=by
  have o:∀ j a b,(((G.coeff j).coeff a).coeff b).natDegree<=t.height:=by
   change mixed 1 G<=t.height at gT
   rw[ujW] at gT
   intro j a b
   by_cases zero:((G.coeff j).coeff a).coeff b=0
   ·simp[zero]
   exact(Nat.le_add_right _ _).trans (gT j a b zero)
  exact dhQ F G 3 t.s 198 t.height
   (fun j a b=>(unG hZ j a b).trans (by decide)) o
 refine⟨R,proper,degree,wc,?_⟩
 intro z P S M Q O U x
 have hv:(upb.polar (ubu F z)).eval P≠0:=by
  rw[upb.aYZ]
  exact x
 have E:(ubu F z).natDegree<=3:=
  (natDegree_map_le).trans hD.le
 have wb:(∑ i,if i∈S then 4*k i-3 else 0)<=2*W-3*(wY-1):=by
  refine upb.iGi BinaryIRSProfile.domain (fun i=>(linePow d g 1 i).eval z)
   S M (fun i hi=>by simpa [udz] using O i hi)
   (fun e=>(f e).eval z) (ubu F z) ?_ E
   (uzR wY W F hW.le z) r hv k
   (fun i=>u1H (BinaryIRSProfile.domain i) (linePow d g 1 i) f z (hk i).1)
  rw[hF,usp]
 have w:t.weight<∑ i∈S,2*μ i:=by
  have pt (i:Idx):(if i∈S then t.azl else 0)<=
    (if i∈S then 2*μ i else 0)+t.ag3*(if i∈S then 4*k i-3 else 0):=by
   by_cases hi:i∈S
   ·simp only[if_pos hi]
    have q:=Nat.mul_le_mul_left t.ag3 (show 4*min (k i) t.m-3<=4*k i-3 by omega)
    unfold μ aBW.mu aBW.azl
    omega
   ·simp[hi]
  have I:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pt i)
  rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.sum_filter,<-Finset.sum_filter] at I
  have fs:(Finset.univ:Finset Idx).filter (·∈S)=S:=by ext i;simp
  rw[fs,Finset.sum_const,smul_eq_mul,mul_comm] at I
  have aa:=Nat.mul_le_mul_left t.azl Q
  have bb:=Nat.mul_le_mul_left t.ag3 (wb.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 N) (3*(wY-1))))
  clear*-I aa bb load
  omega
 have V:evalContact (ubu G z) P=0:=by
  by_contra no
  have T (i:Idx)(hi:i∈S):(Polynomial.X-C (l i))^(2*μ i)∣evalContact (ubu G z) P:=by
   apply al6 (l i) (y i) z P f (decode (width 1 t.height) u) _ _ (primary i) (hF ▸ U)
   simpa only[y,l,udz,pow_one] using O i hi
  have le:=uxL l S _ no _ T
  have cap:=uy6 wY t.weight (by decide) (ubu G z) P M (uzR _ _ _ gW z)
  exact(not_lt_of_ge (le.trans cap)) w
 exact uxP F G 3 t.s hD.le gS (by omega) z P U V
lemma cubic
  (g h:Idx->Fld)(F:ContactPoly (Polynomial Fld))
  (l:Irreducible F)(hD:contactDeriv F=0)
  (m:F.natDegree=3)(T:wdeg wY F<=20693413)(U:wYZ 1 F<=195)
  (S:Finset Fld)(P:Fld->Polynomial Fld)(Az:Fld->Finset Idx)
  (w: ∀ z∈S,(P z).natDegree<=wY/\A<=(Az z).card/\ut3 g h (Az z))
  (v: ∀ z∈S,∀ i,i∈Az z ↔
   (P z).eval (BinaryIRSProfile.domain i)=g i+z*h i)
  (G: ∀ z∈S,evalContact (ubu F z) (P z)=0):
  S.card<=50_000_100_000_000_000:=by
 let W:=wdeg wY F
 let M:=F.coeff 3
 have O:M≠0:=by
  have V:M=F.leadingCoeff:=by
   dsimp only[M]
   rw[<- m,Polynomial.coeff_natDegree]
  rw[V]
  exact Polynomial.leadingCoeff_ne_zero.mpr l.ne_zero
 have:CharP (Polynomial Fld) 2:=Polynomial.charP
 have:CharP (Polynomial (Polynomial Fld)) 2:=Polynomial.charP
 have H:=uxR (W:=W) (le_refl (wdeg wY F)) 3 O
 have o:3*(wY-1)<=W:=by omega
 classical
 let j:=S.filter fun z=>triEval (upb.polar F) z (P z)=0
 let b:=S.filter fun z=>triEval (upb.polar F) z (P z)≠0
 have a: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=g i+z*h i:=
  fun z d i D=>(v z d i).mp D
 have n:upb.polar F≠0:=
  upb.dzY F l m l.prime
 have y:(j.card:ℚ)<=1000000000000:=by
  refine(un4 g h 1 le_rfl (upb.polar F) 38 390 n
    (upb.f4o (B:=19) F T (by decide)) (upb.iBq F U)
    j P Az (fun z d=>(w z (Finset.mem_filter.mp d).1).1) (fun z d=>(Finset.mem_filter.mp d).2)
    (fun z d=>(w z (Finset.mem_filter.mp d).1).2.1)
    (fun z d i D=>by simpa only[pow_one] using a z (Finset.mem_filter.mp d).1 i D)
    (fun z d=>(w z (Finset.mem_filter.mp d).1).2.2)).trans ?_
  unfold uhQ
  norm_num[N,wY,A]
 have u:(b.card:ℚ)<=bPS:=by
   obtain⟨f,hF,_⟩:=(upr (wY:=wY) (W:=W) (s:=3) (by decide) F).mp
    ⟨hD,m.le,le_rfl⟩
   let L (i:Idx):= ∑ e,locC (f e)*udF (C (BinaryIRSProfile.domain i)) (linePow g h 1 i) e.1
   let k (i:Idx):=exactTwOrd (L i)
   have Q (i:Idx):L i≠0:=u4m _ _ f (hF ▸ l.ne_zero)
   have hk (i:Idx):twOrdGE (L i) (k i)/\∃ p q,p+q=k i/\acO (L i) p q≠0:=
    ⟨u5r (Q i),uyc (Q i)⟩
   obtain⟨c,hc,hcl,hcu⟩:=hyI W o T
   obtain⟨t,ht,hs⟩:=hJS c hc k BinaryIRSProfile.card_index
   have x:=List.all_eq_true.mp hc.1 t ht
   obtain⟨R,ne,deg,high,van⟩:=hIa g h f F hF l m rfl (U.trans (by decide)) k hk c t x
    hcl hcu o hs
   unfold aBW.valid at x
   have K:=(of_decide_eq_true x).2.2.2.2
   exact(un4 g h 1 le_rfl R (t.degree c.upper) t.brA ne deg high
    b P Az (fun z d=>(w z (Finset.mem_filter.mp d).1).1)
    (fun z d=>by
     obtain⟨hzS,hne⟩:=Finset.mem_filter.mp d
     exact van z (P z) (Az z) (w z hzS).1 (w z hzS).2.1 (a z hzS) (G z hzS) hne)
    (fun z d=>(w z (Finset.mem_filter.mp d).1).2.1)
    (fun z d i D=>by simpa only[pow_one] using a z (Finset.mem_filter.mp d).1 i D)
    (fun z d=>(w z (Finset.mem_filter.mp d).1).2.2)).trans K
 have E:S⊆b∪j:=by
  intro z d
  by_cases I:triEval (upb.polar F) z (P z)=0<;>simp[b,j,d,I]
 have J:=(Finset.card_le_card E).trans (Finset.card_union_le _ _)
 have wa:j.card<=1000000000000:=by exact_mod_cast y
 have r:b.card<=bPS:=by exact_mod_cast u
 unfold bPS at r
 omega
