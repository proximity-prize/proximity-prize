import ProximityPrize.SubmissionBinaryLower.CubicPolar67
import ProximityPrize.SubmissionBinaryLower.GroupOfCubicMiss45
import ProximityPrize.SubmissionBinaryLower.TotalDegreeColumns6407
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
/-!
# Binary IRS Lower Track — 64.01 Master Theorem (`uzn`)
Assembles the unconditional char-2 beyond-Johnson `ker(D)` proof at score `64.01`
(`radius = 78633206 / 268435456`, `A = 1482831`, `D = wY = 1048575`, `N = 2^21`):
1. Global weighted `ker(D)` contact interpolation (`m₀ = 9, s₀ = 2, W₀ = 26690957, D_ZF = 3850`).
2. UFD factorization in `ContactPoly (Polynomial Fld)` with exact `wYZ` and `wdeg` additivity.
3. Unconditional factor dispatch:
  - `deg_R = 0` bundled `BiPoly`: `un4` (`≤ 10^12`),
  - `contactDeriv F ≠ 0`: `F^2 ∣ Q` + `Res_R(F, contactDeriv F)` (`≤ 3 · 10^12`),
  - `deg_R = 1, F ∈ ker(D)`: `deg1_factor_card_le` (`q₀ = 1`, Tables 1 & 4),
  - `deg_R = 2, F ∈ ker(D), f₁ = 0`: Frobenius descent (`uBP8`) to `q₀ = 2`,
  - `deg_R = 2, F ∈ ker(D), f₁ ≠ 0`: `uAsw` (Tables 2, 3, 2A, 2B).
4. Combines `lineExactAgreementBound_6401` (`mcaCap = 18.4 · 10^18`) with `scalarListBound_6401`
  (`listCap = 10^7`) via `protocolClaim6401_of_lineAndList` to produce
  `ProtocolClaim 6401 78633206 268435456`.
-/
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
lemma u7W {F:ContactPoly (Polynomial Fld)}
  (hirr:Irreducible F) (hdeg:1≤F.natDegree):
  Irreducible (liftCRat F):=by
 classical
 let alg:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have halg_inj:Function.Injective alg:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have hlift_inj:Function.Injective (liftCRat (F:=Fld)):=
  Polynomial.map_injective _ (Polynomial.map_injective _ (Polynomial.map_injective _ halg_inj))
 have hF_prime:Prime F:=UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
 have hclear: ∀ R:ContactPoly (RatFunc Fld),
   ∃ (d:Polynomial Fld) (R':ContactPoly (Polynomial Fld)),d≠0∧cC (alg d)*R=liftCRat R':=by
  intro R
  let coords:Finset (ℕ × ℕ × ℕ):=
   R.support.biUnion fun k=> (R.coeff k).support.biUnion fun j=>
    ((R.coeff k).coeff j).support.image fun i=> (k,j,i)
  have hsurj: ∀ c:ℕ × ℕ × ℕ,∃ (n d:Polynomial Fld),d≠0 ∧
    alg d*(((R.coeff c.1).coeff c.2.1).coeff c.2.2)=alg n:=fun c=> by
   obtain ⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial Fld)) (((R.coeff c.1).coeff c.2.1).coeff c.2.2)
   exact ⟨n,d,nonZeroDivisors.ne_zero d.2,by simpa [mul_comm] using hd⟩
  choose nC dC hdC_ne hndC using hsurj
  let d:Polynomial Fld:= ∏ c∈coords,dC c
  have hd_ne:d≠0:=Finset.prod_ne_zero_iff.mpr fun c _=> hdC_ne c
  have hnum: ∀ k j i,∃ p:Polynomial Fld,alg d*(((R.coeff k).coeff j).coeff i)=alg p:=by
   intro k j i
   by_cases hnz:((R.coeff k).coeff j).coeff i=0
   ·exact ⟨0,by simp[hnz]⟩
   ·have hmem:(k,j,i)∈coords:=by
     simp only[coords,Finset.mem_biUnion,Finset.mem_image,Polynomial.mem_support_iff,Prod.mk.injEq]
     exact ⟨k,fun h=> hnz (by simp[h]),j,fun h=> hnz (by simp[h]),i,hnz,rfl,rfl,rfl⟩
    refine ⟨(∏ c∈coords.erase (k,j,i),dC c)*nC (k,j,i), ?_⟩
    have hd_eq:d=(∏ c∈coords.erase (k,j,i),dC c)*dC (k,j,i):=
     (Finset.mul_prod_erase coords dC hmem).symm.trans (mul_comm _ _)
    rw[hd_eq,map_mul,map_mul,mul_assoc,hndC (k,j,i)]
  choose pC hpC using hnum
  let R':ContactPoly (Polynomial Fld):=
   ∑ k∈R.support,Polynomial.monomial k (∑ j∈(R.coeff k).support,
    Polynomial.monomial j (∑ i∈((R.coeff k).coeff j).support,Polynomial.monomial i (pC k j i)))
  refine ⟨d,R',hd_ne, ?_⟩
  apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
  have hL:(((cC (alg d)*R).coeff k).coeff j).coeff i=alg d*(((R.coeff k).coeff j).coeff i):=by
   unfold cC;simp[Polynomial.coeff_C_mul]
  rw[hL,hpC k j i]
  have hR:(((liftCRat R').coeff k).coeff j).coeff i=alg (((R'.coeff k).coeff j).coeff i):=by
   dsimp only[alg];simp[liftCRat,liftBiRat]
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
       ·intro i' _ hne;simp[Polynomial.coeff_monomial,hne]
       ·intro h;exact absurd hi h
      ·rw[Finset.sum_eq_zero]
       ·apply halg_inj;rw[← hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hi),mul_zero]
       ·intro i' hi';simp[Polynomial.coeff_monomial,show i'≠i from fun h=> hi (h ▸ hi')]
     ·intro j' _ hne;simp[Polynomial.coeff_monomial,hne]
     ·intro h;exact absurd hj h
    ·rw[Finset.sum_eq_zero]
     ·rw[Polynomial.coeff_zero];apply halg_inj
      rw[← hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hj),Polynomial.coeff_zero,mul_zero]
     ·intro j' hj';simp[Polynomial.coeff_monomial,show j'≠j from fun h=> hj (h ▸ hj')]
   ·intro k' _ hne;simp[Polynomial.coeff_monomial,hne]
   ·intro h;exact absurd hk h
  ·rw[Finset.sum_eq_zero]
   ·rw[Polynomial.coeff_zero,Polynomial.coeff_zero];apply halg_inj
    rw[← hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hk),Polynomial.coeff_zero,Polynomial.coeff_zero,mul_zero]
   ·intro k' hk';simp[Polynomial.coeff_monomial,show k'≠k from fun h=> hk (h ▸ hk')]
 refine ⟨?_, ?_⟩
 ·intro hu
  have h0:=Polynomial.natDegree_eq_zero_of_isUnit hu
  have h1:(liftCRat F).natDegree=F.natDegree:=
   Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ (Polynomial.map_injective _ halg_inj)) F
  omega
 ·intro a b hab
  obtain ⟨da,A,hda,hA⟩:=hclear a
  obtain ⟨db,B,hdb,hB⟩:=hclear b
  have hprod_rat:liftCRat (cC (da*db)*F)=liftCRat (A*B):=by
   rw[map_mul,map_mul,← hA,← hB,show liftCRat (cC (da*db))=cC (alg da)*cC (alg db) by
    dsimp only[alg];unfold liftCRat liftBiRat cC;simp[map_mul,Polynomial.map_C]]
   rw[hab];ring
  have hprod:cC (da*db)*F=A*B:=hlift_inj hprod_rat
  have hunit_of_dvd: ∀ (d1:Polynomial Fld) (X1 Y1:ContactPoly (Polynomial Fld)) (y1:ContactPoly (RatFunc Fld)),
    d1≠0→cC (alg d1)*y1=liftCRat Y1→cC (da*db)*F=X1*Y1→F∣X1 →
    IsUnit y1:=by
   intro d1 X1 Y1 y1 hd1 hy1 heq ⟨U,hU⟩
   rw[hU] at heq
   have hcancel:cC (da*db)=U*Y1:=mul_left_cancel₀ hirr.ne_zero (by
    calc
     F*cC (da*db)=cC (da*db)*F:=by ring
     _=F*U*Y1:=heq
     _=F*(U*Y1):=by ring)
   have hlift_c:=congrArg liftCRat hcancel
   rw[map_mul,← hy1] at hlift_c
   have hc_eq:liftCRat (cC (da*db))=cC (alg (da*db)):=by
    dsimp only[alg];unfold liftCRat liftBiRat cC;simp[Polynomial.map_C]
   rw[hc_eq] at hlift_c
   have hu_d:IsUnit (cC (alg (da*db)):ContactPoly (RatFunc Fld)):=by
    have hne:alg (da*db)≠0:=fun h0=> mul_ne_zero hda hdb (halg_inj (h0.trans (map_zero alg).symm))
    exact Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hne)))
   rcases hu_d with ⟨u,hu⟩
   refine isUnit_iff_exists_inv.mpr ⟨liftCRat U*cC (alg d1)*(u⁻¹:_), ?_⟩
   calc
    y1*(liftCRat U*cC (alg d1)*(u⁻¹:_))
     = (liftCRat U*(cC (alg d1)*y1))*(u⁻¹:_):=by ring
    _=cC (alg (da*db))*(u⁻¹:_):=by rw[← hlift_c]
    _=(u:_)*(u⁻¹:_):=by rw[hu]
    _=1:=Units.mul_inv u
  have hF_dvd_AB:F∣A*B:=⟨cC (da*db),by rw[← hprod];ring⟩
  rcases hF_prime.dvd_or_dvd hF_dvd_AB with hFA | hFB
  ·right;exact hunit_of_dvd db A B b hdb hB hprod hFA
  ·left;exact hunit_of_dvd da B A a hda hA (hprod.trans (by ring)) hFB
lemma uCAv (F:ContactPoly (Polynomial Fld)) (z:Fld):
  ubu (contactDeriv F) z=contactDeriv (ubu F z):=by
 apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
 have hev: ∀ (Q:ContactPoly (Polynomial Fld)) k' j' i',
   (((ubu Q z).coeff k').coeff j').coeff i'=((((Q.coeff k').coeff j').coeff i').eval z):=by
  intro Q k' j' i'
  unfold ubu
  simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom]
 rw[hev,uhv,uhv,Polynomial.coeff_add,Polynomial.coeff_add,
  Polynomial.coeff_add,Polynomial.coeff_add,coeff_dXBi,coeff_dXBi,
  Polynomial.coeff_derivative,Polynomial.coeff_derivative,Polynomial.eval_add]
 have h1:((((F.coeff k).coeff j).coeff (i+1))*(((i:ℕ):Polynomial Fld)+1)).eval z =
   (((ubu F z).coeff k).coeff j).coeff (i+1)*((i:Fld)+1):=by
  rw[Polynomial.eval_mul,hev]
  simp only[Polynomial.eval_add,Polynomial.eval_natCast,Polynomial.eval_one]
 refine congrArg₂ (· + ·) h1 ?_
 cases k with
 | zero=> simp only[↓reduceIte,Polynomial.coeff_zero,Polynomial.eval_zero]
 | succ k'=>
   simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.succ_sub_one,Polynomial.coeff_derivative]
   have hC1:((j:ℕ):Polynomial (Polynomial Fld))+1=Polynomial.C (((j:ℕ):Polynomial Fld)+1):=by
    simp only[map_add,map_natCast,map_one]
   have hC2:((j:ℕ):Polynomial Fld)+1=Polynomial.C ((j:Fld)+1):=by
    simp only[map_add,map_natCast,map_one]
   rw[hC1,hC2,Polynomial.coeff_mul_C,Polynomial.coeff_mul_C,Polynomial.eval_mul,hev]
   simp only[Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_natCast,Polynomial.eval_one]
lemma uBkj {F:ContactPoly (Polynomial Fld)} {D:ℕ}
  (hD: ∀ k j i,(((F.coeff k).coeff j).coeff i).natDegree≤D) (k j i:ℕ):
  ((((contactDeriv F).coeff k).coeff j).coeff i).natDegree≤D:=by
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
    simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.succ_sub_one,Polynomial.coeff_derivative]
    rw[show ((j:ℕ):Polynomial (Polynomial Fld))+1=Polynomial.C (((j:ℕ):Polynomial Fld)+1) by simp,
     Polynomial.coeff_mul_C]
    exact Polynomial.natDegree_mul_le.trans (by
     have h1:(((j:ℕ):Polynomial Fld)+1).natDegree=0:=by
      rw[show ((j:ℕ):Polynomial Fld)+1=Polynomial.C ((j:Fld)+1) by simp]
      exact Polynomial.natDegree_C _
     rw[h1,add_zero];exact hD k' (j+1) i)
lemma uBkk (F G:ContactPoly (Polynomial Fld)) (dF dG D:ℕ)
  (hF: ∀ k j i,(((F.coeff k).coeff j).coeff i).natDegree≤D)
  (hG: ∀ k j i,(((G.coeff k).coeff j).coeff i).natDegree≤D) (j i:ℕ):
  ((((Polynomial.resultant F G dF dG).coeff j).coeff i).natDegree)≤(dF+dG)*D:=by
 have hmul: ∀ (A B:BiPoly (Polynomial Fld)) (DA DB:ℕ),
   (∀ j' i',((A.coeff j').coeff i').natDegree≤DA) →
   (∀ j' i',((B.coeff j').coeff i').natDegree≤DB) →
   ∀ j' i',(((A*B).coeff j').coeff i').natDegree≤DA+DB:=by
  intro A B DA DB hA hB j' i'
  rw[Polynomial.coeff_mul,udi]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun x _=> ?_)
  dsimp only[Function.comp_apply]
  exact ur6 (hA x.1) (hB x.2) i'
 have hprod: ∀ {ι:Type} (s:Finset ι) (f:ι→BiPoly (Polynomial Fld)),
   (∀ t∈s,∀ j' i',(((f t).coeff j').coeff i').natDegree≤D) →
   ∀ j' i',((((∏ t∈s,f t).coeff j').coeff i').natDegree)≤s.card*D:=by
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
 have hsmul: ∀ (u:ℤˣ) (p:BiPoly (Polynomial Fld)),
   (((u • p).coeff j).coeff i).natDegree≤((p.coeff j).coeff i).natDegree:=fun u p=> by
  rw[Units.smul_def]
  rcases Int.units_eq_one_or u with rfl | rfl
  ·simp only[Units.val_one,one_zsmul,le_refl]
  ·simp only[Units.val_neg,Units.val_one,neg_zsmul,one_zsmul,Polynomial.coeff_neg,Polynomial.natDegree_neg,le_refl]
 refine (hsmul _ _).trans ?_
 refine (hprod Finset.univ (fun t=> Polynomial.sylvester F G dF dG (σ t) t) (fun t _ j' i'=> ?_) j i).trans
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
local notation "Tri" => BiPoly (Polynomial Fld)
abbrev A:ℕ:=1476980
abbrev ut3:=ubx.ufs
def uhQ (q B H:ℕ):ℚ:=
 let theta:ℚ:=((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)
 let psi:ℚ:=1+(2*(wY:ℚ)-1)*(2*(B:ℚ)-1)+2*((B-(2*wY+1):ℕ):ℚ)
 (2*(B:ℚ)-1)*(H:ℚ)+theta*((q:ℚ)*(B:ℚ)+(H:ℚ)*psi) +
  (q:ℚ)*((N-wY-1:ℕ):ℚ)*(B:ℚ)
lemma uAGy (q B H:ℕ):
  ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY+1) ≤
   max (H:ℚ) (uhQ q B H):=by
 rcases Nat.eq_zero_or_pos B with rfl | hB
 ·rw[ordinaryUnifiedPowerFactorAtOrHeight_zero]
  exact le_max_left _ _
 ·rw[ordinaryUnifiedPowerFactorAtOrHeight_of_pos N wY q B H A (wY+1) hB]
  rw[ordinaryUnifiedPowerFactorAt_succ_eq N wY q B H A (by norm_num[wY,A]) (by norm_num[N,A])]
  have heq:ordinaryUnifiedPowerFactorRaw (((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) N wY q B H =
    uhQ q B H:=by
   unfold ordinaryUnifiedPowerFactorRaw uhQ ordinaryPsi
   have hsub:B-2*wY-1=B-(2*wY+1):=by omega
   have hB1:1≤2*B:=by omega
   have hw1:1≤2*wY:=by norm_num[wY]
   rw[hsub]
   push_cast
   rw[Nat.cast_sub hB1,Nat.cast_sub hw1]
   push_cast
   ring
  rw[heq]
  exact le_max_right _ _
theorem un4
  (u₀ u₁:Idx→Fld) (q:ℕ) (hq:1≤q)
  (R:Tri) (B H:ℕ) (hR:R≠0) (hB:R.natDegree≤B)
  (hH: ∀ j a,((R.coeff j).coeff a).natDegree≤H)
  (Vs:Finset Fld) (P:Fld→Fld[X]) (Az:Fld→Finset Idx)
  (hP: ∀ z∈Vs,(P z).natDegree≤wY)
  (hcurve: ∀ z∈Vs,triEval R z (P z)=0)
  (hcard: ∀ z∈Vs,A≤(Az z).card)
  (hmatch: ∀ z∈Vs,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (hbad: ∀ z∈Vs,ut3 u₀ u₁ (Az z)):
  (Vs.card:ℚ)≤max (H:ℚ) (uhQ q B H):=by
 let dom:Fin BinaryIRSProfile.domainSize ↪ Fld:=BinaryIRSProfile.domain
 let u₀':Fin BinaryIRSProfile.domainSize→Fld:=u₀
 let u₁':Fin BinaryIRSProfile.domainSize→Fld:=u₁
 let values:Fin (q+1)→Fin BinaryIRSProfile.domainSize→Fld:=
  fun t=> if t.val=0 then u₀' else if t.val=q then u₁' else 0
 have hword: ∀ z:Fld,powerBatchedWord (ℓ:=q) values z=fun i=> u₀' i+z^q*u₁' i:=by
  intro z
  funext i
  unfold powerBatchedWord
  rw[Fin.sum_univ_succ]
  simp only[values,Fin.val_zero, ↓reduceIte,pow_zero,one_mul,Fin.val_succ,Nat.succ_ne_zero]
  congr 1
  let last:Fin q:=⟨q-1,by omega⟩
  rw[Finset.sum_eq_single last]
  ·have hval:last.val+1=q:=by dsimp[last];omega
   simp[hval]
  ·intro b _ hb
   have hne:b.val+1≠q:=by
    intro h;apply hb;exact Fin.ext (by dsimp[last];omega)
   simp[hne]
  ·intro h;exact absurd (Finset.mem_univ last) h
 have hQne:ulR R≠0:=uAZ8 hR
 have hdeg:(ulR R).degreeOf (some 0)≤B:=
  (uAcu R).trans hB
 have hht:MvPolynomial.CoeffNatDegreeLE (ulR R) H:=
  uAan R hH
 obtain ⟨ex,hexcard,hgood⟩:=ReedSolomon.exists_baseExceptional_ordinaryPowerEquation
  (n:=BinaryIRSProfile.domainSize) (ℓ:=q) dom values
  (ulR R) wY H B (wY+1) A
  hQne (by norm_num[wY]) (by norm_num[wY]) (by norm_num[wY,A]) hht hdeg
 have hsub:Vs ⊆ ex:=by
  intro z hz
  by_contra hzex
  have hPdeg:(P z).degree<(wY+1:ℕ):=by
   by_cases h0:P z=0
   ·simp[h0]
   ·exact (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm=>
     Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP z hz) (by omega))
  have hdiff:differentialSpecialization (challengeSpecialization (ulR R) z) (P z)=0:=by
   rw[uAc9]
   exact hcurve z hz
  have hagree:A≤(polynomialAgreementSet dom
    (powerBatchedWord (ℓ:=q) values z) (P z)).card:=by
   refine (hcard z hz).trans (Finset.card_le_card ?_)
   intro i hi
   exact (ReedSolomon.mem_polynomialAgreementSet dom
    (powerBatchedWord (ℓ:=q) values z) (P z) i).mpr (by rw[hword];exact hmatch z hz i hi)
  obtain ⟨Pvec,hPvec_deg,_,hPvec_ag⟩:=hgood z hzex (P z) hPdeg hdiff hagree
  apply hbad z hz
  refine ⟨Pvec 0,Pvec ⟨q,by omega⟩, ?_, ?_, ?_⟩
  ·exact uzz.u4u (hPvec_deg 0) le_rfl
  ·exact uzz.u4u (hPvec_deg ⟨q,by omega⟩) le_rfl
  ·intro i hi
   have hmem:(i:Fin BinaryIRSProfile.domainSize)∈polynomialAgreementSet dom
     (powerBatchedWord (ℓ:=q) values z) (P z):=
    (ReedSolomon.mem_polynomialAgreementSet dom
     (powerBatchedWord (ℓ:=q) values z) (P z) i).mpr (by rw[hword];exact hmatch z hz i hi)
   have hdom_eq: ∀ h,dom.trans ⟨RingHom.id Fld,h⟩=dom:=fun _=> by ext j;rfl
   have hval_eq:(fun t j=> (RingHom.id Fld) (values t j))=values:=rfl
   rw[hdom_eq,hval_eq] at hPvec_ag
   rw[hPvec_ag] at hmem
   have hmem':=(ReedSolomon.mem_commonCurveAgreementSet dom values Pvec i).mp hmem
   have h0:=hmem' 0
   have hq':=hmem' ⟨q,by omega⟩
   simp only[values,Fin.val_zero, ↓reduceIte,show q≠0 by omega] at h0 hq'
   exact ⟨h0,hq'⟩
 have hle:(Vs.card:ℚ)≤(ex.card:ℚ):=by exact_mod_cast Finset.card_le_card hsub
 have hexcard':(ex.card:ℚ)≤ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY+1):=by
  simpa only [show BinaryIRSProfile.domainSize=N from rfl] using hexcard
 exact hle.trans (hexcard'.trans (uAGy q B H))
abbrev quotCap:ℕ:=49_999_000_000_000_000
structure Ticket where
 m:ℕ
 s:ℕ
 tilt:ℕ
 height:ℕ
 weight:ℕ
 multiplier:ℕ
/-- The doubled tilt and the demand have matching parity. A hit of
positive order k contributes 4k-3 to the polar bound. -/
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
 decide (0<t.m∧3≤t.s∧198+t.s+2*t.m+t.weight/(wY-1)≤t.height∧
  t.weight+t.tilt*(2*upper-3*(wY-1))<t.demand*A ∧
  max (t.resultantHeight:ℚ) (uhQ 1 (t.degree upper) t.resultantHeight)≤quotCap)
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
 c.tickets.all (Ticket.valid c.upper)=true ∧
 (List.range (c.cutoff+1)).all (fun k=>decide (c.orderCost k≤c.ceiling))=true ∧
 (N:ℤ)*c.ceiling<c.base
instance (c:Interval):Decidable c.valid:=by
 unfold Interval.valid
 infer_instance
theorem le_cutoff {c:Interval} {t:Ticket} (ht:t∈c.tickets):t.m≤c.cutoff:=by
 unfold Interval.cutoff
 revert ht
 induction c.tickets with
 | nil=> simp
 | cons t' ts ih=>
  simp only[List.mem_cons,List.foldr_cons]
  rintro (rfl | hh)
  ·exact le_max_left _ _
  ·exact (ih hh).trans (le_max_right _ _)
theorem uBds (c:Interval) (k:ℕ):
  c.orderCost (min k c.cutoff)=c.orderCost k:=by
 unfold Interval.orderCost
 congr 1
 apply List.map_congr_left
 intro t ht
 have hl:=le_cutoff ht
 have hv:t.mu (min k c.cutoff)=t.mu k:=by
  unfold Ticket.mu
  rw[min_assoc,Nat.min_eq_right hl]
 have hm:t.mu k≤t.m:=Nat.sub_le _ _
 simp only[Ticket.orderCost,hv,show t.mu k-min k c.cutoff=t.mu k-k by omega]
theorem uDg3 {ι:Type*} [Fintype ι] (tickets:List Ticket) (k:ι→ℕ):
  (∑ i,(tickets.map (fun t=> (t.multiplier:ℤ)*t.orderCost (k i))).sum) =
  (tickets.map (fun t=> (t.multiplier:ℤ) * ↑(∑ i,t.orderCost (k i)))).sum:=by
 induction tickets with
 | nil=> simp
 | cons t ts ih=>
  simp only[List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih,Nat.cast_sum,Finset.mul_sum]
theorem uAuh {ι:Type*} [Fintype ι] (c:Interval) (hc:c.valid) (k:ι→ℕ)
  (hN:Fintype.card ι=N):
  ∃ t∈c.tickets,(↑(∑ i,t.orderCost (k i)):ℤ)<t.base c.lower:=by
 classical
 by_contra! hnone
 have per (i:ι) (_:i∈Finset.univ): c.orderCost (k i)≤c.ceiling:=by
  rw[← uBds c (k i)]
  exact of_decide_eq_true (List.all_eq_true.mp hc.2.1 _ (List.mem_range.mpr (by omega)))
 have tally:=Finset.sum_le_sum per
 rw[Finset.sum_const,Finset.card_univ,hN,nsmul_eq_mul] at tally
 have hcost:c.base ≤ ∑ i:ι,c.orderCost (k i):=by
  unfold Interval.base Interval.orderCost
  rw[uDg3]
  generalize c.tickets=ts at *
  induction ts with
  | nil=> simp
  | cons t ts ih=>
   simp only[List.map_cons,List.sum_cons]
   exact add_le_add (mul_le_mul_of_nonneg_left (hnone t (by simp)) (by positivity))
    (ih fun v hv=> hnone v (by simp[hv]))
 exact (not_lt_of_ge (hcost.trans tally)) hc.2.2
def uBBF:Interval:=⟨3145722,3414280,7388434824181404120,[⟨12,3,0,15994235,35447519,886293686⟩,⟨25,5,1,8261425,68689181,113706314⟩]⟩
theorem uC7a:uBBF.valid:=by decide +kernel
def uBBG:Interval:=⟨3414281,3687166,7320949299797783266,[⟨12,3,0,15994235,35447519,886143162⟩,⟨24,5,1,8612057,65189449,113856838⟩]⟩
theorem uC7l:uBBG.valid:=by decide +kernel
def uBBR:Interval:=⟨3687167,3966122,7261927270099255080,[⟨12,3,0,15838191,35447519,887661352⟩,⟨24,5,1,8657989,64631537,112338648⟩]⟩
theorem uC7w:uBBR.valid:=by decide +kernel
def uBBc:Interval:=⟨3966123,4249307,7327851940680220818,[⟨12,3,0,15685164,35447519,888387463⟩,⟨26,5,1,7938227,69973087,111612537⟩]⟩
theorem uC77:uBBc.valid:=by decide +kernel
def uBBn:Interval:=⟨4249308,4527698,7265477816758168412,[⟨12,3,0,15535064,35447519,889338942⟩,⟨26,5,1,7938227,69416305,110661058⟩]⟩
theorem uC8A:uBBn.valid:=by decide +kernel
def uBBq:Interval:=⟨4527699,4799526,7207925630061040533,[⟨12,3,0,15387811,35447519,890767759⟩,⟨26,5,1,7977237,68872649,109232241⟩]⟩
theorem uC8B:uBBq.valid:=by decide +kernel
def uBBr:Interval:=⟨4799527,5071149,7303174807380861680,[⟨13,3,0,14178273,38401479,911444520⟩,⟨21,4,1,10178011,53559603,88555480⟩]⟩
theorem uC8C:uBBr.valid:=by decide +kernel
def uBBs:Interval:=⟨5071150,5340752,7238291965531236580,[⟨13,3,0,14055516,38401479,914579876⟩,⟨21,4,1,10178011,53020397,85420124⟩]⟩
theorem uC8D:uBBs.valid:=by decide +kernel
def uBBt:Interval:=⟨5340753,5616245,6972720685239615216,[⟨12,3,0,15101522,35447519,902233947⟩,⟨25,5,1,8346379,64285251,97766053⟩]⟩
theorem uC8E:uBBt.valid:=by decide +kernel
def uBBu:Interval:=⟨5616246,5901978,6914704623392312100,[⟨12,3,0,14962336,35447519,903044578⟩,⟨25,5,1,8346379,63713785,96955422⟩]⟩
theorem uC8F:uBBu.valid:=by decide +kernel
def uBBH:Interval:=⟨5901979,6199901,6803695679610856744,[⟨12,3,0,14825692,35447519,904248966⟩,⟨24,5,1,8751341,60163979,95751034⟩]⟩
theorem uC7b:uBBH.valid:=by decide +kernel
def uBBI:Interval:=⟨6199902,6505313,6804744127621581180,[⟨12,3,0,14691521,35447519,905088468⟩,⟨25,5,1,8389514,62507115,94911532⟩]⟩
theorem uC7c:uBBI.valid:=by decide +kernel
def uBBJ:Interval:=⟨6505314,6809486,6747928367381365754,[⟨12,3,0,14691521,35447519,905040874⟩,⟨24,5,1,8751341,58944809,94959126⟩]⟩
theorem uC7d:uBBJ.valid:=by decide +kernel
def uBBK:Interval:=⟨6809487,7112858,6749436693834291712,[⟨12,3,0,14559756,35447519,905863424⟩,⟨25,5,1,8389514,61292025,94136576⟩]⟩
theorem uC7e:uBBK.valid:=by decide +kernel
def uBBL:Interval:=⟨7112859,7412916,7247439494547686808,[⟨13,3,0,13361406,38401479,905105834⟩,⟨26,5,1,8056419,63645869,94894166⟩]⟩
theorem uC7f:uBBL.valid:=by decide +kernel
def uBBM:Interval:=⟨7412917,7711613,6644679246180029490,[⟨12,3,0,14303193,35447519,907807510⟩,⟨25,5,1,8433098,60094515,92192490⟩]⟩
theorem uC7g:uBBM.valid:=by decide +kernel
def uBBN:Interval:=⟨7711614,8010327,6368644992397741449,[⟨12,3,0,14178273,35447519,923813981⟩,⟨22,4,1,9990105,50635207,76186019⟩]⟩
theorem uC7h:uBBN.valid:=by decide +kernel
def uBBO:Interval:=⟨8010328,8316294,6267940619257703512,[⟨12,3,0,14055516,35447519,927894156⟩,⟨21,4,1,10575859,47069313,72105844⟩]⟩
theorem uC7i:uBBO.valid:=by decide +kernel
def uBBP:Interval:=⟨8316295,8633011,6447689467385379619,[⟨12,3,0,13934866,35447519,919061053⟩,⟨25,5,1,8477137,58251719,80938947⟩]⟩
theorem uC7j:uBBP.valid:=by decide +kernel
def uBBQ:Interval:=⟨8633012,8960579,5368888494479344143,[⟨10,3,0,16153383,29539599,926433613⟩,⟨26,5,1,8137188,60550543,73566387⟩]⟩
theorem uC7k:uBBQ.valid:=by decide +kernel
def uBBS:Interval:=⟨8960580,9291961,5275877506556342840,[⟨10,3,0,15994235,29539599,927111898⟩,⟨25,5,1,8477137,56933819,72888102⟩]⟩
theorem uC7m:uBBS.valid:=by decide +kernel
def uBBT:Interval:=⟨9291962,9626335,5230075588701526044,[⟨10,3,0,15838191,29539599,928124764⟩,⟨25,5,1,8521638,56265071,71875236⟩]⟩
theorem uC7n:uBBT.valid:=by decide +kernel
def uBBU:Interval:=⟨9626336,9964413,6346285787360734220,[⟨12,3,0,13585031,35447519,920929894⟩,⟨26,5,1,8137188,58542875,79070106⟩]⟩
theorem uC7o:uBBU.valid:=by decide +kernel
def uBBV:Interval:=⟨9964414,10309189,6252982354271582392,[⟨12,3,0,13472291,35447519,921920522⟩,⟨25,5,1,8521638,54899363,78079478⟩]⟩
theorem uC7p:uBBV.valid:=by decide +kernel
def uBBW:Interval:=⟨10309190,10658571,6208027869844590463,[⟨12,3,0,13361406,35447519,922889247⟩,⟨25,5,1,8566609,54200599,77110753⟩]⟩
theorem uC7q:uBBW.valid:=by decide +kernel
def uBBX:Interval:=⟨10658572,11007683,4753274877789668144,[⟨10,3,0,15243322,29539599,947691958⟩,⟨19,3,1,13145024,35778615,52308042⟩]⟩
theorem uC7r:uBBX.valid:=by decide +kernel
def uBBY:Interval:=⟨11007684,11352778,4999902826562964198,[⟨10,3,0,15243322,29539599,940564766⟩,⟨25,5,1,8566609,52812185,59435234⟩]⟩
theorem uC7s:uBBY.valid:=by decide +kernel
def uBBZ:Interval:=⟨11352779,11713655,4914561691148418125,[⟨10,3,0,14962336,29539599,941900625⟩,⟨25,5,1,8612057,52090431,58099375⟩]⟩
theorem uC7t:uBBZ.valid:=by decide +kernel
def uBBa:Interval:=⟨11713656,12091419,4803636031249590563,[⟨10,3,0,14825692,29539599,942836551⟩,⟨23,5,1,9465763,45426983,57163449⟩]⟩
theorem uC7u:uBBa.valid:=by decide +kernel
def uBBb:Interval:=⟨12091420,12487812,4762625932066320185,[⟨10,3,0,14691521,29539599,943324913⟩,⟨23,5,1,9465763,44634197,56675087⟩]⟩
theorem uC7v:uBBb.valid:=by decide +kernel
def uBBd:Interval:=⟨12487813,12903751,4723858633152060024,[⟨10,3,0,14559756,29539599,944114242⟩,⟨23,5,1,9521282,43802319,55885758⟩]⟩
theorem uC7x:uBBd.valid:=by decide +kernel
def uBBe:Interval:=⟨12903752,13326895,4751024383662605880,[⟨10,3,0,14430335,29539599,944136810⟩,⟨25,5,1,8657989,48863951,55863190⟩]⟩
theorem uC7y:uBBe.valid:=by decide +kernel
def uBBf:Interval:=⟨13326896,13732673,4712825793325887912,[⟨10,3,0,14303193,29539599,944893366⟩,⟨25,5,1,8704415,48052395,55106634⟩]⟩
theorem uC7z:uBBf.valid:=by decide +kernel
def uBBg:Interval:=⟨13732674,14126296,3991805499081103230,[⟨9,3,0,15243322,26585639,959304070⟩,⟨22,4,1,10786679,38403269,40695930⟩]⟩
theorem uC70:uBBg.valid:=by decide +kernel
def uBBh:Interval:=⟨14126297,14570609,3948932938675758160,[⟨9,3,0,15101522,26585639,963051480⟩,⟨22,4,1,10858832,37514643,36948520⟩]⟩
theorem uC71:uBBh.valid:=by decide +kernel
def uBBi:Interval:=⟨14570610,15052689,4471968408707276762,[⟨10,3,0,13816269,29539599,956055519⟩,⟨23,5,1,9634298,39504443,43944481⟩]⟩
theorem uC72:uBBi.valid:=by decide +kernel
def uBBj:Interval:=⟨15052690,15566358,4374733409600609309,[⟨10,3,0,13585031,29539599,957129821⟩,⟨22,5,1,10177945,35523145,42870179⟩]⟩
theorem uC73:uBBj.valid:=by decide +kernel
def uBBk:Interval:=⟨15566359,16094270,3749789972419090793,[⟨9,3,0,14430335,26585639,963826869⟩,⟨20,5,1,11392196,28559401,36173131⟩]⟩
theorem uC74:uBBk.valid:=by decide +kernel
def uBBl:Interval:=⟨16094271,16656951,3696490337788537392,[⟨9,3,0,14303193,26585639,964549552⟩,⟨19,5,1,12160231,24480079,35450448⟩]⟩
theorem uC75:uBBl.valid:=by decide +kernel
def uBBm:Interval:=⟨16656952,17189347,3679614170156324652,[⟨9,3,0,14055516,26585639,973128573⟩,⟨22,4,1,11234580,32277167,26871427⟩]⟩
theorem uC76:uBBm.valid:=by decide +kernel
def uBBo:Interval:=⟨17189348,18177645,2696486465145381702,[⟨7,4,0,14055450,20677719,982297243⟩,⟨20,5,1,11554367,24392651,17702757⟩]⟩
theorem uC78:uBBo.valid:=by decide +kernel
def uBBp:Interval:=⟨18177646,20693413,1936937200,[⟨6,4,0,13934800,17723759,1⟩]⟩
theorem uC79:uBBp.valid:=by decide +kernel
theorem uA0E (W:ℕ) (hlo:3*(wY-1)≤W) (hhi:W≤20693413):
  ∃ c:Interval,c.valid∧c.lower≤W∧W≤c.upper:=by
 norm_num[wY] at hlo
 by_cases cut20:W≤9291961
 ·by_cases cut10:W≤6199901
  ·by_cases cut5:W≤4799526
   ·by_cases cut2:W≤3966122
    ·by_cases cut1:W≤3687166
     ·by_cases cut0:W≤3414280
      ·exact ⟨uBBF,uC7a,by change 3145722≤W; omega,by change W≤3414280; omega⟩
      ·exact ⟨uBBG,uC7l,by change 3414281≤W; omega,by change W≤3687166; omega⟩
     ·exact ⟨uBBR,uC7w,by change 3687167≤W; omega,by change W≤3966122; omega⟩
    ·by_cases cut4:W≤4527698
     ·by_cases cut3:W≤4249307
      ·exact ⟨uBBc,uC77,by change 3966123≤W; omega,by change W≤4249307; omega⟩
      ·exact ⟨uBBn,uC8A,by change 4249308≤W; omega,by change W≤4527698; omega⟩
     ·exact ⟨uBBq,uC8B,by change 4527699≤W; omega,by change W≤4799526; omega⟩
   ·by_cases cut8:W≤5616245
    ·by_cases cut7:W≤5340752
     ·by_cases cut6:W≤5071149
      ·exact ⟨uBBr,uC8C,by change 4799527≤W; omega,by change W≤5071149; omega⟩
      ·exact ⟨uBBs,uC8D,by change 5071150≤W; omega,by change W≤5340752; omega⟩
     ·exact ⟨uBBt,uC8E,by change 5340753≤W; omega,by change W≤5616245; omega⟩
    ·by_cases cut9:W≤5901978
     ·exact ⟨uBBu,uC8F,by change 5616246≤W; omega,by change W≤5901978; omega⟩
     ·exact ⟨uBBH,uC7b,by change 5901979≤W; omega,by change W≤6199901; omega⟩
  ·by_cases cut15:W≤7711613
   ·by_cases cut13:W≤7112858
    ·by_cases cut12:W≤6809486
     ·by_cases cut11:W≤6505313
      ·exact ⟨uBBI,uC7c,by change 6199902≤W; omega,by change W≤6505313; omega⟩
      ·exact ⟨uBBJ,uC7d,by change 6505314≤W; omega,by change W≤6809486; omega⟩
     ·exact ⟨uBBK,uC7e,by change 6809487≤W; omega,by change W≤7112858; omega⟩
    ·by_cases cut14:W≤7412916
     ·exact ⟨uBBL,uC7f,by change 7112859≤W; omega,by change W≤7412916; omega⟩
     ·exact ⟨uBBM,uC7g,by change 7412917≤W; omega,by change W≤7711613; omega⟩
   ·by_cases cut18:W≤8633011
    ·by_cases cut17:W≤8316294
     ·by_cases cut16:W≤8010327
      ·exact ⟨uBBN,uC7h,by change 7711614≤W; omega,by change W≤8010327; omega⟩
      ·exact ⟨uBBO,uC7i,by change 8010328≤W; omega,by change W≤8316294; omega⟩
     ·exact ⟨uBBP,uC7j,by change 8316295≤W; omega,by change W≤8633011; omega⟩
    ·by_cases cut19:W≤8960579
     ·exact ⟨uBBQ,uC7k,by change 8633012≤W; omega,by change W≤8960579; omega⟩
     ·exact ⟨uBBS,uC7m,by change 8960580≤W; omega,by change W≤9291961; omega⟩
 ·by_cases cut31:W≤13326895
  ·by_cases cut26:W≤11352778
   ·by_cases cut23:W≤10309189
    ·by_cases cut22:W≤9964413
     ·by_cases cut21:W≤9626335
      ·exact ⟨uBBT,uC7n,by change 9291962≤W; omega,by change W≤9626335; omega⟩
      ·exact ⟨uBBU,uC7o,by change 9626336≤W; omega,by change W≤9964413; omega⟩
     ·exact ⟨uBBV,uC7p,by change 9964414≤W; omega,by change W≤10309189; omega⟩
    ·by_cases cut25:W≤11007683
     ·by_cases cut24:W≤10658571
      ·exact ⟨uBBW,uC7q,by change 10309190≤W; omega,by change W≤10658571; omega⟩
      ·exact ⟨uBBX,uC7r,by change 10658572≤W; omega,by change W≤11007683; omega⟩
     ·exact ⟨uBBY,uC7s,by change 11007684≤W; omega,by change W≤11352778; omega⟩
   ·by_cases cut29:W≤12487812
    ·by_cases cut28:W≤12091419
     ·by_cases cut27:W≤11713655
      ·exact ⟨uBBZ,uC7t,by change 11352779≤W; omega,by change W≤11713655; omega⟩
      ·exact ⟨uBBa,uC7u,by change 11713656≤W; omega,by change W≤12091419; omega⟩
     ·exact ⟨uBBb,uC7v,by change 12091420≤W; omega,by change W≤12487812; omega⟩
    ·by_cases cut30:W≤12903751
     ·exact ⟨uBBd,uC7x,by change 12487813≤W; omega,by change W≤12903751; omega⟩
     ·exact ⟨uBBe,uC7y,by change 12903752≤W; omega,by change W≤13326895; omega⟩
  ·by_cases cut36:W≤15566358
   ·by_cases cut34:W≤14570609
    ·by_cases cut33:W≤14126296
     ·by_cases cut32:W≤13732673
      ·exact ⟨uBBf,uC7z,by change 13326896≤W; omega,by change W≤13732673; omega⟩
      ·exact ⟨uBBg,uC70,by change 13732674≤W; omega,by change W≤14126296; omega⟩
     ·exact ⟨uBBh,uC71,by change 14126297≤W; omega,by change W≤14570609; omega⟩
    ·by_cases cut35:W≤15052689
     ·exact ⟨uBBi,uC72,by change 14570610≤W; omega,by change W≤15052689; omega⟩
     ·exact ⟨uBBj,uC73,by change 15052690≤W; omega,by change W≤15566358; omega⟩
   ·by_cases cut39:W≤17189347
    ·by_cases cut38:W≤16656951
     ·by_cases cut37:W≤16094270
      ·exact ⟨uBBk,uC74,by change 15566359≤W; omega,by change W≤16094270; omega⟩
      ·exact ⟨uBBl,uC75,by change 16094271≤W; omega,by change W≤16656951; omega⟩
     ·exact ⟨uBBm,uC76,by change 16656952≤W; omega,by change W≤17189347; omega⟩
    ·by_cases cut40:W≤18177645
     ·exact ⟨uBBo,uC78,by change 17189348≤W; omega,by change W≤18177645; omega⟩
     ·exact ⟨uBBp,uC79,by change 18177646≤W; omega,by change W≤20693413; omega⟩
open unw ueS uck ucK
open ukq (localWeight)
open ucz uf8 urK
private theorem uAUF (W s:ℕ):
  gMoment wY W s≤ udw wY W s*(W/(wY-1)):=by
 unfold gMoment
 rw[←uAg0 _ _ _ (by decide)]
 calc
  (∑ e:KerDIdx wY W s,grade e.1) ≤ ∑ _e:KerDIdx wY W s,W/(wY-1):=
  Finset.sum_le_sum fun e _=> u7P _ _ _ (by decide) e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,u3u _ _ _ (by decide),Nat.cast_id]
private theorem local_cost (m s:ℕ):localMoment m s≤ rankKerD m s*(s+2*m):=by
 rw[←uAUn]
 calc
  (∑ e:LocalBasisIdx m s,localWeight e.1) ≤ ∑ _e:LocalBasisIdx m s,(s+2*m):=
  Finset.sum_le_sum fun e _=> uAUm _ _ e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,u3v,Nat.cast_id]
private theorem uAZW {E:Type*} [Fintype E] (μ k:E→ℕ)
  (W WF s T H:ℕ)
  (cG:1*(W/(wY-1))≤ T+1) (cF:1*((W-WF)/(wY-1))≤ T-H+1)
  (c₀: ∀ i,1*(s+2*μ i)≤ T+1) (c₁: ∀ i,1*(s-3+2*(μ i-k i))≤ T-H+1)
  (budget:(∑ i,(localSize (μ i) s 1 T-localSize (μ i-k i) (s-3) 1 (T-H))) <
   sourceSize wY W s 1 T-sourceSize wY (W-WF) (s-3) 1 (T-H)):
  (∑ i,Fintype.card (Seeds (μ i) s 1 T))+Fintype.card (Slots wY (W-WF) (s-3) 1 (T-H)) <
  Fintype.card (Slots wY W s 1 T)+(∑ i,Fintype.card (Seeds (μ i-k i) (s-3) 1 (T-H))):=by
 have dim₀ (i:E):=u7k (μ i) s 1 T (c₀ i)
 have dim₁ (i:E):=u7k (μ i-k i) (s-3) 1 (T-H) (c₁ i)
 simp_rw[←dim₀,←dim₁] at budget
 rw[Finset.sum_sub_distrib,←u25 _ _ _ _ _ (by decide) cG,
  ←u25 _ _ _ _ _ (by decide) cF] at budget
 apply Int.ofNat_lt.mp
 push_cast
 omega
private theorem fee60 (t:Ticket) (k H:ℕ) (ht:H≤t.height) (hh:H≤198):
 localSize (t.mu k) t.s 1 t.height-localSize (t.mu k-k) (t.s-3) 1 (t.height-H) ≤
 (t.orderCost k:ℤ)+((rankKerD t.m t.s:ℤ)+rankKerD t.m (t.s-3)*((198+(t.s-3)+2*t.m:ℕ):ℤ)):=by
 let μ:=t.mu k
 let a:=rankKerD (μ-k) (t.s-3)
 have μmax:μ≤t.m:=Nat.sub_le _ _
 have rle:a≤rankKerD μ t.s:=
  (u04 _ (Nat.sub_le _ _)).trans (uAHZ _ (Nat.sub_le _ _))
 have le:rankKerD μ t.s≤rankKerD t.m t.s:=u04 _ μmax
 -- Only the cofactor space pays for the height lost under multiplication.
 have amax:a≤rankKerD t.m (t.s-3):=
  u04 _ ((Nat.sub_le μ k).trans μmax)
 have pow:localMoment (μ-k) (t.s-3)+a*H≤rankKerD t.m (t.s-3)*(198+(t.s-3)+2*t.m):=by
  have h₁:t.s-3+2*(μ-k)+H≤198+(t.s-3)+2*t.m:=by omega
  have h₂:=Nat.mul_le_mul amax h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right (local_cost _ _) _).trans h₂
 have q:(t.orderCost k:ℤ)=(t.height:ℤ)*((rankKerD μ t.s:ℤ)-a):=by
  rw[Ticket.orderCost,←fmR_eq,←fmR_eq,Nat.cast_mul,Nat.cast_sub rle]
 have lc:(localMoment (μ-k) (t.s-3):ℤ)+a*H≤
  (rankKerD t.m (t.s-3):ℤ)*((198+(t.s-3)+2*t.m:ℕ):ℤ):=by exact_mod_cast pow
 have nn:(0:ℤ)≤localMoment μ t.s:=Int.natCast_nonneg _
 have na:(0:ℤ)≤a:=by positivity
 have rat:(rankKerD μ t.s:ℤ)≤rankKerD t.m t.s:=by exact_mod_cast le
 change localSize μ t.s 1 t.height-localSize (μ-k) (t.s-3) 1 (t.height-H)≤_
 unfold localSize
 rw[q,Nat.cast_sub ht]
 simp only[Nat.cast_one,one_mul]
 dsimp only[a] at lc na ⊢
 nlinarith only[lc,nn,na,rat]
private theorem uBV9 {ι:Type*} [Fintype ι] (t:Ticket) {lower W H:ℕ} (k:ι→ℕ)
 (hlo:lower≤W) (hN:Fintype.card ι=N) (ht:H≤t.height) (hh:H≤198)
 (h:(↑(∑ i,t.orderCost (k i)):ℤ)<t.base lower):
 (∑ i,(localSize (t.mu (k i)) t.s 1 t.height -
  localSize (t.mu (k i)-k i) (t.s-3) 1 (t.height-H))) <
 sourceSize wY t.weight t.s 1 t.height-sourceSize wY (t.weight-W) (t.s-3) 1 (t.height-H):=by
 have lc:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset ι))=>
  fee60 t (k i) H ht hh)
 simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,hN,nsmul_eq_mul] at lc
 apply lt_of_le_of_lt lc
 have v:udw wY (t.weight-W) (t.s-3)≤udw wY (t.weight-lower) (t.s-3):=
  u9M.uACd wY (t.s-3) (by decide) (Nat.sub_le_sub_left hlo _)
 have cm:(0:ℤ)≤gMoment wY (t.weight-W) (t.s-3):=by positivity
 have cf:((udw wY (t.weight-W) (t.s-3):ℤ)*((t.height-H:ℕ)+1)≤
  (udw wY (t.weight-lower) (t.s-3):ℤ)*(t.height+1)):=by
  exact_mod_cast Nat.mul_le_mul v (Nat.add_le_add_right (Nat.sub_le t.height H) 1)
 have gm:(gMoment wY t.weight t.s:ℤ)≤(udw wY t.weight t.s:ℤ)*↑(t.weight/(wY-1)):=by
  exact_mod_cast uAUF _ _
 unfold Ticket.base at h
 rw[←fmE_eq,←fmE_eq,←fmR_eq,←fmR_eq,Nat.cast_sum] at h
 unfold sourceSize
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
local notation "Tri" => BiPoly (Polynomial Fld)
theorem uAso (u₀ u₁:Idx→Fld) {W:ℕ}
  (f:KerDIdx wY W 3→Polynomial Fld)
  (F:ContactPoly (Polynomial Fld)) (hF:F = ∑ e,cC (f e)*ucS e.1)
  (hirr:Irreducible F) (hD:F.natDegree=3)
  (hW:wdeg wY F=W) (hZ:wYZ 1 F≤195)
  (k:Idx→ℕ)
  (hk: ∀ i:Idx,let L:= ∑ e,locC (f e) * udF (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ 1 i) e.1
   twOrdGE L (k i)∧∃ p q,p+q=k i∧twCoeff L p q≠0)
  (c:Interval) (t:Ticket) (ht:t.valid c.upper=true)
  (hlo:c.lower≤W) (hhi:W≤c.upper) (hWmin:3*(wY-1)≤W)
  (hs:(↑(∑ i,t.orderCost (k i)):ℤ)<t.base c.lower)
:
 ∃ R:Tri,R≠0∧R.natDegree≤t.degree c.upper∧
  (∀ j a,((R.coeff j).coeff a).natDegree≤t.resultantHeight) ∧
  ∀(z:Fld) (P:Fld[X]) (S:Finset Idx),P.natDegree≤wY→A≤S.card →
   (∀ i∈S,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
   evalContact (ubu F z) P=0 →
   triEval (upb.polar F) z P≠0 → triEval R z P=0:=by
 classical
 unfold Ticket.valid at ht
 obtain ⟨_,hdeg,cap,load,_⟩:=of_decide_eq_true ht
 let H:=mixed 1 F
 let μ (i:Idx):=t.mu (k i)
 let axis:=BinaryIRSProfile.domain
 let y:=linePow u₀ u₁ 1
 have seed:H≤198:=by have h:=uADo 1 F;dsimp[H];omega
 have ht:H≤t.height:=seed.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans cap)))
 have μle i:μ i≤t.m:=Nat.sub_le _ _
 have cG:1*(t.weight/(wY-1))≤t.height+1:=by omega
 have cF:1*((t.weight-W)/(wY-1))≤t.height-H+1:=by
  simp only[one_mul]
  exact (Nat.div_le_div_right (Nat.sub_le t.weight W)).trans (by omega)
 have c₀ i:1*(t.s+2*μ i)≤t.height+1:=by have:=μle i;omega
 have c₁ i:1*(t.s-3+2*(μ i-k i))≤t.height-H+1:=by have:=μle i;omega
 have dim:=uAZW μ k t.weight W t.s t.height H cG cF c₀ c₁
  (uBV9 t k hlo BinaryIRSProfile.card_index ht seed hs)
 have inv:contactDeriv F=0:=by
  rw[hF]
  suffices ∀s:Finset (KerDIdx wY W 3),contactDeriv (∑e∈s,cC (f e)*ucS e.1)=0 from this _
  intro s
  induction s using Finset.induction_on with
  | empty=> ext n j i;simp[uhv,coeff_dXBi]
  | insert a s ha ih=>rw[Finset.sum_insert ha,u37,ih,urS,
     uASp,uAcj,zero_mul,mul_zero,add_zero,add_zero]
 obtain ⟨u,v,_,_,proper,primary,_,gS,gW,gT⟩:=uACr.interpolate
  (β:=Fin 0) (ε:=Fin 0) (by decide:0< wY) hdeg ht μ k axis y
  (ugF u₀ u₁ 1) f F hF le_rfl hirr (by omega) inv
  (uzn.u7W hirr (by omega)) (fun i=> (hk i).1) (fun i=> (hk i).2)
  0 (fun z _=> funext fun j=> Fin.elim0 j)
  (by simpa only [hW,hD,Fintype.card_fin,add_zero] using dim)
 let G:=source 1 t.height u
 let R:=resultant F G 3 t.s
 rw[hD] at proper
 have weight:=uu4 F G wY W t.weight 3 t.s hW.le gW hWmin
 have degree:R.natDegree≤t.degree c.upper:=by
  apply (uAVb R wY (by decide)).trans
  apply Nat.div_le_div_right
  exact weight.trans (Nat.add_le_add_left (Nat.mul_le_mul_left t.s (Nat.sub_le_sub_right hhi _)) _)
 have hRZ:∀ j a,((R.coeff j).coeff a).natDegree≤t.resultantHeight:=by
  have rightCap:∀ j a b,(((G.coeff j).coeff a).coeff b).natDegree≤t.height:=by
   change mixed 1 G≤t.height at gT
   rw[ujW] at gT
   intro j a b
   by_cases zero:((G.coeff j).coeff a).coeff b=0
   ·simp[zero]
   exact (Nat.le_add_right _ _).trans (gT j a b zero)
  exact uAEf F G 3 t.s 198 t.height
   (fun j a b=> (unG hZ j a b).trans (by decide)) rightCap
 refine ⟨R,proper,degree,hRZ,?_⟩
 intro z P S deg many hit van nonzero
 have hv : (upb.polar (ubu F z)).eval P ≠ 0 := by
  rw [upb.special]
  exact nonzero
 have hdegz : (ubu F z).natDegree ≤ 3 :=
  (natDegree_map_le).trans hD.le
 have gap:(∑ i,if i∈S then 4*k i-3 else 0)≤2*W-3*(wY-1):=by
  refine upb.hit_bound BinaryIRSProfile.domain (fun i=> (linePow u₀ u₁ 1 i).eval z)
   S deg (fun i hi=> by simpa [udz] using hit i hi)
   (fun e=> (f e).eval z) (ubu F z) ?_ hdegz
   (uzR wY W F hW.le z) hWmin hv k
   (fun i=>u1H (BinaryIRSProfile.domain i) (linePow u₀ u₁ 1 i) f z (hk i).1)
  rw [hF,usp]
 have hbudget: t.weight<∑ i∈S,2*μ i:=by
  have pt (i:Idx): (if i∈S then t.demand else 0)≤
    (if i∈S then 2*μ i else 0)+t.tilt*(if i∈S then 4*k i-3 else 0):=by
   by_cases hi:i∈S
   ·simp only [if_pos hi]
    have q:=Nat.mul_le_mul_left t.tilt (show 4*min (k i) t.m-3≤4*k i-3 by omega)
    unfold μ Ticket.mu Ticket.demand
    omega
   ·simp[hi]
  have pts:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pt i)
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter,←Finset.sum_filter] at pts
  have fs:(Finset.univ:Finset Idx).filter (·∈S)=S:=by ext i;simp
  rw[fs,Finset.sum_const,smul_eq_mul,mul_comm] at pts
  have aa:=Nat.mul_le_mul_left t.demand many
  have bb:=Nat.mul_le_mul_left t.tilt (gap.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hhi) (3*(wY-1))))
  clear * - pts aa bb load
  omega
 have vanG:evalContact (ubu G z) P=0:=by
  by_contra no
  have ords (i:Idx) (hi:i∈S):(Polynomial.X-C (axis i))^(2*μ i)∣evalContact (ubu G z) P:=by
   apply fitted (axis i) (y i) z P f (decode (width 1 t.height) u) _ _ (primary i) (hF ▸ van)
   simpa only [y,axis,udz,pow_one] using hit i hi
  have le:=uxL axis S _ no _ ords
  have cap:=uy6 wY t.weight (by decide) (ubu G z) P deg (uzR _ _ _ gW z)
  exact (not_lt_of_ge (le.trans cap)) hbudget
 exact uxP F G 3 t.s hD.le gS (by omega) z P van vanG
theorem cubic
  (u₀ u₁:Idx→Fld) (F:ContactPoly (Polynomial Fld))
  (hirr:Irreducible F) (hD:contactDeriv F=0)
  (hdeg:F.natDegree=3) (hW:wdeg wY F≤20693413) (hZ:wYZ 1 F≤195)
  (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧ut3 u₀ u₁ (Az z))
  (hmatch: ∀ z∈S,∀ i,i∈Az z ↔
   (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (hvan: ∀ z∈S,evalContact (ubu F z) (P z)=0):
  S.card≤50_000_100_000_000_000:=by
 let W:=wdeg wY F
 let f3:=F.coeff 3
 have hf3:f3≠0:=by
  have h1:f3=F.leadingCoeff:=by
   dsimp only[f3]
   rw[← hdeg,Polynomial.coeff_natDegree]
  rw[h1]
  exact Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
 have:CharP (Polynomial Fld) 2:=Polynomial.charP
 have:CharP (Polynomial (Polynomial Fld)) 2:=Polynomial.charP
 have hweight:=uxR (W:=W) (le_refl (wdeg wY F)) 3 hf3
 have hWmin:3*(wY-1)≤W:=by omega
 classical
 let zeros:=S.filter fun z=>triEval (upb.polar F) z (P z)=0
 let clean:=S.filter fun z=>triEval (upb.polar F) z (P z)≠0
 have liftMatch: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i:=
  fun z hz i hi=> (hmatch z hz i).mp hi
 have pNonzero : upb.polar F ≠ 0 :=
  upb.polar_ne F hirr hdeg hirr.prime
 have free:(zeros.card:ℚ)≤1000000000000:=by
  refine (un4 u₀ u₁ 1 le_rfl (upb.polar F) 38 390 pNonzero
    (upb.y_bound (B:=19) F hW (by decide)) (upb.seed_bound F hZ)
    zeros P Az (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).1) (fun z hz=>(Finset.mem_filter.mp hz).2)
    (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.1)
    (fun z hz i hi=> by simpa only [pow_one] using liftMatch z (Finset.mem_filter.mp hz).1 i hi)
    (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.2)).trans ?_
  unfold uhQ
  norm_num[N,wY,A]
 have hclean:(clean.card:ℚ)≤quotCap:=by
   obtain ⟨f,hF,_⟩:=(upr (wY:=wY) (W:=W) (s:=3) (by decide) F).mp
    ⟨hD,hdeg.le,le_rfl⟩
   let L (i:Idx):= ∑ e,locC (f e) * udF (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ 1 i) e.1
   let k (i:Idx):=exactTwOrd (L i)
   have hL (i:Idx):L i≠0:=u4m _ _ f (hF ▸ hirr.ne_zero)
   have hk (i:Idx):twOrdGE (L i) (k i)∧∃ p q,p+q=k i∧twCoeff (L i) p q≠0:=
    ⟨u5r (hL i),uyc (hL i)⟩
   obtain ⟨c,hc,hcl,hcu⟩:=uA0E W hWmin hW
   obtain ⟨t,ht,hs⟩:=uAuh c hc k BinaryIRSProfile.card_index
   have ht':=List.all_eq_true.mp hc.1 t ht
   obtain ⟨R,ne,deg,high,van⟩:=uAso u₀ u₁ f F hF hirr hdeg rfl (hZ.trans (by decide)) k hk c t ht'
    hcl hcu hWmin hs
   unfold Ticket.valid at ht'
   have cap:=(of_decide_eq_true ht').2.2.2.2
   exact (un4 u₀ u₁ 1 le_rfl R (t.degree c.upper) t.resultantHeight ne deg high
    clean P Az (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).1)
    (fun z hz=> by
     obtain ⟨hzS,hne⟩:=Finset.mem_filter.mp hz
     exact van z (P z) (Az z) (hP z hzS).1 (hP z hzS).2.1 (liftMatch z hzS) (hvan z hzS) hne)
    (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.1)
    (fun z hz i hi=>by simpa only [pow_one] using liftMatch z (Finset.mem_filter.mp hz).1 i hi)
    (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.2)).trans cap
 have hsub:S ⊆ clean ∪ zeros:=by
  intro z hz
  by_cases test:triEval (upb.polar F) z (P z)=0 <;> simp[clean,zeros,hz,test]
 have hsplit:=(Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
 have hzn:zeros.card≤1000000000000:=by exact_mod_cast free
 have hcleann:clean.card≤quotCap:=by exact_mod_cast hclean
 unfold quotCap at hcleann
 omega
