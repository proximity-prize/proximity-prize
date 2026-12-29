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
abbrev A:ℕ:=1476820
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
def cb75_0:Interval:=⟨3145722,3280001,7445312986321903272,[⟨12,3,0,16147350,35443679,886293686⟩,⟨25,5,1,8258339,68949899,113706314⟩]⟩
theorem cb75_0_ok:cb75_0.valid:=by decide +kernel
def cb75_1:Interval:=⟨3280002,3414280,7385675120782689960,[⟨12,3,0,15988261,35443679,886293686⟩,⟨25,5,1,8258339,68681341,113706314⟩]⟩
theorem cb75_1_ok:cb75_1.valid:=by decide +kernel
def cb75_2:Interval:=⟨3414281,3550723,7318214801043175304,[⟨12,3,0,15988261,35443679,886143162⟩,⟨24,5,1,8608840,65454815,113856838⟩]⟩
theorem cb75_2_ok:cb75_2.valid:=by decide +kernel
def cb75_3:Interval:=⟨3550724,3687166,7318214801043175304,[⟨12,3,0,15988261,35443679,886143162⟩,⟨24,5,1,8608840,65181929,113856838⟩]⟩
theorem cb75_3_ok:cb75_3.valid:=by decide +kernel
def cb75_4:Interval:=⟨3687167,3826644,7259215267423963872,[⟨12,3,0,15832276,35443679,887661352⟩,⟨24,5,1,8654756,64902973,112338648⟩]⟩
theorem cb75_4_ok:cb75_4.valid:=by decide +kernel
def cb75_5:Interval:=⟨3826645,3966122,7259215267423963872,[⟨12,3,0,15832276,35443679,887661352⟩,⟨24,5,1,8654756,64624017,112338648⟩]⟩
theorem cb75_5_ok:cb75_5.valid:=by decide +kernel
def cb75_6:Interval:=⟨3966123,4107715,7325114752755954837,[⟨12,3,0,15679305,35443679,888387463⟩,⟨26,5,1,7935262,70248111,111612537⟩]⟩
theorem cb75_6_ok:cb75_6.valid:=by decide +kernel
def cb75_7:Interval:=⟨4107716,4249307,7325114752755954837,[⟨12,3,0,15679305,35443679,888387463⟩,⟨26,5,1,7935262,69964927,111612537⟩]⟩
theorem cb75_7_ok:cb75_7.valid:=by decide +kernel
def cb75_8:Interval:=⟨4249308,4388503,7319209010233219258,[⟨12,3,0,15679305,35443679,889338942⟩,⟨26,5,1,7935262,69686535,110661058⟩]⟩
theorem cb75_8_ok:cb75_8.valid:=by decide +kernel
def cb75_9:Interval:=⟨4388504,4527698,7262764278177303220,[⟨12,3,0,15529262,35443679,889338942⟩,⟨26,5,1,7935262,69408145,110661058⟩]⟩
theorem cb75_9_ok:cb75_9.valid:=by decide +kernel
def cb75_10:Interval:=⟨4527699,4663612,7253805058223517690,[⟨12,3,0,15529262,35443679,890767759⟩,⟨26,5,1,7935262,69136317,109232241⟩]⟩
theorem cb75_10_ok:cb75_10.valid:=by decide +kernel
def cb75_11:Interval:=⟨4663613,4799526,7205233512021003714,[⟨12,3,0,15382064,35443679,890767759⟩,⟨26,5,1,7974257,68864489,109232241⟩]⟩
theorem cb75_11_ok:cb75_11.valid:=by decide +kernel
def cb75_12:Interval:=⟨4799527,4935338,7357013340054952040,[⟨13,3,0,14297851,38397319,911444520⟩,⟨21,4,1,10174210,53824665,88555480⟩]⟩
theorem cb75_12_ok:cb75_12.valid:=by decide +kernel
def cb75_13:Interval:=⟨4935339,5071149,7300447378716609920,[⟨13,3,0,14172978,38397319,911444520⟩,⟨21,4,1,10174210,53553043,88555480⟩]⟩
theorem cb75_13_ok:cb75_13.valid:=by decide +kernel
def cb75_14:Interval:=⟨5071150,5205951,7297786419988179864,[⟨13,3,0,14172978,38397319,914579876⟩,⟨21,4,1,10174210,53283439,85420124⟩]⟩
theorem cb75_14_ok:cb75_14.valid:=by decide +kernel
def cb75_15:Interval:=⟨5205952,5340752,7235588383781960032,[⟨13,3,0,14050266,38397319,914579876⟩,⟨21,4,1,10174210,53013837,85420124⟩]⟩
theorem cb75_15_ok:cb75_15.valid:=by decide +kernel
def cb75_16:Interval:=⟨5340753,5478499,6970116587748946494,[⟨12,3,0,15095882,35443679,902233947⟩,⟨25,5,1,8343262,64552903,97766053⟩]⟩
theorem cb75_16_ok:cb75_16.valid:=by decide +kernel
def cb75_17:Interval:=⟨5478500,5616245,6970116587748946494,[⟨12,3,0,15095882,35443679,902233947⟩,⟨25,5,1,8343262,64277411,97766053⟩]⟩
theorem cb75_17_ok:cb75_17.valid:=by decide +kernel
def cb75_18:Interval:=⟨5616246,5759112,6966501852776167328,[⟨12,3,0,15095882,35443679,903044578⟩,⟨25,5,1,8343262,63991677,96955422⟩]⟩
theorem cb75_18_ok:cb75_18.valid:=by decide +kernel
def cb75_19:Interval:=⟨5759113,5901978,6912122199955569360,[⟨12,3,0,14956748,35443679,903044578⟩,⟨25,5,1,8343262,63705945,96955422⟩]⟩
theorem cb75_19_ok:cb75_19.valid:=by decide +kernel
def cb75_20:Interval:=⟨5901979,6050940,6854625386533557960,[⟨12,3,0,14956748,35443679,904248966⟩,⟨24,5,1,8748072,60454381,95751034⟩]⟩
theorem cb75_20_ok:cb75_20.valid:=by decide +kernel
def cb75_21:Interval:=⟨6050941,6199901,6801154602294933486,[⟨12,3,0,14820155,35443679,904248966⟩,⟨24,5,1,8748072,60156459,95751034⟩]⟩
theorem cb75_21_ok:cb75_21.valid:=by decide +kernel
def cb75_22:Interval:=⟨6199902,6352607,6854760762745694800,[⟨12,3,0,14820155,35443679,905088468⟩,⟨25,5,1,8386381,62804687,94911532⟩]⟩
theorem cb75_22_ok:cb75_22.valid:=by decide +kernel
def cb75_23:Interval:=⟨6352608,6505313,6802202732078566320,[⟨12,3,0,14686034,35443679,905088468⟩,⟨25,5,1,8386381,62499275,94911532⟩]⟩
theorem cb75_23_ok:cb75_23.valid:=by decide +kernel
def cb75_24:Interval:=⟨6505314,6657400,6745408084726604852,[⟨12,3,0,14686034,35443679,905040874⟩,⟨24,5,1,8748072,59241461,94959126⟩]⟩
theorem cb75_24_ok:cb75_24.valid:=by decide +kernel
def cb75_25:Interval:=⟨6657401,6809486,6745408084726604852,[⟨12,3,0,14686034,35443679,905040874⟩,⟨24,5,1,8748072,58937289,94959126⟩]⟩
theorem cb75_25_ok:cb75_25.valid:=by decide +kernel
def cb75_26:Interval:=⟨6809487,6961172,6746916258329599488,[⟨12,3,0,14554319,35443679,905863424⟩,⟨25,5,1,8386381,61587557,94136576⟩]⟩
theorem cb75_26_ok:cb75_26.valid:=by decide +kernel
def cb75_27:Interval:=⟨6961173,7112858,6746916258329599488,[⟨12,3,0,14554319,35443679,905863424⟩,⟨25,5,1,8386381,61284185,94136576⟩]⟩
theorem cb75_27_ok:cb75_27.valid:=by decide +kernel
def cb75_28:Interval:=⟨7112859,7262887,7295697729041965688,[⟨13,3,0,13467259,38397319,905105834⟩,⟨26,5,1,8053410,63937767,94894166⟩]⟩
theorem cb75_28_ok:cb75_28.valid:=by decide +kernel
def cb75_29:Interval:=⟨7262888,7412916,7244732808895270192,[⟨13,3,0,13356416,38397319,905105834⟩,⟨26,5,1,8053410,63637709,94894166⟩]⟩
theorem cb75_29_ok:cb75_29.valid:=by decide +kernel
def cb75_30:Interval:=⟨7412917,7562265,6642197524996251130,[⟨12,3,0,14297851,35443679,907807510⟩,⟨25,5,1,8429948,60385371,92192490⟩]⟩
theorem cb75_30_ok:cb75_30.valid:=by decide +kernel
def cb75_31:Interval:=⟨7562266,7711613,6642197524996251130,[⟨12,3,0,14297851,35443679,907807510⟩,⟨25,5,1,8429948,60086675,92192490⟩]⟩
theorem cb75_31_ok:cb75_31.valid:=by decide +kernel
def cb75_32:Interval:=⟨7711614,7860970,6416217119196825515,[⟨12,3,0,14297851,35443679,923813981⟩,⟨22,4,1,9986373,50927041,76186019⟩]⟩
theorem cb75_32_ok:cb75_32.valid:=by decide +kernel
def cb75_33:Interval:=⟨7860971,8010327,6366266488929829686,[⟨12,3,0,14172978,35443679,923813981⟩,⟨22,4,1,9986373,50628327,76186019⟩]⟩
theorem cb75_33_ok:cb75_33.valid:=by decide +kernel
def cb75_34:Interval:=⟨8010328,8163311,6315868006967812416,[⟨12,3,0,14172978,35443679,927894156⟩,⟨21,4,1,10571909,47368719,72105844⟩]⟩
theorem cb75_34_ok:cb75_34.valid:=by decide +kernel
def cb75_35:Interval:=⟨8163312,8316294,6265599441947363312,[⟨12,3,0,14050266,35443679,927894156⟩,⟨21,4,1,10571909,47062753,72105844⟩]⟩
theorem cb75_35_ok:cb75_35.valid:=by decide +kernel
def cb75_36:Interval:=⟨8316295,8474653,6494266911308295255,[⟨12,3,0,14050266,35443679,919061053⟩,⟨25,5,1,8473971,58560595,80938947⟩]⟩
theorem cb75_36_ok:cb75_36.valid:=by decide +kernel
def cb75_37:Interval:=⟨8474654,8633011,6445281147442609444,[⟨12,3,0,13929661,35443679,919061053⟩,⟨25,5,1,8473971,58243879,80938947⟩]⟩
theorem cb75_37_ok:cb75_37.valid:=by decide +kernel
def cb75_38:Interval:=⟨8633012,8796795,5409399151988820682,[⟨10,3,0,16309637,29536399,926433613⟩,⟨26,5,1,8093578,60869951,73566387⟩]⟩
theorem cb75_38_ok:cb75_38.valid:=by decide +kernel
def cb75_39:Interval:=⟨8796796,8960579,5366883320556053922,[⟨10,3,0,16147350,29536399,926433613⟩,⟨26,5,1,8134149,60542383,73566387⟩]⟩
theorem cb75_39_ok:cb75_39.valid:=by decide +kernel
def cb75_40:Interval:=⟨8960580,9126270,5319329751294671574,[⟨10,3,0,16147350,29536399,927111898⟩,⟨25,5,1,8473971,57257361,72888102⟩]⟩
theorem cb75_40_ok:cb75_40.valid:=by decide +kernel
def cb75_41:Interval:=⟨9126271,9291961,5273906943740093008,[⟨10,3,0,15988261,29536399,927111898⟩,⟨25,5,1,8473971,56925979,72888102⟩]⟩
theorem cb75_41_ok:cb75_41.valid:=by decide +kernel
def cb75_42:Interval:=⟨9291962,9459148,5269044857265817364,[⟨10,3,0,15988261,29536399,928124764⟩,⟨25,5,1,8473971,56591605,71875236⟩]⟩
theorem cb75_42_ok:cb75_42.valid:=by decide +kernel
def cb75_43:Interval:=⟨9459149,9626335,5228122297227641764,[⟨10,3,0,15832276,29536399,928124764⟩,⟨25,5,1,8518455,56257231,71875236⟩]⟩
theorem cb75_43_ok:cb75_43.valid:=by decide +kernel
def cb75_44:Interval:=⟨9626336,9795374,6343915884418876370,[⟨12,3,0,13579958,35443679,920929894⟩,⟨26,5,1,8134149,58872793,79070106⟩]⟩
theorem cb75_44_ok:cb75_44.valid:=by decide +kernel
def cb75_45:Interval:=⟨9795375,9964413,6348593568035372972,[⟨12,3,0,13579958,35443679,920929894⟩,⟨26,5,1,8175129,58534715,79070106⟩]⟩
theorem cb75_45_ok:cb75_45.valid:=by decide +kernel
def cb75_46:Interval:=⟨9964414,10136801,6250646809829789546,[⟨12,3,0,13467259,35443679,921920522⟩,⟨25,5,1,8518455,55236299,78079478⟩]⟩
theorem cb75_46_ok:cb75_46.valid:=by decide +kernel
def cb75_47:Interval:=⟨10136802,10309189,6250646809829789546,[⟨12,3,0,13467259,35443679,921920522⟩,⟨25,5,1,8518455,54891523,78079478⟩]⟩
theorem cb75_47_ok:cb75_47.valid:=by decide +kernel
def cb75_48:Interval:=⟨10309190,10483880,6201733333472835789,[⟨12,3,0,13356416,35443679,922889247⟩,⟨25,5,1,8518455,54542141,77110753⟩]⟩
theorem cb75_48_ok:cb75_48.valid:=by decide +kernel
def cb75_49:Interval:=⟨10483881,10658571,6205709336471381003,[⟨12,3,0,13356416,35443679,922889247⟩,⟨25,5,1,8563409,54192759,77110753⟩]⟩
theorem cb75_49_ok:cb75_49.valid:=by decide +kernel
def cb75_50:Interval:=⟨10658572,10833127,4795983797229391648,[⟨10,3,0,15382064,29536399,947691958⟩,⟨19,3,1,13034570,36121807,52308042⟩]⟩
theorem cb75_50_ok:cb75_50.valid:=by decide +kernel
def cb75_51:Interval:=⟨10833128,11007683,4795983797229391648,[⟨10,3,0,15382064,29536399,947691958⟩,⟨19,3,1,13140114,35772695,52308042⟩]⟩
theorem cb75_51_ok:cb75_51.valid:=by decide +kernel
def cb75_52:Interval:=⟨11007684,11180231,4998035447834536494,[⟨10,3,0,15237629,29536399,940564766⟩,⟨25,5,1,8563409,53149439,59435234⟩]⟩
theorem cb75_52_ok:cb75_52.valid:=by decide +kernel
def cb75_53:Interval:=⟨11180232,11352778,4998035447834536494,[⟨10,3,0,15237629,29536399,940564766⟩,⟨25,5,1,8563409,52804345,59435234⟩]⟩
theorem cb75_53_ok:cb75_53.valid:=by decide +kernel
def cb75_54:Interval:=⟨11352779,11533217,4951292776020491250,[⟨10,3,0,15095882,29536399,941900625⟩,⟨25,5,1,8563409,52443467,58099375⟩]⟩
theorem cb75_54_ok:cb75_54.valid:=by decide +kernel
def cb75_55:Interval:=⟨11533218,11713655,4912726201389415000,[⟨10,3,0,14956748,29536399,941900625⟩,⟨25,5,1,8608840,52082591,58099375⟩]⟩
theorem cb75_55_ok:cb75_55.valid:=by decide +kernel
def cb75_56:Interval:=⟨11713656,11902537,4842279815722137490,[⟨10,3,0,14956748,29536399,942836551⟩,⟨23,5,1,9462227,45797547,57163449⟩]⟩
theorem cb75_56_ok:cb75_56.valid:=by decide +kernel
def cb75_57:Interval:=⟨11902538,12091419,4801841959877694823,[⟨10,3,0,14820155,29536399,942836551⟩,⟨23,5,1,9462227,45419783,57163449⟩]⟩
theorem cb75_57_ok:cb75_57.valid:=by decide +kernel
def cb75_58:Interval:=⟨12091420,12289616,4800574292214837444,[⟨10,3,0,14820155,29536399,943324913⟩,⟨23,5,1,9462227,45023389,56675087⟩]⟩
theorem cb75_58_ok:cb75_58.valid:=by decide +kernel
def cb75_59:Interval:=⟨12289617,12487812,4760847145474520765,[⟨10,3,0,14686034,29536399,943324913⟩,⟨23,5,1,9462227,44626997,56675087⟩]⟩
theorem cb75_59_ok:cb75_59.valid:=by decide +kernel
def cb75_60:Interval:=⟨12487813,12695782,4758765927228924148,[⟨10,3,0,14686034,29536399,944114242⟩,⟨23,5,1,9462227,44211057,55885758⟩]⟩
theorem cb75_60_ok:cb75_60.valid:=by decide +kernel
def cb75_61:Interval:=⟨12695783,12903751,4722094597331388100,[⟨10,3,0,14554319,29536399,944114242⟩,⟨23,5,1,9517726,43795119,55885758⟩]⟩
theorem cb75_61_ok:cb75_61.valid:=by decide +kernel
def cb75_62:Interval:=⟨12903752,13115323,4749249837509135220,[⟨10,3,0,14424945,29536399,944136810⟩,⟨25,5,1,8654756,49279255,55863190⟩]⟩
theorem cb75_62_ok:cb75_62.valid:=by decide +kernel
def cb75_63:Interval:=⟨13115324,13326895,4749249837509135220,[⟨10,3,0,14424945,29536399,944136810⟩,⟨25,5,1,8654756,48856111,55863190⟩]⟩
theorem cb75_63_ok:cb75_63.valid:=by decide +kernel
def cb75_64:Interval:=⟨13326896,13529784,4708564504082105636,[⟨10,3,0,14297851,29536399,944893366⟩,⟨25,5,1,8654756,48450333,55106634⟩]⟩
theorem cb75_64_ok:cb75_64.valid:=by decide +kernel
def cb75_65:Interval:=⟨13529785,13732673,4711065630202022852,[⟨10,3,0,14297851,29536399,944893366⟩,⟨25,5,1,8701164,48044555,55106634⟩]⟩
theorem cb75_65_ok:cb75_65.valid:=by decide +kernel
def cb75_66:Interval:=⟨13732674,13929485,4023911706069237720,[⟨9,3,0,15382064,26582759,959304070⟩,⟨22,4,1,10711476,38790011,40695930⟩]⟩
theorem cb75_66_ok:cb75_66.valid:=by decide +kernel
def cb75_67:Interval:=⟨13929486,14126296,3990314648595843150,[⟨9,3,0,15237629,26582759,959304070⟩,⟨22,4,1,10782650,38396389,40695930⟩]⟩
theorem cb75_67_ok:cb75_67.valid:=by decide +kernel
def cb75_68:Interval:=⟨14126297,14348453,3946245822486200240,[⟨9,3,0,15095882,26582759,963051480⟩,⟨22,4,1,10782650,37952075,36948520⟩]⟩
theorem cb75_68_ok:cb75_68.valid:=by decide +kernel
def cb75_69:Interval:=⟨14348454,14570609,3947458132114310760,[⟨9,3,0,15095882,26582759,963051480⟩,⟨22,4,1,10854777,37507763,36948520⟩]⟩
theorem cb75_69_ok:cb75_69.valid:=by decide +kernel
def cb75_70:Interval:=⟨14570610,14811649,4504930543846180621,[⟨10,3,0,13929661,29536399,956055519⟩,⟨23,5,1,9573880,39979323,43944481⟩]⟩
theorem cb75_70_ok:cb75_70.valid:=by decide +kernel
def cb75_71:Interval:=⟨14811650,15052689,4470298255335311494,[⟨10,3,0,13811109,29536399,956055519⟩,⟨23,5,1,9630700,39497243,43944481⟩]⟩
theorem cb75_71_ok:cb75_71.valid:=by decide +kernel
def cb75_72:Interval:=⟨15052690,15309524,4406676727962406722,[⟨10,3,0,13694558,29536399,957129821⟩,⟨22,5,1,10110751,36029933,42870179⟩]⟩
theorem cb75_72_ok:cb75_72.valid:=by decide +kernel
def cb75_73:Interval:=⟨15309525,15566358,4373099763202678796,[⟨10,3,0,13579958,29536399,957129821⟩,⟨22,5,1,10174144,35516265,42870179⟩]⟩
theorem cb75_73_ok:cb75_73.valid:=by decide +kernel
def cb75_74:Interval:=⟨15566359,15830314,3780685139876628667,[⟨9,3,0,14554319,26582759,963826869⟩,⟨20,5,1,11387941,29081073,36173131⟩]⟩
theorem cb75_74_ok:cb75_74.valid:=by decide +kernel
def cb75_75:Interval:=⟨15830315,16094270,3748389358302977113,[⟨9,3,0,14424945,26582759,963826869⟩,⟨20,5,1,11387941,28553161,36173131⟩]⟩
theorem cb75_75_ok:cb75_75.valid:=by decide +kernel
def cb75_76:Interval:=⟨16094271,16375611,3726860169028451952,[⟨9,3,0,14424945,26582759,964549552⟩,⟨19,5,1,12155689,25036839,35450448⟩]⟩
theorem cb75_76_ok:cb75_76.valid:=by decide +kernel
def cb75_77:Interval:=⟨16375612,16656951,3695109757691122960,[⟨9,3,0,14297851,26582759,964549552⟩,⟨19,5,1,12155689,24474159,35450448⟩]⟩
theorem cb75_77_ok:cb75_77.valid:=by decide +kernel
def cb75_78:Interval:=⟨16656952,17189347,3964885111197075312,[⟨9,4,0,12628752,26582759,938890188⟩,⟨21,5,1,10854711,29316647,61109812⟩]⟩
theorem cb75_78_ok:cb75_78.valid:=by decide +kernel
def cb75_79:Interval:=⟨17189348,17683496,2742173866409802321,[⟨7,4,0,14297785,20675479,982297243⟩,⟨20,5,1,11550051,25374709,17702757⟩]⟩
theorem cb75_79_ok:cb75_79.valid:=by decide +kernel
def cb75_80:Interval:=⟨17683497,18177645,2695479270619971306,[⟨7,4,0,14050200,20675479,982297243⟩,⟨20,5,1,11550051,24386411,17702757⟩]⟩
theorem cb75_80_ok:cb75_80.valid:=by decide +kernel
def cb75_81:Interval:=⟨18177646,20693413,1936213705,[⟨6,4,0,13929595,17721839,1⟩]⟩
theorem cb75_81_ok:cb75_81.valid:=by decide +kernel
theorem uA0E (W:ℕ) (hlo:3*(wY-1)≤W) (hhi:W≤20693413):
  ∃ c:Interval,c.valid∧c.lower≤W∧W≤c.upper:=by
 norm_num[wY] at hlo
 by_cases cut41:W≤9126270
 ·by_cases cut20:W≤5901978
  ·by_cases cut10:W≤4527698
   ·by_cases cut5:W≤3826644
    ·by_cases cut2:W≤3414280
     ·by_cases cut1:W≤3280001
      ·exact ⟨cb75_0,cb75_0_ok,by change 3145722≤W; omega,by change W≤3280001; omega⟩
      ·exact ⟨cb75_1,cb75_1_ok,by change 3280002≤W; omega,by change W≤3414280; omega⟩
     ·by_cases cut3:W≤3550723
      ·exact ⟨cb75_2,cb75_2_ok,by change 3414281≤W; omega,by change W≤3550723; omega⟩
      ·by_cases cut4:W≤3687166
       ·exact ⟨cb75_3,cb75_3_ok,by change 3550724≤W; omega,by change W≤3687166; omega⟩
       ·exact ⟨cb75_4,cb75_4_ok,by change 3687167≤W; omega,by change W≤3826644; omega⟩
    ·by_cases cut7:W≤4107715
     ·by_cases cut6:W≤3966122
      ·exact ⟨cb75_5,cb75_5_ok,by change 3826645≤W; omega,by change W≤3966122; omega⟩
      ·exact ⟨cb75_6,cb75_6_ok,by change 3966123≤W; omega,by change W≤4107715; omega⟩
     ·by_cases cut8:W≤4249307
      ·exact ⟨cb75_7,cb75_7_ok,by change 4107716≤W; omega,by change W≤4249307; omega⟩
      ·by_cases cut9:W≤4388503
       ·exact ⟨cb75_8,cb75_8_ok,by change 4249308≤W; omega,by change W≤4388503; omega⟩
       ·exact ⟨cb75_9,cb75_9_ok,by change 4388504≤W; omega,by change W≤4527698; omega⟩
   ·by_cases cut15:W≤5205951
    ·by_cases cut12:W≤4799526
     ·by_cases cut11:W≤4663612
      ·exact ⟨cb75_10,cb75_10_ok,by change 4527699≤W; omega,by change W≤4663612; omega⟩
      ·exact ⟨cb75_11,cb75_11_ok,by change 4663613≤W; omega,by change W≤4799526; omega⟩
     ·by_cases cut13:W≤4935338
      ·exact ⟨cb75_12,cb75_12_ok,by change 4799527≤W; omega,by change W≤4935338; omega⟩
      ·by_cases cut14:W≤5071149
       ·exact ⟨cb75_13,cb75_13_ok,by change 4935339≤W; omega,by change W≤5071149; omega⟩
       ·exact ⟨cb75_14,cb75_14_ok,by change 5071150≤W; omega,by change W≤5205951; omega⟩
    ·by_cases cut17:W≤5478499
     ·by_cases cut16:W≤5340752
      ·exact ⟨cb75_15,cb75_15_ok,by change 5205952≤W; omega,by change W≤5340752; omega⟩
      ·exact ⟨cb75_16,cb75_16_ok,by change 5340753≤W; omega,by change W≤5478499; omega⟩
     ·by_cases cut18:W≤5616245
      ·exact ⟨cb75_17,cb75_17_ok,by change 5478500≤W; omega,by change W≤5616245; omega⟩
      ·by_cases cut19:W≤5759112
       ·exact ⟨cb75_18,cb75_18_ok,by change 5616246≤W; omega,by change W≤5759112; omega⟩
       ·exact ⟨cb75_19,cb75_19_ok,by change 5759113≤W; omega,by change W≤5901978; omega⟩
  ·by_cases cut30:W≤7412916
   ·by_cases cut25:W≤6657400
    ·by_cases cut22:W≤6199901
     ·by_cases cut21:W≤6050940
      ·exact ⟨cb75_20,cb75_20_ok,by change 5901979≤W; omega,by change W≤6050940; omega⟩
      ·exact ⟨cb75_21,cb75_21_ok,by change 6050941≤W; omega,by change W≤6199901; omega⟩
     ·by_cases cut23:W≤6352607
      ·exact ⟨cb75_22,cb75_22_ok,by change 6199902≤W; omega,by change W≤6352607; omega⟩
      ·by_cases cut24:W≤6505313
       ·exact ⟨cb75_23,cb75_23_ok,by change 6352608≤W; omega,by change W≤6505313; omega⟩
       ·exact ⟨cb75_24,cb75_24_ok,by change 6505314≤W; omega,by change W≤6657400; omega⟩
    ·by_cases cut27:W≤6961172
     ·by_cases cut26:W≤6809486
      ·exact ⟨cb75_25,cb75_25_ok,by change 6657401≤W; omega,by change W≤6809486; omega⟩
      ·exact ⟨cb75_26,cb75_26_ok,by change 6809487≤W; omega,by change W≤6961172; omega⟩
     ·by_cases cut28:W≤7112858
      ·exact ⟨cb75_27,cb75_27_ok,by change 6961173≤W; omega,by change W≤7112858; omega⟩
      ·by_cases cut29:W≤7262887
       ·exact ⟨cb75_28,cb75_28_ok,by change 7112859≤W; omega,by change W≤7262887; omega⟩
       ·exact ⟨cb75_29,cb75_29_ok,by change 7262888≤W; omega,by change W≤7412916; omega⟩
   ·by_cases cut35:W≤8163311
    ·by_cases cut32:W≤7711613
     ·by_cases cut31:W≤7562265
      ·exact ⟨cb75_30,cb75_30_ok,by change 7412917≤W; omega,by change W≤7562265; omega⟩
      ·exact ⟨cb75_31,cb75_31_ok,by change 7562266≤W; omega,by change W≤7711613; omega⟩
     ·by_cases cut33:W≤7860970
      ·exact ⟨cb75_32,cb75_32_ok,by change 7711614≤W; omega,by change W≤7860970; omega⟩
      ·by_cases cut34:W≤8010327
       ·exact ⟨cb75_33,cb75_33_ok,by change 7860971≤W; omega,by change W≤8010327; omega⟩
       ·exact ⟨cb75_34,cb75_34_ok,by change 8010328≤W; omega,by change W≤8163311; omega⟩
    ·by_cases cut38:W≤8633011
     ·by_cases cut36:W≤8316294
      ·exact ⟨cb75_35,cb75_35_ok,by change 8163312≤W; omega,by change W≤8316294; omega⟩
      ·by_cases cut37:W≤8474653
       ·exact ⟨cb75_36,cb75_36_ok,by change 8316295≤W; omega,by change W≤8474653; omega⟩
       ·exact ⟨cb75_37,cb75_37_ok,by change 8474654≤W; omega,by change W≤8633011; omega⟩
     ·by_cases cut39:W≤8796795
      ·exact ⟨cb75_38,cb75_38_ok,by change 8633012≤W; omega,by change W≤8796795; omega⟩
      ·by_cases cut40:W≤8960579
       ·exact ⟨cb75_39,cb75_39_ok,by change 8796796≤W; omega,by change W≤8960579; omega⟩
       ·exact ⟨cb75_40,cb75_40_ok,by change 8960580≤W; omega,by change W≤9126270; omega⟩
 ·by_cases cut61:W≤12695782
  ·by_cases cut51:W≤10833127
   ·by_cases cut46:W≤9964413
    ·by_cases cut43:W≤9459148
     ·by_cases cut42:W≤9291961
      ·exact ⟨cb75_41,cb75_41_ok,by change 9126271≤W; omega,by change W≤9291961; omega⟩
      ·exact ⟨cb75_42,cb75_42_ok,by change 9291962≤W; omega,by change W≤9459148; omega⟩
     ·by_cases cut44:W≤9626335
      ·exact ⟨cb75_43,cb75_43_ok,by change 9459149≤W; omega,by change W≤9626335; omega⟩
      ·by_cases cut45:W≤9795374
       ·exact ⟨cb75_44,cb75_44_ok,by change 9626336≤W; omega,by change W≤9795374; omega⟩
       ·exact ⟨cb75_45,cb75_45_ok,by change 9795375≤W; omega,by change W≤9964413; omega⟩
    ·by_cases cut48:W≤10309189
     ·by_cases cut47:W≤10136801
      ·exact ⟨cb75_46,cb75_46_ok,by change 9964414≤W; omega,by change W≤10136801; omega⟩
      ·exact ⟨cb75_47,cb75_47_ok,by change 10136802≤W; omega,by change W≤10309189; omega⟩
     ·by_cases cut49:W≤10483880
      ·exact ⟨cb75_48,cb75_48_ok,by change 10309190≤W; omega,by change W≤10483880; omega⟩
      ·by_cases cut50:W≤10658571
       ·exact ⟨cb75_49,cb75_49_ok,by change 10483881≤W; omega,by change W≤10658571; omega⟩
       ·exact ⟨cb75_50,cb75_50_ok,by change 10658572≤W; omega,by change W≤10833127; omega⟩
   ·by_cases cut56:W≤11713655
    ·by_cases cut53:W≤11180231
     ·by_cases cut52:W≤11007683
      ·exact ⟨cb75_51,cb75_51_ok,by change 10833128≤W; omega,by change W≤11007683; omega⟩
      ·exact ⟨cb75_52,cb75_52_ok,by change 11007684≤W; omega,by change W≤11180231; omega⟩
     ·by_cases cut54:W≤11352778
      ·exact ⟨cb75_53,cb75_53_ok,by change 11180232≤W; omega,by change W≤11352778; omega⟩
      ·by_cases cut55:W≤11533217
       ·exact ⟨cb75_54,cb75_54_ok,by change 11352779≤W; omega,by change W≤11533217; omega⟩
       ·exact ⟨cb75_55,cb75_55_ok,by change 11533218≤W; omega,by change W≤11713655; omega⟩
    ·by_cases cut58:W≤12091419
     ·by_cases cut57:W≤11902537
      ·exact ⟨cb75_56,cb75_56_ok,by change 11713656≤W; omega,by change W≤11902537; omega⟩
      ·exact ⟨cb75_57,cb75_57_ok,by change 11902538≤W; omega,by change W≤12091419; omega⟩
     ·by_cases cut59:W≤12289616
      ·exact ⟨cb75_58,cb75_58_ok,by change 12091420≤W; omega,by change W≤12289616; omega⟩
      ·by_cases cut60:W≤12487812
       ·exact ⟨cb75_59,cb75_59_ok,by change 12289617≤W; omega,by change W≤12487812; omega⟩
       ·exact ⟨cb75_60,cb75_60_ok,by change 12487813≤W; omega,by change W≤12695782; omega⟩
  ·by_cases cut71:W≤14811649
   ·by_cases cut66:W≤13732673
    ·by_cases cut63:W≤13115323
     ·by_cases cut62:W≤12903751
      ·exact ⟨cb75_61,cb75_61_ok,by change 12695783≤W; omega,by change W≤12903751; omega⟩
      ·exact ⟨cb75_62,cb75_62_ok,by change 12903752≤W; omega,by change W≤13115323; omega⟩
     ·by_cases cut64:W≤13326895
      ·exact ⟨cb75_63,cb75_63_ok,by change 13115324≤W; omega,by change W≤13326895; omega⟩
      ·by_cases cut65:W≤13529784
       ·exact ⟨cb75_64,cb75_64_ok,by change 13326896≤W; omega,by change W≤13529784; omega⟩
       ·exact ⟨cb75_65,cb75_65_ok,by change 13529785≤W; omega,by change W≤13732673; omega⟩
    ·by_cases cut68:W≤14126296
     ·by_cases cut67:W≤13929485
      ·exact ⟨cb75_66,cb75_66_ok,by change 13732674≤W; omega,by change W≤13929485; omega⟩
      ·exact ⟨cb75_67,cb75_67_ok,by change 13929486≤W; omega,by change W≤14126296; omega⟩
     ·by_cases cut69:W≤14348453
      ·exact ⟨cb75_68,cb75_68_ok,by change 14126297≤W; omega,by change W≤14348453; omega⟩
      ·by_cases cut70:W≤14570609
       ·exact ⟨cb75_69,cb75_69_ok,by change 14348454≤W; omega,by change W≤14570609; omega⟩
       ·exact ⟨cb75_70,cb75_70_ok,by change 14570610≤W; omega,by change W≤14811649; omega⟩
   ·by_cases cut76:W≤16094270
    ·by_cases cut73:W≤15309524
     ·by_cases cut72:W≤15052689
      ·exact ⟨cb75_71,cb75_71_ok,by change 14811650≤W; omega,by change W≤15052689; omega⟩
      ·exact ⟨cb75_72,cb75_72_ok,by change 15052690≤W; omega,by change W≤15309524; omega⟩
     ·by_cases cut74:W≤15566358
      ·exact ⟨cb75_73,cb75_73_ok,by change 15309525≤W; omega,by change W≤15566358; omega⟩
      ·by_cases cut75:W≤15830314
       ·exact ⟨cb75_74,cb75_74_ok,by change 15566359≤W; omega,by change W≤15830314; omega⟩
       ·exact ⟨cb75_75,cb75_75_ok,by change 15830315≤W; omega,by change W≤16094270; omega⟩
    ·by_cases cut79:W≤17189347
     ·by_cases cut77:W≤16375611
      ·exact ⟨cb75_76,cb75_76_ok,by change 16094271≤W; omega,by change W≤16375611; omega⟩
      ·by_cases cut78:W≤16656951
       ·exact ⟨cb75_77,cb75_77_ok,by change 16375612≤W; omega,by change W≤16656951; omega⟩
       ·exact ⟨cb75_78,cb75_78_ok,by change 16656952≤W; omega,by change W≤17189347; omega⟩
     ·by_cases cut80:W≤17683496
      ·exact ⟨cb75_79,cb75_79_ok,by change 17189348≤W; omega,by change W≤17683496; omega⟩
      ·by_cases cut81:W≤18177645
       ·exact ⟨cb75_80,cb75_80_ok,by change 17683497≤W; omega,by change W≤18177645; omega⟩
       ·exact ⟨cb75_81,cb75_81_ok,by change 18177646≤W; omega,by change W≤20693413; omega⟩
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
