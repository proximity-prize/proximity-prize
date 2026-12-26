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
# Binary IRS Lower Track — 64.01 Master Theorem (`B6401Main`)
Assembles the unconditional char-2 beyond-Johnson `ker(D)` proof at score `64.01`
(`radius = 78633206 / 268435456`, `A = 1482831`, `D = wY = 1048575`, `N = 2^21`):
1. Global weighted `ker(D)` contact interpolation (`m₀ = 9, s₀ = 2, W₀ = 26690957, D_ZF = 3850`).
2. UFD factorization in `ContactPoly (Polynomial Fld)` with exact `wYZ` and `wdeg` additivity.
3. Unconditional factor dispatch:
  - `deg_R = 0` bundled `BiPoly`: `card_le_of_biPoly_pow` (`≤ 10^12`),
  - `contactDeriv F ≠ 0`: `F^2 ∣ Q` + `Res_R(F, contactDeriv F)` (`≤ 3 · 10^12`),
  - `deg_R = 1, F ∈ ker(D)`: `deg1_factor_card_le` (`q₀ = 1`, Tables 1 & 4),
  - `deg_R = 2, F ∈ ker(D), f₁ = 0`: Frobenius descent (`wYZ_frobenius_descent`) to `q₀ = 2`,
  - `deg_R = 2, F ∈ ker(D), f₁ ≠ 0`: `deg2_factor_card_le` (Tables 2, 3, 2A, 2B).
4. Combines `lineExactAgreementBound_6401` (`mcaCap = 18.4 · 10^18`) with `scalarListBound_6401`
  (`listCap = 10^7`) via `protocolClaim6401_of_lineAndList` to produce
  `ProtocolClaim 6401 78633206 268435456`.
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace B6401Main
open Polynomial B6401Params B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6401KerD2
open B6401SmallAlg B6401ResLineOrd B6401QuotBridge B6401PointSurplus
open B6401Table4Common B6401ListAndMCA B6401FactorBound
open ReedSolomon ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
lemma irreducible_liftCRat_of_irred {F:ContactPoly (Polynomial Fld)}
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
  dsimp only[R'];rw[finset_sum_coeff]
  by_cases hk:k∈R.support
  ·rw[Finset.sum_eq_single k]
   ·rw[Polynomial.coeff_monomial_same,finset_sum_coeff]
    by_cases hj:j∈(R.coeff k).support
    ·rw[Finset.sum_eq_single j]
     ·rw[Polynomial.coeff_monomial_same,finset_sum_coeff]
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
lemma evalZContact_contactDeriv (F:ContactPoly (Polynomial Fld)) (z:Fld):
  evalZContact (contactDeriv F) z=contactDeriv (evalZContact F z):=by
 apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
 have hev: ∀ (Q:ContactPoly (Polynomial Fld)) k' j' i',
   (((evalZContact Q z).coeff k').coeff j').coeff i'=((((Q.coeff k').coeff j').coeff i').eval z):=by
  intro Q k' j' i'
  unfold evalZContact
  simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom]
 rw[hev,coeff_contactDeriv,coeff_contactDeriv,Polynomial.coeff_add,Polynomial.coeff_add,
  Polynomial.coeff_add,Polynomial.coeff_add,coeff_dXBi,coeff_dXBi,
  Polynomial.coeff_derivative,Polynomial.coeff_derivative,Polynomial.eval_add]
 have h1:((((F.coeff k).coeff j).coeff (i+1))*(((i:ℕ):Polynomial Fld)+1)).eval z =
   (((evalZContact F z).coeff k).coeff j).coeff (i+1)*((i:Fld)+1):=by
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
lemma degZ_contactDeriv_le {F:ContactPoly (Polynomial Fld)} {D:ℕ}
  (hD: ∀ k j i,(((F.coeff k).coeff j).coeff i).natDegree≤D) (k j i:ℕ):
  ((((contactDeriv F).coeff k).coeff j).coeff i).natDegree≤D:=by
 rw[coeff_contactDeriv,Polynomial.coeff_add,Polynomial.coeff_add,coeff_dXBi,Polynomial.coeff_derivative]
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
lemma degZ_resultant_contact_le (F G:ContactPoly (Polynomial Fld)) (dF dG D:ℕ)
  (hF: ∀ k j i,(((F.coeff k).coeff j).coeff i).natDegree≤D)
  (hG: ∀ k j i,(((G.coeff k).coeff j).coeff i).natDegree≤D) (j i:ℕ):
  ((((Polynomial.resultant F G dF dG).coeff j).coeff i).natDegree)≤(dF+dG)*D:=by
 have hmul: ∀ (A B:BiPoly (Polynomial Fld)) (DA DB:ℕ),
   (∀ j' i',((A.coeff j').coeff i').natDegree≤DA) →
   (∀ j' i',((B.coeff j').coeff i').natDegree≤DB) →
   ∀ j' i',(((A*B).coeff j').coeff i').natDegree≤DA+DB:=by
  intro A B DA DB hA hB j' i'
  rw[Polynomial.coeff_mul,finset_sum_coeff]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun x _=> ?_)
  dsimp only[Function.comp_apply]
  exact degZ_mul_poly_le (hA x.1) (hB x.2) i'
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
 rw[Matrix.det_apply,finset_sum_coeff,finset_sum_coeff]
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
end B6401Main
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.B6410CubicCase
open Polynomial ReedSolomon PolynomialDifferential
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ListAndMCA BCHKSSubstitutionVanish
open B6410KerD3Orders B6402DimensionBudget B6401KerD2 B6401KerDOrders
open B6401PointSurplus B6401ResLineOrd B6401SmallAlg
open B6401FactorBound (card_evalZBiPoly_good_deg_le wdegBiDom_coeff_le_of_wdeg
 wdegBiDom_ge_natDegree_mul)
section
open B6407HybridP64 (linePow linePow_natDegree_le eval_linePow)
open P64Cofactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => BiPoly (Polynomial Fld)
abbrev A:ℕ:=1477460
abbrev BadOn6410:=B6407HybridP64.BadOn6407
def arklibBoundPowQ (q B H:ℕ):ℚ:=
 let theta:ℚ:=((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)
 let psi:ℚ:=1+(2*(wY:ℚ)-1)*(2*(B:ℚ)-1)+2*((B-(2*wY+1):ℕ):ℚ)
 (2*(B:ℚ)-1)*(H:ℚ)+theta*((q:ℚ)*(B:ℚ)+(H:ℚ)*psi) +
  (q:ℚ)*((N-wY-1:ℕ):ℚ)*(B:ℚ)
lemma ordinaryUnifiedPowerFactorAtOrHeight_le_pow (q B H:ℕ):
  ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY+1) ≤
   max (H:ℚ) (arklibBoundPowQ q B H):=by
 rcases Nat.eq_zero_or_pos B with rfl | hB
 ·rw[ordinaryUnifiedPowerFactorAtOrHeight_zero]
  exact le_max_left _ _
 ·rw[ordinaryUnifiedPowerFactorAtOrHeight_of_pos N wY q B H A (wY+1) hB]
  rw[ordinaryUnifiedPowerFactorAt_succ_eq N wY q B H A (by norm_num[wY,A]) (by norm_num[N,A])]
  have heq:ordinaryUnifiedPowerFactorRaw (((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ)) N wY q B H =
    arklibBoundPowQ q B H:=by
   unfold ordinaryUnifiedPowerFactorRaw arklibBoundPowQ ordinaryPsi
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
theorem card_le_of_biPoly_pow
  (u₀ u₁:Idx→Fld) (q:ℕ) (hq:1≤q)
  (R:Tri) (B H:ℕ) (hR:R≠0) (hB:R.natDegree≤B)
  (hH: ∀ j a,((R.coeff j).coeff a).natDegree≤H)
  (Vs:Finset Fld) (P:Fld→Fld[X]) (Az:Fld→Finset Idx)
  (hP: ∀ z∈Vs,(P z).natDegree≤wY)
  (hcurve: ∀ z∈Vs,triEval R z (P z)=0)
  (hcard: ∀ z∈Vs,A≤(Az z).card)
  (hmatch: ∀ z∈Vs,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (hbad: ∀ z∈Vs,BadOn6410 u₀ u₁ (Az z)):
  (Vs.card:ℚ)≤max (H:ℚ) (arklibBoundPowQ q B H):=by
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
 have hQne:biPolyToDiffPoly R≠0:=biPolyToDiffPoly_ne_zero hR
 have hdeg:(biPolyToDiffPoly R).degreeOf (some 0)≤B:=
  (degreeOf_biPolyToDiffPoly_le R).trans hB
 have hht:MvPolynomial.CoeffNatDegreeLE (biPolyToDiffPoly R) H:=
  coeffNatDegreeLE_biPolyToDiffPoly R hH
 obtain ⟨ex,hexcard,hgood⟩:=ReedSolomon.exists_baseExceptional_ordinaryPowerEquation
  (n:=BinaryIRSProfile.domainSize) (ℓ:=q) dom values
  (biPolyToDiffPoly R) wY H B (wY+1) A
  hQne (by norm_num[wY]) (by norm_num[wY]) (by norm_num[wY,A]) hht hdeg
 have hsub:Vs ⊆ ex:=by
  intro z hz
  by_contra hzex
  have hPdeg:(P z).degree<(wY+1:ℕ):=by
   by_cases h0:P z=0
   ·simp[h0]
   ·exact (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm=>
     Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP z hz) (by omega))
  have hdiff:differentialSpecialization (challengeSpecialization (biPolyToDiffPoly R) z) (P z)=0:=by
   rw[differentialSpecialization_biPolyToDiffPoly]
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
  ·exact P64Shorten.natDegree_le_of_degree_lt_nat (hPvec_deg 0) le_rfl
  ·exact P64Shorten.natDegree_le_of_degree_lt_nat (hPvec_deg ⟨q,by omega⟩) le_rfl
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
 exact hle.trans (hexcard'.trans (ordinaryUnifiedPowerFactorAtOrHeight_le_pow q B H))
abbrev quotCap:ℕ:=50_000_000_000_000_000
structure Ticket where
 m:ℕ
 s:ℕ
 tilt:ℕ
 height:ℕ
 weight:ℕ
 credit:ℕ
 multiplier:ℕ
def common65 (k:ℕ):ℕ:=min 3 (k-5)
def Ticket.used65 (t:Ticket) (k:ℕ):ℕ:=if t.credit=0 then 0 else common65 k
/-- Store twice the tilt so the intercept can have the same parity.
    An odd tilt allows an odd total demand.  At odd multiplicities both
    terms have the same residue, so the integer local order is exact. -/
def Ticket.demand (t:Ticket):ℕ:=2*t.m-t.tilt%2
def Ticket.mu (t:Ticket) (k:ℕ):ℕ:=
 t.m-(t.tilt%2+t.tilt*(cubicMultiplicity (min k t.m)-t.used65 (min k t.m)))/2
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
  t.weight+t.tilt*(upper-3*(wY-1))<t.demand*A+t.tilt*t.credit ∧
  max (t.resultantHeight:ℚ) (arklibBoundPowQ 1 (t.degree upper) t.resultantHeight)≤quotCap)
structure Interval where
 b:ℕ
 lower:ℕ
 upper:ℕ
 fit:ℕ
 mult:ℕ
 lead:ℕ
 floor:ℤ
 tickets:List Ticket
def Interval.cutoff (c:Interval):ℕ:=
 c.tickets.foldr (fun t n=> max t.m n) 0
def Interval.orderCost (c:Interval) (k:ℕ):ℤ:=
 (c.tickets.map (fun t=> (t.multiplier:ℤ)*t.orderCost k)).sum
def Interval.base (c:Interval):ℤ:=
 (c.tickets.map (fun t=> (t.multiplier:ℤ)*t.base c.lower)).sum
/-- At top degrees ten and twelve, use the polar fit constraint.
    The independent leading-coefficient inequality is retained. -/
def fitOrder67 (b k:ℕ):ℕ:=if b=5 ∨ b=6 then 4*k-3 else cubicMultiplicity k
def missOrder67 (b k:ℕ):ℕ:=if b=5 ∨ b=6 then 0 else leadingMultiplicity b k
def cap67 (b W:ℕ):ℕ:=if b=5 ∨ b=6 then 2*W-3*(wY-1) else W-3*(wY-1)
def Interval.fitCost (c:Interval) (k:ℕ):ℤ:=
 -(c.fit:ℤ)+(c.mult:ℤ)*fitOrder67 c.b k
def Interval.missCost (c:Interval) (k:ℕ):ℤ:=
 (c.mult:ℤ) * ↑(missOrder67 c.b k)
def Interval.leadingCost (c:Interval) (k:ℕ):ℤ:=
 (c.lead:ℤ)*leadingMultiplicity c.b k
def Interval.guard65 (c:Interval) (t:Ticket):Bool:=
 decide (t.credit=0 ∨ (c.b=5 ∧ c.tickets.any (fun a=> decide
   (a.m=9 ∧ a.s=3 ∧ a.tilt=0 ∧ a.credit=0 ∧
    (↑(a.height*(255*N+4*t.credit)):ℤ)<a.base c.lower))=true))
def Interval.valid (c:Interval):Prop:=
 c.tickets.all (Ticket.valid c.upper)=true ∧
 (List.range (c.cutoff+1)).all (fun k=> decide
  (c.floor≤c.missCost k+c.leadingCost k-c.orderCost k ∧
   c.floor≤c.fitCost k+c.leadingCost k-c.orderCost k))=true ∧
 -(c.fit:ℤ)*A+(c.mult:ℤ)*(cap67 c.b c.upper:ℕ) +
  (c.lead:ℤ)*(c.upper-3*(wY-1)-2*c.b*wY:ℕ)-c.base<N*c.floor ∧ c.tickets.all c.guard65=true
instance (c:Interval):Decidable c.valid:=by
 unfold Interval.valid
 infer_instance
theorem leadingMultiplicity_mono (b:ℕ):Monotone (leadingMultiplicity b):=by
 intro j k h
 unfold leadingMultiplicity
 have ha:(if b<j then 1 else 0)≤(if b<k then 1 else 0):=by split_ifs<;>omega
 have hc:(if b+1<j then 1 else 0)≤(if b+1<k then 1 else 0):=by split_ifs<;>omega
 apply min_le_min
 ·exact Nat.mul_le_mul_left _ (max_le_max ha (by omega))
 ·exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (max_le_max hc (by omega))) _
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
theorem clipped_orderCost (c:Interval) (k:ℕ):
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
theorem sum_leadingCost {ι:Type*} [Fintype ι] (c:Interval) (k:ι→ℕ):
  (∑ i,c.leadingCost (k i)) =
   (c.lead:ℤ) * ↑(∑ i,leadingMultiplicity c.b (k i)):=by
 unfold Interval.leadingCost
 rw[Nat.cast_sum,Finset.mul_sum]
theorem sum_fitCost {ι:Type*} [Fintype ι] [DecidableEq ι] (c:Interval) (k:ι→ℕ) (fit:Finset ι):
  (∑ i,if i∈fit then c.fitCost (k i) else c.missCost (k i)) =
   -(c.fit:ℤ)*(fit.card:ℤ)+(c.mult:ℤ) * ↑(∑ i,if i∈fit then fitOrder67 c.b (k i) else missOrder67 c.b (k i)):=by
 classical
 have hfilter:(Finset.univ:Finset ι).filter (·∈fit)=fit:=by ext i;simp
 have step (i:ι):(if i∈fit then c.fitCost (k i) else c.missCost (k i)) =
   (if i∈fit then -(c.fit:ℤ) else 0) +
   (c.mult:ℤ)*↑(if i∈fit then fitOrder67 c.b (k i) else missOrder67 c.b (k i)):=by
  by_cases hi:i∈fit<;>simp only[hi,if_true,if_false,Interval.fitCost,Interval.missCost,zero_add]
 simp_rw[step]
 rw[Finset.sum_add_distrib,← Finset.sum_filter,hfilter,Finset.sum_const,nsmul_eq_mul,
  ← Finset.mul_sum,Nat.cast_sum]
 ring
theorem sum_orderCost {ι:Type*} [Fintype ι] (tickets:List Ticket) (k:ι→ℕ):
  (∑ i,(tickets.map (fun t=> (t.multiplier:ℤ)*t.orderCost (k i))).sum) =
  (tickets.map (fun t=> (t.multiplier:ℤ) * ↑(∑ i,t.orderCost (k i)))).sum:=by
 induction tickets with
 | nil=> simp
 | cons t ts ih=>
  simp only[List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih,Nat.cast_sum,Finset.mul_sum]
theorem exists_ticket {ι:Type*} [Fintype ι] [DecidableEq ι] (c:Interval) (hc:c.valid) (k:ι→ℕ) (fit:Finset ι)
  (hN:Fintype.card ι=N) (hfit:A≤fit.card)
  (hmult:(∑ i,if i∈fit then fitOrder67 c.b (k i) else missOrder67 c.b (k i))≤cap67 c.b c.upper)
  (hlead: ∑ i,leadingMultiplicity c.b (k i)≤c.upper-3*(wY-1)-2*c.b*wY):
  ∃ t∈c.tickets,(↑(∑ i,t.orderCost (k i)):ℤ)<t.base c.lower:=by
 classical
 by_contra! hnone
 have per (i:ι):
   c.floor≤(if i∈fit then c.fitCost (k i) else c.missCost (k i))+c.leadingCost (k i)-c.orderCost (k i):=by
  let j:=min (k i) c.cutoff
  have hj:j∈List.range (c.cutoff+1):=List.mem_range.mpr (by dsimp[j];omega)
  have h:=of_decide_eq_true (List.all_eq_true.mp hc.2.1 j hj)
  have hr:=clipped_orderCost c (k i)
  have hL:c.leadingCost j≤c.leadingCost (k i):=by
   unfold Interval.leadingCost
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   exact_mod_cast leadingMultiplicity_mono c.b (min_le_left (k i) c.cutoff)
  have hF:c.fitCost j≤c.fitCost (k i):=by
   unfold Interval.fitCost
   have hm:fitOrder67 c.b j≤fitOrder67 c.b (k i):=by
    unfold fitOrder67 cubicMultiplicity
    dsimp only[j]
    split <;> omega
   have hmZ:(fitOrder67 c.b j:ℤ)≤(fitOrder67 c.b (k i):ℤ):=by exact_mod_cast hm
   exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmZ (Int.natCast_nonneg c.mult))
  by_cases hf:i∈fit
  ·rw[if_pos hf];change c.orderCost j=_ at hr;linarith [h.2]
  ·have hM:c.missCost j≤c.missCost (k i):=by
    unfold Interval.missCost
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold missOrder67
    split
    ·exact le_rfl
    ·exact_mod_cast leadingMultiplicity_mono c.b (min_le_left (k i) c.cutoff)
   rw[if_neg hf]
   change c.orderCost j=_ at hr
   linarith [h.1]
 have tally:=Finset.sum_le_sum (s:=(Finset.univ:Finset ι)) (fun i _=> per i)
 rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,sum_fitCost,sum_leadingCost] at tally
 simp only[Finset.sum_const,Finset.card_univ,hN,nsmul_eq_mul] at tally
 change (N:ℤ)*c.floor≤_ at tally
 have hcost:c.base ≤ ∑ i:ι,c.orderCost (k i):=by
  unfold Interval.base Interval.orderCost
  rw[sum_orderCost]
  generalize c.tickets=ts at *
  induction ts with
  | nil=> simp
  | cons t ts ih=>
   simp only[List.map_cons,List.sum_cons]
   exact add_le_add (mul_le_mul_of_nonneg_left (hnone t (by simp)) (by positivity))
    (ih fun v hv=> hnone v (by simp[hv]))
 have ha: -(c.fit:ℤ)*(fit.card:ℤ) ≤ -(c.fit:ℤ)*A:=
  mul_le_mul_of_nonpos_left (by exact_mod_cast hfit) (neg_nonpos.mpr (Int.natCast_nonneg _))
 have hb:(c.mult:ℤ)*↑(∑ i,if i∈fit then fitOrder67 c.b (k i) else missOrder67 c.b (k i)) ≤
   (c.mult:ℤ)*(cap67 c.b c.upper:ℕ):=
  mul_le_mul_of_nonneg_left (by exact_mod_cast hmult) (by positivity)
 have hd:(c.lead:ℤ)*↑(∑ i,leadingMultiplicity c.b (k i)) ≤
   (c.lead:ℤ)*(c.upper-3*(wY-1)-2*c.b*wY:ℕ):=
  mul_le_mul_of_nonneg_left (by exact_mod_cast hlead) (by positivity)
 linarith [hc.2.2.1]
/- When the leading coefficient has Y-degree ten, every position of order
   six or more contributes even on a miss.  At small total contribution
   a multiplicity-nine interpolant works directly.  Otherwise the other
   tickets can deduct the certified amount from the cost of the tilt. -/
private lemma rank9_65 (k:ℕ) :
 fmR 9 3 - fmR (9-k) 0 ≤ 255+4*common65 k:=by
 by_cases h:k≤8
 ·interval_cases k <;> decide +kernel
 ·rw[show 9-k=0 by omega,show common65 k=3 by unfold common65;omega]
  decide +kernel

private theorem basic65 {ι:Type*} [Fintype ι] (k:ι→ℕ) (t:Ticket)
 (hm:t.m=9) (hs:t.s=3) (hr:t.tilt=0) (hN:Fintype.card ι=N) :
 (∑ i,t.orderCost (k i)) ≤ t.height * (255*N + 4*(∑ i,common65 (k i))):=by
 have h (i:ι) : t.orderCost (k i) ≤ t.height*(255+4*common65 (k i)):=by
  have mu:t.mu (k i)=9:=by simp [Ticket.mu,hr,hm]
  unfold Ticket.orderCost
  rw[mu,hs]
  exact Nat.mul_le_mul_left _ (rank9_65 _)
 have a:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=> h i)
 rw[←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    hN,smul_eq_mul,mul_comm N,←Finset.mul_sum] at a
 exact a

theorem choose65 {ι:Type*} [Fintype ι] [DecidableEq ι] (c:Interval) (hc:c.valid) (k:ι→ℕ) (fit:Finset ι)
  (hN:Fintype.card ι=N) (hfit:A≤fit.card)
  (hmult:(∑ i,if i∈fit then fitOrder67 c.b (k i) else missOrder67 c.b (k i))≤cap67 c.b c.upper)
  (hlead: ∑ i,leadingMultiplicity c.b (k i)≤c.upper-3*(wY-1)-2*c.b*wY):
  ∃ t∈c.tickets,(↑(∑ i,t.orderCost (k i)):ℤ)<t.base c.lower ∧
    t.credit ≤ ∑ i,common65 (k i) ∧ (t.credit≠0 → c.b=5):=by
 obtain ⟨t,ht,h⟩:=exists_ticket c hc k fit hN hfit hmult hlead
 have guard:=List.all_eq_true.mp hc.2.2.2 t ht
 unfold Interval.guard65 at guard
 rcases of_decide_eq_true guard with none | ⟨hb,guard⟩
 ·exact ⟨t,ht,h,by omega,by simp[none]⟩
 by_cases big:t.credit ≤ ∑ i,common65 (k i)
 ·exact ⟨t,ht,h,big,fun _=> hb⟩
 obtain ⟨a,ha,g⟩:=List.any_eq_true.mp guard
 obtain ⟨hm,hs,hr,hz,ok⟩:=of_decide_eq_true g
 refine ⟨a,ha,?_,by omega,by simp[hz]⟩
 have u:255*N + 4*(∑ i,common65 (k i)) ≤ 255*N+4*t.credit:=by omega
 have v:=(basic65 k a hm hs hr hN).trans (Nat.mul_le_mul_left a.height u)
 exact lt_of_le_of_lt (Int.ofNat_le.mpr v) ok

def row65_0:Interval:=⟨0,3145722,6093184,0,165984311999999968,0,-6542548298000000064,[⟨13,3,0,13832026,38413959,0,1000000000⟩]⟩
theorem row65_0_ok:row65_0.valid:=by decide +kernel
def row65_1:Interval:=⟨0,6093185,8211673,0,141944429999999680,0,-5720360529000000960,[⟨12,3,0,14194443,35459039,0,1000000000⟩]⟩
theorem row65_1_ok:row65_1.valid:=by decide +kernel
def row65_2:Interval:=⟨0,8211674,10015698,0,60694452000000344,0,-5658071691999998968,[⟨12,3,0,13487656,35459039,0,1000000000⟩]⟩
theorem row65_2_ok:row65_2.valid:=by decide +kernel
def row65_3:Interval:=⟨0,10015699,12623078,0,57362157000000024,0,-5347427746999999928,[⟨12,3,0,12747146,35459039,0,1000000000⟩]⟩
theorem row65_3_ok:row65_3.valid:=by decide +kernel
def row65_4:Interval:=⟨0,12623079,16452668,0,40129935000000392,0,-3919356984999998040,[⟨10,3,0,13376645,29549199,0,1000000000⟩]⟩
theorem row65_4_ok:row65_4.valid:=by decide +kernel
def row65_5:Interval:=⟨0,16452669,20693413,0,194278525999999744,0,-5947911796000002304,[⟨16,5,0,7472251,47278719,0,1000000000⟩]⟩
theorem row65_5_ok:row65_5.valid:=by decide +kernel
def row65_6:Interval:=⟨1,5242872,7581575,0,0,147143095000005632,-6501049469999994368,[⟨13,3,0,13376645,38413959,0,1000000000⟩]⟩
theorem row65_6_ok:row65_6.valid:=by decide +kernel
def row65_7:Interval:=⟨1,7581576,9262519,24132,0,138320260000006608,-5712626738000017524,[⟨12,3,0,13832026,35459039,0,1000000000⟩]⟩
theorem row65_7_ok:row65_7.valid:=by decide +kernel
def row65_8:Interval:=⟨1,9262520,10490396,0,0,120389805000000800,-5551307674999998400,[⟨12,3,0,13376645,35459039,0,1000000000⟩]⟩
theorem row65_8_ok:row65_8.valid:=by decide +kernel
def row65_9:Interval:=⟨1,10490397,12054021,116552618999990192,58276309499999080,0,-5549199693500002760,[⟨12,3,0,12950291,35459039,0,1000000000⟩]⟩
theorem row65_9_ok:row65_9.valid:=by decide +kernel
def row65_10:Interval:=⟨1,12054022,14362811,75593725000002080,37796862500000736,0,-3666295662499998400,[⟨9,3,0,15118745,26594279,0,1000000000⟩]⟩
theorem row65_10_ok:row65_10.valid:=by decide +kernel
def row65_11:Interval:=⟨1,14362812,17771884,55803032000001936,27901516000001436,0,-3417935709999992820,[⟨9,3,0,13950758,26594279,0,1000000000⟩]⟩
theorem row65_11_ok:row65_11.valid:=by decide +kernel
def row65_12:Interval:=⟨1,17771885,20693413,388557051999999808,194278525999999872,0,-6336468848000000960,[⟨16,5,0,7472251,47278719,0,1000000000⟩]⟩
theorem row65_12_ok:row65_12.valid:=by decide +kernel
def row65_13:Interval:=⟨2,7340022,9087437,0,0,138320260000001632,-5850946998000000000,[⟨12,3,0,13832026,35459039,0,1000000000⟩]⟩
theorem row65_13_ok:row65_13.valid:=by decide +kernel
def row65_14:Interval:=⟨2,9087438,10363870,0,0,125502759999992912,-6250037448000014176,[⟨13,3,0,12550276,38413959,0,1000000000⟩]⟩
theorem row65_14_ok:row65_14.valid:=by decide +kernel
def row65_15:Interval:=⟨2,10363871,11281306,0,0,118440143999973520,-5579846784000052960,[⟨12,3,0,13160016,35459039,0,1000000000⟩]⟩
theorem row65_15_ok:row65_15.valid:=by decide +kernel
def row65_16:Interval:=⟨2,11281307,12026723,194732200000003840,52427900000005152,0,-4546247899999988384,[⟨10,3,0,14979400,29549199,0,1000000000⟩]⟩
theorem row65_16_ok:row65_16.valid:=by decide +kernel
def row65_17:Interval:=⟨2,12026724,13092436,157030519999999072,39257629999999888,0,-3886505370000000336,[⟨9,3,0,15703052,26594279,0,1000000000⟩]⟩
theorem row65_17_ok:row65_17.valid:=by decide +kernel
def row65_18:Interval:=⟨2,13092437,14632724,167409095999994720,41852273999999096,0,-4254981190000002712,[⟨10,3,0,13950758,29549199,0,1000000000⟩]⟩
theorem row65_18_ok:row65_18.valid:=by decide +kernel
def row65_19:Interval:=⟨2,14632725,16955190,131600159999999584,32900040000000144,0,-4033544903999999568,[⟨10,3,0,13160016,29549199,0,1000000000⟩]⟩
theorem row65_19_ok:row65_19.valid:=by decide +kernel
def row65_20:Interval:=⟨2,16955191,20693413,51800900000025272,12950225000006330,0,-2395791624999968350,[⟨7,4,0,12950225,20684439,0,1000000000⟩]⟩
theorem row65_20_ok:row65_20.valid:=by decide +kernel
def row65_21:Interval:=⟨3,9437172,10613360,0,0,120389805000000848,-5792087285000000000,[⟨12,3,0,13376645,35459039,0,1000000000⟩]⟩
theorem row65_21_ok:row65_21.valid:=by decide +kernel
def row65_22:Interval:=⟨3,10613361,11449557,0,0,105831214999999856,-4550742245000000144,[⟨10,3,0,15118745,29549199,0,1000000000⟩]⟩
theorem row65_22_ok:row65_22.valid:=by decide +kernel
def row65_23:Interval:=⟨3,11449558,12070172,0,0,89055599999988752,-4482465200000022496,[⟨10,3,0,14842600,29549199,0,1000000000⟩]⟩
theorem row65_23_ok:row65_23.valid:=by decide +kernel
def row65_24:Interval:=⟨3,12070173,12535634,80062379999807632,16012475999961722,48037428000018328,-3955081572000059850,[⟨9,3,0,16012476,26594279,0,1000000000⟩]⟩
theorem row65_24_ok:row65_24.valid:=by decide +kernel
def row65_25:Interval:=⟨3,12535635,12953822,72881805000027776,14576361000005628,58305443999990224,-4431213744000012444,[⟨10,3,0,14576361,29549199,0,1000000000⟩]⟩
theorem row65_25_ok:row65_25.valid:=by decide +kernel
def row65_26:Interval:=⟨3,12953823,13424284,185263628000024384,33684296000008168,0,-3351587451999983544,[⟨8,3,0,16842148,23639359,0,1000000000⟩]⟩
theorem row65_26_ok:row65_26.valid:=by decide +kernel
def row65_27:Interval:=⟨3,13424285,14063819,183363465999993088,33338811999998280,0,-3317211794000005160,[⟨8,3,0,16669406,23639359,0,1000000000⟩]⟩
theorem row65_27_ok:row65_27.valid:=by decide +kernel
def row65_28:Interval:=⟨3,14063820,14943180,209711599999999392,37448499999997816,0,-3767319100000014680,[⟨9,3,0,14979400,26594279,0,1000000000⟩]⟩
theorem row65_28_ok:row65_28.valid:=by decide +kernel
def row65_29:Interval:=⟨3,14943181,16200392,202314839999993728,33719139999999164,0,-4201404844000002508,[⟨10,3,0,13487656,29549199,0,1000000000⟩]⟩
theorem row65_29_ok:row65_29.valid:=by decide +kernel
def row65_30:Interval:=⟨3,16200393,18027279,165984311999995040,27664051999999188,0,-3499502578000002436,[⟨9,3,0,13832026,26594279,0,1000000000⟩]⟩
theorem row65_30_ok:row65_30.valid:=by decide +kernel
def row65_31:Interval:=⟨3,18027280,20693413,226777215000000128,37796202499999928,0,-2975101082500000920,[⟨8,5,0,10798915,23639359,0,1000000000⟩]⟩
theorem row65_31_ok:row65_31.valid:=by decide +kernel
def row65_32:Interval:=⟨4,11534322,12133597,0,0,89055599999994496,-4571520800000005504,[⟨10,3,0,14842600,29549199,0,1000000000⟩]⟩
theorem row65_32_ok:row65_32.valid:=by decide +kernel
def row65_33:Interval:=⟨4,12133598,12583055,0,0,88249656000002880,-4530149008000000000,[⟨10,3,0,14708276,29549199,0,1000000000⟩]⟩
theorem row65_33_ok:row65_33.valid:=by decide +kernel
def row65_34:Interval:=⟨4,12583056,12920149,0,0,87458166000003168,-4489519188000000000,[⟨10,3,0,14576361,29549199,0,1000000000⟩]⟩
theorem row65_34_ok:row65_34.valid:=by decide +kernel
def row65_35:Interval:=⟨4,12920150,13161118,86680751999935424,14446791999988900,57787168000036680,-4464058727999990924,[⟨10,3,0,14446792,29549199,0,1000000000⟩]⟩
theorem row65_35_ok:row65_35.valid:=by decide +kernel
def row65_36:Interval:=⟨4,13161119,13353140,86680752000021728,14446792000003700,57787167999993744,-4464058728000005112,[⟨10,3,0,14446792,29549199,0,1000000000⟩]⟩
theorem row65_36_ok:row65_36.valid:=by decide +kernel
def row65_37:Interval:=⟨4,13353141,13507657,85917035999984464,14319505999997436,57278024000005336,-4424727353999997284,[⟨10,3,0,14319506,29549199,0,1000000000⟩]⟩
theorem row65_37_ok:row65_37.valid:=by decide +kernel
def row65_38:Interval:=⟨4,13507658,13639238,92432160000048288,15405360000007928,46216079999990232,-3866745360000008648,[⟨9,3,0,15405360,26594279,0,1000000000⟩]⟩
theorem row65_38_ok:row65_38.valid:=by decide +kernel
def row65_39:Interval:=⟨4,13639239,13754372,92432159999952960,15405359999991990,46216080000011768,-3866745359999997262,[⟨9,3,0,15405360,26594279,0,1000000000⟩]⟩
theorem row65_39_ok:row65_39.valid:=by decide +kernel
def row65_40:Interval:=⟨4,13754373,13882099,200269680000039424,30810720000008644,15405359999993990,-3897556079999996204,[⟨9,3,0,15405360,26594279,0,1000000000⟩]⟩
theorem row65_40_ok:row65_40.valid:=by decide +kernel
def row65_41:Interval:=⟨4,13882100,14036768,216188161500777952,33274177900550364,0,-3882363401537086331,[⟨9,3,0,15260707,26594279,0,985483599⟩,⟨13,5,1,12950159,26045453,0,14516401⟩]⟩
theorem row65_41_ok:row65_41.valid:=by decide +kernel
def row65_42:Interval:=⟨4,14036769,14233729,216188161500791360,33274177900556840,0,-3882363401537066903,[⟨9,3,0,15260707,26594279,0,985483599⟩,⟨13,5,1,12950159,25848492,0,14516401⟩]⟩
theorem row65_42_ok:row65_42.valid:=by decide +kernel
def row65_43:Interval:=⟨4,14233730,14466082,213418852909521152,32833669678387148,0,-3349034307662837046,[⟨7,3,0,17958768,20684439,0,457070185⟩,⟨9,3,0,15118745,26594279,0,542929815⟩]⟩
theorem row65_43_ok:row65_43.valid:=by decide +kernel
def row65_44:Interval:=⟨4,14466083,14747447,211284638768663040,32505329041334456,0,-3315543562146484440,[⟨7,3,0,17762495,20684439,0,457499482⟩,⟨9,3,0,14979400,26594279,0,542500518⟩]⟩
theorem row65_44_ok:row65_44.valid:=by decide +kernel
def row65_45:Interval:=⟨4,14747448,15096955,210233477999993760,32343611999999104,0,-3250533006000002688,[⟨8,3,0,16171806,23639359,0,1000000000⟩]⟩
theorem row65_45_ok:row65_45.valid:=by decide +kernel
def row65_46:Interval:=⟨4,15096956,15613025,218785299085102880,31255042726443348,0,-3023925383669877354,[⟨7,4,0,15405294,20684439,0,507212695⟩,⟨8,3,0,15856254,23639359,0,492787305⟩]⟩
theorem row65_46_ok:row65_46.valid:=by decide +kernel
def row65_47:Interval:=⟨4,15613026,16427448,213649419313111808,30521345616157776,0,-2952940188520461124,[⟨7,4,0,14979334,20684439,0,509390898⟩,⟨8,3,0,15552782,23639359,0,490609102⟩]⟩
theorem row65_47_ok:row65_47.valid:=by decide +kernel
def row65_48:Interval:=⟨4,16427449,17553642,231841862241127104,33120266034446420,0,-2957166610533614834,[⟨7,4,0,14319440,20684439,0,660845197⟩,⟨9,3,0,13950758,26594279,0,339154803⟩]⟩
theorem row65_48_ok:row65_48.valid:=by decide +kernel
def row65_49:Interval:=⟨4,17553643,20693413,0,0,0,-1939146188000000000,[⟨6,4,0,13950692,17729519,0,1000000000⟩]⟩
theorem row65_49_ok:row65_49.valid:=by decide +kernel
def row65_50:Interval:=⟨5,13631472,13821122,327363899999972544,19256699999998184,61621440000002024,-3928366800000003416,[⟨9,3,0,15405360,26594279,0,1000000000⟩]⟩
theorem row65_50_ok:row65_50.valid:=by decide +kernel
def row65_51:Interval:=⟨5,13821123,13924096,327363900000037696,19256700000002276,61621439999993120,-3928366800000008108,[⟨9,3,0,15405360,26594279,0,1000000000⟩]⟩
theorem row65_51_ok:row65_51.valid:=by decide +kernel
def row65_52:Interval:=⟨5,13924097,13979203,324290023749992960,19075883749999736,61042828000003744,-3891480285000000000,[⟨9,3,0,15260707,26594279,0,1000000000⟩]⟩
theorem row65_52_ok:row65_52.valid:=by decide +kernel
def row65_53:Interval:=⟨5,13979204,14009124,324290023750035712,19075883750002432,61042827999993816,-3891480285000006184,[⟨9,3,0,15260707,26594279,0,1000000000⟩]⟩
theorem row65_53_ok:row65_53.valid:=by decide +kernel
def row65_54:Interval:=⟨5,14009125,14025370,324290023749995968,19075883749999796,61042827999999536,-3891480285000000464,[⟨9,3,0,15260707,26594279,0,1000000000⟩]⟩
theorem row65_54_ok:row65_54.valid:=by decide +kernel
def row65_55:Interval:=⟨5,14025371,14033049,324290023749995904,19075883749999812,61042828000000456,-3891480285000000000,[⟨9,3,0,15260707,26594279,0,1000000000⟩]⟩
theorem row65_55_ok:row65_55.valid:=by decide +kernel
def row65_56:Interval:=⟨5,14033050,14038479,0,0,26880042416959548,-3958697156724278850,[⟨9,3,0,15260707,26594279,0,960757671⟩,⟨19,3,2,12454104,35049889,345962,39242329⟩]⟩
theorem row65_56_ok:row65_56.valid:=by decide +kernel
def row65_57:Interval:=⟨5,14038480,14044418,0,0,26880042416971372,-3958697156724278850,[⟨9,3,0,15260707,26594279,0,960757671⟩,⟨19,3,2,12454104,35046157,350035,39242329⟩]⟩
theorem row65_57_ok:row65_57.valid:=by decide +kernel
def row65_58:Interval:=⟨5,14044419,14050867,0,0,26880042416976252,-3958697156724278850,[⟨9,3,0,15260707,26594279,0,960757671⟩,⟨19,3,2,12454104,35042165,354488,39242329⟩]⟩
theorem row65_58_ok:row65_58.valid:=by decide +kernel
def row65_59:Interval:=⟨5,14050868,14057921,0,0,26880042416975652,-3958697156724278850,[⟨9,3,0,15260707,26594279,0,960757671⟩,⟨19,3,2,12454104,35037733,359326,39242329⟩]⟩
theorem row65_59_ok:row65_59.valid:=by decide +kernel
def row65_60:Interval:=⟨5,14057922,14065636,0,0,26880042416974864,-3958697156724278850,[⟨9,3,0,15260707,26594279,0,960757671⟩,⟨19,3,2,12454104,35032883,364616,39242329⟩]⟩
theorem row65_60_ok:row65_60.valid:=by decide +kernel
def row65_61:Interval:=⟨5,14065637,14074014,0,0,26880042416975980,-3958697156724278850,[⟨9,3,0,15260707,26594279,0,960757671⟩,⟨19,3,2,12454104,35027699,370402,39242329⟩]⟩
theorem row65_61_ok:row65_61.valid:=by decide +kernel
def row65_62:Interval:=⟨5,14074015,14083112,0,0,26880042416971820,-3958697156724278850,[⟨9,3,0,15260707,26594279,0,960757671⟩,⟨19,3,2,12454104,35022069,376685,39242329⟩]⟩
theorem row65_62_ok:row65_62.valid:=by decide +kernel
def row65_63:Interval:=⟨5,14083113,14092992,20511,0,26880042416964920,-3958697156724299361,[⟨9,3,0,15260707,26594279,0,960757671⟩,⟨19,3,2,12454104,35015957,383509,39242329⟩]⟩
theorem row65_63_ok:row65_63.valid:=by decide +kernel
def row65_64:Interval:=⟨5,14092993,14103721,0,0,26880042416973296,-3958697156724278850,[⟨9,3,0,15260707,26594279,0,960757671⟩,⟨19,3,2,12454104,35009319,390919,39242329⟩]⟩
theorem row65_64_ok:row65_64.valid:=by decide +kernel
def row65_65:Interval:=⟨5,14103722,14115624,0,0,27254958586591228,-3955724599334179816,[⟨9,3,0,15260707,26594279,0,956260164⟩,⟨18,4,2,12266048,32046687,398966,43739836⟩]⟩
theorem row65_65_ok:row65_65.valid:=by decide +kernel
def row65_66:Interval:=⟨5,14115625,14128922,0,0,27254958586792116,-3955724599333978928,[⟨9,3,0,15260707,26594279,0,956260164⟩,⟨18,4,2,12266048,32037945,407893,43739836⟩]⟩
theorem row65_66_ok:row65_66.valid:=by decide +kernel
def row65_67:Interval:=⟨5,14128923,14143779,0,0,27254958586792560,-3955724599333978484,[⟨9,3,0,15260707,26594279,0,956260164⟩,⟨18,4,2,12266048,32028177,417866,43739836⟩]⟩
theorem row65_67_ok:row65_67.valid:=by decide +kernel
def row65_68:Interval:=⟨5,14143780,14160377,0,0,27254958586776320,-3955724599333994724,[⟨9,3,0,15260707,26594279,0,956260164⟩,⟨18,4,2,12266048,32017269,429010,43739836⟩]⟩
theorem row65_68_ok:row65_68.valid:=by decide +kernel
def row65_69:Interval:=⟨5,14160378,14178790,0,0,27254958586793676,-3955724599333977368,[⟨9,3,0,15260707,26594279,0,956260164⟩,⟨18,4,2,12266048,32005339,441458,43739836⟩]⟩
theorem row65_69_ok:row65_69.valid:=by decide +kernel
def row65_70:Interval:=⟨5,14178791,14199361,15460,0,27254958586783764,-3955724599334002740,[⟨9,3,0,15260707,26594279,0,956260164⟩,⟨18,4,2,12266048,31991815,455267,43739836⟩]⟩
theorem row65_70_ok:row65_70.valid:=by decide +kernel
def row65_71:Interval:=⟨5,14199362,14222021,0,0,27254958586793780,-3955724599333977264,[⟨9,3,0,15260707,26594279,0,956260164⟩,⟨18,4,2,12266048,31977353,470696,43739836⟩]⟩
theorem row65_71_ok:row65_71.valid:=by decide +kernel
def row65_72:Interval:=⟨5,14222022,14246983,0,0,27254958586794160,-3955724599333976884,[⟨9,3,0,15260707,26594279,0,956260164⟩,⟨18,4,2,12266048,31961419,487691,43739836⟩]⟩
theorem row65_72_ok:row65_72.valid:=by decide +kernel
def row65_73:Interval:=⟨5,14246984,14274676,0,0,27254958586787196,-3955724599333983848,[⟨9,3,0,15260707,26594279,0,956260164⟩,⟨18,4,2,12266048,31943477,506413,43739836⟩]⟩
theorem row65_73_ok:row65_73.valid:=by decide +kernel
def row65_74:Interval:=⟨5,14274677,14305181,0,0,25859050023279836,-3907778810478815024,[⟨9,3,0,15118745,26594279,0,952720912⟩,⟨17,5,2,11994403,28969075,527177,47279088⟩]⟩
theorem row65_74_ok:row65_74.valid:=by decide +kernel
def row65_75:Interval:=⟨5,14305182,14339738,0,2484,25859050023286908,-3907778810478815024,[⟨9,3,0,15118745,26594279,0,952720912⟩,⟨17,5,2,11994403,28945719,550056,47279088⟩]⟩
theorem row65_75_ok:row65_75.valid:=by decide +kernel
def row65_76:Interval:=⟨5,14339739,14378885,0,0,25859050023256748,-3907778810478815024,[⟨9,3,0,15118745,26594279,0,952720912⟩,⟨17,5,2,11994403,28919259,575973,47279088⟩]⟩
theorem row65_76_ok:row65_76.valid:=by decide +kernel
def row65_77:Interval:=⟨5,14378886,14422926,0,0,25859050023275472,-3907778810478815024,[⟨9,3,0,15118745,26594279,0,952720912⟩,⟨17,5,2,11994403,28889899,605334,47279088⟩]⟩
theorem row65_77_ok:row65_77.valid:=by decide +kernel
def row65_78:Interval:=⟨5,14422927,14473161,0,0,24611570977886948,-3878423416813037415,[⟨9,3,0,15118745,26594279,0,952908013⟩,⟨16,5,2,12747014,25900569,638364,47091987⟩]⟩
theorem row65_78_ok:row65_78.valid:=by decide +kernel
def row65_79:Interval:=⟨5,14473162,14530068,0,0,24611570977886148,-3878423416813038215,[⟨9,3,0,15118745,26594279,0,952908013⟩,⟨16,5,2,12747014,25862109,676041,47091987⟩]⟩
theorem row65_79_ok:row65_79.valid:=by decide +kernel
def row65_80:Interval:=⟨5,14530069,14594978,0,0,24611570977884372,-3878423416813039991,[⟨9,3,0,15118745,26594279,0,952908013⟩,⟨16,5,2,12747014,25817649,718721,47091987⟩]⟩
theorem row65_80_ok:row65_80.valid:=by decide +kernel
def row65_81:Interval:=⟨5,14594979,14668509,0,0,24395321781760936,-3844345708114171520,[⟨9,3,0,14979400,26594279,0,953321786⟩,⟨16,5,2,12747014,25767941,767398,46678214⟩]⟩
theorem row65_81_ok:row65_81.valid:=by decide +kernel
def row65_82:Interval:=⟨5,14668510,14752380,0,0,24395321781750416,-3844345708114182040,[⟨9,3,0,14979400,26594279,0,953321786⟩,⟨16,5,2,12747014,25710497,822547,46678214⟩]⟩
theorem row65_82_ok:row65_82.valid:=by decide +kernel
def row65_83:Interval:=⟨5,14752381,14852632,0,0,18095847102974888,-3309471923480805930,[⟨8,3,0,16171806,23639359,0,959121454⟩,⟨16,5,2,12647813,25635797,885449,40878546⟩,⟨9,3,0,14979400,26594279,0,0⟩]⟩
theorem row65_83_ok:row65_83.valid:=by decide +kernel
def row65_84:Interval:=⟨5,14852633,14980297,99243316830445232,4725872230021568,0,-3316575284815613708,[⟨8,3,0,16171806,23639359,0,961249748⟩,⟨12,5,1,13715167,22147004,0,17251165⟩,⟨16,5,2,12647813,25530845,960638,21499087⟩,⟨9,3,0,14979400,26594279,0,0⟩]⟩
theorem row65_84_ok:row65_84.valid:=by decide +kernel
def row65_85:Interval:=⟨5,14980298,15153842,99228870800172976,4725184323817844,0,-3316092517500710445,[⟨8,3,0,16171806,23639359,0,961109827⟩,⟨12,5,1,13600393,21973459,0,17394216⟩,⟨16,5,2,12647813,25375245,1056383,21495957⟩,⟨9,3,0,14842600,26594279,0,0⟩]⟩
theorem row65_85_ok:row65_85.valid:=by decide +kernel
def row65_86:Interval:=⟨5,15153843,15389755,98272611196809024,4679648152228661,0,-3284135636538938666,[⟨8,3,0,16012476,23639359,0,961318932⟩,⟨12,5,1,13600393,21737546,0,17226589⟩,⟨16,5,2,12550144,25163723,1186535,21454479⟩,⟨9,3,0,14708276,26594279,0,0⟩]⟩
theorem row65_86_ok:row65_86.valid:=by decide +kernel
def row65_87:Interval:=⟨5,15389756,15704920,118615409762221360,5648352845818951,0,-3031171050567862761,[⟨6,4,0,16669340,17729519,0,244773444⟩,⟨8,3,0,15856254,23639359,0,725887154⟩,⟨16,5,2,12453972,24887255,1363466,29339403⟩,⟨9,3,0,14576361,26594279,0,0⟩]⟩
theorem row65_87_ok:row65_87.valid:=by decide +kernel
def row65_88:Interval:=⟨5,15704921,16113649,117170948706383200,5579568986018188,0,-2994258404516588898,[⟨6,4,0,16334272,17729519,0,246752609⟩,⟨8,3,0,15703052,23639359,0,724043183⟩,⟨16,5,2,12359262,24542531,1599833,29204209⟩,⟨9,3,0,14446792,26594279,0,0⟩]⟩
theorem row65_88_ok:row65_88.valid:=by decide +kernel
def row65_89:Interval:=⟨5,16113650,16678845,23739430925876704,1130449091708206,0,-3698183457573167954,[⟨9,3,0,14319506,26594279,0,947336389⟩,⟨16,5,2,12265982,24023945,1905736,52663611⟩]⟩
theorem row65_89_ok:row65_89.valid:=by decide +kernel
def row65_90:Interval:=⟨5,16678846,17372093,0,0,0,-3632232897639679500,[⟨9,3,0,14071545,26594279,0,947069111⟩,⟨16,4,2,13487590,23343921,2258972,24497682⟩,⟨16,5,2,12174100,23343921,2258972,28433208⟩]⟩
theorem row65_90_ok:row65_90.valid:=by decide +kernel
def row65_91:Interval:=⟨5,17372094,20693413,0,0,0,-1939146188000000000,[⟨6,4,0,13950692,17729519,0,1000000000⟩]⟩
theorem row65_91_ok:row65_91.valid:=by decide +kernel
def row65_92:Interval:=⟨6,15728622,15887407,247323068999964384,11777288999998638,31406104000001300,-3219125660000000000,[⟨8,3,0,15703052,23639359,0,1000000000⟩]⟩
theorem row65_92_ok:row65_92.valid:=by decide +kernel
def row65_93:Interval:=⟨6,15887408,16015180,90981960424453872,4332474305926066,0,-3733187725176327904,[⟨9,3,0,14576361,26594279,0,947910128⟩,⟨12,5,1,13487524,21112121,0,52089872⟩]⟩
theorem row65_93_ok:row65_93.valid:=by decide +kernel
def row65_94:Interval:=⟨6,16015181,16161919,99296267018251760,4728393667535804,0,-3733800516871146496,[⟨9,3,0,14446792,26594279,0,948033088⟩,⟨13,5,1,12550144,23920302,0,51966912⟩]⟩
theorem row65_94_ok:row65_94.valid:=by decide +kernel
def row65_95:Interval:=⟨6,16161920,16321268,99296267018297616,4728393667537975,0,-3733800516871146496,[⟨9,3,0,14446792,26594279,0,948033088⟩,⟨13,5,1,12550144,23760953,0,51966912⟩]⟩
theorem row65_95_ok:row65_95.valid:=by decide +kernel
def row65_96:Interval:=⟨6,16321269,16491821,244316335085458048,11634111194545670,0,-2847122392233008220,[⟨7,4,0,14842534,20684439,0,963544635⟩,⟨13,5,1,12453972,23590400,0,36455365⟩]⟩
theorem row65_96_ok:row65_96.valid:=by decide +kernel
def row65_97:Interval:=⟨6,16491822,16691688,244316335085136512,11634111194530670,0,-2847122392233008220,[⟨7,4,0,14842534,20684439,0,963544635⟩,⟨13,5,1,12453972,23390533,0,36455365⟩]⟩
theorem row65_97_ok:row65_97.valid:=by decide +kernel
def row65_98:Interval:=⟨6,16691689,16913416,166489973999957056,7928093999998378,0,-2204010132000000000,[⟨6,4,0,15856188,17729519,0,1000000000⟩]⟩
theorem row65_98_ok:row65_98.valid:=by decide +kernel
def row65_99:Interval:=⟨6,16913417,17161128,40085,1596,0,-2797113637913612897,[⟨7,4,0,14576295,20684439,0,963910508⟩,⟨13,5,1,12359262,22921093,0,36089492⟩]⟩
theorem row65_99_ok:row65_99.valid:=by decide +kernel
def row65_100:Interval:=⟨6,17161129,20693413,0,0,0,-1939146188000000000,[⟨6,4,0,13950692,17729519,0,1000000000⟩]⟩
theorem row65_100_ok:row65_100.valid:=by decide +kernel
def row65_101:Interval:=⟨7,17825772,20693413,0,0,0,-1939146188000000000,[⟨6,4,0,13950692,17729519,0,1000000000⟩]⟩
theorem row65_101_ok:row65_101.valid:=by decide +kernel
def row65_102:Interval:=⟨8,19922922,20693413,267045,22499,0,-3167541945129272735,[⟨8,5,0,10798915,23639359,0,959952649⟩,⟨14,5,1,11093775,22343728,0,40047351⟩]⟩
theorem row65_102_ok:row65_102.valid:=by decide +kernel
theorem interval_cover (b W:ℕ) (hb:b≤8)
  (hlo:(3+2*b)*wY-3≤W) (hhi:W≤20693413):
  ∃ c:Interval,c.valid∧c.b=b∧c.lower≤W∧W≤c.upper:=by
 norm_num[wY] at hlo
 interval_cases b
 ·by_cases cut10015698:W≤10015698
  ·by_cases cut6093184:W≤6093184
   ·exact ⟨row65_0,row65_0_ok,rfl,by change 3145722≤W; omega,by change W≤6093184; omega⟩
   ·by_cases cut8211673:W≤8211673
    ·exact ⟨row65_1,row65_1_ok,rfl,by change 6093185≤W; omega,by change W≤8211673; omega⟩
    ·exact ⟨row65_2,row65_2_ok,rfl,by change 8211674≤W; omega,by change W≤10015698; omega⟩
  ·by_cases cut12623078:W≤12623078
   ·exact ⟨row65_3,row65_3_ok,rfl,by change 10015699≤W; omega,by change W≤12623078; omega⟩
   ·by_cases cut16452668:W≤16452668
    ·exact ⟨row65_4,row65_4_ok,rfl,by change 12623079≤W; omega,by change W≤16452668; omega⟩
    ·exact ⟨row65_5,row65_5_ok,rfl,by change 16452669≤W; omega,by change W≤20693413; omega⟩
 ·by_cases cut10490396:W≤10490396
  ·by_cases cut7581575:W≤7581575
   ·exact ⟨row65_6,row65_6_ok,rfl,by change 5242872≤W; omega,by change W≤7581575; omega⟩
   ·by_cases cut9262519:W≤9262519
    ·exact ⟨row65_7,row65_7_ok,rfl,by change 7581576≤W; omega,by change W≤9262519; omega⟩
    ·exact ⟨row65_8,row65_8_ok,rfl,by change 9262520≤W; omega,by change W≤10490396; omega⟩
  ·by_cases cut14362811:W≤14362811
   ·by_cases cut12054021:W≤12054021
    ·exact ⟨row65_9,row65_9_ok,rfl,by change 10490397≤W; omega,by change W≤12054021; omega⟩
    ·exact ⟨row65_10,row65_10_ok,rfl,by change 12054022≤W; omega,by change W≤14362811; omega⟩
   ·by_cases cut17771884:W≤17771884
    ·exact ⟨row65_11,row65_11_ok,rfl,by change 14362812≤W; omega,by change W≤17771884; omega⟩
    ·exact ⟨row65_12,row65_12_ok,rfl,by change 17771885≤W; omega,by change W≤20693413; omega⟩
 ·by_cases cut12026723:W≤12026723
  ·by_cases cut10363870:W≤10363870
   ·by_cases cut9087437:W≤9087437
    ·exact ⟨row65_13,row65_13_ok,rfl,by change 7340022≤W; omega,by change W≤9087437; omega⟩
    ·exact ⟨row65_14,row65_14_ok,rfl,by change 9087438≤W; omega,by change W≤10363870; omega⟩
   ·by_cases cut11281306:W≤11281306
    ·exact ⟨row65_15,row65_15_ok,rfl,by change 10363871≤W; omega,by change W≤11281306; omega⟩
    ·exact ⟨row65_16,row65_16_ok,rfl,by change 11281307≤W; omega,by change W≤12026723; omega⟩
  ·by_cases cut14632724:W≤14632724
   ·by_cases cut13092436:W≤13092436
    ·exact ⟨row65_17,row65_17_ok,rfl,by change 12026724≤W; omega,by change W≤13092436; omega⟩
    ·exact ⟨row65_18,row65_18_ok,rfl,by change 13092437≤W; omega,by change W≤14632724; omega⟩
   ·by_cases cut16955190:W≤16955190
    ·exact ⟨row65_19,row65_19_ok,rfl,by change 14632725≤W; omega,by change W≤16955190; omega⟩
    ·exact ⟨row65_20,row65_20_ok,rfl,by change 16955191≤W; omega,by change W≤20693413; omega⟩
 ·by_cases cut12953822:W≤12953822
  ·by_cases cut11449557:W≤11449557
   ·by_cases cut10613360:W≤10613360
    ·exact ⟨row65_21,row65_21_ok,rfl,by change 9437172≤W; omega,by change W≤10613360; omega⟩
    ·exact ⟨row65_22,row65_22_ok,rfl,by change 10613361≤W; omega,by change W≤11449557; omega⟩
   ·by_cases cut12070172:W≤12070172
    ·exact ⟨row65_23,row65_23_ok,rfl,by change 11449558≤W; omega,by change W≤12070172; omega⟩
    ·by_cases cut12535634:W≤12535634
     ·exact ⟨row65_24,row65_24_ok,rfl,by change 12070173≤W; omega,by change W≤12535634; omega⟩
     ·exact ⟨row65_25,row65_25_ok,rfl,by change 12535635≤W; omega,by change W≤12953822; omega⟩
  ·by_cases cut14943180:W≤14943180
   ·by_cases cut13424284:W≤13424284
    ·exact ⟨row65_26,row65_26_ok,rfl,by change 12953823≤W; omega,by change W≤13424284; omega⟩
    ·by_cases cut14063819:W≤14063819
     ·exact ⟨row65_27,row65_27_ok,rfl,by change 13424285≤W; omega,by change W≤14063819; omega⟩
     ·exact ⟨row65_28,row65_28_ok,rfl,by change 14063820≤W; omega,by change W≤14943180; omega⟩
   ·by_cases cut16200392:W≤16200392
    ·exact ⟨row65_29,row65_29_ok,rfl,by change 14943181≤W; omega,by change W≤16200392; omega⟩
    ·by_cases cut18027279:W≤18027279
     ·exact ⟨row65_30,row65_30_ok,rfl,by change 16200393≤W; omega,by change W≤18027279; omega⟩
     ·exact ⟨row65_31,row65_31_ok,rfl,by change 18027280≤W; omega,by change W≤20693413; omega⟩
 ·by_cases cut13882099:W≤13882099
  ·by_cases cut13161118:W≤13161118
   ·by_cases cut12583055:W≤12583055
    ·by_cases cut12133597:W≤12133597
     ·exact ⟨row65_32,row65_32_ok,rfl,by change 11534322≤W; omega,by change W≤12133597; omega⟩
     ·exact ⟨row65_33,row65_33_ok,rfl,by change 12133598≤W; omega,by change W≤12583055; omega⟩
    ·by_cases cut12920149:W≤12920149
     ·exact ⟨row65_34,row65_34_ok,rfl,by change 12583056≤W; omega,by change W≤12920149; omega⟩
     ·exact ⟨row65_35,row65_35_ok,rfl,by change 12920150≤W; omega,by change W≤13161118; omega⟩
   ·by_cases cut13507657:W≤13507657
    ·by_cases cut13353140:W≤13353140
     ·exact ⟨row65_36,row65_36_ok,rfl,by change 13161119≤W; omega,by change W≤13353140; omega⟩
     ·exact ⟨row65_37,row65_37_ok,rfl,by change 13353141≤W; omega,by change W≤13507657; omega⟩
    ·by_cases cut13639238:W≤13639238
     ·exact ⟨row65_38,row65_38_ok,rfl,by change 13507658≤W; omega,by change W≤13639238; omega⟩
     ·by_cases cut13754372:W≤13754372
      ·exact ⟨row65_39,row65_39_ok,rfl,by change 13639239≤W; omega,by change W≤13754372; omega⟩
      ·exact ⟨row65_40,row65_40_ok,rfl,by change 13754373≤W; omega,by change W≤13882099; omega⟩
  ·by_cases cut14747447:W≤14747447
   ·by_cases cut14233729:W≤14233729
    ·by_cases cut14036768:W≤14036768
     ·exact ⟨row65_41,row65_41_ok,rfl,by change 13882100≤W; omega,by change W≤14036768; omega⟩
     ·exact ⟨row65_42,row65_42_ok,rfl,by change 14036769≤W; omega,by change W≤14233729; omega⟩
    ·by_cases cut14466082:W≤14466082
     ·exact ⟨row65_43,row65_43_ok,rfl,by change 14233730≤W; omega,by change W≤14466082; omega⟩
     ·exact ⟨row65_44,row65_44_ok,rfl,by change 14466083≤W; omega,by change W≤14747447; omega⟩
   ·by_cases cut15613025:W≤15613025
    ·by_cases cut15096955:W≤15096955
     ·exact ⟨row65_45,row65_45_ok,rfl,by change 14747448≤W; omega,by change W≤15096955; omega⟩
     ·exact ⟨row65_46,row65_46_ok,rfl,by change 15096956≤W; omega,by change W≤15613025; omega⟩
    ·by_cases cut16427448:W≤16427448
     ·exact ⟨row65_47,row65_47_ok,rfl,by change 15613026≤W; omega,by change W≤16427448; omega⟩
     ·by_cases cut17553642:W≤17553642
      ·exact ⟨row65_48,row65_48_ok,rfl,by change 16427449≤W; omega,by change W≤17553642; omega⟩
      ·exact ⟨row65_49,row65_49_ok,rfl,by change 17553643≤W; omega,by change W≤20693413; omega⟩
 ·by_cases cut14199361:W≤14199361
  ·by_cases cut14057921:W≤14057921
   ·by_cases cut14025370:W≤14025370
    ·by_cases cut13924096:W≤13924096
     ·by_cases cut13821122:W≤13821122
      ·exact ⟨row65_50,row65_50_ok,rfl,by change 13631472≤W; omega,by change W≤13821122; omega⟩
      ·exact ⟨row65_51,row65_51_ok,rfl,by change 13821123≤W; omega,by change W≤13924096; omega⟩
     ·by_cases cut13979203:W≤13979203
      ·exact ⟨row65_52,row65_52_ok,rfl,by change 13924097≤W; omega,by change W≤13979203; omega⟩
      ·by_cases cut14009124:W≤14009124
       ·exact ⟨row65_53,row65_53_ok,rfl,by change 13979204≤W; omega,by change W≤14009124; omega⟩
       ·exact ⟨row65_54,row65_54_ok,rfl,by change 14009125≤W; omega,by change W≤14025370; omega⟩
    ·by_cases cut14038479:W≤14038479
     ·by_cases cut14033049:W≤14033049
      ·exact ⟨row65_55,row65_55_ok,rfl,by change 14025371≤W; omega,by change W≤14033049; omega⟩
      ·exact ⟨row65_56,row65_56_ok,rfl,by change 14033050≤W; omega,by change W≤14038479; omega⟩
     ·by_cases cut14044418:W≤14044418
      ·exact ⟨row65_57,row65_57_ok,rfl,by change 14038480≤W; omega,by change W≤14044418; omega⟩
      ·by_cases cut14050867:W≤14050867
       ·exact ⟨row65_58,row65_58_ok,rfl,by change 14044419≤W; omega,by change W≤14050867; omega⟩
       ·exact ⟨row65_59,row65_59_ok,rfl,by change 14050868≤W; omega,by change W≤14057921; omega⟩
   ·by_cases cut14103721:W≤14103721
    ·by_cases cut14074014:W≤14074014
     ·by_cases cut14065636:W≤14065636
      ·exact ⟨row65_60,row65_60_ok,rfl,by change 14057922≤W; omega,by change W≤14065636; omega⟩
      ·exact ⟨row65_61,row65_61_ok,rfl,by change 14065637≤W; omega,by change W≤14074014; omega⟩
     ·by_cases cut14083112:W≤14083112
      ·exact ⟨row65_62,row65_62_ok,rfl,by change 14074015≤W; omega,by change W≤14083112; omega⟩
      ·by_cases cut14092992:W≤14092992
       ·exact ⟨row65_63,row65_63_ok,rfl,by change 14083113≤W; omega,by change W≤14092992; omega⟩
       ·exact ⟨row65_64,row65_64_ok,rfl,by change 14092993≤W; omega,by change W≤14103721; omega⟩
    ·by_cases cut14143779:W≤14143779
     ·by_cases cut14115624:W≤14115624
      ·exact ⟨row65_65,row65_65_ok,rfl,by change 14103722≤W; omega,by change W≤14115624; omega⟩
      ·by_cases cut14128922:W≤14128922
       ·exact ⟨row65_66,row65_66_ok,rfl,by change 14115625≤W; omega,by change W≤14128922; omega⟩
       ·exact ⟨row65_67,row65_67_ok,rfl,by change 14128923≤W; omega,by change W≤14143779; omega⟩
     ·by_cases cut14160377:W≤14160377
      ·exact ⟨row65_68,row65_68_ok,rfl,by change 14143780≤W; omega,by change W≤14160377; omega⟩
      ·by_cases cut14178790:W≤14178790
       ·exact ⟨row65_69,row65_69_ok,rfl,by change 14160378≤W; omega,by change W≤14178790; omega⟩
       ·exact ⟨row65_70,row65_70_ok,rfl,by change 14178791≤W; omega,by change W≤14199361; omega⟩
  ·by_cases cut14594978:W≤14594978
   ·by_cases cut14339738:W≤14339738
    ·by_cases cut14246983:W≤14246983
     ·by_cases cut14222021:W≤14222021
      ·exact ⟨row65_71,row65_71_ok,rfl,by change 14199362≤W; omega,by change W≤14222021; omega⟩
      ·exact ⟨row65_72,row65_72_ok,rfl,by change 14222022≤W; omega,by change W≤14246983; omega⟩
     ·by_cases cut14274676:W≤14274676
      ·exact ⟨row65_73,row65_73_ok,rfl,by change 14246984≤W; omega,by change W≤14274676; omega⟩
      ·by_cases cut14305181:W≤14305181
       ·exact ⟨row65_74,row65_74_ok,rfl,by change 14274677≤W; omega,by change W≤14305181; omega⟩
       ·exact ⟨row65_75,row65_75_ok,rfl,by change 14305182≤W; omega,by change W≤14339738; omega⟩
    ·by_cases cut14422926:W≤14422926
     ·by_cases cut14378885:W≤14378885
      ·exact ⟨row65_76,row65_76_ok,rfl,by change 14339739≤W; omega,by change W≤14378885; omega⟩
      ·exact ⟨row65_77,row65_77_ok,rfl,by change 14378886≤W; omega,by change W≤14422926; omega⟩
     ·by_cases cut14473161:W≤14473161
      ·exact ⟨row65_78,row65_78_ok,rfl,by change 14422927≤W; omega,by change W≤14473161; omega⟩
      ·by_cases cut14530068:W≤14530068
       ·exact ⟨row65_79,row65_79_ok,rfl,by change 14473162≤W; omega,by change W≤14530068; omega⟩
       ·exact ⟨row65_80,row65_80_ok,rfl,by change 14530069≤W; omega,by change W≤14594978; omega⟩
   ·by_cases cut15153842:W≤15153842
    ·by_cases cut14752380:W≤14752380
     ·by_cases cut14668509:W≤14668509
      ·exact ⟨row65_81,row65_81_ok,rfl,by change 14594979≤W; omega,by change W≤14668509; omega⟩
      ·exact ⟨row65_82,row65_82_ok,rfl,by change 14668510≤W; omega,by change W≤14752380; omega⟩
     ·by_cases cut14852632:W≤14852632
      ·exact ⟨row65_83,row65_83_ok,rfl,by change 14752381≤W; omega,by change W≤14852632; omega⟩
      ·by_cases cut14980297:W≤14980297
       ·exact ⟨row65_84,row65_84_ok,rfl,by change 14852633≤W; omega,by change W≤14980297; omega⟩
       ·exact ⟨row65_85,row65_85_ok,rfl,by change 14980298≤W; omega,by change W≤15153842; omega⟩
    ·by_cases cut16113649:W≤16113649
     ·by_cases cut15389755:W≤15389755
      ·exact ⟨row65_86,row65_86_ok,rfl,by change 15153843≤W; omega,by change W≤15389755; omega⟩
      ·by_cases cut15704920:W≤15704920
       ·exact ⟨row65_87,row65_87_ok,rfl,by change 15389756≤W; omega,by change W≤15704920; omega⟩
       ·exact ⟨row65_88,row65_88_ok,rfl,by change 15704921≤W; omega,by change W≤16113649; omega⟩
     ·by_cases cut16678845:W≤16678845
      ·exact ⟨row65_89,row65_89_ok,rfl,by change 16113650≤W; omega,by change W≤16678845; omega⟩
      ·by_cases cut17372093:W≤17372093
       ·exact ⟨row65_90,row65_90_ok,rfl,by change 16678846≤W; omega,by change W≤17372093; omega⟩
       ·exact ⟨row65_91,row65_91_ok,rfl,by change 17372094≤W; omega,by change W≤20693413; omega⟩
 ·by_cases cut16321268:W≤16321268
  ·by_cases cut16015180:W≤16015180
   ·by_cases cut15887407:W≤15887407
    ·exact ⟨row65_92,row65_92_ok,rfl,by change 15728622≤W; omega,by change W≤15887407; omega⟩
    ·exact ⟨row65_93,row65_93_ok,rfl,by change 15887408≤W; omega,by change W≤16015180; omega⟩
   ·by_cases cut16161919:W≤16161919
    ·exact ⟨row65_94,row65_94_ok,rfl,by change 16015181≤W; omega,by change W≤16161919; omega⟩
    ·exact ⟨row65_95,row65_95_ok,rfl,by change 16161920≤W; omega,by change W≤16321268; omega⟩
  ·by_cases cut16691688:W≤16691688
   ·by_cases cut16491821:W≤16491821
    ·exact ⟨row65_96,row65_96_ok,rfl,by change 16321269≤W; omega,by change W≤16491821; omega⟩
    ·exact ⟨row65_97,row65_97_ok,rfl,by change 16491822≤W; omega,by change W≤16691688; omega⟩
   ·by_cases cut16913416:W≤16913416
    ·exact ⟨row65_98,row65_98_ok,rfl,by change 16691689≤W; omega,by change W≤16913416; omega⟩
    ·by_cases cut17161128:W≤17161128
     ·exact ⟨row65_99,row65_99_ok,rfl,by change 16913417≤W; omega,by change W≤17161128; omega⟩
     ·exact ⟨row65_100,row65_100_ok,rfl,by change 17161129≤W; omega,by change W≤20693413; omega⟩
 ·exact ⟨row65_101,row65_101_ok,rfl,by change 17825772≤W; omega,by change W≤20693413; omega⟩
 ·exact ⟨row65_102,row65_102_ok,rfl,by change 19922922≤W; omega,by change W≤20693413; omega⟩
open B6402Moments B6402LocalMoments B6402SeedCoordinates B6402MixedDegree
open B6402FilteredJets (localWeight)
open B6402PrimarySystem B6402QuotientSpace B6402WitnessRootLoad
private theorem global_cost (W s:ℕ):
  gMoment wY W s≤ varsKerDExact wY W s*(W/(wY-1)):=by
 unfold gMoment
 rw[←global_moment _ _ _ (by decide)]
 calc
  (∑ e:KerDIdx wY W s,grade e.1) ≤ ∑ _e:KerDIdx wY W s,W/(wY-1):=
  Finset.sum_le_sum fun e _=> global_grade_le _ _ _ (by decide) e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_kerDIdx _ _ _ (by decide),Nat.cast_id]
private theorem local_cost (m s:ℕ):localMoment m s≤ rankKerD m s*(s+2*m):=by
 rw[←local_moment]
 calc
  (∑ e:LocalBasisIdx m s,localWeight e.1) ≤ ∑ _e:LocalBasisIdx m s,(s+2*m):=
  Finset.sum_le_sum fun e _=> local_grade_le _ _ e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_localBasisIdx,Nat.cast_id]
private theorem actual_dimensions {E:Type*} [Fintype E] (μ k:E→ℕ)
  (W WF s T H:ℕ)
  (cG:1*(W/(wY-1))≤ T+1) (cF:1*((W-WF)/(wY-1))≤ T-H+1)
  (c₀: ∀ i,1*(s+2*μ i)≤ T+1) (c₁: ∀ i,1*(s-3+2*(μ i-k i))≤ T-H+1)
  (budget:(∑ i,(localSize (μ i) s 1 T-localSize (μ i-k i) (s-3) 1 (T-H))) <
   sourceSize wY W s 1 T-sourceSize wY (W-WF) (s-3) 1 (T-H)):
  (∑ i,Fintype.card (Seeds (μ i) s 1 T))+Fintype.card (Slots wY (W-WF) (s-3) 1 (T-H)) <
  Fintype.card (Slots wY W s 1 T)+(∑ i,Fintype.card (Seeds (μ i-k i) (s-3) 1 (T-H))):=by
 have dim₀ (i:E):=localSize_eq (μ i) s 1 T (c₀ i)
 have dim₁ (i:E):=localSize_eq (μ i-k i) (s-3) 1 (T-H) (c₁ i)
 simp_rw[←dim₀,←dim₁] at budget
 rw[Finset.sum_sub_distrib,←sourceSize_eq _ _ _ _ _ (by decide) cG,
  ←sourceSize_eq _ _ _ _ _ (by decide) cF] at budget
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
  (rankKerD_mono_left _ (Nat.sub_le _ _)).trans (rankKerD_mono_right _ (Nat.sub_le _ _))
 have le:rankKerD μ t.s≤rankKerD t.m t.s:=rankKerD_mono_left _ μmax
 -- Only the cofactor space pays for the height lost under multiplication.
 have amax:a≤rankKerD t.m (t.s-3):=
  rankKerD_mono_left _ ((Nat.sub_le μ k).trans μmax)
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
private theorem budget60 {ι:Type*} [Fintype ι] (t:Ticket) {lower W H:ℕ} (k:ι→ℕ)
 (hlo:lower≤W) (hN:Fintype.card ι=N) (ht:H≤t.height) (hh:H≤198)
 (h:(↑(∑ i,t.orderCost (k i)):ℤ)<t.base lower):
 (∑ i,(localSize (t.mu (k i)) t.s 1 t.height -
  localSize (t.mu (k i)-k i) (t.s-3) 1 (t.height-H))) <
 sourceSize wY t.weight t.s 1 t.height-sourceSize wY (t.weight-W) (t.s-3) 1 (t.height-H):=by
 have lc:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset ι))=>
  fee60 t (k i) H ht hh)
 simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,hN,nsmul_eq_mul] at lc
 apply lt_of_le_of_lt lc
 have v:varsKerDExact wY (t.weight-W) (t.s-3)≤varsKerDExact wY (t.weight-lower) (t.s-3):=
  B6401QuotBridge.varsKerDExact_mono_W wY (t.s-3) (by decide) (Nat.sub_le_sub_left hlo _)
 have cm:(0:ℤ)≤gMoment wY (t.weight-W) (t.s-3):=by positivity
 have cf:((varsKerDExact wY (t.weight-W) (t.s-3):ℤ)*((t.height-H:ℕ)+1)≤
  (varsKerDExact wY (t.weight-lower) (t.s-3):ℤ)*(t.height+1)):=by
  exact_mod_cast Nat.mul_le_mul v (Nat.add_le_add_right (Nat.sub_le t.height H) 1)
 have gm:(gMoment wY t.weight t.s:ℤ)≤(varsKerDExact wY t.weight t.s:ℤ)*↑(t.weight/(wY-1)):=by
  exact_mod_cast global_cost _ _
 unfold Ticket.base at h
 rw[←fmE_eq,←fmE_eq,←fmR_eq,←fmR_eq,Nat.cast_sum] at h
 unfold sourceSize
 simp only[Nat.cast_one,one_mul]
 nlinarith only[h,cm,cf,gm]
end
section
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402QuotientSpace B6402WitnessRootLoad
open B6407HybridP64 (linePow linePow_natDegree_le eval_linePow)
open P64Cofactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => BiPoly (Polynomial Fld)
theorem cubicRecovery60 (u₀ u₁:Idx→Fld) {W:ℕ}
  (f:KerDIdx wY W 3→Polynomial Fld)
  (F:ContactPoly (Polynomial Fld)) (hF:F = ∑ e,cC (f e)*kerDBasisPoly e.1)
  (hirr:Irreducible F) (hD:F.natDegree=3)
  (hW:wdeg wY F=W) (hZ:wYZ 1 F≤195)
  (k:Idx→ℕ)
  (hk: ∀ i:Idx,let L:= ∑ e,locC (f e) *
    kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ 1 i) e.1
   twOrdGE L (k i)∧∃ p q,p+q=k i∧twCoeff L p q≠0)
  (c:Interval) (t:Ticket) (ht:t.valid c.upper=true)
  (hlo:c.lower≤W) (hhi:W≤c.upper) (hWmin:3*(wY-1)≤W)
  (hs:(↑(∑ i,t.orderCost (k i)):ℤ)<t.base c.lower)
  (creditOK:t.credit≤∑ i,common65 (k i))
:
 ∃ R:Tri,R≠0∧R.natDegree≤t.degree c.upper∧
  (∀ j a,((R.coeff j).coeff a).natDegree≤t.resultantHeight) ∧
  ∀(z:Fld) (P:Fld[X]) (S:Finset Idx),P.natDegree≤wY→A≤S.card →
   (∀ i∈S,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
   evalContact (evalZContact F z) P=0 → triEval (F.coeff 3) z P≠0 →
   (t.credit≠0 → (evalZBiPoly (F.coeff 3) z).natDegree=2*5) → triEval R z P=0:=by
 classical
 unfold Ticket.valid at ht
 obtain ⟨_,hdeg,cap,load,_⟩:=of_decide_eq_true ht
 let H:=mixed 1 F
 let μ (i:Idx):=t.mu (k i)
 let axis:=BinaryIRSProfile.domain
 let y:=linePow u₀ u₁ 1
 have seed:H≤198:=by have h:=at_most_input 1 F;dsimp[H];omega
 have ht:H≤t.height:=seed.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans cap)))
 have μle i:μ i≤t.m:=Nat.sub_le _ _
 have cG:1*(t.weight/(wY-1))≤t.height+1:=by omega
 have cF:1*((t.weight-W)/(wY-1))≤t.height-H+1:=by
  simp only[one_mul]
  exact (Nat.div_le_div_right (Nat.sub_le t.weight W)).trans (by omega)
 have c₀ i:1*(t.s+2*μ i)≤t.height+1:=by have:=μle i;omega
 have c₁ i:1*(t.s-3+2*(μ i-k i))≤t.height-H+1:=by have:=μle i;omega
 have dim:=actual_dimensions μ k t.weight W t.s t.height H cG cF c₀ c₁
  (budget60 t k hlo BinaryIRSProfile.card_index ht seed hs)
 have inv:contactDeriv F=0:=by
  rw[hF]
  suffices ∀s:Finset (KerDIdx wY W 3),contactDeriv (∑e∈s,cC (f e)*kerDBasisPoly e.1)=0 from this _
  intro s
  induction s using Finset.induction_on with
  | empty=> ext n j i;simp[coeff_contactDeriv,coeff_dXBi]
  | insert a s ha ih=>rw[Finset.sum_insert ha,contactDeriv_add,ih,contactDeriv_mul,
     contactDeriv_cC,contactDeriv_kerDBasisPoly,zero_mul,mul_zero,add_zero,add_zero]
 obtain ⟨u,v,_,_,proper,primary,_,gS,gW,gT⟩:=B6402CombinedInterpolation.interpolate
  (β:=Fin 0) (ε:=Fin 0) (by decide:0< wY) hdeg ht μ k axis y
  (linePow_natDegree_le u₀ u₁ 1) f F hF le_rfl hirr (by omega) inv
  (B6401Main.irreducible_liftCRat_of_irred hirr (by omega)) (fun i=> (hk i).1) (fun i=> (hk i).2)
  0 (fun z _=> funext fun j=> Fin.elim0 j)
  (by simpa only [hW,hD,Fintype.card_fin,add_zero] using dim)
 let G:=source 1 t.height u
 let R:=resultant F G 3 t.s
 rw[hD] at proper
 have weight:=weightedSupportDegree_resultant_le F G wY W t.weight 3 t.s hW.le gW hWmin
 have degree:R.natDegree≤t.degree c.upper:=by
  apply (natDegree_le_weightedSupportDegree_div R wY (by decide)).trans
  apply Nat.div_le_div_right
  exact weight.trans (Nat.add_le_add_left (Nat.mul_le_mul_left t.s (Nat.sub_le_sub_right hhi _)) _)
 have hRZ:∀ j a,((R.coeff j).coeff a).natDegree≤t.resultantHeight:=by
  have rightCap:∀ j a b,(((G.coeff j).coeff a).coeff b).natDegree≤t.height:=by
   change mixed 1 G≤t.height at gT
   rw[mixed_le_iff] at gT
   intro j a b
   by_cases zero:((G.coeff j).coeff a).coeff b=0
   ·simp[zero]
   exact (Nat.le_add_right _ _).trans (gT j a b zero)
  exact degZ_resultant_le F G 3 t.s 198 t.height
   (fun j a b=> (natDegree_Z_le_of_wYZ hZ j a b).trans (by decide)) rightCap
 refine ⟨R,proper,degree,hRZ,?_⟩
 intro z P S deg many hit van nonzero goodDegree
 let fz:=evalZContact F z
 have lead:(fz.coeff 3).eval P≠0:=by
  simpa only [fz,evalZContact,coeff_map,coe_mapRingHom,triEval] using nonzero
 have wFz:wdeg wY fz≤W:=specialize_degree wY W F hW.le z
 have orders i:biMultGE (axis i) ((y i).eval z) (fz.coeff 3) (cubicMultiplicity (k i)):=by
  have loc:=twOrdGE_evalZLocal_sum (axis i) (y i) f z (hk i).1
  have rep:fz=∑ e,cC ((f e).eval z)*kerDBasisPoly e.1:=by
   change evalZContact F z=_
   rw[hF,evalZContact_sum_kerD]
  rw[rep]
  exact cubic_biMultGE (by decide) _ _ _ loc
 have hd' : t.credit≠0 → (fz.coeff 3).natDegree=2*5:=by
  intro hc
  simpa only [fz,evalZContact,Polynomial.coeff_map,coe_mapRingHom,evalZBiPoly] using goodDegree hc
 have allOrders (i:Idx) :
   biMultGE (axis i) (P.eval (axis i)) (fz.coeff 3)
     (if i∈S then cubicMultiplicity (k i) else t.used65 (k i)):=by
  by_cases hi:i∈S
  ·rw[if_pos hi]
   have hfit:(y i).eval z=P.eval (axis i):=by
    simpa only [y,axis,eval_linePow,pow_one] using (hit i hi).symm
   rw[←hfit]
   exact orders i
  rw[if_neg hi]
  by_cases hc:t.credit=0
  ·simp only [Ticket.used65,hc,if_true]
   intro a b hab
   omega
  have loc:=twOrdGE_evalZLocal_sum (axis i) (y i) f z (hk i).1
  have rep:fz=∑ e,cC ((f e).eval z)*kerDBasisPoly e.1:=by
   change evalZContact F z=_
   rw[hF,evalZContact_sum_kerD]
  have ord:=cubicMiss54 (by decide) (axis i) ((y i).eval z) (P.eval (axis i))
    _ loc (congrArg (fun g=> g.coeff 3) rep) (hd' hc)
  have lc:t.used65 (k i)≤leadingMultiplicity 5 (k i):=by
   simp only [Ticket.used65,if_neg hc]
   unfold common65 leadingMultiplicity
   split_ifs <;> omega
  exact fun a b h=> ord a b (h.trans_le lc)
 have gap:(∑ i,if i∈S then cubicMultiplicity (k i) else t.used65 (k i))≤W-3*(wY-1):=by
  exact sum_biMultGE_eval_le axis Finset.univ wY _ (fz.coeff 3) P _ deg
   (wdegBi_coeff_le wFz 3) lead (fun i _=>allOrders i)
 have credit:t.credit≤∑ i,t.used65 (k i):=by
  by_cases hc:t.credit=0
  ·rw[hc];exact Nat.zero_le _
  ·simpa only [Ticket.used65,if_neg hc] using creditOK
 have hbudget: t.weight<∑ i∈S,2*μ i:=by
  have pt (i:Idx): (if i∈S then t.demand else 0)+t.tilt*t.used65 (k i)≤
    (if i∈S then 2*μ i else 0)+t.tilt*(if i∈S then cubicMultiplicity (k i) else t.used65 (k i)):=by
   by_cases hi:i∈S
   ·simp only [if_pos hi]
    have mo:cubicMultiplicity (min (k i) t.m) - t.used65 (min (k i) t.m) +
        t.used65 (k i) ≤ cubicMultiplicity (k i):=by
     unfold Ticket.used65 common65 cubicMultiplicity
     split_ifs <;> omega
    have q:=Nat.mul_le_mul_left t.tilt mo
    rw[Nat.mul_add] at q
    unfold μ Ticket.mu Ticket.demand
    omega
   ·simp[hi]
  have pts:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pt i)
  have filt:Finset.univ.filter (·∈S)=S:=by ext i;simp
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,filt,
    Finset.sum_const,smul_eq_mul,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,Nat.mul_comm S.card] at pts
  have aa:=Nat.mul_le_mul_left t.demand many
  have cc:=Nat.mul_le_mul_left t.tilt credit
  have bb:=Nat.mul_le_mul_left t.tilt (gap.trans (Nat.sub_le_sub_right hhi (3*(wY-1))))
  rw[←Finset.mul_sum]
  clear * - pts aa bb cc load
  omega
 have vanG:evalContact (evalZContact G z) P=0:=by
  by_contra no
  have ords (i:Idx) (hi:i∈S):(Polynomial.X-C (axis i))^(2*μ i)∣evalContact (evalZContact G z) P:=by
   apply fitted (axis i) (y i) z P f (decode (width 1 t.height) u) _ _ (primary i) (hF ▸ van)
   simpa only [y,axis,eval_linePow,pow_one] using hit i hi
  have le:=sum_ord_univariate_le axis S _ no _ ords
  have cap:=natDegree_evalContact_le wY t.weight (by decide) (evalZContact G z) P deg (specialize_degree _ _ _ gW z)
  exact (not_lt_of_ge (le.trans cap)) hbudget
 exact triEval_resultant_eq_zero F G 3 t.s hD.le gS (by omega) z P van vanG
theorem cubic
  (u₀ u₁:Idx→Fld) (F:ContactPoly (Polynomial Fld))
  (hirr:Irreducible F) (hD:contactDeriv F=0)
  (hdeg:F.natDegree=3) (hW:wdeg wY F≤20693413) (hZ:wYZ 1 F≤195)
  (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧BadOn6410 u₀ u₁ (Az z))
  (hmatch: ∀ z∈S,∀ i,i∈Az z ↔
   (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (hvan: ∀ z∈S,evalContact (evalZContact F z) (P z)=0):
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
 have hf3_deriv:f3.derivative=0:=by
  have h:=congrArg (fun p:ContactPoly (Polynomial Fld)=> p.coeff 4) hD
  rw[coeff_contactDeriv,Polynomial.coeff_zero,
    Polynomial.coeff_eq_zero_of_natDegree_lt (p:=F) (by omega)] at h
  have hz:dXBi (0:BiPoly (Polynomial Fld))=0:=B6401FactorBound.dXBi_zero
  simpa [f3,hz] using h
 obtain ⟨b,hb⟩:=even_natDegree_of_derivative_zero (R:=Polynomial (Polynomial Fld)) hf3 hf3_deriv
 have hdb:f3.natDegree=2*b:=by omega
 have hweight:=wdegBiDom_coeff_le_of_wdeg (W:=W) (le_refl (wdeg wY F)) 3 hf3
 have hY:=wdegBiDom_ge_natDegree_mul wY f3 hf3
 have hw:wY=1048575:=rfl
 have hlo:(3+2*b)*wY-3≤W:=by
  dsimp only[f3] at hY hdb
  rw[hw] at hweight hY ⊢
  rw[hdb] at hY
  omega
 have hb8:b≤8:=by
  change W≤20693413 at hW
  rw[hw] at hlo
  omega
 have hdeg3:f3.natDegree≤16:=by omega
 have hheight: ∀ j i,((f3.coeff j).coeff i).natDegree≤195:=
  natDegree_Z_le_of_wYZ hZ 3
 classical
 let S_f3:=S.filter fun z=> triEval f3 z (P z)=0
 let S_d3:=S.filter fun z=> ¬ (evalZBiPoly f3 z≠0 ∧
  (evalZBiPoly f3 z).natDegree=f3.natDegree)
 let clean:=S.filter fun z=> triEval f3 z (P z)≠0 ∧
  (evalZBiPoly f3 z≠0∧(evalZBiPoly f3 z).natDegree=f3.natDegree)
 have liftMatch: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i:=
  fun z hz i hi=> (hmatch z hz i).mp hi
 have hs3:(S_f3.card:ℚ)≤99999999532:=by
  refine (card_le_of_biPoly_pow u₀ u₁ 1 le_rfl f3 16 195 hf3 hdeg3 hheight S_f3 P Az
   (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).1) (fun z hz=> (Finset.mem_filter.mp hz).2)
   (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.1)
   (fun z hz i hi=> by simpa only [pow_one] using liftMatch z (Finset.mem_filter.mp hz).1 i hi)
   (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.2)).trans ?_
  unfold arklibBoundPowQ;norm_num[N,wY,A]
 have hsd3:S_d3.card≤195:=card_evalZBiPoly_good_deg_le f3 hf3 hheight S
 have hclean:(clean.card:ℚ)≤quotCap:=by
  have pNonzero : CubicPolar67.polar F ≠ 0 :=
   CubicPolar67.polar_ne F hirr hdeg hirr.prime
  by_cases hnon:∃ z∈clean,triEval (CubicPolar67.polar F) z (P z)≠0
  ·obtain ⟨z₀,hz₀,hgood⟩:=hnon
   obtain ⟨hzS,hroot,hne,hd⟩:=Finset.mem_filter.mp hz₀
   obtain ⟨f,hF,_⟩:=(mem_kerD_iff_exists_unique_coords (wY:=wY) (W:=W) (s:=3) (by decide) F).mp
    ⟨hD,hdeg.le,le_rfl⟩
   let L (i:Idx):= ∑ e,locC (f e) *
    kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ 1 i) e.1
   let k (i:Idx):=exactTwOrd (L i)
   have hL (i:Idx):L i≠0:=localShift_ne_zero _ _ f (hF ▸ hirr.ne_zero)
   have hk (i:Idx):twOrdGE (L i) (k i)∧∃ p q,p+q=k i∧twCoeff (L i) p q≠0:=
    ⟨twOrdGE_exactTwOrd (hL i),exists_twCoeff_exactTwOrd (hL i)⟩
   let fz:=evalZBiPoly f3 z₀
   have hFz:fz=(∑ e:KerDIdx wY W 3,cC ((f e).eval z₀)*kerDBasisPoly e.1).coeff 3:=by
    rw[← evalZContact_sum_kerD,← hF]
    simp[fz,f3,evalZBiPoly,evalZContact]
   have hloc (i:Idx):=twOrdGE_evalZLocal_sum (BinaryIRSProfile.domain i) (linePow u₀ u₁ 1 i) f z₀ (hk i).1
   have hwt:wdegBi wY fz≤W-3*(wY-1):=by
    rw[wdegBi_le_iff]
    intro j i hn
    apply (wdegBiDom_le_iff _ _ _).mp (Nat.le_sub_of_add_le hweight) j i
    exact fun h=> hn (by simp[fz,f3,evalZBiPoly,h])
   have heval:fz.eval (P z₀)≠0:=hroot
   have hm:=sum_biMultGE_eval_le BinaryIRSProfile.domain Finset.univ wY _ fz (P z₀)
    (fun i=> if i∈Az z₀ then cubicMultiplicity (k i) else leadingMultiplicity b (k i)) (hP z₀ hzS).1 hwt heval (by
     intro i _
     by_cases hi:i∈Az z₀
     ·rw[if_pos hi,liftMatch z₀ hzS i hi,hFz]
      exact cubic_biMultGE (by decide) _ _ _ (by simpa [eval_linePow] using hloc i)
     ·rw[if_neg hi]
      exact cubicMiss54 (by decide) _ _ _ _ (hloc i) hFz (hd.trans hdb))
   have hdlc:fz.leadingCoeff.natDegree≤W-3*(wY-1)-2*b*wY:=by
    have hx:=(wdegBi_le_iff _ _ _).mp hwt fz.natDegree fz.leadingCoeff.natDegree
     (by rw[coeff_natDegree,coeff_natDegree];exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hne))
    rw[show fz.natDegree=2*b from hd.trans hdb] at hx
    omega
   have hlead:=sum_ord_univariate_le BinaryIRSProfile.domain Finset.univ fz.leadingCoeff
    (leadingCoeff_ne_zero.mpr hne) (fun i=> leadingMultiplicity b (k i)) (by
     intro i _
     exact leadingCoeff_pow_dvd (by decide) _ _ _ (hloc i) hFz (hd.trans hdb))
   have hWmin:3*(wY-1)≤W:=by norm_num[wY] at hlo ⊢;omega
   have hsum : (∑ i, if i∈Az z₀ then 4*k i-3 else 0) ≤ 2*W-3*(wY-1) := by
    have hv : (CubicPolar67.polar (evalZContact F z₀)).eval (P z₀) ≠ 0 := by
     rw [CubicPolar67.special]
     exact hgood
    have hdegz : (evalZContact F z₀).natDegree ≤ 3 :=
     (natDegree_map_le).trans hdeg.le
    refine CubicPolar67.hit_bound BinaryIRSProfile.domain (fun i=> (linePow u₀ u₁ 1 i).eval z₀)
     (Az z₀) (hP z₀ hzS).1 (fun i hi=> by simpa [eval_linePow] using liftMatch z₀ hzS i hi)
     (fun e=> (f e).eval z₀) (evalZContact F z₀) ?_ hdegz
     (specialize_degree wY W F le_rfl z₀) hWmin hv k hloc
    rw [hF,evalZContact_sum_kerD]
   obtain ⟨c,hc,hcb,hcl,hcu⟩:=interval_cover b W hb8 hlo hW
   obtain ⟨t,ht,hs,hcredit,b5⟩:=choose65 c hc k (Az z₀) BinaryIRSProfile.card_index (hP z₀ hzS).2.1
    (by
     rw [hcb]
     by_cases hb5 : b=5 ∨ b=6
     ·simpa only [fitOrder67,missOrder67,cap67,if_pos hb5] using
       hsum.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hcu) (3*(wY-1)))
     ·simpa only [fitOrder67,missOrder67,cap67,if_neg hb5] using
       hm.trans (Nat.sub_le_sub_right hcu (3*(wY-1)))) (by
     rw[hcb]
     exact hlead.trans (hdlc.trans (Nat.sub_le_sub_right (Nat.sub_le_sub_right hcu _) _)))
   have ht':=List.all_eq_true.mp hc.1 t ht
   obtain ⟨R,ne,deg,high,van⟩:=cubicRecovery60 u₀ u₁ f F hF hirr hdeg rfl (hZ.trans (by decide)) k hk c t ht'
    hcl hcu hWmin hs hcredit
   unfold Ticket.valid at ht'
   have cap:=(of_decide_eq_true ht').2.2.2.2
   exact (card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R (t.degree c.upper) t.resultantHeight ne deg high
    clean P Az (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).1)
    (fun z hz=> by
     obtain ⟨hzS,hne,_,hdegz⟩:=Finset.mem_filter.mp hz
     exact van z (P z) (Az z) (hP z hzS).1 (hP z hzS).2.1 (liftMatch z hzS) (hvan z hzS) hne
      (fun nonzero=>hdegz.trans (hdb.trans (by rw[←hcb,b5 nonzero]))))
    (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.1)
    (fun z hz i hi=>by simpa only [pow_one] using liftMatch z (Finset.mem_filter.mp hz).1 i hi)
    (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.2)).trans cap
  ·push Not at hnon
   refine (card_le_of_biPoly_pow u₀ u₁ 1 le_rfl (CubicPolar67.polar F) 38 390 pNonzero
     (CubicPolar67.y_bound (B:=19) F hW (by decide)) (CubicPolar67.seed_bound F hZ)
     clean P Az (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).1) hnon
     (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.1)
     (fun z hz i hi=> by simpa only [pow_one] using liftMatch z (Finset.mem_filter.mp hz).1 i hi)
     (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.2)).trans ?_
   unfold quotCap arklibBoundPowQ
   norm_num[N,wY,A]
 have hsub:S ⊆ clean ∪ (S_f3 ∪ S_d3):=by
  intro z hz
  simp only[Finset.mem_union,Finset.mem_filter,clean,S_f3,S_d3,hz,true_and]
  tauto
 have hsplit:S.card≤clean.card+(S_f3.card+S_d3.card):=
  (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
   (Nat.add_le_add_left (Finset.card_union_le _ _) _))
 have hs3n:S_f3.card≤99999999532:=by exact_mod_cast hs3
 have hcleann:clean.card≤quotCap:=by exact_mod_cast hclean
 unfold quotCap at hcleann
 omega
