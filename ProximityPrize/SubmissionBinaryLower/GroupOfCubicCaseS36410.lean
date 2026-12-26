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
abbrev A:ℕ:=1477380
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
 lowE:ℕ
 highE:ℕ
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
/-- For a leading coefficient of degree ten, charge exactly the part
    of the order we can use on a miss.  It is both an upper constraint
    on local ranks and a lower bound on the saved interpolation weight. -/
def cost69 (b k:ℕ):ℕ:=if b=5 then common65 k else leadingMultiplicity b k
theorem cost69_le (b k:ℕ):cost69 b k≤leadingMultiplicity b k:=by
 unfold cost69
 by_cases h:b=5
 ·subst b
  unfold leadingMultiplicity common65
  split_ifs <;> omega
 ·rw [if_neg h]
def Interval.leadingCost (c:Interval) (k:ℕ):ℤ:=
 (c.lead:ℤ)*cost69 c.b k
def Interval.guard65 (c:Interval) (t:Ticket):Bool:=
 decide (t.credit=0 ∨ (c.b=5 ∧ t.credit≤c.lowE))
def Interval.valid (c:Interval):Prop:=
 c.tickets.all (Ticket.valid c.upper)=true ∧
 (List.range (c.cutoff+1)).all (fun k=> decide
  (c.floor≤c.missCost k+c.leadingCost k-c.orderCost k ∧
   c.floor≤c.fitCost k+c.leadingCost k-c.orderCost k))=true ∧
 -(c.fit:ℤ)*A+(c.mult:ℤ)*(cap67 c.b c.upper:ℕ) +
  (c.lead:ℤ)*(c.highE:ℕ)-c.base<N*c.floor ∧ c.tickets.all c.guard65=true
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
theorem cost69_mono (b:ℕ):Monotone (cost69 b):=by
 intro j k h
 unfold cost69
 split
 ·unfold common65;omega
 ·exact leadingMultiplicity_mono b h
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
   (c.lead:ℤ) * ↑(∑ i,cost69 c.b (k i)):=by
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
  (hlead: ∑ i,cost69 c.b (k i)≤c.highE):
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
   exact_mod_cast cost69_mono c.b (min_le_left (k i) c.cutoff)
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
 have hd:(c.lead:ℤ)*↑(∑ i,cost69 c.b (k i)) ≤
   (c.lead:ℤ)*(c.highE:ℕ):=
  mul_le_mul_of_nonneg_left (by exact_mod_cast hlead) (by positivity)
 linarith [hc.2.2.1]
theorem choose65 {ι:Type*} [Fintype ι] [DecidableEq ι] (c:Interval) (hc:c.valid) (k:ι→ℕ) (fit:Finset ι)
  (hN:Fintype.card ι=N) (hfit:A≤fit.card)
  (hmult:(∑ i,if i∈fit then fitOrder67 c.b (k i) else missOrder67 c.b (k i))≤cap67 c.b c.upper)
  (hlo:c.lowE≤∑ i,cost69 c.b (k i))
  (hlead: ∑ i,cost69 c.b (k i)≤c.highE):
  ∃ t∈c.tickets,(↑(∑ i,t.orderCost (k i)):ℤ)<t.base c.lower ∧
    t.credit ≤ ∑ i,common65 (k i) ∧ (t.credit≠0 → c.b=5):=by
 obtain ⟨t,ht,h⟩:=exists_ticket c hc k fit hN hfit hmult hlead
 have guard:=List.all_eq_true.mp hc.2.2.2 t ht
 unfold Interval.guard65 at guard
 rcases of_decide_eq_true guard with hz | ⟨hb,hcredit⟩
 ·exact ⟨t,ht,h,by omega,by simp[hz]⟩
 have ok:=hcredit.trans hlo
 simp only [cost69,hb,if_true] at ok
 exact ⟨t,ht,h,ok,fun _=>hb⟩
def bx69_0:Interval:=⟨0,3145722,6076047,0,165953351999999840,0,-6541327958000000320,[⟨13,3,0,13829446,38411879,0,1000000000⟩],0,2930325⟩
theorem bx69_0_ok:bx69_0.valid:=by decide +kernel
def bx69_1:Interval:=⟨0,6076048,8193665,0,141917949999999856,0,-5719293385000000432,[⟨12,3,0,14191795,35457119,0,1000000000⟩],0,5047943⟩
theorem bx69_1_ok:bx69_1.valid:=by decide +kernel
def bx69_2:Interval:=⟨0,8193666,9963861,0,61190945999999968,0,-5704355966000000160,[⟨12,3,0,13597988,35457119,0,1000000000⟩],0,6818139⟩
theorem bx69_2_ok:bx69_2.valid:=by decide +kernel
def bx69_3:Interval:=⟨0,9963862,12536177,0,57351456000000136,0,-5346430175999999592,[⟨12,3,0,12744768,35457119,0,1000000000⟩],0,9390455⟩
theorem bx69_3_ok:bx69_3.valid:=by decide +kernel
def bx69_4:Interval:=⟨0,12536178,16294170,0,40122446999999896,0,-3918625657000000728,[⟨10,3,0,13374149,29547599,0,1000000000⟩],0,13148448⟩
theorem bx69_4_ok:bx69_4.valid:=by decide +kernel
def bx69_5:Interval:=⟨0,16294171,20693413,0,194242281999999808,0,-5946802172000001728,[⟨16,5,0,7470857,47276159,0,1000000000⟩],0,17547691⟩
theorem bx69_5_ok:bx69_5.valid:=by decide +kernel
def bx69_6:Interval:=⟨1,5242872,7566487,727,0,147115639000002688,-6499836413999998039,[⟨13,3,0,13374149,38411879,0,1000000000⟩],0,2323615⟩
theorem bx69_6_ok:bx69_6.valid:=by decide +kernel
def bx69_7:Interval:=⟨1,7566488,9236587,0,0,138294459999999072,-5711561198000001856,[⟨12,3,0,13829446,35457119,0,1000000000⟩],0,3993715⟩
theorem bx69_7_ok:bx69_7.valid:=by decide +kernel
def bx69_8:Interval:=⟨1,9236588,10456543,0,0,120367340999999120,-5550271835000002640,[⟨12,3,0,13374149,35457119,0,1000000000⟩],0,5213671⟩
theorem bx69_8_ok:bx69_8.valid:=by decide +kernel
def bx69_9:Interval:=⟨1,10456544,11981489,116530875000000720,58265437500000312,0,-5548164437499999784,[⟨12,3,0,12947875,35457119,0,1000000000⟩],0,6738617⟩
theorem bx69_9_ok:bx69_9.valid:=by decide +kernel
def bx69_10:Interval:=⟨1,11981490,14245081,76289299999972128,38144649999989248,0,-3700031050000053760,[⟨9,3,0,15257860,26592839,0,1000000000⟩],0,9002209⟩
theorem bx69_10_ok:bx69_10.valid:=by decide +kernel
def bx69_11:Interval:=⟨1,14245082,17552047,55792624000028528,27896312000012424,0,-3417298219999941560,[⟨9,3,0,13948156,26592839,0,1000000000⟩],0,12309175⟩
theorem bx69_11_ok:bx69_11.valid:=by decide +kernel
def bx69_12:Interval:=⟨1,17552048,20693413,388484563999999808,194242281999999936,0,-6335286736000000448,[⟨16,5,0,7470857,47276159,0,1000000000⟩],0,15450541⟩
theorem bx69_12_ok:bx69_12.valid:=by decide +kernel
def bx69_13:Interval:=⟨2,7340022,9074396,0,0,138294460000000448,-5849855658000000000,[⟨12,3,0,13829446,35457119,0,1000000000⟩],0,1734374⟩
theorem bx69_13_ok:bx69_13.valid:=by decide +kernel
def bx69_14:Interval:=⟨2,9074397,10341303,0,0,125479350000001456,-6248871629999998544,[⟨13,3,0,12547935,38411879,0,1000000000⟩],0,3001281⟩
theorem bx69_14_ok:bx69_14.valid:=by decide +kernel
def bx69_15:Interval:=⟨2,10341304,11256841,0,0,118418049000002512,-5578805863999997488,[⟨12,3,0,13157561,35457119,0,1000000000⟩],0,3916819⟩
theorem bx69_15_ok:bx69_15.valid:=by decide +kernel
def bx69_16:Interval:=⟨2,11256842,11979257,194695878000000064,52418121000000240,0,-4545399920999999344,[⟨10,3,0,14976606,29547599,0,1000000000⟩],0,4639235⟩
theorem bx69_16_ok:bx69_16.valid:=by decide +kernel
def bx69_17:Interval:=⟨2,11979258,13000799,157001230000014080,39250307500003232,0,-3885780442499997920,[⟨9,3,0,15700123,26592839,0,1000000000⟩],0,5660777⟩
theorem bx69_17_ok:bx69_17.valid:=by decide +kernel
def bx69_18:Interval:=⟨2,13000800,14485227,168827051999997280,42206762999997928,0,-4291020905000011784,[⟨10,3,0,14068921,29547599,0,1000000000⟩],0,7145205⟩
theorem bx69_18_ok:bx69_18.valid:=by decide +kernel
def bx69_19:Interval:=⟨2,14485228,16688675,132649709999950704,33162427499985784,0,-4065713611500078648,[⟨10,3,0,13264971,29547599,0,1000000000⟩],0,9348653⟩
theorem bx69_19_ok:bx69_19.valid:=by decide +kernel
def bx69_20:Interval:=⟨2,16688676,19942524,78945365999999936,19736341499999980,0,-3309126591500000156,[⟨9,3,0,13157561,26592839,0,1000000000⟩],0,12602502⟩
theorem bx69_20_ok:bx69_20.valid:=by decide +kernel
def bx69_21:Interval:=⟨2,19942525,20693413,702260557999998592,175565139499999648,0,-6817157012500002464,[⟨16,5,0,7470857,47276159,0,1000000000⟩],0,13353391⟩
theorem bx69_21_ok:bx69_21.valid:=by decide +kernel
def bx69_22:Interval:=⟨3,9437172,10602368,0,0,120367341000000608,-5791006517000000000,[⟨12,3,0,13374149,35457119,0,1000000000⟩],0,1165196⟩
theorem bx69_22_ok:bx69_22.valid:=by decide +kernel
def bx69_23:Interval:=⟨3,10602369,11430750,0,0,105811475000005184,-4549893425000000000,[⟨10,3,0,15115925,29547599,0,1000000000⟩],0,1993578⟩
theorem bx69_23_ok:bx69_23.valid:=by decide +kernel
def bx69_24:Interval:=⟨3,11430751,12042329,0,0,89859636000028608,-4522935011999971392,[⟨10,3,0,14976606,29547599,0,1000000000⟩],0,2605157⟩
theorem bx69_24_ok:bx69_24.valid:=by decide +kernel
def bx69_25:Interval:=⟨3,12042330,12503402,162703,32641,80047444999970000,-3922324805000029498,[⟨9,3,0,16009489,26592839,0,1000000000⟩],0,3066230⟩
theorem bx69_25_ok:bx69_25.valid:=by decide +kernel
def bx69_26:Interval:=⟨3,12503403,12910443,72868209999813280,14573641999962518,58294568000049648,-4430387167999976358,[⟨10,3,0,14573642,29547599,0,1000000000⟩],0,3473271⟩
theorem bx69_26_ok:bx69_26.valid:=by decide +kernel
def bx69_27:Interval:=⟨3,12910444,13336565,187168663000002560,34030665999999328,0,-3386051267000007264,[⟨8,3,0,17015333,23638079,0,1000000000⟩],0,3899393⟩
theorem bx69_27_ok:bx69_27.valid:=by decide +kernel
def bx69_28:Interval:=⟨3,13336566,13929141,183329267000007360,33332593999997440,0,-3316593103000025280,[⟨8,3,0,16666297,23638079,0,1000000000⟩],0,4491969⟩
theorem bx69_28_ok:bx69_28.valid:=by decide +kernel
def bx69_29:Interval:=⟨3,13929142,14743934,209672484000013376,37441515000021520,0,-3766616408999935440,[⟨9,3,0,14976606,26592839,0,1000000000⟩],0,5306762⟩
theorem bx69_29_ok:bx69_29.valid:=by decide +kernel
def bx69_30:Interval:=⟨3,14743935,15864275,203969820000002592,33994970000000208,0,-4235773262000001136,[⟨10,3,0,13597988,29547599,0,1000000000⟩],0,6427103⟩
theorem bx69_30_ok:bx69_30.valid:=by decide +kernel
def bx69_31:Interval:=⟨3,15864276,17509776,167377872000001216,27896312000000408,0,-3528883467999998776,[⟨9,3,0,13948156,26592839,0,1000000000⟩],0,8072604⟩
theorem bx69_31_ok:bx69_31.valid:=by decide +kernel
def bx69_32:Interval:=⟨3,17509777,20693413,77686853999998896,12947808999999972,0,-2421240283000000140,[⟨7,4,0,12947809,20683319,0,1000000000⟩],0,11256241⟩
theorem bx69_32_ok:bx69_32.valid:=by decide +kernel
def bx69_33:Interval:=⟨4,11534322,12120181,0,0,89038986000002432,-4570667948000000000,[⟨10,3,0,14839831,29547599,0,1000000000⟩],0,585859⟩
theorem bx69_33_ok:bx69_33.valid:=by decide +kernel
def bx69_34:Interval:=⟨4,12120182,12559577,0,0,88233192000001328,-4529303856000000000,[⟨10,3,0,14705532,29547599,0,1000000000⟩],0,1025255⟩
theorem bx69_34_ok:bx69_34.valid:=by decide +kernel
def bx69_35:Interval:=⟨4,12559578,12890841,0,0,87441851999998784,-4488681736000001216,[⟨10,3,0,14573642,29547599,0,1000000000⟩],0,1356519⟩
theorem bx69_35_ok:bx69_35.valid:=by decide +kernel
def bx69_36:Interval:=⟨4,12890842,13128938,0,0,86664581999995696,-4448781876000004304,[⟨10,3,0,14444097,29547599,0,1000000000⟩],0,1594616⟩
theorem bx69_36_ok:bx69_36.valid:=by decide +kernel
def bx69_37:Interval:=⟨4,13128939,13314021,86664581999988176,14444096999998038,57776388000004272,-4463225972999997986,[⟨10,3,0,14444097,29547599,0,1000000000⟩],0,1779699⟩
theorem bx69_37_ok:bx69_37.valid:=by decide +kernel
def bx69_38:Interval:=⟨4,13314022,13461509,85901010000013776,14316835000002254,57267339999996960,-4423902015000002506,[⟨10,3,0,14316835,29547599,0,1000000000⟩],0,1927187⟩
theorem bx69_38_ok:bx69_38.valid:=by decide +kernel
def bx69_39:Interval:=⟨4,13461510,13583648,93299286000036464,15549881000006010,46649642999997872,-3903020131000006414,[⟨9,3,0,15549881,26592839,0,1000000000⟩],0,2049326⟩
theorem bx69_39_ok:bx69_39.valid:=by decide +kernel
def bx69_40:Interval:=⟨4,13583649,13690520,92414916000000048,15402486000000466,46207457999999896,-3866023985999999638,[⟨9,3,0,15402486,26592839,0,1000000000⟩],0,2156198⟩
theorem bx69_40_ok:bx69_40.valid:=by decide +kernel
def bx69_41:Interval:=⟨4,13690521,13787373,200232318000060128,30804972000010144,15402485999988304,-3896828958000009408,[⟨9,3,0,15402486,26592839,0,1000000000⟩],0,2253051⟩
theorem bx69_41_ok:bx69_41.valid:=by decide +kernel
def bx69_42:Interval:=⟨4,13787374,13900872,200232317999984256,30804971999994912,15402486000000040,-3896828958000019832,[⟨9,3,0,15402486,26592839,0,1000000000⟩],0,2366550⟩
theorem bx69_42_ok:bx69_42.valid:=by decide +kernel
def bx69_43:Interval:=⟨4,13900873,14040085,216147829956446560,33267970349821416,0,-3881639117203674721,[⟨9,3,0,15257860,26592839,0,985483599⟩,⟨13,5,1,12947743,26040136,0,14516401⟩],0,2505763⟩
theorem bx69_43_ok:bx69_43.valid:=by decide +kernel
def bx69_44:Interval:=⟨4,14040086,14216277,216147829956452416,33267970349821332,0,-3881639117203674973,[⟨9,3,0,15257860,26592839,0,985483599⟩,⟨13,5,1,12947743,25863944,0,14516401⟩],0,2681955⟩
theorem bx69_44_ok:bx69_44.valid:=by decide +kernel
def bx69_45:Interval:=⟨4,14216278,14421376,213379043833305536,32827545205124568,0,-3348409611075524462,[⟨7,3,0,17955418,20683319,0,457070189⟩,⟨9,3,0,15115925,26592839,0,542929811⟩],0,2887054⟩
theorem bx69_45_ok:bx69_45.valid:=by decide +kernel
def bx69_46:Interval:=⟨4,14421377,14674545,211245224521993888,32499265311070084,0,-3314925062129397792,[⟨7,3,0,17759181,20683319,0,457499494⟩,⟨9,3,0,14976606,26592839,0,542500506⟩],0,3140223⟩
theorem bx69_46_ok:bx69_46.valid:=by decide +kernel
def bx69_47:Interval:=⟨4,14674546,14983095,210194257001484032,32337578000191472,0,-3249926589000526672,[⟨8,3,0,16168789,23638079,0,1000000000⟩],0,3448773⟩
theorem bx69_47_ok:bx69_47.valid:=by decide +kernel
def bx69_48:Interval:=⟨4,14983096,15390477,220868260638692576,31552608662670512,0,-3052714888047031686,[⟨7,4,0,15549815,20683319,0,507282702⟩,⟨8,3,0,16009489,23638079,0,492717298⟩],0,3856155⟩
theorem bx69_48_ok:bx69_48.valid:=by decide +kernel
def bx69_49:Interval:=⟨4,15390478,16084299,215634331413468896,30804904487638548,0,-2980374509223085194,[⟨7,4,0,15115859,20683319,0,509479886⟩,⟨8,3,0,15700123,23638079,0,490520114⟩],0,4549977⟩
theorem bx69_49_ok:bx69_49.valid:=by decide +kernel
def bx69_50:Interval:=⟨4,16084300,17065407,235919542444608128,33702791777801152,0,-3009177837563139029,[⟨7,4,0,14573576,20683319,0,660741679⟩,⟨9,3,0,14191795,26592839,0,339258321⟩],0,5531085⟩
theorem bx69_50_ok:bx69_50.valid:=by decide +kernel
def bx69_51:Interval:=⟨4,17065408,18506410,111584719999999056,13948089999999880,0,-2636189010000000376,[⟨7,4,0,13948090,20683319,0,1000000000⟩],0,6972088⟩
theorem bx69_51_ok:bx69_51.valid:=by decide +kernel
def bx69_52:Interval:=⟨4,18506411,20693413,103582471999999904,12947808999999990,0,-2447135901000000030,[⟨7,4,0,12947809,20683319,0,1000000000⟩],0,9159091⟩
theorem bx69_52_ok:bx69_52.valid:=by decide +kernel
def bx69_53:Interval:=⟨5,13631472,13812502,327302827499990080,19253107499999376,61609943999999504,-3927633930000000688,[⟨9,3,0,15402486,26592839,0,1000000000⟩],0,181030⟩
theorem bx69_53_ok:bx69_53.valid:=by decide +kernel
def bx69_54:Interval:=⟨5,13812503,13910357,327302827499988736,19253107499999364,61609944000002528,-3927633930000000000,[⟨9,3,0,15402486,26592839,0,1000000000⟩],0,278885⟩
theorem bx69_54_ok:bx69_54.valid:=by decide +kernel
def bx69_55:Interval:=⟨5,13910358,13962936,324229524999969600,19072324999998240,61031440000001328,-3890754300000000000,[⟨9,3,0,15257860,26592839,0,1000000000⟩],0,331464⟩
theorem bx69_55_ok:bx69_55.valid:=by decide +kernel
def bx69_56:Interval:=⟨5,13962937,13991382,324229525000012224,19072325000000696,61031439999998032,-3890754300000003176,[⟨9,3,0,15257860,26592839,0,1000000000⟩],0,359910⟩
theorem bx69_56_ok:bx69_56.valid:=by decide +kernel
def bx69_57:Interval:=⟨5,13991383,14006670,324229524999987584,19072324999999344,61031439999992200,-3890754300000007800,[⟨9,3,0,15257860,26592839,0,1000000000⟩],0,375198⟩
theorem bx69_57_ok:bx69_57.valid:=by decide +kernel
def bx69_58:Interval:=⟨5,14006671,14029015,324229524999987584,19072324999999344,61031439999992200,-3890754300000007800,[⟨9,3,0,15257860,26592839,0,1000000000⟩],0,374674⟩
theorem bx69_58_ok:bx69_58.valid:=by decide +kernel
def bx69_59:Interval:=⟨5,14006671,14029015,0,0,26875027776780856,-3957958637837180800,[⟨9,3,0,15257860,26592839,0,960757672⟩,⟨19,3,2,12451781,35123203,374675,39242328⟩],374675,397543⟩
theorem bx69_59_ok:bx69_59.valid:=by decide +kernel
def bx69_60:Interval:=⟨5,14029016,14046810,324229524999987584,19072324999999344,61031439999992200,-3890754300000007800,[⟨9,3,0,15257860,26592839,0,1000000000⟩],0,380720⟩
theorem bx69_60_ok:bx69_60.valid:=by decide +kernel
def bx69_61:Interval:=⟨5,14029016,14046810,0,0,26875027776780856,-3957958637837180800,[⟨9,3,0,15257860,26592839,0,960757672⟩,⟨19,3,2,12451781,35099705,380721,39242328⟩],380721,415338⟩
theorem bx69_61_ok:bx69_61.valid:=by decide +kernel
def bx69_62:Interval:=⟨5,14046811,14070136,324229524999987584,19072324999999344,61031439999992200,-3890754300000007800,[⟨9,3,0,15257860,26592839,0,1000000000⟩],0,379487⟩
theorem bx69_62_ok:bx69_62.valid:=by decide +kernel
def bx69_63:Interval:=⟨5,14046811,14070136,0,0,26875027776780856,-3957958637837180800,[⟨9,3,0,15257860,26592839,0,960757672⟩,⟨19,3,2,12451781,35050587,379488,39242328⟩],379488,399800⟩
theorem bx69_63_ok:bx69_63.valid:=by decide +kernel
def bx69_64:Interval:=⟨5,14046811,14070136,0,0,27249874000147668,-3954986633712267832,[⟨9,3,0,15257860,26592839,0,956260165⟩,⟨18,4,2,12263760,32136453,399801,43739835⟩],399801,438664⟩
theorem bx69_64_ok:bx69_64.valid:=by decide +kernel
def bx69_65:Interval:=⟨5,14070137,14090854,324229525000017088,19072325000001024,61031439999995096,-3890754300000004904,[⟨9,3,0,15257860,26592839,0,1000000000⟩],0,384032⟩
theorem bx69_65_ok:bx69_65.valid:=by decide +kernel
def bx69_66:Interval:=⟨5,14070137,14090854,0,0,26875027776780856,-3957958637837180800,[⟨9,3,0,15257860,26592839,0,960757672⟩,⟨19,3,2,12451781,35018241,384033,39242328⟩],384033,409508⟩
theorem bx69_66_ok:bx69_66.valid:=by decide +kernel
def bx69_67:Interval:=⟨5,14070137,14090854,0,0,27249874000147668,-3954986633712267832,[⟨9,3,0,15257860,26592839,0,956260165⟩,⟨18,4,2,12263760,32114433,409509,43739835⟩],409509,459382⟩
theorem bx69_67_ok:bx69_67.valid:=by decide +kernel
def bx69_68:Interval:=⟨5,14090855,14109291,324229524999980288,19072324999998792,61031439999998936,-3890754300000001064,[⟨9,3,0,15257860,26592839,0,1000000000⟩],0,388048⟩
theorem bx69_68_ok:bx69_68.valid:=by decide +kernel
def bx69_69:Interval:=⟨5,14090855,14109291,0,0,26875027776780856,-3957958637837180800,[⟨9,3,0,15257860,26592839,0,960757672⟩,⟨19,3,2,12451781,34989399,388049,39242328⟩],388049,417763⟩
theorem bx69_69_ok:bx69_69.valid:=by decide +kernel
def bx69_70:Interval:=⟨5,14090855,14109291,0,0,27249874000147668,-3954986633712267832,[⟨9,3,0,15257860,26592839,0,956260165⟩,⟨18,4,2,12263760,32094069,417764,43739835⟩],417764,477819⟩
theorem bx69_70_ok:bx69_70.valid:=by decide +kernel
def bx69_71:Interval:=⟨5,14109292,14133503,0,0,61031439999999656,-3890754300000000344,[⟨9,3,0,15257860,26592839,0,1000000000⟩],0,388564⟩
theorem bx69_71_ok:bx69_71.valid:=by decide +kernel
def bx69_72:Interval:=⟨5,14109292,14133503,0,0,27121800264138684,-3914923152076328491,[⟨9,3,0,15257860,26592839,0,960033773⟩,⟨17,3,2,14316835,29032487,388565,39966227⟩],388565,405426⟩
theorem bx69_72_ok:bx69_72.valid:=by decide +kernel
def bx69_73:Interval:=⟨5,14109292,14133503,0,0,27249874000147668,-3954986633712267832,[⟨9,3,0,15257860,26592839,0,956260165⟩,⟨18,4,2,12263760,32020971,405427,43739835⟩],405427,437001⟩
theorem bx69_73_ok:bx69_73.valid:=by decide +kernel
def bx69_74:Interval:=⟨5,14109292,14133503,0,0,27249874000147668,-3954986633712267832,[⟨9,3,0,15257860,26592839,0,956260165⟩,⟨18,4,2,12263760,32084121,437002,43739835⟩],437002,502031⟩
theorem bx69_74_ok:bx69_74.valid:=by decide +kernel
def bx69_75:Interval:=⟨5,14133504,14163731,0,0,61031440000001320,-3890754300000000000,[⟨9,3,0,15257860,26592839,0,1000000000⟩],0,406723⟩
theorem bx69_75_ok:bx69_75.valid:=by decide +kernel
def bx69_76:Interval:=⟨5,14133504,14163731,0,0,27121800264138684,-3914923152076328491,[⟨9,3,0,15257860,26592839,0,960033773⟩,⟨17,3,2,14316835,29008349,406724,39966227⟩],406724,424802⟩
theorem bx69_76_ok:bx69_76.valid:=by decide +kernel
def bx69_77:Interval:=⟨5,14133504,14163731,0,0,27249874000147668,-3954986633712267832,[⟨9,3,0,15257860,26592839,0,956260165⟩,⟨18,4,2,12263760,31999267,424803,43739835⟩],424803,459897⟩
theorem bx69_77_ok:bx69_77.valid:=by decide +kernel
def bx69_78:Interval:=⟨5,14133504,14163731,0,0,27249874000147668,-3954986633712267832,[⟨9,3,0,15257860,26592839,0,956260165⟩,⟨18,4,2,12263760,32069457,459898,43739835⟩],459898,532259⟩
theorem bx69_78_ok:bx69_78.valid:=by decide +kernel
def bx69_79:Interval:=⟨5,14163732,14201392,0,0,61031439999999504,-3890754300000000496,[⟨9,3,0,15257860,26592839,0,1000000000⟩],0,429394⟩
theorem bx69_79_ok:bx69_79.valid:=by decide +kernel
def bx69_80:Interval:=⟨5,14163732,14201392,0,0,27121800264138684,-3914923152076328491,[⟨9,3,0,15257860,26592839,0,960033773⟩,⟨17,3,2,14316835,28978369,429395,39966227⟩],429395,449133⟩
theorem bx69_80_ok:bx69_80.valid:=by decide +kernel
def bx69_81:Interval:=⟨5,14163732,14201392,0,0,27249874000147668,-3954986633712267832,[⟨9,3,0,15257860,26592839,0,956260165⟩,⟨18,4,2,12263760,31972607,449134,43739835⟩],449134,488601⟩
theorem bx69_81_ok:bx69_81.valid:=by decide +kernel
def bx69_82:Interval:=⟨5,14163732,14201392,0,0,27249874000147668,-3954986633712267832,[⟨9,3,0,15257860,26592839,0,956260165⟩,⟨18,4,2,12263760,32051543,488602,43739835⟩],488602,569920⟩
theorem bx69_82_ok:bx69_82.valid:=by decide +kernel
def bx69_83:Interval:=⟨5,14201393,14248148,0,0,61031439999997496,-3890754300000002504,[⟨9,3,0,15257860,26592839,0,1000000000⟩],0,457639⟩
theorem bx69_83_ok:bx69_83.valid:=by decide +kernel
def bx69_84:Interval:=⟨5,14201393,14248148,0,0,27121800264139128,-3914923152076328047,[⟨9,3,0,15257860,26592839,0,960033773⟩,⟨17,3,2,14316835,28941347,457640,39966227⟩],457640,479744⟩
theorem bx69_84_ok:bx69_84.valid:=by decide +kernel
def bx69_85:Interval:=⟨5,14201393,14248148,0,0,27249874000147668,-3954986633712267832,[⟨9,3,0,15257860,26592839,0,956260165⟩,⟨18,4,2,12263760,31940317,479745,43739835⟩],479745,524355⟩
theorem bx69_85_ok:bx69_85.valid:=by decide +kernel
def bx69_86:Interval:=⟨5,14201393,14248148,0,0,27249874000147668,-3954986633712267832,[⟨9,3,0,15257860,26592839,0,956260165⟩,⟨18,4,2,12263760,32029539,524356,43739835⟩],524356,616676⟩
theorem bx69_86_ok:bx69_86.valid:=by decide +kernel
def bx69_87:Interval:=⟨5,14248149,14291616,0,0,61031440000007016,-3890754300000000000,[⟨9,3,0,15257860,26592839,0,1000000000⟩],0,492706⟩
theorem bx69_87_ok:bx69_87.valid:=by decide +kernel
def bx69_88:Interval:=⟨5,14248149,14291616,0,0,27249874000147668,-3954986633712267832,[⟨9,3,0,15257860,26592839,0,956260165⟩,⟨18,4,2,12263760,31879305,492707,43739835⟩],492707,546709⟩
theorem bx69_88_ok:bx69_88.valid:=by decide +kernel
def bx69_89:Interval:=⟨5,14248149,14291616,0,0,26085411524221060,-3941986203245291100,[⟨9,3,0,15257860,26592839,0,952298150⟩,⟨17,5,2,11992166,29032551,546710,47701850⟩],546710,660144⟩
theorem bx69_89_ok:bx69_89.valid:=by decide +kernel
def bx69_90:Interval:=⟨5,14291617,14344756,0,0,60463700000009880,-3854560875000000000,[⟨9,3,0,15115925,26592839,0,1000000000⟩],0,525302⟩
theorem bx69_90_ok:bx69_90.valid:=by decide +kernel
def bx69_91:Interval:=⟨5,14291617,14344756,0,0,27007373195531148,-3919790602434599240,[⟨9,3,0,15115925,26592839,0,956649412⟩,⟨18,4,2,12263760,31838217,525303,43350588⟩],525303,583945⟩
theorem bx69_91_ok:bx69_91.valid:=by decide +kernel
def bx69_92:Interval:=⟨5,14291617,14344756,0,0,25854226729024708,-3907049921571032372,[⟨9,3,0,15115925,26592839,0,952720913⟩,⟨17,5,2,11992166,29000743,583946,47279087⟩],583946,713284⟩
theorem bx69_92_ok:bx69_92.valid:=by decide +kernel
def bx69_93:Interval:=⟨5,14344757,14410047,0,0,60463699999976296,-3854560875000023704,[⟨9,3,0,15115925,26592839,0,1000000000⟩],0,565157⟩
theorem bx69_93_ok:bx69_93.valid:=by decide +kernel
def bx69_94:Interval:=⟨5,14344757,14410047,0,0,25965090843671492,-3868431106089450160,[⟨9,3,0,15115925,26592839,0,956095478⟩,⟨16,4,2,13948090,25877825,565158,43904522⟩],565158,631222⟩
theorem bx69_94_ok:bx69_94.valid:=by decide +kernel
def bx69_95:Interval:=⟨5,14344757,14410047,0,0,25854226729024264,-3907049921571032372,[⟨9,3,0,15115925,26592839,0,952720913⟩,⟨17,5,2,11992166,28964715,631223,47279087⟩],631223,778575⟩
theorem bx69_95_ok:bx69_95.valid:=by decide +kernel
def bx69_96:Interval:=⟨5,14410048,14489432,0,0,60463699999997360,-3854560875000002640,[⟨9,3,0,15115925,26592839,0,1000000000⟩],0,614126⟩
theorem bx69_96_ok:bx69_96.valid:=by decide +kernel
def bx69_97:Interval:=⟨5,14410048,14489432,0,0,25965090843671492,-3868431106089450160,[⟨9,3,0,15115925,26592839,0,956095478⟩,⟨16,4,2,13948090,25816993,614127,43904522⟩],614127,688721⟩
theorem bx69_97_ok:bx69_97.valid:=by decide +kernel
def bx69_98:Interval:=⟨5,14410048,14489432,0,0,25854226729024264,-3907049921571032372,[⟨9,3,0,15115925,26592839,0,952720913⟩,⟨17,5,2,11992166,28920943,688722,47279087⟩],688722,857960⟩
theorem bx69_98_ok:bx69_98.valid:=by decide +kernel
def bx69_99:Interval:=⟨5,14489433,14588262,0,0,69740780000009632,-4379720984000000000,[⟨10,3,0,13948156,29547599,0,1000000000⟩],0,676647⟩
theorem bx69_99_ok:bx69_99.valid:=by decide +kernel
def bx69_100:Interval:=⟨5,14489433,14588262,0,0,25965090843671492,-3868431106089450160,[⟨9,3,0,15115925,26592839,0,956095478⟩,⟨16,4,2,13948090,25744375,676648,43904522⟩],676648,760041⟩
theorem bx69_100_ok:bx69_100.valid:=by decide +kernel
def bx69_101:Interval:=⟨5,14489433,14588262,0,0,24606980308675476,-3877699994620560672,[⟨9,3,0,15115925,26592839,0,952908012⟩,⟨16,5,2,12744636,25911163,760042,47091988⟩],760042,956790⟩
theorem bx69_101_ok:bx69_101.valid:=by decide +kernel
def bx69_102:Interval:=⟨5,14588263,14692225,0,1321,69740780000015008,-4379720984000000000,[⟨10,3,0,13948156,29547599,0,1000000000⟩],0,755711⟩
theorem bx69_102_ok:bx69_102.valid:=by decide +kernel
def bx69_103:Interval:=⟨5,14588263,14692225,0,0,29755102044468628,-4377967348096760656,[⟨10,3,0,13948156,29547599,0,948117428⟩,⟨16,5,2,12744636,25694577,755712,51882572⟩],755712,905718⟩
theorem bx69_103_ok:bx69_103.valid:=by decide +kernel
def bx69_104:Interval:=⟨5,14588263,14692225,0,0,31116125848911656,-4408499408758762320,[⟨10,3,0,13948156,29547599,0,947548080⟩,⟨17,5,2,11904309,28949351,905719,52451920⟩],905719,1060753⟩
theorem bx69_104_ok:bx69_104.valid:=by decide +kernel
def bx69_105:Interval:=⟨5,14692226,14768045,0,0,69740780000005304,-4379720984000000000,[⟨10,3,0,13948156,29547599,0,1000000000⟩],0,838882⟩
theorem bx69_105_ok:bx69_105.valid:=by decide +kernel
def bx69_106:Interval:=⟨5,14692226,14768045,0,0,18272672187036320,-3341810706081190620,[⟨8,3,0,16331292,23638079,0,959035601⟩,⟨16,5,2,12744636,25709279,838883,40964399⟩],838883,1136573⟩
theorem bx69_106_ok:bx69_106.valid:=by decide +kernel
def bx69_107:Interval:=⟨5,14768046,14862436,0,0,69147229999989248,-4342446044000032256,[⟨10,3,0,13829446,29547599,0,1000000000⟩],0,899532⟩
theorem bx69_107_ok:bx69_107.valid:=by decide +kernel
def bx69_108:Interval:=⟨5,14768046,14862436,0,0,18092471187947988,-3308854516389939868,[⟨8,3,0,16168789,23638079,0,959121456⟩,⟨16,5,2,12645454,25641797,899533,40878544⟩],899533,1230964⟩
theorem bx69_108_ok:bx69_108.valid:=by decide +kernel
def bx69_109:Interval:=⟨5,14862437,14981305,0,0,69147230000003560,-4342446044000000000,[⟨10,3,0,13829446,29547599,0,1000000000⟩],0,975044⟩
theorem bx69_109_ok:bx69_109.valid:=by decide +kernel
def bx69_110:Interval:=⟨5,14862437,14981305,97869367721698784,4660446081985656,8217102302447899,-3315171527575736872,[⟨8,3,0,16168789,23638079,0,970904172⟩,⟨16,5,2,12645454,25555083,975045,29095828⟩],975045,1349833⟩
theorem bx69_110_ok:bx69_110.valid:=by decide +kernel
def bx69_111:Interval:=⟨5,14981306,15140285,0,0,69147229999983408,-4342446044000049776,[⟨10,3,0,13829446,29547599,0,1000000000⟩],0,1058765⟩
theorem bx69_111_ok:bx69_111.valid:=by decide +kernel
def bx69_112:Interval:=⟨5,14981306,15140285,99210358866929504,4724302803187174,0,-3315473871395093236,[⟨8,3,0,16168789,23638079,0,961109828⟩,⟨12,5,1,13597856,21985176,0,17394215⟩,⟨16,5,2,12645454,25404565,1058766,21495956⟩],1058766,1508813⟩
theorem bx69_112_ok:bx69_112.valid:=by decide +kernel
def bx69_113:Interval:=⟨5,15140286,15357204,0,0,48028467000000456,-3233916778000000000,[⟨8,3,0,16009489,23638079,0,1000000000⟩],0,1179209⟩
theorem bx69_113_ok:bx69_113.valid:=by decide +kernel
def bx69_114:Interval:=⟨5,15140286,15357204,98254279250374496,4678775202398818,0,-3283523007426875665,[⟨8,3,0,16009489,23638079,0,961318933⟩,⟨12,5,1,13597856,21768257,0,17226589⟩,⟨16,5,2,12547803,25211615,1179210,21454478⟩],1179210,1725732⟩
theorem bx69_114_ok:bx69_114.valid:=by decide +kernel
def bx69_115:Interval:=⟨5,15357205,15649028,0,0,47559891000002352,-3202365994000000000,[⟨8,3,0,15853297,23638079,0,1000000000⟩],0,1342014⟩
theorem bx69_115_ok:bx69_115.valid:=by decide +kernel
def bx69_116:Interval:=⟨5,15357205,15649028,118593288641922208,5647299459139144,0,-3030605749614603184,[⟨6,4,0,16666231,17728559,0,244773448⟩,⟨8,3,0,15853297,23638079,0,725887149⟩,⟨16,5,2,12451649,24953577,1342015,29339403⟩],1342015,2017556⟩
theorem bx69_116_ok:bx69_116.valid:=by decide +kernel
def bx69_117:Interval:=⟨5,15649029,16018490,0,0,58294568000002208,-3716278710000000000,[⟨9,3,0,14573642,26592839,0,1000000000⟩],0,1543339⟩
theorem bx69_117_ok:bx69_117.valid:=by decide +kernel
def bx69_118:Interval:=⟨5,15649029,16018490,117466496138570304,5593642673265231,0,-3001811003288491198,[⟨6,4,0,16497028,17728559,0,244934461⟩,⟨8,3,0,15700123,23638079,0,726004898⟩,⟨16,5,2,12451649,24617303,1543340,29060641⟩],1543340,2387018⟩
theorem bx69_118_ok:bx69_118.valid:=by decide +kernel
def bx69_119:Interval:=⟨5,16018491,16518396,75163383750311968,3579208750012217,42950504999948088,-3665109760000155736,[⟨9,3,0,14316835,26592839,0,1000000000⟩],0,1822676⟩
theorem bx69_119_ok:bx69_119.valid:=by decide +kernel
def bx69_120:Interval:=⟨5,16018491,16518396,23744440627121664,1130687648910555,0,-3698963880478715720,[⟨9,3,0,14316835,26592839,0,947713080⟩,⟨16,5,2,12356957,24176165,1822677,52286920⟩],1822677,2886924⟩
theorem bx69_120_ok:bx69_120.valid:=by decide +kernel
def bx69_121:Interval:=⟨5,16518397,17160549,0,0,42206763000020336,-3601643775999979664,[⟨9,3,0,14068921,26592839,0,1000000000⟩],0,2159524⟩
theorem bx69_121_ok:bx69_121.valid:=by decide +kernel
def bx69_122:Interval:=⟨5,16518397,17160549,0,0,0,-3632294018548204468,[⟨9,3,0,14068921,26592839,0,947261689⟩,⟨16,4,2,13597922,23565555,2159525,24299319⟩,⟨16,5,2,12171829,23565555,2159525,28438992⟩],2159525,3529077⟩
theorem bx69_122_ok:bx69_122.valid:=by decide +kernel
def bx69_123:Interval:=⟨5,17160550,20693413,0,0,0,-1938784510000000000,[⟨6,4,0,13948090,17728559,0,1000000000⟩],0,7061941⟩
theorem bx69_123_ok:bx69_123.valid:=by decide +kernel
def bx69_124:Interval:=⟨6,15728622,15875286,306046481999987520,14573641999999396,43720925999998560,-3774573278000001440,[⟨9,3,0,14573642,26592839,0,1000000000⟩],0,146664⟩
theorem bx69_124_ok:bx69_124.valid:=by decide +kernel
def bx69_125:Interval:=⟨6,15875287,15980701,90964989076548192,4331666146502746,0,-3732491353579469296,[⟨9,3,0,14573642,26592839,0,947910127⟩,⟨12,5,1,13485008,21144760,0,52089873⟩],0,252079⟩
theorem bx69_125_ok:bx69_125.valid:=by decide +kernel
def bx69_126:Interval:=⟨6,15980702,16100940,99277743713522800,4727511605405952,0,-3733103992211592705,[⟨9,3,0,14444097,26592839,0,948033089⟩,⟨13,5,1,12547803,23979281,0,51966911⟩],0,372318⟩
theorem bx69_126_ok:bx69_126.valid:=by decide +kernel
def bx69_127:Interval:=⟨6,16100941,16239026,99277743713558416,4727511605408848,0,-3733103992211592705,[⟨9,3,0,14444097,26592839,0,948033089⟩,⟨13,5,1,12547803,23841195,0,51966911⟩],0,510404⟩
theorem bx69_127_ok:bx69_127.valid:=by decide +kernel
def bx69_128:Interval:=⟨6,16239027,16378191,246508819990580928,11738515237646722,0,-2872672353863231311,[⟨7,4,0,14976540,20683319,0,963492541⟩,⟨13,5,1,12547803,23702030,0,36507459⟩],0,649569⟩
theorem bx69_128_ok:bx69_128.valid:=by decide +kernel
def bx69_129:Interval:=⟨6,16378192,16544537,244270756091777024,11631940766275468,0,-2846591240909519444,[⟨7,4,0,14839765,20683319,0,963544636⟩,⟨13,5,1,12451649,23535684,0,36455364⟩],0,815915⟩
theorem bx69_129_ok:bx69_129.valid:=by decide +kernel
def bx69_130:Interval:=⟨6,16544538,16731677,242140006687805344,11530476508942884,0,-2821760709780384585,[⟨7,4,0,14705466,20683319,0,963862633⟩,⟨13,5,1,12451649,23348544,0,36137367⟩],0,1003055⟩
theorem bx69_130_ok:bx69_130.valid:=by decide +kernel
def bx69_131:Interval:=⟨6,16731678,16923204,242140006687918912,11530476508948688,0,-2821760709780384585,[⟨7,4,0,14705466,20683319,0,963862633⟩,⟨13,5,1,12451649,23157017,0,36137367⟩],0,1194582⟩
theorem bx69_131_ok:bx69_131.valid:=by decide +kernel
def bx69_132:Interval:=⟨6,16923205,17152138,29164,1159,0,-2796591879914461467,[⟨7,4,0,14573576,20683319,0,963910509⟩,⟨13,5,1,12356957,22928083,0,36089491⟩],0,1423516⟩
theorem bx69_132_ok:bx69_132.valid:=by decide +kernel
def bx69_133:Interval:=⟨6,17152139,20693413,0,0,0,-1938784510000000000,[⟨6,4,0,13948090,17728559,0,1000000000⟩],0,4964791⟩
theorem bx69_133_ok:bx69_133.valid:=by decide +kernel
def bx69_134:Interval:=⟨7,17825772,20693413,0,0,0,-1938784510000000000,[⟨6,4,0,13948090,17728559,0,1000000000⟩],0,2867641⟩
theorem bx69_134_ok:bx69_134.valid:=by decide +kernel
def bx69_135:Interval:=⟨8,19922922,20693413,0,0,0,-3166950904713608065,[⟨8,5,0,10796900,23638079,0,959952649⟩,⟨14,5,1,11091705,22341568,0,40047351⟩],0,770491⟩
theorem bx69_135_ok:bx69_135.valid:=by decide +kernel
theorem interval_cover (b W E:ℕ) (hb:b≤8)
  (hlo:(3+2*b)*wY-3≤W) (hhi:W≤20693413)
  (hE:E≤W-3*(wY-1)-2*b*wY):
  ∃ c:Interval,c.valid∧c.b=b∧c.lower≤W∧W≤c.upper∧c.lowE≤E∧E≤c.highE:=by
 norm_num[wY] at hlo hE
 interval_cases b
 ·by_cases cutW9963861:W≤9963861
  ·by_cases cutW6076047:W≤6076047
   ·exact ⟨bx69_0,bx69_0_ok,rfl,by change 3145722≤W; omega,by change W≤6076047; omega,by change 0≤E; omega,by change E≤2930325; omega⟩
   ·by_cases cutW8193665:W≤8193665
    ·exact ⟨bx69_1,bx69_1_ok,rfl,by change 6076048≤W; omega,by change W≤8193665; omega,by change 0≤E; omega,by change E≤5047943; omega⟩
    ·exact ⟨bx69_2,bx69_2_ok,rfl,by change 8193666≤W; omega,by change W≤9963861; omega,by change 0≤E; omega,by change E≤6818139; omega⟩
  ·by_cases cutW12536177:W≤12536177
   ·exact ⟨bx69_3,bx69_3_ok,rfl,by change 9963862≤W; omega,by change W≤12536177; omega,by change 0≤E; omega,by change E≤9390455; omega⟩
   ·by_cases cutW16294170:W≤16294170
    ·exact ⟨bx69_4,bx69_4_ok,rfl,by change 12536178≤W; omega,by change W≤16294170; omega,by change 0≤E; omega,by change E≤13148448; omega⟩
    ·exact ⟨bx69_5,bx69_5_ok,rfl,by change 16294171≤W; omega,by change W≤20693413; omega,by change 0≤E; omega,by change E≤17547691; omega⟩
 ·by_cases cutW10456543:W≤10456543
  ·by_cases cutW7566487:W≤7566487
   ·exact ⟨bx69_6,bx69_6_ok,rfl,by change 5242872≤W; omega,by change W≤7566487; omega,by change 0≤E; omega,by change E≤2323615; omega⟩
   ·by_cases cutW9236587:W≤9236587
    ·exact ⟨bx69_7,bx69_7_ok,rfl,by change 7566488≤W; omega,by change W≤9236587; omega,by change 0≤E; omega,by change E≤3993715; omega⟩
    ·exact ⟨bx69_8,bx69_8_ok,rfl,by change 9236588≤W; omega,by change W≤10456543; omega,by change 0≤E; omega,by change E≤5213671; omega⟩
  ·by_cases cutW14245081:W≤14245081
   ·by_cases cutW11981489:W≤11981489
    ·exact ⟨bx69_9,bx69_9_ok,rfl,by change 10456544≤W; omega,by change W≤11981489; omega,by change 0≤E; omega,by change E≤6738617; omega⟩
    ·exact ⟨bx69_10,bx69_10_ok,rfl,by change 11981490≤W; omega,by change W≤14245081; omega,by change 0≤E; omega,by change E≤9002209; omega⟩
   ·by_cases cutW17552047:W≤17552047
    ·exact ⟨bx69_11,bx69_11_ok,rfl,by change 14245082≤W; omega,by change W≤17552047; omega,by change 0≤E; omega,by change E≤12309175; omega⟩
    ·exact ⟨bx69_12,bx69_12_ok,rfl,by change 17552048≤W; omega,by change W≤20693413; omega,by change 0≤E; omega,by change E≤15450541; omega⟩
 ·by_cases cutW11979257:W≤11979257
  ·by_cases cutW10341303:W≤10341303
   ·by_cases cutW9074396:W≤9074396
    ·exact ⟨bx69_13,bx69_13_ok,rfl,by change 7340022≤W; omega,by change W≤9074396; omega,by change 0≤E; omega,by change E≤1734374; omega⟩
    ·exact ⟨bx69_14,bx69_14_ok,rfl,by change 9074397≤W; omega,by change W≤10341303; omega,by change 0≤E; omega,by change E≤3001281; omega⟩
   ·by_cases cutW11256841:W≤11256841
    ·exact ⟨bx69_15,bx69_15_ok,rfl,by change 10341304≤W; omega,by change W≤11256841; omega,by change 0≤E; omega,by change E≤3916819; omega⟩
    ·exact ⟨bx69_16,bx69_16_ok,rfl,by change 11256842≤W; omega,by change W≤11979257; omega,by change 0≤E; omega,by change E≤4639235; omega⟩
  ·by_cases cutW14485227:W≤14485227
   ·by_cases cutW13000799:W≤13000799
    ·exact ⟨bx69_17,bx69_17_ok,rfl,by change 11979258≤W; omega,by change W≤13000799; omega,by change 0≤E; omega,by change E≤5660777; omega⟩
    ·exact ⟨bx69_18,bx69_18_ok,rfl,by change 13000800≤W; omega,by change W≤14485227; omega,by change 0≤E; omega,by change E≤7145205; omega⟩
   ·by_cases cutW16688675:W≤16688675
    ·exact ⟨bx69_19,bx69_19_ok,rfl,by change 14485228≤W; omega,by change W≤16688675; omega,by change 0≤E; omega,by change E≤9348653; omega⟩
    ·by_cases cutW19942524:W≤19942524
     ·exact ⟨bx69_20,bx69_20_ok,rfl,by change 16688676≤W; omega,by change W≤19942524; omega,by change 0≤E; omega,by change E≤12602502; omega⟩
     ·exact ⟨bx69_21,bx69_21_ok,rfl,by change 19942525≤W; omega,by change W≤20693413; omega,by change 0≤E; omega,by change E≤13353391; omega⟩
 ·by_cases cutW12910443:W≤12910443
  ·by_cases cutW11430750:W≤11430750
   ·by_cases cutW10602368:W≤10602368
    ·exact ⟨bx69_22,bx69_22_ok,rfl,by change 9437172≤W; omega,by change W≤10602368; omega,by change 0≤E; omega,by change E≤1165196; omega⟩
    ·exact ⟨bx69_23,bx69_23_ok,rfl,by change 10602369≤W; omega,by change W≤11430750; omega,by change 0≤E; omega,by change E≤1993578; omega⟩
   ·by_cases cutW12042329:W≤12042329
    ·exact ⟨bx69_24,bx69_24_ok,rfl,by change 11430751≤W; omega,by change W≤12042329; omega,by change 0≤E; omega,by change E≤2605157; omega⟩
    ·by_cases cutW12503402:W≤12503402
     ·exact ⟨bx69_25,bx69_25_ok,rfl,by change 12042330≤W; omega,by change W≤12503402; omega,by change 0≤E; omega,by change E≤3066230; omega⟩
     ·exact ⟨bx69_26,bx69_26_ok,rfl,by change 12503403≤W; omega,by change W≤12910443; omega,by change 0≤E; omega,by change E≤3473271; omega⟩
  ·by_cases cutW14743934:W≤14743934
   ·by_cases cutW13336565:W≤13336565
    ·exact ⟨bx69_27,bx69_27_ok,rfl,by change 12910444≤W; omega,by change W≤13336565; omega,by change 0≤E; omega,by change E≤3899393; omega⟩
    ·by_cases cutW13929141:W≤13929141
     ·exact ⟨bx69_28,bx69_28_ok,rfl,by change 13336566≤W; omega,by change W≤13929141; omega,by change 0≤E; omega,by change E≤4491969; omega⟩
     ·exact ⟨bx69_29,bx69_29_ok,rfl,by change 13929142≤W; omega,by change W≤14743934; omega,by change 0≤E; omega,by change E≤5306762; omega⟩
   ·by_cases cutW15864275:W≤15864275
    ·exact ⟨bx69_30,bx69_30_ok,rfl,by change 14743935≤W; omega,by change W≤15864275; omega,by change 0≤E; omega,by change E≤6427103; omega⟩
    ·by_cases cutW17509776:W≤17509776
     ·exact ⟨bx69_31,bx69_31_ok,rfl,by change 15864276≤W; omega,by change W≤17509776; omega,by change 0≤E; omega,by change E≤8072604; omega⟩
     ·exact ⟨bx69_32,bx69_32_ok,rfl,by change 17509777≤W; omega,by change W≤20693413; omega,by change 0≤E; omega,by change E≤11256241; omega⟩
 ·by_cases cutW13900872:W≤13900872
  ·by_cases cutW13314021:W≤13314021
   ·by_cases cutW12559577:W≤12559577
    ·by_cases cutW12120181:W≤12120181
     ·exact ⟨bx69_33,bx69_33_ok,rfl,by change 11534322≤W; omega,by change W≤12120181; omega,by change 0≤E; omega,by change E≤585859; omega⟩
     ·exact ⟨bx69_34,bx69_34_ok,rfl,by change 12120182≤W; omega,by change W≤12559577; omega,by change 0≤E; omega,by change E≤1025255; omega⟩
    ·by_cases cutW12890841:W≤12890841
     ·exact ⟨bx69_35,bx69_35_ok,rfl,by change 12559578≤W; omega,by change W≤12890841; omega,by change 0≤E; omega,by change E≤1356519; omega⟩
     ·by_cases cutW13128938:W≤13128938
      ·exact ⟨bx69_36,bx69_36_ok,rfl,by change 12890842≤W; omega,by change W≤13128938; omega,by change 0≤E; omega,by change E≤1594616; omega⟩
      ·exact ⟨bx69_37,bx69_37_ok,rfl,by change 13128939≤W; omega,by change W≤13314021; omega,by change 0≤E; omega,by change E≤1779699; omega⟩
   ·by_cases cutW13583648:W≤13583648
    ·by_cases cutW13461509:W≤13461509
     ·exact ⟨bx69_38,bx69_38_ok,rfl,by change 13314022≤W; omega,by change W≤13461509; omega,by change 0≤E; omega,by change E≤1927187; omega⟩
     ·exact ⟨bx69_39,bx69_39_ok,rfl,by change 13461510≤W; omega,by change W≤13583648; omega,by change 0≤E; omega,by change E≤2049326; omega⟩
    ·by_cases cutW13690520:W≤13690520
     ·exact ⟨bx69_40,bx69_40_ok,rfl,by change 13583649≤W; omega,by change W≤13690520; omega,by change 0≤E; omega,by change E≤2156198; omega⟩
     ·by_cases cutW13787373:W≤13787373
      ·exact ⟨bx69_41,bx69_41_ok,rfl,by change 13690521≤W; omega,by change W≤13787373; omega,by change 0≤E; omega,by change E≤2253051; omega⟩
      ·exact ⟨bx69_42,bx69_42_ok,rfl,by change 13787374≤W; omega,by change W≤13900872; omega,by change 0≤E; omega,by change E≤2366550; omega⟩
  ·by_cases cutW14983095:W≤14983095
   ·by_cases cutW14216277:W≤14216277
    ·by_cases cutW14040085:W≤14040085
     ·exact ⟨bx69_43,bx69_43_ok,rfl,by change 13900873≤W; omega,by change W≤14040085; omega,by change 0≤E; omega,by change E≤2505763; omega⟩
     ·exact ⟨bx69_44,bx69_44_ok,rfl,by change 14040086≤W; omega,by change W≤14216277; omega,by change 0≤E; omega,by change E≤2681955; omega⟩
    ·by_cases cutW14421376:W≤14421376
     ·exact ⟨bx69_45,bx69_45_ok,rfl,by change 14216278≤W; omega,by change W≤14421376; omega,by change 0≤E; omega,by change E≤2887054; omega⟩
     ·by_cases cutW14674545:W≤14674545
      ·exact ⟨bx69_46,bx69_46_ok,rfl,by change 14421377≤W; omega,by change W≤14674545; omega,by change 0≤E; omega,by change E≤3140223; omega⟩
      ·exact ⟨bx69_47,bx69_47_ok,rfl,by change 14674546≤W; omega,by change W≤14983095; omega,by change 0≤E; omega,by change E≤3448773; omega⟩
   ·by_cases cutW16084299:W≤16084299
    ·by_cases cutW15390477:W≤15390477
     ·exact ⟨bx69_48,bx69_48_ok,rfl,by change 14983096≤W; omega,by change W≤15390477; omega,by change 0≤E; omega,by change E≤3856155; omega⟩
     ·exact ⟨bx69_49,bx69_49_ok,rfl,by change 15390478≤W; omega,by change W≤16084299; omega,by change 0≤E; omega,by change E≤4549977; omega⟩
    ·by_cases cutW17065407:W≤17065407
     ·exact ⟨bx69_50,bx69_50_ok,rfl,by change 16084300≤W; omega,by change W≤17065407; omega,by change 0≤E; omega,by change E≤5531085; omega⟩
     ·by_cases cutW18506410:W≤18506410
      ·exact ⟨bx69_51,bx69_51_ok,rfl,by change 17065408≤W; omega,by change W≤18506410; omega,by change 0≤E; omega,by change E≤6972088; omega⟩
      ·exact ⟨bx69_52,bx69_52_ok,rfl,by change 18506411≤W; omega,by change W≤20693413; omega,by change 0≤E; omega,by change E≤9159091; omega⟩
 ·by_cases cutW14291616:W≤14291616
  ·by_cases cutW14046810:W≤14046810
   ·by_cases cutW13962936:W≤13962936
    ·by_cases cutW13812502:W≤13812502
     ·exact ⟨bx69_53,bx69_53_ok,rfl,by change 13631472≤W; omega,by change W≤13812502; omega,by change 0≤E; omega,by change E≤181030; omega⟩
     ·by_cases cutW13910357:W≤13910357
      ·exact ⟨bx69_54,bx69_54_ok,rfl,by change 13812503≤W; omega,by change W≤13910357; omega,by change 0≤E; omega,by change E≤278885; omega⟩
      ·exact ⟨bx69_55,bx69_55_ok,rfl,by change 13910358≤W; omega,by change W≤13962936; omega,by change 0≤E; omega,by change E≤331464; omega⟩
    ·by_cases cutW14006670:W≤14006670
     ·by_cases cutW13991382:W≤13991382
      ·exact ⟨bx69_56,bx69_56_ok,rfl,by change 13962937≤W; omega,by change W≤13991382; omega,by change 0≤E; omega,by change E≤359910; omega⟩
      ·exact ⟨bx69_57,bx69_57_ok,rfl,by change 13991383≤W; omega,by change W≤14006670; omega,by change 0≤E; omega,by change E≤375198; omega⟩
     ·by_cases cutW14029015:W≤14029015
      ·by_cases cutE374674:E≤374674
       ·exact ⟨bx69_58,bx69_58_ok,rfl,by change 14006671≤W; omega,by change W≤14029015; omega,by change 0≤E; omega,by change E≤374674; omega⟩
       ·exact ⟨bx69_59,bx69_59_ok,rfl,by change 14006671≤W; omega,by change W≤14029015; omega,by change 374675≤E; omega,by change E≤397543; omega⟩
      ·by_cases cutE380720:E≤380720
       ·exact ⟨bx69_60,bx69_60_ok,rfl,by change 14029016≤W; omega,by change W≤14046810; omega,by change 0≤E; omega,by change E≤380720; omega⟩
       ·exact ⟨bx69_61,bx69_61_ok,rfl,by change 14029016≤W; omega,by change W≤14046810; omega,by change 380721≤E; omega,by change E≤415338; omega⟩
   ·by_cases cutW14133503:W≤14133503
    ·by_cases cutW14090854:W≤14090854
     ·by_cases cutW14070136:W≤14070136
      ·by_cases cutE379487:E≤379487
       ·exact ⟨bx69_62,bx69_62_ok,rfl,by change 14046811≤W; omega,by change W≤14070136; omega,by change 0≤E; omega,by change E≤379487; omega⟩
       ·by_cases cutE399800:E≤399800
        ·exact ⟨bx69_63,bx69_63_ok,rfl,by change 14046811≤W; omega,by change W≤14070136; omega,by change 379488≤E; omega,by change E≤399800; omega⟩
        ·exact ⟨bx69_64,bx69_64_ok,rfl,by change 14046811≤W; omega,by change W≤14070136; omega,by change 399801≤E; omega,by change E≤438664; omega⟩
      ·by_cases cutE384032:E≤384032
       ·exact ⟨bx69_65,bx69_65_ok,rfl,by change 14070137≤W; omega,by change W≤14090854; omega,by change 0≤E; omega,by change E≤384032; omega⟩
       ·by_cases cutE409508:E≤409508
        ·exact ⟨bx69_66,bx69_66_ok,rfl,by change 14070137≤W; omega,by change W≤14090854; omega,by change 384033≤E; omega,by change E≤409508; omega⟩
        ·exact ⟨bx69_67,bx69_67_ok,rfl,by change 14070137≤W; omega,by change W≤14090854; omega,by change 409509≤E; omega,by change E≤459382; omega⟩
     ·by_cases cutW14109291:W≤14109291
      ·by_cases cutE388048:E≤388048
       ·exact ⟨bx69_68,bx69_68_ok,rfl,by change 14090855≤W; omega,by change W≤14109291; omega,by change 0≤E; omega,by change E≤388048; omega⟩
       ·by_cases cutE417763:E≤417763
        ·exact ⟨bx69_69,bx69_69_ok,rfl,by change 14090855≤W; omega,by change W≤14109291; omega,by change 388049≤E; omega,by change E≤417763; omega⟩
        ·exact ⟨bx69_70,bx69_70_ok,rfl,by change 14090855≤W; omega,by change W≤14109291; omega,by change 417764≤E; omega,by change E≤477819; omega⟩
      ·by_cases cutE405426:E≤405426
       ·by_cases cutE388564:E≤388564
        ·exact ⟨bx69_71,bx69_71_ok,rfl,by change 14109292≤W; omega,by change W≤14133503; omega,by change 0≤E; omega,by change E≤388564; omega⟩
        ·exact ⟨bx69_72,bx69_72_ok,rfl,by change 14109292≤W; omega,by change W≤14133503; omega,by change 388565≤E; omega,by change E≤405426; omega⟩
       ·by_cases cutE437001:E≤437001
        ·exact ⟨bx69_73,bx69_73_ok,rfl,by change 14109292≤W; omega,by change W≤14133503; omega,by change 405427≤E; omega,by change E≤437001; omega⟩
        ·exact ⟨bx69_74,bx69_74_ok,rfl,by change 14109292≤W; omega,by change W≤14133503; omega,by change 437002≤E; omega,by change E≤502031; omega⟩
    ·by_cases cutW14201392:W≤14201392
     ·by_cases cutW14163731:W≤14163731
      ·by_cases cutE424802:E≤424802
       ·by_cases cutE406723:E≤406723
        ·exact ⟨bx69_75,bx69_75_ok,rfl,by change 14133504≤W; omega,by change W≤14163731; omega,by change 0≤E; omega,by change E≤406723; omega⟩
        ·exact ⟨bx69_76,bx69_76_ok,rfl,by change 14133504≤W; omega,by change W≤14163731; omega,by change 406724≤E; omega,by change E≤424802; omega⟩
       ·by_cases cutE459897:E≤459897
        ·exact ⟨bx69_77,bx69_77_ok,rfl,by change 14133504≤W; omega,by change W≤14163731; omega,by change 424803≤E; omega,by change E≤459897; omega⟩
        ·exact ⟨bx69_78,bx69_78_ok,rfl,by change 14133504≤W; omega,by change W≤14163731; omega,by change 459898≤E; omega,by change E≤532259; omega⟩
      ·by_cases cutE449133:E≤449133
       ·by_cases cutE429394:E≤429394
        ·exact ⟨bx69_79,bx69_79_ok,rfl,by change 14163732≤W; omega,by change W≤14201392; omega,by change 0≤E; omega,by change E≤429394; omega⟩
        ·exact ⟨bx69_80,bx69_80_ok,rfl,by change 14163732≤W; omega,by change W≤14201392; omega,by change 429395≤E; omega,by change E≤449133; omega⟩
       ·by_cases cutE488601:E≤488601
        ·exact ⟨bx69_81,bx69_81_ok,rfl,by change 14163732≤W; omega,by change W≤14201392; omega,by change 449134≤E; omega,by change E≤488601; omega⟩
        ·exact ⟨bx69_82,bx69_82_ok,rfl,by change 14163732≤W; omega,by change W≤14201392; omega,by change 488602≤E; omega,by change E≤569920; omega⟩
     ·by_cases cutW14248148:W≤14248148
      ·by_cases cutE479744:E≤479744
       ·by_cases cutE457639:E≤457639
        ·exact ⟨bx69_83,bx69_83_ok,rfl,by change 14201393≤W; omega,by change W≤14248148; omega,by change 0≤E; omega,by change E≤457639; omega⟩
        ·exact ⟨bx69_84,bx69_84_ok,rfl,by change 14201393≤W; omega,by change W≤14248148; omega,by change 457640≤E; omega,by change E≤479744; omega⟩
       ·by_cases cutE524355:E≤524355
        ·exact ⟨bx69_85,bx69_85_ok,rfl,by change 14201393≤W; omega,by change W≤14248148; omega,by change 479745≤E; omega,by change E≤524355; omega⟩
        ·exact ⟨bx69_86,bx69_86_ok,rfl,by change 14201393≤W; omega,by change W≤14248148; omega,by change 524356≤E; omega,by change E≤616676; omega⟩
      ·by_cases cutE492706:E≤492706
       ·exact ⟨bx69_87,bx69_87_ok,rfl,by change 14248149≤W; omega,by change W≤14291616; omega,by change 0≤E; omega,by change E≤492706; omega⟩
       ·by_cases cutE546709:E≤546709
        ·exact ⟨bx69_88,bx69_88_ok,rfl,by change 14248149≤W; omega,by change W≤14291616; omega,by change 492707≤E; omega,by change E≤546709; omega⟩
        ·exact ⟨bx69_89,bx69_89_ok,rfl,by change 14248149≤W; omega,by change W≤14291616; omega,by change 546710≤E; omega,by change E≤660144; omega⟩
  ·by_cases cutW14862436:W≤14862436
   ·by_cases cutW14489432:W≤14489432
    ·by_cases cutW14344756:W≤14344756
     ·by_cases cutE525302:E≤525302
      ·exact ⟨bx69_90,bx69_90_ok,rfl,by change 14291617≤W; omega,by change W≤14344756; omega,by change 0≤E; omega,by change E≤525302; omega⟩
      ·by_cases cutE583945:E≤583945
       ·exact ⟨bx69_91,bx69_91_ok,rfl,by change 14291617≤W; omega,by change W≤14344756; omega,by change 525303≤E; omega,by change E≤583945; omega⟩
       ·exact ⟨bx69_92,bx69_92_ok,rfl,by change 14291617≤W; omega,by change W≤14344756; omega,by change 583946≤E; omega,by change E≤713284; omega⟩
     ·by_cases cutW14410047:W≤14410047
      ·by_cases cutE565157:E≤565157
       ·exact ⟨bx69_93,bx69_93_ok,rfl,by change 14344757≤W; omega,by change W≤14410047; omega,by change 0≤E; omega,by change E≤565157; omega⟩
       ·by_cases cutE631222:E≤631222
        ·exact ⟨bx69_94,bx69_94_ok,rfl,by change 14344757≤W; omega,by change W≤14410047; omega,by change 565158≤E; omega,by change E≤631222; omega⟩
        ·exact ⟨bx69_95,bx69_95_ok,rfl,by change 14344757≤W; omega,by change W≤14410047; omega,by change 631223≤E; omega,by change E≤778575; omega⟩
      ·by_cases cutE614126:E≤614126
       ·exact ⟨bx69_96,bx69_96_ok,rfl,by change 14410048≤W; omega,by change W≤14489432; omega,by change 0≤E; omega,by change E≤614126; omega⟩
       ·by_cases cutE688721:E≤688721
        ·exact ⟨bx69_97,bx69_97_ok,rfl,by change 14410048≤W; omega,by change W≤14489432; omega,by change 614127≤E; omega,by change E≤688721; omega⟩
        ·exact ⟨bx69_98,bx69_98_ok,rfl,by change 14410048≤W; omega,by change W≤14489432; omega,by change 688722≤E; omega,by change E≤857960; omega⟩
    ·by_cases cutW14692225:W≤14692225
     ·by_cases cutW14588262:W≤14588262
      ·by_cases cutE676647:E≤676647
       ·exact ⟨bx69_99,bx69_99_ok,rfl,by change 14489433≤W; omega,by change W≤14588262; omega,by change 0≤E; omega,by change E≤676647; omega⟩
       ·by_cases cutE760041:E≤760041
        ·exact ⟨bx69_100,bx69_100_ok,rfl,by change 14489433≤W; omega,by change W≤14588262; omega,by change 676648≤E; omega,by change E≤760041; omega⟩
        ·exact ⟨bx69_101,bx69_101_ok,rfl,by change 14489433≤W; omega,by change W≤14588262; omega,by change 760042≤E; omega,by change E≤956790; omega⟩
      ·by_cases cutE755711:E≤755711
       ·exact ⟨bx69_102,bx69_102_ok,rfl,by change 14588263≤W; omega,by change W≤14692225; omega,by change 0≤E; omega,by change E≤755711; omega⟩
       ·by_cases cutE905718:E≤905718
        ·exact ⟨bx69_103,bx69_103_ok,rfl,by change 14588263≤W; omega,by change W≤14692225; omega,by change 755712≤E; omega,by change E≤905718; omega⟩
        ·exact ⟨bx69_104,bx69_104_ok,rfl,by change 14588263≤W; omega,by change W≤14692225; omega,by change 905719≤E; omega,by change E≤1060753; omega⟩
     ·by_cases cutW14768045:W≤14768045
      ·by_cases cutE838882:E≤838882
       ·exact ⟨bx69_105,bx69_105_ok,rfl,by change 14692226≤W; omega,by change W≤14768045; omega,by change 0≤E; omega,by change E≤838882; omega⟩
       ·exact ⟨bx69_106,bx69_106_ok,rfl,by change 14692226≤W; omega,by change W≤14768045; omega,by change 838883≤E; omega,by change E≤1136573; omega⟩
      ·by_cases cutE899532:E≤899532
       ·exact ⟨bx69_107,bx69_107_ok,rfl,by change 14768046≤W; omega,by change W≤14862436; omega,by change 0≤E; omega,by change E≤899532; omega⟩
       ·exact ⟨bx69_108,bx69_108_ok,rfl,by change 14768046≤W; omega,by change W≤14862436; omega,by change 899533≤E; omega,by change E≤1230964; omega⟩
   ·by_cases cutW15649028:W≤15649028
    ·by_cases cutW15140285:W≤15140285
     ·by_cases cutW14981305:W≤14981305
      ·by_cases cutE975044:E≤975044
       ·exact ⟨bx69_109,bx69_109_ok,rfl,by change 14862437≤W; omega,by change W≤14981305; omega,by change 0≤E; omega,by change E≤975044; omega⟩
       ·exact ⟨bx69_110,bx69_110_ok,rfl,by change 14862437≤W; omega,by change W≤14981305; omega,by change 975045≤E; omega,by change E≤1349833; omega⟩
      ·by_cases cutE1058765:E≤1058765
       ·exact ⟨bx69_111,bx69_111_ok,rfl,by change 14981306≤W; omega,by change W≤15140285; omega,by change 0≤E; omega,by change E≤1058765; omega⟩
       ·exact ⟨bx69_112,bx69_112_ok,rfl,by change 14981306≤W; omega,by change W≤15140285; omega,by change 1058766≤E; omega,by change E≤1508813; omega⟩
     ·by_cases cutW15357204:W≤15357204
      ·by_cases cutE1179209:E≤1179209
       ·exact ⟨bx69_113,bx69_113_ok,rfl,by change 15140286≤W; omega,by change W≤15357204; omega,by change 0≤E; omega,by change E≤1179209; omega⟩
       ·exact ⟨bx69_114,bx69_114_ok,rfl,by change 15140286≤W; omega,by change W≤15357204; omega,by change 1179210≤E; omega,by change E≤1725732; omega⟩
      ·by_cases cutE1342014:E≤1342014
       ·exact ⟨bx69_115,bx69_115_ok,rfl,by change 15357205≤W; omega,by change W≤15649028; omega,by change 0≤E; omega,by change E≤1342014; omega⟩
       ·exact ⟨bx69_116,bx69_116_ok,rfl,by change 15357205≤W; omega,by change W≤15649028; omega,by change 1342015≤E; omega,by change E≤2017556; omega⟩
    ·by_cases cutW16518396:W≤16518396
     ·by_cases cutW16018490:W≤16018490
      ·by_cases cutE1543339:E≤1543339
       ·exact ⟨bx69_117,bx69_117_ok,rfl,by change 15649029≤W; omega,by change W≤16018490; omega,by change 0≤E; omega,by change E≤1543339; omega⟩
       ·exact ⟨bx69_118,bx69_118_ok,rfl,by change 15649029≤W; omega,by change W≤16018490; omega,by change 1543340≤E; omega,by change E≤2387018; omega⟩
      ·by_cases cutE1822676:E≤1822676
       ·exact ⟨bx69_119,bx69_119_ok,rfl,by change 16018491≤W; omega,by change W≤16518396; omega,by change 0≤E; omega,by change E≤1822676; omega⟩
       ·exact ⟨bx69_120,bx69_120_ok,rfl,by change 16018491≤W; omega,by change W≤16518396; omega,by change 1822677≤E; omega,by change E≤2886924; omega⟩
     ·by_cases cutW17160549:W≤17160549
      ·by_cases cutE2159524:E≤2159524
       ·exact ⟨bx69_121,bx69_121_ok,rfl,by change 16518397≤W; omega,by change W≤17160549; omega,by change 0≤E; omega,by change E≤2159524; omega⟩
       ·exact ⟨bx69_122,bx69_122_ok,rfl,by change 16518397≤W; omega,by change W≤17160549; omega,by change 2159525≤E; omega,by change E≤3529077; omega⟩
      ·exact ⟨bx69_123,bx69_123_ok,rfl,by change 17160550≤W; omega,by change W≤20693413; omega,by change 0≤E; omega,by change E≤7061941; omega⟩
 ·by_cases cutW16378191:W≤16378191
  ·by_cases cutW15980701:W≤15980701
   ·by_cases cutW15875286:W≤15875286
    ·exact ⟨bx69_124,bx69_124_ok,rfl,by change 15728622≤W; omega,by change W≤15875286; omega,by change 0≤E; omega,by change E≤146664; omega⟩
    ·exact ⟨bx69_125,bx69_125_ok,rfl,by change 15875287≤W; omega,by change W≤15980701; omega,by change 0≤E; omega,by change E≤252079; omega⟩
   ·by_cases cutW16100940:W≤16100940
    ·exact ⟨bx69_126,bx69_126_ok,rfl,by change 15980702≤W; omega,by change W≤16100940; omega,by change 0≤E; omega,by change E≤372318; omega⟩
    ·by_cases cutW16239026:W≤16239026
     ·exact ⟨bx69_127,bx69_127_ok,rfl,by change 16100941≤W; omega,by change W≤16239026; omega,by change 0≤E; omega,by change E≤510404; omega⟩
     ·exact ⟨bx69_128,bx69_128_ok,rfl,by change 16239027≤W; omega,by change W≤16378191; omega,by change 0≤E; omega,by change E≤649569; omega⟩
  ·by_cases cutW16731677:W≤16731677
   ·by_cases cutW16544537:W≤16544537
    ·exact ⟨bx69_129,bx69_129_ok,rfl,by change 16378192≤W; omega,by change W≤16544537; omega,by change 0≤E; omega,by change E≤815915; omega⟩
    ·exact ⟨bx69_130,bx69_130_ok,rfl,by change 16544538≤W; omega,by change W≤16731677; omega,by change 0≤E; omega,by change E≤1003055; omega⟩
   ·by_cases cutW16923204:W≤16923204
    ·exact ⟨bx69_131,bx69_131_ok,rfl,by change 16731678≤W; omega,by change W≤16923204; omega,by change 0≤E; omega,by change E≤1194582; omega⟩
    ·by_cases cutW17152138:W≤17152138
     ·exact ⟨bx69_132,bx69_132_ok,rfl,by change 16923205≤W; omega,by change W≤17152138; omega,by change 0≤E; omega,by change E≤1423516; omega⟩
     ·exact ⟨bx69_133,bx69_133_ok,rfl,by change 17152139≤W; omega,by change W≤20693413; omega,by change 0≤E; omega,by change E≤4964791; omega⟩
 ·exact ⟨bx69_134,bx69_134_ok,rfl,by change 17825772≤W; omega,by change W≤20693413; omega,by change 0≤E; omega,by change E≤2867641; omega⟩
 ·exact ⟨bx69_135,bx69_135_ok,rfl,by change 19922922≤W; omega,by change W≤20693413; omega,by change 0≤E; omega,by change E≤770491; omega⟩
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
   have costBound : (∑ i,cost69 b (k i))≤W-3*(wY-1)-2*b*wY :=
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>cost69_le b (k i))).trans (hlead.trans hdlc)
   obtain ⟨c,hc,hcb,hcl,hcu,elo,ehi⟩:=interval_cover b W _ hb8 hlo hW costBound
   obtain ⟨t,ht,hs,hcredit,b5⟩:=choose65 c hc k (Az z₀) BinaryIRSProfile.card_index (hP z₀ hzS).2.1
    (by
     rw [hcb]
     by_cases hb5 : b=5 ∨ b=6
     ·simpa only [fitOrder67,missOrder67,cap67,if_pos hb5] using
       hsum.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hcu) (3*(wY-1)))
     ·simpa only [fitOrder67,missOrder67,cap67,if_neg hb5] using
       hm.trans (Nat.sub_le_sub_right hcu (3*(wY-1)))) (by rw[hcb];exact elo) (by rw[hcb];exact ehi)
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
