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
abbrev A:ℕ:=1477300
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
def bx70_0:Interval:=⟨0,3145722,6076047,0,165922391999999712,0,-6540107618000000576,[⟨13,3,0,13826866,38409799,0,1000000000⟩],0,2930325⟩
theorem bx70_0_ok:bx70_0.valid:=by decide +kernel
def bx70_1:Interval:=⟨0,6076048,8182219,0,141891470000000016,0,-5718226240999999968,[⟨12,3,0,14189147,35455199,0,1000000000⟩],0,5036497⟩
theorem bx70_1_ok:bx70_1.valid:=by decide +kernel
def bx70_2:Interval:=⟨0,8182220,9926393,0,61179529499999944,0,-5703291694500000280,[⟨12,3,0,13595451,35455199,0,1000000000⟩],0,6780671⟩
theorem bx70_2_ok:bx70_2.valid:=by decide +kernel
def bx70_3:Interval:=⟨0,9926394,12460896,0,57340759499999728,0,-5345433024500001360,[⟨12,3,0,12742391,35455199,0,1000000000⟩],0,9315174⟩
theorem bx70_3_ok:bx70_3.valid:=by decide +kernel
def bx70_4:Interval:=⟨0,12460897,16163646,0,40447872000000104,0,-3950408831999999480,[⟨10,3,0,13482624,29545999,0,1000000000⟩],0,13017924⟩
theorem bx70_4_ok:bx70_4.valid:=by decide +kernel
def bx70_5:Interval:=⟨0,16163647,20693413,0,194206038000000352,0,-5945692547999997536,[⟨16,5,0,7469463,47273599,0,1000000000⟩],0,17547691⟩
theorem bx70_5_ok:bx70_5.valid:=by decide +kernel
def bx70_6:Interval:=⟨1,5242872,7551398,12598,0,147088193999999296,-6498623844000014006,[⟨13,3,0,13371654,38409799,0,1000000000⟩],0,2308526⟩
theorem bx70_6_ok:bx70_6.valid:=by decide +kernel
def bx70_7:Interval:=⟨1,7551399,9219669,0,0,138268659999972016,-5710495658000055968,[⟨12,3,0,13826866,35455199,0,1000000000⟩],0,3976797⟩
theorem bx70_7_ok:bx70_7.valid:=by decide +kernel
def bx70_8:Interval:=⟨1,9219670,10438289,0,0,120344885999998560,-5549236410000004320,[⟨12,3,0,13371654,35455199,0,1000000000⟩],0,5195417⟩
theorem bx70_8_ok:bx70_8.valid:=by decide +kernel
def bx70_9:Interval:=⟨1,10438290,11942524,116509139999999776,58254570000000304,0,-5547129609999999088,[⟨12,3,0,12945460,35455199,0,1000000000⟩],0,6699652⟩
theorem bx70_9_ok:bx70_9.valid:=by decide +kernel
def bx70_10:Interval:=⟨1,11942525,14163621,76275069999988672,38137534999994544,0,-3699340895000027280,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,8920749⟩
theorem bx70_10_ok:bx70_10.valid:=by decide +kernel
def bx70_11:Interval:=⟨1,14163622,17408504,56265184000004616,28132592000000728,0,-3446242519999999520,[⟨9,3,0,14066296,26591399,0,1000000000⟩],0,12165632⟩
theorem bx70_11_ok:bx70_11.valid:=by decide +kernel
def bx70_12:Interval:=⟨1,17408505,20693413,388412076000000832,194206038000000480,0,-6334104623999997600,[⟨16,5,0,7469463,47273599,0,1000000000⟩],0,15450541⟩
theorem bx70_12_ok:bx70_12.valid:=by decide +kernel
def bx70_13:Interval:=⟨2,7340022,9061356,0,0,138268660000002128,-5848764318000000000,[⟨12,3,0,13826866,35455199,0,1000000000⟩],0,1721334⟩
theorem bx70_13_ok:bx70_13.valid:=by decide +kernel
def bx70_14:Interval:=⟨2,9061357,10325462,0,0,125455939999998272,-6247705812000003456,[⟨13,3,0,12545594,38409799,0,1000000000⟩],0,2985440⟩
theorem bx70_14_ok:bx70_14.valid:=by decide +kernel
def bx70_15:Interval:=⟨2,10325463,11234038,0,0,118395953999993904,-5577764944000012192,[⟨12,3,0,13155106,35455199,0,1000000000⟩],0,3894016⟩
theorem bx70_15_ok:bx70_15.valid:=by decide +kernel
def bx70_16:Interval:=⟨2,11234039,11929667,194659556000000544,52408342000000400,0,-4544551941999999344,[⟨10,3,0,14973812,29545999,0,1000000000⟩],0,4589645⟩
theorem bx70_16_ok:bx70_16.valid:=by decide +kernel
def bx70_17:Interval:=⟨2,11929668,12913329,156971940000025696,39242985000007064,0,-3885055514999990376,[⟨9,3,0,15697194,26591399,0,1000000000⟩],0,5573307⟩
theorem bx70_17_ok:bx70_17.valid:=by decide +kernel
def bx70_18:Interval:=⟨2,12913330,14342713,168795551999997696,42198887999999584,0,-4290220280000001248,[⟨10,3,0,14066296,29545999,0,1000000000⟩],0,7002691⟩
theorem bx70_18_ok:bx70_18.valid:=by decide +kernel
def bx70_19:Interval:=⟨2,14342714,16442121,114513312000021328,28628328000006144,0,-3564226835999981568,[⟨9,3,0,14314164,26591399,0,1000000000⟩],0,9102099⟩
theorem bx70_19_ok:bx70_19.valid:=by decide +kernel
def bx70_20:Interval:=⟨2,16442122,19509225,106973231999997856,26743307999999284,0,-3329541846000004300,[⟨9,3,0,13371654,26591399,0,1000000000⟩],0,12169203⟩
theorem bx70_20_ok:bx70_20.valid:=by decide +kernel
def bx70_21:Interval:=⟨2,19509226,20693413,702129521999999360,175532380499999680,0,-6815884987500002880,[⟨16,5,0,7469463,47273599,0,1000000000⟩],0,13353391⟩
theorem bx70_21_ok:bx70_21.valid:=by decide +kernel
def bx70_22:Interval:=⟨3,9437172,10591375,0,0,120344885999999920,-5789926182000000080,[⟨12,3,0,13371654,35455199,0,1000000000⟩],0,1154203⟩
theorem bx70_22_ok:bx70_22.valid:=by decide +kernel
def bx70_23:Interval:=⟨3,10591376,11411942,0,0,105791734999987968,-4549044605000012032,[⟨10,3,0,15113105,29545999,0,1000000000⟩],0,1974770⟩
theorem bx70_23_ok:bx70_23.valid:=by decide +kernel
def bx70_24:Interval:=⟨3,11411943,12017751,0,0,89842871999994672,-4522091224000010656,[⟨10,3,0,14973812,29545999,0,1000000000⟩],0,2580579⟩
theorem bx70_24_ok:bx70_24.valid:=by decide +kernel
def bx70_25:Interval:=⟨3,12017752,12474474,0,0,80032510000024864,-3921592989999975136,[⟨9,3,0,16006502,26591399,0,1000000000⟩],0,3037302⟩
theorem bx70_25_ok:bx70_25.valid:=by decide +kernel
def bx70_26:Interval:=⟨3,12474475,12870538,72854615000015712,14570923000003186,58283691999999536,-4429560592000000246,[⟨10,3,0,14570923,29545999,0,1000000000⟩],0,3433366⟩
theorem bx70_26_ok:bx70_26.valid:=by decide +kernel
def bx70_27:Interval:=⟨3,12870539,13257320,245503834000032992,43324206000010568,0,-4476834619999980152,[⟨10,3,0,14441402,29545999,0,1000000000⟩],0,3820148⟩
theorem bx70_27_ok:bx70_27.valid:=by decide +kernel
def bx70_28:Interval:=⟨3,13257321,13807276,183295056999991520,33326373999999688,0,-3315974213000000936,[⟨8,3,0,16663187,23636799,0,1000000000⟩],0,4370104⟩
theorem bx70_28_ok:bx70_28.valid:=by decide +kernel
def bx70_29:Interval:=⟨3,13807277,14546280,211583469999998656,37782762500000112,0,-3800945907499999664,[⟨9,3,0,15113105,26591399,0,1000000000⟩],0,5109108⟩
theorem bx70_29_ok:bx70_29.valid:=by decide +kernel
def bx70_30:Interval:=⟨3,14546281,15521996,205652730000000992,34275454999999260,0,-4270721693000007652,[⟨10,3,0,13710182,29545999,0,1000000000⟩],0,6084824⟩
theorem bx70_30_ok:bx70_30.valid:=by decide +kernel
def bx70_31:Interval:=⟨3,15521997,16977948,137295125999993184,22882520999998868,0,-3058630307000003396,[⟨8,3,0,15255014,23636799,0,1000000000⟩],0,7540776⟩
theorem bx70_31_ok:bx70_31.valid:=by decide +kernel
def bx70_32:Interval:=⟨3,16977949,19434868,80895348000000784,13482558000000048,0,-2521238346000000352,[⟨7,4,0,13482558,20682199,0,1000000000⟩],0,9997696⟩
theorem bx70_32_ok:bx70_32.valid:=by decide +kernel
def bx70_33:Interval:=⟨3,19434869,20693413,1053194283000000768,175532380500000128,0,-7166949748499999616,[⟨16,5,0,7469463,47273599,0,1000000000⟩],0,11256241⟩
theorem bx70_33_ok:bx70_33.valid:=by decide +kernel
def bx70_34:Interval:=⟨4,11534322,12106765,0,0,89022378000000032,-4569815404000000000,[⟨10,3,0,14837063,29545999,0,1000000000⟩],0,572443⟩
theorem bx70_34_ok:bx70_34.valid:=by decide +kernel
def bx70_35:Interval:=⟨4,12106766,12538335,0,0,88216734000005440,-4528459012000000000,[⟨10,3,0,14702789,29545999,0,1000000000⟩],0,1004013⟩
theorem bx70_35_ok:bx70_35.valid:=by decide +kernel
def bx70_36:Interval:=⟨4,12538336,12862013,13989,2548,87425537999996032,-4487844284000001420,[⟨10,3,0,14570923,29545999,0,1000000000⟩],0,1327691⟩
theorem bx70_36_ok:bx70_36.valid:=by decide +kernel
def bx70_37:Interval:=⟨4,12862014,13098449,0,0,86648411999999056,-4447951816000000944,[⟨10,3,0,14441402,29545999,0,1000000000⟩],0,1564127⟩
theorem bx70_37_ok:bx70_37.valid:=by decide +kernel
def bx70_38:Interval:=⟨4,13098450,13275777,86648411999978944,14441401999996118,57765608000007304,-4462393217999998814,[⟨10,3,0,14441402,29545999,0,1000000000⟩],0,1741455⟩
theorem bx70_38_ok:bx70_38.valid:=by decide +kernel
def bx70_39:Interval:=⟨4,13275778,13417086,86648412000017856,14441402000003214,57765607999996648,-4462393218000001786,[⟨10,3,0,14441402,29545999,0,1000000000⟩],0,1882764⟩
theorem bx70_39_ok:bx70_39.valid:=by decide +kernel
def bx70_40:Interval:=⟨4,13417087,13530796,93281874000014304,15546979000002292,46640936999997552,-3902291729000002844,[⟨9,3,0,15546979,26591399,0,1000000000⟩],0,1996474⟩
theorem bx70_40_ok:bx70_40.valid:=by decide +kernel
def bx70_41:Interval:=⟨4,13530797,13630293,92397677999962672,15399612999993766,46198839000005040,-3865302863000002388,[⟨9,3,0,15399613,26591399,0,1000000000⟩],0,2095971⟩
theorem bx70_41_ok:bx70_41.valid:=by decide +kernel
def bx70_42:Interval:=⟨4,13630294,13717353,92397677999907472,15399612999984408,46198839000018336,-3865302862999998280,[⟨9,3,0,15399613,26591399,0,1000000000⟩],0,2183031⟩
theorem bx70_42_ok:bx70_42.valid:=by decide +kernel
def bx70_43:Interval:=⟨4,13717354,13799652,200194969000058688,30799226000009420,15399612999987314,-3896102089000011588,[⟨9,3,0,15399613,26591399,0,1000000000⟩],0,2265330⟩
theorem bx70_43_ok:bx70_43.valid:=by decide +kernel
def bx70_44:Interval:=⟨4,13799653,13895453,200194968999990656,30799226000000468,15399613000005500,-3896102088999988316,[⟨9,3,0,15399613,26591399,0,1000000000⟩],0,2361131⟩
theorem bx70_44_ok:bx70_44.valid:=by decide +kernel
def bx70_45:Interval:=⟨4,13895454,14011462,216107512615102240,33261764985110188,0,-3880915087746070312,[⟨9,3,0,15255014,26591399,0,985483599⟩,⟨13,5,1,12945328,26066759,0,14516401⟩],0,2477140⟩
theorem bx70_45_ok:bx70_45.valid:=by decide +kernel
def bx70_46:Interval:=⟨4,14011463,14161911,216107512615126880,33261764985112436,0,-3880915087746063568,[⟨9,3,0,15255014,26591399,0,985483599⟩,⟨13,5,1,12945328,25916310,0,14516401⟩],0,2627589⟩
theorem bx70_46_ok:bx70_46.valid:=by decide +kernel
def bx70_47:Interval:=⟨4,14161912,14331167,214126098534880128,32956799513631828,0,-3845332340865835154,[⟨9,3,0,15113105,26591399,0,985616695⟩,⟨13,5,1,12945328,25747054,0,14383306⟩],0,2796845⟩
theorem bx70_47_ok:bx70_47.valid:=by decide +kernel
def bx70_48:Interval:=⟨4,14331168,14541415,213339234757183552,32821420731892252,0,-3347784914500292890,[⟨7,3,0,17952068,20682199,0,457070193⟩,⟨9,3,0,15113105,26591399,0,542929807⟩],0,3007093⟩
theorem bx70_48_ok:bx70_48.valid:=by decide +kernel
def bx70_49:Interval:=⟨4,14541416,14792727,212267184998932864,32656489999895560,0,-3281977245000313320,[⟨8,3,0,16328245,23636799,0,1000000000⟩],0,3258405⟩
theorem bx70_49_ok:bx70_49.valid:=by decide +kernel
def bx70_50:Interval:=⟨4,14792728,15106868,210155048999993088,32331545999999392,0,-3249320373000001824,[⟨8,3,0,16165773,23636799,0,1000000000⟩],0,3572546⟩
theorem bx70_50_ok:bx70_50.valid:=by decide +kernel
def bx70_51:Interval:=⟨4,15106869,15585442,218703682026180480,31243383146597180,0,-3022797319544110686,[⟨7,4,0,15399547,20682199,0,507212698⟩,⟨8,3,0,15850339,23636799,0,492787302⟩],0,4051120⟩
theorem bx70_51_ok:bx70_51.valid:=by decide +kernel
def bx70_52:Interval:=⟨4,15585443,16340691,213569710718647680,30509958674092532,0,-2951838501760794968,[⟨7,4,0,14973746,20682199,0,509390881⟩,⟨8,3,0,15546979,23636799,0,490609119⟩],0,4806369⟩
theorem bx70_52_ok:bx70_52.valid:=by decide +kernel
def bx70_53:Interval:=⟨4,16340692,17396859,296245799174275584,42320828453467696,0,-2863709392122012360,[⟨7,4,0,14441336,20682199,0,651229813⟩,⟨8,4,0,13482558,23636799,0,348770187⟩],0,5862537⟩
theorem bx70_53_ok:bx70_53.valid:=by decide +kernel
def bx70_54:Interval:=⟨4,17396860,20693413,0,0,0,-1938422693000000000,[⟨6,4,0,13945487,17727599,0,1000000000⟩],0,9159091⟩
theorem bx70_54_ok:bx70_54.valid:=by decide +kernel
def bx70_55:Interval:=⟨5,13631472,13803450,327241776249999296,19249516249999888,61598451999998728,-3926901315000001272,[⟨9,3,0,15399613,26591399,0,1000000000⟩],0,171978⟩
theorem bx70_55_ok:bx70_55.valid:=by decide +kernel
def bx70_56:Interval:=⟨5,13803451,13896386,327241776249989120,19249516249999332,61598451999999824,-3926901315000000476,[⟨9,3,0,15399613,26591399,0,1000000000⟩],0,264914⟩
theorem bx70_56_ok:bx70_56.valid:=by decide +kernel
def bx70_57:Interval:=⟨5,13896387,13946376,327241776250014400,19249516250000736,61598451999997240,-3926901315000004832,[⟨9,3,0,15399613,26591399,0,1000000000⟩],0,314904⟩
theorem bx70_57_ok:bx70_57.valid:=by decide +kernel
def bx70_58:Interval:=⟨5,13946377,13973349,324169047500025088,19068767500001372,61020055999997488,-3890028570000007252,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,341877⟩
theorem bx70_58_ok:bx70_58.valid:=by decide +kernel
def bx70_59:Interval:=⟨5,13973350,13987858,324169047499965632,19068767499998056,61020056000003952,-3890028570000000000,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,356386⟩
theorem bx70_59_ok:bx70_59.valid:=by decide +kernel
def bx70_60:Interval:=⟨5,13987859,13995685,324169047499965632,19068767499998056,61020056000003952,-3890028570000000000,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,364213⟩
theorem bx70_60_ok:bx70_60.valid:=by decide +kernel
def bx70_61:Interval:=⟨5,13995686,13999900,324169047499999296,19068767499999956,61020056000002584,-3890028570000000044,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,368428⟩
theorem bx70_61_ok:bx70_61.valid:=by decide +kernel
def bx70_62:Interval:=⟨5,13999901,14007815,324169047499999296,19068767499999956,61020056000002584,-3890028570000000044,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,367175⟩
theorem bx70_62_ok:bx70_62.valid:=by decide +kernel
def bx70_63:Interval:=⟨5,13999901,14007815,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32192965,367176,43739837⟩],367176,376343⟩
theorem bx70_63_ok:bx70_63.valid:=by decide +kernel
def bx70_64:Interval:=⟨5,14007816,14015006,324169047499999296,19068767499999956,61020056000002584,-3890028570000000044,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,369607⟩
theorem bx70_64_ok:bx70_64.valid:=by decide +kernel
def bx70_65:Interval:=⟨5,14007816,14015006,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32183447,369608,43739837⟩],369608,383534⟩
theorem bx70_65_ok:bx70_65.valid:=by decide +kernel
def bx70_66:Interval:=⟨5,14015007,14024381,324169047499999296,19068767499999956,61020056000002584,-3890028570000000044,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,369226⟩
theorem bx70_66_ok:bx70_66.valid:=by decide +kernel
def bx70_67:Interval:=⟨5,14015007,14024381,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32163935,369227,43739837⟩],369227,377015⟩
theorem bx70_67_ok:bx70_67.valid:=by decide +kernel
def bx70_68:Interval:=⟨5,14015007,14024381,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32179513,377016,43739837⟩],377016,392909⟩
theorem bx70_68_ok:bx70_68.valid:=by decide +kernel
def bx70_69:Interval:=⟨5,14024382,14032776,324169047499999296,19068767499999956,61020056000002584,-3890028570000000044,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,371011⟩
theorem bx70_69_ok:bx70_69.valid:=by decide +kernel
def bx70_70:Interval:=⟨5,14024382,14032776,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32150715,371012,43739837⟩],371012,380905⟩
theorem bx70_70_ok:bx70_70.valid:=by decide +kernel
def bx70_71:Interval:=⟨5,14024382,14032776,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32170503,380906,43739837⟩],380906,401304⟩
theorem bx70_71_ok:bx70_71.valid:=by decide +kernel
def bx70_72:Interval:=⟨5,14032777,14040271,324169047499999296,19068767499999956,61020056000002584,-3890028570000000044,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,372622⟩
theorem bx70_72_ok:bx70_72.valid:=by decide +kernel
def bx70_73:Interval:=⟨5,14032777,14040271,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32138947,372623,43739837⟩],372623,384457⟩
theorem bx70_73_ok:bx70_73.valid:=by decide +kernel
def bx70_74:Interval:=⟨5,14032777,14040271,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32162617,384458,43739837⟩],384458,408799⟩
theorem bx70_74_ok:bx70_74.valid:=by decide +kernel
def bx70_75:Interval:=⟨5,14040272,14049737,324169047499999296,19068767499999956,61020056000002584,-3890028570000000044,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,372328⟩
theorem bx70_75_ok:bx70_75.valid:=by decide +kernel
def bx70_76:Interval:=⟨5,14040272,14049737,0,0,26870014744162064,-3957220353875072400,[⟨9,3,0,15255014,26591399,0,960757668⟩,⟨19,3,2,12449457,35074027,372329,39242332⟩],372329,378798⟩
theorem bx70_76_ok:bx70_76.valid:=by decide +kernel
def bx70_77:Interval:=⟨5,14040272,14049737,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32132367,378799,43739837⟩],378799,391689⟩
theorem bx70_77_ok:bx70_77.valid:=by decide +kernel
def bx70_78:Interval:=⟨5,14040272,14049737,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32158149,391690,43739837⟩],391690,418265⟩
theorem bx70_78_ok:bx70_78.valid:=by decide +kernel
def bx70_79:Interval:=⟨5,14049738,14058607,324169047499999296,19068767499999956,61020056000002584,-3890028570000000044,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,373883⟩
theorem bx70_79_ok:bx70_79.valid:=by decide +kernel
def bx70_80:Interval:=⟨5,14049738,14058607,0,0,26870014744162064,-3957220353875072400,[⟨9,3,0,15255014,26591399,0,960757668⟩,⟨19,3,2,12449457,35059397,373884,39242332⟩],373884,381402⟩
theorem bx70_80_ok:bx70_80.valid:=by decide +kernel
def bx70_81:Interval:=⟨5,14049738,14058607,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32119835,381403,43739837⟩],381403,396459⟩
theorem bx70_81_ok:bx70_81.valid:=by decide +kernel
def bx70_82:Interval:=⟨5,14049738,14058607,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32149949,396460,43739837⟩],396460,427135⟩
theorem bx70_82_ok:bx70_82.valid:=by decide +kernel
def bx70_83:Interval:=⟨5,14058608,14066957,324169047499999296,19068767499999956,61020056000002584,-3890028570000000044,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,375317⟩
theorem bx70_83_ok:bx70_83.valid:=by decide +kernel
def bx70_84:Interval:=⟨5,14058608,14066957,0,0,26870014744162064,-3957220353875072400,[⟨9,3,0,15255014,26591399,0,960757668⟩,⟨19,3,2,12449457,35045565,375318,39242332⟩],375318,383726⟩
theorem bx70_84_ok:bx70_84.valid:=by decide +kernel
def bx70_85:Interval:=⟨5,14058608,14066957,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32107783,383727,43739837⟩],383727,400609⟩
theorem bx70_85_ok:bx70_85.valid:=by decide +kernel
def bx70_86:Interval:=⟨5,14058608,14066957,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32141549,400610,43739837⟩],400610,435485⟩
theorem bx70_86_ok:bx70_86.valid:=by decide +kernel
def bx70_87:Interval:=⟨5,14066958,14074742,324169047500015936,19068767500000960,61020055999992088,-3890028570000007912,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,376714⟩
theorem bx70_87_ok:bx70_87.valid:=by decide +kernel
def bx70_88:Interval:=⟨5,14066958,14074742,0,0,26870014744162064,-3957220353875072400,[⟨9,3,0,15255014,26591399,0,960757668⟩,⟨19,3,2,12449457,35032789,376715,39242332⟩],376715,386095⟩
theorem bx70_88_ok:bx70_88.valid:=by decide +kernel
def bx70_89:Interval:=⟨5,14066958,14074742,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32096951,386096,43739837⟩],386096,405046⟩
theorem bx70_89_ok:bx70_89.valid:=by decide +kernel
def bx70_90:Interval:=⟨5,14066958,14074742,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32134853,405047,43739837⟩],405047,443270⟩
theorem bx70_90_ok:bx70_90.valid:=by decide +kernel
def bx70_91:Interval:=⟨5,14074743,14082014,324169047500015936,19068767500000960,61020055999992088,-3890028570000007912,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,378007⟩
theorem bx70_91_ok:bx70_91.valid:=by decide +kernel
def bx70_92:Interval:=⟨5,14074743,14082014,0,0,26870014744162064,-3957220353875072400,[⟨9,3,0,15255014,26591399,0,960757668⟩,⟨19,3,2,12449457,35020831,378008,39242332⟩],378008,388125⟩
theorem bx70_92_ok:bx70_92.valid:=by decide +kernel
def bx70_93:Interval:=⟨5,14074743,14082014,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32086467,388126,43739837⟩],388126,408783⟩
theorem bx70_93_ok:bx70_93.valid:=by decide +kernel
def bx70_94:Interval:=⟨5,14074743,14082014,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32127783,408784,43739837⟩],408784,450542⟩
theorem bx70_94_ok:bx70_94.valid:=by decide +kernel
def bx70_95:Interval:=⟨5,14082015,14088848,324169047500017088,19068767500001032,61020055999991936,-3890028570000008064,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,379190⟩
theorem bx70_95_ok:bx70_95.valid:=by decide +kernel
def bx70_96:Interval:=⟨5,14082015,14088848,0,0,26870014744162064,-3957220353875072400,[⟨9,3,0,15255014,26591399,0,960757668⟩,⟨19,3,2,12449457,35009529,379191,39242332⟩],379191,389898⟩
theorem bx70_96_ok:bx70_96.valid:=by decide +kernel
def bx70_97:Interval:=⟨5,14082015,14088848,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32076345,389899,43739837⟩],389899,411936⟩
theorem bx70_97_ok:bx70_97.valid:=by decide +kernel
def bx70_98:Interval:=⟨5,14082015,14088848,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32120421,411937,43739837⟩],411937,457376⟩
theorem bx70_98_ok:bx70_98.valid:=by decide +kernel
def bx70_99:Interval:=⟨5,14088849,14095247,324169047499991168,19068767499999488,61020056000000360,-3890028570000000000,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,380316⟩
theorem bx70_99_ok:bx70_99.valid:=by decide +kernel
def bx70_100:Interval:=⟨5,14088849,14095247,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32044383,380317,43739837⟩],380317,391698⟩
theorem bx70_100_ok:bx70_100.valid:=by decide +kernel
def bx70_101:Interval:=⟨5,14088849,14095247,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32067147,391699,43739837⟩],391699,415224⟩
theorem bx70_101_ok:bx70_101.valid:=by decide +kernel
def bx70_102:Interval:=⟨5,14088849,14095247,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32114199,415225,43739837⟩],415225,463775⟩
theorem bx70_102_ok:bx70_102.valid:=by decide +kernel
def bx70_103:Interval:=⟨5,14095248,14101237,324169047499991168,19068767499999488,61020056000000360,-3890028570000000000,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,381372⟩
theorem bx70_103_ok:bx70_103.valid:=by decide +kernel
def bx70_104:Interval:=⟨5,14095248,14101237,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32034515,381373,43739837⟩],381373,393481⟩
theorem bx70_104_ok:bx70_104.valid:=by decide +kernel
def bx70_105:Interval:=⟨5,14095248,14101237,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32058733,393482,43739837⟩],393482,418509⟩
theorem bx70_105_ok:bx70_105.valid:=by decide +kernel
def bx70_106:Interval:=⟨5,14095248,14101237,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32108789,418510,43739837⟩],418510,469765⟩
theorem bx70_106_ok:bx70_106.valid:=by decide +kernel
def bx70_107:Interval:=⟨5,14101238,14106870,324169047499991168,19068767499999488,61020056000000360,-3890028570000000000,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,382344⟩
theorem bx70_107_ok:bx70_107.valid:=by decide +kernel
def bx70_108:Interval:=⟨5,14101238,14106870,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32025193,382345,43739837⟩],382345,395060⟩
theorem bx70_108_ok:bx70_108.valid:=by decide +kernel
def bx70_109:Interval:=⟨5,14101238,14106870,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32050625,395061,43739837⟩],395061,421343⟩
theorem bx70_109_ok:bx70_109.valid:=by decide +kernel
def bx70_110:Interval:=⟨5,14101238,14106870,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32103191,421344,43739837⟩],421344,475398⟩
theorem bx70_110_ok:bx70_110.valid:=by decide +kernel
def bx70_111:Interval:=⟨5,14106871,14112147,324169047499991168,19068767499999488,61020056000000360,-3890028570000000000,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,383270⟩
theorem bx70_111_ok:bx70_111.valid:=by decide +kernel
def bx70_112:Interval:=⟨5,14106871,14112147,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32016491,383271,43739837⟩],383271,396611⟩
theorem bx70_112_ok:bx70_112.valid:=by decide +kernel
def bx70_113:Interval:=⟨5,14106871,14112147,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32043173,396612,43739837⟩],396612,424186⟩
theorem bx70_113_ok:bx70_113.valid:=by decide +kernel
def bx70_114:Interval:=⟨5,14106871,14112147,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32098323,424187,43739837⟩],424187,480675⟩
theorem bx70_114_ok:bx70_114.valid:=by decide +kernel
def bx70_115:Interval:=⟨5,14112148,14117118,324169047499991168,19068767499999488,61020056000000360,-3890028570000000000,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,384121⟩
theorem bx70_115_ok:bx70_115.valid:=by decide +kernel
def bx70_116:Interval:=⟨5,14112148,14117118,0,0,27116741281316692,-3914192909383908252,[⟨9,3,0,15255014,26591399,0,960033771⟩,⟨17,3,2,14314164,29053651,384122,39966229⟩],384122,397996⟩
theorem bx70_116_ok:bx70_116.valid:=by decide +kernel
def bx70_117:Interval:=⟨5,14112148,14117118,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32036001,397997,43739837⟩],397997,426654⟩
theorem bx70_117_ok:bx70_117.valid:=by decide +kernel
def bx70_118:Interval:=⟨5,14112148,14117118,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32093317,426655,43739837⟩],426655,485646⟩
theorem bx70_118_ok:bx70_118.valid:=by decide +kernel
def bx70_119:Interval:=⟨5,14117119,14121784,324169047499991168,19068767499999488,61020056000000360,-3890028570000000000,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,384933⟩
theorem bx70_119_ok:bx70_119.valid:=by decide +kernel
def bx70_120:Interval:=⟨5,14117119,14121784,0,0,27116741281316692,-3914192909383908252,[⟨9,3,0,15255014,26591399,0,960033771⟩,⟨17,3,2,14314164,29045943,384934,39966229⟩],384934,399476⟩
theorem bx70_120_ok:bx70_120.valid:=by decide +kernel
def bx70_121:Interval:=⟨5,14117119,14121784,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32029629,399477,43739837⟩],399477,429373⟩
theorem bx70_121_ok:bx70_121.valid:=by decide +kernel
def bx70_122:Interval:=⟨5,14117119,14121784,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32089423,429374,43739837⟩],429374,490312⟩
theorem bx70_122_ok:bx70_122.valid:=by decide +kernel
def bx70_123:Interval:=⟨5,14121785,14126196,324169047499991168,19068767499999488,61020056000000360,-3890028570000000000,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,385675⟩
theorem bx70_123_ok:bx70_123.valid:=by decide +kernel
def bx70_124:Interval:=⟨5,14121785,14126196,0,0,27116741281316692,-3914192909383908252,[⟨9,3,0,15255014,26591399,0,960033771⟩,⟨17,3,2,14314164,29038603,385676,39966229⟩],385676,400771⟩
theorem bx70_124_ok:bx70_124.valid:=by decide +kernel
def bx70_125:Interval:=⟨5,14121785,14126196,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32023395,400772,43739837⟩],400772,431666⟩
theorem bx70_125_ok:bx70_125.valid:=by decide +kernel
def bx70_126:Interval:=⟨5,14121785,14126196,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32085185,431667,43739837⟩],431667,494724⟩
theorem bx70_126_ok:bx70_126.valid:=by decide +kernel
def bx70_127:Interval:=⟨5,14126197,14130554,0,0,61020056000000296,-3890028570000000000,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,386662⟩
theorem bx70_127_ok:bx70_127.valid:=by decide +kernel
def bx70_128:Interval:=⟨5,14126197,14130554,0,0,27116741281316692,-3914192909383908252,[⟨9,3,0,15255014,26591399,0,960033771⟩,⟨17,3,2,14314164,29031861,386663,39966229⟩],386663,402176⟩
theorem bx70_128_ok:bx70_128.valid:=by decide +kernel
def bx70_129:Interval:=⟨5,14126197,14130554,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32017489,402177,43739837⟩],402177,433821⟩
theorem bx70_129_ok:bx70_129.valid:=by decide +kernel
def bx70_130:Interval:=⟨5,14126197,14130554,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32080779,433822,43739837⟩],433822,499082⟩
theorem bx70_130_ok:bx70_130.valid:=by decide +kernel
def bx70_131:Interval:=⟨5,14130555,14135961,0,0,61020056000000296,-3890028570000000000,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,389930⟩
theorem bx70_131_ok:bx70_131.valid:=by decide +kernel
def bx70_132:Interval:=⟨5,14130555,14135961,0,0,27116741281316692,-3914192909383908252,[⟨9,3,0,15255014,26591399,0,960033771⟩,⟨17,3,2,14314164,29027583,389931,39966229⟩],389931,405724⟩
theorem bx70_132_ok:bx70_132.valid:=by decide +kernel
def bx70_133:Interval:=⟨5,14130555,14135961,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32013771,405725,43739837⟩],405725,438137⟩
theorem bx70_133_ok:bx70_133.valid:=by decide +kernel
def bx70_134:Interval:=⟨5,14130555,14135961,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32078597,438138,43739837⟩],438138,504489⟩
theorem bx70_134_ok:bx70_134.valid:=by decide +kernel
def bx70_135:Interval:=⟨5,14135962,14142715,0,0,61020056000000296,-3890028570000000000,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,393986⟩
theorem bx70_135_ok:bx70_135.valid:=by decide +kernel
def bx70_136:Interval:=⟨5,14135962,14142715,0,0,27116741281316692,-3914192909383908252,[⟨9,3,0,15255014,26591399,0,960033771⟩,⟨17,3,2,14314164,29022187,393987,39966229⟩],393987,410047⟩
theorem bx70_136_ok:bx70_136.valid:=by decide +kernel
def bx70_137:Interval:=⟨5,14135962,14142715,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32008909,410048,43739837⟩],410048,443237⟩
theorem bx70_137_ok:bx70_137.valid:=by decide +kernel
def bx70_138:Interval:=⟨5,14135962,14142715,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32075289,443238,43739837⟩],443238,511243⟩
theorem bx70_138_ok:bx70_138.valid:=by decide +kernel
def bx70_139:Interval:=⟨5,14142716,14151211,0,0,61020055999999048,-3890028570000000952,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,399052⟩
theorem bx70_139_ok:bx70_139.valid:=by decide +kernel
def bx70_140:Interval:=⟨5,14142716,14151211,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,31969927,399053,43739837⟩],399053,415594⟩
theorem bx70_140_ok:bx70_140.valid:=by decide +kernel
def bx70_141:Interval:=⟨5,14142716,14151211,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32003011,415595,43739837⟩],415595,449785⟩
theorem bx70_141_ok:bx70_141.valid:=by decide +kernel
def bx70_142:Interval:=⟨5,14142716,14151211,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32071393,449786,43739837⟩],449786,519739⟩
theorem bx70_142_ok:bx70_142.valid:=by decide +kernel
def bx70_143:Interval:=⟨5,14151212,14161841,0,0,61020055999999048,-3890028570000000952,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,405424⟩
theorem bx70_143_ok:bx70_143.valid:=by decide +kernel
def bx70_144:Interval:=⟨5,14151212,14161841,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,31961411,405425,43739837⟩],405425,422391⟩
theorem bx70_144_ok:bx70_144.valid:=by decide +kernel
def bx70_145:Interval:=⟨5,14151212,14161841,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,31995345,422392,43739837⟩],422392,457767⟩
theorem bx70_145_ok:bx70_145.valid:=by decide +kernel
def bx70_146:Interval:=⟨5,14151212,14161841,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32066097,457768,43739837⟩],457768,530369⟩
theorem bx70_146_ok:bx70_146.valid:=by decide +kernel
def bx70_147:Interval:=⟨5,14161842,14175095,0,0,61020055999999048,-3890028570000000952,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,413396⟩
theorem bx70_147_ok:bx70_147.valid:=by decide +kernel
def bx70_148:Interval:=⟨5,14161842,14175095,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,31950847,413397,43739837⟩],413397,430957⟩
theorem bx70_148_ok:bx70_148.valid:=by decide +kernel
def bx70_149:Interval:=⟨5,14161842,14175095,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,31985969,430958,43739837⟩],430958,467945⟩
theorem bx70_149_ok:bx70_149.valid:=by decide +kernel
def bx70_150:Interval:=⟨5,14161842,14175095,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32059945,467946,43739837⟩],467946,543623⟩
theorem bx70_150_ok:bx70_150.valid:=by decide +kernel
def bx70_151:Interval:=⟨5,14175096,14191605,0,0,61020055999999544,-3890028570000000456,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,423337⟩
theorem bx70_151_ok:bx70_151.valid:=by decide +kernel
def bx70_152:Interval:=⟨5,14175096,14191605,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,31937709,423338,43739837⟩],423338,441671⟩
theorem bx70_152_ok:bx70_152.valid:=by decide +kernel
def bx70_153:Interval:=⟨5,14175096,14191605,0,0,27244791121348920,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,31974377,441672,43739837⟩],441672,480288⟩
theorem bx70_153_ok:bx70_153.valid:=by decide +kernel
def bx70_154:Interval:=⟨5,14175096,14191605,0,0,27244791121348920,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32051611,480289,43739837⟩],480289,560133⟩
theorem bx70_154_ok:bx70_154.valid:=by decide +kernel
def bx70_155:Interval:=⟨5,14191606,14212140,0,0,61020055999994624,-3890028570000005376,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,435719⟩
theorem bx70_155_ok:bx70_155.valid:=by decide +kernel
def bx70_156:Interval:=⟨5,14191606,14212140,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,31921403,435720,43739837⟩],435720,455081⟩
theorem bx70_156_ok:bx70_156.valid:=by decide +kernel
def bx70_157:Interval:=⟨5,14191606,14212140,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,31960127,455082,43739837⟩],455082,495863⟩
theorem bx70_157_ok:bx70_157.valid:=by decide +kernel
def bx70_158:Interval:=⟨5,14191606,14212140,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32041691,495864,43739837⟩],495864,580668⟩
theorem bx70_158_ok:bx70_158.valid:=by decide +kernel
def bx70_159:Interval:=⟨5,14212141,14237655,0,0,61020055999996728,-3890028570000003272,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,451120⟩
theorem bx70_159_ok:bx70_159.valid:=by decide +kernel
def bx70_160:Interval:=⟨5,14212141,14237655,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,31901175,451121,43739837⟩],451121,471815⟩
theorem bx70_160_ok:bx70_160.valid:=by decide +kernel
def bx70_161:Interval:=⟨5,14212141,14237655,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,31942565,471816,43739837⟩],471816,515405⟩
theorem bx70_161_ok:bx70_161.valid:=by decide +kernel
def bx70_162:Interval:=⟨5,14212141,14237655,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,32029745,515406,43739837⟩],515406,606183⟩
theorem bx70_162_ok:bx70_162.valid:=by decide +kernel
def bx70_163:Interval:=⟨5,14237656,14269374,0,0,61020055999996088,-3890028570000003912,[⟨9,3,0,15255014,26591399,0,1000000000⟩],0,470257⟩
theorem bx70_163_ok:bx70_163.valid:=by decide +kernel
def bx70_164:Interval:=⟨5,14237656,14269374,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,31876011,470258,43739837⟩],470258,492578⟩
theorem bx70_164_ok:bx70_164.valid:=by decide +kernel
def bx70_165:Interval:=⟨5,14237656,14269374,0,0,27244791121349808,-3954248916308037172,[⟨9,3,0,15255014,26591399,0,956260163⟩,⟨18,4,2,12261472,31920653,492579,43739837⟩],492579,539593⟩
theorem bx70_165_ok:bx70_165.valid:=by decide +kernel
def bx70_166:Interval:=⟨5,14237656,14269374,0,0,26080545881068228,-3941250913710150372,[⟨9,3,0,15255014,26591399,0,952298150⟩,⟨17,5,2,11989929,29060083,539594,47701850⟩],539594,637902⟩
theorem bx70_166_ok:bx70_166.valid:=by decide +kernel
def bx70_167:Interval:=⟨5,14269375,14308975,0,0,60452419999999544,-3853841775000000456,[⟨9,3,0,15113105,26591399,0,1000000000⟩],0,494040⟩
theorem bx70_167_ok:bx70_167.valid:=by decide +kernel
def bx70_168:Interval:=⟨5,14269375,14308975,0,0,27002334739119948,-3919059331241001536,[⟨9,3,0,15113105,26591399,0,956649412⟩,⟨18,4,2,12261472,31844375,494041,43350588⟩],494041,518003⟩
theorem bx70_168_ok:bx70_168.valid:=by decide +kernel
def bx70_169:Interval:=⟨5,14269375,14308975,0,0,27002334739120392,-3919059331241001092,[⟨9,3,0,15113105,26591399,0,956649412⟩,⟨18,4,2,12261472,31892301,518004,43350588⟩],518004,568476⟩
theorem bx70_169_ok:bx70_169.valid:=by decide +kernel
def bx70_170:Interval:=⟨5,14269375,14308975,0,0,25849403434779372,-3906321032664260154,[⟨9,3,0,15113105,26591399,0,952720914⟩,⟨17,5,2,11989929,29038647,568477,47279086⟩],568477,677503⟩
theorem bx70_170_ok:bx70_170.valid:=by decide +kernel
def bx70_171:Interval:=⟨5,14308976,14358464,0,0,60452420000004448,-3853841775000000000,[⟨9,3,0,15113105,26591399,0,1000000000⟩],0,523741⟩
theorem bx70_171_ok:bx70_171.valid:=by decide +kernel
def bx70_172:Interval:=⟨5,14308976,14358464,0,0,25970034142428488,-3869167586745564580,[⟨9,3,0,15113105,26591399,0,956455937⟩,⟨16,4,2,14066230,25895599,523742,43544063⟩],523742,549687⟩
theorem bx70_172_ok:bx70_172.valid:=by decide +kernel
def bx70_173:Interval:=⟨5,14308976,14358464,0,0,27002334739119948,-3919059331241001536,[⟨9,3,0,15113105,26591399,0,956649412⟩,⟨18,4,2,12261472,31856691,549688,43350588⟩],549688,604331⟩
theorem bx70_173_ok:bx70_173.valid:=by decide +kernel
def bx70_174:Interval:=⟨5,14308976,14358464,0,0,25849403434778928,-3906321032664260154,[⟨9,3,0,15113105,26591399,0,952720914⟩,⟨17,5,2,11989929,29011379,604332,47279086⟩],604332,726992⟩
theorem bx70_174_ok:bx70_174.valid:=by decide +kernel
def bx70_175:Interval:=⟨5,14358465,14420908,0,0,60452419999979832,-3853841775000020168,[⟨9,3,0,15113105,26591399,0,1000000000⟩],0,560857⟩
theorem bx70_175_ok:bx70_175.valid:=by decide +kernel
def bx70_176:Interval:=⟨5,14358465,14420908,0,0,25970034142428488,-3869167586745564580,[⟨9,3,0,15113105,26591399,0,956455937⟩,⟨16,4,2,14066230,25844943,560858,43544063⟩],560858,589729⟩
theorem bx70_176_ok:bx70_176.valid:=by decide +kernel
def bx70_177:Interval:=⟨5,14358465,14420908,0,0,25960246771606244,-3867709407065703012,[⟨9,3,0,15113105,26591399,0,956095476⟩,⟨16,4,2,13945487,25902687,589730,43904524⟩],589730,650096⟩
theorem bx70_177_ok:bx70_177.valid:=by decide +kernel
def bx70_178:Interval:=⟨5,14358465,14420908,0,0,25849403434779372,-3906321032664260154,[⟨9,3,0,15113105,26591399,0,952720914⟩,⟨17,5,2,11989929,28978021,650097,47279086⟩],650097,789436⟩
theorem bx70_178_ok:bx70_178.valid:=by decide +kernel
def bx70_179:Interval:=⟨5,14420909,14479865,0,0,60452420000002048,-3853841775000000000,[⟨9,3,0,15113105,26591399,0,1000000000⟩],0,607690⟩
theorem bx70_179_ok:bx70_179.valid:=by decide +kernel
def bx70_180:Interval:=⟨5,14420909,14479865,0,0,25960246771606244,-3867709407065703012,[⟨9,3,0,15113105,26591399,0,956095476⟩,⟨16,4,2,13945487,25820695,607691,43904524⟩],607691,680329⟩
theorem bx70_180_ok:bx70_180.valid:=by decide +kernel
def bx70_181:Interval:=⟨5,14420909,14479865,0,0,25849403434779372,-3906321032664260154,[⟨9,3,0,15113105,26591399,0,952720914⟩,⟨17,5,2,11989929,28920573,680330,47279086⟩],680330,848393⟩
theorem bx70_181_ok:bx70_181.valid:=by decide +kernel
def bx70_182:Interval:=⟨5,14479866,14553627,0,0,69727764999986552,-4378903642000040344,[⟨10,3,0,13945553,29545999,0,1000000000⟩],0,654754⟩
theorem bx70_182_ok:bx70_182.valid:=by decide +kernel
def bx70_183:Interval:=⟨5,14479866,14553627,0,0,26518065122507208,-3893489305198065000,[⟨9,3,0,15113105,26591399,0,956391996⟩,⟨17,4,2,13049375,28721899,654755,43608004⟩],654755,734098⟩
theorem bx70_183_ok:bx70_183.valid:=by decide +kernel
def bx70_184:Interval:=⟨5,14479866,14553627,0,0,24602389730390416,-3876976586615591278,[⟨9,3,0,15113105,26591399,0,952908014⟩,⟨16,5,2,12742259,25925987,734099,47091986⟩],734099,922155⟩
theorem bx70_184_ok:bx70_184.valid:=by decide +kernel
def bx70_185:Interval:=⟨5,14553628,14636071,0,0,69727764999999000,-4378903642000003000,[⟨10,3,0,13945553,29545999,0,1000000000⟩],0,713763⟩
theorem bx70_185_ok:bx70_185.valid:=by decide +kernel
def bx70_186:Interval:=⟨5,14553628,14636071,0,0,29749549327245716,-4377150357846589806,[⟨10,3,0,13945553,29545999,0,948117434⟩,⟨16,5,2,12742259,25720429,713764,51882566⟩],713764,830933⟩
theorem bx70_186_ok:bx70_186.valid:=by decide +kernel
def bx70_187:Interval:=⟨5,14553628,14636071,0,0,25840386847396424,-3904958461054354706,[⟨9,3,0,15113105,26591399,0,952388593⟩,⟨17,5,2,11902088,28909369,830934,47611407⟩],830934,1004599⟩
theorem bx70_187_ok:bx70_187.valid:=by decide +kernel
def bx70_188:Interval:=⟨5,14636072,14722212,86639,3595,69727765000010392,-4378903642000025524,[⟨10,3,0,13945553,29545999,0,1000000000⟩],0,779719⟩
theorem bx70_188_ok:bx70_188.valid:=by decide +kernel
def bx70_189:Interval:=⟨5,14636072,14722212,0,0,29749549327245716,-4377150357846589806,[⟨10,3,0,13945553,29545999,0,948117434⟩,⟨16,5,2,12742259,25680059,779720,51882566⟩],779720,956911⟩
theorem bx70_189_ok:bx70_189.valid:=by decide +kernel
def bx70_190:Interval:=⟨5,14636072,14722212,0,0,58235159576231152,-4158066393948313848,[⟨9,4,0,13595385,26591399,0,887435925⟩,⟨17,5,2,11815525,28989043,956912,112564075⟩],956912,1090740⟩
theorem bx70_190_ok:bx70_190.valid:=by decide +kernel
def bx70_191:Interval:=⟨5,14722213,14783804,0,0,69727764999974336,-4378903642000076992,[⟨10,3,0,13945553,29545999,0,1000000000⟩],0,848631⟩
theorem bx70_191_ok:bx70_191.valid:=by decide +kernel
def bx70_192:Interval:=⟨5,14722213,14783804,0,0,18263394982901192,-3340114037290715264,[⟨8,3,0,16328245,23636799,0,958727564⟩,⟨16,5,2,12643094,25694699,848632,41272436⟩],848632,1152332⟩
theorem bx70_192_ok:bx70_192.valid:=by decide +kernel
def bx70_193:Interval:=⟨5,14783805,14860630,311728,4307,69134330000096416,-4341635924000238509,[⟨10,3,0,13826866,29545999,0,1000000000⟩],0,897899⟩
theorem bx70_193_ok:bx70_193.valid:=by decide +kernel
def bx70_194:Interval:=⟨5,14783805,14860630,0,0,18089096288162132,-3308237295948357440,[⟨8,3,0,16165773,23636799,0,959121452⟩,⟨16,5,2,12643094,25639583,897900,40878548⟩],897900,1229158⟩
theorem bx70_194_ok:bx70_194.valid:=by decide +kernel
def bx70_195:Interval:=⟨5,14860631,14956396,0,0,69134330000001448,-4341635924000000000,[⟨10,3,0,13826866,29545999,0,1000000000⟩],0,959359⟩
theorem bx70_195_ok:bx70_195.valid:=by decide +kernel
def bx70_196:Interval:=⟨5,14860631,14956396,0,0,18089096288162132,-3308237295948357440,[⟨8,3,0,16165773,23636799,0,959121452⟩,⟨16,5,2,12643094,25570971,959360,40878548⟩],959360,1324924⟩
theorem bx70_196_ok:bx70_196.valid:=by decide +kernel
def bx70_197:Interval:=⟨5,14956397,15082453,0,0,69134330000002544,-4341635924000000000,[⟨10,3,0,13826866,29545999,0,1000000000⟩],0,1026928⟩
theorem bx70_197_ok:bx70_197.valid:=by decide +kernel
def bx70_198:Interval:=⟨5,14956397,15082453,99206293282138448,4724109203911349,0,-3315338008475195123,[⟨8,3,0,16165773,23636799,0,961249747⟩,⟨12,5,1,13710050,22041168,0,17251165⟩,⟨16,5,2,12643094,25453995,1026929,21499088⟩],1026929,1450981⟩
theorem bx70_198_ok:bx70_198.valid:=by decide +kernel
def bx70_199:Interval:=⟨5,15082454,15250261,60063,3525,68550910000013000,-4304997148000000138,[⟨10,3,0,13710182,29545999,0,1000000000⟩],0,1115163⟩
theorem bx70_199_ok:bx70_199.valid:=by decide +kernel
def bx70_200:Interval:=⟨5,15082454,15250261,98235947304008080,4677902252571817,0,-3282910378797809641,[⟨8,3,0,16006502,23636799,0,961318933⟩,⟨12,5,1,13595319,21873360,0,17226589⟩,⟨16,5,2,12545462,25294849,1115164,21454478⟩],1115164,1618789⟩
theorem bx70_200_ok:bx70_200.valid:=by decide +kernel
def bx70_201:Interval:=⟨5,15250262,15488132,0,0,48019505999999880,-3233313404000000120,[⟨8,3,0,16006502,23636799,0,1000000000⟩],0,1255365⟩
theorem bx70_201_ok:bx70_201.valid:=by decide +kernel
def bx70_202:Interval:=⟨5,15250262,15488132,98235947304008080,4677902252571817,0,-3282910378797809641,[⟨8,3,0,16006502,23636799,0,961318933⟩,⟨12,5,1,13595319,21635489,0,17226589⟩,⟨16,5,2,12545462,25099511,1255366,21454478⟩],1255366,1856660⟩
theorem bx70_202_ok:bx70_202.valid:=by decide +kernel
def bx70_203:Interval:=⟨5,15488133,15793129,0,0,47551016999993856,-3201768478000006144,[⟨8,3,0,15850339,23636799,0,1000000000⟩],0,1413940⟩
theorem bx70_203_ok:bx70_203.valid:=by decide +kernel
def bx70_204:Interval:=⟨5,15488133,15793129,181728992742158080,8653761559150357,0,-3078486766616287176,[⟨7,4,0,15254948,20682199,0,520650315⟩,⟨8,3,0,15850339,23636799,0,441260976⟩,⟨16,5,2,12449325,24806667,1413941,38088709⟩],1413941,2161657⟩
theorem bx70_204_ok:bx70_204.valid:=by decide +kernel
def bx70_205:Interval:=⟨5,15793130,16178356,0,0,57765607999999096,-3682557510000000904,[⟨9,3,0,14441402,26591399,0,1000000000⟩],0,1636831⟩
theorem bx70_205_ok:bx70_205.valid:=by decide +kernel
def bx70_206:Interval:=⟨5,15793130,16178356,180021358987942272,8572445666092552,0,-3049559473311626828,[⟨7,4,0,15113039,20682199,0,520600859⟩,⟨8,3,0,15697194,23636799,0,441379204⟩,⟨16,5,2,12354651,24481995,1636832,38019937⟩],1636832,2546884⟩
theorem bx70_206_ok:bx70_206.valid:=by decide +kernel
def bx70_207:Interval:=⟨5,16178357,16703055,75149360999991520,3578540999999227,42942491999993824,-3664425984000018528,[⟨9,3,0,14314164,26591399,0,1000000000⟩],0,1920068⟩
theorem bx70_207_ok:bx70_207.valid:=by decide +kernel
def bx70_208:Interval:=⟨5,16178357,16703055,23730574743231256,1130027368725262,0,-3696803821480527866,[⟨9,3,0,14314164,26591399,0,947336388⟩,⟨16,5,2,12261406,23999071,1920069,52663612⟩],1920069,3071583⟩
theorem bx70_208_ok:bx70_208.valid:=by decide +kernel
def bx70_209:Interval:=⟨5,16703056,17394741,0,0,67412789999999544,-3262779036000000912,[⟨8,4,0,13482558,23636799,0,1000000000⟩],0,2294444⟩
theorem bx70_209_ok:bx70_209.valid:=by decide +kernel
def bx70_210:Interval:=⟨5,16703056,17394741,0,0,0,-3330191826269651160,[⟨8,4,0,13482558,23636799,0,916666667⟩,⟨16,4,2,13482558,23364451,2294445,83333333⟩],2294445,3763269⟩
theorem bx70_210_ok:bx70_210.valid:=by decide +kernel
def bx70_211:Interval:=⟨5,17394742,20693413,0,0,0,-1938422693000000000,[⟨6,4,0,13945487,17727599,0,1000000000⟩],0,7061941⟩
theorem bx70_211_ok:bx70_211.valid:=by decide +kernel
def bx70_212:Interval:=⟨6,15728622,15863164,305989383000015296,14570923000000738,43712768999999048,-3773869057000002750,[⟨9,3,0,14570923,26591399,0,1000000000⟩],0,134542⟩
theorem bx70_212_ok:bx70_212.valid:=by decide +kernel
def bx70_213:Interval:=⟨6,15863165,15945151,90948017728674016,4330857987079743,0,-3731794982269773124,[⟨9,3,0,14570923,26591399,0,947910127⟩,⟨12,5,1,13482492,21178470,0,52089873⟩],0,216529⟩
theorem bx70_213_ok:bx70_213.valid:=by decide +kernel
def bx70_214:Interval:=⟨6,15945152,16038668,100102793697598208,4766799699885478,0,-3764128039141128200,[⟨9,3,0,14570923,26591399,0,947591439⟩,⟨13,5,1,12545462,24039553,0,52408561⟩],0,310046⟩
theorem bx70_214_ok:bx70_214.valid:=by decide +kernel
def bx70_215:Interval:=⟨6,16038669,16146066,99259220408854064,4726629543278754,0,-3732407467156451398,[⟨9,3,0,14441402,26591399,0,948033089⟩,⟨13,5,1,12545462,23932155,0,51966911⟩],0,417444⟩
theorem bx70_215_ok:bx70_215.valid:=by decide +kernel
def bx70_216:Interval:=⟨6,16146067,16262694,99259220408796464,4726629543276059,0,-3732407467156439613,[⟨9,3,0,14441402,26591399,0,948033089⟩,⟨13,5,1,12545462,23815527,0,51966911⟩],0,534072⟩
theorem bx70_216_ok:bx70_216.valid:=by decide +kernel
def bx70_217:Interval:=⟨6,16262695,16392078,246462831615930560,11736325315044192,0,-2872136431302428484,[⟨7,4,0,14973746,20682199,0,963492541⟩,⟨13,5,1,12545462,23686143,0,36507459⟩],0,663456⟩
theorem bx70_217_ok:bx70_217.valid:=by decide +kernel
def bx70_218:Interval:=⟨6,16392079,16545722,244225192244074464,11629771059240756,0,-2846060265857751768,[⟨7,4,0,14836997,20682199,0,963544632⟩,⟨13,5,1,12449325,23532499,0,36455368⟩],0,817100⟩
theorem bx70_218_ok:bx70_218.valid:=by decide +kernel
def bx70_219:Interval:=⟨6,16545723,16717371,244225192244730368,11629771059273824,0,-2846060265857751768,[⟨7,4,0,14836997,20682199,0,963544632⟩,⟨13,5,1,12449325,23360850,0,36455368⟩],0,988749⟩
theorem bx70_219_ok:bx70_219.valid:=by decide +kernel
def bx70_220:Interval:=⟨6,16717372,16893044,242094839500747168,11528325690511738,0,-2821234357291923489,[⟨7,4,0,14702723,20682199,0,963862629⟩,⟨13,5,1,12449325,23185177,0,36137371⟩],0,1164422⟩
theorem bx70_220_ok:bx70_220.valid:=by decide +kernel
def bx70_221:Interval:=⟨6,16893045,17071462,239935453660268192,11425497793353028,0,-2796070114414391594,[⟨7,4,0,14570857,20682199,0,963910507⟩,⟨13,5,1,12354651,23006759,0,36089493⟩],0,1342840⟩
theorem bx70_221_ok:bx70_221.valid:=by decide +kernel
def bx70_222:Interval:=⟨6,17071463,17433875,0,0,0,-2772105015887858820,[⟨7,4,0,14441336,20682199,0,964219830⟩,⟨13,5,1,12354651,22644346,0,35780170⟩],0,1705253⟩
theorem bx70_222_ok:bx70_222.valid:=by decide +kernel
def bx70_223:Interval:=⟨6,17433876,20693413,0,0,0,-1938422693000000000,[⟨6,4,0,13945487,17727599,0,1000000000⟩],0,4964791⟩
theorem bx70_223_ok:bx70_223.valid:=by decide +kernel
def bx70_224:Interval:=⟨7,17825772,20693413,350536,0,0,-1938422693000350536,[⟨6,4,0,13945487,17727599,0,1000000000⟩],0,2867641⟩
theorem bx70_224_ok:bx70_224.valid:=by decide +kernel
def bx70_225:Interval:=⟨8,19922922,20693413,0,0,0,-3166360157374486772,[⟨8,5,0,10794886,23636799,0,959952649⟩,⟨14,5,1,11089636,22339408,0,40047351⟩],0,770491⟩
theorem bx70_225_ok:bx70_225.valid:=by decide +kernel
theorem interval_cover (b W E:ℕ) (hb:b≤8)
  (hlo:(3+2*b)*wY-3≤W) (hhi:W≤20693413)
  (hE:E≤W-3*(wY-1)-2*b*wY):
  ∃ c:Interval,c.valid∧c.b=b∧c.lower≤W∧W≤c.upper∧c.lowE≤E∧E≤c.highE:=by
 norm_num[wY] at hlo hE
 interval_cases b
 ·by_cases cutW9926393:W≤9926393
  ·by_cases cutW6076047:W≤6076047
   ·exact ⟨bx70_0,bx70_0_ok,rfl,by change 3145722≤W; omega,by change W≤6076047; omega,by change 0≤E; omega,by change E≤2930325; omega⟩
   ·by_cases cutW8182219:W≤8182219
    ·exact ⟨bx70_1,bx70_1_ok,rfl,by change 6076048≤W; omega,by change W≤8182219; omega,by change 0≤E; omega,by change E≤5036497; omega⟩
    ·exact ⟨bx70_2,bx70_2_ok,rfl,by change 8182220≤W; omega,by change W≤9926393; omega,by change 0≤E; omega,by change E≤6780671; omega⟩
  ·by_cases cutW12460896:W≤12460896
   ·exact ⟨bx70_3,bx70_3_ok,rfl,by change 9926394≤W; omega,by change W≤12460896; omega,by change 0≤E; omega,by change E≤9315174; omega⟩
   ·by_cases cutW16163646:W≤16163646
    ·exact ⟨bx70_4,bx70_4_ok,rfl,by change 12460897≤W; omega,by change W≤16163646; omega,by change 0≤E; omega,by change E≤13017924; omega⟩
    ·exact ⟨bx70_5,bx70_5_ok,rfl,by change 16163647≤W; omega,by change W≤20693413; omega,by change 0≤E; omega,by change E≤17547691; omega⟩
 ·by_cases cutW10438289:W≤10438289
  ·by_cases cutW7551398:W≤7551398
   ·exact ⟨bx70_6,bx70_6_ok,rfl,by change 5242872≤W; omega,by change W≤7551398; omega,by change 0≤E; omega,by change E≤2308526; omega⟩
   ·by_cases cutW9219669:W≤9219669
    ·exact ⟨bx70_7,bx70_7_ok,rfl,by change 7551399≤W; omega,by change W≤9219669; omega,by change 0≤E; omega,by change E≤3976797; omega⟩
    ·exact ⟨bx70_8,bx70_8_ok,rfl,by change 9219670≤W; omega,by change W≤10438289; omega,by change 0≤E; omega,by change E≤5195417; omega⟩
  ·by_cases cutW14163621:W≤14163621
   ·by_cases cutW11942524:W≤11942524
    ·exact ⟨bx70_9,bx70_9_ok,rfl,by change 10438290≤W; omega,by change W≤11942524; omega,by change 0≤E; omega,by change E≤6699652; omega⟩
    ·exact ⟨bx70_10,bx70_10_ok,rfl,by change 11942525≤W; omega,by change W≤14163621; omega,by change 0≤E; omega,by change E≤8920749; omega⟩
   ·by_cases cutW17408504:W≤17408504
    ·exact ⟨bx70_11,bx70_11_ok,rfl,by change 14163622≤W; omega,by change W≤17408504; omega,by change 0≤E; omega,by change E≤12165632; omega⟩
    ·exact ⟨bx70_12,bx70_12_ok,rfl,by change 17408505≤W; omega,by change W≤20693413; omega,by change 0≤E; omega,by change E≤15450541; omega⟩
 ·by_cases cutW11929667:W≤11929667
  ·by_cases cutW10325462:W≤10325462
   ·by_cases cutW9061356:W≤9061356
    ·exact ⟨bx70_13,bx70_13_ok,rfl,by change 7340022≤W; omega,by change W≤9061356; omega,by change 0≤E; omega,by change E≤1721334; omega⟩
    ·exact ⟨bx70_14,bx70_14_ok,rfl,by change 9061357≤W; omega,by change W≤10325462; omega,by change 0≤E; omega,by change E≤2985440; omega⟩
   ·by_cases cutW11234038:W≤11234038
    ·exact ⟨bx70_15,bx70_15_ok,rfl,by change 10325463≤W; omega,by change W≤11234038; omega,by change 0≤E; omega,by change E≤3894016; omega⟩
    ·exact ⟨bx70_16,bx70_16_ok,rfl,by change 11234039≤W; omega,by change W≤11929667; omega,by change 0≤E; omega,by change E≤4589645; omega⟩
  ·by_cases cutW14342713:W≤14342713
   ·by_cases cutW12913329:W≤12913329
    ·exact ⟨bx70_17,bx70_17_ok,rfl,by change 11929668≤W; omega,by change W≤12913329; omega,by change 0≤E; omega,by change E≤5573307; omega⟩
    ·exact ⟨bx70_18,bx70_18_ok,rfl,by change 12913330≤W; omega,by change W≤14342713; omega,by change 0≤E; omega,by change E≤7002691; omega⟩
   ·by_cases cutW16442121:W≤16442121
    ·exact ⟨bx70_19,bx70_19_ok,rfl,by change 14342714≤W; omega,by change W≤16442121; omega,by change 0≤E; omega,by change E≤9102099; omega⟩
    ·by_cases cutW19509225:W≤19509225
     ·exact ⟨bx70_20,bx70_20_ok,rfl,by change 16442122≤W; omega,by change W≤19509225; omega,by change 0≤E; omega,by change E≤12169203; omega⟩
     ·exact ⟨bx70_21,bx70_21_ok,rfl,by change 19509226≤W; omega,by change W≤20693413; omega,by change 0≤E; omega,by change E≤13353391; omega⟩
 ·by_cases cutW13257320:W≤13257320
  ·by_cases cutW12017751:W≤12017751
   ·by_cases cutW10591375:W≤10591375
    ·exact ⟨bx70_22,bx70_22_ok,rfl,by change 9437172≤W; omega,by change W≤10591375; omega,by change 0≤E; omega,by change E≤1154203; omega⟩
    ·by_cases cutW11411942:W≤11411942
     ·exact ⟨bx70_23,bx70_23_ok,rfl,by change 10591376≤W; omega,by change W≤11411942; omega,by change 0≤E; omega,by change E≤1974770; omega⟩
     ·exact ⟨bx70_24,bx70_24_ok,rfl,by change 11411943≤W; omega,by change W≤12017751; omega,by change 0≤E; omega,by change E≤2580579; omega⟩
   ·by_cases cutW12474474:W≤12474474
    ·exact ⟨bx70_25,bx70_25_ok,rfl,by change 12017752≤W; omega,by change W≤12474474; omega,by change 0≤E; omega,by change E≤3037302; omega⟩
    ·by_cases cutW12870538:W≤12870538
     ·exact ⟨bx70_26,bx70_26_ok,rfl,by change 12474475≤W; omega,by change W≤12870538; omega,by change 0≤E; omega,by change E≤3433366; omega⟩
     ·exact ⟨bx70_27,bx70_27_ok,rfl,by change 12870539≤W; omega,by change W≤13257320; omega,by change 0≤E; omega,by change E≤3820148; omega⟩
  ·by_cases cutW15521996:W≤15521996
   ·by_cases cutW13807276:W≤13807276
    ·exact ⟨bx70_28,bx70_28_ok,rfl,by change 13257321≤W; omega,by change W≤13807276; omega,by change 0≤E; omega,by change E≤4370104; omega⟩
    ·by_cases cutW14546280:W≤14546280
     ·exact ⟨bx70_29,bx70_29_ok,rfl,by change 13807277≤W; omega,by change W≤14546280; omega,by change 0≤E; omega,by change E≤5109108; omega⟩
     ·exact ⟨bx70_30,bx70_30_ok,rfl,by change 14546281≤W; omega,by change W≤15521996; omega,by change 0≤E; omega,by change E≤6084824; omega⟩
   ·by_cases cutW16977948:W≤16977948
    ·exact ⟨bx70_31,bx70_31_ok,rfl,by change 15521997≤W; omega,by change W≤16977948; omega,by change 0≤E; omega,by change E≤7540776; omega⟩
    ·by_cases cutW19434868:W≤19434868
     ·exact ⟨bx70_32,bx70_32_ok,rfl,by change 16977949≤W; omega,by change W≤19434868; omega,by change 0≤E; omega,by change E≤9997696; omega⟩
     ·exact ⟨bx70_33,bx70_33_ok,rfl,by change 19434869≤W; omega,by change W≤20693413; omega,by change 0≤E; omega,by change E≤11256241; omega⟩
 ·by_cases cutW13799652:W≤13799652
  ·by_cases cutW13275777:W≤13275777
   ·by_cases cutW12538335:W≤12538335
    ·by_cases cutW12106765:W≤12106765
     ·exact ⟨bx70_34,bx70_34_ok,rfl,by change 11534322≤W; omega,by change W≤12106765; omega,by change 0≤E; omega,by change E≤572443; omega⟩
     ·exact ⟨bx70_35,bx70_35_ok,rfl,by change 12106766≤W; omega,by change W≤12538335; omega,by change 0≤E; omega,by change E≤1004013; omega⟩
    ·by_cases cutW12862013:W≤12862013
     ·exact ⟨bx70_36,bx70_36_ok,rfl,by change 12538336≤W; omega,by change W≤12862013; omega,by change 0≤E; omega,by change E≤1327691; omega⟩
     ·by_cases cutW13098449:W≤13098449
      ·exact ⟨bx70_37,bx70_37_ok,rfl,by change 12862014≤W; omega,by change W≤13098449; omega,by change 0≤E; omega,by change E≤1564127; omega⟩
      ·exact ⟨bx70_38,bx70_38_ok,rfl,by change 13098450≤W; omega,by change W≤13275777; omega,by change 0≤E; omega,by change E≤1741455; omega⟩
   ·by_cases cutW13530796:W≤13530796
    ·by_cases cutW13417086:W≤13417086
     ·exact ⟨bx70_39,bx70_39_ok,rfl,by change 13275778≤W; omega,by change W≤13417086; omega,by change 0≤E; omega,by change E≤1882764; omega⟩
     ·exact ⟨bx70_40,bx70_40_ok,rfl,by change 13417087≤W; omega,by change W≤13530796; omega,by change 0≤E; omega,by change E≤1996474; omega⟩
    ·by_cases cutW13630293:W≤13630293
     ·exact ⟨bx70_41,bx70_41_ok,rfl,by change 13530797≤W; omega,by change W≤13630293; omega,by change 0≤E; omega,by change E≤2095971; omega⟩
     ·by_cases cutW13717353:W≤13717353
      ·exact ⟨bx70_42,bx70_42_ok,rfl,by change 13630294≤W; omega,by change W≤13717353; omega,by change 0≤E; omega,by change E≤2183031; omega⟩
      ·exact ⟨bx70_43,bx70_43_ok,rfl,by change 13717354≤W; omega,by change W≤13799652; omega,by change 0≤E; omega,by change E≤2265330; omega⟩
  ·by_cases cutW14541415:W≤14541415
   ·by_cases cutW14011462:W≤14011462
    ·by_cases cutW13895453:W≤13895453
     ·exact ⟨bx70_44,bx70_44_ok,rfl,by change 13799653≤W; omega,by change W≤13895453; omega,by change 0≤E; omega,by change E≤2361131; omega⟩
     ·exact ⟨bx70_45,bx70_45_ok,rfl,by change 13895454≤W; omega,by change W≤14011462; omega,by change 0≤E; omega,by change E≤2477140; omega⟩
    ·by_cases cutW14161911:W≤14161911
     ·exact ⟨bx70_46,bx70_46_ok,rfl,by change 14011463≤W; omega,by change W≤14161911; omega,by change 0≤E; omega,by change E≤2627589; omega⟩
     ·by_cases cutW14331167:W≤14331167
      ·exact ⟨bx70_47,bx70_47_ok,rfl,by change 14161912≤W; omega,by change W≤14331167; omega,by change 0≤E; omega,by change E≤2796845; omega⟩
      ·exact ⟨bx70_48,bx70_48_ok,rfl,by change 14331168≤W; omega,by change W≤14541415; omega,by change 0≤E; omega,by change E≤3007093; omega⟩
   ·by_cases cutW15585442:W≤15585442
    ·by_cases cutW14792727:W≤14792727
     ·exact ⟨bx70_49,bx70_49_ok,rfl,by change 14541416≤W; omega,by change W≤14792727; omega,by change 0≤E; omega,by change E≤3258405; omega⟩
     ·by_cases cutW15106868:W≤15106868
      ·exact ⟨bx70_50,bx70_50_ok,rfl,by change 14792728≤W; omega,by change W≤15106868; omega,by change 0≤E; omega,by change E≤3572546; omega⟩
      ·exact ⟨bx70_51,bx70_51_ok,rfl,by change 15106869≤W; omega,by change W≤15585442; omega,by change 0≤E; omega,by change E≤4051120; omega⟩
    ·by_cases cutW16340691:W≤16340691
     ·exact ⟨bx70_52,bx70_52_ok,rfl,by change 15585443≤W; omega,by change W≤16340691; omega,by change 0≤E; omega,by change E≤4806369; omega⟩
     ·by_cases cutW17396859:W≤17396859
      ·exact ⟨bx70_53,bx70_53_ok,rfl,by change 16340692≤W; omega,by change W≤17396859; omega,by change 0≤E; omega,by change E≤5862537; omega⟩
      ·exact ⟨bx70_54,bx70_54_ok,rfl,by change 17396860≤W; omega,by change W≤20693413; omega,by change 0≤E; omega,by change E≤9159091; omega⟩
 ·by_cases cutW14130554:W≤14130554
  ·by_cases cutW14049737:W≤14049737
   ·by_cases cutW13995685:W≤13995685
    ·by_cases cutW13946376:W≤13946376
     ·by_cases cutW13803450:W≤13803450
      ·exact ⟨bx70_55,bx70_55_ok,rfl,by change 13631472≤W; omega,by change W≤13803450; omega,by change 0≤E; omega,by change E≤171978; omega⟩
      ·by_cases cutW13896386:W≤13896386
       ·exact ⟨bx70_56,bx70_56_ok,rfl,by change 13803451≤W; omega,by change W≤13896386; omega,by change 0≤E; omega,by change E≤264914; omega⟩
       ·exact ⟨bx70_57,bx70_57_ok,rfl,by change 13896387≤W; omega,by change W≤13946376; omega,by change 0≤E; omega,by change E≤314904; omega⟩
     ·by_cases cutW13973349:W≤13973349
      ·exact ⟨bx70_58,bx70_58_ok,rfl,by change 13946377≤W; omega,by change W≤13973349; omega,by change 0≤E; omega,by change E≤341877; omega⟩
      ·by_cases cutW13987858:W≤13987858
       ·exact ⟨bx70_59,bx70_59_ok,rfl,by change 13973350≤W; omega,by change W≤13987858; omega,by change 0≤E; omega,by change E≤356386; omega⟩
       ·exact ⟨bx70_60,bx70_60_ok,rfl,by change 13987859≤W; omega,by change W≤13995685; omega,by change 0≤E; omega,by change E≤364213; omega⟩
    ·by_cases cutW14015006:W≤14015006
     ·by_cases cutW13999900:W≤13999900
      ·exact ⟨bx70_61,bx70_61_ok,rfl,by change 13995686≤W; omega,by change W≤13999900; omega,by change 0≤E; omega,by change E≤368428; omega⟩
      ·by_cases cutW14007815:W≤14007815
       ·by_cases cutE367175:E≤367175
        ·exact ⟨bx70_62,bx70_62_ok,rfl,by change 13999901≤W; omega,by change W≤14007815; omega,by change 0≤E; omega,by change E≤367175; omega⟩
        ·exact ⟨bx70_63,bx70_63_ok,rfl,by change 13999901≤W; omega,by change W≤14007815; omega,by change 367176≤E; omega,by change E≤376343; omega⟩
       ·by_cases cutE369607:E≤369607
        ·exact ⟨bx70_64,bx70_64_ok,rfl,by change 14007816≤W; omega,by change W≤14015006; omega,by change 0≤E; omega,by change E≤369607; omega⟩
        ·exact ⟨bx70_65,bx70_65_ok,rfl,by change 14007816≤W; omega,by change W≤14015006; omega,by change 369608≤E; omega,by change E≤383534; omega⟩
     ·by_cases cutW14032776:W≤14032776
      ·by_cases cutW14024381:W≤14024381
       ·by_cases cutE369226:E≤369226
        ·exact ⟨bx70_66,bx70_66_ok,rfl,by change 14015007≤W; omega,by change W≤14024381; omega,by change 0≤E; omega,by change E≤369226; omega⟩
        ·by_cases cutE377015:E≤377015
         ·exact ⟨bx70_67,bx70_67_ok,rfl,by change 14015007≤W; omega,by change W≤14024381; omega,by change 369227≤E; omega,by change E≤377015; omega⟩
         ·exact ⟨bx70_68,bx70_68_ok,rfl,by change 14015007≤W; omega,by change W≤14024381; omega,by change 377016≤E; omega,by change E≤392909; omega⟩
       ·by_cases cutE371011:E≤371011
        ·exact ⟨bx70_69,bx70_69_ok,rfl,by change 14024382≤W; omega,by change W≤14032776; omega,by change 0≤E; omega,by change E≤371011; omega⟩
        ·by_cases cutE380905:E≤380905
         ·exact ⟨bx70_70,bx70_70_ok,rfl,by change 14024382≤W; omega,by change W≤14032776; omega,by change 371012≤E; omega,by change E≤380905; omega⟩
         ·exact ⟨bx70_71,bx70_71_ok,rfl,by change 14024382≤W; omega,by change W≤14032776; omega,by change 380906≤E; omega,by change E≤401304; omega⟩
      ·by_cases cutW14040271:W≤14040271
       ·by_cases cutE372622:E≤372622
        ·exact ⟨bx70_72,bx70_72_ok,rfl,by change 14032777≤W; omega,by change W≤14040271; omega,by change 0≤E; omega,by change E≤372622; omega⟩
        ·by_cases cutE384457:E≤384457
         ·exact ⟨bx70_73,bx70_73_ok,rfl,by change 14032777≤W; omega,by change W≤14040271; omega,by change 372623≤E; omega,by change E≤384457; omega⟩
         ·exact ⟨bx70_74,bx70_74_ok,rfl,by change 14032777≤W; omega,by change W≤14040271; omega,by change 384458≤E; omega,by change E≤408799; omega⟩
       ·by_cases cutE378798:E≤378798
        ·by_cases cutE372328:E≤372328
         ·exact ⟨bx70_75,bx70_75_ok,rfl,by change 14040272≤W; omega,by change W≤14049737; omega,by change 0≤E; omega,by change E≤372328; omega⟩
         ·exact ⟨bx70_76,bx70_76_ok,rfl,by change 14040272≤W; omega,by change W≤14049737; omega,by change 372329≤E; omega,by change E≤378798; omega⟩
        ·by_cases cutE391689:E≤391689
         ·exact ⟨bx70_77,bx70_77_ok,rfl,by change 14040272≤W; omega,by change W≤14049737; omega,by change 378799≤E; omega,by change E≤391689; omega⟩
         ·exact ⟨bx70_78,bx70_78_ok,rfl,by change 14040272≤W; omega,by change W≤14049737; omega,by change 391690≤E; omega,by change E≤418265; omega⟩
   ·by_cases cutW14095247:W≤14095247
    ·by_cases cutW14074742:W≤14074742
     ·by_cases cutW14058607:W≤14058607
      ·by_cases cutE381402:E≤381402
       ·by_cases cutE373883:E≤373883
        ·exact ⟨bx70_79,bx70_79_ok,rfl,by change 14049738≤W; omega,by change W≤14058607; omega,by change 0≤E; omega,by change E≤373883; omega⟩
        ·exact ⟨bx70_80,bx70_80_ok,rfl,by change 14049738≤W; omega,by change W≤14058607; omega,by change 373884≤E; omega,by change E≤381402; omega⟩
       ·by_cases cutE396459:E≤396459
        ·exact ⟨bx70_81,bx70_81_ok,rfl,by change 14049738≤W; omega,by change W≤14058607; omega,by change 381403≤E; omega,by change E≤396459; omega⟩
        ·exact ⟨bx70_82,bx70_82_ok,rfl,by change 14049738≤W; omega,by change W≤14058607; omega,by change 396460≤E; omega,by change E≤427135; omega⟩
      ·by_cases cutW14066957:W≤14066957
       ·by_cases cutE383726:E≤383726
        ·by_cases cutE375317:E≤375317
         ·exact ⟨bx70_83,bx70_83_ok,rfl,by change 14058608≤W; omega,by change W≤14066957; omega,by change 0≤E; omega,by change E≤375317; omega⟩
         ·exact ⟨bx70_84,bx70_84_ok,rfl,by change 14058608≤W; omega,by change W≤14066957; omega,by change 375318≤E; omega,by change E≤383726; omega⟩
        ·by_cases cutE400609:E≤400609
         ·exact ⟨bx70_85,bx70_85_ok,rfl,by change 14058608≤W; omega,by change W≤14066957; omega,by change 383727≤E; omega,by change E≤400609; omega⟩
         ·exact ⟨bx70_86,bx70_86_ok,rfl,by change 14058608≤W; omega,by change W≤14066957; omega,by change 400610≤E; omega,by change E≤435485; omega⟩
       ·by_cases cutE386095:E≤386095
        ·by_cases cutE376714:E≤376714
         ·exact ⟨bx70_87,bx70_87_ok,rfl,by change 14066958≤W; omega,by change W≤14074742; omega,by change 0≤E; omega,by change E≤376714; omega⟩
         ·exact ⟨bx70_88,bx70_88_ok,rfl,by change 14066958≤W; omega,by change W≤14074742; omega,by change 376715≤E; omega,by change E≤386095; omega⟩
        ·by_cases cutE405046:E≤405046
         ·exact ⟨bx70_89,bx70_89_ok,rfl,by change 14066958≤W; omega,by change W≤14074742; omega,by change 386096≤E; omega,by change E≤405046; omega⟩
         ·exact ⟨bx70_90,bx70_90_ok,rfl,by change 14066958≤W; omega,by change W≤14074742; omega,by change 405047≤E; omega,by change E≤443270; omega⟩
     ·by_cases cutW14082014:W≤14082014
      ·by_cases cutE388125:E≤388125
       ·by_cases cutE378007:E≤378007
        ·exact ⟨bx70_91,bx70_91_ok,rfl,by change 14074743≤W; omega,by change W≤14082014; omega,by change 0≤E; omega,by change E≤378007; omega⟩
        ·exact ⟨bx70_92,bx70_92_ok,rfl,by change 14074743≤W; omega,by change W≤14082014; omega,by change 378008≤E; omega,by change E≤388125; omega⟩
       ·by_cases cutE408783:E≤408783
        ·exact ⟨bx70_93,bx70_93_ok,rfl,by change 14074743≤W; omega,by change W≤14082014; omega,by change 388126≤E; omega,by change E≤408783; omega⟩
        ·exact ⟨bx70_94,bx70_94_ok,rfl,by change 14074743≤W; omega,by change W≤14082014; omega,by change 408784≤E; omega,by change E≤450542; omega⟩
      ·by_cases cutW14088848:W≤14088848
       ·by_cases cutE389898:E≤389898
        ·by_cases cutE379190:E≤379190
         ·exact ⟨bx70_95,bx70_95_ok,rfl,by change 14082015≤W; omega,by change W≤14088848; omega,by change 0≤E; omega,by change E≤379190; omega⟩
         ·exact ⟨bx70_96,bx70_96_ok,rfl,by change 14082015≤W; omega,by change W≤14088848; omega,by change 379191≤E; omega,by change E≤389898; omega⟩
        ·by_cases cutE411936:E≤411936
         ·exact ⟨bx70_97,bx70_97_ok,rfl,by change 14082015≤W; omega,by change W≤14088848; omega,by change 389899≤E; omega,by change E≤411936; omega⟩
         ·exact ⟨bx70_98,bx70_98_ok,rfl,by change 14082015≤W; omega,by change W≤14088848; omega,by change 411937≤E; omega,by change E≤457376; omega⟩
       ·by_cases cutE391698:E≤391698
        ·by_cases cutE380316:E≤380316
         ·exact ⟨bx70_99,bx70_99_ok,rfl,by change 14088849≤W; omega,by change W≤14095247; omega,by change 0≤E; omega,by change E≤380316; omega⟩
         ·exact ⟨bx70_100,bx70_100_ok,rfl,by change 14088849≤W; omega,by change W≤14095247; omega,by change 380317≤E; omega,by change E≤391698; omega⟩
        ·by_cases cutE415224:E≤415224
         ·exact ⟨bx70_101,bx70_101_ok,rfl,by change 14088849≤W; omega,by change W≤14095247; omega,by change 391699≤E; omega,by change E≤415224; omega⟩
         ·exact ⟨bx70_102,bx70_102_ok,rfl,by change 14088849≤W; omega,by change W≤14095247; omega,by change 415225≤E; omega,by change E≤463775; omega⟩
    ·by_cases cutW14112147:W≤14112147
     ·by_cases cutW14101237:W≤14101237
      ·by_cases cutE393481:E≤393481
       ·by_cases cutE381372:E≤381372
        ·exact ⟨bx70_103,bx70_103_ok,rfl,by change 14095248≤W; omega,by change W≤14101237; omega,by change 0≤E; omega,by change E≤381372; omega⟩
        ·exact ⟨bx70_104,bx70_104_ok,rfl,by change 14095248≤W; omega,by change W≤14101237; omega,by change 381373≤E; omega,by change E≤393481; omega⟩
       ·by_cases cutE418509:E≤418509
        ·exact ⟨bx70_105,bx70_105_ok,rfl,by change 14095248≤W; omega,by change W≤14101237; omega,by change 393482≤E; omega,by change E≤418509; omega⟩
        ·exact ⟨bx70_106,bx70_106_ok,rfl,by change 14095248≤W; omega,by change W≤14101237; omega,by change 418510≤E; omega,by change E≤469765; omega⟩
      ·by_cases cutW14106870:W≤14106870
       ·by_cases cutE395060:E≤395060
        ·by_cases cutE382344:E≤382344
         ·exact ⟨bx70_107,bx70_107_ok,rfl,by change 14101238≤W; omega,by change W≤14106870; omega,by change 0≤E; omega,by change E≤382344; omega⟩
         ·exact ⟨bx70_108,bx70_108_ok,rfl,by change 14101238≤W; omega,by change W≤14106870; omega,by change 382345≤E; omega,by change E≤395060; omega⟩
        ·by_cases cutE421343:E≤421343
         ·exact ⟨bx70_109,bx70_109_ok,rfl,by change 14101238≤W; omega,by change W≤14106870; omega,by change 395061≤E; omega,by change E≤421343; omega⟩
         ·exact ⟨bx70_110,bx70_110_ok,rfl,by change 14101238≤W; omega,by change W≤14106870; omega,by change 421344≤E; omega,by change E≤475398; omega⟩
       ·by_cases cutE396611:E≤396611
        ·by_cases cutE383270:E≤383270
         ·exact ⟨bx70_111,bx70_111_ok,rfl,by change 14106871≤W; omega,by change W≤14112147; omega,by change 0≤E; omega,by change E≤383270; omega⟩
         ·exact ⟨bx70_112,bx70_112_ok,rfl,by change 14106871≤W; omega,by change W≤14112147; omega,by change 383271≤E; omega,by change E≤396611; omega⟩
        ·by_cases cutE424186:E≤424186
         ·exact ⟨bx70_113,bx70_113_ok,rfl,by change 14106871≤W; omega,by change W≤14112147; omega,by change 396612≤E; omega,by change E≤424186; omega⟩
         ·exact ⟨bx70_114,bx70_114_ok,rfl,by change 14106871≤W; omega,by change W≤14112147; omega,by change 424187≤E; omega,by change E≤480675; omega⟩
     ·by_cases cutW14121784:W≤14121784
      ·by_cases cutW14117118:W≤14117118
       ·by_cases cutE397996:E≤397996
        ·by_cases cutE384121:E≤384121
         ·exact ⟨bx70_115,bx70_115_ok,rfl,by change 14112148≤W; omega,by change W≤14117118; omega,by change 0≤E; omega,by change E≤384121; omega⟩
         ·exact ⟨bx70_116,bx70_116_ok,rfl,by change 14112148≤W; omega,by change W≤14117118; omega,by change 384122≤E; omega,by change E≤397996; omega⟩
        ·by_cases cutE426654:E≤426654
         ·exact ⟨bx70_117,bx70_117_ok,rfl,by change 14112148≤W; omega,by change W≤14117118; omega,by change 397997≤E; omega,by change E≤426654; omega⟩
         ·exact ⟨bx70_118,bx70_118_ok,rfl,by change 14112148≤W; omega,by change W≤14117118; omega,by change 426655≤E; omega,by change E≤485646; omega⟩
       ·by_cases cutE399476:E≤399476
        ·by_cases cutE384933:E≤384933
         ·exact ⟨bx70_119,bx70_119_ok,rfl,by change 14117119≤W; omega,by change W≤14121784; omega,by change 0≤E; omega,by change E≤384933; omega⟩
         ·exact ⟨bx70_120,bx70_120_ok,rfl,by change 14117119≤W; omega,by change W≤14121784; omega,by change 384934≤E; omega,by change E≤399476; omega⟩
        ·by_cases cutE429373:E≤429373
         ·exact ⟨bx70_121,bx70_121_ok,rfl,by change 14117119≤W; omega,by change W≤14121784; omega,by change 399477≤E; omega,by change E≤429373; omega⟩
         ·exact ⟨bx70_122,bx70_122_ok,rfl,by change 14117119≤W; omega,by change W≤14121784; omega,by change 429374≤E; omega,by change E≤490312; omega⟩
      ·by_cases cutW14126196:W≤14126196
       ·by_cases cutE400771:E≤400771
        ·by_cases cutE385675:E≤385675
         ·exact ⟨bx70_123,bx70_123_ok,rfl,by change 14121785≤W; omega,by change W≤14126196; omega,by change 0≤E; omega,by change E≤385675; omega⟩
         ·exact ⟨bx70_124,bx70_124_ok,rfl,by change 14121785≤W; omega,by change W≤14126196; omega,by change 385676≤E; omega,by change E≤400771; omega⟩
        ·by_cases cutE431666:E≤431666
         ·exact ⟨bx70_125,bx70_125_ok,rfl,by change 14121785≤W; omega,by change W≤14126196; omega,by change 400772≤E; omega,by change E≤431666; omega⟩
         ·exact ⟨bx70_126,bx70_126_ok,rfl,by change 14121785≤W; omega,by change W≤14126196; omega,by change 431667≤E; omega,by change E≤494724; omega⟩
       ·by_cases cutE402176:E≤402176
        ·by_cases cutE386662:E≤386662
         ·exact ⟨bx70_127,bx70_127_ok,rfl,by change 14126197≤W; omega,by change W≤14130554; omega,by change 0≤E; omega,by change E≤386662; omega⟩
         ·exact ⟨bx70_128,bx70_128_ok,rfl,by change 14126197≤W; omega,by change W≤14130554; omega,by change 386663≤E; omega,by change E≤402176; omega⟩
        ·by_cases cutE433821:E≤433821
         ·exact ⟨bx70_129,bx70_129_ok,rfl,by change 14126197≤W; omega,by change W≤14130554; omega,by change 402177≤E; omega,by change E≤433821; omega⟩
         ·exact ⟨bx70_130,bx70_130_ok,rfl,by change 14126197≤W; omega,by change W≤14130554; omega,by change 433822≤E; omega,by change E≤499082; omega⟩
  ·by_cases cutW14479865:W≤14479865
   ·by_cases cutW14191605:W≤14191605
    ·by_cases cutW14151211:W≤14151211
     ·by_cases cutW14135961:W≤14135961
      ·by_cases cutE405724:E≤405724
       ·by_cases cutE389930:E≤389930
        ·exact ⟨bx70_131,bx70_131_ok,rfl,by change 14130555≤W; omega,by change W≤14135961; omega,by change 0≤E; omega,by change E≤389930; omega⟩
        ·exact ⟨bx70_132,bx70_132_ok,rfl,by change 14130555≤W; omega,by change W≤14135961; omega,by change 389931≤E; omega,by change E≤405724; omega⟩
       ·by_cases cutE438137:E≤438137
        ·exact ⟨bx70_133,bx70_133_ok,rfl,by change 14130555≤W; omega,by change W≤14135961; omega,by change 405725≤E; omega,by change E≤438137; omega⟩
        ·exact ⟨bx70_134,bx70_134_ok,rfl,by change 14130555≤W; omega,by change W≤14135961; omega,by change 438138≤E; omega,by change E≤504489; omega⟩
      ·by_cases cutW14142715:W≤14142715
       ·by_cases cutE410047:E≤410047
        ·by_cases cutE393986:E≤393986
         ·exact ⟨bx70_135,bx70_135_ok,rfl,by change 14135962≤W; omega,by change W≤14142715; omega,by change 0≤E; omega,by change E≤393986; omega⟩
         ·exact ⟨bx70_136,bx70_136_ok,rfl,by change 14135962≤W; omega,by change W≤14142715; omega,by change 393987≤E; omega,by change E≤410047; omega⟩
        ·by_cases cutE443237:E≤443237
         ·exact ⟨bx70_137,bx70_137_ok,rfl,by change 14135962≤W; omega,by change W≤14142715; omega,by change 410048≤E; omega,by change E≤443237; omega⟩
         ·exact ⟨bx70_138,bx70_138_ok,rfl,by change 14135962≤W; omega,by change W≤14142715; omega,by change 443238≤E; omega,by change E≤511243; omega⟩
       ·by_cases cutE415594:E≤415594
        ·by_cases cutE399052:E≤399052
         ·exact ⟨bx70_139,bx70_139_ok,rfl,by change 14142716≤W; omega,by change W≤14151211; omega,by change 0≤E; omega,by change E≤399052; omega⟩
         ·exact ⟨bx70_140,bx70_140_ok,rfl,by change 14142716≤W; omega,by change W≤14151211; omega,by change 399053≤E; omega,by change E≤415594; omega⟩
        ·by_cases cutE449785:E≤449785
         ·exact ⟨bx70_141,bx70_141_ok,rfl,by change 14142716≤W; omega,by change W≤14151211; omega,by change 415595≤E; omega,by change E≤449785; omega⟩
         ·exact ⟨bx70_142,bx70_142_ok,rfl,by change 14142716≤W; omega,by change W≤14151211; omega,by change 449786≤E; omega,by change E≤519739; omega⟩
     ·by_cases cutW14161841:W≤14161841
      ·by_cases cutE422391:E≤422391
       ·by_cases cutE405424:E≤405424
        ·exact ⟨bx70_143,bx70_143_ok,rfl,by change 14151212≤W; omega,by change W≤14161841; omega,by change 0≤E; omega,by change E≤405424; omega⟩
        ·exact ⟨bx70_144,bx70_144_ok,rfl,by change 14151212≤W; omega,by change W≤14161841; omega,by change 405425≤E; omega,by change E≤422391; omega⟩
       ·by_cases cutE457767:E≤457767
        ·exact ⟨bx70_145,bx70_145_ok,rfl,by change 14151212≤W; omega,by change W≤14161841; omega,by change 422392≤E; omega,by change E≤457767; omega⟩
        ·exact ⟨bx70_146,bx70_146_ok,rfl,by change 14151212≤W; omega,by change W≤14161841; omega,by change 457768≤E; omega,by change E≤530369; omega⟩
      ·by_cases cutW14175095:W≤14175095
       ·by_cases cutE430957:E≤430957
        ·by_cases cutE413396:E≤413396
         ·exact ⟨bx70_147,bx70_147_ok,rfl,by change 14161842≤W; omega,by change W≤14175095; omega,by change 0≤E; omega,by change E≤413396; omega⟩
         ·exact ⟨bx70_148,bx70_148_ok,rfl,by change 14161842≤W; omega,by change W≤14175095; omega,by change 413397≤E; omega,by change E≤430957; omega⟩
        ·by_cases cutE467945:E≤467945
         ·exact ⟨bx70_149,bx70_149_ok,rfl,by change 14161842≤W; omega,by change W≤14175095; omega,by change 430958≤E; omega,by change E≤467945; omega⟩
         ·exact ⟨bx70_150,bx70_150_ok,rfl,by change 14161842≤W; omega,by change W≤14175095; omega,by change 467946≤E; omega,by change E≤543623; omega⟩
       ·by_cases cutE441671:E≤441671
        ·by_cases cutE423337:E≤423337
         ·exact ⟨bx70_151,bx70_151_ok,rfl,by change 14175096≤W; omega,by change W≤14191605; omega,by change 0≤E; omega,by change E≤423337; omega⟩
         ·exact ⟨bx70_152,bx70_152_ok,rfl,by change 14175096≤W; omega,by change W≤14191605; omega,by change 423338≤E; omega,by change E≤441671; omega⟩
        ·by_cases cutE480288:E≤480288
         ·exact ⟨bx70_153,bx70_153_ok,rfl,by change 14175096≤W; omega,by change W≤14191605; omega,by change 441672≤E; omega,by change E≤480288; omega⟩
         ·exact ⟨bx70_154,bx70_154_ok,rfl,by change 14175096≤W; omega,by change W≤14191605; omega,by change 480289≤E; omega,by change E≤560133; omega⟩
    ·by_cases cutW14269374:W≤14269374
     ·by_cases cutW14212140:W≤14212140
      ·by_cases cutE455081:E≤455081
       ·by_cases cutE435719:E≤435719
        ·exact ⟨bx70_155,bx70_155_ok,rfl,by change 14191606≤W; omega,by change W≤14212140; omega,by change 0≤E; omega,by change E≤435719; omega⟩
        ·exact ⟨bx70_156,bx70_156_ok,rfl,by change 14191606≤W; omega,by change W≤14212140; omega,by change 435720≤E; omega,by change E≤455081; omega⟩
       ·by_cases cutE495863:E≤495863
        ·exact ⟨bx70_157,bx70_157_ok,rfl,by change 14191606≤W; omega,by change W≤14212140; omega,by change 455082≤E; omega,by change E≤495863; omega⟩
        ·exact ⟨bx70_158,bx70_158_ok,rfl,by change 14191606≤W; omega,by change W≤14212140; omega,by change 495864≤E; omega,by change E≤580668; omega⟩
      ·by_cases cutW14237655:W≤14237655
       ·by_cases cutE471815:E≤471815
        ·by_cases cutE451120:E≤451120
         ·exact ⟨bx70_159,bx70_159_ok,rfl,by change 14212141≤W; omega,by change W≤14237655; omega,by change 0≤E; omega,by change E≤451120; omega⟩
         ·exact ⟨bx70_160,bx70_160_ok,rfl,by change 14212141≤W; omega,by change W≤14237655; omega,by change 451121≤E; omega,by change E≤471815; omega⟩
        ·by_cases cutE515405:E≤515405
         ·exact ⟨bx70_161,bx70_161_ok,rfl,by change 14212141≤W; omega,by change W≤14237655; omega,by change 471816≤E; omega,by change E≤515405; omega⟩
         ·exact ⟨bx70_162,bx70_162_ok,rfl,by change 14212141≤W; omega,by change W≤14237655; omega,by change 515406≤E; omega,by change E≤606183; omega⟩
       ·by_cases cutE492578:E≤492578
        ·by_cases cutE470257:E≤470257
         ·exact ⟨bx70_163,bx70_163_ok,rfl,by change 14237656≤W; omega,by change W≤14269374; omega,by change 0≤E; omega,by change E≤470257; omega⟩
         ·exact ⟨bx70_164,bx70_164_ok,rfl,by change 14237656≤W; omega,by change W≤14269374; omega,by change 470258≤E; omega,by change E≤492578; omega⟩
        ·by_cases cutE539593:E≤539593
         ·exact ⟨bx70_165,bx70_165_ok,rfl,by change 14237656≤W; omega,by change W≤14269374; omega,by change 492579≤E; omega,by change E≤539593; omega⟩
         ·exact ⟨bx70_166,bx70_166_ok,rfl,by change 14237656≤W; omega,by change W≤14269374; omega,by change 539594≤E; omega,by change E≤637902; omega⟩
     ·by_cases cutW14358464:W≤14358464
      ·by_cases cutW14308975:W≤14308975
       ·by_cases cutE518003:E≤518003
        ·by_cases cutE494040:E≤494040
         ·exact ⟨bx70_167,bx70_167_ok,rfl,by change 14269375≤W; omega,by change W≤14308975; omega,by change 0≤E; omega,by change E≤494040; omega⟩
         ·exact ⟨bx70_168,bx70_168_ok,rfl,by change 14269375≤W; omega,by change W≤14308975; omega,by change 494041≤E; omega,by change E≤518003; omega⟩
        ·by_cases cutE568476:E≤568476
         ·exact ⟨bx70_169,bx70_169_ok,rfl,by change 14269375≤W; omega,by change W≤14308975; omega,by change 518004≤E; omega,by change E≤568476; omega⟩
         ·exact ⟨bx70_170,bx70_170_ok,rfl,by change 14269375≤W; omega,by change W≤14308975; omega,by change 568477≤E; omega,by change E≤677503; omega⟩
       ·by_cases cutE549687:E≤549687
        ·by_cases cutE523741:E≤523741
         ·exact ⟨bx70_171,bx70_171_ok,rfl,by change 14308976≤W; omega,by change W≤14358464; omega,by change 0≤E; omega,by change E≤523741; omega⟩
         ·exact ⟨bx70_172,bx70_172_ok,rfl,by change 14308976≤W; omega,by change W≤14358464; omega,by change 523742≤E; omega,by change E≤549687; omega⟩
        ·by_cases cutE604331:E≤604331
         ·exact ⟨bx70_173,bx70_173_ok,rfl,by change 14308976≤W; omega,by change W≤14358464; omega,by change 549688≤E; omega,by change E≤604331; omega⟩
         ·exact ⟨bx70_174,bx70_174_ok,rfl,by change 14308976≤W; omega,by change W≤14358464; omega,by change 604332≤E; omega,by change E≤726992; omega⟩
      ·by_cases cutW14420908:W≤14420908
       ·by_cases cutE589729:E≤589729
        ·by_cases cutE560857:E≤560857
         ·exact ⟨bx70_175,bx70_175_ok,rfl,by change 14358465≤W; omega,by change W≤14420908; omega,by change 0≤E; omega,by change E≤560857; omega⟩
         ·exact ⟨bx70_176,bx70_176_ok,rfl,by change 14358465≤W; omega,by change W≤14420908; omega,by change 560858≤E; omega,by change E≤589729; omega⟩
        ·by_cases cutE650096:E≤650096
         ·exact ⟨bx70_177,bx70_177_ok,rfl,by change 14358465≤W; omega,by change W≤14420908; omega,by change 589730≤E; omega,by change E≤650096; omega⟩
         ·exact ⟨bx70_178,bx70_178_ok,rfl,by change 14358465≤W; omega,by change W≤14420908; omega,by change 650097≤E; omega,by change E≤789436; omega⟩
       ·by_cases cutE607690:E≤607690
        ·exact ⟨bx70_179,bx70_179_ok,rfl,by change 14420909≤W; omega,by change W≤14479865; omega,by change 0≤E; omega,by change E≤607690; omega⟩
        ·by_cases cutE680329:E≤680329
         ·exact ⟨bx70_180,bx70_180_ok,rfl,by change 14420909≤W; omega,by change W≤14479865; omega,by change 607691≤E; omega,by change E≤680329; omega⟩
         ·exact ⟨bx70_181,bx70_181_ok,rfl,by change 14420909≤W; omega,by change W≤14479865; omega,by change 680330≤E; omega,by change E≤848393; omega⟩
   ·by_cases cutW15082453:W≤15082453
    ·by_cases cutW14722212:W≤14722212
     ·by_cases cutW14553627:W≤14553627
      ·by_cases cutE654754:E≤654754
       ·exact ⟨bx70_182,bx70_182_ok,rfl,by change 14479866≤W; omega,by change W≤14553627; omega,by change 0≤E; omega,by change E≤654754; omega⟩
       ·by_cases cutE734098:E≤734098
        ·exact ⟨bx70_183,bx70_183_ok,rfl,by change 14479866≤W; omega,by change W≤14553627; omega,by change 654755≤E; omega,by change E≤734098; omega⟩
        ·exact ⟨bx70_184,bx70_184_ok,rfl,by change 14479866≤W; omega,by change W≤14553627; omega,by change 734099≤E; omega,by change E≤922155; omega⟩
      ·by_cases cutW14636071:W≤14636071
       ·by_cases cutE713763:E≤713763
        ·exact ⟨bx70_185,bx70_185_ok,rfl,by change 14553628≤W; omega,by change W≤14636071; omega,by change 0≤E; omega,by change E≤713763; omega⟩
        ·by_cases cutE830933:E≤830933
         ·exact ⟨bx70_186,bx70_186_ok,rfl,by change 14553628≤W; omega,by change W≤14636071; omega,by change 713764≤E; omega,by change E≤830933; omega⟩
         ·exact ⟨bx70_187,bx70_187_ok,rfl,by change 14553628≤W; omega,by change W≤14636071; omega,by change 830934≤E; omega,by change E≤1004599; omega⟩
       ·by_cases cutE779719:E≤779719
        ·exact ⟨bx70_188,bx70_188_ok,rfl,by change 14636072≤W; omega,by change W≤14722212; omega,by change 0≤E; omega,by change E≤779719; omega⟩
        ·by_cases cutE956911:E≤956911
         ·exact ⟨bx70_189,bx70_189_ok,rfl,by change 14636072≤W; omega,by change W≤14722212; omega,by change 779720≤E; omega,by change E≤956911; omega⟩
         ·exact ⟨bx70_190,bx70_190_ok,rfl,by change 14636072≤W; omega,by change W≤14722212; omega,by change 956912≤E; omega,by change E≤1090740; omega⟩
     ·by_cases cutW14860630:W≤14860630
      ·by_cases cutW14783804:W≤14783804
       ·by_cases cutE848631:E≤848631
        ·exact ⟨bx70_191,bx70_191_ok,rfl,by change 14722213≤W; omega,by change W≤14783804; omega,by change 0≤E; omega,by change E≤848631; omega⟩
        ·exact ⟨bx70_192,bx70_192_ok,rfl,by change 14722213≤W; omega,by change W≤14783804; omega,by change 848632≤E; omega,by change E≤1152332; omega⟩
       ·by_cases cutE897899:E≤897899
        ·exact ⟨bx70_193,bx70_193_ok,rfl,by change 14783805≤W; omega,by change W≤14860630; omega,by change 0≤E; omega,by change E≤897899; omega⟩
        ·exact ⟨bx70_194,bx70_194_ok,rfl,by change 14783805≤W; omega,by change W≤14860630; omega,by change 897900≤E; omega,by change E≤1229158; omega⟩
      ·by_cases cutW14956396:W≤14956396
       ·by_cases cutE959359:E≤959359
        ·exact ⟨bx70_195,bx70_195_ok,rfl,by change 14860631≤W; omega,by change W≤14956396; omega,by change 0≤E; omega,by change E≤959359; omega⟩
        ·exact ⟨bx70_196,bx70_196_ok,rfl,by change 14860631≤W; omega,by change W≤14956396; omega,by change 959360≤E; omega,by change E≤1324924; omega⟩
       ·by_cases cutE1026928:E≤1026928
        ·exact ⟨bx70_197,bx70_197_ok,rfl,by change 14956397≤W; omega,by change W≤15082453; omega,by change 0≤E; omega,by change E≤1026928; omega⟩
        ·exact ⟨bx70_198,bx70_198_ok,rfl,by change 14956397≤W; omega,by change W≤15082453; omega,by change 1026929≤E; omega,by change E≤1450981; omega⟩
    ·by_cases cutW15793129:W≤15793129
     ·by_cases cutW15250261:W≤15250261
      ·by_cases cutE1115163:E≤1115163
       ·exact ⟨bx70_199,bx70_199_ok,rfl,by change 15082454≤W; omega,by change W≤15250261; omega,by change 0≤E; omega,by change E≤1115163; omega⟩
       ·exact ⟨bx70_200,bx70_200_ok,rfl,by change 15082454≤W; omega,by change W≤15250261; omega,by change 1115164≤E; omega,by change E≤1618789; omega⟩
      ·by_cases cutW15488132:W≤15488132
       ·by_cases cutE1255365:E≤1255365
        ·exact ⟨bx70_201,bx70_201_ok,rfl,by change 15250262≤W; omega,by change W≤15488132; omega,by change 0≤E; omega,by change E≤1255365; omega⟩
        ·exact ⟨bx70_202,bx70_202_ok,rfl,by change 15250262≤W; omega,by change W≤15488132; omega,by change 1255366≤E; omega,by change E≤1856660; omega⟩
       ·by_cases cutE1413940:E≤1413940
        ·exact ⟨bx70_203,bx70_203_ok,rfl,by change 15488133≤W; omega,by change W≤15793129; omega,by change 0≤E; omega,by change E≤1413940; omega⟩
        ·exact ⟨bx70_204,bx70_204_ok,rfl,by change 15488133≤W; omega,by change W≤15793129; omega,by change 1413941≤E; omega,by change E≤2161657; omega⟩
     ·by_cases cutW16703055:W≤16703055
      ·by_cases cutW16178356:W≤16178356
       ·by_cases cutE1636831:E≤1636831
        ·exact ⟨bx70_205,bx70_205_ok,rfl,by change 15793130≤W; omega,by change W≤16178356; omega,by change 0≤E; omega,by change E≤1636831; omega⟩
        ·exact ⟨bx70_206,bx70_206_ok,rfl,by change 15793130≤W; omega,by change W≤16178356; omega,by change 1636832≤E; omega,by change E≤2546884; omega⟩
       ·by_cases cutE1920068:E≤1920068
        ·exact ⟨bx70_207,bx70_207_ok,rfl,by change 16178357≤W; omega,by change W≤16703055; omega,by change 0≤E; omega,by change E≤1920068; omega⟩
        ·exact ⟨bx70_208,bx70_208_ok,rfl,by change 16178357≤W; omega,by change W≤16703055; omega,by change 1920069≤E; omega,by change E≤3071583; omega⟩
      ·by_cases cutW17394741:W≤17394741
       ·by_cases cutE2294444:E≤2294444
        ·exact ⟨bx70_209,bx70_209_ok,rfl,by change 16703056≤W; omega,by change W≤17394741; omega,by change 0≤E; omega,by change E≤2294444; omega⟩
        ·exact ⟨bx70_210,bx70_210_ok,rfl,by change 16703056≤W; omega,by change W≤17394741; omega,by change 2294445≤E; omega,by change E≤3763269; omega⟩
       ·exact ⟨bx70_211,bx70_211_ok,rfl,by change 17394742≤W; omega,by change W≤20693413; omega,by change 0≤E; omega,by change E≤7061941; omega⟩
 ·by_cases cutW16392078:W≤16392078
  ·by_cases cutW16038668:W≤16038668
   ·by_cases cutW15863164:W≤15863164
    ·exact ⟨bx70_212,bx70_212_ok,rfl,by change 15728622≤W; omega,by change W≤15863164; omega,by change 0≤E; omega,by change E≤134542; omega⟩
    ·by_cases cutW15945151:W≤15945151
     ·exact ⟨bx70_213,bx70_213_ok,rfl,by change 15863165≤W; omega,by change W≤15945151; omega,by change 0≤E; omega,by change E≤216529; omega⟩
     ·exact ⟨bx70_214,bx70_214_ok,rfl,by change 15945152≤W; omega,by change W≤16038668; omega,by change 0≤E; omega,by change E≤310046; omega⟩
   ·by_cases cutW16146066:W≤16146066
    ·exact ⟨bx70_215,bx70_215_ok,rfl,by change 16038669≤W; omega,by change W≤16146066; omega,by change 0≤E; omega,by change E≤417444; omega⟩
    ·by_cases cutW16262694:W≤16262694
     ·exact ⟨bx70_216,bx70_216_ok,rfl,by change 16146067≤W; omega,by change W≤16262694; omega,by change 0≤E; omega,by change E≤534072; omega⟩
     ·exact ⟨bx70_217,bx70_217_ok,rfl,by change 16262695≤W; omega,by change W≤16392078; omega,by change 0≤E; omega,by change E≤663456; omega⟩
  ·by_cases cutW16893044:W≤16893044
   ·by_cases cutW16545722:W≤16545722
    ·exact ⟨bx70_218,bx70_218_ok,rfl,by change 16392079≤W; omega,by change W≤16545722; omega,by change 0≤E; omega,by change E≤817100; omega⟩
    ·by_cases cutW16717371:W≤16717371
     ·exact ⟨bx70_219,bx70_219_ok,rfl,by change 16545723≤W; omega,by change W≤16717371; omega,by change 0≤E; omega,by change E≤988749; omega⟩
     ·exact ⟨bx70_220,bx70_220_ok,rfl,by change 16717372≤W; omega,by change W≤16893044; omega,by change 0≤E; omega,by change E≤1164422; omega⟩
   ·by_cases cutW17071462:W≤17071462
    ·exact ⟨bx70_221,bx70_221_ok,rfl,by change 16893045≤W; omega,by change W≤17071462; omega,by change 0≤E; omega,by change E≤1342840; omega⟩
    ·by_cases cutW17433875:W≤17433875
     ·exact ⟨bx70_222,bx70_222_ok,rfl,by change 17071463≤W; omega,by change W≤17433875; omega,by change 0≤E; omega,by change E≤1705253; omega⟩
     ·exact ⟨bx70_223,bx70_223_ok,rfl,by change 17433876≤W; omega,by change W≤20693413; omega,by change 0≤E; omega,by change E≤4964791; omega⟩
 ·exact ⟨bx70_224,bx70_224_ok,rfl,by change 17825772≤W; omega,by change W≤20693413; omega,by change 0≤E; omega,by change E≤2867641; omega⟩
 ·exact ⟨bx70_225,bx70_225_ok,rfl,by change 19922922≤W; omega,by change W≤20693413; omega,by change 0≤E; omega,by change E≤770491; omega⟩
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
