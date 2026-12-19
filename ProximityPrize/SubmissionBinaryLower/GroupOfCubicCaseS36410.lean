import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.GroupOfCubicMiss45
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407
set_option Elab.async false
section
set_option maxHeartbeats 2400000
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
open B6401KerDOrders B6401KerD2 B6401FarkasVerifier
open B6401SmallAlg B6401ResLineOrd B6401QuotBridge B6401PointSurplus
open B6401Table4Common B6401ListAndMCA B6401FactorBound
open ReedSolomon ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
/-! ### Part 1: Irreducibility Lifting, `contactDeriv ≠ 0` Elimination, & Frobenius Descent -/
/-- Any irreducible `F ∈ ContactPoly (Polynomial Fld)` with `1 ≤ F.natDegree` remains irreducible
after lifting `Polynomial Fld → RatFunc Fld` (`liftCRat F`)! -/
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
   ·exact ⟨0,by simp [hnz]⟩
   ·have hmem:(k,j,i)∈coords:=by
     simp only [coords,Finset.mem_biUnion,Finset.mem_image,Polynomial.mem_support_iff,Prod.mk.injEq]
     exact ⟨k,fun h=> hnz (by simp [h]),j,fun h=> hnz (by simp [h]),i,hnz,rfl,rfl,rfl⟩
    refine ⟨(∏ c∈coords.erase (k,j,i),dC c)*nC (k,j,i), ?_⟩
    have hd_eq:d=(∏ c∈coords.erase (k,j,i),dC c)*dC (k,j,i):=
     (Finset.mul_prod_erase coords dC hmem).symm.trans (mul_comm _ _)
    rw [hd_eq,map_mul,map_mul,mul_assoc,hndC (k,j,i)]
  choose pC hpC using hnum
  let R':ContactPoly (Polynomial Fld):=
   ∑ k∈R.support,Polynomial.monomial k (∑ j∈(R.coeff k).support,
    Polynomial.monomial j (∑ i∈((R.coeff k).coeff j).support,Polynomial.monomial i (pC k j i)))
  refine ⟨d,R',hd_ne, ?_⟩
  apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
  have hL:(((cC (alg d)*R).coeff k).coeff j).coeff i=alg d*(((R.coeff k).coeff j).coeff i):=by
   unfold cC;simp [Polynomial.coeff_C_mul]
  rw [hL,hpC k j i]
  have hR:(((liftCRat R').coeff k).coeff j).coeff i=alg (((R'.coeff k).coeff j).coeff i):=by
   dsimp only [alg];simp [liftCRat,liftBiRat]
  rw [hR];congr 1
  dsimp only [R'];rw [finset_sum_coeff]
  by_cases hk:k∈R.support
  ·rw [Finset.sum_eq_single k]
   ·rw [Polynomial.coeff_monomial_same,finset_sum_coeff]
    by_cases hj:j∈(R.coeff k).support
    ·rw [Finset.sum_eq_single j]
     ·rw [Polynomial.coeff_monomial_same,finset_sum_coeff]
      by_cases hi:i∈((R.coeff k).coeff j).support
      ·rw [Finset.sum_eq_single i]
       ·rw [Polynomial.coeff_monomial_same]
       ·intro i' _ hne;simp [Polynomial.coeff_monomial,hne]
       ·intro h;exact absurd hi h
      ·rw [Finset.sum_eq_zero]
       ·apply halg_inj;rw [← hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hi),mul_zero]
       ·intro i' hi';simp [Polynomial.coeff_monomial,show i'≠i from fun h=> hi (h ▸ hi')]
     ·intro j' _ hne;simp [Polynomial.coeff_monomial,hne]
     ·intro h;exact absurd hj h
    ·rw [Finset.sum_eq_zero]
     ·rw [Polynomial.coeff_zero];apply halg_inj
      rw [← hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hj),Polynomial.coeff_zero,mul_zero]
     ·intro j' hj';simp [Polynomial.coeff_monomial,show j'≠j from fun h=> hj (h ▸ hj')]
   ·intro k' _ hne;simp [Polynomial.coeff_monomial,hne]
   ·intro h;exact absurd hk h
  ·rw [Finset.sum_eq_zero]
   ·rw [Polynomial.coeff_zero,Polynomial.coeff_zero];apply halg_inj
    rw [← hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hk),Polynomial.coeff_zero,Polynomial.coeff_zero,mul_zero]
   ·intro k' hk';simp [Polynomial.coeff_monomial,show k'≠k from fun h=> hk (h ▸ hk')]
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
   rw [map_mul,map_mul,← hA,← hB,show liftCRat (cC (da*db))=cC (alg da)*cC (alg db) by
    dsimp only [alg];unfold liftCRat liftBiRat cC;simp [map_mul,Polynomial.map_C]]
   rw [hab];ring
  have hprod:cC (da*db)*F=A*B:=hlift_inj hprod_rat
  have hunit_of_dvd: ∀ (d1:Polynomial Fld) (X1 Y1:ContactPoly (Polynomial Fld)) (y1:ContactPoly (RatFunc Fld)),
    d1≠0→cC (alg d1)*y1=liftCRat Y1→cC (da*db)*F=X1*Y1→F∣X1 →
    IsUnit y1:=by
   intro d1 X1 Y1 y1 hd1 hy1 heq ⟨U,hU⟩
   rw [hU] at heq
   have hcancel:cC (da*db)=U*Y1:=mul_left_cancel₀ hirr.ne_zero (by
    calc
     F*cC (da*db)=cC (da*db)*F:=by ring
     _=F*U*Y1:=heq
     _=F*(U*Y1):=by ring)
   have hlift_c:=congrArg liftCRat hcancel
   rw [map_mul,← hy1] at hlift_c
   have hc_eq:liftCRat (cC (da*db))=cC (alg (da*db)):=by
    dsimp only [alg];unfold liftCRat liftBiRat cC;simp [Polynomial.map_C]
   rw [hc_eq] at hlift_c
   have hu_d:IsUnit (cC (alg (da*db)):ContactPoly (RatFunc Fld)):=by
    have hne:alg (da*db)≠0:=fun h0=> mul_ne_zero hda hdb (halg_inj (h0.trans (map_zero alg).symm))
    exact Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hne)))
   rcases hu_d with ⟨u,hu⟩
   refine isUnit_iff_exists_inv.mpr ⟨liftCRat U*cC (alg d1)*(u⁻¹:_), ?_⟩
   calc
    y1*(liftCRat U*cC (alg d1)*(u⁻¹:_))
     = (liftCRat U*(cC (alg d1)*y1))*(u⁻¹:_):=by ring
    _=cC (alg (da*db))*(u⁻¹:_):=by rw [← hlift_c]
    _=(u:_)*(u⁻¹:_):=by rw [hu]
    _=1:=Units.mul_inv u
  have hF_dvd_AB:F∣A*B:=⟨cC (da*db),by rw [← hprod];ring⟩
  rcases hF_prime.dvd_or_dvd hF_dvd_AB with hFA | hFB
  ·right;exact hunit_of_dvd db A B b hdb hB hprod hFA
  ·left;exact hunit_of_dvd da B A a hda hA (hprod.trans (by ring)) hFB
/-- `evalZContact` commutes with `contactDeriv`! -/
lemma evalZContact_contactDeriv (F:ContactPoly (Polynomial Fld)) (z:Fld):
  evalZContact (contactDeriv F) z=contactDeriv (evalZContact F z):=by
 apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
 have hev: ∀ (Q:ContactPoly (Polynomial Fld)) k' j' i',
   (((evalZContact Q z).coeff k').coeff j').coeff i'=((((Q.coeff k').coeff j').coeff i').eval z):=by
  intro Q k' j' i'
  unfold evalZContact
  simp only [Polynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom]
 rw [hev,coeff_contactDeriv,coeff_contactDeriv,Polynomial.coeff_add,Polynomial.coeff_add,
  Polynomial.coeff_add,Polynomial.coeff_add,coeff_dXBi,coeff_dXBi,
  Polynomial.coeff_derivative,Polynomial.coeff_derivative,Polynomial.eval_add]
 have h1:((((F.coeff k).coeff j).coeff (i+1))*(((i:ℕ):Polynomial Fld)+1)).eval z =
   (((evalZContact F z).coeff k).coeff j).coeff (i+1)*((i:Fld)+1):=by
  rw [Polynomial.eval_mul,hev]
  simp only [Polynomial.eval_add,Polynomial.eval_natCast,Polynomial.eval_one]
 refine congrArg₂ (· + ·) h1 ?_
 cases k with
 | zero=> simp only [↓reduceIte,Polynomial.coeff_zero,Polynomial.eval_zero]
 | succ k'=>
   simp only [Nat.succ_ne_zero, ↓reduceIte,Nat.succ_sub_one,Polynomial.coeff_derivative]
   have hC1:((j:ℕ):Polynomial (Polynomial Fld))+1=Polynomial.C (((j:ℕ):Polynomial Fld)+1):=by
    simp only [map_add,map_natCast,map_one]
   have hC2:((j:ℕ):Polynomial Fld)+1=Polynomial.C ((j:Fld)+1):=by
    simp only [map_add,map_natCast,map_one]
   rw [hC1,hC2,Polynomial.coeff_mul_C,Polynomial.coeff_mul_C,Polynomial.eval_mul,hev]
   simp only [Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_natCast,Polynomial.eval_one]
/-- `contactDeriv` never increases `Z`-degree of coefficients! -/
lemma degZ_contactDeriv_le {F:ContactPoly (Polynomial Fld)} {D:ℕ}
  (hD: ∀ k j i,(((F.coeff k).coeff j).coeff i).natDegree≤D) (k j i:ℕ):
  ((((contactDeriv F).coeff k).coeff j).coeff i).natDegree≤D:=by
 rw [coeff_contactDeriv,Polynomial.coeff_add,Polynomial.coeff_add,coeff_dXBi,Polynomial.coeff_derivative]
 refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
 ·exact Polynomial.natDegree_mul_le.trans (by
   have h1:(((i:ℕ):Polynomial Fld)+1).natDegree=0:=by
    rw [show ((i:ℕ):Polynomial Fld)+1=Polynomial.C ((i:Fld)+1) by simp]
    exact Polynomial.natDegree_C _
   rw [h1,add_zero];exact hD k j (i+1))
 ·cases k with
  | zero=> simp
  | succ k'=>
    simp only [Nat.succ_ne_zero, ↓reduceIte,Nat.succ_sub_one,Polynomial.coeff_derivative]
    rw [show ((j:ℕ):Polynomial (Polynomial Fld))+1=Polynomial.C (((j:ℕ):Polynomial Fld)+1) by simp,
     Polynomial.coeff_mul_C]
    exact Polynomial.natDegree_mul_le.trans (by
     have h1:(((j:ℕ):Polynomial Fld)+1).natDegree=0:=by
      rw [show ((j:ℕ):Polynomial Fld)+1=Polynomial.C ((j:Fld)+1) by simp]
      exact Polynomial.natDegree_C _
     rw [h1,add_zero];exact hD k' (j+1) i)
/-- Bound `deg_Z` of `Polynomial.resultant F G dF dG : BiPoly (Polynomial Fld)`. -/
lemma degZ_resultant_contact_le (F G:ContactPoly (Polynomial Fld)) (dF dG D:ℕ)
  (hF: ∀ k j i,(((F.coeff k).coeff j).coeff i).natDegree≤D)
  (hG: ∀ k j i,(((G.coeff k).coeff j).coeff i).natDegree≤D) (j i:ℕ):
  ((((Polynomial.resultant F G dF dG).coeff j).coeff i).natDegree)≤(dF+dG)*D:=by
 have hmul: ∀ (A B:BiPoly (Polynomial Fld)) (DA DB:ℕ),
   (∀ j' i',((A.coeff j').coeff i').natDegree≤DA) →
   (∀ j' i',((B.coeff j').coeff i').natDegree≤DB) →
   ∀ j' i',(((A*B).coeff j').coeff i').natDegree≤DA+DB:=by
  intro A B DA DB hA hB j' i'
  rw [Polynomial.coeff_mul,finset_sum_coeff]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun x _=> ?_)
  dsimp only [Function.comp_apply]
  exact degZ_mul_poly_le (hA x.1) (hB x.2) i'
 have hprod: ∀ {ι:Type} (s:Finset ι) (f:ι→BiPoly (Polynomial Fld)),
   (∀ t∈s,∀ j' i',(((f t).coeff j').coeff i').natDegree≤D) →
   ∀ j' i',((((∏ t∈s,f t).coeff j').coeff i').natDegree)≤s.card*D:=by
  classical
  intro ι s f hf
  induction s using Finset.induction_on with
  | empty=>
    intro j' i'
    simp only [Finset.prod_empty,Polynomial.coeff_one,Finset.card_empty,zero_mul]
    split_ifs
    ·simp only [Polynomial.coeff_one];split_ifs
     ·exact Nat.le_of_eq Polynomial.natDegree_one
     ·exact Nat.le_of_eq Polynomial.natDegree_zero
    ·simp only [Polynomial.coeff_zero,Polynomial.natDegree_zero,le_refl]
  | insert a s ha ih=>
    intro j' i'
    rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,Nat.add_one_mul]
    have h1:=hmul (f a) (∏ t∈s,f t) D (s.card*D) (hf a (Finset.mem_insert_self a s))
     (ih fun t ht=> hf t (Finset.mem_insert_of_mem ht)) j' i'
    omega
 unfold Polynomial.resultant
 rw [Matrix.det_apply,finset_sum_coeff,finset_sum_coeff]
 refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=> ?_)
 dsimp only [Function.comp_apply]
 have hsmul: ∀ (u:ℤˣ) (p:BiPoly (Polynomial Fld)),
   (((u • p).coeff j).coeff i).natDegree≤((p.coeff j).coeff i).natDegree:=fun u p=> by
  rw [Units.smul_def]
  rcases Int.units_eq_one_or u with rfl | rfl
  ·simp only [Units.val_one,one_zsmul,le_refl]
  ·simp only [Units.val_neg,Units.val_one,neg_zsmul,one_zsmul,Polynomial.coeff_neg,Polynomial.natDegree_neg,le_refl]
 refine (hsmul _ _).trans ?_
 refine (hprod Finset.univ (fun t=> Polynomial.sylvester F G dF dG (σ t) t) (fun t _ j' i'=> ?_) j i).trans
  (by simp only [Finset.card_univ,Fintype.card_fin,le_refl])
 simp only [Polynomial.sylvester,Matrix.of_apply]
 refine Fin.addCases (fun r=> ?_) (fun r=> ?_) t
 ·simp only [Fin.addCases_left];split_ifs
  ·exact hG _ j' i'
  ·simp only [Polynomial.coeff_zero,Polynomial.natDegree_zero,Nat.zero_le]
 ·simp only [Fin.addCases_right];split_ifs
  ·exact hF _ j' i'
  ·simp only [Polynomial.coeff_zero,Polynomial.natDegree_zero,Nat.zero_le]
/-! ### Part 2: Master `LineExactAgreementBound` and `ProtocolClaim 6401` -/
end B6401Main
end ProximityPrize.SubmissionBinaryLower
end
section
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
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => BiPoly (Polynomial Fld)
abbrev A:ℕ:=1478581
/-- The affine word is bad on an agreement set if its two components cannot
both be interpolated there by polynomials of the code degree. -/
abbrev BadOn6410:=B6407HybridP64.BadOn6407
def arklibBoundPowQ (q B H:ℕ):ℚ:=
 let theta:ℚ:=((N - wY:ℕ):ℚ)/((A - wY:ℕ):ℚ)
 let psi:ℚ:=1+(2*(wY:ℚ) - 1)*(2*(B:ℚ) - 1)+2*((B - (2*wY+1):ℕ):ℚ)
 (2*(B:ℚ) - 1)*(H:ℚ)+theta*((q:ℚ)*(B:ℚ)+(H:ℚ)*psi) +
  (q:ℚ)*((N - wY - 1:ℕ):ℚ)*(B:ℚ)
lemma ordinaryUnifiedPowerFactorAtOrHeight_le_pow (q B H:ℕ):
  ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY+1) ≤
   max (H:ℚ) (arklibBoundPowQ q B H):=by
 rcases Nat.eq_zero_or_pos B with rfl | hB
 ·rw [ordinaryUnifiedPowerFactorAtOrHeight_zero]
  exact le_max_left _ _
 ·rw [ordinaryUnifiedPowerFactorAtOrHeight_of_pos N wY q B H A (wY+1) hB]
  rw [ordinaryUnifiedPowerFactorAt_succ_eq N wY q B H A (by norm_num [wY,A]) (by norm_num [N,A])]
  have heq:ordinaryUnifiedPowerFactorRaw (((N - wY:ℕ):ℚ)/((A - wY:ℕ):ℚ)) N wY q B H =
    arklibBoundPowQ q B H:=by
   unfold ordinaryUnifiedPowerFactorRaw arklibBoundPowQ ordinaryPsi
   have hsub:B - 2*wY - 1=B - (2*wY+1):=by omega
   have hB1:1≤2*B:=by omega
   have hw1:1≤2*wY:=by norm_num [wY]
   rw [hsub]
   push_cast
   rw [Nat.cast_sub hB1,Nat.cast_sub hw1]
   push_cast
   ring
  rw [heq]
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
  rw [Fin.sum_univ_succ]
  simp only [values,Fin.val_zero, ↓reduceIte,pow_zero,one_mul,Fin.val_succ,Nat.succ_ne_zero]
  congr 1
  let last:Fin q:=⟨q - 1,by omega⟩
  rw [Finset.sum_eq_single last]
  ·have hval:last.val+1=q:=by dsimp [last];omega
   simp [hval]
  ·intro b _ hb
   have hne:b.val+1≠q:=by
    intro h;apply hb;exact Fin.ext (by dsimp [last];omega)
   simp [hne]
  ·intro h;exact absurd (Finset.mem_univ last) h
 have hQne:biPolyToDiffPoly R≠0:=biPolyToDiffPoly_ne_zero hR
 have hdeg:(biPolyToDiffPoly R).degreeOf (some 0)≤B:=
  (degreeOf_biPolyToDiffPoly_le R).trans hB
 have hht:MvPolynomial.CoeffNatDegreeLE (biPolyToDiffPoly R) H:=
  coeffNatDegreeLE_biPolyToDiffPoly R hH
 obtain ⟨ex,hexcard,hgood⟩:=ReedSolomon.exists_baseExceptional_ordinaryPowerEquation
  (n:=BinaryIRSProfile.domainSize) (ℓ:=q) dom values
  (biPolyToDiffPoly R) wY H B (wY+1) A
  hQne (by norm_num [wY]) (by norm_num [wY]) (by norm_num [wY,A]) hht hdeg
 have hsub:Vs ⊆ ex:=by
  intro z hz
  by_contra hzex
  have hPdeg:(P z).degree<(wY+1:ℕ):=by
   by_cases h0:P z=0
   ·simp [h0]
   ·exact (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm=>
     Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP z hz) (by omega))
  have hdiff:differentialSpecialization (challengeSpecialization (biPolyToDiffPoly R) z) (P z)=0:=by
   rw [differentialSpecialization_biPolyToDiffPoly]
   exact hcurve z hz
  have hagree:A≤(polynomialAgreementSet dom
    (powerBatchedWord (ℓ:=q) values z) (P z)).card:=by
   refine (hcard z hz).trans (Finset.card_le_card ?_)
   intro i hi
   exact (ReedSolomon.mem_polynomialAgreementSet dom
    (powerBatchedWord (ℓ:=q) values z) (P z) i).mpr (by rw [hword];exact hmatch z hz i hi)
  obtain ⟨Pvec,hPvec_deg,_,hPvec_ag⟩:=hgood z hzex (P z) hPdeg hdiff hagree
  apply hbad z hz
  refine ⟨Pvec 0,Pvec ⟨q,by omega⟩, ?_, ?_, ?_⟩
  ·exact P64Shorten.natDegree_le_of_degree_lt_nat (hPvec_deg 0) le_rfl
  ·exact P64Shorten.natDegree_le_of_degree_lt_nat (hPvec_deg ⟨q,by omega⟩) le_rfl
  ·intro i hi
   have hmem:(i:Fin BinaryIRSProfile.domainSize)∈polynomialAgreementSet dom
     (powerBatchedWord (ℓ:=q) values z) (P z):=
    (ReedSolomon.mem_polynomialAgreementSet dom
     (powerBatchedWord (ℓ:=q) values z) (P z) i).mpr (by rw [hword];exact hmatch z hz i hi)
   have hdom_eq: ∀ h,dom.trans ⟨RingHom.id Fld,h⟩=dom:=fun _=> by ext j;rfl
   have hval_eq:(fun t j=> (RingHom.id Fld) (values t j))=values:=rfl
   rw [hdom_eq,hval_eq] at hPvec_ag
   rw [hPvec_ag] at hmem
   have hmem':=(ReedSolomon.mem_commonCurveAgreementSet dom values Pvec i).mp hmem
   have h0:=hmem' 0
   have hq':=hmem' ⟨q,by omega⟩
   simp only [values,Fin.val_zero, ↓reduceIte,show q≠0 by omega] at h0 hq'
   exact ⟨h0,hq'⟩
 have hle:(Vs.card:ℚ)≤(ex.card:ℚ):=by exact_mod_cast Finset.card_le_card hsub
 have hexcard':(ex.card:ℚ)≤ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY+1):=by
  simpa only [show BinaryIRSProfile.domainSize=N from rfl] using hexcard
 exact hle.trans (hexcard'.trans (ordinaryUnifiedPowerFactorAtOrHeight_le_pow q B H))
abbrev quotCap:ℕ:=4_999_900_000_000_000
structure Ticket where
 m:ℕ
 s:ℕ
 height:ℕ
 multiplier:ℕ
def Ticket.weight (t:Ticket):ℕ:=2*A*t.m - 1
def Ticket.degree (t:Ticket) (upper:ℕ):ℕ:=
 (3*t.weight+t.s*(upper - 3*(wY - 1)))/wY
def Ticket.resultantHeight (t:Ticket):ℕ:=3*t.height+t.s*390
def Ticket.columns (t:Ticket) (lower:ℕ):ℕ:=
 fmE wY t.weight t.s - fmE wY (t.weight - lower) (t.s - 3)
def Ticket.orderCost (t:Ticket) (k:ℕ):ℕ:=
 (t.height - 389)*(fmR t.m t.s - fmR (t.m-k) (t.s-3))
def Ticket.base (t:Ticket) (lower:ℕ):ℤ:=
 (t.columns lower:ℤ)*(t.height+1 - (t.weight/wY):ℕ) - N*fmR t.m t.s*390
def Ticket.valid (upper:ℕ) (t:Ticket):Bool:=
 decide (0<t.m∧3≤t.s∧390≤t.height∧t.weight/wY≤t.height ∧
  max (t.resultantHeight:ℚ) (arklibBoundPowQ 1 (t.degree upper) t.resultantHeight)≤quotCap)
/-- Nonnegative multipliers combine the fit-size, substitution-multiplicity,
leading-coefficient, and failed quotient-ticket inequalities. The order
cutoff is the largest ticket multiplicity, where every ticket cost saturates. -/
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
def Interval.fitCost (c:Interval) (k:ℕ):ℤ:=
 -(c.fit:ℤ)+(c.mult:ℤ)*cubicMultiplicity k
def Interval.missCost (c:Interval) (k:ℕ):ℤ:=
 (c.mult:ℤ) * ↑(leadingMultiplicity c.b k)
def Interval.leadingCost (c:Interval) (k:ℕ):ℤ:=
 (c.lead:ℤ)*leadingMultiplicity c.b k
def Interval.valid (c:Interval):Prop:=
 c.tickets.all (Ticket.valid c.upper)=true ∧
 (List.range (c.cutoff+1)).all (fun k=> decide
  (c.floor≤c.missCost k+c.leadingCost k - c.orderCost k ∧
   c.floor≤c.fitCost k+c.leadingCost k - c.orderCost k))=true ∧
 -(c.fit:ℤ)*A+(c.mult:ℤ)*(c.upper - 3*(wY-1):ℕ) +
  (c.lead:ℤ)*(c.upper - 3*(wY-1) - 2*c.b*wY:ℕ) - c.base<N*c.floor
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
  simp only [List.mem_cons,List.foldr_cons]
  rintro (rfl | hh)
  ·exact le_max_left _ _
  ·exact (ih hh).trans (le_max_right _ _)
theorem clipped_orderCost (c:Interval) (k:ℕ):
  c.orderCost (min k c.cutoff)=c.orderCost k:=by
 unfold Interval.orderCost
 congr 1
 apply List.map_congr_left
 intro t ht
 have he:t.m - min k c.cutoff=t.m - k:=by have:=le_cutoff ht;omega
 simp [Ticket.orderCost,he]
theorem sum_leadingCost {ι:Type*} [Fintype ι] (c:Interval) (k:ι→ℕ):
  (∑ i,c.leadingCost (k i)) =
   (c.lead:ℤ) * ↑(∑ i,leadingMultiplicity c.b (k i)):=by
 unfold Interval.leadingCost
 rw [Nat.cast_sum,Finset.mul_sum]
theorem sum_fitCost {ι:Type*} [Fintype ι] [DecidableEq ι] (c:Interval) (k:ι→ℕ) (fit:Finset ι):
  (∑ i,if i∈fit then c.fitCost (k i) else c.missCost (k i)) =
   -(c.fit:ℤ)*(fit.card:ℤ)+(c.mult:ℤ) * ↑(∑ i,if i∈fit then cubicMultiplicity (k i) else leadingMultiplicity c.b (k i)):=by
 classical
 have hfilter:(Finset.univ:Finset ι).filter (·∈fit)=fit:=by ext i;simp
 have step (i:ι):(if i∈fit then c.fitCost (k i) else c.missCost (k i)) =
   (if i∈fit then -(c.fit:ℤ) else 0) +
   (c.mult:ℤ)*↑(if i∈fit then cubicMultiplicity (k i) else leadingMultiplicity c.b (k i)):=by
  by_cases hi:i∈fit<;>simp only [hi,if_true,if_false,Interval.fitCost,Interval.missCost,zero_add]
 simp_rw [step]
 rw [Finset.sum_add_distrib,← Finset.sum_filter,hfilter,Finset.sum_const,nsmul_eq_mul,
  ← Finset.mul_sum,Nat.cast_sum]
 ring
theorem sum_orderCost {ι:Type*} [Fintype ι] (tickets:List Ticket) (k:ι→ℕ):
  (∑ i,(tickets.map (fun t=> (t.multiplier:ℤ)*t.orderCost (k i))).sum) =
  (tickets.map (fun t=> (t.multiplier:ℤ) * ↑(∑ i,t.orderCost (k i)))).sum:=by
 induction tickets with
 | nil=> simp
 | cons t ts ih=>
  simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih,Nat.cast_sum,Finset.mul_sum]
theorem exists_ticket {ι:Type*} [Fintype ι] [DecidableEq ι] (c:Interval) (hc:c.valid) (k:ι→ℕ) (fit:Finset ι)
  (hN:Fintype.card ι=N) (hfit:A≤fit.card)
  (hmult:(∑ i,if i∈fit then cubicMultiplicity (k i) else leadingMultiplicity c.b (k i))≤c.upper - 3*(wY-1))
  (hlead: ∑ i,leadingMultiplicity c.b (k i)≤c.upper - 3*(wY-1) - 2*c.b*wY):
  ∃ t∈c.tickets,(↑(∑ i,t.orderCost (k i)):ℤ)<t.base c.lower:=by
 classical
 by_contra! hnone
 have per (i:ι):
   c.floor≤(if i∈fit then c.fitCost (k i) else c.missCost (k i))+c.leadingCost (k i) - c.orderCost (k i):=by
  let j:=min (k i) c.cutoff
  have hj:j∈List.range (c.cutoff+1):=List.mem_range.mpr (by dsimp [j];omega)
  have h:=of_decide_eq_true (List.all_eq_true.mp hc.2.1 j hj)
  have hr:=clipped_orderCost c (k i)
  have hL:c.leadingCost j≤c.leadingCost (k i):=by
   unfold Interval.leadingCost
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   exact_mod_cast leadingMultiplicity_mono c.b (min_le_left (k i) c.cutoff)
  have hF:c.fitCost j≤c.fitCost (k i):=by
   unfold Interval.fitCost
   have hm:cubicMultiplicity j≤cubicMultiplicity (k i):=
    max_le_max (min_le_left _ _) (by dsimp [j];omega)
   have hmZ:(cubicMultiplicity j:ℤ)≤(cubicMultiplicity (k i):ℤ):=by exact_mod_cast hm
   exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmZ (Int.natCast_nonneg c.mult))
  by_cases hf:i∈fit
  ·rw [if_pos hf];change c.orderCost j=_ at hr;linarith [h.2]
  ·have hM:c.missCost j≤c.missCost (k i):=by
    unfold Interval.missCost
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast leadingMultiplicity_mono c.b (min_le_left (k i) c.cutoff)
   rw [if_neg hf]
   change c.orderCost j=_ at hr
   linarith [h.1]
 have tally:=Finset.sum_le_sum (s:=(Finset.univ:Finset ι)) (fun i _=> per i)
 rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,sum_fitCost,sum_leadingCost] at tally
 simp only [Finset.sum_const,Finset.card_univ,hN,nsmul_eq_mul] at tally
 change (N:ℤ)*c.floor≤_ at tally
 have hcost:c.base ≤ ∑ i:ι,c.orderCost (k i):=by
  unfold Interval.base Interval.orderCost
  rw [sum_orderCost]
  generalize c.tickets=ts at *
  induction ts with
  | nil=> simp
  | cons t ts ih=>
   simp only [List.map_cons,List.sum_cons]
   exact add_le_add (mul_le_mul_of_nonneg_left (hnone t (by simp)) (by positivity))
    (ih fun v hv=> hnone v (by simp [hv]))
 have ha: -(c.fit:ℤ)*(fit.card:ℤ) ≤ -(c.fit:ℤ)*A:=
  mul_le_mul_of_nonpos_left (by exact_mod_cast hfit) (neg_nonpos.mpr (Int.natCast_nonneg _))
 have hb:(c.mult:ℤ)*↑(∑ i,if i∈fit then cubicMultiplicity (k i) else leadingMultiplicity c.b (k i)) ≤
   (c.mult:ℤ)*(c.upper-3*(wY-1):ℕ):=
  mul_le_mul_of_nonneg_left (by exact_mod_cast hmult) (by positivity)
 have hd:(c.lead:ℤ)*↑(∑ i,leadingMultiplicity c.b (k i)) ≤
   (c.lead:ℤ)*(c.upper-3*(wY-1)-2*c.b*wY:ℕ):=
  mul_le_mul_of_nonneg_left (by exact_mod_cast hlead) (by positivity)
 linarith [hc.2.2]
def interval0:Interval:=⟨4,11534322,12297523,0,0,5555555555556246,-306944444167283728,[⟨12,3,1287753,539431306⟩]⟩
theorem interval0_ok:interval0.valid:=by decide +kernel
def interval1:Interval:=⟨4,12297524,12869997,0,104,5555555555556175,-306944444218708660,[⟨12,3,1267704,547965142⟩]⟩
theorem interval1_ok:interval1.valid:=by decide +kernel
def interval2:Interval:=⟨4,12869998,13319224,5999999999972566,999999999995454,4000000000007270,-308999999981781408,[⟨10,3,1448056,690766592⟩]⟩
theorem interval2_ok:interval2.valid:=by decide +kernel
def interval3:Interval:=⟨4,13319225,13679186,9375000000011170,1562500000001857,3124999999998070,-310937499908123549,[⟨8,3,1688213,925748182⟩]⟩
theorem interval3_ok:interval3.valid:=by decide +kernel
def interval4:Interval:=⟨4,13679187,14085207,20312499999997080,3124999999999575,0,-314062499869020225,[⟨8,3,1670894,935345898⟩]⟩
theorem interval4_ok:interval4.valid:=by decide +kernel
def interval5:Interval:=⟨4,14085208,14611307,20000000000000080,3076923076923106,0,-313846153815548886,[⟨7,3,1780486,432128569⟩,⟨9,3,1515425,507731017⟩]⟩
theorem interval5_ok:interval5.valid:=by decide +kernel
def interval6:Interval:=⟨4,14611308,15325578,14285714285715,2040816326531,0,-316326440103308,[⟨7,3,1742392,1171534⟩]⟩
theorem interval6_ok:interval6.valid:=by decide +kernel
def interval7:Interval:=⟨4,15325579,16397072,14285714285705912,2040816326529482,0,-316326530619892290,[⟨7,3,1688213,1209140483⟩]⟩
theorem interval7_ok:interval7.valid:=by decide +kernel
def interval8:Interval:=⟨4,16397073,18004496,14285714285714048,2040816326530562,0,-316326530717746824,[⟨7,3,1621004,1259285103⟩]⟩
theorem interval8_ok:interval8.valid:=by decide +kernel
def interval9:Interval:=⟨4,18004497,20700133,0,0,0,-386063956365,[⟨6,4,1398194,1987⟩]⟩
theorem interval9_ok:interval9.valid:=by decide +kernel
def interval10:Interval:=⟨5,13631472,13831902,0,0,5000000000000,-314000033738716,[⟨10,3,1422755,703054⟩]⟩
theorem interval10_ok:interval10.valid:=by decide +kernel
def interval11:Interval:=⟨5,13831903,14003048,0,0,4938271604941,-314814881528662,[⟨9,3,1529658,807293⟩]⟩
theorem interval11_ok:interval11.valid:=by decide +kernel
def interval12:Interval:=⟨5,14003049,14152837,0,0,4938271604939,-314814881528664,[⟨9,3,1529658,807293⟩]⟩
theorem interval12_ok:interval12.valid:=by decide +kernel
def interval13:Interval:=⟨5,14152838,14268771,0,0,4938271604938070,-314814814987112202,[⟨9,3,1529658,807292832⟩]⟩
theorem interval13_ok:interval13.valid:=by decide +kernel
def interval14:Interval:=⟨5,14268772,14355711,0,0,4938271604938632,-314814814802143380,[⟨9,3,1515425,814876941⟩]⟩
theorem interval14_ok:interval14.valid:=by decide +kernel
def interval15:Interval:=⟨5,14355712,14432667,9876543209884804,1234567901235457,2469135802467126,-316049382703379985,[⟨9,3,1515425,814876941⟩]⟩
theorem interval15_ok:interval15.valid:=by decide +kernel
def interval16:Interval:=⟨5,14432668,14509641,9876543209876,1234567901234,2469135802469,-316049406122458,[⟨9,3,1515425,814877⟩]⟩
theorem interval16_ok:interval16.valid:=by decide +kernel
def interval17:Interval:=⟨5,14509642,14586634,9876543209872360,1234567901234056,2469135802469762,-316049382703377348,[⟨9,3,1515425,814876941⟩]⟩
theorem interval17_ok:interval17.valid:=by decide +kernel
def interval18:Interval:=⟨5,14586635,14670086,16326530612348708,2040816326542229,0,-318367346851027355,[⟨7,3,1780486,1146463550⟩]⟩
theorem interval18_ok:interval18.valid:=by decide +kernel
def interval19:Interval:=⟨5,14670087,14795290,16326530612192842,2040816326524784,0,-318367346850993604,[⟨7,3,1780486,1146463550⟩]⟩
theorem interval19_ok:interval19.valid:=by decide +kernel
def interval20:Interval:=⟨5,14795291,14983087,16326530612249,2040816326531,0,-318367364101586,[⟨7,3,1761233,1158999⟩]⟩
theorem interval20_ok:interval20.valid:=by decide +kernel
def interval21:Interval:=⟨5,14983088,15264844,16326530612244986,2040816326530577,0,-318367346854000107,[⟨7,3,1761233,1158998938⟩]⟩
theorem interval21_ok:interval21.valid:=by decide +kernel
def interval22:Interval:=⟨5,15264845,15687626,19531250000000176,2343750000000024,0,-318749999989678212,[⟨8,3,1589367,983336459⟩]⟩
theorem interval22_ok:interval22.valid:=by decide +kernel
def interval23:Interval:=⟨5,15687627,16321738,16326530612244886,2040816326530610,0,-318367347059235150,[⟨7,3,1705894,1196605303⟩]⟩
theorem interval23_ok:interval23.valid:=by decide +kernel
def interval24:Interval:=⟨5,16321739,17272984,16326530612245200,2040816326530654,0,-318367347058529434,[⟨7,3,1653926,1234212677⟩]⟩
theorem interval24_ok:interval24.valid:=by decide +kernel
def interval25:Interval:=⟨5,17272985,20700133,0,0,0,-386063956365,[⟨6,4,1398194,1987⟩]⟩
theorem interval25_ok:interval25.valid:=by decide +kernel
def interval26:Interval:=⟨0,3145722,6221598,0,6632653061224,0,-281122539427428,[⟨14,3,1287753,396317⟩]⟩
theorem interval26_ok:interval26.valid:=by decide +kernel
def interval27:Interval:=⟨0,6221599,8442050,0,6944444444444,0,-279861067950542,[⟨12,3,1410434,492498⟩]⟩
theorem interval27_ok:interval27.valid:=by decide +kernel
def interval28:Interval:=⟨0,8442051,10655730,0,3125000000000000,0,-291319444219328418,[⟨12,3,1329815,522364121⟩]⟩
theorem interval28_ok:interval28.valid:=by decide +kernel
def interval29:Interval:=⟨0,10655731,13839172,0,2777777777778,0,-293055448797330,[⟨12,3,1238774,560766⟩]⟩
theorem interval29_ok:interval29.valid:=by decide +kernel
def interval30:Interval:=⟨0,13839173,18580827,0,2469135802469124,0,-297530864319124244,[⟨9,3,1363209,905892122⟩]⟩
theorem interval30_ok:interval30.valid:=by decide +kernel
def interval31:Interval:=⟨0,18580828,20700133,0,52080856124,0,-401310728764,[⟨29,27,230445,517⟩]⟩
theorem interval31_ok:interval31.valid:=by decide +kernel
def interval32:Interval:=⟨1,5242872,7723853,0,0,6508875739645,-287573751500057,[⟨13,3,1329815,445091⟩]⟩
theorem interval32_ok:interval32.valid:=by decide +kernel
def interval33:Interval:=⟨1,7723854,9507045,0,0,5612244897959145,-289285714362788565,[⟨14,3,1202194,424531502⟩]⟩
theorem interval33_ok:interval33.valid:=by decide +kernel
def interval34:Interval:=⟨1,9507046,10959753,5917159763313787,2958579881656918,0,-297633136163982126,[⟨13,3,1238774,477812616⟩]⟩
theorem interval34_ok:interval34.valid:=by decide +kernel
def interval35:Interval:=⟨1,10959754,13060155,5325443786982,2662721893491,0,-298520688941679,[⟨13,3,1184702,499628⟩]⟩
theorem interval35_ok:interval35.valid:=by decide +kernel
def interval36:Interval:=⟨1,13060156,16160363,5999999999999976,2999999999999988,0,-298999999982806244,[⟨10,3,1351893,739916419⟩]⟩
theorem interval36_ok:interval36.valid:=by decide +kernel
def interval37:Interval:=⟨1,16160364,20700133,4938271605,2469135802,0,-302335599131,[⟨9,3,1298017,951⟩]⟩
theorem interval37_ok:interval37.valid:=by decide +kernel
def interval38:Interval:=⟨2,7340022,9233167,1,0,6508875739645,-294082986766564,[⟨13,3,1287753,459634⟩]⟩
theorem interval38_ok:interval38.valid:=by decide +kernel
def interval39:Interval:=⟨2,9233168,10625311,0,0,5917159763314,-294674811382738,[⟨13,3,1248270,474177⟩]⟩
theorem interval39_ok:interval39.valid:=by decide +kernel
def interval40:Interval:=⟨2,10625312,11647575,2999999999999628,999999999999879,5000000000000136,-295999999892119047,[⟨10,3,1515425,660050322⟩]⟩
theorem interval40_ok:interval40.valid:=by decide +kernel
def interval41:Interval:=⟨2,11647576,12853351,11111111111111394,2777777777777850,0,-304166666440930804,[⟨12,3,1267704,547965142⟩]⟩
theorem interval41_ok:interval41.valid:=by decide +kernel
def interval42:Interval:=⟨2,12853352,14647666,12000000000000,3000000000000,0,-305000069342190,[⟨10,3,1398324,715341⟩]⟩
theorem interval42_ok:interval42.valid:=by decide +kernel
def interval43:Interval:=⟨2,14647667,17377978,10000000000011466,2500000000002020,0,-306500000068483543,[⟨10,3,1308446,764492679⟩]⟩
theorem interval43_ok:interval43.valid:=by decide +kernel
def interval44:Interval:=⟨2,17377979,20700133,37037037037,9259259259,0,-451112733252,[⟨9,6,927711,1331⟩]⟩
theorem interval44_ok:interval44.valid:=by decide +kernel
def interval45:Interval:=⟨3,9437172,10768153,0,0,5917159763314700,-300591715820194540,[⟨13,3,1248270,474176605⟩]⟩
theorem interval45_ok:interval45.valid:=by decide +kernel
def interval46:Interval:=⟨3,10768154,11722785,1812,0,5555555555555515,-301388889137321182,[⟨12,3,1298017,535164504⟩]⟩
theorem interval46_ok:interval46.valid:=by decide +kernel
def interval47:Interval:=⟨3,11722786,12438868,0,0,5555555555556568,-301388888712073094,[⟨12,3,1277650,543698151⟩]⟩
theorem interval47_ok:interval47.valid:=by decide +kernel
def interval48:Interval:=⟨3,12438869,13062425,4999999999999827,999999999999971,4000000000000042,-303999999861671586,[⟨10,3,1461046,684623426⟩]⟩
theorem interval48_ok:interval48.valid:=by decide +kernel
def interval49:Interval:=⟨3,13062426,13905372,17187500000000,3125000000000,0,-310937534794650,[⟨8,3,1670894,935346⟩]⟩
theorem interval49_ok:interval49.valid:=by decide +kernel
def interval50:Interval:=⟨3,13905373,15059039,17283950617283982,3086419753086454,0,-310493827040001712,[⟨9,3,1487739,830045316⟩]⟩
theorem interval50_ok:interval50.valid:=by decide +kernel
def interval51:Interval:=⟨3,15059040,16787716,14062500000000014,2343750000000003,0,-313281249971295793,[⟨8,3,1544161,1012131325⟩]⟩
theorem interval51_ok:interval51.valid:=by decide +kernel
def interval52:Interval:=⟨3,16787717,20700133,0,0,0,-386063956365,[⟨6,4,1398194,1987⟩]⟩
theorem interval52_ok:interval52.valid:=by decide +kernel
def interval53:Interval:=⟨6,15728622,15853400,21093749999998,2343750000000,781250000001,-320312580487809,[⟨8,3,1574007,992935⟩]⟩
theorem interval53_ok:interval53.valid:=by decide +kernel
def interval54:Interval:=⟨6,15853401,15978208,21093749999996248,2343749999999638,781250000001489,-320312500030294151,[⟨8,3,1574007,992934753⟩]⟩
theorem interval54_ok:interval54.valid:=by decide +kernel
def interval55:Interval:=⟨6,15978209,16139135,18367346938748348,2040816326527514,0,-320408163385768856,[⟨7,3,1705894,1196605303⟩]⟩
theorem interval55_ok:interval55.valid:=by decide +kernel
def interval56:Interval:=⟨6,16139136,16380535,18367346938770980,2040816326530012,0,-320408163272950724,[⟨7,3,1688213,1209140483⟩]⟩
theorem interval56_ok:interval56.valid:=by decide +kernel
def interval57:Interval:=⟨6,16380536,16742672,18367346938779148,2040816326531060,0,-320408163147237353,[⟨7,3,1670894,1221676275⟩]⟩
theorem interval57_ok:interval57.valid:=by decide +kernel
def interval58:Interval:=⟨6,16742673,20700133,0,0,0,-386063956365,[⟨6,4,1398194,1987⟩]⟩
theorem interval58_ok:interval58.valid:=by decide +kernel
def interval59:Interval:=⟨7,17825772,20700133,0,0,0,-386063956365,[⟨6,4,1398194,1987⟩]⟩
theorem interval59_ok:interval59.valid:=by decide +kernel
def interval60:Interval:=⟨8,19922922,20700133,0,0,0,-391865155968,[⟨7,4,1297887,1573⟩]⟩
theorem interval60_ok:interval60.valid:=by decide +kernel

theorem interval_cover (b W:ℕ) (hb:b≤8)
  (hlo:(3+2*b)*wY-3≤W) (hhi:W≤20700133):
  ∃ c:Interval,c.valid∧c.b=b∧c.lower≤W∧W≤c.upper:=by
 norm_num [wY] at hlo
 interval_cases b
 ·by_cases split10655730:W≤10655730
  ·by_cases split6221598:W≤6221598
   ·exact ⟨interval26,interval26_ok,rfl,by change 3145722≤W; omega,by change W≤6221598; omega⟩
   ·by_cases split8442050:W≤8442050
    ·exact ⟨interval27,interval27_ok,rfl,by change 6221599≤W; omega,by change W≤8442050; omega⟩
    ·exact ⟨interval28,interval28_ok,rfl,by change 8442051≤W; omega,by change W≤10655730; omega⟩
  ·by_cases split13839172:W≤13839172
   ·exact ⟨interval29,interval29_ok,rfl,by change 10655731≤W; omega,by change W≤13839172; omega⟩
   ·by_cases split18580827:W≤18580827
    ·exact ⟨interval30,interval30_ok,rfl,by change 13839173≤W; omega,by change W≤18580827; omega⟩
    ·exact ⟨interval31,interval31_ok,rfl,by change 18580828≤W; omega,by change W≤20700133; omega⟩
 ·by_cases split10959753:W≤10959753
  ·by_cases split7723853:W≤7723853
   ·exact ⟨interval32,interval32_ok,rfl,by change 5242872≤W; omega,by change W≤7723853; omega⟩
   ·by_cases split9507045:W≤9507045
    ·exact ⟨interval33,interval33_ok,rfl,by change 7723854≤W; omega,by change W≤9507045; omega⟩
    ·exact ⟨interval34,interval34_ok,rfl,by change 9507046≤W; omega,by change W≤10959753; omega⟩
  ·by_cases split13060155:W≤13060155
   ·exact ⟨interval35,interval35_ok,rfl,by change 10959754≤W; omega,by change W≤13060155; omega⟩
   ·by_cases split16160363:W≤16160363
    ·exact ⟨interval36,interval36_ok,rfl,by change 13060156≤W; omega,by change W≤16160363; omega⟩
    ·exact ⟨interval37,interval37_ok,rfl,by change 16160364≤W; omega,by change W≤20700133; omega⟩
 ·by_cases split11647575:W≤11647575
  ·by_cases split9233167:W≤9233167
   ·exact ⟨interval38,interval38_ok,rfl,by change 7340022≤W; omega,by change W≤9233167; omega⟩
   ·by_cases split10625311:W≤10625311
    ·exact ⟨interval39,interval39_ok,rfl,by change 9233168≤W; omega,by change W≤10625311; omega⟩
    ·exact ⟨interval40,interval40_ok,rfl,by change 10625312≤W; omega,by change W≤11647575; omega⟩
  ·by_cases split14647666:W≤14647666
   ·by_cases split12853351:W≤12853351
    ·exact ⟨interval41,interval41_ok,rfl,by change 11647576≤W; omega,by change W≤12853351; omega⟩
    ·exact ⟨interval42,interval42_ok,rfl,by change 12853352≤W; omega,by change W≤14647666; omega⟩
   ·by_cases split17377978:W≤17377978
    ·exact ⟨interval43,interval43_ok,rfl,by change 14647667≤W; omega,by change W≤17377978; omega⟩
    ·exact ⟨interval44,interval44_ok,rfl,by change 17377979≤W; omega,by change W≤20700133; omega⟩
 ·by_cases split13062425:W≤13062425
  ·by_cases split11722785:W≤11722785
   ·by_cases split10768153:W≤10768153
    ·exact ⟨interval45,interval45_ok,rfl,by change 9437172≤W; omega,by change W≤10768153; omega⟩
    ·exact ⟨interval46,interval46_ok,rfl,by change 10768154≤W; omega,by change W≤11722785; omega⟩
   ·by_cases split12438868:W≤12438868
    ·exact ⟨interval47,interval47_ok,rfl,by change 11722786≤W; omega,by change W≤12438868; omega⟩
    ·exact ⟨interval48,interval48_ok,rfl,by change 12438869≤W; omega,by change W≤13062425; omega⟩
  ·by_cases split15059039:W≤15059039
   ·by_cases split13905372:W≤13905372
    ·exact ⟨interval49,interval49_ok,rfl,by change 13062426≤W; omega,by change W≤13905372; omega⟩
    ·exact ⟨interval50,interval50_ok,rfl,by change 13905373≤W; omega,by change W≤15059039; omega⟩
   ·by_cases split16787716:W≤16787716
    ·exact ⟨interval51,interval51_ok,rfl,by change 15059040≤W; omega,by change W≤16787716; omega⟩
    ·exact ⟨interval52,interval52_ok,rfl,by change 16787717≤W; omega,by change W≤20700133; omega⟩
 ·by_cases split14085207:W≤14085207
  ·by_cases split12869997:W≤12869997
   ·by_cases split12297523:W≤12297523
    ·exact ⟨interval0,interval0_ok,rfl,by change 11534322≤W; omega,by change W≤12297523; omega⟩
    ·exact ⟨interval1,interval1_ok,rfl,by change 12297524≤W; omega,by change W≤12869997; omega⟩
   ·by_cases split13319224:W≤13319224
    ·exact ⟨interval2,interval2_ok,rfl,by change 12869998≤W; omega,by change W≤13319224; omega⟩
    ·by_cases split13679186:W≤13679186
     ·exact ⟨interval3,interval3_ok,rfl,by change 13319225≤W; omega,by change W≤13679186; omega⟩
     ·exact ⟨interval4,interval4_ok,rfl,by change 13679187≤W; omega,by change W≤14085207; omega⟩
  ·by_cases split15325578:W≤15325578
   ·by_cases split14611307:W≤14611307
    ·exact ⟨interval5,interval5_ok,rfl,by change 14085208≤W; omega,by change W≤14611307; omega⟩
    ·exact ⟨interval6,interval6_ok,rfl,by change 14611308≤W; omega,by change W≤15325578; omega⟩
   ·by_cases split16397072:W≤16397072
    ·exact ⟨interval7,interval7_ok,rfl,by change 15325579≤W; omega,by change W≤16397072; omega⟩
    ·by_cases split18004496:W≤18004496
     ·exact ⟨interval8,interval8_ok,rfl,by change 16397073≤W; omega,by change W≤18004496; omega⟩
     ·exact ⟨interval9,interval9_ok,rfl,by change 18004497≤W; omega,by change W≤20700133; omega⟩
 ·by_cases split14586634:W≤14586634
  ·by_cases split14268771:W≤14268771
   ·by_cases split14003048:W≤14003048
    ·by_cases split13831902:W≤13831902
     ·exact ⟨interval10,interval10_ok,rfl,by change 13631472≤W; omega,by change W≤13831902; omega⟩
     ·exact ⟨interval11,interval11_ok,rfl,by change 13831903≤W; omega,by change W≤14003048; omega⟩
    ·by_cases split14152837:W≤14152837
     ·exact ⟨interval12,interval12_ok,rfl,by change 14003049≤W; omega,by change W≤14152837; omega⟩
     ·exact ⟨interval13,interval13_ok,rfl,by change 14152838≤W; omega,by change W≤14268771; omega⟩
   ·by_cases split14432667:W≤14432667
    ·by_cases split14355711:W≤14355711
     ·exact ⟨interval14,interval14_ok,rfl,by change 14268772≤W; omega,by change W≤14355711; omega⟩
     ·exact ⟨interval15,interval15_ok,rfl,by change 14355712≤W; omega,by change W≤14432667; omega⟩
    ·by_cases split14509641:W≤14509641
     ·exact ⟨interval16,interval16_ok,rfl,by change 14432668≤W; omega,by change W≤14509641; omega⟩
     ·exact ⟨interval17,interval17_ok,rfl,by change 14509642≤W; omega,by change W≤14586634; omega⟩
  ·by_cases split15264844:W≤15264844
   ·by_cases split14795290:W≤14795290
    ·by_cases split14670086:W≤14670086
     ·exact ⟨interval18,interval18_ok,rfl,by change 14586635≤W; omega,by change W≤14670086; omega⟩
     ·exact ⟨interval19,interval19_ok,rfl,by change 14670087≤W; omega,by change W≤14795290; omega⟩
    ·by_cases split14983087:W≤14983087
     ·exact ⟨interval20,interval20_ok,rfl,by change 14795291≤W; omega,by change W≤14983087; omega⟩
     ·exact ⟨interval21,interval21_ok,rfl,by change 14983088≤W; omega,by change W≤15264844; omega⟩
   ·by_cases split16321738:W≤16321738
    ·by_cases split15687626:W≤15687626
     ·exact ⟨interval22,interval22_ok,rfl,by change 15264845≤W; omega,by change W≤15687626; omega⟩
     ·exact ⟨interval23,interval23_ok,rfl,by change 15687627≤W; omega,by change W≤16321738; omega⟩
    ·by_cases split17272984:W≤17272984
     ·exact ⟨interval24,interval24_ok,rfl,by change 16321739≤W; omega,by change W≤17272984; omega⟩
     ·exact ⟨interval25,interval25_ok,rfl,by change 17272985≤W; omega,by change W≤20700133; omega⟩
 ·by_cases split16139135:W≤16139135
  ·by_cases split15853400:W≤15853400
   ·exact ⟨interval53,interval53_ok,rfl,by change 15728622≤W; omega,by change W≤15853400; omega⟩
   ·by_cases split15978208:W≤15978208
    ·exact ⟨interval54,interval54_ok,rfl,by change 15853401≤W; omega,by change W≤15978208; omega⟩
    ·exact ⟨interval55,interval55_ok,rfl,by change 15978209≤W; omega,by change W≤16139135; omega⟩
  ·by_cases split16380535:W≤16380535
   ·exact ⟨interval56,interval56_ok,rfl,by change 16139136≤W; omega,by change W≤16380535; omega⟩
   ·by_cases split16742672:W≤16742672
    ·exact ⟨interval57,interval57_ok,rfl,by change 16380536≤W; omega,by change W≤16742672; omega⟩
    ·exact ⟨interval58,interval58_ok,rfl,by change 16742673≤W; omega,by change W≤20700133; omega⟩
 ·exact ⟨interval59,interval59_ok,rfl,by change 17825772≤W; omega,by change W≤20700133; omega⟩
 ·exact ⟨interval60,interval60_ok,rfl,by change 19922922≤W; omega,by change W≤20700133; omega⟩

theorem quotient_surplus {ι:Type*} [Fintype ι] (t:Ticket) {lower upper W:ℕ} {k:ι→ℕ}
  (ht:t.valid upper=true) (hlo:lower≤W) (hN:Fintype.card ι=N)
  (h:(↑(∑ i,t.orderCost (k i)):ℤ)<t.base lower):
  let V:=varsKerDExact wY t.weight t.s - varsKerDExact wY (t.weight-W) (t.s-3)
  N*rankKerD t.m t.s*(t.height+1)+V*(t.weight/wY) <
   V*(t.height+1)+(∑ i:ι,rankKerD (t.m - min (k i) t.m) (t.s-3))*(t.height-390+1):=by
 classical
 dsimp only
 unfold Ticket.valid at ht
 obtain ⟨_,_,hH,hwidth,_⟩:=of_decide_eq_true ht
 let R:=rankKerD t.m t.s
 let V:=varsKerDExact wY t.weight t.s - varsKerDExact wY (t.weight-W) (t.s-3)
 let U:= ∑ i:ι,rankKerD (t.m - min (k i) t.m) (t.s-3)
 let cost:=t.height - 390+1
 have hcost:t.height - 389=cost:=by dsimp [cost];omega
 have hV:t.columns lower≤V:=by
  unfold Ticket.columns V
  rw [← fmE_eq,← fmE_eq]
  exact Nat.sub_le_sub_left
   (B6401QuotBridge.varsKerDExact_mono_W wY (t.s-3) (by decide) (by omega)) _
 have hsum:(↑(∑ i,t.orderCost (k i)):ℤ)=(cost:ℤ)*(N*(R:ℤ)-(U:ℤ)):=by
  have heq (i:ι):t.m - min (k i) t.m=t.m - k i:=by omega
  have hr (i:ι):rankKerD (t.m-k i) (t.s-3)≤R:=
   (rankKerD_mono_left _ (Nat.sub_le _ _)).trans (rankKerD_mono_right _ (Nat.sub_le _ _))
  rw [Nat.cast_sum]
  calc
   _ = ∑ i:ι,(cost:ℤ)*((R:ℤ) - ↑(rankKerD (t.m-min (k i) t.m) (t.s-3))):=by
    apply Finset.sum_congr rfl
    intro i _
    rw [Ticket.orderCost,hcost,← fmR_eq,← fmR_eq,Nat.cast_mul,Nat.cast_sub (hr i),heq]
   _=_:=by
    have hconst:(∑ _:ι,(R:ℤ))=(N:ℤ)*(R:ℤ):=by
     rw [Finset.sum_const,Finset.card_univ,hN,nsmul_eq_mul]<;>rfl
    have hcast:(U:ℤ) = ∑ i:ι,(rankKerD (t.m-min (k i) t.m) (t.s-3):ℤ):=
     Nat.cast_sum _ _
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,hconst,hcast]
 have hbase:t.base lower≤(V:ℤ)*↑(t.height+1-t.weight/wY) - N*(R:ℤ)*390:=by
  unfold Ticket.base
  rw [← fmR_eq]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hV) (by positivity)) _
 rw [hsum] at h
 have he:(↑(t.height+1-t.weight/wY):ℤ)=(t.height:ℤ)+1-(t.weight/wY:ℕ):=by
  rw [Nat.cast_sub (by omega)]
  push_cast<;>rfl
 rw [he] at hbase
 have hd:(cost:ℤ)+390=(t.height:ℤ)+1:=by
  change (↑(t.height - 390):ℤ)+1+390=(t.height:ℤ)+1
  rw [Nat.cast_sub hH]
  ring
 have hbase':t.base lower≤(V:ℤ)*((cost:ℤ)+390-(t.weight/wY:ℕ)) - N*(R:ℤ)*390:=by
  rw [hd]
  exact hbase
 change N*R*(t.height+1)+V*(t.weight/wY)<V*(t.height+1)+U*cost
 have hfin:(N:ℤ)*(R:ℤ)*((t.height:ℤ)+1)+(V:ℤ)*(t.weight/wY:ℕ) <
   (V:ℤ)*((t.height:ℤ)+1)+(U:ℤ)*(cost:ℤ):=by
  let common:ℤ:=(N:ℤ)*(R:ℤ)*390+(V:ℤ)*(t.weight/wY:ℕ)+(U:ℤ)*(cost:ℤ)
  have hs:(cost:ℤ)*(N*(R:ℤ)-(U:ℤ))+common <
    (V:ℤ)*((cost:ℤ)+390-(t.weight/wY:ℕ)) - N*(R:ℤ)*390+common:=
   add_lt_add_of_lt_of_le (lt_of_lt_of_le h hbase') le_rfl
  rw [← hd]
  convert hs using 1<;>dsimp [common]<;>ring
 exact_mod_cast hfin
end
section
open B6407HybridP64 (linePow linePow_natDegree_le eval_linePow)
open P64Cofactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => BiPoly (Polynomial Fld)
private theorem clean_card_of_ticket (u₀ u₁:Idx→Fld) {W:ℕ}
  (f:KerDIdx wY W 3→Polynomial Fld)
  (F:ContactPoly (Polynomial Fld)) (hF:F = ∑ e,cC (f e)*kerDBasisPoly e.1)
  (hirr:Irreducible F) (hD:F.natDegree=3)
  (hW:wdeg wY F=W) (hZ:wYZ 1 F≤390)
  (k:Idx→ℕ)
  (hk: ∀ i:Idx,let L:= ∑ e,locC (f e) *
    kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ 1 i) e.1
   twOrdGE L (k i)∧∃ p q,p+q=k i∧twCoeff L p q≠0)
  (c:Interval) (t:Ticket) (ht:t.valid c.upper=true)
  (hlo:c.lower≤W) (hhi:W≤c.upper) (hWmin:3*(wY-1)≤W)
  (hs:(↑(∑ i,t.orderCost (k i)):ℤ)<t.base c.lower)
  (S:Finset Fld) (P:Fld→Fld[X]) (Az:Fld→Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree≤wY)
  (hfit: ∀ z∈S,A≤(Az z).card)
  (hmatch: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (hbad: ∀ z∈S,BadOn6410 u₀ u₁ (Az z))
  (hvan: ∀ z∈S,evalContact (evalZContact F z) (P z)=0):
  (S.card:ℚ)≤quotCap:=by
 classical
 have ht':=ht
 unfold Ticket.valid at ht'
 obtain ⟨hm,hdeg,hH,hwidth,hcap⟩:=of_decide_eq_true ht'
 have hN:Fintype.card Idx=N:=BinaryIRSProfile.card_index
 have hsur:=quotient_surplus t ht hlo hN hs
 let k' (i:Idx):=min (k i) t.m
 have hex: ∀ i:Idx,
   let L:= ∑ e,locC (f e) *
    kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ 1 i) e.1
   k' i≤t.m∧(k' i<t.m→twOrdGE L (k' i) ∧
    ∃ p q,p+q=k' i∧twCoeff L p q≠0):=by
  intro i
  refine ⟨min_le_right _ _,fun h=> ?_⟩
  have he:k' i=k i:=by dsimp [k'] at *;omega
  simpa only [he] using hk i
 rw [← hN] at hsur
 obtain ⟨G,hGne,_,hGdeg,hGW,_,hGZ,hndvd,hGvan,_⟩:=
  B6401QuotBridge.exists_quotient_contact_interpolant_wtd_any
   (dy:=1) (d:=3) (D_ZF:=390) (W_F:=W)
   (m:=t.m) (W:=t.weight) (s:=t.s) (D_Z':=t.height)
   BinaryIRSProfile.domain (linePow u₀ u₁ 1) (by decide) hdeg hH
   (by simpa using hwidth) (linePow_natDegree_le u₀ u₁ 1)
   f (hF ▸ hZ) (hF ▸ hirr.ne_zero) (hF ▸ hD) (hF ▸ hW) k' hex (by simpa using hsur)
 let Φ:=Polynomial.resultant F G 3 t.s
 have hΦ:Φ≠0:=resultant_ne_zero_of_not_dvd F G 3 t.s
  (B6401Main.irreducible_liftCRat_of_irred hirr (by omega)) hD (by decide) hGdeg hGne
  (by
   intro hdvd
   apply hndvd
   rwa [← hF])
 have hΦW:=weightedSupportDegree_resultant_le F G wY W t.weight 3 t.s hW.le hGW hWmin
 have hB:Φ.natDegree≤t.degree c.upper:=by
  apply (natDegree_le_weightedSupportDegree_div Φ wY (by decide)).trans
  apply Nat.div_le_div_right
  exact hΦW.trans (Nat.add_le_add_left (Nat.mul_le_mul_left t.s (Nat.sub_le_sub_right hhi _)) _)
 have hHZ: ∀ j a,((Φ.coeff j).coeff a).natDegree≤t.resultantHeight:=
  degZ_resultant_le F G 3 t.s 390 t.height (natDegree_Z_le_of_wYZ hZ) hGZ
 have hΦvan: ∀ z∈S,triEval Φ z (P z)=0:=by
  intro z hz
  have onG:evalContact (evalZContact G z) (P z)=0:=by
   apply hGvan A (by unfold Ticket.weight A;have hpos:1≤2*1478581*t.m:=Nat.le_trans (by decide) (Nat.mul_le_mul_left (2*1478581) hm);omega) z (P z) (hP z hz) (Az z) (hfit z hz)
   ·intro i hi;rw [eval_linePow,pow_one];exact hmatch z hz i hi
   ·exact hF ▸ hvan z hz
  exact triEval_resultant_eq_zero F G 3 t.s hD.le hGdeg (by omega) z (P z) (hvan z hz) onG
 exact (card_le_of_biPoly_pow u₀ u₁ 1 le_rfl Φ (t.degree c.upper) t.resultantHeight hΦ hB hHZ
  S P Az hP hΦvan hfit (by simpa only [pow_one] using hmatch) hbad).trans hcap
/-- The degree-three bound uses the leading slope coefficient for the
interpolation budget. No resultant of two slope coefficients is needed. -/
theorem cubic
  (u₀ u₁:Idx→Fld) (F:ContactPoly (Polynomial Fld))
  (hirr:Irreducible F) (hD:contactDeriv F=0)
  (hdeg:F.natDegree=3) (hW:wdeg wY F≤20700133) (hZ:wYZ 1 F≤390)
  (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧BadOn6410 u₀ u₁ (Az z))
  (hmatch: ∀ z∈S,∀ i,i∈Az z ↔
   (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (hvan: ∀ z∈S,evalContact (evalZContact F z) (P z)=0):
  S.card≤5_000_000_000_000_000:=by
 let W:=wdeg wY F
 let f3:=F.coeff 3
 have hf3:f3≠0:=by
  have h1:f3=F.leadingCoeff:=by
   dsimp only [f3]
   rw [← hdeg,Polynomial.coeff_natDegree]
  rw [h1]
  exact Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
 have:CharP (Polynomial Fld) 2:=Polynomial.charP
 have:CharP (Polynomial (Polynomial Fld)) 2:=Polynomial.charP
 have hf3_deriv:f3.derivative=0:=by
  have h:=congrArg (fun p:ContactPoly (Polynomial Fld)=> p.coeff 4) hD
  rw [coeff_contactDeriv,Polynomial.coeff_zero,
    Polynomial.coeff_eq_zero_of_natDegree_lt (p:=F) (by omega)] at h
  have hz:dXBi (0:BiPoly (Polynomial Fld))=0:=B6401FactorBound.dXBi_zero
  simpa [f3,hz] using h
 obtain ⟨b,hb⟩:=even_natDegree_of_derivative_zero (R:=Polynomial (Polynomial Fld)) hf3 hf3_deriv
 have hdb:f3.natDegree=2*b:=by omega
 have hweight:=wdegBiDom_coeff_le_of_wdeg (W:=W) (le_refl (wdeg wY F)) 3 hf3
 have hY:=wdegBiDom_ge_natDegree_mul wY f3 hf3
 have hw:wY=1048575:=rfl
 have hlo:(3+2*b)*wY-3≤W:=by
  dsimp only [f3] at hY hdb
  rw [hw] at hweight hY ⊢
  rw [hdb] at hY
  omega
 have hb8:b≤8:=by
  change W≤20700133 at hW
  rw [hw] at hlo
  omega
 have hdeg3:f3.natDegree≤16:=by omega
 have hheight: ∀ j i,((f3.coeff j).coeff i).natDegree≤390:=
  natDegree_Z_le_of_wYZ hZ 3
 classical
 let S_f3:=S.filter fun z=> triEval f3 z (P z)=0
 let S_d3:=S.filter fun z=> ¬ (evalZBiPoly f3 z≠0 ∧
  (evalZBiPoly f3 z).natDegree=f3.natDegree)
 let clean:=S.filter fun z=> triEval f3 z (P z)≠0 ∧
  (evalZBiPoly f3 z≠0∧(evalZBiPoly f3 z).natDegree=f3.natDegree)
 have liftMatch: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i:=
  fun z hz i hi=> (hmatch z hz i).mp hi
 have hs3:(S_f3.card:ℚ)≤99999999610:=by
  refine (card_le_of_biPoly_pow u₀ u₁ 1 le_rfl f3 16 390 hf3 hdeg3 hheight S_f3 P Az
   (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).1) (fun z hz=> (Finset.mem_filter.mp hz).2)
   (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.1)
   (fun z hz i hi=> by simpa only [pow_one] using liftMatch z (Finset.mem_filter.mp hz).1 i hi)
   (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.2)).trans ?_
  unfold arklibBoundPowQ;norm_num [N,wY,A]
 have hsd3:S_d3.card≤390:=card_evalZBiPoly_good_deg_le f3 hf3 hheight S
 have hclean:(clean.card:ℚ)≤quotCap:=by
  by_cases hnon:clean.Nonempty
  ·obtain ⟨z₀,hz₀⟩:=hnon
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
    rw [← evalZContact_sum_kerD,← hF]
    simp [fz,f3,evalZBiPoly,evalZContact]
   have hloc (i:Idx):=twOrdGE_evalZLocal_sum (BinaryIRSProfile.domain i) (linePow u₀ u₁ 1 i) f z₀ (hk i).1
   have hwt:wdegBi wY fz≤W-3*(wY-1):=by
    rw [wdegBi_le_iff]
    intro j i hn
    apply (wdegBiDom_le_iff _ _ _).mp (Nat.le_sub_of_add_le hweight) j i
    exact fun h=> hn (by simp [fz,f3,evalZBiPoly,h])
   have heval:fz.eval (P z₀)≠0:=hroot
   have hm:=sum_biMultGE_eval_le BinaryIRSProfile.domain Finset.univ wY _ fz (P z₀)
    (fun i=> if i∈Az z₀ then cubicMultiplicity (k i) else leadingMultiplicity b (k i)) (hP z₀ hzS).1 hwt heval (by
     intro i _
     by_cases hi:i∈Az z₀
     ·rw [if_pos hi,liftMatch z₀ hzS i hi,hFz]
      exact cubic_biMultGE (by decide) _ _ _ (by simpa [eval_linePow] using hloc i)
     ·rw [if_neg hi]
      exact cubicMiss54 (by decide) _ _ _ _ (hloc i) hFz (hd.trans hdb))
   have hdlc:fz.leadingCoeff.natDegree≤W-3*(wY-1)-2*b*wY:=by
    have hx:=(wdegBi_le_iff _ _ _).mp hwt fz.natDegree fz.leadingCoeff.natDegree
     (by rw [coeff_natDegree,coeff_natDegree];exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hne))
    rw [show fz.natDegree=2*b from hd.trans hdb] at hx
    omega
   have hlead:=sum_ord_univariate_le BinaryIRSProfile.domain Finset.univ fz.leadingCoeff
    (leadingCoeff_ne_zero.mpr hne) (fun i=> leadingMultiplicity b (k i)) (by
     intro i _
     exact leadingCoeff_pow_dvd (by decide) _ _ _ (hloc i) hFz (hd.trans hdb))
   obtain ⟨c,hc,hcb,hcl,hcu⟩:=interval_cover b W hb8 hlo hW
   obtain ⟨t,ht,hs⟩:=exists_ticket c hc k (Az z₀) BinaryIRSProfile.card_index (hP z₀ hzS).2.1
    (by rw [hcb];exact hm.trans (Nat.sub_le_sub_right hcu _)) (by
     rw [hcb]
     exact hlead.trans (hdlc.trans (Nat.sub_le_sub_right (Nat.sub_le_sub_right hcu _) _)))
   have hWmin:3*(wY-1)≤W:=by norm_num [wY] at hlo ⊢;omega
   exact clean_card_of_ticket u₀ u₁ f F hF hirr hdeg rfl hZ k hk c t (List.all_eq_true.mp hc.1 t ht)
    hcl hcu hWmin hs clean P Az
    (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).1)
    (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.1)
    (fun z hz=> liftMatch z (Finset.mem_filter.mp hz).1)
    (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.2)
    (fun z hz=> hvan z (Finset.mem_filter.mp hz).1)
  ·simp [Finset.not_nonempty_iff_eq_empty.mp hnon,quotCap]
 have hsub:S ⊆ clean ∪ (S_f3 ∪ S_d3):=by
  intro z hz
  simp only [Finset.mem_union,Finset.mem_filter,clean,S_f3,S_d3,hz,true_and]
  tauto
 have hsplit:S.card≤clean.card+(S_f3.card+S_d3.card):=
  (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
   (Nat.add_le_add_left (Finset.card_union_le _ _) _))
 have hs3n:S_f3.card≤99999999610:=by exact_mod_cast hs3
 have hcleann:clean.card≤quotCap:=by exact_mod_cast hclean
 unfold quotCap at hcleann
 omega
