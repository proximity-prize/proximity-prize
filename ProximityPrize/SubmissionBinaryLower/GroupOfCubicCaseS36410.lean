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
  have hsurj: ∀ c:ℕ × ℕ × ℕ, ∃ (n d:Polynomial Fld),d≠0 ∧
    alg d*(((R.coeff c.1).coeff c.2.1).coeff c.2.2)=alg n:=fun c=> by
   obtain ⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial Fld)) (((R.coeff c.1).coeff c.2.1).coeff c.2.2)
   exact ⟨n,d,nonZeroDivisors.ne_zero d.2,by simpa [mul_comm] using hd⟩
  choose nC dC hdC_ne hndC using hsurj
  let d:Polynomial Fld:= ∏ c∈coords,dC c
  have hd_ne:d≠0:=Finset.prod_ne_zero_iff.mpr fun c _=> hdC_ne c
  have hnum: ∀ k j i, ∃ p:Polynomial Fld,alg d*(((R.coeff k).coeff j).coeff i)=alg p:=by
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
   rw [map_mul,map_mul, ← hA, ← hB,show liftCRat (cC (da*db))=cC (alg da)*cC (alg db) by
    dsimp only [alg];unfold liftCRat liftBiRat cC;simp [map_mul,Polynomial.map_C]]
   rw [hab];ring
  have hprod:cC (da*db)*F=A*B:=hlift_inj hprod_rat
  have hunit_of_dvd: ∀ (d1:Polynomial Fld) (X1 Y1:ContactPoly (Polynomial Fld)) (y1:ContactPoly (RatFunc Fld)),
    d1≠0→cC (alg d1)*y1=liftCRat Y1→cC (da*db)*F=X1*Y1→F ∣ X1 →
    IsUnit y1:=by
   intro d1 X1 Y1 y1 hd1 hy1 heq ⟨U,hU⟩
   rw [hU] at heq
   have hcancel:cC (da*db)=U*Y1:=mul_left_cancel₀ hirr.ne_zero (by
    calc
     F*cC (da*db)=cC (da*db)*F:=by ring
     _=F*U*Y1:=heq
     _=F*(U*Y1):=by ring)
   have hlift_c:=congrArg liftCRat hcancel
   rw [map_mul, ← hy1] at hlift_c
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
  have hF_dvd_AB:F ∣ A*B:=⟨cC (da*db),by rw [← hprod];ring⟩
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
   (∀ t∈s, ∀ j' i',(((f t).coeff j').coeff i').natDegree≤D) →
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
abbrev A:ℕ:=1478661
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
  (hmatch: ∀ z∈Vs, ∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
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
  have hPdeg:(P z).degree < (wY+1:ℕ):=by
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
def Ticket.resultantHeight (t:Ticket):ℕ:=3*t.height+t.s*381
def Ticket.columns (t:Ticket) (lower:ℕ):ℕ:=
 fmE wY t.weight t.s - fmE wY (t.weight - lower) (t.s - 3)
def Ticket.orderCost (t:Ticket) (k:ℕ):ℕ:=
 (t.height - 380)*(fmR t.m t.s - fmR (t.m-k) (t.s-3))
def Ticket.base (t:Ticket) (lower:ℕ):ℤ:=
 (t.columns lower:ℤ)*(t.height+1 - (t.weight/wY):ℕ) - N*fmR t.m t.s*381
def Ticket.valid (upper:ℕ) (t:Ticket):Bool:=
 decide (0 < t.m∧3≤t.s∧381≤t.height∧t.weight/wY≤t.height ∧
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
 (c.mult:ℤ) * ↑(if c.b < k then (1:ℕ) else 0)
def Interval.leadingCost (c:Interval) (k:ℕ):ℤ:=
 (c.lead:ℤ)*leadingMultiplicity c.b k
def Interval.valid (c:Interval):Prop:=
 c.tickets.all (Ticket.valid c.upper)=true ∧
 (List.range (c.cutoff+1)).all (fun k=> decide
  (c.floor≤c.missCost k+c.leadingCost k - c.orderCost k ∧
   c.floor≤c.fitCost k+c.leadingCost k - c.orderCost k))=true ∧
 -(c.fit:ℤ)*A+(c.mult:ℤ)*(c.upper - 3*(wY-1):ℕ) +
  (c.lead:ℤ)*(c.upper - 3*(wY-1) - 2*c.b*wY:ℕ) - c.base < N*c.floor
instance (c:Interval):Decidable c.valid:=by
 unfold Interval.valid
 infer_instance
theorem leadingMultiplicity_mono (b:ℕ):Monotone (leadingMultiplicity b):=by
 intro j k h
 unfold leadingMultiplicity
 have ha:(if b < j then 1 else 0)≤(if b < k then 1 else 0):=by split_ifs <;> omega
 have hc:(if b+1 < j then 1 else 0)≤(if b+1 < k then 1 else 0):=by split_ifs <;> omega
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
   -(c.fit:ℤ)*(fit.card:ℤ)+(c.mult:ℤ) * ↑(∑ i,if i∈fit then cubicMultiplicity (k i) else if c.b < k i then 1 else 0):=by
 classical
 have hfilter:(Finset.univ:Finset ι).filter (· ∈ fit)=fit:=by ext i;simp
 have step (i:ι):(if i∈fit then c.fitCost (k i) else c.missCost (k i)) =
   (if i∈fit then -(c.fit:ℤ) else 0) +
   (c.mult:ℤ)*↑(if i∈fit then cubicMultiplicity (k i) else if c.b < k i then 1 else 0):=by
  by_cases hi:i∈fit <;> simp only [hi,if_true,if_false,Interval.fitCost,Interval.missCost,zero_add]
 simp_rw [step]
 rw [Finset.sum_add_distrib, ← Finset.sum_filter,hfilter,Finset.sum_const,nsmul_eq_mul,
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
  (hmult:(∑ i,if i∈fit then cubicMultiplicity (k i) else if c.b < k i then 1 else 0)≤c.upper - 3*(wY-1))
  (hlead: ∑ i,leadingMultiplicity c.b (k i)≤c.upper - 3*(wY-1) - 2*c.b*wY):
  ∃ t∈c.tickets,(↑(∑ i,t.orderCost (k i)):ℤ) < t.base c.lower:=by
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
    dsimp [j]
    split_ifs <;> omega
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
 have hb:(c.mult:ℤ)*↑(∑ i,if i∈fit then cubicMultiplicity (k i) else if c.b < k i then 1 else 0) ≤
   (c.mult:ℤ)*(c.upper-3*(wY-1):ℕ):=
  mul_le_mul_of_nonneg_left (by exact_mod_cast hmult) (by positivity)
 have hd:(c.lead:ℤ)*↑(∑ i,leadingMultiplicity c.b (k i)) ≤
   (c.lead:ℤ)*(c.upper-3*(wY-1)-2*c.b*wY:ℕ):=
  mul_le_mul_of_nonneg_left (by exact_mod_cast hlead) (by positivity)
 linarith [hc.2.2]
def interval0 : Interval := ⟨0, 3145722, 4177913, 0, 0, 21197836501, -31028282150, [⟨21, 17, 840117, 50⟩]⟩
theorem interval0_ok : interval0.valid := by decide +kernel
def interval1 : Interval := ⟨0, 4177914, 5210105, 0, 0, 20095461757, -32587617700, [⟨23, 17, 714238, 50⟩]⟩
theorem interval1_ok : interval1.valid := by decide +kernel
def interval2 : Interval := ⟨0, 5210106, 6242297, 0, 0, 18447178356, -35482559394, [⟨25, 17, 623485, 50⟩]⟩
theorem interval2_ok : interval2.valid := by decide +kernel
def interval3 : Interval := ⟨0, 6242298, 7274489, 0, 0, 18214130785, -39699681215, [⟨28, 17, 536619, 50⟩]⟩
theorem interval3_ok : interval3.valid := by decide +kernel
def interval4 : Interval := ⟨0, 7274490, 8306681, 0, 0, 17301445908, -45594243876, [⟨31, 17, 470933, 50⟩]⟩
theorem interval4_ok : interval4.valid := by decide +kernel
def interval5 : Interval := ⟨0, 8306682, 9338873, 0, 0, 18284067539, -61281854522, [⟨39, 17, 377306, 50⟩]⟩
theorem interval5_ok : interval5.valid := by decide +kernel
def interval6 : Interval := ⟨0, 9338874, 10371065, 0, 0, 7728772642, -68501432074, [⟨32, 17, 419524, 50⟩]⟩
theorem interval6_ok : interval6.valid := by decide +kernel
def interval7 : Interval := ⟨0, 10371066, 11403257, 0, 0, 6473790291, -51367456277, [⟨26, 17, 460197, 50⟩]⟩
theorem interval7_ok : interval7.valid := by decide +kernel
def interval8 : Interval := ⟨0, 11403258, 12435449, 0, 0, 5805676702, -44543310644, [⟨24, 17, 460197, 50⟩]⟩
theorem interval8_ok : interval8.valid := by decide +kernel
def interval9 : Interval := ⟨0, 12435450, 13467641, 0, 0, 4915585436, -36167078292, [⟨21, 17, 470933, 50⟩]⟩
theorem interval9_ok : interval9.valid := by decide +kernel
def interval10 : Interval := ⟨0, 13467642, 14499833, 0, 0, 4135392680, -34202195550, [⟨20, 17, 460197, 50⟩]⟩
theorem interval10_ok : interval10.valid := by decide +kernel
def interval11 : Interval := ⟨0, 14499834, 15532025, 0, 0, 3716583639, -30845764005, [⟨19, 17, 449936, 50⟩]⟩
theorem interval11_ok : interval11.valid := by decide +kernel
def interval12 : Interval := ⟨0, 15532026, 16564217, 0, 0, 3316019114, -27767784280, [⟨18, 17, 440121, 50⟩]⟩
theorem interval12_ok : interval12.valid := by decide +kernel
def interval13 : Interval := ⟨0, 16564218, 17596409, 0, 0, 3169063347, -26535584715, [⟨18, 17, 420617, 50⟩]⟩
theorem interval13_ok : interval13.valid := by decide +kernel
def interval14 : Interval := ⟨0, 17596410, 18628601, 0, 0, 2752235755, -27370307615, [⟨18, 17, 402761, 50⟩]⟩
theorem interval14_ok : interval14.valid := by decide +kernel
def interval15 : Interval := ⟨0, 18628602, 19660793, 0, 0, 2640094179, -26253495547, [⟨18, 17, 386352, 50⟩]⟩
theorem interval15_ok : interval15.valid := by decide +kernel
def interval16 : Interval := ⟨0, 19660794, 20692985, 0, 0, 2542551309, -25281939037, [⟨18, 17, 372078, 50⟩]⟩
theorem interval16_ok : interval16.valid := by decide +kernel
def interval17 : Interval := ⟨0, 20692986, 20701253, 0, 0, 2536688603, -25323278473, [⟨18, 17, 372078, 50⟩]⟩
theorem interval17_ok : interval17.valid := by decide +kernel
def interval18 : Interval := ⟨1, 5242872, 6275063, 0, 0, 18376405880, -53722710150, [⟨25, 17, 621093, 50⟩]⟩
theorem interval18_ok : interval18.valid := by decide +kernel
def interval19 : Interval := ⟨1, 6275064, 7307255, 0, 0, 18153890261, -57722112000, [⟨28, 17, 534844, 50⟩]⟩
theorem interval19_ok : interval19.valid := by decide +kernel
def interval20 : Interval := ⟨1, 7307256, 8339447, 0, 0, 17524466486, -65249910778, [⟨32, 17, 458889, 50⟩]⟩
theorem interval20_ok : interval20.valid := by decide +kernel
def interval21 : Interval := ⟨1, 8339448, 9371639, 0, 0, 18241330113, -79610547774, [⟨39, 17, 377306, 50⟩]⟩
theorem interval21_ok : interval21.valid := by decide +kernel
def interval22 : Interval := ⟨1, 9371640, 10403831, 0, 0, 5820856150, -53455725450, [⟨24, 7, 649731, 50⟩]⟩
theorem interval22_ok : interval22.valid := by decide +kernel
def interval23 : Interval := ⟨1, 10403832, 11436023, 0, 0, 589559395, -27145987560, [⟨12, 3, 1308699, 50⟩]⟩
theorem interval23_ok : interval23.valid := by decide +kernel
def interval24 : Interval := ⟨1, 11436024, 12468215, 0, 0, 221430748, -22038002756, [⟨10, 3, 1474555, 50⟩]⟩
theorem interval24_ok : interval24.valid := by decide +kernel
def interval25 : Interval := ⟨1, 12468216, 13500407, 0, 0, 5519220524, -70680718778, [⟨30, 14, 414519, 50⟩]⟩
theorem interval25_ok : interval25.valid := by decide +kernel
def interval26 : Interval := ⟨1, 13500408, 14532599, 0, 0, 5662843398, -64809626256, [⟨29, 16, 387407, 50⟩]⟩
theorem interval26_ok : interval26.valid := by decide +kernel
def interval27 : Interval := ⟨1, 14532600, 15564791, 0, 0, 4776754210, -49869988520, [⟨24, 17, 401757, 50⟩]⟩
theorem interval27_ok : interval27.valid := by decide +kernel
def interval28 : Interval := ⟨1, 15564792, 16596983, 0, 0, 3465346387, -40221739265, [⟨20, 17, 419524, 50⟩]⟩
theorem interval28_ok : interval28.valid := by decide +kernel
def interval29 : Interval := ⟨1, 16596984, 17629175, 0, 0, 3096386896, -36437423920, [⟨19, 17, 410972, 50⟩]⟩
theorem interval29_ok : interval29.valid := by decide +kernel
def interval30 : Interval := ⟨1, 17629176, 18661367, 0, 0, 4158054201, -44516161545, [⟨24, 20, 324401, 50⟩]⟩
theorem interval30_ok : interval30.valid := by decide +kernel
def interval31 : Interval := ⟨1, 18661368, 19693559, 0, 0, 2640094179, -31533683905, [⟨18, 17, 386352, 50⟩]⟩
theorem interval31_ok : interval31.valid := by decide +kernel
def interval32 : Interval := ⟨1, 19693560, 20701253, 0, 0, 2285807312, -32153095492, [⟨18, 17, 372078, 50⟩]⟩
theorem interval32_ok : interval32.valid := by decide +kernel
def interval33 : Interval := ⟨2, 7340022, 8372213, 0, 0, 17524466486, -82526044000, [⟨32, 17, 457588, 50⟩]⟩
theorem interval33_ok : interval33.valid := by decide +kernel
def interval34 : Interval := ⟨2, 8372214, 9404405, 0, 0, 18241330338, -97621282000, [⟨39, 17, 376425, 50⟩]⟩
theorem interval34_ok : interval34.valid := by decide +kernel
def interval35 : Interval := ⟨2, 9404406, 10436597, 0, 0, 4374681938, -48928555874, [⟨20, 6, 777187, 50⟩]⟩
theorem interval35_ok : interval35.valid := by decide +kernel
def interval36 : Interval := ⟨2, 10436598, 11468789, 0, 0, 589559395, -27735546955, [⟨12, 3, 1308699, 50⟩]⟩
theorem interval36_ok : interval36.valid := by decide +kernel
def interval37 : Interval := ⟨2, 11468790, 11984885, 0, 0, 545704202, -30273206696, [⟨13, 3, 1211369, 50⟩]⟩
theorem interval37_ok : interval37.valid := by decide +kernel
def interval38 : Interval := ⟨2, 11984886, 12500981, 0, 0, 541674895, -30049667510, [⟨13, 3, 1202427, 50⟩]⟩
theorem interval38_ok : interval38.valid := by decide +kernel
def interval39 : Interval := ⟨2, 12500982, 12759029, 0, 0, 393559500, -19082794500, [⟨9, 3, 1589672, 50⟩]⟩
theorem interval39_ok : interval39.valid := by decide +kernel
def interval40 : Interval := ⟨2, 12759030, 13017077, 0, 0, 393559500, -18886993500, [⟨9, 3, 1574309, 50⟩]⟩
theorem interval40_ok : interval40.valid := by decide +kernel
def interval41 : Interval := ⟨2, 13017078, 13275125, 0, 0, 556645502, -32238698996, [⟨14, 3, 1112113, 50⟩]⟩
theorem interval41_ok : interval41.valid := by decide +kernel
def interval42 : Interval := ⟨2, 13275126, 13533173, 0, 0, 552868995, -32019992010, [⟨14, 3, 1104571, 50⟩]⟩
theorem interval42_ok : interval42.valid := by decide +kernel
def interval43 : Interval := ⟨2, 13533174, 13791221, 0, 0, 178076503, -21801359791, [⟨10, 3, 1423029, 50⟩]⟩
theorem interval43_ok : interval43.valid := by decide +kernel
def interval44 : Interval := ⟨2, 13791222, 14049269, 0, 0, 178076503, -21801359791, [⟨10, 3, 1423029, 50⟩]⟩
theorem interval44_ok : interval44.valid := by decide +kernel
def interval45 : Interval := ⟨2, 14049270, 14565365, 0, 0, 175017999, -21426890103, [⟨10, 3, 1398593, 50⟩]⟩
theorem interval45_ok : interval45.valid := by decide +kernel
def interval46 : Interval := ⟨2, 14565366, 15081461, 0, 0, 147620499, -18526900255, [⟨9, 3, 1488025, 50⟩]⟩
theorem interval46_ok : interval46.valid := by decide +kernel
def interval47 : Interval := ⟨2, 15081462, 15597557, 0, 0, 147620499, -18352869753, [⟨9, 3, 1474555, 50⟩]⟩
theorem interval47_ok : interval47.valid := by decide +kernel
def interval48 : Interval := ⟨2, 15597558, 16629749, 0, 0, 275278398, -15599129106, [⟨8, 4, 1374854, 50⟩]⟩
theorem interval48_ok : interval48.valid := by decide +kernel
def interval49 : Interval := ⟨2, 16629750, 17661941, 0, 0, 2587372488, -40643785536, [⟨18, 12, 511800, 50⟩]⟩
theorem interval49_ok : interval49.valid := by decide +kernel
def interval50 : Interval := ⟨2, 17661942, 18694133, 0, 0, 2691711688, -42225229060, [⟨19, 17, 393905, 50⟩]⟩
theorem interval50_ok : interval50.valid := by decide +kernel
def interval51 : Interval := ⟨2, 18694134, 19726325, 0, 0, 2584333928, -40538728360, [⟨19, 17, 378192, 50⟩]⟩
theorem interval51_ok : interval51.valid := by decide +kernel
def interval52 : Interval := ⟨2, 19726326, 20701253, 0, 0, 4782051541, -60281734795, [⟨29, 27, 230570, 50⟩]⟩
theorem interval52_ok : interval52.valid := by decide +kernel
def interval53 : Interval := ⟨3, 9437172, 10469363, 0, 0, 4374681938, -53035483200, [⟨20, 6, 773492, 50⟩]⟩
theorem interval53_ok : interval53.valid := by decide +kernel
def interval54 : Interval := ⟨3, 10469364, 11501555, 0, 0, 589559395, -28325106350, [⟨12, 3, 1308699, 50⟩]⟩
theorem interval54_ok : interval54.valid := by decide +kernel
def interval55 : Interval := ⟨3, 11501556, 12017651, 0, 0, 545704209, -30818910891, [⟨13, 3, 1211369, 50⟩]⟩
theorem interval55_ok : interval55.valid := by decide +kernel
def interval56 : Interval := ⟨3, 12017652, 12533747, 0, 0, 541674902, -30591342398, [⟨13, 3, 1202427, 50⟩]⟩
theorem interval56_ok : interval56.valid := by decide +kernel
def interval57 : Interval := ⟨3, 12533748, 13049843, 0, 0, 438370500, -22060213300, [⟨10, 3, 1461327, 50⟩]⟩
theorem interval57_ok : interval57.valid := by decide +kernel
def interval58 : Interval := ⟨3, 13049844, 13307891, 0, 0, 556645502, -32795344498, [⟨14, 3, 1112113, 50⟩]⟩
theorem interval58_ok : interval58.valid := by decide +kernel
def interval59 : Interval := ⟨3, 13307892, 13565939, 165628650, 27604775, 496885950, -32656448825, [⟨14, 3, 1104571, 50⟩]⟩
theorem interval59_ok : interval59.valid := by decide +kernel
def interval60 : Interval := ⟨3, 13565940, 13774835, 0, 0, 467674802, -29829803696, [⟨13, 3, 1167938, 50⟩]⟩
theorem interval60_ok : interval60.valid := by decide +kernel
def interval61 : Interval := ⟨3, 13774836, 13983731, 229435800, 38239300, 305914400, -18851974900, [⟨9, 3, 1529952, 50⟩]⟩
theorem interval61_ok : interval61.valid := by decide +kernel
def interval62 : Interval := ⟨3, 13983732, 14088179, 250674000, 41779000, 250674000, -16332351700, [⟨8, 3, 1671213, 50⟩]⟩
theorem interval62_ok : interval62.valid := by decide +kernel
def interval63 : Interval := ⟨3, 14088180, 14192627, 0, 0, 305974600, -18890093800, [⟨9, 3, 1529952, 50⟩]⟩
theorem interval63_ok : interval63.valid := by decide +kernel
def interval64 : Interval := ⟨3, 14192628, 14297075, 0, 0, 303483600, -18713566800, [⟨9, 3, 1515716, 50⟩]⟩
theorem interval64_ok : interval64.valid := by decide +kernel
def interval65 : Interval := ⟨3, 14297076, 14349299, 0, 0, 303483600, -18713566800, [⟨9, 3, 1515716, 50⟩]⟩
theorem interval65_ok : interval65.valid := by decide +kernel
def interval66 : Interval := ⟨3, 14349300, 14401523, 0, 0, 303483600, -18713566800, [⟨9, 3, 1515716, 50⟩]⟩
theorem interval66_ok : interval66.valid := by decide +kernel
def interval67 : Interval := ⟨3, 14401524, 14433779, 661545200, 82693150, 82693150, -16621323150, [⟨8, 3, 1654243, 50⟩]⟩
theorem interval67_ok : interval67.valid := by decide +kernel
def interval68 : Interval := ⟨3, 14433780, 14466035, 655021600, 81877700, 81877700, -16454185700, [⟨8, 3, 1637614, 50⟩]⟩
theorem interval68_ok : interval68.valid := by decide +kernel
def interval69 : Interval := ⟨3, 14466036, 14530547, 655021600, 81877700, 81877700, -16454185700, [⟨8, 3, 1637614, 50⟩]⟩
theorem interval69_ok : interval69.valid := by decide +kernel
def interval70 : Interval := ⟨3, 14530548, 14595059, 750829000, 93853625, 112624350, -19193926225, [⟨9, 3, 1515716, 50⟩]⟩
theorem interval70_ok : interval70.valid := by decide +kernel
def interval71 : Interval := ⟨3, 14595060, 14659571, 750829000, 93853625, 112624350, -19010983175, [⟨9, 3, 1501743, 50⟩]⟩
theorem interval71_ok : interval71.valid := by decide +kernel
def interval72 : Interval := ⟨3, 14659572, 14788595, 750829000, 93853625, 112624350, -19010983175, [⟨9, 3, 1501743, 50⟩]⟩
theorem interval72_ok : interval72.valid := by decide +kernel
def interval73 : Interval := ⟨3, 14788596, 14917619, 750829000, 93853625, 112624350, -19010983175, [⟨9, 3, 1501743, 50⟩]⟩
theorem interval73_ok : interval73.valid := by decide +kernel
def interval74 : Interval := ⟨3, 14917620, 14982131, 529077600, 66134700, 44089800, -13627177600, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval74_ok : interval74.valid := by decide +kernel
def interval75 : Interval := ⟨3, 14982132, 15046643, 529077600, 66134700, 44089800, -13627177600, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval75_ok : interval75.valid := by decide +kernel
def interval76 : Interval := ⟨3, 15046644, 15175667, 529077600, 66134700, 44089800, -13627177600, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval76_ok : interval76.valid := by decide +kernel
def interval77 : Interval := ⟨3, 15175668, 15304691, 523416900, 65427112, 43618075, -13481372466, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval77_ok : interval77.valid := by decide +kernel
def interval78 : Interval := ⟨3, 15304692, 15433715, 523416900, 65427112, 43618075, -13481372466, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval78_ok : interval78.valid := by decide +kernel
def interval79 : Interval := ⟨3, 15433716, 15562739, 737233000, 92154125, 110584950, -18666715475, [⟨9, 3, 1474555, 50⟩]⟩
theorem interval79_ok : interval79.valid := by decide +kernel
def interval80 : Interval := ⟨3, 15562740, 15691763, 730617502, 91327188, 109592626, -18499216184, [⟨9, 3, 1461327, 50⟩]⟩
theorem interval80_ok : interval80.valid := by decide +kernel
def interval81 : Interval := ⟨3, 15691764, 15820787, 730617502, 91327188, 109592625, -18499216186, [⟨9, 3, 1461327, 50⟩]⟩
theorem interval81_ok : interval81.valid := by decide +kernel
def interval82 : Interval := ⟨3, 15820788, 15949811, 730617502, 91327188, 109592625, -18499216186, [⟨9, 3, 1461327, 50⟩]⟩
theorem interval82_ok : interval82.valid := by decide +kernel
def interval83 : Interval := ⟨3, 15949812, 16078835, 724120000, 90515000, 108618000, -18334692500, [⟨9, 3, 1448334, 50⟩]⟩
theorem interval83_ok : interval83.valid := by decide +kernel
def interval84 : Interval := ⟨3, 16078836, 16207859, 724120000, 90515000, 108618000, -18334692500, [⟨9, 3, 1448334, 50⟩]⟩
theorem interval84_ok : interval84.valid := by decide +kernel
def interval85 : Interval := ⟨3, 16207860, 16336883, 511852200, 63981525, 42654350, -13198940575, [⟨7, 3, 1706221, 50⟩]⟩
theorem interval85_ok : interval85.valid := by decide +kernel
def interval86 : Interval := ⟨3, 16336884, 16465907, 648451200, 81056400, 0, -11183591200, [⟨6, 4, 1621188, 50⟩]⟩
theorem interval86_ok : interval86.valid := by decide +kernel
def interval87 : Interval := ⟨3, 16465908, 16982003, 635666000, 79458250, 0, -10965238500, [⟨6, 4, 1589545, 50⟩]⟩
theorem interval87_ok : interval87.valid := by decide +kernel
def interval88 : Interval := ⟨3, 16982004, 17498099, 0, 0, 0, -10833201300, [⟨6, 4, 1559114, 50⟩]⟩
theorem interval88_ok : interval88.valid := by decide +kernel
def interval89 : Interval := ⟨3, 17498100, 18530291, 0, 0, 0, -10433590200, [⟨6, 4, 1501616, 50⟩]⟩
theorem interval89_ok : interval89.valid := by decide +kernel
def interval90 : Interval := ⟨3, 18530292, 19562483, 0, 0, 89600924, -12853988228, [⟨7, 5, 1193361, 50⟩]⟩
theorem interval90_ok : interval90.valid := by decide +kernel
def interval91 : Interval := ⟨3, 19562484, 20594675, 0, 0, 97915399, -15691672455, [⟨8, 6, 978099, 50⟩]⟩
theorem interval91_ok : interval91.valid := by decide +kernel
def interval92 : Interval := ⟨3, 20594676, 20701253, 0, 0, 2244430140, -45271222450, [⟨19, 17, 364501, 50⟩]⟩
theorem interval92_ok : interval92.valid := by decide +kernel
def interval93 : Interval := ⟨4, 11534322, 12050417, 0, 0, 545704209, -31364615100, [⟨13, 3, 1211369, 50⟩]⟩
theorem interval93_ok : interval93.valid := by decide +kernel
def interval94 : Interval := ⟨4, 12050418, 12566513, 0, 0, 541674902, -31133017300, [⟨13, 3, 1202427, 50⟩]⟩
theorem interval94_ok : interval94.valid := by decide +kernel
def interval95 : Interval := ⟨4, 12566514, 12824561, 0, 0, 434472000, -22502395900, [⟨10, 3, 1461327, 50⟩]⟩
theorem interval95_ok : interval95.valid := by decide +kernel
def interval96 : Interval := ⟨4, 12824562, 13082609, 0, 0, 434472000, -22298491600, [⟨10, 3, 1448334, 50⟩]⟩
theorem interval96_ok : interval96.valid := by decide +kernel
def interval97 : Interval := ⟨4, 13082610, 13340657, 0, 0, 576849901, -36028668000, [⟨15, 3, 1047725, 50⟩]⟩
theorem interval97_ok : interval97.valid := by decide +kernel
def interval98 : Interval := ⟨4, 13340658, 13469681, 157133400, 26188900, 523778000, -36054856900, [⟨15, 3, 1047725, 50⟩]⟩
theorem interval98_ok : interval98.valid := by decide +kernel
def interval99 : Interval := ⟨4, 13469682, 13598705, 157133400, 26188900, 523778000, -36054856900, [⟨15, 3, 1047725, 50⟩]⟩
theorem interval99_ok : interval99.valid := by decide +kernel
def interval100 : Interval := ⟨4, 13598706, 13703153, 165661950, 27610325, 496985850, -33153340325, [⟨14, 3, 1104571, 50⟩]⟩
theorem interval100_ok : interval100.valid := by decide +kernel
def interval101 : Interval := ⟨4, 13703154, 13807601, 165661950, 27610325, 496985850, -33153340325, [⟨14, 3, 1104571, 50⟩]⟩
theorem interval101_ok : interval101.valid := by decide +kernel
def interval102 : Interval := ⟨4, 13807602, 13912049, 229480950, 38246825, 305974600, -19345601125, [⟨9, 3, 1544457, 50⟩]⟩
theorem interval102_ok : interval102.valid := by decide +kernel
def interval103 : Interval := ⟨4, 13912050, 14016497, 229480950, 38246825, 305974600, -19157896825, [⟨9, 3, 1529952, 50⟩]⟩
theorem interval103_ok : interval103.valid := by decide +kernel
def interval104 : Interval := ⟨4, 14016498, 14120945, 0, 0, 306334400, -19195708600, [⟨9, 3, 1529952, 50⟩]⟩
theorem interval104_ok : interval104.valid := by decide +kernel
def interval105 : Interval := ⟨4, 14120946, 14225393, 0, 0, 306334400, -19195708600, [⟨9, 3, 1529952, 50⟩]⟩
theorem interval105_ok : interval105.valid := by decide +kernel
def interval106 : Interval := ⟨4, 14225394, 14329841, 0, 0, 303483600, -19017050400, [⟨9, 3, 1515716, 50⟩]⟩
theorem interval106_ok : interval106.valid := by decide +kernel
def interval107 : Interval := ⟨4, 14329842, 14382065, 303126800, 37890850, 227345100, -19131079750, [⟨9, 3, 1515716, 50⟩]⟩
theorem interval107_ok : interval107.valid := by decide +kernel
def interval108 : Interval := ⟨4, 14382066, 14434289, 303126800, 37890850, 227345100, -19131079750, [⟨9, 3, 1515716, 50⟩]⟩
theorem interval108_ok : interval108.valid := by decide +kernel
def interval109 : Interval := ⟨4, 14434290, 14498801, 303126800, 37890850, 227345100, -19131079750, [⟨9, 3, 1515716, 50⟩]⟩
theorem interval109_ok : interval109.valid := by decide +kernel
def interval110 : Interval := ⟨4, 14498802, 14563313, 303126800, 37890850, 227345100, -19131079750, [⟨9, 3, 1515716, 50⟩]⟩
theorem interval110_ok : interval110.valid := by decide +kernel
def interval111 : Interval := ⟨4, 14563314, 14595569, 303067200, 37883400, 227300400, -19131117000, [⟨9, 3, 1515716, 50⟩]⟩
theorem interval111_ok : interval111.valid := by decide +kernel
def interval112 : Interval := ⟨4, 14595570, 14627825, 303067200, 37883400, 227300400, -19131117000, [⟨9, 3, 1515716, 50⟩]⟩
theorem interval112_ok : interval112.valid := by decide +kernel
def interval113 : Interval := ⟨4, 14627826, 14660081, 300331600, 37541450, 225248700, -18954671000, [⟨9, 3, 1501743, 50⟩]⟩
theorem interval113_ok : interval113.valid := by decide +kernel
def interval114 : Interval := ⟨4, 14660082, 14692337, 300331600, 37541450, 225248700, -18954671000, [⟨9, 3, 1501743, 50⟩]⟩
theorem interval114_ok : interval114.valid := by decide +kernel
def interval115 : Interval := ⟨4, 14692338, 14700401, 356574800, 44571850, 89143700, -13753884650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval115_ok : interval115.valid := by decide +kernel
def interval116 : Interval := ⟨4, 14700402, 14708465, 356574800, 44571850, 89143700, -13753884650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval116_ok : interval116.valid := by decide +kernel
def interval117 : Interval := ⟨4, 14708466, 14716529, 356574800, 44571850, 89143700, -13753884650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval117_ok : interval117.valid := by decide +kernel
def interval118 : Interval := ⟨4, 14716530, 14724593, 356574800, 44571850, 89143700, -13753884650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval118_ok : interval118.valid := by decide +kernel
def interval119 : Interval := ⟨4, 14724594, 14732657, 356574800, 44571850, 89143700, -13753884650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval119_ok : interval119.valid := by decide +kernel
def interval120 : Interval := ⟨4, 14732658, 14740721, 356574800, 44571850, 89143700, -13753884650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval120_ok : interval120.valid := by decide +kernel
def interval121 : Interval := ⟨4, 14740722, 14748785, 356574800, 44571850, 89143700, -13753884650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval121_ok : interval121.valid := by decide +kernel
def interval122 : Interval := ⟨4, 14748786, 14756849, 356574800, 44571850, 89143700, -13753884650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval122_ok : interval122.valid := by decide +kernel
def interval123 : Interval := ⟨4, 14756850, 14764913, 356574800, 44571850, 89143700, -13753884650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval123_ok : interval123.valid := by decide +kernel
def interval124 : Interval := ⟨4, 14764914, 14772977, 356574800, 44571850, 89143700, -13753884650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval124_ok : interval124.valid := by decide +kernel
def interval125 : Interval := ⟨4, 14772978, 14781041, 356574800, 44571850, 89143700, -13753884650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval125_ok : interval125.valid := by decide +kernel
def interval126 : Interval := ⟨4, 14781042, 14789105, 356574800, 44571850, 89143700, -13753884650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval126_ok : interval126.valid := by decide +kernel
def interval127 : Interval := ⟨4, 14789106, 14797169, 356574800, 44571850, 89143700, -13753884650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval127_ok : interval127.valid := by decide +kernel
def interval128 : Interval := ⟨4, 14797170, 14805233, 356574800, 44571850, 89143700, -13753884650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval128_ok : interval128.valid := by decide +kernel
def interval129 : Interval := ⟨4, 14805234, 14813297, 356574800, 44571850, 89143700, -13753884650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval129_ok : interval129.valid := by decide +kernel
def interval130 : Interval := ⟨4, 14813298, 14821361, 356574800, 44571850, 89143700, -13753884650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval130_ok : interval130.valid := by decide +kernel
def interval131 : Interval := ⟨4, 14821362, 14829425, 356158800, 44519850, 89039700, -13753936650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval131_ok : interval131.valid := by decide +kernel
def interval132 : Interval := ⟨4, 14829426, 14837489, 356158800, 44519850, 89039700, -13753936650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval132_ok : interval132.valid := by decide +kernel
def interval133 : Interval := ⟨4, 14837490, 14845553, 356158800, 44519850, 89039700, -13753936650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval133_ok : interval133.valid := by decide +kernel
def interval134 : Interval := ⟨4, 14845554, 14853617, 356158800, 44519850, 89039700, -13753936650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval134_ok : interval134.valid := by decide +kernel
def interval135 : Interval := ⟨4, 14853618, 14861681, 356158800, 44519850, 89039700, -13753936650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval135_ok : interval135.valid := by decide +kernel
def interval136 : Interval := ⟨4, 14861682, 14869745, 356158800, 44519850, 89039700, -13753936650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval136_ok : interval136.valid := by decide +kernel
def interval137 : Interval := ⟨4, 14869746, 14877809, 356158800, 44519850, 89039700, -13753936650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval137_ok : interval137.valid := by decide +kernel
def interval138 : Interval := ⟨4, 14877810, 14885873, 356158800, 44519850, 89039700, -13753936650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval138_ok : interval138.valid := by decide +kernel
def interval139 : Interval := ⟨4, 14885874, 14893937, 356158800, 44519850, 89039700, -13753936650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval139_ok : interval139.valid := by decide +kernel
def interval140 : Interval := ⟨4, 14893938, 14902001, 356158800, 44519850, 89039700, -13753936650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval140_ok : interval140.valid := by decide +kernel
def interval141 : Interval := ⟨4, 14902002, 14910065, 356158800, 44519850, 89039700, -13753936650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval141_ok : interval141.valid := by decide +kernel
def interval142 : Interval := ⟨4, 14910066, 14918129, 356158800, 44519850, 89039700, -13753936650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval142_ok : interval142.valid := by decide +kernel
def interval143 : Interval := ⟨4, 14918130, 14926193, 356089200, 44511150, 89022300, -13753945350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval143_ok : interval143.valid := by decide +kernel
def interval144 : Interval := ⟨4, 14926194, 14934257, 356089200, 44511150, 89022300, -13753945350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval144_ok : interval144.valid := by decide +kernel
def interval145 : Interval := ⟨4, 14934258, 14942321, 356089200, 44511150, 89022300, -13753945350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval145_ok : interval145.valid := by decide +kernel
def interval146 : Interval := ⟨4, 14942322, 14950385, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval146_ok : interval146.valid := by decide +kernel
def interval147 : Interval := ⟨4, 14950386, 14958449, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval147_ok : interval147.valid := by decide +kernel
def interval148 : Interval := ⟨4, 14958450, 14966513, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval148_ok : interval148.valid := by decide +kernel
def interval149 : Interval := ⟨4, 14966514, 14974577, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval149_ok : interval149.valid := by decide +kernel
def interval150 : Interval := ⟨4, 14974578, 14982641, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval150_ok : interval150.valid := by decide +kernel
def interval151 : Interval := ⟨4, 14982642, 14990705, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval151_ok : interval151.valid := by decide +kernel
def interval152 : Interval := ⟨4, 14990706, 14998769, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval152_ok : interval152.valid := by decide +kernel
def interval153 : Interval := ⟨4, 14998770, 15006833, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval153_ok : interval153.valid := by decide +kernel
def interval154 : Interval := ⟨4, 15006834, 15014897, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval154_ok : interval154.valid := by decide +kernel
def interval155 : Interval := ⟨4, 15014898, 15022961, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval155_ok : interval155.valid := by decide +kernel
def interval156 : Interval := ⟨4, 15022962, 15031025, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval156_ok : interval156.valid := by decide +kernel
def interval157 : Interval := ⟨4, 15031026, 15039089, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval157_ok : interval157.valid := by decide +kernel
def interval158 : Interval := ⟨4, 15039090, 15047153, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval158_ok : interval158.valid := by decide +kernel
def interval159 : Interval := ⟨4, 15047154, 15055217, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval159_ok : interval159.valid := by decide +kernel
def interval160 : Interval := ⟨4, 15055218, 15063281, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval160_ok : interval160.valid := by decide +kernel
def interval161 : Interval := ⟨4, 15063282, 15071345, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval161_ok : interval161.valid := by decide +kernel
def interval162 : Interval := ⟨4, 15071346, 15079409, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval162_ok : interval162.valid := by decide +kernel
def interval163 : Interval := ⟨4, 15079410, 15087473, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval163_ok : interval163.valid := by decide +kernel
def interval164 : Interval := ⟨4, 15087474, 15095537, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval164_ok : interval164.valid := by decide +kernel
def interval165 : Interval := ⟨4, 15095538, 15103601, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval165_ok : interval165.valid := by decide +kernel
def interval166 : Interval := ⟨4, 15103602, 15111665, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval166_ok : interval166.valid := by decide +kernel
def interval167 : Interval := ⟨4, 15111666, 15119729, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval167_ok : interval167.valid := by decide +kernel
def interval168 : Interval := ⟨4, 15119730, 15127793, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval168_ok : interval168.valid := by decide +kernel
def interval169 : Interval := ⟨4, 15127794, 15135857, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval169_ok : interval169.valid := by decide +kernel
def interval170 : Interval := ⟨4, 15135858, 15143921, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval170_ok : interval170.valid := by decide +kernel
def interval171 : Interval := ⟨4, 15143922, 15151985, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval171_ok : interval171.valid := by decide +kernel
def interval172 : Interval := ⟨4, 15151986, 15160049, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval172_ok : interval172.valid := by decide +kernel
def interval173 : Interval := ⟨4, 15160050, 15168113, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval173_ok : interval173.valid := by decide +kernel
def interval174 : Interval := ⟨4, 15168114, 15176177, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval174_ok : interval174.valid := by decide +kernel
def interval175 : Interval := ⟨4, 15176178, 15184241, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval175_ok : interval175.valid := by decide +kernel
def interval176 : Interval := ⟨4, 15184242, 15192305, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval176_ok : interval176.valid := by decide +kernel
def interval177 : Interval := ⟨4, 15192306, 15200369, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval177_ok : interval177.valid := by decide +kernel
def interval178 : Interval := ⟨4, 15200370, 15208433, 352718400, 44089800, 88179600, -13605132700, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval178_ok : interval178.valid := by decide +kernel
def interval179 : Interval := ⟨4, 15208434, 15216497, 352306800, 44038350, 88076700, -13605184150, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval179_ok : interval179.valid := by decide +kernel
def interval180 : Interval := ⟨4, 15216498, 15224561, 352306800, 44038350, 88076700, -13605184150, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval180_ok : interval180.valid := by decide +kernel
def interval181 : Interval := ⟨4, 15224562, 15232625, 352306800, 44038350, 88076700, -13605184150, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval181_ok : interval181.valid := by decide +kernel
def interval182 : Interval := ⟨4, 15232626, 15240689, 352306800, 44038350, 88076700, -13605184150, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval182_ok : interval182.valid := by decide +kernel
def interval183 : Interval := ⟨4, 15240690, 15248753, 352306800, 44038350, 88076700, -13605184150, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval183_ok : interval183.valid := by decide +kernel
def interval184 : Interval := ⟨4, 15248754, 15256817, 352306800, 44038350, 88076700, -13605184150, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval184_ok : interval184.valid := by decide +kernel
def interval185 : Interval := ⟨4, 15256818, 15264881, 352306800, 44038350, 88076700, -13605184150, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval185_ok : interval185.valid := by decide +kernel
def interval186 : Interval := ⟨4, 15264882, 15272945, 352306800, 44038350, 88076700, -13605184150, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval186_ok : interval186.valid := by decide +kernel
def interval187 : Interval := ⟨4, 15272946, 15281009, 352238000, 44029750, 88059500, -13605192750, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval187_ok : interval187.valid := by decide +kernel
def interval188 : Interval := ⟨4, 15281010, 15289073, 352238000, 44029750, 88059500, -13605192750, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval188_ok : interval188.valid := by decide +kernel
def interval189 : Interval := ⟨4, 15289074, 15297137, 352238000, 44029750, 88059500, -13605192750, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval189_ok : interval189.valid := by decide +kernel
def interval190 : Interval := ⟨4, 15297138, 15305201, 348944600, 43618075, 87236150, -13459563425, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval190_ok : interval190.valid := by decide +kernel
def interval191 : Interval := ⟨4, 15305202, 15313265, 348944600, 43618075, 87236150, -13459563425, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval191_ok : interval191.valid := by decide +kernel
def interval192 : Interval := ⟨4, 15313266, 15321329, 348944600, 43618075, 87236150, -13459563425, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval192_ok : interval192.valid := by decide +kernel
def interval193 : Interval := ⟨4, 15321330, 15329393, 348944600, 43618075, 87236150, -13459563425, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval193_ok : interval193.valid := by decide +kernel
def interval194 : Interval := ⟨4, 15329394, 15337457, 348944600, 43618075, 87236150, -13459563425, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval194_ok : interval194.valid := by decide +kernel
def interval195 : Interval := ⟨4, 15337458, 15345521, 348944600, 43618075, 87236150, -13459563425, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval195_ok : interval195.valid := by decide +kernel
def interval196 : Interval := ⟨4, 15345522, 15353585, 348944600, 43618075, 87236150, -13459563425, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval196_ok : interval196.valid := by decide +kernel
def interval197 : Interval := ⟨4, 15353586, 15361649, 348944600, 43618075, 87236150, -13459563425, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval197_ok : interval197.valid := by decide +kernel
def interval198 : Interval := ⟨4, 15361650, 15369713, 348944600, 43618075, 87236150, -13459563425, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval198_ok : interval198.valid := by decide +kernel
def interval199 : Interval := ⟨4, 15369714, 15377777, 348944600, 43618075, 87236150, -13459563425, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval199_ok : interval199.valid := by decide +kernel
def interval200 : Interval := ⟨4, 15377778, 15385841, 348944600, 43618075, 87236150, -13459563425, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval200_ok : interval200.valid := by decide +kernel
def interval201 : Interval := ⟨4, 15385842, 15393905, 348944600, 43618075, 87236150, -13459563425, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval201_ok : interval201.valid := by decide +kernel
def interval202 : Interval := ⟨4, 15393906, 15401969, 348944600, 43618075, 87236150, -13459563425, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval202_ok : interval202.valid := by decide +kernel
def interval203 : Interval := ⟨4, 15401970, 15410033, 348944600, 43618075, 87236150, -13459563425, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval203_ok : interval203.valid := by decide +kernel
def interval204 : Interval := ⟨4, 15410034, 15418097, 348944600, 43618075, 87236150, -13459563425, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval204_ok : interval204.valid := by decide +kernel
def interval205 : Interval := ⟨4, 15418098, 15426161, 348944600, 43618075, 87236150, -13459563425, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval205_ok : interval205.valid := by decide +kernel
def interval206 : Interval := ⟨4, 15426162, 15434225, 348944600, 43618075, 87236150, -13459563425, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval206_ok : interval206.valid := by decide +kernel
def interval207 : Interval := ⟨4, 15434226, 15442289, 348944600, 43618075, 87236150, -13459563425, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval207_ok : interval207.valid := by decide +kernel
def interval208 : Interval := ⟨4, 15442290, 15450353, 348944600, 43618075, 87236150, -13459563425, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval208_ok : interval208.valid := by decide +kernel
def interval209 : Interval := ⟨4, 15450354, 15458417, 348944600, 43618075, 87236150, -13459563425, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval209_ok : interval209.valid := by decide +kernel
def interval210 : Interval := ⟨4, 15458418, 15466481, 348944600, 43618075, 87236150, -13459563425, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval210_ok : interval210.valid := by decide +kernel
def interval211 : Interval := ⟨4, 15466482, 15474545, 348537200, 43567150, 87134300, -13459614350, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval211_ok : interval211.valid := by decide +kernel
def interval212 : Interval := ⟨4, 15474546, 15482609, 348537200, 43567150, 87134300, -13459614350, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval212_ok : interval212.valid := by decide +kernel
def interval213 : Interval := ⟨4, 15482610, 15490673, 348537200, 43567150, 87134300, -13459614350, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval213_ok : interval213.valid := by decide +kernel
def interval214 : Interval := ⟨4, 15490674, 15498737, 348537200, 43567150, 87134300, -13459614350, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval214_ok : interval214.valid := by decide +kernel
def interval215 : Interval := ⟨4, 15498738, 15506801, 348537200, 43567150, 87134300, -13459614350, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval215_ok : interval215.valid := by decide +kernel
def interval216 : Interval := ⟨4, 15506802, 15514865, 348537200, 43567150, 87134300, -13459614350, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval216_ok : interval216.valid := by decide +kernel
def interval217 : Interval := ⟨4, 15514866, 15522929, 348537200, 43567150, 87134300, -13459614350, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval217_ok : interval217.valid := by decide +kernel
def interval218 : Interval := ⟨4, 15522930, 15530993, 348537200, 43567150, 87134300, -13459614350, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval218_ok : interval218.valid := by decide +kernel
def interval219 : Interval := ⟨4, 15530994, 15563249, 668414400, 83551800, 0, -11527887900, [⟨6, 4, 1671086, 50⟩]⟩
theorem interval219_ok : interval219.valid := by decide +kernel
def interval220 : Interval := ⟨4, 15563250, 15595505, 668414400, 83551800, 0, -11527887900, [⟨6, 4, 1671086, 50⟩]⟩
theorem interval220_ok : interval220.valid := by decide +kernel
def interval221 : Interval := ⟨4, 15595506, 15660017, 668414400, 83551800, 0, -11527887900, [⟨6, 4, 1671086, 50⟩]⟩
theorem interval221_ok : interval221.valid := by decide +kernel
def interval222 : Interval := ⟨4, 15660018, 15724529, 668414400, 83551800, 0, -11527887900, [⟨6, 4, 1671086, 50⟩]⟩
theorem interval222_ok : interval222.valid := by decide +kernel
def interval223 : Interval := ⟨4, 15724530, 15853553, 661624800, 82703100, 0, -11410794700, [⟨6, 4, 1654116, 50⟩]⟩
theorem interval223_ok : interval223.valid := by decide +kernel
def interval224 : Interval := ⟨4, 15853554, 15982577, 775906650, 86211850, 0, -13532648700, [⟨7, 3, 1724280, 50⟩]⟩
theorem interval224_ok : interval224.valid := by decide +kernel
def interval225 : Interval := ⟨4, 15982578, 16111601, 767778300, 85308700, 0, -13390885150, [⟨7, 3, 1706221, 50⟩]⟩
theorem interval225_ok : interval225.valid := by decide +kernel
def interval226 : Interval := ⟨4, 16111602, 16240625, 767778300, 85308700, 0, -13390885150, [⟨7, 3, 1706221, 50⟩]⟩
theorem interval226_ok : interval226.valid := by decide +kernel
def interval227 : Interval := ⟨4, 16240626, 16369649, 759818700, 84424300, 0, -13252057600, [⟨7, 3, 1688536, 50⟩]⟩
theorem interval227_ok : interval227.valid := by decide +kernel
def interval228 : Interval := ⟨4, 16369650, 16498673, 648451200, 81056400, 0, -11183591200, [⟨6, 4, 1621188, 50⟩]⟩
theorem interval228_ok : interval228.valid := by decide +kernel
def interval229 : Interval := ⟨4, 16498674, 17530865, 0, 0, 0, -10833201300, [⟨6, 4, 1559114, 50⟩]⟩
theorem interval229_ok : interval229.valid := by decide +kernel
def interval230 : Interval := ⟨4, 17530866, 18563057, 0, 0, 0, -10433590200, [⟨6, 4, 1501616, 50⟩]⟩
theorem interval230_ok : interval230.valid := by decide +kernel
def interval231 : Interval := ⟨4, 18563058, 19595249, 0, 0, 0, -13301738150, [⟨7, 5, 1193361, 50⟩]⟩
theorem interval231_ok : interval231.valid := by decide +kernel
def interval232 : Interval := ⟨4, 19595250, 20627441, 0, 0, 0, -12831308500, [⟨7, 5, 1151170, 50⟩]⟩
theorem interval232_ok : interval232.valid := by decide +kernel
def interval233 : Interval := ⟨4, 20627442, 20701253, 1265293886, 97330299, 0, -16279191847, [⟨8, 6, 972255, 50⟩]⟩
theorem interval233_ok : interval233.valid := by decide +kernel
def interval234 : Interval := ⟨5, 13631472, 13836271, 0, 0, 309239602, -19686981750, [⟨9, 3, 1544457, 50⟩]⟩
theorem interval234_ok : interval234.valid := by decide +kernel
def interval235 : Interval := ⟨5, 13836272, 13938671, 0, 0, 306334798, -19502043000, [⟨9, 3, 1529952, 50⟩]⟩
theorem interval235_ok : interval235.valid := by decide +kernel
def interval236 : Interval := ⟨5, 13938672, 14041071, 0, 0, 306334798, -19502043000, [⟨9, 3, 1529952, 50⟩]⟩
theorem interval236_ok : interval236.valid := by decide +kernel
def interval237 : Interval := ⟨5, 14041072, 14143471, 0, 0, 306334802, -19502043000, [⟨9, 3, 1529952, 50⟩]⟩
theorem interval237_ok : interval237.valid := by decide +kernel
def interval238 : Interval := ⟨5, 14143472, 14245871, 0, 0, 306334802, -19502043000, [⟨9, 3, 1529952, 50⟩]⟩
theorem interval238_ok : interval238.valid := by decide +kernel
def interval239 : Interval := ⟨5, 14245872, 14348271, 0, 0, 303483998, -19320534000, [⟨9, 3, 1515716, 50⟩]⟩
theorem interval239_ok : interval239.valid := by decide +kernel
def interval240 : Interval := ⟨5, 14348272, 14399471, 303126800, 37890850, 227345100, -19358424850, [⟨9, 3, 1515716, 50⟩]⟩
theorem interval240_ok : interval240.valid := by decide +kernel
def interval241 : Interval := ⟨5, 14399472, 14450671, 303126800, 37890850, 227345100, -19358424850, [⟨9, 3, 1515716, 50⟩]⟩
theorem interval241_ok : interval241.valid := by decide +kernel
def interval242 : Interval := ⟨5, 14450672, 14515183, 303126800, 37890850, 227345100, -19358424850, [⟨9, 3, 1515716, 50⟩]⟩
theorem interval242_ok : interval242.valid := by decide +kernel
def interval243 : Interval := ⟨5, 14515184, 14547439, 303126800, 37890850, 227345100, -19358424850, [⟨9, 3, 1515716, 50⟩]⟩
theorem interval243_ok : interval243.valid := by decide +kernel
def interval244 : Interval := ⟨5, 14547440, 14579695, 303126800, 37890850, 227345100, -19358424850, [⟨9, 3, 1515716, 50⟩]⟩
theorem interval244_ok : interval244.valid := by decide +kernel
def interval245 : Interval := ⟨5, 14579696, 14611951, 303067200, 37883400, 227300400, -19358417400, [⟨9, 3, 1515716, 50⟩]⟩
theorem interval245_ok : interval245.valid := by decide +kernel
def interval246 : Interval := ⟨5, 14611952, 14644207, 300331600, 37541450, 225248700, -19179919700, [⟨9, 3, 1501743, 50⟩]⟩
theorem interval246_ok : interval246.valid := by decide +kernel
def interval247 : Interval := ⟨5, 14644208, 14652271, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval247_ok : interval247.valid := by decide +kernel
def interval248 : Interval := ⟨5, 14652272, 14660335, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval248_ok : interval248.valid := by decide +kernel
def interval249 : Interval := ⟨5, 14660336, 14668399, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval249_ok : interval249.valid := by decide +kernel
def interval250 : Interval := ⟨5, 14668400, 14676463, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval250_ok : interval250.valid := by decide +kernel
def interval251 : Interval := ⟨5, 14676464, 14684527, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval251_ok : interval251.valid := by decide +kernel
def interval252 : Interval := ⟨5, 14684528, 14692591, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval252_ok : interval252.valid := by decide +kernel
def interval253 : Interval := ⟨5, 14692592, 14700655, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval253_ok : interval253.valid := by decide +kernel
def interval254 : Interval := ⟨5, 14700656, 14708719, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval254_ok : interval254.valid := by decide +kernel
def interval255 : Interval := ⟨5, 14708720, 14716783, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval255_ok : interval255.valid := by decide +kernel
def interval256 : Interval := ⟨5, 14716784, 14724847, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval256_ok : interval256.valid := by decide +kernel
def interval257 : Interval := ⟨5, 14724848, 14732911, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval257_ok : interval257.valid := by decide +kernel
def interval258 : Interval := ⟨5, 14732912, 14740975, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval258_ok : interval258.valid := by decide +kernel
def interval259 : Interval := ⟨5, 14740976, 14749039, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval259_ok : interval259.valid := by decide +kernel
def interval260 : Interval := ⟨5, 14749040, 14757103, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval260_ok : interval260.valid := by decide +kernel
def interval261 : Interval := ⟨5, 14757104, 14765167, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval261_ok : interval261.valid := by decide +kernel
def interval262 : Interval := ⟨5, 14765168, 14773231, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval262_ok : interval262.valid := by decide +kernel
def interval263 : Interval := ⟨5, 14773232, 14781295, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval263_ok : interval263.valid := by decide +kernel
def interval264 : Interval := ⟨5, 14781296, 14789359, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval264_ok : interval264.valid := by decide +kernel
def interval265 : Interval := ⟨5, 14789360, 14797423, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval265_ok : interval265.valid := by decide +kernel
def interval266 : Interval := ⟨5, 14797424, 14805487, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval266_ok : interval266.valid := by decide +kernel
def interval267 : Interval := ⟨5, 14805488, 14813551, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval267_ok : interval267.valid := by decide +kernel
def interval268 : Interval := ⟨5, 14813552, 14821615, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval268_ok : interval268.valid := by decide +kernel
def interval269 : Interval := ⟨5, 14821616, 14829679, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval269_ok : interval269.valid := by decide +kernel
def interval270 : Interval := ⟨5, 14829680, 14837743, 356574800, 44571850, 89143700, -13843028350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval270_ok : interval270.valid := by decide +kernel
def interval271 : Interval := ⟨5, 14837744, 14845807, 356158800, 44519850, 89039700, -13842976350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval271_ok : interval271.valid := by decide +kernel
def interval272 : Interval := ⟨5, 14845808, 14853871, 356158800, 44519850, 89039700, -13842976350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval272_ok : interval272.valid := by decide +kernel
def interval273 : Interval := ⟨5, 14853872, 14861935, 356158800, 44519850, 89039700, -13842976350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval273_ok : interval273.valid := by decide +kernel
def interval274 : Interval := ⟨5, 14861936, 14869999, 356158800, 44519850, 89039700, -13842976350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval274_ok : interval274.valid := by decide +kernel
def interval275 : Interval := ⟨5, 14870000, 14878063, 356158800, 44519850, 89039700, -13842976350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval275_ok : interval275.valid := by decide +kernel
def interval276 : Interval := ⟨5, 14878064, 14886127, 356158800, 44519850, 89039700, -13842976350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval276_ok : interval276.valid := by decide +kernel
def interval277 : Interval := ⟨5, 14886128, 14894191, 356158800, 44519850, 89039700, -13842976350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval277_ok : interval277.valid := by decide +kernel
def interval278 : Interval := ⟨5, 14894192, 14902255, 356158800, 44519850, 89039700, -13842976350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval278_ok : interval278.valid := by decide +kernel
def interval279 : Interval := ⟨5, 14902256, 14910319, 356158800, 44519850, 89039700, -13842976350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval279_ok : interval279.valid := by decide +kernel
def interval280 : Interval := ⟨5, 14910320, 14918383, 356158800, 44519850, 89039700, -13842976350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval280_ok : interval280.valid := by decide +kernel
def interval281 : Interval := ⟨5, 14918384, 14926447, 356158800, 44519850, 89039700, -13842976350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval281_ok : interval281.valid := by decide +kernel
def interval282 : Interval := ⟨5, 14926448, 14934511, 356158800, 44519850, 89039700, -13842976350, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval282_ok : interval282.valid := by decide +kernel
def interval283 : Interval := ⟨5, 14934512, 14942575, 356089200, 44511150, 89022300, -13842967650, [⟨7, 3, 1780826, 50⟩]⟩
theorem interval283_ok : interval283.valid := by decide +kernel
def interval284 : Interval := ⟨5, 14942576, 14950639, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval284_ok : interval284.valid := by decide +kernel
def interval285 : Interval := ⟨5, 14950640, 14958703, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval285_ok : interval285.valid := by decide +kernel
def interval286 : Interval := ⟨5, 14958704, 14966767, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval286_ok : interval286.valid := by decide +kernel
def interval287 : Interval := ⟨5, 14966768, 14974831, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval287_ok : interval287.valid := by decide +kernel
def interval288 : Interval := ⟨5, 14974832, 14982895, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval288_ok : interval288.valid := by decide +kernel
def interval289 : Interval := ⟨5, 14982896, 14990959, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval289_ok : interval289.valid := by decide +kernel
def interval290 : Interval := ⟨5, 14990960, 14999023, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval290_ok : interval290.valid := by decide +kernel
def interval291 : Interval := ⟨5, 14999024, 15007087, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval291_ok : interval291.valid := by decide +kernel
def interval292 : Interval := ⟨5, 15007088, 15015151, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval292_ok : interval292.valid := by decide +kernel
def interval293 : Interval := ⟨5, 15015152, 15023215, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval293_ok : interval293.valid := by decide +kernel
def interval294 : Interval := ⟨5, 15023216, 15031279, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval294_ok : interval294.valid := by decide +kernel
def interval295 : Interval := ⟨5, 15031280, 15039343, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval295_ok : interval295.valid := by decide +kernel
def interval296 : Interval := ⟨5, 15039344, 15047407, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval296_ok : interval296.valid := by decide +kernel
def interval297 : Interval := ⟨5, 15047408, 15055471, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval297_ok : interval297.valid := by decide +kernel
def interval298 : Interval := ⟨5, 15055472, 15063535, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval298_ok : interval298.valid := by decide +kernel
def interval299 : Interval := ⟨5, 15063536, 15071599, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval299_ok : interval299.valid := by decide +kernel
def interval300 : Interval := ⟨5, 15071600, 15079663, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval300_ok : interval300.valid := by decide +kernel
def interval301 : Interval := ⟨5, 15079664, 15087727, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval301_ok : interval301.valid := by decide +kernel
def interval302 : Interval := ⟨5, 15087728, 15095791, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval302_ok : interval302.valid := by decide +kernel
def interval303 : Interval := ⟨5, 15095792, 15103855, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval303_ok : interval303.valid := by decide +kernel
def interval304 : Interval := ⟨5, 15103856, 15111919, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval304_ok : interval304.valid := by decide +kernel
def interval305 : Interval := ⟨5, 15111920, 15119983, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval305_ok : interval305.valid := by decide +kernel
def interval306 : Interval := ⟨5, 15119984, 15128047, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval306_ok : interval306.valid := by decide +kernel
def interval307 : Interval := ⟨5, 15128048, 15136111, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval307_ok : interval307.valid := by decide +kernel
def interval308 : Interval := ⟨5, 15136112, 15144175, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval308_ok : interval308.valid := by decide +kernel
def interval309 : Interval := ⟨5, 15144176, 15152239, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval309_ok : interval309.valid := by decide +kernel
def interval310 : Interval := ⟨5, 15152240, 15160303, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval310_ok : interval310.valid := by decide +kernel
def interval311 : Interval := ⟨5, 15160304, 15168367, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval311_ok : interval311.valid := by decide +kernel
def interval312 : Interval := ⟨5, 15168368, 15176431, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval312_ok : interval312.valid := by decide +kernel
def interval313 : Interval := ⟨5, 15176432, 15184495, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval313_ok : interval313.valid := by decide +kernel
def interval314 : Interval := ⟨5, 15184496, 15192559, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval314_ok : interval314.valid := by decide +kernel
def interval315 : Interval := ⟨5, 15192560, 15200623, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval315_ok : interval315.valid := by decide +kernel
def interval316 : Interval := ⟨5, 15200624, 15208687, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval316_ok : interval316.valid := by decide +kernel
def interval317 : Interval := ⟨5, 15208688, 15216751, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval317_ok : interval317.valid := by decide +kernel
def interval318 : Interval := ⟨5, 15216752, 15224815, 352718400, 44089800, 88179600, -13693312300, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval318_ok : interval318.valid := by decide +kernel
def interval319 : Interval := ⟨5, 15224816, 15232879, 352306800, 44038350, 88076700, -13693260850, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval319_ok : interval319.valid := by decide +kernel
def interval320 : Interval := ⟨5, 15232880, 15240943, 352306800, 44038350, 88076700, -13693260850, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval320_ok : interval320.valid := by decide +kernel
def interval321 : Interval := ⟨5, 15240944, 15249007, 352306800, 44038350, 88076700, -13693260850, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval321_ok : interval321.valid := by decide +kernel
def interval322 : Interval := ⟨5, 15249008, 15257071, 352306800, 44038350, 88076700, -13693260850, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval322_ok : interval322.valid := by decide +kernel
def interval323 : Interval := ⟨5, 15257072, 15265135, 352306800, 44038350, 88076700, -13693260850, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval323_ok : interval323.valid := by decide +kernel
def interval324 : Interval := ⟨5, 15265136, 15273199, 352306800, 44038350, 88076700, -13693260850, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval324_ok : interval324.valid := by decide +kernel
def interval325 : Interval := ⟨5, 15273200, 15281263, 352306800, 44038350, 88076700, -13693260850, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval325_ok : interval325.valid := by decide +kernel
def interval326 : Interval := ⟨5, 15281264, 15289327, 352306800, 44038350, 88076700, -13693260850, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval326_ok : interval326.valid := by decide +kernel
def interval327 : Interval := ⟨5, 15289328, 15297391, 352238000, 44029750, 88059500, -13693252250, [⟨7, 3, 1761570, 50⟩]⟩
theorem interval327_ok : interval327.valid := by decide +kernel
def interval328 : Interval := ⟨5, 15297392, 15305455, 348944600, 43618075, 87236150, -13546799575, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval328_ok : interval328.valid := by decide +kernel
def interval329 : Interval := ⟨5, 15305456, 15313519, 348944600, 43618075, 87236150, -13546799575, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval329_ok : interval329.valid := by decide +kernel
def interval330 : Interval := ⟨5, 15313520, 15321583, 348944600, 43618075, 87236150, -13546799575, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval330_ok : interval330.valid := by decide +kernel
def interval331 : Interval := ⟨5, 15321584, 15329647, 348944600, 43618075, 87236150, -13546799575, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval331_ok : interval331.valid := by decide +kernel
def interval332 : Interval := ⟨5, 15329648, 15337711, 348944600, 43618075, 87236150, -13546799575, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval332_ok : interval332.valid := by decide +kernel
def interval333 : Interval := ⟨5, 15337712, 15345775, 348944600, 43618075, 87236150, -13546799575, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval333_ok : interval333.valid := by decide +kernel
def interval334 : Interval := ⟨5, 15345776, 15353839, 348944600, 43618075, 87236150, -13546799575, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval334_ok : interval334.valid := by decide +kernel
def interval335 : Interval := ⟨5, 15353840, 15361903, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval335_ok : interval335.valid := by decide +kernel
def interval336 : Interval := ⟨5, 15361904, 15369967, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval336_ok : interval336.valid := by decide +kernel
def interval337 : Interval := ⟨5, 15369968, 15378031, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval337_ok : interval337.valid := by decide +kernel
def interval338 : Interval := ⟨5, 15378032, 15386095, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval338_ok : interval338.valid := by decide +kernel
def interval339 : Interval := ⟨5, 15386096, 15394159, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval339_ok : interval339.valid := by decide +kernel
def interval340 : Interval := ⟨5, 15394160, 15402223, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval340_ok : interval340.valid := by decide +kernel
def interval341 : Interval := ⟨5, 15402224, 15410287, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval341_ok : interval341.valid := by decide +kernel
def interval342 : Interval := ⟨5, 15410288, 15418351, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval342_ok : interval342.valid := by decide +kernel
def interval343 : Interval := ⟨5, 15418352, 15426415, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval343_ok : interval343.valid := by decide +kernel
def interval344 : Interval := ⟨5, 15426416, 15434479, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval344_ok : interval344.valid := by decide +kernel
def interval345 : Interval := ⟨5, 15434480, 15442543, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval345_ok : interval345.valid := by decide +kernel
def interval346 : Interval := ⟨5, 15442544, 15450607, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval346_ok : interval346.valid := by decide +kernel
def interval347 : Interval := ⟨5, 15450608, 15458671, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval347_ok : interval347.valid := by decide +kernel
def interval348 : Interval := ⟨5, 15458672, 15466735, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval348_ok : interval348.valid := by decide +kernel
def interval349 : Interval := ⟨5, 15466736, 15474799, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval349_ok : interval349.valid := by decide +kernel
def interval350 : Interval := ⟨5, 15474800, 15482863, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval350_ok : interval350.valid := by decide +kernel
def interval351 : Interval := ⟨5, 15482864, 15490927, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval351_ok : interval351.valid := by decide +kernel
def interval352 : Interval := ⟨5, 15490928, 15498991, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval352_ok : interval352.valid := by decide +kernel
def interval353 : Interval := ⟨5, 15498992, 15507055, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval353_ok : interval353.valid := by decide +kernel
def interval354 : Interval := ⟨5, 15507056, 15515119, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval354_ok : interval354.valid := by decide +kernel
def interval355 : Interval := ⟨5, 15515120, 15523183, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval355_ok : interval355.valid := by decide +kernel
def interval356 : Interval := ⟨5, 15523184, 15531247, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval356_ok : interval356.valid := by decide +kernel
def interval357 : Interval := ⟨5, 15531248, 15539311, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval357_ok : interval357.valid := by decide +kernel
def interval358 : Interval := ⟨5, 15539312, 15547375, 348537200, 43567150, 87134300, -13546748650, [⟨7, 3, 1742726, 50⟩]⟩
theorem interval358_ok : interval358.valid := by decide +kernel
def interval359 : Interval := ⟨5, 15547376, 15611887, 668414400, 83551800, 0, -11527887900, [⟨6, 4, 1671086, 50⟩]⟩
theorem interval359_ok : interval359.valid := by decide +kernel
def interval360 : Interval := ⟨5, 15611888, 15740911, 668414400, 83551800, 0, -11527887900, [⟨6, 4, 1671086, 50⟩]⟩
theorem interval360_ok : interval360.valid := by decide +kernel
def interval361 : Interval := ⟨5, 15740912, 15869935, 661624800, 82703100, 0, -11410794700, [⟨6, 4, 1654116, 50⟩]⟩
theorem interval361_ok : interval361.valid := by decide +kernel
def interval362 : Interval := ⟨5, 15869936, 15998959, 767778300, 85308700, 0, -13390885150, [⟨7, 3, 1706221, 50⟩]⟩
theorem interval362_ok : interval362.valid := by decide +kernel
def interval363 : Interval := ⟨5, 15998960, 16127983, 767778300, 85308700, 0, -13390885150, [⟨7, 3, 1706221, 50⟩]⟩
theorem interval363_ok : interval363.valid := by decide +kernel
def interval364 : Interval := ⟨5, 16127984, 16257007, 767778300, 85308700, 0, -13390885150, [⟨7, 3, 1706221, 50⟩]⟩
theorem interval364_ok : interval364.valid := by decide +kernel
def interval365 : Interval := ⟨5, 16257008, 16386031, 759818700, 84424300, 0, -13252057600, [⟨7, 3, 1688536, 50⟩]⟩
theorem interval365_ok : interval365.valid := by decide +kernel
def interval366 : Interval := ⟨5, 16386032, 16515055, 648451200, 81056400, 0, -11183591200, [⟨6, 4, 1621188, 50⟩]⟩
theorem interval366_ok : interval366.valid := by decide +kernel
def interval367 : Interval := ⟨5, 16515056, 17547247, 0, 0, 0, -10833201300, [⟨6, 4, 1559114, 50⟩]⟩
theorem interval367_ok : interval367.valid := by decide +kernel
def interval368 : Interval := ⟨5, 17547248, 18579439, 0, 0, 0, -10433590200, [⟨6, 4, 1501616, 50⟩]⟩
theorem interval368_ok : interval368.valid := by decide +kernel
def interval369 : Interval := ⟨5, 18579440, 19611631, 0, 0, 0, -13301738150, [⟨7, 5, 1193361, 50⟩]⟩
theorem interval369_ok : interval369.valid := by decide +kernel
def interval370 : Interval := ⟨5, 19611632, 20643823, 0, 0, 0, -12831308500, [⟨7, 5, 1151170, 50⟩]⟩
theorem interval370_ok : interval370.valid := by decide +kernel
def interval371 : Interval := ⟨5, 20643824, 20701253, 1265293886, 97330299, 0, -16279191847, [⟨8, 6, 972255, 50⟩]⟩
theorem interval371_ok : interval371.valid := by decide +kernel
def interval372 : Interval := ⟨6, 15728622, 15793133, 1315111500, 146123500, 109592625, -18919321250, [⟨9, 3, 1461327, 50⟩]⟩
theorem interval372_ok : interval372.valid := by decide +kernel
def interval373 : Interval := ⟨6, 15793134, 15857645, 1315111500, 146123500, 109592625, -18919321250, [⟨9, 3, 1461327, 50⟩]⟩
theorem interval373_ok : interval373.valid := by decide +kernel
def interval374 : Interval := ⟨6, 15857646, 15986669, 776814300, 86312700, 0, -13532850400, [⟨7, 3, 1724280, 50⟩]⟩
theorem interval374_ok : interval374.valid := by decide +kernel
def interval375 : Interval := ⟨6, 15986670, 16115693, 768676950, 85408550, 0, -13391084850, [⟨7, 3, 1706221, 50⟩]⟩
theorem interval375_ok : interval375.valid := by decide +kernel
def interval376 : Interval := ⟨6, 16115694, 16244717, 768676950, 85408550, 0, -13391084850, [⟨7, 3, 1706221, 50⟩]⟩
theorem interval376_ok : interval376.valid := by decide +kernel
def interval377 : Interval := ⟨6, 16244718, 16373741, 760708350, 84523150, 0, -13252255300, [⟨7, 3, 1688536, 50⟩]⟩
theorem interval377_ok : interval377.valid := by decide +kernel
def interval378 : Interval := ⟨6, 16373742, 16502765, 759818700, 84424300, 0, -13252057600, [⟨7, 3, 1688536, 50⟩]⟩
theorem interval378_ok : interval378.valid := by decide +kernel
def interval379 : Interval := ⟨6, 16502766, 16760813, 0, 0, 0, -11153575450, [⟨6, 4, 1605211, 50⟩]⟩
theorem interval379_ok : interval379.valid := by decide +kernel
def interval380 : Interval := ⟨6, 16760814, 17793005, 0, 0, 0, -10730452500, [⟨6, 4, 1544330, 50⟩]⟩
theorem interval380_ok : interval380.valid := by decide +kernel
def interval381 : Interval := ⟨6, 17793006, 18825197, 0, 0, 0, -10338250100, [⟨6, 4, 1487898, 50⟩]⟩
theorem interval381_ok : interval381.valid := by decide +kernel
def interval382 : Interval := ⟨6, 18825198, 19857389, 0, 0, 0, -13204911550, [⟨7, 5, 1184677, 50⟩]⟩
theorem interval382_ok : interval382.valid := by decide +kernel
def interval383 : Interval := ⟨6, 19857390, 20701253, 0, 0, 0, -12831308500, [⟨7, 5, 1151170, 50⟩]⟩
theorem interval383_ok : interval383.valid := by decide +kernel
def interval384 : Interval := ⟨7, 17825772, 18857963, 0, 0, 0, -10338250100, [⟨6, 4, 1487898, 50⟩]⟩
theorem interval384_ok : interval384.valid := by decide +kernel
def interval385 : Interval := ⟨7, 18857964, 19890155, 0, 0, 0, -13109489850, [⟨7, 5, 1176119, 50⟩]⟩
theorem interval385_ok : interval385.valid := by decide +kernel
def interval386 : Interval := ⟨7, 19890156, 20701253, 0, 0, 0, -12831308500, [⟨7, 5, 1151170, 50⟩]⟩
theorem interval386_ok : interval386.valid := by decide +kernel
def interval387 : Interval := ⟨8, 19922922, 20701253, 0, 0, 0, -12831308500, [⟨7, 5, 1151170, 50⟩]⟩
theorem interval387_ok : interval387.valid := by decide +kernel
theorem interval_cover (b W:ℕ) (hb:b≤8)
  (hlo:(3+2*b)*wY-3≤W) (hhi:W≤20701253):
  ∃ c:Interval,c.valid∧c.b=b∧c.lower≤W∧W≤c.upper:=by
 norm_num [wY] at hlo
 interval_cases b
 ·by_cases split12435449 : W ≤ 12435449
  ·by_cases split7274489 : W ≤ 7274489
   ·by_cases split5210105 : W ≤ 5210105
    ·by_cases split4177913 : W ≤ 4177913
     ·exact ⟨interval0, interval0_ok, rfl, by change 3145722 ≤ W; omega, by change W ≤ 4177913; omega⟩
     ·exact ⟨interval1, interval1_ok, rfl, by change 4177914 ≤ W; omega, by change W ≤ 5210105; omega⟩
    ·by_cases split6242297 : W ≤ 6242297
     ·exact ⟨interval2, interval2_ok, rfl, by change 5210106 ≤ W; omega, by change W ≤ 6242297; omega⟩
     ·exact ⟨interval3, interval3_ok, rfl, by change 6242298 ≤ W; omega, by change W ≤ 7274489; omega⟩
   ·by_cases split9338873 : W ≤ 9338873
    ·by_cases split8306681 : W ≤ 8306681
     ·exact ⟨interval4, interval4_ok, rfl, by change 7274490 ≤ W; omega, by change W ≤ 8306681; omega⟩
     ·exact ⟨interval5, interval5_ok, rfl, by change 8306682 ≤ W; omega, by change W ≤ 9338873; omega⟩
    ·by_cases split10371065 : W ≤ 10371065
     ·exact ⟨interval6, interval6_ok, rfl, by change 9338874 ≤ W; omega, by change W ≤ 10371065; omega⟩
     ·by_cases split11403257 : W ≤ 11403257
      ·exact ⟨interval7, interval7_ok, rfl, by change 10371066 ≤ W; omega, by change W ≤ 11403257; omega⟩
      ·exact ⟨interval8, interval8_ok, rfl, by change 11403258 ≤ W; omega, by change W ≤ 12435449; omega⟩
  ·by_cases split16564217 : W ≤ 16564217
   ·by_cases split14499833 : W ≤ 14499833
    ·by_cases split13467641 : W ≤ 13467641
     ·exact ⟨interval9, interval9_ok, rfl, by change 12435450 ≤ W; omega, by change W ≤ 13467641; omega⟩
     ·exact ⟨interval10, interval10_ok, rfl, by change 13467642 ≤ W; omega, by change W ≤ 14499833; omega⟩
    ·by_cases split15532025 : W ≤ 15532025
     ·exact ⟨interval11, interval11_ok, rfl, by change 14499834 ≤ W; omega, by change W ≤ 15532025; omega⟩
     ·exact ⟨interval12, interval12_ok, rfl, by change 15532026 ≤ W; omega, by change W ≤ 16564217; omega⟩
   ·by_cases split18628601 : W ≤ 18628601
    ·by_cases split17596409 : W ≤ 17596409
     ·exact ⟨interval13, interval13_ok, rfl, by change 16564218 ≤ W; omega, by change W ≤ 17596409; omega⟩
     ·exact ⟨interval14, interval14_ok, rfl, by change 17596410 ≤ W; omega, by change W ≤ 18628601; omega⟩
    ·by_cases split19660793 : W ≤ 19660793
     ·exact ⟨interval15, interval15_ok, rfl, by change 18628602 ≤ W; omega, by change W ≤ 19660793; omega⟩
     ·by_cases split20692985 : W ≤ 20692985
      ·exact ⟨interval16, interval16_ok, rfl, by change 19660794 ≤ W; omega, by change W ≤ 20692985; omega⟩
      ·exact ⟨interval17, interval17_ok, rfl, by change 20692986 ≤ W; omega, by change W ≤ 20701253; omega⟩
 ·by_cases split12468215 : W ≤ 12468215
  ·by_cases split8339447 : W ≤ 8339447
   ·by_cases split6275063 : W ≤ 6275063
    ·exact ⟨interval18, interval18_ok, rfl, by change 5242872 ≤ W; omega, by change W ≤ 6275063; omega⟩
    ·by_cases split7307255 : W ≤ 7307255
     ·exact ⟨interval19, interval19_ok, rfl, by change 6275064 ≤ W; omega, by change W ≤ 7307255; omega⟩
     ·exact ⟨interval20, interval20_ok, rfl, by change 7307256 ≤ W; omega, by change W ≤ 8339447; omega⟩
   ·by_cases split10403831 : W ≤ 10403831
    ·by_cases split9371639 : W ≤ 9371639
     ·exact ⟨interval21, interval21_ok, rfl, by change 8339448 ≤ W; omega, by change W ≤ 9371639; omega⟩
     ·exact ⟨interval22, interval22_ok, rfl, by change 9371640 ≤ W; omega, by change W ≤ 10403831; omega⟩
    ·by_cases split11436023 : W ≤ 11436023
     ·exact ⟨interval23, interval23_ok, rfl, by change 10403832 ≤ W; omega, by change W ≤ 11436023; omega⟩
     ·exact ⟨interval24, interval24_ok, rfl, by change 11436024 ≤ W; omega, by change W ≤ 12468215; omega⟩
  ·by_cases split16596983 : W ≤ 16596983
   ·by_cases split14532599 : W ≤ 14532599
    ·by_cases split13500407 : W ≤ 13500407
     ·exact ⟨interval25, interval25_ok, rfl, by change 12468216 ≤ W; omega, by change W ≤ 13500407; omega⟩
     ·exact ⟨interval26, interval26_ok, rfl, by change 13500408 ≤ W; omega, by change W ≤ 14532599; omega⟩
    ·by_cases split15564791 : W ≤ 15564791
     ·exact ⟨interval27, interval27_ok, rfl, by change 14532600 ≤ W; omega, by change W ≤ 15564791; omega⟩
     ·exact ⟨interval28, interval28_ok, rfl, by change 15564792 ≤ W; omega, by change W ≤ 16596983; omega⟩
   ·by_cases split18661367 : W ≤ 18661367
    ·by_cases split17629175 : W ≤ 17629175
     ·exact ⟨interval29, interval29_ok, rfl, by change 16596984 ≤ W; omega, by change W ≤ 17629175; omega⟩
     ·exact ⟨interval30, interval30_ok, rfl, by change 17629176 ≤ W; omega, by change W ≤ 18661367; omega⟩
    ·by_cases split19693559 : W ≤ 19693559
     ·exact ⟨interval31, interval31_ok, rfl, by change 18661368 ≤ W; omega, by change W ≤ 19693559; omega⟩
     ·exact ⟨interval32, interval32_ok, rfl, by change 19693560 ≤ W; omega, by change W ≤ 20701253; omega⟩
 ·by_cases split13533173 : W ≤ 13533173
  ·by_cases split11984885 : W ≤ 11984885
   ·by_cases split9404405 : W ≤ 9404405
    ·by_cases split8372213 : W ≤ 8372213
     ·exact ⟨interval33, interval33_ok, rfl, by change 7340022 ≤ W; omega, by change W ≤ 8372213; omega⟩
     ·exact ⟨interval34, interval34_ok, rfl, by change 8372214 ≤ W; omega, by change W ≤ 9404405; omega⟩
    ·by_cases split10436597 : W ≤ 10436597
     ·exact ⟨interval35, interval35_ok, rfl, by change 9404406 ≤ W; omega, by change W ≤ 10436597; omega⟩
     ·by_cases split11468789 : W ≤ 11468789
      ·exact ⟨interval36, interval36_ok, rfl, by change 10436598 ≤ W; omega, by change W ≤ 11468789; omega⟩
      ·exact ⟨interval37, interval37_ok, rfl, by change 11468790 ≤ W; omega, by change W ≤ 11984885; omega⟩
   ·by_cases split12759029 : W ≤ 12759029
    ·by_cases split12500981 : W ≤ 12500981
     ·exact ⟨interval38, interval38_ok, rfl, by change 11984886 ≤ W; omega, by change W ≤ 12500981; omega⟩
     ·exact ⟨interval39, interval39_ok, rfl, by change 12500982 ≤ W; omega, by change W ≤ 12759029; omega⟩
    ·by_cases split13017077 : W ≤ 13017077
     ·exact ⟨interval40, interval40_ok, rfl, by change 12759030 ≤ W; omega, by change W ≤ 13017077; omega⟩
     ·by_cases split13275125 : W ≤ 13275125
      ·exact ⟨interval41, interval41_ok, rfl, by change 13017078 ≤ W; omega, by change W ≤ 13275125; omega⟩
      ·exact ⟨interval42, interval42_ok, rfl, by change 13275126 ≤ W; omega, by change W ≤ 13533173; omega⟩
  ·by_cases split15597557 : W ≤ 15597557
   ·by_cases split14049269 : W ≤ 14049269
    ·by_cases split13791221 : W ≤ 13791221
     ·exact ⟨interval43, interval43_ok, rfl, by change 13533174 ≤ W; omega, by change W ≤ 13791221; omega⟩
     ·exact ⟨interval44, interval44_ok, rfl, by change 13791222 ≤ W; omega, by change W ≤ 14049269; omega⟩
    ·by_cases split14565365 : W ≤ 14565365
     ·exact ⟨interval45, interval45_ok, rfl, by change 14049270 ≤ W; omega, by change W ≤ 14565365; omega⟩
     ·by_cases split15081461 : W ≤ 15081461
      ·exact ⟨interval46, interval46_ok, rfl, by change 14565366 ≤ W; omega, by change W ≤ 15081461; omega⟩
      ·exact ⟨interval47, interval47_ok, rfl, by change 15081462 ≤ W; omega, by change W ≤ 15597557; omega⟩
   ·by_cases split17661941 : W ≤ 17661941
    ·by_cases split16629749 : W ≤ 16629749
     ·exact ⟨interval48, interval48_ok, rfl, by change 15597558 ≤ W; omega, by change W ≤ 16629749; omega⟩
     ·exact ⟨interval49, interval49_ok, rfl, by change 16629750 ≤ W; omega, by change W ≤ 17661941; omega⟩
    ·by_cases split18694133 : W ≤ 18694133
     ·exact ⟨interval50, interval50_ok, rfl, by change 17661942 ≤ W; omega, by change W ≤ 18694133; omega⟩
     ·by_cases split19726325 : W ≤ 19726325
      ·exact ⟨interval51, interval51_ok, rfl, by change 18694134 ≤ W; omega, by change W ≤ 19726325; omega⟩
      ·exact ⟨interval52, interval52_ok, rfl, by change 19726326 ≤ W; omega, by change W ≤ 20701253; omega⟩
 ·by_cases split14788595 : W ≤ 14788595
  ·by_cases split14088179 : W ≤ 14088179
   ·by_cases split13049843 : W ≤ 13049843
    ·by_cases split11501555 : W ≤ 11501555
     ·by_cases split10469363 : W ≤ 10469363
      ·exact ⟨interval53, interval53_ok, rfl, by change 9437172 ≤ W; omega, by change W ≤ 10469363; omega⟩
      ·exact ⟨interval54, interval54_ok, rfl, by change 10469364 ≤ W; omega, by change W ≤ 11501555; omega⟩
     ·by_cases split12017651 : W ≤ 12017651
      ·exact ⟨interval55, interval55_ok, rfl, by change 11501556 ≤ W; omega, by change W ≤ 12017651; omega⟩
      ·by_cases split12533747 : W ≤ 12533747
       ·exact ⟨interval56, interval56_ok, rfl, by change 12017652 ≤ W; omega, by change W ≤ 12533747; omega⟩
       ·exact ⟨interval57, interval57_ok, rfl, by change 12533748 ≤ W; omega, by change W ≤ 13049843; omega⟩
    ·by_cases split13565939 : W ≤ 13565939
     ·by_cases split13307891 : W ≤ 13307891
      ·exact ⟨interval58, interval58_ok, rfl, by change 13049844 ≤ W; omega, by change W ≤ 13307891; omega⟩
      ·exact ⟨interval59, interval59_ok, rfl, by change 13307892 ≤ W; omega, by change W ≤ 13565939; omega⟩
     ·by_cases split13774835 : W ≤ 13774835
      ·exact ⟨interval60, interval60_ok, rfl, by change 13565940 ≤ W; omega, by change W ≤ 13774835; omega⟩
      ·by_cases split13983731 : W ≤ 13983731
       ·exact ⟨interval61, interval61_ok, rfl, by change 13774836 ≤ W; omega, by change W ≤ 13983731; omega⟩
       ·exact ⟨interval62, interval62_ok, rfl, by change 13983732 ≤ W; omega, by change W ≤ 14088179; omega⟩
   ·by_cases split14433779 : W ≤ 14433779
    ·by_cases split14297075 : W ≤ 14297075
     ·by_cases split14192627 : W ≤ 14192627
      ·exact ⟨interval63, interval63_ok, rfl, by change 14088180 ≤ W; omega, by change W ≤ 14192627; omega⟩
      ·exact ⟨interval64, interval64_ok, rfl, by change 14192628 ≤ W; omega, by change W ≤ 14297075; omega⟩
     ·by_cases split14349299 : W ≤ 14349299
      ·exact ⟨interval65, interval65_ok, rfl, by change 14297076 ≤ W; omega, by change W ≤ 14349299; omega⟩
      ·by_cases split14401523 : W ≤ 14401523
       ·exact ⟨interval66, interval66_ok, rfl, by change 14349300 ≤ W; omega, by change W ≤ 14401523; omega⟩
       ·exact ⟨interval67, interval67_ok, rfl, by change 14401524 ≤ W; omega, by change W ≤ 14433779; omega⟩
    ·by_cases split14530547 : W ≤ 14530547
     ·by_cases split14466035 : W ≤ 14466035
      ·exact ⟨interval68, interval68_ok, rfl, by change 14433780 ≤ W; omega, by change W ≤ 14466035; omega⟩
      ·exact ⟨interval69, interval69_ok, rfl, by change 14466036 ≤ W; omega, by change W ≤ 14530547; omega⟩
     ·by_cases split14595059 : W ≤ 14595059
      ·exact ⟨interval70, interval70_ok, rfl, by change 14530548 ≤ W; omega, by change W ≤ 14595059; omega⟩
      ·by_cases split14659571 : W ≤ 14659571
       ·exact ⟨interval71, interval71_ok, rfl, by change 14595060 ≤ W; omega, by change W ≤ 14659571; omega⟩
       ·exact ⟨interval72, interval72_ok, rfl, by change 14659572 ≤ W; omega, by change W ≤ 14788595; omega⟩
  ·by_cases split15949811 : W ≤ 15949811
   ·by_cases split15304691 : W ≤ 15304691
    ·by_cases split14982131 : W ≤ 14982131
     ·by_cases split14917619 : W ≤ 14917619
      ·exact ⟨interval73, interval73_ok, rfl, by change 14788596 ≤ W; omega, by change W ≤ 14917619; omega⟩
      ·exact ⟨interval74, interval74_ok, rfl, by change 14917620 ≤ W; omega, by change W ≤ 14982131; omega⟩
     ·by_cases split15046643 : W ≤ 15046643
      ·exact ⟨interval75, interval75_ok, rfl, by change 14982132 ≤ W; omega, by change W ≤ 15046643; omega⟩
      ·by_cases split15175667 : W ≤ 15175667
       ·exact ⟨interval76, interval76_ok, rfl, by change 15046644 ≤ W; omega, by change W ≤ 15175667; omega⟩
       ·exact ⟨interval77, interval77_ok, rfl, by change 15175668 ≤ W; omega, by change W ≤ 15304691; omega⟩
    ·by_cases split15562739 : W ≤ 15562739
     ·by_cases split15433715 : W ≤ 15433715
      ·exact ⟨interval78, interval78_ok, rfl, by change 15304692 ≤ W; omega, by change W ≤ 15433715; omega⟩
      ·exact ⟨interval79, interval79_ok, rfl, by change 15433716 ≤ W; omega, by change W ≤ 15562739; omega⟩
     ·by_cases split15691763 : W ≤ 15691763
      ·exact ⟨interval80, interval80_ok, rfl, by change 15562740 ≤ W; omega, by change W ≤ 15691763; omega⟩
      ·by_cases split15820787 : W ≤ 15820787
       ·exact ⟨interval81, interval81_ok, rfl, by change 15691764 ≤ W; omega, by change W ≤ 15820787; omega⟩
       ·exact ⟨interval82, interval82_ok, rfl, by change 15820788 ≤ W; omega, by change W ≤ 15949811; omega⟩
   ·by_cases split16982003 : W ≤ 16982003
    ·by_cases split16207859 : W ≤ 16207859
     ·by_cases split16078835 : W ≤ 16078835
      ·exact ⟨interval83, interval83_ok, rfl, by change 15949812 ≤ W; omega, by change W ≤ 16078835; omega⟩
      ·exact ⟨interval84, interval84_ok, rfl, by change 16078836 ≤ W; omega, by change W ≤ 16207859; omega⟩
     ·by_cases split16336883 : W ≤ 16336883
      ·exact ⟨interval85, interval85_ok, rfl, by change 16207860 ≤ W; omega, by change W ≤ 16336883; omega⟩
      ·by_cases split16465907 : W ≤ 16465907
       ·exact ⟨interval86, interval86_ok, rfl, by change 16336884 ≤ W; omega, by change W ≤ 16465907; omega⟩
       ·exact ⟨interval87, interval87_ok, rfl, by change 16465908 ≤ W; omega, by change W ≤ 16982003; omega⟩
    ·by_cases split18530291 : W ≤ 18530291
     ·by_cases split17498099 : W ≤ 17498099
      ·exact ⟨interval88, interval88_ok, rfl, by change 16982004 ≤ W; omega, by change W ≤ 17498099; omega⟩
      ·exact ⟨interval89, interval89_ok, rfl, by change 17498100 ≤ W; omega, by change W ≤ 18530291; omega⟩
     ·by_cases split19562483 : W ≤ 19562483
      ·exact ⟨interval90, interval90_ok, rfl, by change 18530292 ≤ W; omega, by change W ≤ 19562483; omega⟩
      ·by_cases split20594675 : W ≤ 20594675
       ·exact ⟨interval91, interval91_ok, rfl, by change 19562484 ≤ W; omega, by change W ≤ 20594675; omega⟩
       ·exact ⟨interval92, interval92_ok, rfl, by change 20594676 ≤ W; omega, by change W ≤ 20701253; omega⟩
 ·by_cases split15079409 : W ≤ 15079409
  ·by_cases split14797169 : W ≤ 14797169
   ·by_cases split14498801 : W ≤ 14498801
    ·by_cases split13703153 : W ≤ 13703153
     ·by_cases split13082609 : W ≤ 13082609
      ·by_cases split12566513 : W ≤ 12566513
       ·by_cases split12050417 : W ≤ 12050417
        ·exact ⟨interval93, interval93_ok, rfl, by change 11534322 ≤ W; omega, by change W ≤ 12050417; omega⟩
        ·exact ⟨interval94, interval94_ok, rfl, by change 12050418 ≤ W; omega, by change W ≤ 12566513; omega⟩
       ·by_cases split12824561 : W ≤ 12824561
        ·exact ⟨interval95, interval95_ok, rfl, by change 12566514 ≤ W; omega, by change W ≤ 12824561; omega⟩
        ·exact ⟨interval96, interval96_ok, rfl, by change 12824562 ≤ W; omega, by change W ≤ 13082609; omega⟩
      ·by_cases split13469681 : W ≤ 13469681
       ·by_cases split13340657 : W ≤ 13340657
        ·exact ⟨interval97, interval97_ok, rfl, by change 13082610 ≤ W; omega, by change W ≤ 13340657; omega⟩
        ·exact ⟨interval98, interval98_ok, rfl, by change 13340658 ≤ W; omega, by change W ≤ 13469681; omega⟩
       ·by_cases split13598705 : W ≤ 13598705
        ·exact ⟨interval99, interval99_ok, rfl, by change 13469682 ≤ W; omega, by change W ≤ 13598705; omega⟩
        ·exact ⟨interval100, interval100_ok, rfl, by change 13598706 ≤ W; omega, by change W ≤ 13703153; omega⟩
     ·by_cases split14120945 : W ≤ 14120945
      ·by_cases split13912049 : W ≤ 13912049
       ·by_cases split13807601 : W ≤ 13807601
        ·exact ⟨interval101, interval101_ok, rfl, by change 13703154 ≤ W; omega, by change W ≤ 13807601; omega⟩
        ·exact ⟨interval102, interval102_ok, rfl, by change 13807602 ≤ W; omega, by change W ≤ 13912049; omega⟩
       ·by_cases split14016497 : W ≤ 14016497
        ·exact ⟨interval103, interval103_ok, rfl, by change 13912050 ≤ W; omega, by change W ≤ 14016497; omega⟩
        ·exact ⟨interval104, interval104_ok, rfl, by change 14016498 ≤ W; omega, by change W ≤ 14120945; omega⟩
      ·by_cases split14329841 : W ≤ 14329841
       ·by_cases split14225393 : W ≤ 14225393
        ·exact ⟨interval105, interval105_ok, rfl, by change 14120946 ≤ W; omega, by change W ≤ 14225393; omega⟩
        ·exact ⟨interval106, interval106_ok, rfl, by change 14225394 ≤ W; omega, by change W ≤ 14329841; omega⟩
       ·by_cases split14382065 : W ≤ 14382065
        ·exact ⟨interval107, interval107_ok, rfl, by change 14329842 ≤ W; omega, by change W ≤ 14382065; omega⟩
        ·by_cases split14434289 : W ≤ 14434289
         ·exact ⟨interval108, interval108_ok, rfl, by change 14382066 ≤ W; omega, by change W ≤ 14434289; omega⟩
         ·exact ⟨interval109, interval109_ok, rfl, by change 14434290 ≤ W; omega, by change W ≤ 14498801; omega⟩
    ·by_cases split14724593 : W ≤ 14724593
     ·by_cases split14660081 : W ≤ 14660081
      ·by_cases split14595569 : W ≤ 14595569
       ·by_cases split14563313 : W ≤ 14563313
        ·exact ⟨interval110, interval110_ok, rfl, by change 14498802 ≤ W; omega, by change W ≤ 14563313; omega⟩
        ·exact ⟨interval111, interval111_ok, rfl, by change 14563314 ≤ W; omega, by change W ≤ 14595569; omega⟩
       ·by_cases split14627825 : W ≤ 14627825
        ·exact ⟨interval112, interval112_ok, rfl, by change 14595570 ≤ W; omega, by change W ≤ 14627825; omega⟩
        ·exact ⟨interval113, interval113_ok, rfl, by change 14627826 ≤ W; omega, by change W ≤ 14660081; omega⟩
      ·by_cases split14700401 : W ≤ 14700401
       ·by_cases split14692337 : W ≤ 14692337
        ·exact ⟨interval114, interval114_ok, rfl, by change 14660082 ≤ W; omega, by change W ≤ 14692337; omega⟩
        ·exact ⟨interval115, interval115_ok, rfl, by change 14692338 ≤ W; omega, by change W ≤ 14700401; omega⟩
       ·by_cases split14708465 : W ≤ 14708465
        ·exact ⟨interval116, interval116_ok, rfl, by change 14700402 ≤ W; omega, by change W ≤ 14708465; omega⟩
        ·by_cases split14716529 : W ≤ 14716529
         ·exact ⟨interval117, interval117_ok, rfl, by change 14708466 ≤ W; omega, by change W ≤ 14716529; omega⟩
         ·exact ⟨interval118, interval118_ok, rfl, by change 14716530 ≤ W; omega, by change W ≤ 14724593; omega⟩
     ·by_cases split14756849 : W ≤ 14756849
      ·by_cases split14740721 : W ≤ 14740721
       ·by_cases split14732657 : W ≤ 14732657
        ·exact ⟨interval119, interval119_ok, rfl, by change 14724594 ≤ W; omega, by change W ≤ 14732657; omega⟩
        ·exact ⟨interval120, interval120_ok, rfl, by change 14732658 ≤ W; omega, by change W ≤ 14740721; omega⟩
       ·by_cases split14748785 : W ≤ 14748785
        ·exact ⟨interval121, interval121_ok, rfl, by change 14740722 ≤ W; omega, by change W ≤ 14748785; omega⟩
        ·exact ⟨interval122, interval122_ok, rfl, by change 14748786 ≤ W; omega, by change W ≤ 14756849; omega⟩
      ·by_cases split14772977 : W ≤ 14772977
       ·by_cases split14764913 : W ≤ 14764913
        ·exact ⟨interval123, interval123_ok, rfl, by change 14756850 ≤ W; omega, by change W ≤ 14764913; omega⟩
        ·exact ⟨interval124, interval124_ok, rfl, by change 14764914 ≤ W; omega, by change W ≤ 14772977; omega⟩
       ·by_cases split14781041 : W ≤ 14781041
        ·exact ⟨interval125, interval125_ok, rfl, by change 14772978 ≤ W; omega, by change W ≤ 14781041; omega⟩
        ·by_cases split14789105 : W ≤ 14789105
         ·exact ⟨interval126, interval126_ok, rfl, by change 14781042 ≤ W; omega, by change W ≤ 14789105; omega⟩
         ·exact ⟨interval127, interval127_ok, rfl, by change 14789106 ≤ W; omega, by change W ≤ 14797169; omega⟩
   ·by_cases split14934257 : W ≤ 14934257
    ·by_cases split14861681 : W ≤ 14861681
     ·by_cases split14829425 : W ≤ 14829425
      ·by_cases split14813297 : W ≤ 14813297
       ·by_cases split14805233 : W ≤ 14805233
        ·exact ⟨interval128, interval128_ok, rfl, by change 14797170 ≤ W; omega, by change W ≤ 14805233; omega⟩
        ·exact ⟨interval129, interval129_ok, rfl, by change 14805234 ≤ W; omega, by change W ≤ 14813297; omega⟩
       ·by_cases split14821361 : W ≤ 14821361
        ·exact ⟨interval130, interval130_ok, rfl, by change 14813298 ≤ W; omega, by change W ≤ 14821361; omega⟩
        ·exact ⟨interval131, interval131_ok, rfl, by change 14821362 ≤ W; omega, by change W ≤ 14829425; omega⟩
      ·by_cases split14845553 : W ≤ 14845553
       ·by_cases split14837489 : W ≤ 14837489
        ·exact ⟨interval132, interval132_ok, rfl, by change 14829426 ≤ W; omega, by change W ≤ 14837489; omega⟩
        ·exact ⟨interval133, interval133_ok, rfl, by change 14837490 ≤ W; omega, by change W ≤ 14845553; omega⟩
       ·by_cases split14853617 : W ≤ 14853617
        ·exact ⟨interval134, interval134_ok, rfl, by change 14845554 ≤ W; omega, by change W ≤ 14853617; omega⟩
        ·exact ⟨interval135, interval135_ok, rfl, by change 14853618 ≤ W; omega, by change W ≤ 14861681; omega⟩
     ·by_cases split14893937 : W ≤ 14893937
      ·by_cases split14877809 : W ≤ 14877809
       ·by_cases split14869745 : W ≤ 14869745
        ·exact ⟨interval136, interval136_ok, rfl, by change 14861682 ≤ W; omega, by change W ≤ 14869745; omega⟩
        ·exact ⟨interval137, interval137_ok, rfl, by change 14869746 ≤ W; omega, by change W ≤ 14877809; omega⟩
       ·by_cases split14885873 : W ≤ 14885873
        ·exact ⟨interval138, interval138_ok, rfl, by change 14877810 ≤ W; omega, by change W ≤ 14885873; omega⟩
        ·exact ⟨interval139, interval139_ok, rfl, by change 14885874 ≤ W; omega, by change W ≤ 14893937; omega⟩
      ·by_cases split14910065 : W ≤ 14910065
       ·by_cases split14902001 : W ≤ 14902001
        ·exact ⟨interval140, interval140_ok, rfl, by change 14893938 ≤ W; omega, by change W ≤ 14902001; omega⟩
        ·exact ⟨interval141, interval141_ok, rfl, by change 14902002 ≤ W; omega, by change W ≤ 14910065; omega⟩
       ·by_cases split14918129 : W ≤ 14918129
        ·exact ⟨interval142, interval142_ok, rfl, by change 14910066 ≤ W; omega, by change W ≤ 14918129; omega⟩
        ·by_cases split14926193 : W ≤ 14926193
         ·exact ⟨interval143, interval143_ok, rfl, by change 14918130 ≤ W; omega, by change W ≤ 14926193; omega⟩
         ·exact ⟨interval144, interval144_ok, rfl, by change 14926194 ≤ W; omega, by change W ≤ 14934257; omega⟩
    ·by_cases split15006833 : W ≤ 15006833
     ·by_cases split14966513 : W ≤ 14966513
      ·by_cases split14950385 : W ≤ 14950385
       ·by_cases split14942321 : W ≤ 14942321
        ·exact ⟨interval145, interval145_ok, rfl, by change 14934258 ≤ W; omega, by change W ≤ 14942321; omega⟩
        ·exact ⟨interval146, interval146_ok, rfl, by change 14942322 ≤ W; omega, by change W ≤ 14950385; omega⟩
       ·by_cases split14958449 : W ≤ 14958449
        ·exact ⟨interval147, interval147_ok, rfl, by change 14950386 ≤ W; omega, by change W ≤ 14958449; omega⟩
        ·exact ⟨interval148, interval148_ok, rfl, by change 14958450 ≤ W; omega, by change W ≤ 14966513; omega⟩
      ·by_cases split14982641 : W ≤ 14982641
       ·by_cases split14974577 : W ≤ 14974577
        ·exact ⟨interval149, interval149_ok, rfl, by change 14966514 ≤ W; omega, by change W ≤ 14974577; omega⟩
        ·exact ⟨interval150, interval150_ok, rfl, by change 14974578 ≤ W; omega, by change W ≤ 14982641; omega⟩
       ·by_cases split14990705 : W ≤ 14990705
        ·exact ⟨interval151, interval151_ok, rfl, by change 14982642 ≤ W; omega, by change W ≤ 14990705; omega⟩
        ·by_cases split14998769 : W ≤ 14998769
         ·exact ⟨interval152, interval152_ok, rfl, by change 14990706 ≤ W; omega, by change W ≤ 14998769; omega⟩
         ·exact ⟨interval153, interval153_ok, rfl, by change 14998770 ≤ W; omega, by change W ≤ 15006833; omega⟩
     ·by_cases split15039089 : W ≤ 15039089
      ·by_cases split15022961 : W ≤ 15022961
       ·by_cases split15014897 : W ≤ 15014897
        ·exact ⟨interval154, interval154_ok, rfl, by change 15006834 ≤ W; omega, by change W ≤ 15014897; omega⟩
        ·exact ⟨interval155, interval155_ok, rfl, by change 15014898 ≤ W; omega, by change W ≤ 15022961; omega⟩
       ·by_cases split15031025 : W ≤ 15031025
        ·exact ⟨interval156, interval156_ok, rfl, by change 15022962 ≤ W; omega, by change W ≤ 15031025; omega⟩
        ·exact ⟨interval157, interval157_ok, rfl, by change 15031026 ≤ W; omega, by change W ≤ 15039089; omega⟩
      ·by_cases split15055217 : W ≤ 15055217
       ·by_cases split15047153 : W ≤ 15047153
        ·exact ⟨interval158, interval158_ok, rfl, by change 15039090 ≤ W; omega, by change W ≤ 15047153; omega⟩
        ·exact ⟨interval159, interval159_ok, rfl, by change 15047154 ≤ W; omega, by change W ≤ 15055217; omega⟩
       ·by_cases split15063281 : W ≤ 15063281
        ·exact ⟨interval160, interval160_ok, rfl, by change 15055218 ≤ W; omega, by change W ≤ 15063281; omega⟩
        ·by_cases split15071345 : W ≤ 15071345
         ·exact ⟨interval161, interval161_ok, rfl, by change 15063282 ≤ W; omega, by change W ≤ 15071345; omega⟩
         ·exact ⟨interval162, interval162_ok, rfl, by change 15071346 ≤ W; omega, by change W ≤ 15079409; omega⟩
  ·by_cases split15361649 : W ≤ 15361649
   ·by_cases split15216497 : W ≤ 15216497
    ·by_cases split15143921 : W ≤ 15143921
     ·by_cases split15111665 : W ≤ 15111665
      ·by_cases split15095537 : W ≤ 15095537
       ·by_cases split15087473 : W ≤ 15087473
        ·exact ⟨interval163, interval163_ok, rfl, by change 15079410 ≤ W; omega, by change W ≤ 15087473; omega⟩
        ·exact ⟨interval164, interval164_ok, rfl, by change 15087474 ≤ W; omega, by change W ≤ 15095537; omega⟩
       ·by_cases split15103601 : W ≤ 15103601
        ·exact ⟨interval165, interval165_ok, rfl, by change 15095538 ≤ W; omega, by change W ≤ 15103601; omega⟩
        ·exact ⟨interval166, interval166_ok, rfl, by change 15103602 ≤ W; omega, by change W ≤ 15111665; omega⟩
      ·by_cases split15127793 : W ≤ 15127793
       ·by_cases split15119729 : W ≤ 15119729
        ·exact ⟨interval167, interval167_ok, rfl, by change 15111666 ≤ W; omega, by change W ≤ 15119729; omega⟩
        ·exact ⟨interval168, interval168_ok, rfl, by change 15119730 ≤ W; omega, by change W ≤ 15127793; omega⟩
       ·by_cases split15135857 : W ≤ 15135857
        ·exact ⟨interval169, interval169_ok, rfl, by change 15127794 ≤ W; omega, by change W ≤ 15135857; omega⟩
        ·exact ⟨interval170, interval170_ok, rfl, by change 15135858 ≤ W; omega, by change W ≤ 15143921; omega⟩
     ·by_cases split15176177 : W ≤ 15176177
      ·by_cases split15160049 : W ≤ 15160049
       ·by_cases split15151985 : W ≤ 15151985
        ·exact ⟨interval171, interval171_ok, rfl, by change 15143922 ≤ W; omega, by change W ≤ 15151985; omega⟩
        ·exact ⟨interval172, interval172_ok, rfl, by change 15151986 ≤ W; omega, by change W ≤ 15160049; omega⟩
       ·by_cases split15168113 : W ≤ 15168113
        ·exact ⟨interval173, interval173_ok, rfl, by change 15160050 ≤ W; omega, by change W ≤ 15168113; omega⟩
        ·exact ⟨interval174, interval174_ok, rfl, by change 15168114 ≤ W; omega, by change W ≤ 15176177; omega⟩
      ·by_cases split15192305 : W ≤ 15192305
       ·by_cases split15184241 : W ≤ 15184241
        ·exact ⟨interval175, interval175_ok, rfl, by change 15176178 ≤ W; omega, by change W ≤ 15184241; omega⟩
        ·exact ⟨interval176, interval176_ok, rfl, by change 15184242 ≤ W; omega, by change W ≤ 15192305; omega⟩
       ·by_cases split15200369 : W ≤ 15200369
        ·exact ⟨interval177, interval177_ok, rfl, by change 15192306 ≤ W; omega, by change W ≤ 15200369; omega⟩
        ·by_cases split15208433 : W ≤ 15208433
         ·exact ⟨interval178, interval178_ok, rfl, by change 15200370 ≤ W; omega, by change W ≤ 15208433; omega⟩
         ·exact ⟨interval179, interval179_ok, rfl, by change 15208434 ≤ W; omega, by change W ≤ 15216497; omega⟩
    ·by_cases split15289073 : W ≤ 15289073
     ·by_cases split15248753 : W ≤ 15248753
      ·by_cases split15232625 : W ≤ 15232625
       ·by_cases split15224561 : W ≤ 15224561
        ·exact ⟨interval180, interval180_ok, rfl, by change 15216498 ≤ W; omega, by change W ≤ 15224561; omega⟩
        ·exact ⟨interval181, interval181_ok, rfl, by change 15224562 ≤ W; omega, by change W ≤ 15232625; omega⟩
       ·by_cases split15240689 : W ≤ 15240689
        ·exact ⟨interval182, interval182_ok, rfl, by change 15232626 ≤ W; omega, by change W ≤ 15240689; omega⟩
        ·exact ⟨interval183, interval183_ok, rfl, by change 15240690 ≤ W; omega, by change W ≤ 15248753; omega⟩
      ·by_cases split15264881 : W ≤ 15264881
       ·by_cases split15256817 : W ≤ 15256817
        ·exact ⟨interval184, interval184_ok, rfl, by change 15248754 ≤ W; omega, by change W ≤ 15256817; omega⟩
        ·exact ⟨interval185, interval185_ok, rfl, by change 15256818 ≤ W; omega, by change W ≤ 15264881; omega⟩
       ·by_cases split15272945 : W ≤ 15272945
        ·exact ⟨interval186, interval186_ok, rfl, by change 15264882 ≤ W; omega, by change W ≤ 15272945; omega⟩
        ·by_cases split15281009 : W ≤ 15281009
         ·exact ⟨interval187, interval187_ok, rfl, by change 15272946 ≤ W; omega, by change W ≤ 15281009; omega⟩
         ·exact ⟨interval188, interval188_ok, rfl, by change 15281010 ≤ W; omega, by change W ≤ 15289073; omega⟩
     ·by_cases split15321329 : W ≤ 15321329
      ·by_cases split15305201 : W ≤ 15305201
       ·by_cases split15297137 : W ≤ 15297137
        ·exact ⟨interval189, interval189_ok, rfl, by change 15289074 ≤ W; omega, by change W ≤ 15297137; omega⟩
        ·exact ⟨interval190, interval190_ok, rfl, by change 15297138 ≤ W; omega, by change W ≤ 15305201; omega⟩
       ·by_cases split15313265 : W ≤ 15313265
        ·exact ⟨interval191, interval191_ok, rfl, by change 15305202 ≤ W; omega, by change W ≤ 15313265; omega⟩
        ·exact ⟨interval192, interval192_ok, rfl, by change 15313266 ≤ W; omega, by change W ≤ 15321329; omega⟩
      ·by_cases split15337457 : W ≤ 15337457
       ·by_cases split15329393 : W ≤ 15329393
        ·exact ⟨interval193, interval193_ok, rfl, by change 15321330 ≤ W; omega, by change W ≤ 15329393; omega⟩
        ·exact ⟨interval194, interval194_ok, rfl, by change 15329394 ≤ W; omega, by change W ≤ 15337457; omega⟩
       ·by_cases split15345521 : W ≤ 15345521
        ·exact ⟨interval195, interval195_ok, rfl, by change 15337458 ≤ W; omega, by change W ≤ 15345521; omega⟩
        ·by_cases split15353585 : W ≤ 15353585
         ·exact ⟨interval196, interval196_ok, rfl, by change 15345522 ≤ W; omega, by change W ≤ 15353585; omega⟩
         ·exact ⟨interval197, interval197_ok, rfl, by change 15353586 ≤ W; omega, by change W ≤ 15361649; omega⟩
   ·by_cases split15506801 : W ≤ 15506801
    ·by_cases split15434225 : W ≤ 15434225
     ·by_cases split15393905 : W ≤ 15393905
      ·by_cases split15377777 : W ≤ 15377777
       ·by_cases split15369713 : W ≤ 15369713
        ·exact ⟨interval198, interval198_ok, rfl, by change 15361650 ≤ W; omega, by change W ≤ 15369713; omega⟩
        ·exact ⟨interval199, interval199_ok, rfl, by change 15369714 ≤ W; omega, by change W ≤ 15377777; omega⟩
       ·by_cases split15385841 : W ≤ 15385841
        ·exact ⟨interval200, interval200_ok, rfl, by change 15377778 ≤ W; omega, by change W ≤ 15385841; omega⟩
        ·exact ⟨interval201, interval201_ok, rfl, by change 15385842 ≤ W; omega, by change W ≤ 15393905; omega⟩
      ·by_cases split15410033 : W ≤ 15410033
       ·by_cases split15401969 : W ≤ 15401969
        ·exact ⟨interval202, interval202_ok, rfl, by change 15393906 ≤ W; omega, by change W ≤ 15401969; omega⟩
        ·exact ⟨interval203, interval203_ok, rfl, by change 15401970 ≤ W; omega, by change W ≤ 15410033; omega⟩
       ·by_cases split15418097 : W ≤ 15418097
        ·exact ⟨interval204, interval204_ok, rfl, by change 15410034 ≤ W; omega, by change W ≤ 15418097; omega⟩
        ·by_cases split15426161 : W ≤ 15426161
         ·exact ⟨interval205, interval205_ok, rfl, by change 15418098 ≤ W; omega, by change W ≤ 15426161; omega⟩
         ·exact ⟨interval206, interval206_ok, rfl, by change 15426162 ≤ W; omega, by change W ≤ 15434225; omega⟩
     ·by_cases split15466481 : W ≤ 15466481
      ·by_cases split15450353 : W ≤ 15450353
       ·by_cases split15442289 : W ≤ 15442289
        ·exact ⟨interval207, interval207_ok, rfl, by change 15434226 ≤ W; omega, by change W ≤ 15442289; omega⟩
        ·exact ⟨interval208, interval208_ok, rfl, by change 15442290 ≤ W; omega, by change W ≤ 15450353; omega⟩
       ·by_cases split15458417 : W ≤ 15458417
        ·exact ⟨interval209, interval209_ok, rfl, by change 15450354 ≤ W; omega, by change W ≤ 15458417; omega⟩
        ·exact ⟨interval210, interval210_ok, rfl, by change 15458418 ≤ W; omega, by change W ≤ 15466481; omega⟩
      ·by_cases split15482609 : W ≤ 15482609
       ·by_cases split15474545 : W ≤ 15474545
        ·exact ⟨interval211, interval211_ok, rfl, by change 15466482 ≤ W; omega, by change W ≤ 15474545; omega⟩
        ·exact ⟨interval212, interval212_ok, rfl, by change 15474546 ≤ W; omega, by change W ≤ 15482609; omega⟩
       ·by_cases split15490673 : W ≤ 15490673
        ·exact ⟨interval213, interval213_ok, rfl, by change 15482610 ≤ W; omega, by change W ≤ 15490673; omega⟩
        ·by_cases split15498737 : W ≤ 15498737
         ·exact ⟨interval214, interval214_ok, rfl, by change 15490674 ≤ W; omega, by change W ≤ 15498737; omega⟩
         ·exact ⟨interval215, interval215_ok, rfl, by change 15498738 ≤ W; omega, by change W ≤ 15506801; omega⟩
    ·by_cases split15982577 : W ≤ 15982577
     ·by_cases split15563249 : W ≤ 15563249
      ·by_cases split15522929 : W ≤ 15522929
       ·by_cases split15514865 : W ≤ 15514865
        ·exact ⟨interval216, interval216_ok, rfl, by change 15506802 ≤ W; omega, by change W ≤ 15514865; omega⟩
        ·exact ⟨interval217, interval217_ok, rfl, by change 15514866 ≤ W; omega, by change W ≤ 15522929; omega⟩
       ·by_cases split15530993 : W ≤ 15530993
        ·exact ⟨interval218, interval218_ok, rfl, by change 15522930 ≤ W; omega, by change W ≤ 15530993; omega⟩
        ·exact ⟨interval219, interval219_ok, rfl, by change 15530994 ≤ W; omega, by change W ≤ 15563249; omega⟩
      ·by_cases split15660017 : W ≤ 15660017
       ·by_cases split15595505 : W ≤ 15595505
        ·exact ⟨interval220, interval220_ok, rfl, by change 15563250 ≤ W; omega, by change W ≤ 15595505; omega⟩
        ·exact ⟨interval221, interval221_ok, rfl, by change 15595506 ≤ W; omega, by change W ≤ 15660017; omega⟩
       ·by_cases split15724529 : W ≤ 15724529
        ·exact ⟨interval222, interval222_ok, rfl, by change 15660018 ≤ W; omega, by change W ≤ 15724529; omega⟩
        ·by_cases split15853553 : W ≤ 15853553
         ·exact ⟨interval223, interval223_ok, rfl, by change 15724530 ≤ W; omega, by change W ≤ 15853553; omega⟩
         ·exact ⟨interval224, interval224_ok, rfl, by change 15853554 ≤ W; omega, by change W ≤ 15982577; omega⟩
     ·by_cases split16498673 : W ≤ 16498673
      ·by_cases split16240625 : W ≤ 16240625
       ·by_cases split16111601 : W ≤ 16111601
        ·exact ⟨interval225, interval225_ok, rfl, by change 15982578 ≤ W; omega, by change W ≤ 16111601; omega⟩
        ·exact ⟨interval226, interval226_ok, rfl, by change 16111602 ≤ W; omega, by change W ≤ 16240625; omega⟩
       ·by_cases split16369649 : W ≤ 16369649
        ·exact ⟨interval227, interval227_ok, rfl, by change 16240626 ≤ W; omega, by change W ≤ 16369649; omega⟩
        ·exact ⟨interval228, interval228_ok, rfl, by change 16369650 ≤ W; omega, by change W ≤ 16498673; omega⟩
      ·by_cases split18563057 : W ≤ 18563057
       ·by_cases split17530865 : W ≤ 17530865
        ·exact ⟨interval229, interval229_ok, rfl, by change 16498674 ≤ W; omega, by change W ≤ 17530865; omega⟩
        ·exact ⟨interval230, interval230_ok, rfl, by change 17530866 ≤ W; omega, by change W ≤ 18563057; omega⟩
       ·by_cases split19595249 : W ≤ 19595249
        ·exact ⟨interval231, interval231_ok, rfl, by change 18563058 ≤ W; omega, by change W ≤ 19595249; omega⟩
        ·by_cases split20627441 : W ≤ 20627441
         ·exact ⟨interval232, interval232_ok, rfl, by change 19595250 ≤ W; omega, by change W ≤ 20627441; omega⟩
         ·exact ⟨interval233, interval233_ok, rfl, by change 20627442 ≤ W; omega, by change W ≤ 20701253; omega⟩
 ·by_cases split15095791 : W ≤ 15095791
  ·by_cases split14813551 : W ≤ 14813551
   ·by_cases split14676463 : W ≤ 14676463
    ·by_cases split14450671 : W ≤ 14450671
     ·by_cases split14143471 : W ≤ 14143471
      ·by_cases split13938671 : W ≤ 13938671
       ·by_cases split13836271 : W ≤ 13836271
        ·exact ⟨interval234, interval234_ok, rfl, by change 13631472 ≤ W; omega, by change W ≤ 13836271; omega⟩
        ·exact ⟨interval235, interval235_ok, rfl, by change 13836272 ≤ W; omega, by change W ≤ 13938671; omega⟩
       ·by_cases split14041071 : W ≤ 14041071
        ·exact ⟨interval236, interval236_ok, rfl, by change 13938672 ≤ W; omega, by change W ≤ 14041071; omega⟩
        ·exact ⟨interval237, interval237_ok, rfl, by change 14041072 ≤ W; omega, by change W ≤ 14143471; omega⟩
      ·by_cases split14348271 : W ≤ 14348271
       ·by_cases split14245871 : W ≤ 14245871
        ·exact ⟨interval238, interval238_ok, rfl, by change 14143472 ≤ W; omega, by change W ≤ 14245871; omega⟩
        ·exact ⟨interval239, interval239_ok, rfl, by change 14245872 ≤ W; omega, by change W ≤ 14348271; omega⟩
       ·by_cases split14399471 : W ≤ 14399471
        ·exact ⟨interval240, interval240_ok, rfl, by change 14348272 ≤ W; omega, by change W ≤ 14399471; omega⟩
        ·exact ⟨interval241, interval241_ok, rfl, by change 14399472 ≤ W; omega, by change W ≤ 14450671; omega⟩
     ·by_cases split14611951 : W ≤ 14611951
      ·by_cases split14547439 : W ≤ 14547439
       ·by_cases split14515183 : W ≤ 14515183
        ·exact ⟨interval242, interval242_ok, rfl, by change 14450672 ≤ W; omega, by change W ≤ 14515183; omega⟩
        ·exact ⟨interval243, interval243_ok, rfl, by change 14515184 ≤ W; omega, by change W ≤ 14547439; omega⟩
       ·by_cases split14579695 : W ≤ 14579695
        ·exact ⟨interval244, interval244_ok, rfl, by change 14547440 ≤ W; omega, by change W ≤ 14579695; omega⟩
        ·exact ⟨interval245, interval245_ok, rfl, by change 14579696 ≤ W; omega, by change W ≤ 14611951; omega⟩
      ·by_cases split14652271 : W ≤ 14652271
       ·by_cases split14644207 : W ≤ 14644207
        ·exact ⟨interval246, interval246_ok, rfl, by change 14611952 ≤ W; omega, by change W ≤ 14644207; omega⟩
        ·exact ⟨interval247, interval247_ok, rfl, by change 14644208 ≤ W; omega, by change W ≤ 14652271; omega⟩
       ·by_cases split14660335 : W ≤ 14660335
        ·exact ⟨interval248, interval248_ok, rfl, by change 14652272 ≤ W; omega, by change W ≤ 14660335; omega⟩
        ·by_cases split14668399 : W ≤ 14668399
         ·exact ⟨interval249, interval249_ok, rfl, by change 14660336 ≤ W; omega, by change W ≤ 14668399; omega⟩
         ·exact ⟨interval250, interval250_ok, rfl, by change 14668400 ≤ W; omega, by change W ≤ 14676463; omega⟩
    ·by_cases split14740975 : W ≤ 14740975
     ·by_cases split14708719 : W ≤ 14708719
      ·by_cases split14692591 : W ≤ 14692591
       ·by_cases split14684527 : W ≤ 14684527
        ·exact ⟨interval251, interval251_ok, rfl, by change 14676464 ≤ W; omega, by change W ≤ 14684527; omega⟩
        ·exact ⟨interval252, interval252_ok, rfl, by change 14684528 ≤ W; omega, by change W ≤ 14692591; omega⟩
       ·by_cases split14700655 : W ≤ 14700655
        ·exact ⟨interval253, interval253_ok, rfl, by change 14692592 ≤ W; omega, by change W ≤ 14700655; omega⟩
        ·exact ⟨interval254, interval254_ok, rfl, by change 14700656 ≤ W; omega, by change W ≤ 14708719; omega⟩
      ·by_cases split14724847 : W ≤ 14724847
       ·by_cases split14716783 : W ≤ 14716783
        ·exact ⟨interval255, interval255_ok, rfl, by change 14708720 ≤ W; omega, by change W ≤ 14716783; omega⟩
        ·exact ⟨interval256, interval256_ok, rfl, by change 14716784 ≤ W; omega, by change W ≤ 14724847; omega⟩
       ·by_cases split14732911 : W ≤ 14732911
        ·exact ⟨interval257, interval257_ok, rfl, by change 14724848 ≤ W; omega, by change W ≤ 14732911; omega⟩
        ·exact ⟨interval258, interval258_ok, rfl, by change 14732912 ≤ W; omega, by change W ≤ 14740975; omega⟩
     ·by_cases split14773231 : W ≤ 14773231
      ·by_cases split14757103 : W ≤ 14757103
       ·by_cases split14749039 : W ≤ 14749039
        ·exact ⟨interval259, interval259_ok, rfl, by change 14740976 ≤ W; omega, by change W ≤ 14749039; omega⟩
        ·exact ⟨interval260, interval260_ok, rfl, by change 14749040 ≤ W; omega, by change W ≤ 14757103; omega⟩
       ·by_cases split14765167 : W ≤ 14765167
        ·exact ⟨interval261, interval261_ok, rfl, by change 14757104 ≤ W; omega, by change W ≤ 14765167; omega⟩
        ·exact ⟨interval262, interval262_ok, rfl, by change 14765168 ≤ W; omega, by change W ≤ 14773231; omega⟩
      ·by_cases split14789359 : W ≤ 14789359
       ·by_cases split14781295 : W ≤ 14781295
        ·exact ⟨interval263, interval263_ok, rfl, by change 14773232 ≤ W; omega, by change W ≤ 14781295; omega⟩
        ·exact ⟨interval264, interval264_ok, rfl, by change 14781296 ≤ W; omega, by change W ≤ 14789359; omega⟩
       ·by_cases split14797423 : W ≤ 14797423
        ·exact ⟨interval265, interval265_ok, rfl, by change 14789360 ≤ W; omega, by change W ≤ 14797423; omega⟩
        ·by_cases split14805487 : W ≤ 14805487
         ·exact ⟨interval266, interval266_ok, rfl, by change 14797424 ≤ W; omega, by change W ≤ 14805487; omega⟩
         ·exact ⟨interval267, interval267_ok, rfl, by change 14805488 ≤ W; omega, by change W ≤ 14813551; omega⟩
   ·by_cases split14950639 : W ≤ 14950639
    ·by_cases split14878063 : W ≤ 14878063
     ·by_cases split14845807 : W ≤ 14845807
      ·by_cases split14829679 : W ≤ 14829679
       ·by_cases split14821615 : W ≤ 14821615
        ·exact ⟨interval268, interval268_ok, rfl, by change 14813552 ≤ W; omega, by change W ≤ 14821615; omega⟩
        ·exact ⟨interval269, interval269_ok, rfl, by change 14821616 ≤ W; omega, by change W ≤ 14829679; omega⟩
       ·by_cases split14837743 : W ≤ 14837743
        ·exact ⟨interval270, interval270_ok, rfl, by change 14829680 ≤ W; omega, by change W ≤ 14837743; omega⟩
        ·exact ⟨interval271, interval271_ok, rfl, by change 14837744 ≤ W; omega, by change W ≤ 14845807; omega⟩
      ·by_cases split14861935 : W ≤ 14861935
       ·by_cases split14853871 : W ≤ 14853871
        ·exact ⟨interval272, interval272_ok, rfl, by change 14845808 ≤ W; omega, by change W ≤ 14853871; omega⟩
        ·exact ⟨interval273, interval273_ok, rfl, by change 14853872 ≤ W; omega, by change W ≤ 14861935; omega⟩
       ·by_cases split14869999 : W ≤ 14869999
        ·exact ⟨interval274, interval274_ok, rfl, by change 14861936 ≤ W; omega, by change W ≤ 14869999; omega⟩
        ·exact ⟨interval275, interval275_ok, rfl, by change 14870000 ≤ W; omega, by change W ≤ 14878063; omega⟩
     ·by_cases split14910319 : W ≤ 14910319
      ·by_cases split14894191 : W ≤ 14894191
       ·by_cases split14886127 : W ≤ 14886127
        ·exact ⟨interval276, interval276_ok, rfl, by change 14878064 ≤ W; omega, by change W ≤ 14886127; omega⟩
        ·exact ⟨interval277, interval277_ok, rfl, by change 14886128 ≤ W; omega, by change W ≤ 14894191; omega⟩
       ·by_cases split14902255 : W ≤ 14902255
        ·exact ⟨interval278, interval278_ok, rfl, by change 14894192 ≤ W; omega, by change W ≤ 14902255; omega⟩
        ·exact ⟨interval279, interval279_ok, rfl, by change 14902256 ≤ W; omega, by change W ≤ 14910319; omega⟩
      ·by_cases split14926447 : W ≤ 14926447
       ·by_cases split14918383 : W ≤ 14918383
        ·exact ⟨interval280, interval280_ok, rfl, by change 14910320 ≤ W; omega, by change W ≤ 14918383; omega⟩
        ·exact ⟨interval281, interval281_ok, rfl, by change 14918384 ≤ W; omega, by change W ≤ 14926447; omega⟩
       ·by_cases split14934511 : W ≤ 14934511
        ·exact ⟨interval282, interval282_ok, rfl, by change 14926448 ≤ W; omega, by change W ≤ 14934511; omega⟩
        ·by_cases split14942575 : W ≤ 14942575
         ·exact ⟨interval283, interval283_ok, rfl, by change 14934512 ≤ W; omega, by change W ≤ 14942575; omega⟩
         ·exact ⟨interval284, interval284_ok, rfl, by change 14942576 ≤ W; omega, by change W ≤ 14950639; omega⟩
    ·by_cases split15023215 : W ≤ 15023215
     ·by_cases split14982895 : W ≤ 14982895
      ·by_cases split14966767 : W ≤ 14966767
       ·by_cases split14958703 : W ≤ 14958703
        ·exact ⟨interval285, interval285_ok, rfl, by change 14950640 ≤ W; omega, by change W ≤ 14958703; omega⟩
        ·exact ⟨interval286, interval286_ok, rfl, by change 14958704 ≤ W; omega, by change W ≤ 14966767; omega⟩
       ·by_cases split14974831 : W ≤ 14974831
        ·exact ⟨interval287, interval287_ok, rfl, by change 14966768 ≤ W; omega, by change W ≤ 14974831; omega⟩
        ·exact ⟨interval288, interval288_ok, rfl, by change 14974832 ≤ W; omega, by change W ≤ 14982895; omega⟩
      ·by_cases split14999023 : W ≤ 14999023
       ·by_cases split14990959 : W ≤ 14990959
        ·exact ⟨interval289, interval289_ok, rfl, by change 14982896 ≤ W; omega, by change W ≤ 14990959; omega⟩
        ·exact ⟨interval290, interval290_ok, rfl, by change 14990960 ≤ W; omega, by change W ≤ 14999023; omega⟩
       ·by_cases split15007087 : W ≤ 15007087
        ·exact ⟨interval291, interval291_ok, rfl, by change 14999024 ≤ W; omega, by change W ≤ 15007087; omega⟩
        ·by_cases split15015151 : W ≤ 15015151
         ·exact ⟨interval292, interval292_ok, rfl, by change 15007088 ≤ W; omega, by change W ≤ 15015151; omega⟩
         ·exact ⟨interval293, interval293_ok, rfl, by change 15015152 ≤ W; omega, by change W ≤ 15023215; omega⟩
     ·by_cases split15055471 : W ≤ 15055471
      ·by_cases split15039343 : W ≤ 15039343
       ·by_cases split15031279 : W ≤ 15031279
        ·exact ⟨interval294, interval294_ok, rfl, by change 15023216 ≤ W; omega, by change W ≤ 15031279; omega⟩
        ·exact ⟨interval295, interval295_ok, rfl, by change 15031280 ≤ W; omega, by change W ≤ 15039343; omega⟩
       ·by_cases split15047407 : W ≤ 15047407
        ·exact ⟨interval296, interval296_ok, rfl, by change 15039344 ≤ W; omega, by change W ≤ 15047407; omega⟩
        ·exact ⟨interval297, interval297_ok, rfl, by change 15047408 ≤ W; omega, by change W ≤ 15055471; omega⟩
      ·by_cases split15071599 : W ≤ 15071599
       ·by_cases split15063535 : W ≤ 15063535
        ·exact ⟨interval298, interval298_ok, rfl, by change 15055472 ≤ W; omega, by change W ≤ 15063535; omega⟩
        ·exact ⟨interval299, interval299_ok, rfl, by change 15063536 ≤ W; omega, by change W ≤ 15071599; omega⟩
       ·by_cases split15079663 : W ≤ 15079663
        ·exact ⟨interval300, interval300_ok, rfl, by change 15071600 ≤ W; omega, by change W ≤ 15079663; omega⟩
        ·by_cases split15087727 : W ≤ 15087727
         ·exact ⟨interval301, interval301_ok, rfl, by change 15079664 ≤ W; omega, by change W ≤ 15087727; omega⟩
         ·exact ⟨interval302, interval302_ok, rfl, by change 15087728 ≤ W; omega, by change W ≤ 15095791; omega⟩
  ·by_cases split15369967 : W ≤ 15369967
   ·by_cases split15232879 : W ≤ 15232879
    ·by_cases split15160303 : W ≤ 15160303
     ·by_cases split15128047 : W ≤ 15128047
      ·by_cases split15111919 : W ≤ 15111919
       ·by_cases split15103855 : W ≤ 15103855
        ·exact ⟨interval303, interval303_ok, rfl, by change 15095792 ≤ W; omega, by change W ≤ 15103855; omega⟩
        ·exact ⟨interval304, interval304_ok, rfl, by change 15103856 ≤ W; omega, by change W ≤ 15111919; omega⟩
       ·by_cases split15119983 : W ≤ 15119983
        ·exact ⟨interval305, interval305_ok, rfl, by change 15111920 ≤ W; omega, by change W ≤ 15119983; omega⟩
        ·exact ⟨interval306, interval306_ok, rfl, by change 15119984 ≤ W; omega, by change W ≤ 15128047; omega⟩
      ·by_cases split15144175 : W ≤ 15144175
       ·by_cases split15136111 : W ≤ 15136111
        ·exact ⟨interval307, interval307_ok, rfl, by change 15128048 ≤ W; omega, by change W ≤ 15136111; omega⟩
        ·exact ⟨interval308, interval308_ok, rfl, by change 15136112 ≤ W; omega, by change W ≤ 15144175; omega⟩
       ·by_cases split15152239 : W ≤ 15152239
        ·exact ⟨interval309, interval309_ok, rfl, by change 15144176 ≤ W; omega, by change W ≤ 15152239; omega⟩
        ·exact ⟨interval310, interval310_ok, rfl, by change 15152240 ≤ W; omega, by change W ≤ 15160303; omega⟩
     ·by_cases split15192559 : W ≤ 15192559
      ·by_cases split15176431 : W ≤ 15176431
       ·by_cases split15168367 : W ≤ 15168367
        ·exact ⟨interval311, interval311_ok, rfl, by change 15160304 ≤ W; omega, by change W ≤ 15168367; omega⟩
        ·exact ⟨interval312, interval312_ok, rfl, by change 15168368 ≤ W; omega, by change W ≤ 15176431; omega⟩
       ·by_cases split15184495 : W ≤ 15184495
        ·exact ⟨interval313, interval313_ok, rfl, by change 15176432 ≤ W; omega, by change W ≤ 15184495; omega⟩
        ·exact ⟨interval314, interval314_ok, rfl, by change 15184496 ≤ W; omega, by change W ≤ 15192559; omega⟩
      ·by_cases split15208687 : W ≤ 15208687
       ·by_cases split15200623 : W ≤ 15200623
        ·exact ⟨interval315, interval315_ok, rfl, by change 15192560 ≤ W; omega, by change W ≤ 15200623; omega⟩
        ·exact ⟨interval316, interval316_ok, rfl, by change 15200624 ≤ W; omega, by change W ≤ 15208687; omega⟩
       ·by_cases split15216751 : W ≤ 15216751
        ·exact ⟨interval317, interval317_ok, rfl, by change 15208688 ≤ W; omega, by change W ≤ 15216751; omega⟩
        ·by_cases split15224815 : W ≤ 15224815
         ·exact ⟨interval318, interval318_ok, rfl, by change 15216752 ≤ W; omega, by change W ≤ 15224815; omega⟩
         ·exact ⟨interval319, interval319_ok, rfl, by change 15224816 ≤ W; omega, by change W ≤ 15232879; omega⟩
    ·by_cases split15297391 : W ≤ 15297391
     ·by_cases split15265135 : W ≤ 15265135
      ·by_cases split15249007 : W ≤ 15249007
       ·by_cases split15240943 : W ≤ 15240943
        ·exact ⟨interval320, interval320_ok, rfl, by change 15232880 ≤ W; omega, by change W ≤ 15240943; omega⟩
        ·exact ⟨interval321, interval321_ok, rfl, by change 15240944 ≤ W; omega, by change W ≤ 15249007; omega⟩
       ·by_cases split15257071 : W ≤ 15257071
        ·exact ⟨interval322, interval322_ok, rfl, by change 15249008 ≤ W; omega, by change W ≤ 15257071; omega⟩
        ·exact ⟨interval323, interval323_ok, rfl, by change 15257072 ≤ W; omega, by change W ≤ 15265135; omega⟩
      ·by_cases split15281263 : W ≤ 15281263
       ·by_cases split15273199 : W ≤ 15273199
        ·exact ⟨interval324, interval324_ok, rfl, by change 15265136 ≤ W; omega, by change W ≤ 15273199; omega⟩
        ·exact ⟨interval325, interval325_ok, rfl, by change 15273200 ≤ W; omega, by change W ≤ 15281263; omega⟩
       ·by_cases split15289327 : W ≤ 15289327
        ·exact ⟨interval326, interval326_ok, rfl, by change 15281264 ≤ W; omega, by change W ≤ 15289327; omega⟩
        ·exact ⟨interval327, interval327_ok, rfl, by change 15289328 ≤ W; omega, by change W ≤ 15297391; omega⟩
     ·by_cases split15329647 : W ≤ 15329647
      ·by_cases split15313519 : W ≤ 15313519
       ·by_cases split15305455 : W ≤ 15305455
        ·exact ⟨interval328, interval328_ok, rfl, by change 15297392 ≤ W; omega, by change W ≤ 15305455; omega⟩
        ·exact ⟨interval329, interval329_ok, rfl, by change 15305456 ≤ W; omega, by change W ≤ 15313519; omega⟩
       ·by_cases split15321583 : W ≤ 15321583
        ·exact ⟨interval330, interval330_ok, rfl, by change 15313520 ≤ W; omega, by change W ≤ 15321583; omega⟩
        ·exact ⟨interval331, interval331_ok, rfl, by change 15321584 ≤ W; omega, by change W ≤ 15329647; omega⟩
      ·by_cases split15345775 : W ≤ 15345775
       ·by_cases split15337711 : W ≤ 15337711
        ·exact ⟨interval332, interval332_ok, rfl, by change 15329648 ≤ W; omega, by change W ≤ 15337711; omega⟩
        ·exact ⟨interval333, interval333_ok, rfl, by change 15337712 ≤ W; omega, by change W ≤ 15345775; omega⟩
       ·by_cases split15353839 : W ≤ 15353839
        ·exact ⟨interval334, interval334_ok, rfl, by change 15345776 ≤ W; omega, by change W ≤ 15353839; omega⟩
        ·by_cases split15361903 : W ≤ 15361903
         ·exact ⟨interval335, interval335_ok, rfl, by change 15353840 ≤ W; omega, by change W ≤ 15361903; omega⟩
         ·exact ⟨interval336, interval336_ok, rfl, by change 15361904 ≤ W; omega, by change W ≤ 15369967; omega⟩
   ·by_cases split15507055 : W ≤ 15507055
    ·by_cases split15434479 : W ≤ 15434479
     ·by_cases split15402223 : W ≤ 15402223
      ·by_cases split15386095 : W ≤ 15386095
       ·by_cases split15378031 : W ≤ 15378031
        ·exact ⟨interval337, interval337_ok, rfl, by change 15369968 ≤ W; omega, by change W ≤ 15378031; omega⟩
        ·exact ⟨interval338, interval338_ok, rfl, by change 15378032 ≤ W; omega, by change W ≤ 15386095; omega⟩
       ·by_cases split15394159 : W ≤ 15394159
        ·exact ⟨interval339, interval339_ok, rfl, by change 15386096 ≤ W; omega, by change W ≤ 15394159; omega⟩
        ·exact ⟨interval340, interval340_ok, rfl, by change 15394160 ≤ W; omega, by change W ≤ 15402223; omega⟩
      ·by_cases split15418351 : W ≤ 15418351
       ·by_cases split15410287 : W ≤ 15410287
        ·exact ⟨interval341, interval341_ok, rfl, by change 15402224 ≤ W; omega, by change W ≤ 15410287; omega⟩
        ·exact ⟨interval342, interval342_ok, rfl, by change 15410288 ≤ W; omega, by change W ≤ 15418351; omega⟩
       ·by_cases split15426415 : W ≤ 15426415
        ·exact ⟨interval343, interval343_ok, rfl, by change 15418352 ≤ W; omega, by change W ≤ 15426415; omega⟩
        ·exact ⟨interval344, interval344_ok, rfl, by change 15426416 ≤ W; omega, by change W ≤ 15434479; omega⟩
     ·by_cases split15466735 : W ≤ 15466735
      ·by_cases split15450607 : W ≤ 15450607
       ·by_cases split15442543 : W ≤ 15442543
        ·exact ⟨interval345, interval345_ok, rfl, by change 15434480 ≤ W; omega, by change W ≤ 15442543; omega⟩
        ·exact ⟨interval346, interval346_ok, rfl, by change 15442544 ≤ W; omega, by change W ≤ 15450607; omega⟩
       ·by_cases split15458671 : W ≤ 15458671
        ·exact ⟨interval347, interval347_ok, rfl, by change 15450608 ≤ W; omega, by change W ≤ 15458671; omega⟩
        ·exact ⟨interval348, interval348_ok, rfl, by change 15458672 ≤ W; omega, by change W ≤ 15466735; omega⟩
      ·by_cases split15482863 : W ≤ 15482863
       ·by_cases split15474799 : W ≤ 15474799
        ·exact ⟨interval349, interval349_ok, rfl, by change 15466736 ≤ W; omega, by change W ≤ 15474799; omega⟩
        ·exact ⟨interval350, interval350_ok, rfl, by change 15474800 ≤ W; omega, by change W ≤ 15482863; omega⟩
       ·by_cases split15490927 : W ≤ 15490927
        ·exact ⟨interval351, interval351_ok, rfl, by change 15482864 ≤ W; omega, by change W ≤ 15490927; omega⟩
        ·by_cases split15498991 : W ≤ 15498991
         ·exact ⟨interval352, interval352_ok, rfl, by change 15490928 ≤ W; omega, by change W ≤ 15498991; omega⟩
         ·exact ⟨interval353, interval353_ok, rfl, by change 15498992 ≤ W; omega, by change W ≤ 15507055; omega⟩
    ·by_cases split15998959 : W ≤ 15998959
     ·by_cases split15539311 : W ≤ 15539311
      ·by_cases split15523183 : W ≤ 15523183
       ·by_cases split15515119 : W ≤ 15515119
        ·exact ⟨interval354, interval354_ok, rfl, by change 15507056 ≤ W; omega, by change W ≤ 15515119; omega⟩
        ·exact ⟨interval355, interval355_ok, rfl, by change 15515120 ≤ W; omega, by change W ≤ 15523183; omega⟩
       ·by_cases split15531247 : W ≤ 15531247
        ·exact ⟨interval356, interval356_ok, rfl, by change 15523184 ≤ W; omega, by change W ≤ 15531247; omega⟩
        ·exact ⟨interval357, interval357_ok, rfl, by change 15531248 ≤ W; omega, by change W ≤ 15539311; omega⟩
      ·by_cases split15611887 : W ≤ 15611887
       ·by_cases split15547375 : W ≤ 15547375
        ·exact ⟨interval358, interval358_ok, rfl, by change 15539312 ≤ W; omega, by change W ≤ 15547375; omega⟩
        ·exact ⟨interval359, interval359_ok, rfl, by change 15547376 ≤ W; omega, by change W ≤ 15611887; omega⟩
       ·by_cases split15740911 : W ≤ 15740911
        ·exact ⟨interval360, interval360_ok, rfl, by change 15611888 ≤ W; omega, by change W ≤ 15740911; omega⟩
        ·by_cases split15869935 : W ≤ 15869935
         ·exact ⟨interval361, interval361_ok, rfl, by change 15740912 ≤ W; omega, by change W ≤ 15869935; omega⟩
         ·exact ⟨interval362, interval362_ok, rfl, by change 15869936 ≤ W; omega, by change W ≤ 15998959; omega⟩
     ·by_cases split16515055 : W ≤ 16515055
      ·by_cases split16257007 : W ≤ 16257007
       ·by_cases split16127983 : W ≤ 16127983
        ·exact ⟨interval363, interval363_ok, rfl, by change 15998960 ≤ W; omega, by change W ≤ 16127983; omega⟩
        ·exact ⟨interval364, interval364_ok, rfl, by change 16127984 ≤ W; omega, by change W ≤ 16257007; omega⟩
       ·by_cases split16386031 : W ≤ 16386031
        ·exact ⟨interval365, interval365_ok, rfl, by change 16257008 ≤ W; omega, by change W ≤ 16386031; omega⟩
        ·exact ⟨interval366, interval366_ok, rfl, by change 16386032 ≤ W; omega, by change W ≤ 16515055; omega⟩
      ·by_cases split18579439 : W ≤ 18579439
       ·by_cases split17547247 : W ≤ 17547247
        ·exact ⟨interval367, interval367_ok, rfl, by change 16515056 ≤ W; omega, by change W ≤ 17547247; omega⟩
        ·exact ⟨interval368, interval368_ok, rfl, by change 17547248 ≤ W; omega, by change W ≤ 18579439; omega⟩
       ·by_cases split19611631 : W ≤ 19611631
        ·exact ⟨interval369, interval369_ok, rfl, by change 18579440 ≤ W; omega, by change W ≤ 19611631; omega⟩
        ·by_cases split20643823 : W ≤ 20643823
         ·exact ⟨interval370, interval370_ok, rfl, by change 19611632 ≤ W; omega, by change W ≤ 20643823; omega⟩
         ·exact ⟨interval371, interval371_ok, rfl, by change 20643824 ≤ W; omega, by change W ≤ 20701253; omega⟩
 ·by_cases split16373741 : W ≤ 16373741
  ·by_cases split15986669 : W ≤ 15986669
   ·by_cases split15793133 : W ≤ 15793133
    ·exact ⟨interval372, interval372_ok, rfl, by change 15728622 ≤ W; omega, by change W ≤ 15793133; omega⟩
    ·by_cases split15857645 : W ≤ 15857645
     ·exact ⟨interval373, interval373_ok, rfl, by change 15793134 ≤ W; omega, by change W ≤ 15857645; omega⟩
     ·exact ⟨interval374, interval374_ok, rfl, by change 15857646 ≤ W; omega, by change W ≤ 15986669; omega⟩
   ·by_cases split16115693 : W ≤ 16115693
    ·exact ⟨interval375, interval375_ok, rfl, by change 15986670 ≤ W; omega, by change W ≤ 16115693; omega⟩
    ·by_cases split16244717 : W ≤ 16244717
     ·exact ⟨interval376, interval376_ok, rfl, by change 16115694 ≤ W; omega, by change W ≤ 16244717; omega⟩
     ·exact ⟨interval377, interval377_ok, rfl, by change 16244718 ≤ W; omega, by change W ≤ 16373741; omega⟩
  ·by_cases split17793005 : W ≤ 17793005
   ·by_cases split16502765 : W ≤ 16502765
    ·exact ⟨interval378, interval378_ok, rfl, by change 16373742 ≤ W; omega, by change W ≤ 16502765; omega⟩
    ·by_cases split16760813 : W ≤ 16760813
     ·exact ⟨interval379, interval379_ok, rfl, by change 16502766 ≤ W; omega, by change W ≤ 16760813; omega⟩
     ·exact ⟨interval380, interval380_ok, rfl, by change 16760814 ≤ W; omega, by change W ≤ 17793005; omega⟩
   ·by_cases split18825197 : W ≤ 18825197
    ·exact ⟨interval381, interval381_ok, rfl, by change 17793006 ≤ W; omega, by change W ≤ 18825197; omega⟩
    ·by_cases split19857389 : W ≤ 19857389
     ·exact ⟨interval382, interval382_ok, rfl, by change 18825198 ≤ W; omega, by change W ≤ 19857389; omega⟩
     ·exact ⟨interval383, interval383_ok, rfl, by change 19857390 ≤ W; omega, by change W ≤ 20701253; omega⟩
 ·by_cases split18857963 : W ≤ 18857963
  ·exact ⟨interval384, interval384_ok, rfl, by change 17825772 ≤ W; omega, by change W ≤ 18857963; omega⟩
  ·by_cases split19890155 : W ≤ 19890155
   ·exact ⟨interval385, interval385_ok, rfl, by change 18857964 ≤ W; omega, by change W ≤ 19890155; omega⟩
   ·exact ⟨interval386, interval386_ok, rfl, by change 19890156 ≤ W; omega, by change W ≤ 20701253; omega⟩
 ·exact ⟨interval387, interval387_ok, rfl, by change 19922922 ≤ W; omega, by change W ≤ 20701253; omega⟩
theorem quotient_surplus {ι:Type*} [Fintype ι] (t:Ticket) {lower upper W:ℕ} {k:ι→ℕ}
  (ht:t.valid upper=true) (hlo:lower≤W) (hN:Fintype.card ι=N)
  (h:(↑(∑ i,t.orderCost (k i)):ℤ) < t.base lower):
  let V:=varsKerDExact wY t.weight t.s - varsKerDExact wY (t.weight-W) (t.s-3)
  N*rankKerD t.m t.s*(t.height+1)+V*(t.weight/wY) <
   V*(t.height+1)+(∑ i:ι,rankKerD (t.m - min (k i) t.m) (t.s-3))*(t.height-381+1):=by
 classical
 dsimp only
 unfold Ticket.valid at ht
 obtain ⟨_,_,hH,hwidth,_⟩:=of_decide_eq_true ht
 let R:=rankKerD t.m t.s
 let V:=varsKerDExact wY t.weight t.s - varsKerDExact wY (t.weight-W) (t.s-3)
 let U:= ∑ i:ι,rankKerD (t.m - min (k i) t.m) (t.s-3)
 let cost:=t.height - 381+1
 have hcost:t.height - 380=cost:=by dsimp [cost];omega
 have hV:t.columns lower≤V:=by
  unfold Ticket.columns V
  rw [← fmE_eq, ← fmE_eq]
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
    rw [Ticket.orderCost,hcost, ← fmR_eq, ← fmR_eq,Nat.cast_mul,Nat.cast_sub (hr i),heq]
   _=_:=by
    have hconst:(∑ _:ι,(R:ℤ))=(N:ℤ)*(R:ℤ):=by
     rw [Finset.sum_const,Finset.card_univ,hN,nsmul_eq_mul] <;> rfl
    have hcast:(U:ℤ) = ∑ i:ι,(rankKerD (t.m-min (k i) t.m) (t.s-3):ℤ):=
     Nat.cast_sum _ _
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,hconst,hcast]
 have hbase:t.base lower≤(V:ℤ)*↑(t.height+1-t.weight/wY) - N*(R:ℤ)*381:=by
  unfold Ticket.base
  rw [← fmR_eq]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hV) (by positivity)) _
 rw [hsum] at h
 have he:(↑(t.height+1-t.weight/wY):ℤ)=(t.height:ℤ)+1-(t.weight/wY:ℕ):=by
  rw [Nat.cast_sub (by omega)]
  push_cast <;> rfl
 rw [he] at hbase
 have hd:(cost:ℤ)+381=(t.height:ℤ)+1:=by
  change (↑(t.height - 381):ℤ)+1+381=(t.height:ℤ)+1
  rw [Nat.cast_sub hH]
  ring
 have hbase':t.base lower≤(V:ℤ)*((cost:ℤ)+381-(t.weight/wY:ℕ)) - N*(R:ℤ)*381:=by
  rw [hd]
  exact hbase
 change N*R*(t.height+1)+V*(t.weight/wY) < V*(t.height+1)+U*cost
 have hfin:(N:ℤ)*(R:ℤ)*((t.height:ℤ)+1)+(V:ℤ)*(t.weight/wY:ℕ) <
   (V:ℤ)*((t.height:ℤ)+1)+(U:ℤ)*(cost:ℤ):=by
  let common:ℤ:=(N:ℤ)*(R:ℤ)*381+(V:ℤ)*(t.weight/wY:ℕ)+(U:ℤ)*(cost:ℤ)
  have hs:(cost:ℤ)*(N*(R:ℤ)-(U:ℤ))+common <
    (V:ℤ)*((cost:ℤ)+381-(t.weight/wY:ℕ)) - N*(R:ℤ)*381+common:=
   add_lt_add_of_lt_of_le (lt_of_lt_of_le h hbase') le_rfl
  rw [← hd]
  convert hs using 1 <;> dsimp [common] <;> ring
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
  (hW:wdeg wY F=W) (hZ:wYZ 1 F≤381)
  (k:Idx→ℕ)
  (hk: ∀ i:Idx,let L:= ∑ e,locC (f e) *
    kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ 1 i) e.1
   twOrdGE L (k i) ∧ ∃ p q,p+q=k i∧twCoeff L p q≠0)
  (c:Interval) (t:Ticket) (ht:t.valid c.upper=true)
  (hlo:c.lower≤W) (hhi:W≤c.upper) (hWmin:3*(wY-1)≤W)
  (hs:(↑(∑ i,t.orderCost (k i)):ℤ) < t.base c.lower)
  (S:Finset Fld) (P:Fld→Fld[X]) (Az:Fld→Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree≤wY)
  (hfit: ∀ z∈S,A≤(Az z).card)
  (hmatch: ∀ z∈S, ∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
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
   k' i≤t.m∧(k' i < t.m→twOrdGE L (k' i) ∧
    ∃ p q,p+q=k' i∧twCoeff L p q≠0):=by
  intro i
  refine ⟨min_le_right _ _,fun h=> ?_⟩
  have he:k' i=k i:=by dsimp [k'] at *;omega
  simpa only [he] using hk i
 rw [← hN] at hsur
 obtain ⟨G,hGne,_,hGdeg,hGW,_,hGZ,hndvd,hGvan,_⟩:=
  B6401QuotBridge.exists_quotient_contact_interpolant_wtd_any
   (dy:=1) (d:=3) (D_ZF:=381) (W_F:=W)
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
  degZ_resultant_le F G 3 t.s 381 t.height (natDegree_Z_le_of_wYZ hZ) hGZ
 have hΦvan: ∀ z∈S,triEval Φ z (P z)=0:=by
  intro z hz
  have onG:evalContact (evalZContact G z) (P z)=0:=by
   apply hGvan A (by unfold Ticket.weight A;have hpos:1≤2*1478661*t.m:=Nat.le_trans (by decide) (Nat.mul_le_mul_left (2*1478661) hm);omega) z (P z) (hP z hz) (Az z) (hfit z hz)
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
  (hdeg:F.natDegree=3) (hW:wdeg wY F≤20701253) (hZ:wYZ 1 F≤381)
  (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧BadOn6410 u₀ u₁ (Az z))
  (hmatch: ∀ z∈S, ∀ i,i∈Az z ↔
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
  change W≤20701253 at hW
  rw [hw] at hlo
  omega
 have hdeg3:f3.natDegree≤16:=by omega
 have hheight: ∀ j i,((f3.coeff j).coeff i).natDegree≤381:=
  natDegree_Z_le_of_wYZ hZ 3
 classical
 let S_f3:=S.filter fun z=> triEval f3 z (P z)=0
 let S_d3:=S.filter fun z=> ¬ (evalZBiPoly f3 z≠0 ∧
  (evalZBiPoly f3 z).natDegree=f3.natDegree)
 let clean:=S.filter fun z=> triEval f3 z (P z)≠0 ∧
  (evalZBiPoly f3 z≠0∧(evalZBiPoly f3 z).natDegree=f3.natDegree)
 have liftMatch: ∀ z∈S, ∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i:=
  fun z hz i hi=> (hmatch z hz i).mp hi
 have hs3:(S_f3.card:ℚ)≤99999999619:=by
  refine (card_le_of_biPoly_pow u₀ u₁ 1 le_rfl f3 16 381 hf3 hdeg3 hheight S_f3 P Az
   (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).1) (fun z hz=> (Finset.mem_filter.mp hz).2)
   (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.1)
   (fun z hz i hi=> by simpa only [pow_one] using liftMatch z (Finset.mem_filter.mp hz).1 i hi)
   (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.2)).trans ?_
  unfold arklibBoundPowQ;norm_num [N,wY,A]
 have hsd3:S_d3.card≤381:=card_evalZBiPoly_good_deg_le f3 hf3 hheight S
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
   have hk (i:Idx):twOrdGE (L i) (k i) ∧ ∃ p q,p+q=k i∧twCoeff (L i) p q≠0:=
    ⟨twOrdGE_exactTwOrd (hL i),exists_twCoeff_exactTwOrd (hL i)⟩
   let fz:=evalZBiPoly f3 z₀
   have hFz:fz=(∑ e:KerDIdx wY W 3,cC ((f e).eval z₀)*kerDBasisPoly e.1).coeff 3:=by
    rw [← evalZContact_sum_kerD, ← hF]
    simp [fz,f3,evalZBiPoly,evalZContact]
   have hloc (i:Idx):=twOrdGE_evalZLocal_sum (BinaryIRSProfile.domain i) (linePow u₀ u₁ 1 i) f z₀ (hk i).1
   have hwt:wdegBi wY fz≤W-3*(wY-1):=by
    rw [wdegBi_le_iff]
    intro j i hn
    apply (wdegBiDom_le_iff _ _ _).mp (Nat.le_sub_of_add_le hweight) j i
    exact fun h=> hn (by simp [fz,f3,evalZBiPoly,h])
   have heval:fz.eval (P z₀)≠0:=hroot
   have hm:=sum_biMultGE_eval_le BinaryIRSProfile.domain Finset.univ wY _ fz (P z₀)
    (fun i=> if i∈Az z₀ then cubicMultiplicity (k i) else if b < k i then 1 else 0) (hP z₀ hzS).1 hwt heval (by
     intro i _
     by_cases hi:i∈Az z₀
     ·rw [if_pos hi,liftMatch z₀ hzS i hi,hFz]
      exact cubic_biMultGE (by decide) _ _ _ (by simpa [eval_linePow] using hloc i)
     ·rw [if_neg hi]
      exact cubicMiss45 (by decide) _ _ _ _ (hloc i) hFz (hd.trans hdb))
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
 have hs3n:S_f3.card≤99999999619:=by exact_mod_cast hs3
 have hcleann:clean.card≤quotCap:=by exact_mod_cast hclean
 unfold quotCap at hcleann
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6410CubicCase
end
