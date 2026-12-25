import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.GroupOfCubicMiss45
import ProximityPrize.SubmissionBinaryLower.TotalDegreeColumns6407


set_option Elab.async false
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
abbrev A:ℕ:=1477700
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
 multiplier:ℕ
 credit:ℕ
def rebate64 (k:ℕ):ℕ:=min (k-5) 4
def Ticket.mu (t:Ticket) (k:ℕ):ℕ:=t.m-(t.tilt*cubicMultiplicity (min k t.m) - (if t.credit=0 then 0 else rebate64 (min k t.m)))
def Ticket.degree (t:Ticket) (upper:ℕ):ℕ:=
 (3*t.weight+t.s*(upper-3*(wY-1)))/wY
def Ticket.resultantHeight (t:Ticket):ℕ:=3*t.height+t.s*134
def Ticket.orderCost (t:Ticket) (k:ℕ):ℕ:=
 t.height*(fmR (t.mu k) t.s-fmR (t.mu k-k) (t.s-3))
def Ticket.base (t:Ticket) (lower:ℕ):ℤ:=
 (fmE wY t.weight t.s:ℤ)*(t.height+1-(t.weight/(wY-1):ℕ)) -
 (fmE wY (t.weight-lower) (t.s-3):ℤ)*(t.height+1) -
 N*fmR t.m t.s*((134+t.s+2*t.m+1:ℕ):ℤ)
def Ticket.valid (upper:ℕ) (t:Ticket):Bool:=
 decide (0<t.m∧3≤t.s∧134+t.s+2*t.m+t.weight/(wY-1)≤t.height∧
  t.weight+2*t.tilt*(upper-3*(wY-1))<2*t.m*A+2*t.credit ∧
  max (t.resultantHeight:ℚ) (arklibBoundPowQ 1 (t.degree upper) t.resultantHeight)≤quotCap)
/-- A non-tilted test either pays directly, or forces a total
of at least t.credit missed-site multiplicities. -/
def probe64 : Ticket := ⟨9,3,0,12000000,26598599,1,0⟩
def enabled64 (b lo hi : ℕ) (t : Ticket) : Bool :=
 decide (t.credit = 0 ∨ (b=5 ∧ t.tilt=1 ∧ 9≤t.m ∧ probe64.valid hi=true ∧
  (12000000:ℤ)*(255*2097152+4*(t.credit:ℤ)) ≤ probe64.base lo))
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
  (c.floor≤c.missCost k+c.leadingCost k-c.orderCost k ∧
   c.floor≤c.fitCost k+c.leadingCost k-c.orderCost k))=true ∧
 -(c.fit:ℤ)*A+(c.mult:ℤ)*(c.upper-3*(wY-1):ℕ) +
  (c.lead:ℤ)*(c.upper-3*(wY-1)-2*c.b*wY:ℕ)-c.base<N*c.floor ∧
 c.tickets.all (enabled64 c.b c.lower c.upper)=true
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
private theorem probe_row64 (k:ℕ) :
 probe64.orderCost k ≤ 12000000*(255+4*rebate64 k) := by
 by_cases hk:k<9
 ·interval_cases k <;> decide +kernel
 ·have eq : probe64.orderCost k = probe64.orderCost 9 := by
   unfold Ticket.orderCost
   have h:probe64.mu k=9:=by simp [Ticket.mu,probe64]
   rw[h,show 9-k=0 by omega]
   decide +kernel
  rw[eq,show rebate64 k=4 by unfold rebate64;omega]
  decide +kernel

theorem select64 {ι:Type*} [Fintype ι] (k:ι→ℕ)
  (c:Interval) (hc:c.valid) (hN:Fintype.card ι=N)
  (t:Ticket) (ht:t∈c.tickets) (hs:(↑(∑ i,t.orderCost (k i)):ℤ)<t.base c.lower) :
  ∃ u:Ticket,u.valid c.upper=true ∧ (↑(∑ i,u.orderCost (k i)):ℤ)<u.base c.lower ∧
   (u.credit=0 ∨ (c.b=5 ∧ u.tilt=1 ∧ 9≤u.m ∧ u.credit≤∑ i,rebate64 (k i))) := by
 have ok:=List.all_eq_true.mp hc.1 t ht
 have extra:=List.all_eq_true.mp hc.2.2.2 t ht
 unfold enabled64 at extra
 rcases of_decide_eq_true extra with zero|⟨b,tilt,large,pv,need⟩
 ·exact ⟨t,ok,hs,Or.inl zero⟩
 by_cases paid:t.credit≤∑ i,rebate64 (k i)
 ·exact ⟨t,ok,hs,Or.inr ⟨b,tilt,large,paid⟩⟩
 refine ⟨probe64,pv,?_,Or.inl rfl⟩
 have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>probe_row64 (k i))
 rw[← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,hN,
    nsmul_eq_mul,← Finset.mul_sum] at h
 unfold N at h
 omega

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
   -(c.fit:ℤ)*(fit.card:ℤ)+(c.mult:ℤ) * ↑(∑ i,if i∈fit then cubicMultiplicity (k i) else leadingMultiplicity c.b (k i)):=by
 classical
 have hfilter:(Finset.univ:Finset ι).filter (·∈fit)=fit:=by ext i;simp
 have step (i:ι):(if i∈fit then c.fitCost (k i) else c.missCost (k i)) =
   (if i∈fit then -(c.fit:ℤ) else 0) +
   (c.mult:ℤ)*↑(if i∈fit then cubicMultiplicity (k i) else leadingMultiplicity c.b (k i)):=by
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
  (hmult:(∑ i,if i∈fit then cubicMultiplicity (k i) else leadingMultiplicity c.b (k i))≤c.upper-3*(wY-1))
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
   have hm:cubicMultiplicity j≤cubicMultiplicity (k i):=
    max_le_max (min_le_left _ _) (by dsimp[j];omega)
   have hmZ:(cubicMultiplicity j:ℤ)≤(cubicMultiplicity (k i):ℤ):=by exact_mod_cast hm
   exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmZ (Int.natCast_nonneg c.mult))
  by_cases hf:i∈fit
  ·rw[if_pos hf];change c.orderCost j=_ at hr;linarith [h.2]
  ·have hM:c.missCost j≤c.missCost (k i):=by
    unfold Interval.missCost
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast leadingMultiplicity_mono c.b (min_le_left (k i) c.cutoff)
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
 have hb:(c.mult:ℤ)*↑(∑ i,if i∈fit then cubicMultiplicity (k i) else leadingMultiplicity c.b (k i)) ≤
   (c.mult:ℤ)*(c.upper-3*(wY-1):ℕ):=
  mul_le_mul_of_nonneg_left (by exact_mod_cast hmult) (by positivity)
 have hd:(c.lead:ℤ)*↑(∑ i,leadingMultiplicity c.b (k i)) ≤
   (c.lead:ℤ)*(c.upper-3*(wY-1)-2*c.b*wY:ℕ):=
  mul_le_mul_of_nonneg_left (by exact_mod_cast hlead) (by positivity)
 linarith [hc.2.2.1]
def interval0 : Interval := ⟨0,3145722,4639584,0,0,132941184000000,-5240098336000000,[⟨13,3,0,11078432,38420199,1000000,0⟩]⟩
theorem interval0_ok : interval0.valid := by decide +kernel
def interval1 : Interval := ⟨0,4639585,6133446,0,0,132941184000000,-5240098336000000,[⟨13,3,0,11078432,38420199,1000000,0⟩]⟩
theorem interval1_ok : interval1.valid := by decide +kernel
def interval2 : Interval := ⟨0,6133447,7211862,0,0,112703280000000,-4541942184000000,[⟨12,3,0,11270328,35464799,1000000,0⟩]⟩
theorem interval2_ok : interval2.valid := by decide +kernel
def interval3 : Interval := ⟨0,7211863,8290277,0,0,112703280000000,-4541942184000000,[⟨12,3,0,11270328,35464799,1000000,0⟩]⟩
theorem interval3_ok : interval3.valid := by decide +kernel
def interval4 : Interval := ⟨0,8290278,9260779,0,0,48611376000000,-4531660496000000,[⟨12,3,0,10802528,35464799,1000000,0⟩]⟩
theorem interval4_ok : interval4.valid := by decide +kernel
def interval5 : Interval := ⟨0,9260780,10231280,0,0,48611376000000,-4531660496000000,[⟨12,3,0,10802528,35464799,1000000,0⟩]⟩
theorem interval5_ok : interval5.valid := by decide +kernel
def interval6 : Interval := ⟨0,10231281,11630277,0,0,45583956000000,-4249437676000000,[⟨12,3,0,10129768,35464799,1000000,0⟩]⟩
theorem interval6_ok : interval6.valid := by decide +kernel
def interval7 : Interval := ⟨0,11630278,13029274,0,0,45583956000000,-4249437676000000,[⟨12,3,0,10129768,35464799,1000000,0⟩]⟩
theorem interval7_ok : interval7.valid := by decide +kernel
def interval8 : Interval := ⟨0,13029275,15081002,0,0,31620072000000,-3088227032000000,[⟨10,3,0,10540024,29553999,1000000,0⟩]⟩
theorem interval8_ok : interval8.valid := by decide +kernel
def interval9 : Interval := ⟨0,15081003,17132729,0,0,31620072000000,-3088227032000000,[⟨10,3,0,10540024,29553999,1000000,0⟩]⟩
theorem interval9_ok : interval9.valid := by decide +kernel
def interval10 : Interval := ⟨0,17132730,20693413,0,0,402210144000000,-3097385424000000,[⟨29,27,0,918288,85706599,1000000,0⟩]⟩
theorem interval10_ok : interval10.valid := by decide +kernel
def interval11 : Interval := ⟨1,5242872,6434553,0,0,117849424000000,-5206801824000000,[⟨13,3,0,10713584,38420199,1000000,0⟩]⟩
theorem interval11_ok : interval11.valid := by decide +kernel
def interval12 : Interval := ⟨1,6434554,7626235,0,0,117849424000000,-5206801824000000,[⟨13,3,0,10713584,38420199,1000000,0⟩]⟩
theorem interval12_ok : interval12.valid := by decide +kernel
def interval13 : Interval := ⟨1,7626236,8480253,0,0,109849120000000,-4536768656000000,[⟨12,3,0,10984912,35464799,1000000,0⟩]⟩
theorem interval13_ok : interval13.valid := by decide +kernel
def interval14 : Interval := ⟨1,8480254,9334271,0,0,109849120000000,-4536768656000000,[⟨12,3,0,10984912,35464799,1000000,0⟩]⟩
theorem interval14_ok : interval14.valid := by decide +kernel
def interval15 : Interval := ⟨1,9334272,9961070,0,0,96422256000000,-4446137360000000,[⟨12,3,0,10713584,35464799,1000000,0⟩]⟩
theorem interval15_ok : interval15.valid := by decide +kernel
def interval16 : Interval := ⟨1,9961071,10587868,0,0,96422256000000,-4446137360000000,[⟨12,3,0,10713584,35464799,1000000,0⟩]⟩
theorem interval16_ok : interval16.valid := by decide +kernel
def interval17 : Interval := ⟨1,10587869,11436334,83216560000000,41608280000000,0,-3536703800000000,[⟨10,3,0,11888080,29553999,1000000,0⟩]⟩
theorem interval17_ok : interval17.valid := by decide +kernel
def interval18 : Interval := ⟨1,11436335,12284800,83216560000000,41608280000000,0,-3536703800000000,[⟨10,3,0,11888080,29553999,1000000,0⟩]⟩
theorem interval18_ok : interval18.valid := by decide +kernel
def interval19 : Interval := ⟨1,12284801,13554249,67041312000000,33520656000000,0,-3340892048000000,[⟨10,3,0,11173552,29553999,1000000,0⟩]⟩
theorem interval19_ok : interval19.valid := by decide +kernel
def interval20 : Interval := ⟨1,13554250,14823698,67041312000000,33520656000000,0,-3340892048000000,[⟨10,3,0,11173552,29553999,1000000,0⟩]⟩
theorem interval20_ok : interval20.valid := by decide +kernel
def interval21 : Interval := ⟨1,14823699,16723670,51046240000000,25523120000000,0,-3078088272000000,[⟨10,3,0,10209248,29553999,1000000,0⟩]⟩
theorem interval21_ok : interval21.valid := by decide +kernel
def interval22 : Interval := ⟨1,16723671,18623641,51046240000000,25523120000000,0,-3078088272000000,[⟨10,3,0,10209248,29553999,1000000,0⟩]⟩
theorem interval22_ok : interval22.valid := by decide +kernel
def interval23 : Interval := ⟨1,18623642,20693413,804420288000000,402210144000000,0,-3901805712000000,[⟨29,27,0,918288,85706599,1000000,0⟩]⟩
theorem interval23_ok : interval23.valid := by decide +kernel
def interval24 : Interval := ⟨2,7340022,8237130,0,0,110784320000000,-4686176736000000,[⟨12,3,0,11078432,35464799,1000000,0⟩]⟩
theorem interval24_ok : interval24.valid := by decide +kernel
def interval25 : Interval := ⟨2,8237131,9134238,0,0,110784320000000,-4686176736000000,[⟨12,3,0,11078432,35464799,1000000,0⟩]⟩
theorem interval25_ok : interval25.valid := by decide +kernel
def interval26 : Interval := ⟨2,9134239,9789102,0,0,100515200000000,-5005656960000000,[⟨13,3,0,10051520,38420199,1000000,0⟩]⟩
theorem interval26_ok : interval26.valid := by decide +kernel
def interval27 : Interval := ⟨2,9789103,10443966,0,0,100515200000000,-5005656960000000,[⟨13,3,0,10051520,38420199,1000000,0⟩]⟩
theorem interval27_ok : interval27.valid := by decide +kernel
def interval28 : Interval := ⟨2,10443967,10917878,36327960000000,12109320000000,60546600000000,-3584358720000000,[⟨10,3,0,12109320,29553999,1000000,0⟩]⟩
theorem interval28_ok : interval28.valid := by decide +kernel
def interval29 : Interval := ⟨2,10917879,11391790,36327960000000,12109320000000,60546600000000,-3584358720000000,[⟨10,3,0,12109320,29553999,1000000,0⟩]⟩
theorem interval29_ok : interval29.valid := by decide +kernel
def interval30 : Interval := ⟨2,11391791,11831616,154545040000000,41608280000000,0,-3608032280000000,[⟨10,3,0,11888080,29553999,1000000,0⟩]⟩
theorem interval30_ok : interval30.valid := by decide +kernel
def interval31 : Interval := ⟨2,11831617,12271442,154545040000000,41608280000000,0,-3608032280000000,[⟨10,3,0,11888080,29553999,1000000,0⟩]⟩
theorem interval31_ok : interval31.valid := by decide +kernel
def interval32 : Interval := ⟨2,12271443,12919580,137627808000000,34406952000000,0,-3498040120000000,[⟨10,3,0,11468984,29553999,1000000,0⟩]⟩
theorem interval32_ok : interval32.valid := by decide +kernel
def interval33 : Interval := ⟨2,12919581,13567718,137627808000000,34406952000000,0,-3498040120000000,[⟨10,3,0,11468984,29553999,1000000,0⟩]⟩
theorem interval33_ok : interval33.valid := by decide +kernel
def interval34 : Interval := ⟨2,13567719,14475732,109849120000000,27462280000000,0,-3366875528000000,[⟨10,3,0,10984912,29553999,1000000,0⟩]⟩
theorem interval34_ok : interval34.valid := by decide +kernel
def interval35 : Interval := ⟨2,14475733,15383745,109849120000000,27462280000000,0,-3366875528000000,[⟨10,3,0,10984912,29553999,1000000,0⟩]⟩
theorem interval35_ok : interval35.valid := by decide +kernel
def interval36 : Interval := ⟨2,15383746,16816509,71328480000000,17832120000000,0,-2347895800000000,[⟨8,3,0,11888080,23643199,1000000,0⟩]⟩
theorem interval36_ok : interval36.valid := by decide +kernel
def interval37 : Interval := ⟨2,16816510,18249273,71328480000000,17832120000000,0,-2347895800000000,[⟨8,3,0,11888080,23643199,1000000,0⟩]⟩
theorem interval37_ok : interval37.valid := by decide +kernel
def interval38 : Interval := ⟨2,18249274,20693413,1520684928000000,380171232000000,0,-4816420560000000,[⟨29,27,0,918288,85706599,1000000,0⟩]⟩
theorem interval38_ok : interval38.valid := by decide +kernel
def interval39 : Interval := ⟨3,9437172,10049676,0,0,96422256000000,-4638981872000000,[⟨12,3,0,10713584,35464799,1000000,0⟩]⟩
theorem interval39_ok : interval39.valid := by decide +kernel
def interval40 : Interval := ⟨3,10049677,10662181,0,0,96422256000000,-4638981872000000,[⟨12,3,0,10713584,35464799,1000000,0⟩]⟩
theorem interval40_ok : interval40.valid := by decide +kernel
def interval41 : Interval := ⟨3,10662182,11097957,0,0,84765240000000,-3644905320000000,[⟨10,3,0,12109320,29553999,1000000,0⟩]⟩
theorem interval41_ok : interval41.valid := by decide +kernel
def interval42 : Interval := ⟨3,11097958,11533732,0,0,84765240000000,-3644905320000000,[⟨10,3,0,12109320,29553999,1000000,0⟩]⟩
theorem interval42_ok : interval42.valid := by decide +kernel
def interval43 : Interval := ⟨3,11533733,11861217,0,0,71328480000000,-3590200160000000,[⟨10,3,0,11888080,29553999,1000000,0⟩]⟩
theorem interval43_ok : interval43.valid := by decide +kernel
def interval44 : Interval := ⟨3,11861218,12188701,0,0,71328480000000,-3590200160000000,[⟨10,3,0,11888080,29553999,1000000,0⟩]⟩
theorem interval44_ok : interval44.valid := by decide +kernel
def interval45 : Interval := ⟨3,12188702,12450813,63501000000000,12700200000000,38100600000000,-3136949400000000,[⟨9,3,0,12700200,26598599,1000000,0⟩]⟩
theorem interval45_ok : interval45.valid := by decide +kernel
def interval46 : Interval := ⟨3,12450814,12712925,63501000000000,12700200000000,38100600000000,-3136949400000000,[⟨9,3,0,12700200,26598599,1000000,0⟩]⟩
theorem interval46_ok : interval46.valid := by decide +kernel
def interval47 : Interval := ⟨3,12712926,12955919,196706456000000,34712904000000,0,-3587000080000000,[⟨10,3,0,11570968,29553999,1000000,0⟩]⟩
theorem interval47_ok : interval47.valid := by decide +kernel
def interval48 : Interval := ⟨3,12955920,13198913,196706456000000,34712904000000,0,-3587000080000000,[⟨10,3,0,11570968,29553999,1000000,0⟩]⟩
theorem interval48_ok : interval48.valid := by decide +kernel
def interval49 : Interval := ⟨3,13198914,13551179,146868480000000,26703360000000,0,-2656984320000000,[⟨8,3,0,13351680,23643199,1000000,0⟩]⟩
theorem interval49_ok : interval49.valid := by decide +kernel
def interval50 : Interval := ⟨3,13551180,13903445,146868480000000,26703360000000,0,-2656984320000000,[⟨8,3,0,13351680,23643199,1000000,0⟩]⟩
theorem interval50_ok : interval50.valid := by decide +kernel
def interval51 : Interval := ⟨3,13903446,14374876,167967520000000,29994200000000,0,-3017416520000000,[⟨9,3,0,11997680,26598599,1000000,0⟩]⟩
theorem interval51_ok : interval51.valid := by decide +kernel
def interval52 : Interval := ⟨3,14374877,14846307,167967520000000,29994200000000,0,-3017416520000000,[⟨9,3,0,11997680,26598599,1000000,0⟩]⟩
theorem interval52_ok : interval52.valid := by decide +kernel
def interval53 : Interval := ⟨3,14846308,15517984,162037920000000,27006320000000,0,-3364987472000000,[⟨10,3,0,10802528,29553999,1000000,0⟩]⟩
theorem interval53_ok : interval53.valid := by decide +kernel
def interval54 : Interval := ⟨3,15517985,16189660,162037920000000,27006320000000,0,-3364987472000000,[⟨10,3,0,10802528,29553999,1000000,0⟩]⟩
theorem interval54_ok : interval54.valid := by decide +kernel
def interval55 : Interval := ⟨3,16189661,17171665,131818944000000,21969824000000,0,-2779182736000000,[⟨9,3,0,10984912,26598599,1000000,0⟩]⟩
theorem interval55_ok : interval55.valid := by decide +kernel
def interval56 : Interval := ⟨3,17171666,18153669,131818944000000,21969824000000,0,-2779182736000000,[⟨9,3,0,10984912,26598599,1000000,0⟩]⟩
theorem interval56_ok : interval56.valid := by decide +kernel
def interval57 : Interval := ⟨3,18153670,20693413,90783252000000,15130542000000,0,-1190989806000000,[⟨8,5,0,4323012,23643199,1000000,0⟩]⟩
theorem interval57_ok : interval57.valid := by decide +kernel
def interval58 : Interval := ⟨4,11534322,11861731,0,0,71328480000000,-3661528640000000,[⟨10,3,0,11888080,29553999,1000000,0⟩]⟩
theorem interval58_ok : interval58.valid := by decide +kernel
def interval59 : Interval := ⟨4,11861732,12189141,0,0,71328480000000,-3661528640000000,[⟨10,3,0,11888080,29553999,1000000,0⟩]⟩
theorem interval59_ok : interval59.valid := by decide +kernel
def interval60 : Interval := ⟨4,12189142,12434519,0,0,70682784000000,-3628382912000000,[⟨10,3,0,11780464,29553999,1000000,0⟩]⟩
theorem interval60_ok : interval60.valid := by decide +kernel
def interval61 : Interval := ⟨4,12434520,12679897,0,0,70682784000000,-3628382912000000,[⟨10,3,0,11780464,29553999,1000000,0⟩]⟩
theorem interval61_ok : interval61.valid := by decide +kernel
def interval62 : Interval := ⟨4,12679898,12863751,0,0,70048656000000,-3595831008000000,[⟨10,3,0,11674776,29553999,1000000,0⟩]⟩
theorem interval62_ok : interval62.valid := by decide +kernel
def interval63 : Interval := ⟨4,12863752,13047604,0,0,70048656000000,-3595831008000000,[⟨10,3,0,11674776,29553999,1000000,0⟩]⟩
theorem interval63_ok : interval63.valid := by decide +kernel
def interval64 : Interval := ⟨4,13047605,13189331,69425808000000,11570968000000,46283872000000,-3575429112000000,[⟨10,3,0,11570968,29553999,1000000,0⟩]⟩
theorem interval64_ok : interval64.valid := by decide +kernel
def interval65 : Interval := ⟨4,13189332,13331057,69425808000000,11570968000000,46283872000000,-3575429112000000,[⟨10,3,0,11570968,29553999,1000000,0⟩]⟩
theorem interval65_ok : interval65.valid := by decide +kernel
def interval66 : Interval := ⟨4,13331058,13444223,68813904000000,11468984000000,45875936000000,-3543916056000000,[⟨10,3,0,11468984,29553999,1000000,0⟩]⟩
theorem interval66_ok : interval66.valid := by decide +kernel
def interval67 : Interval := ⟨4,13444224,13557388,68813904000000,11468984000000,45875936000000,-3543916056000000,[⟨10,3,0,11468984,29553999,1000000,0⟩]⟩
theorem interval67_ok : interval67.valid := by decide +kernel
def interval68 : Interval := ⟨4,13557389,13655929,74033712000000,12338952000000,37016856000000,-3097076952000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval68_ok : interval68.valid := by decide +kernel
def interval69 : Interval := ⟨4,13655930,13754470,74033712000000,12338952000000,37016856000000,-3097076952000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval69_ok : interval69.valid := by decide +kernel
def interval70 : Interval := ⟨4,13754471,13866655,173571840000000,26703360000000,0,-2683687680000000,[⟨8,3,0,13351680,23643199,1000000,0⟩]⟩
theorem interval70_ok : interval70.valid := by decide +kernel
def interval71 : Interval := ⟨4,13866656,13978839,173571840000000,26703360000000,0,-2683687680000000,[⟨8,3,0,13351680,23643199,1000000,0⟩]⟩
theorem interval71_ok : interval71.valid := by decide +kernel
def interval72 : Interval := ⟨4,13978840,14122484,171808854637572,26432131482704,0,-2696077102866932,[⟨7,3,0,14384688,20687799,459380,0⟩,⟨9,3,0,12223056,26598599,540620,0⟩]⟩
theorem interval72_ok : interval72.valid := by decide +kernel
def interval73 : Interval := ⟨4,14122485,14266129,171808854637572,26432131482704,0,-2696077102866932,[⟨7,3,0,14384688,20687799,459380,0⟩,⟨9,3,0,12223056,26598599,540620,0⟩]⟩
theorem interval73_ok : interval73.valid := by decide +kernel
def interval74 : Interval := ⟨4,14266130,14448099,170081673571876,26166411318748,0,-2668973750711576,[⟨7,3,0,14227440,20687799,459788,0⟩,⟨9,3,0,12109320,26598599,540212,0⟩]⟩
theorem interval74_ok : interval74.valid := by decide +kernel
def interval75 : Interval := ⟨4,14448100,14630069,170081673571876,26166411318748,0,-2668973750711576,[⟨7,3,0,14227440,20687799,459788,0⟩,⟨9,3,0,12109320,26598599,540212,0⟩]⟩
theorem interval75_ok : interval75.valid := by decide +kernel
def interval76 : Interval := ⟨4,14630070,14850701,168389208000000,25906032000000,0,-2603556216000000,[⟨8,3,0,12953016,23643199,1000000,0⟩]⟩
theorem interval76_ok : interval76.valid := by decide +kernel
def interval77 : Interval := ⟨4,14850702,15071332,168389208000000,25906032000000,0,-2603556216000000,[⟨8,3,0,12953016,23643199,1000000,0⟩]⟩
theorem interval77_ok : interval77.valid := by decide +kernel
def interval78 : Interval := ⟨4,15071333,15391784,139702200000000,19050300000000,0,-2571790500000000,[⟨8,3,0,12700200,23643199,1000000,0⟩]⟩
theorem interval78_ok : interval78.valid := by decide +kernel
def interval79 : Interval := ⟨4,15391785,15712235,139702200000000,19050300000000,0,-2571790500000000,[⟨8,3,0,12700200,23643199,1000000,0⟩]⟩
theorem interval79_ok : interval79.valid := by decide +kernel
def interval80 : Interval := ⟨4,15712236,16195066,169521597678704,24217371096956,0,-2343030619911980,[⟨7,4,0,11886856,20687799,509331,0⟩,⟨8,3,0,12338952,23643199,490669,0⟩]⟩
theorem interval80_ok : interval80.valid := by decide +kernel
def interval81 : Interval := ⟨4,16195067,16677897,169521597678704,24217371096956,0,-2343030619911980,[⟨7,4,0,11886856,20687799,509331,0⟩,⟨8,3,0,12338952,23643199,490669,0⟩]⟩
theorem interval81_ok : interval81.valid := by decide +kernel
def interval82 : Interval := ⟨4,16677898,17351190,90671112000000,12953016000000,0,-2007717480000000,[⟨7,3,0,12953016,20687799,1000000,0⟩]⟩
theorem interval82_ok : interval82.valid := by decide +kernel
def interval83 : Interval := ⟨4,17351191,18024482,90671112000000,12953016000000,0,-2007717480000000,[⟨7,3,0,12953016,20687799,1000000,0⟩]⟩
theorem interval83_ok : interval83.valid := by decide +kernel
def interval84 : Interval := ⟨4,18024483,20693413,41483104000000,5185388000000,0,-980038332000000,[⟨7,4,0,5185388,20687799,1000000,0⟩]⟩
theorem interval84_ok : interval84.valid := by decide +kernel
def interval85 : Interval := ⟨5,13631472,13666594,0,0,57344920000000,-3601260976000000,[⟨10,3,0,11468984,29553999,1000000,0⟩]⟩
theorem interval85_ok : interval85.valid := by decide +kernel
def interval86 : Interval := ⟨5,13666595,13701716,0,0,57344920000000,-3601260976000000,[⟨10,3,0,11468984,29553999,1000000,0⟩]⟩
theorem interval86_ok : interval86.valid := by decide +kernel
def interval87 : Interval := ⟨5,13701717,13731235,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval87_ok : interval87.valid := by decide +kernel
def interval88 : Interval := ⟨5,13731236,13745995,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval88_ok : interval88.valid := by decide +kernel
def interval89 : Interval := ⟨5,13745996,13760754,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval89_ok : interval89.valid := by decide +kernel
def interval90 : Interval := ⟨5,13760755,13773669,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval90_ok : interval90.valid := by decide +kernel
def interval91 : Interval := ⟨5,13773670,13786583,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval91_ok : interval91.valid := by decide +kernel
def interval92 : Interval := ⟨5,13786584,13799498,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval92_ok : interval92.valid := by decide +kernel
def interval93 : Interval := ⟨5,13799499,13812412,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval93_ok : interval93.valid := by decide +kernel
def interval94 : Interval := ⟨5,13812413,13823713,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval94_ok : interval94.valid := by decide +kernel
def interval95 : Interval := ⟨5,13823714,13835013,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval95_ok : interval95.valid := by decide +kernel
def interval96 : Interval := ⟨5,13835014,13846313,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval96_ok : interval96.valid := by decide +kernel
def interval97 : Interval := ⟨5,13846314,13857613,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval97_ok : interval97.valid := by decide +kernel
def interval98 : Interval := ⟨5,13857614,13867501,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval98_ok : interval98.valid := by decide +kernel
def interval99 : Interval := ⟨5,13867502,13872445,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval99_ok : interval99.valid := by decide +kernel
def interval100 : Interval := ⟨5,13872446,13877389,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval100_ok : interval100.valid := by decide +kernel
def interval101 : Interval := ⟨5,13877390,13882333,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval101_ok : interval101.valid := by decide +kernel
def interval102 : Interval := ⟨5,13882334,13887277,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval102_ok : interval102.valid := by decide +kernel
def interval103 : Interval := ⟨5,13887278,13892221,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval103_ok : interval103.valid := by decide +kernel
def interval104 : Interval := ⟨5,13892222,13897164,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval104_ok : interval104.valid := by decide +kernel
def interval105 : Interval := ⟨5,13897165,13901490,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval105_ok : interval105.valid := by decide +kernel
def interval106 : Interval := ⟨5,13901491,13905816,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval106_ok : interval106.valid := by decide +kernel
def interval107 : Interval := ⟨5,13905817,13910142,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval107_ok : interval107.valid := by decide +kernel
def interval108 : Interval := ⟨5,13910143,13912305,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval108_ok : interval108.valid := by decide +kernel
def interval109 : Interval := ⟨5,13912306,13914468,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval109_ok : interval109.valid := by decide +kernel
def interval110 : Interval := ⟨5,13914469,13916631,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval110_ok : interval110.valid := by decide +kernel
def interval111 : Interval := ⟨5,13916632,13918794,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval111_ok : interval111.valid := by decide +kernel
def interval112 : Interval := ⟨5,13918795,13920957,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval112_ok : interval112.valid := by decide +kernel
def interval113 : Interval := ⟨5,13920958,13923120,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval113_ok : interval113.valid := by decide +kernel
def interval114 : Interval := ⟨5,13923121,13925283,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval114_ok : interval114.valid := by decide +kernel
def interval115 : Interval := ⟨5,13925284,13927446,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval115_ok : interval115.valid := by decide +kernel
def interval116 : Interval := ⟨5,13927447,13928528,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval116_ok : interval116.valid := by decide +kernel
def interval117 : Interval := ⟨5,13928529,13929609,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval117_ok : interval117.valid := by decide +kernel
def interval118 : Interval := ⟨5,13929610,13930690,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval118_ok : interval118.valid := by decide +kernel
def interval119 : Interval := ⟨5,13930691,13931771,0,0,49355808000000,-3146432760000000,[⟨9,3,0,12338952,26598599,1000000,0⟩]⟩
theorem interval119_ok : interval119.valid := by decide +kernel
def interval120 : Interval := ⟨5,13931772,13939342,0,0,2664000000,-419340000000,[⟨9,3,0,12000000,26598599,128,0⟩,⟨17,6,1,6000000,29258019,10,301730⟩]⟩
theorem interval120_ok : interval120.valid := by decide +kernel
def interval121 : Interval := ⟨5,13939343,13946913,0,0,2664000000,-419340000000,[⟨9,3,0,12000000,26598599,128,0⟩,⟨17,6,1,6000000,29256125,10,308354⟩]⟩
theorem interval121_ok : interval121.valid := by decide +kernel
def interval122 : Interval := ⟨5,13946914,13962054,0,0,2664000000,-419340000000,[⟨9,3,0,12000000,26598599,128,0⟩,⟨17,6,1,6000000,29239093,10,314979⟩]⟩
theorem interval122_ok : interval122.valid := by decide +kernel
def interval123 : Interval := ⟨5,13962055,13977195,0,0,2664000000,-419340000000,[⟨9,3,0,12000000,26598599,128,0⟩,⟨17,6,1,6000000,29235307,10,328227⟩]⟩
theorem interval123_ok : interval123.valid := by decide +kernel
def interval124 : Interval := ⟨5,13977196,13992336,0,0,2664000000,-419340000000,[⟨9,3,0,12000000,26598599,128,0⟩,⟨17,6,1,6000000,29231523,10,341476⟩]⟩
theorem interval124_ok : interval124.valid := by decide +kernel
def interval125 : Interval := ⟨5,13992337,14022618,0,0,2664000000,-419340000000,[⟨9,3,0,12000000,26598599,128,0⟩,⟨17,6,1,6000000,29197453,10,354723⟩]⟩
theorem interval125_ok : interval125.valid := by decide +kernel
def interval126 : Interval := ⟨5,14022619,14052900,0,0,2664000000,-419340000000,[⟨9,3,0,12000000,26598599,128,0⟩,⟨17,6,1,6000000,29188153,10,380355⟩]⟩
theorem interval126_ok : interval126.valid := by decide +kernel
def interval127 : Interval := ⟨5,14052901,14083183,0,0,2580000000,-428160000000,[⟨9,3,0,12000000,26598599,130,0⟩,⟨17,7,1,6000000,29173011,10,403067⟩]⟩
theorem interval127_ok : interval127.valid := by decide +kernel
def interval128 : Interval := ⟨5,14083184,14113465,0,0,2580000000,-428160000000,[⟨9,3,0,12000000,26598599,130,0⟩,⟨17,7,1,6000000,29157873,10,425780⟩]⟩
theorem interval128_ok : interval128.valid := by decide +kernel
def interval129 : Interval := ⟨5,14113466,14143747,0,0,2580000000,-428160000000,[⟨9,3,0,12000000,26598599,130,0⟩,⟨17,7,1,6000000,29142731,10,448491⟩]⟩
theorem interval129_ok : interval129.valid := by decide +kernel
def interval130 : Interval := ⟨5,14143748,14174029,0,0,2580000000,-428160000000,[⟨9,3,0,12000000,26598599,130,0⟩,⟨17,7,1,6000000,29127591,10,471203⟩]⟩
theorem interval130_ok : interval130.valid := by decide +kernel
def interval131 : Interval := ⟨5,14174030,14234594,0,0,2664000000,-419340000000,[⟨9,3,0,12000000,26598599,128,0⟩,⟨17,6,1,6000000,29051883,10,493914⟩]⟩
theorem interval131_ok : interval131.valid := by decide +kernel
def interval132 : Interval := ⟨5,14234595,14295158,0,0,2580000000,-428160000000,[⟨9,3,0,12000000,26598599,130,0⟩,⟨17,7,1,6000000,29021601,10,539337⟩]⟩
theorem interval132_ok : interval132.valid := by decide +kernel
def interval133 : Interval := ⟨5,14295159,14355723,0,0,2580000000,-428160000000,[⟨9,3,0,12000000,26598599,130,0⟩,⟨17,7,1,6000000,28991317,10,584760⟩]⟩
theorem interval133_ok : interval133.valid := by decide +kernel
def interval134 : Interval := ⟨5,14355724,14416287,0,0,2580000000,-428160000000,[⟨9,3,0,12000000,26598599,130,0⟩,⟨17,7,1,6000000,28961039,10,630185⟩]⟩
theorem interval134_ok : interval134.valid := by decide +kernel
def interval135 : Interval := ⟨5,14416288,14476852,0,0,2580000000,-428160000000,[⟨9,3,0,12000000,26598599,130,0⟩,⟨17,7,1,6000000,28930755,10,675608⟩]⟩
theorem interval135_ok : interval135.valid := by decide +kernel
def interval136 : Interval := ⟨5,14476853,14537416,0,0,2580000000,-428160000000,[⟨9,3,0,12000000,26598599,130,0⟩,⟨17,7,1,6000000,28900473,10,721031⟩]⟩
theorem interval136_ok : interval136.valid := by decide +kernel
def interval137 : Interval := ⟨5,14537417,14658545,0,0,2664000000,-419340000000,[⟨9,3,0,12000000,26598599,128,0⟩,⟨17,6,1,6000000,28749061,10,766454⟩]⟩
theorem interval137_ok : interval137.valid := by decide +kernel
def interval138 : Interval := ⟨5,14658546,14779674,0,0,2580000000,-428160000000,[⟨9,3,0,12000000,26598599,130,0⟩,⟨17,7,1,6000000,28688499,10,857302⟩]⟩
theorem interval138_ok : interval138.valid := by decide +kernel
def interval139 : Interval := ⟨5,14779675,14900802,0,0,2580000000,-428160000000,[⟨9,3,0,12000000,26598599,130,0⟩,⟨17,7,1,6000000,28627935,10,948148⟩]⟩
theorem interval139_ok : interval139.valid := by decide +kernel
def interval140 : Interval := ⟨5,14900803,14922870,103319518825860,12914939853232,0,-2645289025847176,[⟨8,3,0,12953016,23643199,990039,0⟩,⟨17,6,1,9130536,26687503,9961,0⟩]⟩
theorem interval140_ok : interval140.valid := by decide +kernel
def interval141 : Interval := ⟨5,14922871,14944937,103319518825860,12914939853232,0,-2645289025847176,[⟨8,3,0,12953016,23643199,990039,0⟩,⟨17,6,1,9130536,26643369,9961,0⟩]⟩
theorem interval141_ok : interval141.valid := by decide +kernel
def interval142 : Interval := ⟨5,14944938,14989071,103319518825860,12914939853232,0,-2645289025847176,[⟨8,3,0,12953016,23643199,990039,0⟩,⟨17,6,1,9130536,26555101,9961,0⟩]⟩
theorem interval142_ok : interval142.valid := by decide +kernel
def interval143 : Interval := ⟨5,14989072,15052553,103319518825860,12914939853232,0,-2645289025847176,[⟨8,3,0,12953016,23643199,990039,0⟩,⟨17,6,1,9130536,26428137,9961,0⟩]⟩
theorem interval143_ok : interval143.valid := by decide +kernel
def interval144 : Interval := ⟨5,15052554,15116034,103319518825860,12914939853232,0,-2645289025847176,[⟨8,3,0,12953016,23643199,990039,0⟩,⟨17,6,1,9130536,26301175,9961,0⟩]⟩
theorem interval144_ok : interval144.valid := by decide +kernel
def interval145 : Interval := ⟨5,15116035,15208386,106145264219548,13268158027444,0,-2623718456860528,[⟨8,3,0,12825360,23643199,990636,0⟩,⟨18,6,1,8587696,29071871,9364,0⟩]⟩
theorem interval145_ok : interval145.valid := by decide +kernel
def interval146 : Interval := ⟨5,15208387,15300738,106145264219548,13268158027444,0,-2623718456860528,[⟨8,3,0,12825360,23643199,990636,0⟩,⟨18,6,1,8587696,28887167,9364,0⟩]⟩
theorem interval146_ok : interval146.valid := by decide +kernel
def interval147 : Interval := ⟨5,15300739,15428697,105119020496972,13139877562120,0,-2598351164935576,[⟨8,3,0,12700200,23643199,990727,0⟩,⟨18,6,1,8587696,28631249,9273,0⟩]⟩
theorem interval147_ok : interval147.valid := by decide +kernel
def interval148 : Interval := ⟨5,15428698,15556655,105119020496972,13139877562120,0,-2598351164935576,[⟨8,3,0,12700200,23643199,990727,0⟩,⟨18,6,1,8587696,28375333,9273,0⟩]⟩
theorem interval148_ok : interval148.valid := by decide +kernel
def interval149 : Interval := ⟨5,15556656,15707709,105956604682868,13244575585360,0,-2573697966602468,[⟨8,3,0,12577456,23643199,991097,0⟩,⟨18,7,1,7955648,28073225,8903,0⟩]⟩
theorem interval149_ok : interval149.valid := by decide +kernel
def interval150 : Interval := ⟨5,15707710,15858763,105956604682868,13244575585360,0,-2573697966602468,[⟨8,3,0,12577456,23643199,991097,0⟩,⟨18,7,1,7955648,27771117,8903,0⟩]⟩
theorem interval150_ok : interval150.valid := by decide +kernel
def interval151 : Interval := ⟨5,15858764,16064958,109051008000000,13631376000000,0,-2126494656000000,[⟨7,3,0,13631376,20687799,1000000,0⟩]⟩
theorem interval151_ok : interval151.valid := by decide +kernel
def interval152 : Interval := ⟨5,16064959,16271153,109051008000000,13631376000000,0,-2126494656000000,[⟨7,3,0,13631376,20687799,1000000,0⟩]⟩
theorem interval152_ok : interval152.valid := by decide +kernel
def interval153 : Interval := ⟨5,16271154,16579440,106813440000000,13351680000000,0,-2082862080000000,[⟨7,3,0,13351680,20687799,1000000,0⟩]⟩
theorem interval153_ok : interval153.valid := by decide +kernel
def interval154 : Interval := ⟨5,16579441,16887726,106813440000000,13351680000000,0,-2082862080000000,[⟨7,3,0,13351680,20687799,1000000,0⟩]⟩
theorem interval154_ok : interval154.valid := by decide +kernel
def interval155 : Interval := ⟨5,16887727,17267518,183484288000000,22935536000000,0,-2155940384000000,[⟨7,4,0,11467768,20687799,1000000,0⟩]⟩
theorem interval155_ok : interval155.valid := by decide +kernel
def interval156 : Interval := ⟨5,17267519,17647309,183484288000000,22935536000000,0,-2155940384000000,[⟨7,4,0,11467768,20687799,1000000,0⟩]⟩
theorem interval156_ok : interval156.valid := by decide +kernel
def interval157 : Interval := ⟨5,17647310,18712259,96411312000000,10712368000000,0,-2035349920000000,[⟨7,4,0,10712368,20687799,1000000,0⟩]⟩
theorem interval157_ok : interval157.valid := by decide +kernel
def interval158 : Interval := ⟨5,18712260,19777208,96411312000000,10712368000000,0,-2035349920000000,[⟨7,4,0,10712368,20687799,1000000,0⟩]⟩
theorem interval158_ok : interval158.valid := by decide +kernel
def interval159 : Interval := ⟨5,19777209,20693413,157112082747420,17456898083048,0,-1271311367189736,[⟨8,5,0,4323012,23643199,993627,0⟩,⟨29,27,0,918288,85706599,6373,0⟩]⟩
theorem interval159_ok : interval159.valid := by decide +kernel
def interval160 : Interval := ⟨6,15728622,15781504,0,0,0,-2999699529813480,[⟨9,3,0,11674776,26598599,964945,0⟩,⟨16,5,1,10623656,22014835,35055,0⟩]⟩
theorem interval160_ok : interval160.valid := by decide +kernel
def interval161 : Interval := ⟨6,15781505,15834387,0,0,0,-2999699529813480,[⟨9,3,0,11674776,26598599,964945,0⟩,⟨16,5,1,10623656,21909069,35055,0⟩]⟩
theorem interval161_ok : interval161.valid := by decide +kernel
def interval162 : Interval := ⟨6,15834388,15891531,0,0,0,-2999699529813480,[⟨9,3,0,11674776,26598599,964945,0⟩,⟨16,5,1,10623656,21794781,35055,0⟩]⟩
theorem interval162_ok : interval162.valid := by decide +kernel
def interval163 : Interval := ⟨6,15891532,15948675,0,0,0,-2999699529813480,[⟨9,3,0,11674776,26598599,964945,0⟩,⟨16,5,1,10623656,21680493,35055,0⟩]⟩
theorem interval163_ok : interval163.valid := by decide +kernel
def interval164 : Interval := ⟨6,15948676,16010180,0,0,0,-2974798718976640,[⟨9,3,0,11570968,26598599,965520,0⟩,⟨16,5,1,10711144,21557483,34480,0⟩]⟩
theorem interval164_ok : interval164.valid := by decide +kernel
def interval165 : Interval := ⟨6,16010181,16071684,0,0,0,-2974798718976640,[⟨9,3,0,11570968,26598599,965520,0⟩,⟨16,5,1,10711144,21434475,34480,0⟩]⟩
theorem interval165_ok : interval165.valid := by decide +kernel
def interval166 : Interval := ⟨6,16071685,16139371,0,0,0,-3023566185351072,[⟨9,3,0,11570968,26598599,968356,0⟩,⟨20,3,1,9974464,33120701,31644,0⟩]⟩
theorem interval166_ok : interval166.valid := by decide +kernel
def interval167 : Interval := ⟨6,16139372,16207058,0,0,0,-3023566185351072,[⟨9,3,0,11570968,26598599,968356,0⟩,⟨20,3,1,9974464,32985327,31644,0⟩]⟩
theorem interval167_ok : interval167.valid := by decide +kernel
def interval168 : Interval := ⟨6,16207059,16276419,0,0,0,-2996021914451456,[⟨9,3,0,11570968,26598599,967464,0⟩,⟨18,3,1,11468984,26935805,32536,0⟩]⟩
theorem interval168_ok : interval168.valid := by decide +kernel
def interval169 : Interval := ⟨6,16276420,16345780,0,0,0,-2996021914451456,[⟨9,3,0,11570968,26598599,967464,0⟩,⟨18,3,1,11468984,26797083,32536,0⟩]⟩
theorem interval169_ok : interval169.valid := by decide +kernel
def interval170 : Interval := ⟨6,16345781,16413500,0,0,0,-2970467039503744,[⟨9,3,0,11468984,26598599,971154,0⟩,⟨18,3,1,11468984,26661643,28846,0⟩]⟩
theorem interval170_ok : interval170.valid := by decide +kernel
def interval171 : Interval := ⟨6,16413501,16481219,0,0,0,-2970467039503744,[⟨9,3,0,11468984,26598599,971154,0⟩,⟨18,3,1,11468984,26526205,28846,0⟩]⟩
theorem interval171_ok : interval171.valid := by decide +kernel
def interval172 : Interval := ⟨6,16481220,16554664,0,0,0,-2982931669480000,[⟨9,3,0,11468984,26598599,972125,0⟩,⟨19,3,1,10713584,29334715,27875,0⟩]⟩
theorem interval172_ok : interval172.valid := by decide +kernel
def interval173 : Interval := ⟨6,16554665,16628108,0,0,0,-2982931669480000,[⟨9,3,0,11468984,26598599,972125,0⟩,⟨19,3,1,10713584,29187827,27875,0⟩]⟩
theorem interval173_ok : interval173.valid := by decide +kernel
def interval174 : Interval := ⟨6,16628109,16677062,0,0,0,-2108288178352400,[⟨7,3,0,13351680,20687799,989207,0⟩,⟨18,4,1,10370776,26134519,10793,0⟩]⟩
theorem interval174_ok : interval174.valid := by decide +kernel
def interval175 : Interval := ⟨6,16677063,16726016,0,0,0,-2108288178352400,[⟨7,3,0,13351680,20687799,989207,0⟩,⟨18,4,1,10370776,26036611,10793,0⟩]⟩
theorem interval175_ok : interval175.valid := by decide +kernel
def interval176 : Interval := ⟨6,16726017,16823924,0,0,0,-2108288178352400,[⟨7,3,0,13351680,20687799,989207,0⟩,⟨18,4,1,10370776,25840795,10793,0⟩]⟩
theorem interval176_ok : interval176.valid := by decide +kernel
def interval177 : Interval := ⟨6,16823925,16959070,0,0,0,-2088371880169568,[⟨7,3,0,13216096,20687799,989762,0⟩,⟨18,5,1,9464048,25570503,10238,0⟩]⟩
theorem interval177_ok : interval177.valid := by decide +kernel
def interval178 : Interval := ⟨6,16959071,17094216,0,0,0,-2088371880169568,[⟨7,3,0,13216096,20687799,989762,0⟩,⟨18,5,1,9464048,25300211,10238,0⟩]⟩
theorem interval178_ok : interval178.valid := by decide +kernel
def interval179 : Interval := ⟨6,17094217,17371036,0,0,0,-2200201101310640,[⟨7,4,0,11467768,20687799,982365,0⟩,⟨18,5,1,9464048,24746571,17635,0⟩]⟩
theorem interval179_ok : interval179.valid := by decide +kernel
def interval180 : Interval := ⟨6,17371037,17647855,0,0,0,-2200201101310640,[⟨7,4,0,11467768,20687799,982365,0⟩,⟨18,5,1,9464048,24192933,17635,0⟩]⟩
theorem interval180_ok : interval180.valid := by decide +kernel
def interval181 : Interval := ⟨6,17647856,18404778,108917360000000,10891736000000,0,-2080321576000000,[⟨7,4,0,10891736,20687799,1000000,0⟩]⟩
theorem interval181_ok : interval181.valid := by decide +kernel
def interval182 : Interval := ⟨6,18404779,19161701,108917360000000,10891736000000,0,-2080321576000000,[⟨7,4,0,10891736,20687799,1000000,0⟩]⟩
theorem interval182_ok : interval182.valid := by decide +kernel
def interval183 : Interval := ⟨6,19161702,20693413,0,0,0,-995594496000000,[⟨7,4,0,5185388,20687799,1000000,0⟩]⟩
theorem interval183_ok : interval183.valid := by decide +kernel
def interval184 : Interval := ⟨7,17825772,18419953,0,0,0,-2108274790634496,[⟨7,4,0,10983688,20687799,983057,0⟩,⟨18,4,1,10801304,22648737,16943,0⟩]⟩
theorem interval184_ok : interval184.valid := by decide +kernel
def interval185 : Interval := ⟨7,18419954,19014134,0,0,0,-2108274790634496,[⟨7,4,0,10983688,20687799,983057,0⟩,⟨18,4,1,10801304,21460375,16943,0⟩]⟩
theorem interval185_ok : interval185.valid := by decide +kernel
def interval186 : Interval := ⟨7,19014135,20693413,0,0,0,-995594496000000,[⟨7,4,0,5185388,20687799,1000000,0⟩]⟩
theorem interval186_ok : interval186.valid := by decide +kernel
def interval187 : Interval := ⟨8,19922922,20693413,0,0,0,-995594496000000,[⟨7,4,0,5185388,20687799,1000000,0⟩]⟩
theorem interval187_ok : interval187.valid := by decide +kernel
theorem interval_cover (b W : Nat) (hb : b ≤ 8)
    (hlo : (3+2*b)*wY-3 ≤ W) (hhi : W ≤ 20693413) :
    ∃ c : Interval, c.valid ∧ c.b = b ∧ c.lower ≤ W ∧ W ≤ c.upper := by
  simp only [wY] at hlo
  interval_cases b
  · by_cases cut5 : W ≤ 10231280
    · by_cases cut2 : W ≤ 7211862
      · by_cases cut1 : W ≤ 6133446
        · by_cases cut0 : W ≤ 4639584
          · exact ⟨interval0, interval0_ok, rfl, by change 3145722 ≤ W; omega, by change W ≤ 4639584; omega⟩
          · exact ⟨interval1, interval1_ok, rfl, by change 4639585 ≤ W; omega, by change W ≤ 6133446; omega⟩
        · exact ⟨interval2, interval2_ok, rfl, by change 6133447 ≤ W; omega, by change W ≤ 7211862; omega⟩
      · by_cases cut4 : W ≤ 9260779
        · by_cases cut3 : W ≤ 8290277
          · exact ⟨interval3, interval3_ok, rfl, by change 7211863 ≤ W; omega, by change W ≤ 8290277; omega⟩
          · exact ⟨interval4, interval4_ok, rfl, by change 8290278 ≤ W; omega, by change W ≤ 9260779; omega⟩
        · exact ⟨interval5, interval5_ok, rfl, by change 9260780 ≤ W; omega, by change W ≤ 10231280; omega⟩
    · by_cases cut8 : W ≤ 15081002
      · by_cases cut7 : W ≤ 13029274
        · by_cases cut6 : W ≤ 11630277
          · exact ⟨interval6, interval6_ok, rfl, by change 10231281 ≤ W; omega, by change W ≤ 11630277; omega⟩
          · exact ⟨interval7, interval7_ok, rfl, by change 11630278 ≤ W; omega, by change W ≤ 13029274; omega⟩
        · exact ⟨interval8, interval8_ok, rfl, by change 13029275 ≤ W; omega, by change W ≤ 15081002; omega⟩
      · by_cases cut9 : W ≤ 17132729
        · exact ⟨interval9, interval9_ok, rfl, by change 15081003 ≤ W; omega, by change W ≤ 17132729; omega⟩
        · exact ⟨interval10, interval10_ok, rfl, by change 17132730 ≤ W; omega, by change W ≤ 20693413; omega⟩
  · by_cases cut17 : W ≤ 11436334
    · by_cases cut14 : W ≤ 9334271
      · by_cases cut12 : W ≤ 7626235
        · by_cases cut11 : W ≤ 6434553
          · exact ⟨interval11, interval11_ok, rfl, by change 5242872 ≤ W; omega, by change W ≤ 6434553; omega⟩
          · exact ⟨interval12, interval12_ok, rfl, by change 6434554 ≤ W; omega, by change W ≤ 7626235; omega⟩
        · by_cases cut13 : W ≤ 8480253
          · exact ⟨interval13, interval13_ok, rfl, by change 7626236 ≤ W; omega, by change W ≤ 8480253; omega⟩
          · exact ⟨interval14, interval14_ok, rfl, by change 8480254 ≤ W; omega, by change W ≤ 9334271; omega⟩
      · by_cases cut16 : W ≤ 10587868
        · by_cases cut15 : W ≤ 9961070
          · exact ⟨interval15, interval15_ok, rfl, by change 9334272 ≤ W; omega, by change W ≤ 9961070; omega⟩
          · exact ⟨interval16, interval16_ok, rfl, by change 9961071 ≤ W; omega, by change W ≤ 10587868; omega⟩
        · exact ⟨interval17, interval17_ok, rfl, by change 10587869 ≤ W; omega, by change W ≤ 11436334; omega⟩
    · by_cases cut20 : W ≤ 14823698
      · by_cases cut19 : W ≤ 13554249
        · by_cases cut18 : W ≤ 12284800
          · exact ⟨interval18, interval18_ok, rfl, by change 11436335 ≤ W; omega, by change W ≤ 12284800; omega⟩
          · exact ⟨interval19, interval19_ok, rfl, by change 12284801 ≤ W; omega, by change W ≤ 13554249; omega⟩
        · exact ⟨interval20, interval20_ok, rfl, by change 13554250 ≤ W; omega, by change W ≤ 14823698; omega⟩
      · by_cases cut22 : W ≤ 18623641
        · by_cases cut21 : W ≤ 16723670
          · exact ⟨interval21, interval21_ok, rfl, by change 14823699 ≤ W; omega, by change W ≤ 16723670; omega⟩
          · exact ⟨interval22, interval22_ok, rfl, by change 16723671 ≤ W; omega, by change W ≤ 18623641; omega⟩
        · exact ⟨interval23, interval23_ok, rfl, by change 18623642 ≤ W; omega, by change W ≤ 20693413; omega⟩
  · by_cases cut31 : W ≤ 12271442
    · by_cases cut27 : W ≤ 10443966
      · by_cases cut25 : W ≤ 9134238
        · by_cases cut24 : W ≤ 8237130
          · exact ⟨interval24, interval24_ok, rfl, by change 7340022 ≤ W; omega, by change W ≤ 8237130; omega⟩
          · exact ⟨interval25, interval25_ok, rfl, by change 8237131 ≤ W; omega, by change W ≤ 9134238; omega⟩
        · by_cases cut26 : W ≤ 9789102
          · exact ⟨interval26, interval26_ok, rfl, by change 9134239 ≤ W; omega, by change W ≤ 9789102; omega⟩
          · exact ⟨interval27, interval27_ok, rfl, by change 9789103 ≤ W; omega, by change W ≤ 10443966; omega⟩
      · by_cases cut29 : W ≤ 11391790
        · by_cases cut28 : W ≤ 10917878
          · exact ⟨interval28, interval28_ok, rfl, by change 10443967 ≤ W; omega, by change W ≤ 10917878; omega⟩
          · exact ⟨interval29, interval29_ok, rfl, by change 10917879 ≤ W; omega, by change W ≤ 11391790; omega⟩
        · by_cases cut30 : W ≤ 11831616
          · exact ⟨interval30, interval30_ok, rfl, by change 11391791 ≤ W; omega, by change W ≤ 11831616; omega⟩
          · exact ⟨interval31, interval31_ok, rfl, by change 11831617 ≤ W; omega, by change W ≤ 12271442; omega⟩
    · by_cases cut35 : W ≤ 15383745
      · by_cases cut33 : W ≤ 13567718
        · by_cases cut32 : W ≤ 12919580
          · exact ⟨interval32, interval32_ok, rfl, by change 12271443 ≤ W; omega, by change W ≤ 12919580; omega⟩
          · exact ⟨interval33, interval33_ok, rfl, by change 12919581 ≤ W; omega, by change W ≤ 13567718; omega⟩
        · by_cases cut34 : W ≤ 14475732
          · exact ⟨interval34, interval34_ok, rfl, by change 13567719 ≤ W; omega, by change W ≤ 14475732; omega⟩
          · exact ⟨interval35, interval35_ok, rfl, by change 14475733 ≤ W; omega, by change W ≤ 15383745; omega⟩
      · by_cases cut37 : W ≤ 18249273
        · by_cases cut36 : W ≤ 16816509
          · exact ⟨interval36, interval36_ok, rfl, by change 15383746 ≤ W; omega, by change W ≤ 16816509; omega⟩
          · exact ⟨interval37, interval37_ok, rfl, by change 16816510 ≤ W; omega, by change W ≤ 18249273; omega⟩
        · exact ⟨interval38, interval38_ok, rfl, by change 18249274 ≤ W; omega, by change W ≤ 20693413; omega⟩
  · by_cases cut48 : W ≤ 13198913
    · by_cases cut43 : W ≤ 11861217
      · by_cases cut41 : W ≤ 11097957
        · by_cases cut40 : W ≤ 10662181
          · by_cases cut39 : W ≤ 10049676
            · exact ⟨interval39, interval39_ok, rfl, by change 9437172 ≤ W; omega, by change W ≤ 10049676; omega⟩
            · exact ⟨interval40, interval40_ok, rfl, by change 10049677 ≤ W; omega, by change W ≤ 10662181; omega⟩
          · exact ⟨interval41, interval41_ok, rfl, by change 10662182 ≤ W; omega, by change W ≤ 11097957; omega⟩
        · by_cases cut42 : W ≤ 11533732
          · exact ⟨interval42, interval42_ok, rfl, by change 11097958 ≤ W; omega, by change W ≤ 11533732; omega⟩
          · exact ⟨interval43, interval43_ok, rfl, by change 11533733 ≤ W; omega, by change W ≤ 11861217; omega⟩
      · by_cases cut46 : W ≤ 12712925
        · by_cases cut45 : W ≤ 12450813
          · by_cases cut44 : W ≤ 12188701
            · exact ⟨interval44, interval44_ok, rfl, by change 11861218 ≤ W; omega, by change W ≤ 12188701; omega⟩
            · exact ⟨interval45, interval45_ok, rfl, by change 12188702 ≤ W; omega, by change W ≤ 12450813; omega⟩
          · exact ⟨interval46, interval46_ok, rfl, by change 12450814 ≤ W; omega, by change W ≤ 12712925; omega⟩
        · by_cases cut47 : W ≤ 12955919
          · exact ⟨interval47, interval47_ok, rfl, by change 12712926 ≤ W; omega, by change W ≤ 12955919; omega⟩
          · exact ⟨interval48, interval48_ok, rfl, by change 12955920 ≤ W; omega, by change W ≤ 13198913; omega⟩
    · by_cases cut53 : W ≤ 15517984
      · by_cases cut51 : W ≤ 14374876
        · by_cases cut50 : W ≤ 13903445
          · by_cases cut49 : W ≤ 13551179
            · exact ⟨interval49, interval49_ok, rfl, by change 13198914 ≤ W; omega, by change W ≤ 13551179; omega⟩
            · exact ⟨interval50, interval50_ok, rfl, by change 13551180 ≤ W; omega, by change W ≤ 13903445; omega⟩
          · exact ⟨interval51, interval51_ok, rfl, by change 13903446 ≤ W; omega, by change W ≤ 14374876; omega⟩
        · by_cases cut52 : W ≤ 14846307
          · exact ⟨interval52, interval52_ok, rfl, by change 14374877 ≤ W; omega, by change W ≤ 14846307; omega⟩
          · exact ⟨interval53, interval53_ok, rfl, by change 14846308 ≤ W; omega, by change W ≤ 15517984; omega⟩
      · by_cases cut55 : W ≤ 17171665
        · by_cases cut54 : W ≤ 16189660
          · exact ⟨interval54, interval54_ok, rfl, by change 15517985 ≤ W; omega, by change W ≤ 16189660; omega⟩
          · exact ⟨interval55, interval55_ok, rfl, by change 16189661 ≤ W; omega, by change W ≤ 17171665; omega⟩
        · by_cases cut56 : W ≤ 18153669
          · exact ⟨interval56, interval56_ok, rfl, by change 17171666 ≤ W; omega, by change W ≤ 18153669; omega⟩
          · exact ⟨interval57, interval57_ok, rfl, by change 18153670 ≤ W; omega, by change W ≤ 20693413; omega⟩
  · by_cases cut71 : W ≤ 13978839
    · by_cases cut64 : W ≤ 13189331
      · by_cases cut61 : W ≤ 12679897
        · by_cases cut59 : W ≤ 12189141
          · by_cases cut58 : W ≤ 11861731
            · exact ⟨interval58, interval58_ok, rfl, by change 11534322 ≤ W; omega, by change W ≤ 11861731; omega⟩
            · exact ⟨interval59, interval59_ok, rfl, by change 11861732 ≤ W; omega, by change W ≤ 12189141; omega⟩
          · by_cases cut60 : W ≤ 12434519
            · exact ⟨interval60, interval60_ok, rfl, by change 12189142 ≤ W; omega, by change W ≤ 12434519; omega⟩
            · exact ⟨interval61, interval61_ok, rfl, by change 12434520 ≤ W; omega, by change W ≤ 12679897; omega⟩
        · by_cases cut63 : W ≤ 13047604
          · by_cases cut62 : W ≤ 12863751
            · exact ⟨interval62, interval62_ok, rfl, by change 12679898 ≤ W; omega, by change W ≤ 12863751; omega⟩
            · exact ⟨interval63, interval63_ok, rfl, by change 12863752 ≤ W; omega, by change W ≤ 13047604; omega⟩
          · exact ⟨interval64, interval64_ok, rfl, by change 13047605 ≤ W; omega, by change W ≤ 13189331; omega⟩
      · by_cases cut68 : W ≤ 13655929
        · by_cases cut66 : W ≤ 13444223
          · by_cases cut65 : W ≤ 13331057
            · exact ⟨interval65, interval65_ok, rfl, by change 13189332 ≤ W; omega, by change W ≤ 13331057; omega⟩
            · exact ⟨interval66, interval66_ok, rfl, by change 13331058 ≤ W; omega, by change W ≤ 13444223; omega⟩
          · by_cases cut67 : W ≤ 13557388
            · exact ⟨interval67, interval67_ok, rfl, by change 13444224 ≤ W; omega, by change W ≤ 13557388; omega⟩
            · exact ⟨interval68, interval68_ok, rfl, by change 13557389 ≤ W; omega, by change W ≤ 13655929; omega⟩
        · by_cases cut70 : W ≤ 13866655
          · by_cases cut69 : W ≤ 13754470
            · exact ⟨interval69, interval69_ok, rfl, by change 13655930 ≤ W; omega, by change W ≤ 13754470; omega⟩
            · exact ⟨interval70, interval70_ok, rfl, by change 13754471 ≤ W; omega, by change W ≤ 13866655; omega⟩
          · exact ⟨interval71, interval71_ok, rfl, by change 13866656 ≤ W; omega, by change W ≤ 13978839; omega⟩
    · by_cases cut78 : W ≤ 15391784
      · by_cases cut75 : W ≤ 14630069
        · by_cases cut73 : W ≤ 14266129
          · by_cases cut72 : W ≤ 14122484
            · exact ⟨interval72, interval72_ok, rfl, by change 13978840 ≤ W; omega, by change W ≤ 14122484; omega⟩
            · exact ⟨interval73, interval73_ok, rfl, by change 14122485 ≤ W; omega, by change W ≤ 14266129; omega⟩
          · by_cases cut74 : W ≤ 14448099
            · exact ⟨interval74, interval74_ok, rfl, by change 14266130 ≤ W; omega, by change W ≤ 14448099; omega⟩
            · exact ⟨interval75, interval75_ok, rfl, by change 14448100 ≤ W; omega, by change W ≤ 14630069; omega⟩
        · by_cases cut77 : W ≤ 15071332
          · by_cases cut76 : W ≤ 14850701
            · exact ⟨interval76, interval76_ok, rfl, by change 14630070 ≤ W; omega, by change W ≤ 14850701; omega⟩
            · exact ⟨interval77, interval77_ok, rfl, by change 14850702 ≤ W; omega, by change W ≤ 15071332; omega⟩
          · exact ⟨interval78, interval78_ok, rfl, by change 15071333 ≤ W; omega, by change W ≤ 15391784; omega⟩
      · by_cases cut81 : W ≤ 16677897
        · by_cases cut80 : W ≤ 16195066
          · by_cases cut79 : W ≤ 15712235
            · exact ⟨interval79, interval79_ok, rfl, by change 15391785 ≤ W; omega, by change W ≤ 15712235; omega⟩
            · exact ⟨interval80, interval80_ok, rfl, by change 15712236 ≤ W; omega, by change W ≤ 16195066; omega⟩
          · exact ⟨interval81, interval81_ok, rfl, by change 16195067 ≤ W; omega, by change W ≤ 16677897; omega⟩
        · by_cases cut83 : W ≤ 18024482
          · by_cases cut82 : W ≤ 17351190
            · exact ⟨interval82, interval82_ok, rfl, by change 16677898 ≤ W; omega, by change W ≤ 17351190; omega⟩
            · exact ⟨interval83, interval83_ok, rfl, by change 17351191 ≤ W; omega, by change W ≤ 18024482; omega⟩
          · exact ⟨interval84, interval84_ok, rfl, by change 18024483 ≤ W; omega, by change W ≤ 20693413; omega⟩
  · by_cases cut122 : W ≤ 13962054
    · by_cases cut103 : W ≤ 13892221
      · by_cases cut94 : W ≤ 13823713
        · by_cases cut89 : W ≤ 13760754
          · by_cases cut87 : W ≤ 13731235
            · by_cases cut86 : W ≤ 13701716
              · by_cases cut85 : W ≤ 13666594
                · exact ⟨interval85, interval85_ok, rfl, by change 13631472 ≤ W; omega, by change W ≤ 13666594; omega⟩
                · exact ⟨interval86, interval86_ok, rfl, by change 13666595 ≤ W; omega, by change W ≤ 13701716; omega⟩
              · exact ⟨interval87, interval87_ok, rfl, by change 13701717 ≤ W; omega, by change W ≤ 13731235; omega⟩
            · by_cases cut88 : W ≤ 13745995
              · exact ⟨interval88, interval88_ok, rfl, by change 13731236 ≤ W; omega, by change W ≤ 13745995; omega⟩
              · exact ⟨interval89, interval89_ok, rfl, by change 13745996 ≤ W; omega, by change W ≤ 13760754; omega⟩
          · by_cases cut92 : W ≤ 13799498
            · by_cases cut91 : W ≤ 13786583
              · by_cases cut90 : W ≤ 13773669
                · exact ⟨interval90, interval90_ok, rfl, by change 13760755 ≤ W; omega, by change W ≤ 13773669; omega⟩
                · exact ⟨interval91, interval91_ok, rfl, by change 13773670 ≤ W; omega, by change W ≤ 13786583; omega⟩
              · exact ⟨interval92, interval92_ok, rfl, by change 13786584 ≤ W; omega, by change W ≤ 13799498; omega⟩
            · by_cases cut93 : W ≤ 13812412
              · exact ⟨interval93, interval93_ok, rfl, by change 13799499 ≤ W; omega, by change W ≤ 13812412; omega⟩
              · exact ⟨interval94, interval94_ok, rfl, by change 13812413 ≤ W; omega, by change W ≤ 13823713; omega⟩
        · by_cases cut99 : W ≤ 13872445
          · by_cases cut97 : W ≤ 13857613
            · by_cases cut96 : W ≤ 13846313
              · by_cases cut95 : W ≤ 13835013
                · exact ⟨interval95, interval95_ok, rfl, by change 13823714 ≤ W; omega, by change W ≤ 13835013; omega⟩
                · exact ⟨interval96, interval96_ok, rfl, by change 13835014 ≤ W; omega, by change W ≤ 13846313; omega⟩
              · exact ⟨interval97, interval97_ok, rfl, by change 13846314 ≤ W; omega, by change W ≤ 13857613; omega⟩
            · by_cases cut98 : W ≤ 13867501
              · exact ⟨interval98, interval98_ok, rfl, by change 13857614 ≤ W; omega, by change W ≤ 13867501; omega⟩
              · exact ⟨interval99, interval99_ok, rfl, by change 13867502 ≤ W; omega, by change W ≤ 13872445; omega⟩
          · by_cases cut101 : W ≤ 13882333
            · by_cases cut100 : W ≤ 13877389
              · exact ⟨interval100, interval100_ok, rfl, by change 13872446 ≤ W; omega, by change W ≤ 13877389; omega⟩
              · exact ⟨interval101, interval101_ok, rfl, by change 13877390 ≤ W; omega, by change W ≤ 13882333; omega⟩
            · by_cases cut102 : W ≤ 13887277
              · exact ⟨interval102, interval102_ok, rfl, by change 13882334 ≤ W; omega, by change W ≤ 13887277; omega⟩
              · exact ⟨interval103, interval103_ok, rfl, by change 13887278 ≤ W; omega, by change W ≤ 13892221; omega⟩
      · by_cases cut113 : W ≤ 13923120
        · by_cases cut108 : W ≤ 13912305
          · by_cases cut106 : W ≤ 13905816
            · by_cases cut105 : W ≤ 13901490
              · by_cases cut104 : W ≤ 13897164
                · exact ⟨interval104, interval104_ok, rfl, by change 13892222 ≤ W; omega, by change W ≤ 13897164; omega⟩
                · exact ⟨interval105, interval105_ok, rfl, by change 13897165 ≤ W; omega, by change W ≤ 13901490; omega⟩
              · exact ⟨interval106, interval106_ok, rfl, by change 13901491 ≤ W; omega, by change W ≤ 13905816; omega⟩
            · by_cases cut107 : W ≤ 13910142
              · exact ⟨interval107, interval107_ok, rfl, by change 13905817 ≤ W; omega, by change W ≤ 13910142; omega⟩
              · exact ⟨interval108, interval108_ok, rfl, by change 13910143 ≤ W; omega, by change W ≤ 13912305; omega⟩
          · by_cases cut111 : W ≤ 13918794
            · by_cases cut110 : W ≤ 13916631
              · by_cases cut109 : W ≤ 13914468
                · exact ⟨interval109, interval109_ok, rfl, by change 13912306 ≤ W; omega, by change W ≤ 13914468; omega⟩
                · exact ⟨interval110, interval110_ok, rfl, by change 13914469 ≤ W; omega, by change W ≤ 13916631; omega⟩
              · exact ⟨interval111, interval111_ok, rfl, by change 13916632 ≤ W; omega, by change W ≤ 13918794; omega⟩
            · by_cases cut112 : W ≤ 13920957
              · exact ⟨interval112, interval112_ok, rfl, by change 13918795 ≤ W; omega, by change W ≤ 13920957; omega⟩
              · exact ⟨interval113, interval113_ok, rfl, by change 13920958 ≤ W; omega, by change W ≤ 13923120; omega⟩
        · by_cases cut118 : W ≤ 13930690
          · by_cases cut116 : W ≤ 13928528
            · by_cases cut115 : W ≤ 13927446
              · by_cases cut114 : W ≤ 13925283
                · exact ⟨interval114, interval114_ok, rfl, by change 13923121 ≤ W; omega, by change W ≤ 13925283; omega⟩
                · exact ⟨interval115, interval115_ok, rfl, by change 13925284 ≤ W; omega, by change W ≤ 13927446; omega⟩
              · exact ⟨interval116, interval116_ok, rfl, by change 13927447 ≤ W; omega, by change W ≤ 13928528; omega⟩
            · by_cases cut117 : W ≤ 13929609
              · exact ⟨interval117, interval117_ok, rfl, by change 13928529 ≤ W; omega, by change W ≤ 13929609; omega⟩
              · exact ⟨interval118, interval118_ok, rfl, by change 13929610 ≤ W; omega, by change W ≤ 13930690; omega⟩
          · by_cases cut120 : W ≤ 13939342
            · by_cases cut119 : W ≤ 13931771
              · exact ⟨interval119, interval119_ok, rfl, by change 13930691 ≤ W; omega, by change W ≤ 13931771; omega⟩
              · exact ⟨interval120, interval120_ok, rfl, by change 13931772 ≤ W; omega, by change W ≤ 13939342; omega⟩
            · by_cases cut121 : W ≤ 13946913
              · exact ⟨interval121, interval121_ok, rfl, by change 13939343 ≤ W; omega, by change W ≤ 13946913; omega⟩
              · exact ⟨interval122, interval122_ok, rfl, by change 13946914 ≤ W; omega, by change W ≤ 13962054; omega⟩
    · by_cases cut141 : W ≤ 14944937
      · by_cases cut132 : W ≤ 14295158
        · by_cases cut127 : W ≤ 14083183
          · by_cases cut125 : W ≤ 14022618
            · by_cases cut124 : W ≤ 13992336
              · by_cases cut123 : W ≤ 13977195
                · exact ⟨interval123, interval123_ok, rfl, by change 13962055 ≤ W; omega, by change W ≤ 13977195; omega⟩
                · exact ⟨interval124, interval124_ok, rfl, by change 13977196 ≤ W; omega, by change W ≤ 13992336; omega⟩
              · exact ⟨interval125, interval125_ok, rfl, by change 13992337 ≤ W; omega, by change W ≤ 14022618; omega⟩
            · by_cases cut126 : W ≤ 14052900
              · exact ⟨interval126, interval126_ok, rfl, by change 14022619 ≤ W; omega, by change W ≤ 14052900; omega⟩
              · exact ⟨interval127, interval127_ok, rfl, by change 14052901 ≤ W; omega, by change W ≤ 14083183; omega⟩
          · by_cases cut130 : W ≤ 14174029
            · by_cases cut129 : W ≤ 14143747
              · by_cases cut128 : W ≤ 14113465
                · exact ⟨interval128, interval128_ok, rfl, by change 14083184 ≤ W; omega, by change W ≤ 14113465; omega⟩
                · exact ⟨interval129, interval129_ok, rfl, by change 14113466 ≤ W; omega, by change W ≤ 14143747; omega⟩
              · exact ⟨interval130, interval130_ok, rfl, by change 14143748 ≤ W; omega, by change W ≤ 14174029; omega⟩
            · by_cases cut131 : W ≤ 14234594
              · exact ⟨interval131, interval131_ok, rfl, by change 14174030 ≤ W; omega, by change W ≤ 14234594; omega⟩
              · exact ⟨interval132, interval132_ok, rfl, by change 14234595 ≤ W; omega, by change W ≤ 14295158; omega⟩
        · by_cases cut137 : W ≤ 14658545
          · by_cases cut135 : W ≤ 14476852
            · by_cases cut134 : W ≤ 14416287
              · by_cases cut133 : W ≤ 14355723
                · exact ⟨interval133, interval133_ok, rfl, by change 14295159 ≤ W; omega, by change W ≤ 14355723; omega⟩
                · exact ⟨interval134, interval134_ok, rfl, by change 14355724 ≤ W; omega, by change W ≤ 14416287; omega⟩
              · exact ⟨interval135, interval135_ok, rfl, by change 14416288 ≤ W; omega, by change W ≤ 14476852; omega⟩
            · by_cases cut136 : W ≤ 14537416
              · exact ⟨interval136, interval136_ok, rfl, by change 14476853 ≤ W; omega, by change W ≤ 14537416; omega⟩
              · exact ⟨interval137, interval137_ok, rfl, by change 14537417 ≤ W; omega, by change W ≤ 14658545; omega⟩
          · by_cases cut139 : W ≤ 14900802
            · by_cases cut138 : W ≤ 14779674
              · exact ⟨interval138, interval138_ok, rfl, by change 14658546 ≤ W; omega, by change W ≤ 14779674; omega⟩
              · exact ⟨interval139, interval139_ok, rfl, by change 14779675 ≤ W; omega, by change W ≤ 14900802; omega⟩
            · by_cases cut140 : W ≤ 14922870
              · exact ⟨interval140, interval140_ok, rfl, by change 14900803 ≤ W; omega, by change W ≤ 14922870; omega⟩
              · exact ⟨interval141, interval141_ok, rfl, by change 14922871 ≤ W; omega, by change W ≤ 14944937; omega⟩
      · by_cases cut150 : W ≤ 15858763
        · by_cases cut146 : W ≤ 15300738
          · by_cases cut144 : W ≤ 15116034
            · by_cases cut143 : W ≤ 15052553
              · by_cases cut142 : W ≤ 14989071
                · exact ⟨interval142, interval142_ok, rfl, by change 14944938 ≤ W; omega, by change W ≤ 14989071; omega⟩
                · exact ⟨interval143, interval143_ok, rfl, by change 14989072 ≤ W; omega, by change W ≤ 15052553; omega⟩
              · exact ⟨interval144, interval144_ok, rfl, by change 15052554 ≤ W; omega, by change W ≤ 15116034; omega⟩
            · by_cases cut145 : W ≤ 15208386
              · exact ⟨interval145, interval145_ok, rfl, by change 15116035 ≤ W; omega, by change W ≤ 15208386; omega⟩
              · exact ⟨interval146, interval146_ok, rfl, by change 15208387 ≤ W; omega, by change W ≤ 15300738; omega⟩
          · by_cases cut148 : W ≤ 15556655
            · by_cases cut147 : W ≤ 15428697
              · exact ⟨interval147, interval147_ok, rfl, by change 15300739 ≤ W; omega, by change W ≤ 15428697; omega⟩
              · exact ⟨interval148, interval148_ok, rfl, by change 15428698 ≤ W; omega, by change W ≤ 15556655; omega⟩
            · by_cases cut149 : W ≤ 15707709
              · exact ⟨interval149, interval149_ok, rfl, by change 15556656 ≤ W; omega, by change W ≤ 15707709; omega⟩
              · exact ⟨interval150, interval150_ok, rfl, by change 15707710 ≤ W; omega, by change W ≤ 15858763; omega⟩
        · by_cases cut155 : W ≤ 17267518
          · by_cases cut153 : W ≤ 16579440
            · by_cases cut152 : W ≤ 16271153
              · by_cases cut151 : W ≤ 16064958
                · exact ⟨interval151, interval151_ok, rfl, by change 15858764 ≤ W; omega, by change W ≤ 16064958; omega⟩
                · exact ⟨interval152, interval152_ok, rfl, by change 16064959 ≤ W; omega, by change W ≤ 16271153; omega⟩
              · exact ⟨interval153, interval153_ok, rfl, by change 16271154 ≤ W; omega, by change W ≤ 16579440; omega⟩
            · by_cases cut154 : W ≤ 16887726
              · exact ⟨interval154, interval154_ok, rfl, by change 16579441 ≤ W; omega, by change W ≤ 16887726; omega⟩
              · exact ⟨interval155, interval155_ok, rfl, by change 16887727 ≤ W; omega, by change W ≤ 17267518; omega⟩
          · by_cases cut157 : W ≤ 18712259
            · by_cases cut156 : W ≤ 17647309
              · exact ⟨interval156, interval156_ok, rfl, by change 17267519 ≤ W; omega, by change W ≤ 17647309; omega⟩
              · exact ⟨interval157, interval157_ok, rfl, by change 17647310 ≤ W; omega, by change W ≤ 18712259; omega⟩
            · by_cases cut158 : W ≤ 19777208
              · exact ⟨interval158, interval158_ok, rfl, by change 18712260 ≤ W; omega, by change W ≤ 19777208; omega⟩
              · exact ⟨interval159, interval159_ok, rfl, by change 19777209 ≤ W; omega, by change W ≤ 20693413; omega⟩
  · by_cases cut171 : W ≤ 16481219
    · by_cases cut165 : W ≤ 16071684
      · by_cases cut162 : W ≤ 15891531
        · by_cases cut161 : W ≤ 15834387
          · by_cases cut160 : W ≤ 15781504
            · exact ⟨interval160, interval160_ok, rfl, by change 15728622 ≤ W; omega, by change W ≤ 15781504; omega⟩
            · exact ⟨interval161, interval161_ok, rfl, by change 15781505 ≤ W; omega, by change W ≤ 15834387; omega⟩
          · exact ⟨interval162, interval162_ok, rfl, by change 15834388 ≤ W; omega, by change W ≤ 15891531; omega⟩
        · by_cases cut164 : W ≤ 16010180
          · by_cases cut163 : W ≤ 15948675
            · exact ⟨interval163, interval163_ok, rfl, by change 15891532 ≤ W; omega, by change W ≤ 15948675; omega⟩
            · exact ⟨interval164, interval164_ok, rfl, by change 15948676 ≤ W; omega, by change W ≤ 16010180; omega⟩
          · exact ⟨interval165, interval165_ok, rfl, by change 16010181 ≤ W; omega, by change W ≤ 16071684; omega⟩
      · by_cases cut168 : W ≤ 16276419
        · by_cases cut167 : W ≤ 16207058
          · by_cases cut166 : W ≤ 16139371
            · exact ⟨interval166, interval166_ok, rfl, by change 16071685 ≤ W; omega, by change W ≤ 16139371; omega⟩
            · exact ⟨interval167, interval167_ok, rfl, by change 16139372 ≤ W; omega, by change W ≤ 16207058; omega⟩
          · exact ⟨interval168, interval168_ok, rfl, by change 16207059 ≤ W; omega, by change W ≤ 16276419; omega⟩
        · by_cases cut170 : W ≤ 16413500
          · by_cases cut169 : W ≤ 16345780
            · exact ⟨interval169, interval169_ok, rfl, by change 16276420 ≤ W; omega, by change W ≤ 16345780; omega⟩
            · exact ⟨interval170, interval170_ok, rfl, by change 16345781 ≤ W; omega, by change W ≤ 16413500; omega⟩
          · exact ⟨interval171, interval171_ok, rfl, by change 16413501 ≤ W; omega, by change W ≤ 16481219; omega⟩
    · by_cases cut177 : W ≤ 16959070
      · by_cases cut174 : W ≤ 16677062
        · by_cases cut173 : W ≤ 16628108
          · by_cases cut172 : W ≤ 16554664
            · exact ⟨interval172, interval172_ok, rfl, by change 16481220 ≤ W; omega, by change W ≤ 16554664; omega⟩
            · exact ⟨interval173, interval173_ok, rfl, by change 16554665 ≤ W; omega, by change W ≤ 16628108; omega⟩
          · exact ⟨interval174, interval174_ok, rfl, by change 16628109 ≤ W; omega, by change W ≤ 16677062; omega⟩
        · by_cases cut176 : W ≤ 16823924
          · by_cases cut175 : W ≤ 16726016
            · exact ⟨interval175, interval175_ok, rfl, by change 16677063 ≤ W; omega, by change W ≤ 16726016; omega⟩
            · exact ⟨interval176, interval176_ok, rfl, by change 16726017 ≤ W; omega, by change W ≤ 16823924; omega⟩
          · exact ⟨interval177, interval177_ok, rfl, by change 16823925 ≤ W; omega, by change W ≤ 16959070; omega⟩
      · by_cases cut180 : W ≤ 17647855
        · by_cases cut179 : W ≤ 17371036
          · by_cases cut178 : W ≤ 17094216
            · exact ⟨interval178, interval178_ok, rfl, by change 16959071 ≤ W; omega, by change W ≤ 17094216; omega⟩
            · exact ⟨interval179, interval179_ok, rfl, by change 17094217 ≤ W; omega, by change W ≤ 17371036; omega⟩
          · exact ⟨interval180, interval180_ok, rfl, by change 17371037 ≤ W; omega, by change W ≤ 17647855; omega⟩
        · by_cases cut182 : W ≤ 19161701
          · by_cases cut181 : W ≤ 18404778
            · exact ⟨interval181, interval181_ok, rfl, by change 17647856 ≤ W; omega, by change W ≤ 18404778; omega⟩
            · exact ⟨interval182, interval182_ok, rfl, by change 18404779 ≤ W; omega, by change W ≤ 19161701; omega⟩
          · exact ⟨interval183, interval183_ok, rfl, by change 19161702 ≤ W; omega, by change W ≤ 20693413; omega⟩
  · by_cases cut185 : W ≤ 19014134
    · by_cases cut184 : W ≤ 18419953
      · exact ⟨interval184, interval184_ok, rfl, by change 17825772 ≤ W; omega, by change W ≤ 18419953; omega⟩
      · exact ⟨interval185, interval185_ok, rfl, by change 18419954 ≤ W; omega, by change W ≤ 19014134; omega⟩
    · exact ⟨interval186, interval186_ok, rfl, by change 19014135 ≤ W; omega, by change W ≤ 20693413; omega⟩
  · exact ⟨interval187, interval187_ok, rfl, by change 19922922 ≤ W; omega, by change W ≤ 20693413; omega⟩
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
private theorem fee60 (t:Ticket) (k H:ℕ) (ht:H≤t.height) (hh:H≤134):
 localSize (t.mu k) t.s 1 t.height-localSize (t.mu k-k) (t.s-3) 1 (t.height-H) ≤
 (t.orderCost k:ℤ)+(rankKerD t.m t.s:ℤ)*((134+t.s+2*t.m+1:ℕ):ℤ):=by
 let μ:=t.mu k
 let a:=rankKerD (μ-k) (t.s-3)
 have μmax:μ≤t.m:=Nat.sub_le _ _
 have rle:a≤rankKerD μ t.s:=
  (rankKerD_mono_left _ (Nat.sub_le _ _)).trans (rankKerD_mono_right _ (Nat.sub_le _ _))
 have le:rankKerD μ t.s≤rankKerD t.m t.s:=rankKerD_mono_left _ μmax
 have pow:localMoment (μ-k) (t.s-3)+a*H≤rankKerD t.m t.s*(134+t.s+2*t.m):=by
  have h₁:t.s-3+2*(μ-k)+H≤134+t.s+2*t.m:=by omega
  have h₂:=Nat.mul_le_mul (rle.trans le) h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right (local_cost _ _) _).trans h₂
 have q:(t.orderCost k:ℤ)=(t.height:ℤ)*((rankKerD μ t.s:ℤ)-a):=by
  rw[Ticket.orderCost,←fmR_eq,←fmR_eq,Nat.cast_mul,Nat.cast_sub rle]
 have lc:(localMoment (μ-k) (t.s-3):ℤ)+a*H≤
  (rankKerD t.m t.s:ℤ)*((134+t.s+2*t.m:ℕ):ℤ):=by exact_mod_cast pow
 have nn:(0:ℤ)≤localMoment μ t.s:=Int.natCast_nonneg _
 have na:(0:ℤ)≤a:=by positivity
 have rat:(rankKerD μ t.s:ℤ)≤rankKerD t.m t.s:=by exact_mod_cast le
 change localSize μ t.s 1 t.height-localSize (μ-k) (t.s-3) 1 (t.height-H)≤_
 unfold localSize
 rw[q,Nat.cast_sub ht,Nat.cast_add (134+t.s+2*t.m) 1]
 simp only[Nat.cast_one,one_mul]
 dsimp only[a] at lc na ⊢
 nlinarith only[lc,nn,na,rat]
private theorem budget60 {ι:Type*} [Fintype ι] (t:Ticket) {lower W H:ℕ} (k:ι→ℕ)
 (hlo:lower≤W) (hN:Fintype.card ι=N) (ht:H≤t.height) (hh:H≤134)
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
 rw[←fmE_eq,←fmE_eq,←fmR_eq,Nat.cast_sum] at h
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
  (hW:wdeg wY F=W) (hZ:wYZ 1 F≤131)
  (k:Idx→ℕ)
  (hk: ∀ i:Idx,let L:= ∑ e,locC (f e) *
    kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ 1 i) e.1
   twOrdGE L (k i)∧∃ p q,p+q=k i∧twCoeff L p q≠0)
  (c:Interval) (t:Ticket) (ht:t.valid c.upper=true)
  (paid64:t.credit=0 ∨ (t.credit≠0 ∧ c.b=5 ∧ t.tilt=1 ∧ 9≤t.m ∧ t.credit≤∑ i,rebate64 (k i)))
 (hlo:c.lower≤W) (hhi:W≤c.upper) (hWmin:3*(wY-1)≤W)
  (hs:(↑(∑ i,t.orderCost (k i)):ℤ)<t.base c.lower)
:
 ∃ R:Tri,R≠0∧R.natDegree≤t.degree c.upper∧
  (∀ j a,((R.coeff j).coeff a).natDegree≤t.resultantHeight) ∧
  ∀(z:Fld) (P:Fld[X]) (S:Finset Idx),P.natDegree≤wY→A≤S.card →
   (∀ i∈S,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
   evalContact (evalZContact F z) P=0 → triEval (F.coeff 3) z P≠0 → ((evalZContact F z).coeff 3).natDegree=2*c.b → triEval R z P=0:=by
 classical
 unfold Ticket.valid at ht
 obtain ⟨_,hdeg,cap,load,_⟩:=of_decide_eq_true ht
 let H:=mixed 1 F
 let μ (i:Idx):=t.mu (k i)
 let axis:=BinaryIRSProfile.domain
 let y:=linePow u₀ u₁ 1
 have seed:H≤134:=by have h:=at_most_input 1 F;dsimp[H];omega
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
  exact degZ_resultant_le F G 3 t.s 134 t.height
   (fun j a b=> (natDegree_Z_le_of_wYZ hZ j a b).trans (by decide)) rightCap
 refine ⟨R,proper,degree,hRZ,?_⟩
 intro z P S deg many hit van nonzero degree3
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
 have gap:(∑ i∈S,cubicMultiplicity (k i))≤W-3*(wY-1):=by
  refine sum_biMultGE_eval_le axis S wY _ (fz.coeff 3) P _ deg (wdegBi_coeff_le wFz 3) lead ?_
  intro i hi
  have hfit:(y i).eval z=P.eval (axis i):=by
   simpa only [y,axis,eval_linePow,pow_one] using (hit i hi).symm
  rw[←hfit]
  exact orders i
 have hbudget:t.weight<∑ i∈S,2*μ i:=by
  have wages : t.m*A + t.credit ≤ (∑ i∈S,μ i) + t.tilt*(c.upper-3*(wY-1)) := by
   have aa:=Nat.mul_le_mul_left t.m many
   rcases paid64 with zero|⟨positive64,hb,tilt,big,cred⟩
   ·have pt (i:Idx):t.m≤μ i+t.tilt*cubicMultiplicity (k i):=by
     have mo:cubicMultiplicity (min (k i) t.m)≤cubicMultiplicity (k i):=
      max_le_max (min_le_left _ _) (by omega)
     have:=Nat.mul_le_mul_left t.tilt mo
     unfold μ Ticket.mu
     omega
    have pts:=Finset.sum_le_sum (s:=S) (fun i _=>pt i)
    simp only[Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum] at pts
    simp only[Nat.cast_id] at pts
    rw[Nat.mul_comm S.card] at pts
    have bb:=Nat.mul_le_mul_left t.tilt (gap.trans (Nat.sub_le_sub_right hhi (3*(wY-1))))
    rw[zero,Nat.add_zero]
    exact aa.trans (pts.trans (Nat.add_le_add le_rfl bb))
   ·let bill (i:Idx):=if i∈S then cubicMultiplicity (k i) else leadingMultiplicity 5 (k i)
    have full:(∑ i,bill i)≤W-3*(wY-1):=by
     refine sum_biMultGE_eval_le axis Finset.univ wY _ (fz.coeff 3) P bill deg (wdegBi_coeff_le wFz 3) lead ?_
     intro i _
     unfold bill
     by_cases hi:i∈S
     ·rw[if_pos hi,← show (y i).eval z=P.eval (axis i) from by
       simpa only [y,axis,eval_linePow,pow_one] using (hit i hi).symm]
      exact orders i
     ·rw[if_neg hi]
      have hrep:fz=∑ e,cC ((f e).eval z)*kerDBasisPoly e.1:=by
       change evalZContact F z=_
       rw[hF,evalZContact_sum_kerD]
      exact cubicMiss54 (by decide) (axis i) ((y i).eval z) (P.eval (axis i))
        (fun e=>(f e).eval z) (twOrdGE_evalZLocal_sum (axis i) (y i) f z (hk i).1)
        (congrArg (fun G:ContactPoly Fld=>G.coeff 3) hrep) (by rw[degree3,hb])
    have pt (i:Idx) : (if i∈S then t.m else 0)+rebate64 (k i) ≤
        (if i∈S then μ i else 0)+bill i := by
     unfold bill μ Ticket.mu
     by_cases hi:i∈S
     ·rw[if_pos hi,if_pos hi,if_pos hi,tilt,one_mul]
      have nz: t.credit ≠ 0 := by
       by_contra zc
       exact positive64 zc
      rw[if_neg nz]
      unfold cubicMultiplicity rebate64
      omega
     ·rw[if_neg hi,if_neg hi,if_neg hi]
      unfold rebate64 leadingMultiplicity
      split_ifs <;> omega
    have pts:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pt i)
    simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
     Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at pts
    rw[Nat.mul_comm S.card] at pts
    rw[tilt,one_mul]
    have bh:=full.trans (Nat.sub_le_sub_right hhi (3*(wY-1)))
    exact (Nat.add_le_add aa cred).trans (pts.trans (Nat.add_le_add le_rfl bh))
  rw[←Finset.mul_sum]
  rw[Nat.mul_assoc,Nat.mul_assoc] at load
  clear * - wages load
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
  (hdeg:F.natDegree=3) (hW:wdeg wY F≤20693413) (hZ:wYZ 1 F≤131)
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
 have hheight: ∀ j i,((f3.coeff j).coeff i).natDegree≤131:=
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
  refine (card_le_of_biPoly_pow u₀ u₁ 1 le_rfl f3 16 131 hf3 hdeg3 hheight S_f3 P Az
   (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).1) (fun z hz=> (Finset.mem_filter.mp hz).2)
   (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.1)
   (fun z hz i hi=> by simpa only [pow_one] using liftMatch z (Finset.mem_filter.mp hz).1 i hi)
   (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.2)).trans ?_
  unfold arklibBoundPowQ;norm_num[N,wY,A]
 have hsd3:S_d3.card≤131:=card_evalZBiPoly_good_deg_le f3 hf3 hheight S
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
   obtain ⟨c,hc,hcb,hcl,hcu⟩:=interval_cover b W hb8 hlo hW
   obtain ⟨t,ht,hs⟩:=exists_ticket c hc k (Az z₀) BinaryIRSProfile.card_index (hP z₀ hzS).2.1
    (by rw[hcb];exact hm.trans (Nat.sub_le_sub_right hcu _)) (by
     rw[hcb]
     exact hlead.trans (hdlc.trans (Nat.sub_le_sub_right (Nat.sub_le_sub_right hcu _) _)))
   have hWmin:3*(wY-1)≤W:=by norm_num[wY] at hlo ⊢;omega
   obtain ⟨t,ht',hs,hpaid⟩:=select64 k c hc BinaryIRSProfile.card_index t ht hs
   obtain ⟨R,ne,deg,high,van⟩:=cubicRecovery60 u₀ u₁ f F hF hirr hdeg rfl hZ k hk c t ht'
    (by by_cases z:t.credit=0;exact Or.inl z;exact Or.inr ⟨z,hpaid.resolve_left z⟩) hcl hcu hWmin hs
   unfold Ticket.valid at ht'
   have cap:=(of_decide_eq_true ht').2.2.2.2
   exact (card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R (t.degree c.upper) t.resultantHeight ne deg high
    clean P Az (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).1)
    (fun z hz=> by
     obtain ⟨hzS,hne,_,hzdeg⟩:=Finset.mem_filter.mp hz
     refine van z (P z) (Az z) (hP z hzS).1 (hP z hzS).2.1 (liftMatch z hzS) (hvan z hzS) hne ?_
     rw[hcb,←hdb]; simpa [f3,evalZBiPoly,evalZContact] using hzdeg)
    (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.1)
    (fun z hz i hi=>by simpa only [pow_one] using liftMatch z (Finset.mem_filter.mp hz).1 i hi)
    (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.2)).trans cap
  ·simp[Finset.not_nonempty_iff_eq_empty.mp hnon,quotCap]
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
