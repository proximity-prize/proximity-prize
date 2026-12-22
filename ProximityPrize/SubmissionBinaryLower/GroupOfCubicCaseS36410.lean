import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.GroupOfCubicMiss45
import ProximityPrize.SubmissionBinaryLower.TotalDegreeColumns6407


set_option Elab.async false
section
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
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => BiPoly (Polynomial Fld)
abbrev A:ℕ:=1478101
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
abbrev quotCap:ℕ:=4_999_900_000_000_000
structure Ticket where
 m:ℕ
 s:ℕ
 tilt:ℕ
 height:ℕ
 weight:ℕ
 multiplier:ℕ
def Ticket.mu (t:Ticket) (k:ℕ):ℕ:=t.m-t.tilt*cubicMultiplicity (min k t.m)
def Ticket.degree (t:Ticket) (upper:ℕ):ℕ:=
 (3*t.weight+t.s*(upper-3*(wY-1)))/wY
def Ticket.resultantHeight (t:Ticket):ℕ:=3*t.height+t.s*458
def Ticket.orderCost (t:Ticket) (k:ℕ):ℕ:=
 t.height*(fmR (t.mu k) t.s-fmR (t.mu k-k) (t.s-3))
def Ticket.base (t:Ticket) (lower:ℕ):ℤ:=
 (fmE wY t.weight t.s:ℤ)*(t.height+1-(t.weight/(wY-1):ℕ)) -
 (fmE wY (t.weight-lower) (t.s-3):ℤ)*(t.height+1) -
 N*fmR t.m t.s*((458+t.s+2*t.m+1:ℕ):ℤ)
def Ticket.valid (upper:ℕ) (t:Ticket):Bool:=
 decide (0<t.m∧3≤t.s∧458+t.s+2*t.m+t.weight/(wY-1)≤t.height∧
  t.weight+2*t.tilt*(upper-3*(wY-1))<2*t.m*A ∧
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
  (c.lead:ℤ)*(c.upper-3*(wY-1)-2*c.b*wY:ℕ)-c.base<N*c.floor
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
 linarith [hc.2.2]
def interval0:Interval:=⟨4,11534322,12189141,0,0,6000000000001,-308000008613019,[⟨10,3,0,1486010,29562019,672943⟩]⟩
theorem interval0_ok:interval0.valid:=by decide +kernel
def interval1:Interval:=⟨4,12189142,12679897,0,0,6000000000000141,-307999999929357736,[⟨10,3,0,1472558,29562019,679090399⟩]⟩
theorem interval1_ok:interval1.valid:=by decide +kernel
def interval2:Interval:=⟨4,12679898,13047604,0,0,6000000000000,-308000006150004,[⟨10,3,0,1459347,29562019,685238⟩]⟩
theorem interval2_ok:interval2.valid:=by decide +kernel
def interval3:Interval:=⟨4,13047605,13331057,6000000000007241,1000000000001208,3999999999998292,-309000000210803856,[⟨10,3,0,1446371,29562019,691385544⟩]⟩
theorem interval3_ok:interval3.valid:=by decide +kernel
def interval4:Interval:=⟨4,13331058,13557388,6000000000000430,1000000000000062,3999999999999885,-309000000018054230,[⟨10,3,0,1433623,29562019,697533452⟩]⟩
theorem interval4_ok:interval4.valid:=by decide +kernel
def interval5:Interval:=⟨4,13557389,13754470,7407407407410,1234567901235,3703703703703,-309876486122235,[⟨9,3,0,1542369,26605817,800436⟩]⟩
theorem interval5_ok:interval5.valid:=by decide +kernel
def interval6:Interval:=⟨4,13754471,13978839,20312499999966448,3124999999997876,0,-314062500137884932,[⟨8,3,0,1668960,23649615,936211773⟩]⟩
theorem interval6_ok:interval6.valid:=by decide +kernel
def interval7:Interval:=⟨4,13978840,14266129,19999999999998156,3076923076922548,0,-313846153756750960,[⟨7,3,0,1798086,20693413,427805327⟩,⟨9,3,0,1527882,26605817,503462158⟩]⟩
theorem interval7_ok:interval7.valid:=by decide +kernel
def interval8:Interval:=⟨4,14266130,14630069,19999999999999392,3076923076922900,0,-313846153956663600,[⟨7,3,0,1778430,20693413,432533622⟩,⟨9,3,0,1513665,26605817,508190894⟩]⟩
theorem interval8_ok:interval8.valid:=by decide +kernel
def interval9:Interval:=⟨4,14630070,15071332,20312500000012100,3125000000000786,0,-314062500085758777,[⟨8,3,0,1619127,23649615,965026215⟩]⟩
theorem interval9_ok:interval9.valid:=by decide +kernel
def interval10:Interval:=⟨4,15071333,15712235,17187499999999840,2343749999999972,0,-316406250092989659,[⟨8,3,0,1587525,23649615,984236469⟩]⟩
theorem interval10_ok:interval10.valid:=by decide +kernel
def interval11:Interval:=⟨4,15712236,16677897,24778761061947,3539823008850,0,-342477864029399,[⟨7,4,0,1485857,20693413,595586⟩,⟨8,3,0,1542369,23649615,573764⟩]⟩
theorem interval11_ok:interval11.valid:=by decide +kernel
def interval12:Interval:=⟨4,16677898,18024482,14285714285714180,2040816326530590,0,-316326530629872828,[⟨7,3,0,1619127,20693413,1260442403⟩]⟩
theorem interval12_ok:interval12.valid:=by decide +kernel
def interval13:Interval:=⟨4,18024483,20693413,16326530612,2040816327,0,-385644717489,[⟨7,4,0,1296347,20693413,1574⟩]⟩
theorem interval13_ok:interval13.valid:=by decide +kernel
def interval14:Interval:=⟨5,13631472,13701716,3,0,5000000000000,-313999796546529,[⟨10,3,0,1433623,29562019,697533⟩]⟩
theorem interval14_ok:interval14.valid:=by decide +kernel
def interval15:Interval:=⟨5,13701717,13760754,0,0,4938271604938,-314814756585420,[⟨9,3,0,1542369,26605817,800436⟩]⟩
theorem interval15_ok:interval15.valid:=by decide +kernel
def interval16:Interval:=⟨5,13760755,13812412,0,0,4938271604938,-314814756585420,[⟨9,3,0,1542369,26605817,800436⟩]⟩
theorem interval16_ok:interval16.valid:=by decide +kernel
def interval17:Interval:=⟨5,13812413,13857613,0,0,4938271604938,-314814756585420,[⟨9,3,0,1542369,26605817,800436⟩]⟩
theorem interval17_ok:interval17.valid:=by decide +kernel
def interval18:Interval:=⟨5,13857614,13897164,0,0,4938271604938,-314814756585420,[⟨9,3,0,1542369,26605817,800436⟩]⟩
theorem interval18_ok:interval18.valid:=by decide +kernel
def interval19:Interval:=⟨5,13897165,13931771,0,0,4938271604938,-314814756585420,[⟨9,3,0,1542369,26605817,800436⟩]⟩
theorem interval19_ok:interval19.valid:=by decide +kernel
def interval20:Interval:=⟨5,13931772,13961622,0,0,4938271604938114,-314814814800148260,[⟨9,3,0,1527882,26605817,808025686⟩]⟩
theorem interval20_ok:interval20.valid:=by decide +kernel
def interval21:Interval:=⟨5,13961623,13987741,0,0,4938271604938197,-314814814800148260,[⟨9,3,0,1527882,26605817,808025686⟩]⟩
theorem interval21_ok:interval21.valid:=by decide +kernel
def interval22:Interval:=⟨5,13987742,14010596,0,0,4938271604938126,-314814814800148260,[⟨9,3,0,1527882,26605817,808025686⟩]⟩
theorem interval22_ok:interval22.valid:=by decide +kernel
def interval23:Interval:=⟨5,14010597,14030593,0,0,4938271604938,-314814939056450,[⟨9,3,0,1527882,26605817,808026⟩]⟩
theorem interval23_ok:interval23.valid:=by decide +kernel
def interval24:Interval:=⟨5,14030594,14047132,0,0,4938271604938139,-314814814800148260,[⟨9,3,0,1527882,26605817,808025686⟩]⟩
theorem interval24_ok:interval24.valid:=by decide +kernel
def interval25:Interval:=⟨5,14047133,14059535,0,0,4938271604938,-314814939056450,[⟨9,3,0,1527882,26605817,808026⟩]⟩
theorem interval25_ok:interval25.valid:=by decide +kernel
def interval26:Interval:=⟨5,14059536,14068838,0,0,4938271604938,-314814939056450,[⟨9,3,0,1527882,26605817,808026⟩]⟩
theorem interval26_ok:interval26.valid:=by decide +kernel
def interval27:Interval:=⟨5,14068839,14076515,0,0,0,-292459166420039913,[⟨9,3,0,1527882,26605817,709350591⟩,⟨20,3,1,1191983,37262453,25612521⟩]⟩
theorem interval27_ok:interval27.valid:=by decide +kernel
def interval28:Interval:=⟨5,14076516,14084368,0,0,0,-292459166420039913,[⟨9,3,0,1527882,26605817,709350591⟩,⟨20,3,1,1191983,37246747,25612521⟩]⟩
theorem interval28_ok:interval28.valid:=by decide +kernel
def interval29:Interval:=⟨5,14084369,14092399,0,0,0,-292459166420039913,[⟨9,3,0,1527882,26605817,709350591⟩,⟨20,3,1,1191983,37230685,25612521⟩]⟩
theorem interval29_ok:interval29.valid:=by decide +kernel
def interval30:Interval:=⟨5,14092400,14100614,0,0,0,-292459166420039913,[⟨9,3,0,1527882,26605817,709350591⟩,⟨20,3,1,1191983,37214255,25612521⟩]⟩
theorem interval30_ok:interval30.valid:=by decide +kernel
def interval31:Interval:=⟨5,14100615,14109015,0,0,0,-292459166539368952683,[⟨9,3,0,1527882,26605817,709350590811⟩,⟨20,3,1,1191983,37197453,25612521423⟩]⟩
theorem interval31_ok:interval31.valid:=by decide +kernel
def interval32:Interval:=⟨5,14109016,14117608,0,0,0,-292459166420039913,[⟨9,3,0,1527882,26605817,709350591⟩,⟨20,3,1,1191983,37180267,25612521⟩]⟩
theorem interval32_ok:interval32.valid:=by decide +kernel
def interval33:Interval:=⟨5,14117609,14126289,0,0,0,-292459166420039913,[⟨9,3,0,1527882,26605817,709350591⟩,⟨20,3,1,1191983,37162905,25612521⟩]⟩
theorem interval33_ok:interval33.valid:=by decide +kernel
def interval34:Interval:=⟨5,14126290,14135050,0,0,0,-292459166420039913,[⟨9,3,0,1527882,26605817,709350591⟩,⟨20,3,1,1191983,37145383,25612521⟩]⟩
theorem interval34_ok:interval34.valid:=by decide +kernel
def interval35:Interval:=⟨5,14135051,14143889,0,0,0,-292459166420039913,[⟨9,3,0,1527882,26605817,709350591⟩,⟨20,3,1,1191983,37127705,25612521⟩]⟩
theorem interval35_ok:interval35.valid:=by decide +kernel
def interval36:Interval:=⟨5,14143890,14152809,0,0,0,-292459166420039913,[⟨9,3,0,1527882,26605817,709350591⟩,⟨20,3,1,1191983,37109865,25612521⟩]⟩
theorem interval36_ok:interval36.valid:=by decide +kernel
def interval37:Interval:=⟨5,14152810,14161809,0,0,0,-292459166420039913,[⟨9,3,0,1527882,26605817,709350591⟩,⟨20,3,1,1191983,37091865,25612521⟩]⟩
theorem interval37_ok:interval37.valid:=by decide +kernel
def interval38:Interval:=⟨5,14161810,14170891,0,0,0,-292459166420039913,[⟨9,3,0,1527882,26605817,709350591⟩,⟨20,3,1,1191983,37073701,25612521⟩]⟩
theorem interval38_ok:interval38.valid:=by decide +kernel
def interval39:Interval:=⟨5,14170892,14180055,0,0,0,-292459166420039913,[⟨9,3,0,1527882,26605817,709350591⟩,⟨20,3,1,1191983,37055373,25612521⟩]⟩
theorem interval39_ok:interval39.valid:=by decide +kernel
def interval40:Interval:=⟨5,14180056,14189302,0,0,0,-292459166420039913,[⟨9,3,0,1527882,26605817,709350591⟩,⟨20,3,1,1191983,37036879,25612521⟩]⟩
theorem interval40_ok:interval40.valid:=by decide +kernel
def interval41:Interval:=⟨5,14189303,14198631,0,0,0,-292459166420039913,[⟨9,3,0,1527882,26605817,709350591⟩,⟨20,3,1,1191983,37018221,25612521⟩]⟩
theorem interval41_ok:interval41.valid:=by decide +kernel
def interval42:Interval:=⟨5,14198632,14208046,0,0,0,-292459166420039913,[⟨9,3,0,1527882,26605817,709350591⟩,⟨20,3,1,1191983,36999391,25612521⟩]⟩
theorem interval42_ok:interval42.valid:=by decide +kernel
def interval43:Interval:=⟨5,14208047,14217545,0,0,0,-292459166420039913,[⟨9,3,0,1527882,26605817,709350591⟩,⟨20,3,1,1191983,36980393,25612521⟩]⟩
theorem interval43_ok:interval43.valid:=by decide +kernel
def interval44:Interval:=⟨5,14217546,14227131,0,0,0,-292459166420039913,[⟨9,3,0,1527882,26605817,709350591⟩,⟨20,3,1,1191983,36961221,25612521⟩]⟩
theorem interval44_ok:interval44.valid:=by decide +kernel
def interval45:Interval:=⟨5,14227132,14236803,0,0,0,-292459166420039913,[⟨9,3,0,1527882,26605817,709350591⟩,⟨20,3,1,1191983,36941877,25612521⟩]⟩
theorem interval45_ok:interval45.valid:=by decide +kernel
def interval46:Interval:=⟨5,14236804,14246563,0,0,0,-292459166420039913,[⟨9,3,0,1527882,26605817,709350591⟩,⟨20,3,1,1191983,36922357,25612521⟩]⟩
theorem interval46_ok:interval46.valid:=by decide +kernel
def interval47:Interval:=⟨5,14246564,14256430,0,0,0,-292036499502098670,[⟨9,3,0,1527882,26605817,711236877⟩,⟨19,3,1,1276156,33946421,26000938⟩]⟩
theorem interval47_ok:interval47.valid:=by decide +kernel
def interval48:Interval:=⟨5,14256431,14266516,0,0,0,-292036499502098670,[⟨9,3,0,1527882,26605817,711236877⟩,⟨19,3,1,1276156,33926249,26000938⟩]⟩
theorem interval48_ok:interval48.valid:=by decide +kernel
def interval49:Interval:=⟨5,14266517,14276981,0,0,0,-294474519032674506,[⟨9,3,0,1527882,26605817,720842776⟩,⟨17,4,1,1339046,27992915,27881289⟩]⟩
theorem interval49_ok:interval49.valid:=by decide +kernel
def interval50:Interval:=⟨5,14276982,14288122,0,0,0,-294474519032674506,[⟨9,3,0,1527882,26605817,720842776⟩,⟨17,4,1,1339046,27970633,27881289⟩]⟩
theorem interval50_ok:interval50.valid:=by decide +kernel
def interval51:Interval:=⟨5,14288123,14299435,0,0,0,-294474519087710193,[⟨9,3,0,1513665,26605817,727613245⟩,⟨17,4,1,1339046,27948007,27881289⟩]⟩
theorem interval51_ok:interval51.valid:=by decide +kernel
def interval52:Interval:=⟨5,14299436,14311406,0,0,0,-294474519320893748295,[⟨9,3,0,1513665,26605817,727613245339⟩,⟨17,4,1,1339046,27924065,27881289303⟩]⟩
theorem interval52_ok:interval52.valid:=by decide +kernel
def interval53:Interval:=⟨5,14311407,14323754,0,0,0,-294474519087710193,[⟨9,3,0,1513665,26605817,727613245⟩,⟨17,4,1,1339046,27899369,27881289⟩]⟩
theorem interval53_ok:interval53.valid:=by decide +kernel
def interval54:Interval:=⟨5,14323755,14336492,0,0,0,-294474519087710193,[⟨9,3,0,1513665,26605817,727613245⟩,⟨17,4,1,1339046,27873893,27881289⟩]⟩
theorem interval54_ok:interval54.valid:=by decide +kernel
def interval55:Interval:=⟨5,14336493,14349633,0,0,0,-294474519087710193,[⟨9,3,0,1513665,26605817,727613245⟩,⟨17,4,1,1339046,27847611,27881289⟩]⟩
theorem interval55_ok:interval55.valid:=by decide +kernel
def interval56:Interval:=⟨5,14349634,14363190,0,0,0,-294474519087710193,[⟨9,3,0,1513665,26605817,727613245⟩,⟨17,4,1,1339046,27820497,27881289⟩]⟩
theorem interval56_ok:interval56.valid:=by decide +kernel
def interval57:Interval:=⟨5,14363191,14377317,0,0,0,-297635104166319873,[⟨9,3,0,1513665,26605817,738461225⟩,⟨16,5,1,1317198,24836041,28053111⟩]⟩
theorem interval57_ok:interval57.valid:=by decide +kernel
def interval58:Interval:=⟨5,14377318,14392210,0,0,0,-297635104166319873,[⟨9,3,0,1513665,26605817,738461225⟩,⟨16,5,1,1317198,24806255,28053111⟩]⟩
theorem interval58_ok:interval58.valid:=by decide +kernel
def interval59:Interval:=⟨5,14392211,14407909,0,0,0,-297635104166319873,[⟨9,3,0,1513665,26605817,738461225⟩,⟨16,5,1,1317198,24774857,28053111⟩]⟩
theorem interval59_ok:interval59.valid:=by decide +kernel
def interval60:Interval:=⟨5,14407910,14424459,0,0,0,-297635104166319873,[⟨9,3,0,1513665,26605817,738461225⟩,⟨16,5,1,1317198,24741757,28053111⟩]⟩
theorem interval60_ok:interval60.valid:=by decide +kernel
def interval61:Interval:=⟨5,14424460,14441905,0,0,0,-297635104166319873,[⟨9,3,0,1513665,26605817,738461225⟩,⟨16,5,1,1317198,24706865,28053111⟩]⟩
theorem interval61_ok:interval61.valid:=by decide +kernel
def interval62:Interval:=⟨5,14441906,14460296,0,0,0,-297635104166319873,[⟨9,3,0,1513665,26605817,738461225⟩,⟨16,5,1,1317198,24670083,28053111⟩]⟩
theorem interval62_ok:interval62.valid:=by decide +kernel
def interval63:Interval:=⟨5,14460297,14479681,0,0,0,-297635104166319873,[⟨9,3,0,1513665,26605817,738461225⟩,⟨16,5,1,1317198,24631313,28053111⟩]⟩
theorem interval63_ok:interval63.valid:=by decide +kernel
def interval64:Interval:=⟨5,14479682,14500117,0,0,0,-297635104166319873,[⟨9,3,0,1513665,26605817,738461225⟩,⟨16,5,1,1317198,24590441,28053111⟩]⟩
theorem interval64_ok:interval64.valid:=by decide +kernel
def interval65:Interval:=⟨5,14500118,14521659,0,0,0,-297635104166319873,[⟨9,3,0,1513665,26605817,738461225⟩,⟨16,5,1,1317198,24547357,28053111⟩]⟩
theorem interval65_ok:interval65.valid:=by decide +kernel
def interval66:Interval:=⟨5,14521660,14544368,0,0,0,-297635104166319873,[⟨9,3,0,1513665,26605817,738461225⟩,⟨16,5,1,1317198,24501939,28053111⟩]⟩
theorem interval66_ok:interval66.valid:=by decide +kernel
def interval67:Interval:=⟨5,14544369,14568306,0,0,0,-297635104166319873,[⟨9,3,0,1513665,26605817,738461225⟩,⟨16,5,1,1317198,24454063,28053111⟩]⟩
theorem interval67_ok:interval67.valid:=by decide +kernel
def interval68:Interval:=⟨5,14568307,14593540,0,0,0,-297635104166319873,[⟨9,3,0,1513665,26605817,738461225⟩,⟨16,5,1,1317198,24403595,28053111⟩]⟩
theorem interval68_ok:interval68.valid:=by decide +kernel
def interval69:Interval:=⟨5,14593541,14621357,0,0,0,-296693294579143462,[⟨10,3,0,1396694,29562019,645669937⟩,⟨16,5,1,1317198,24347961,15931686⟩,⟨17,5,1,1237018,27304163,12440510⟩]⟩
theorem interval69_ok:interval69.valid:=by decide +kernel
def interval70:Interval:=⟨5,14621358,14652821,0,0,0,-296679537078198544,[⟨10,3,0,1396694,29562019,643348435⟩,⟨17,5,1,1237018,27241235,28374717⟩]⟩
theorem interval70_ok:interval70.valid:=by decide +kernel
def interval71:Interval:=⟨5,14652822,14688917,0,0,0,-296679537078198544,[⟨10,3,0,1396694,29562019,643348435⟩,⟨17,5,1,1237018,27169043,28374717⟩]⟩
theorem interval71_ok:interval71.valid:=by decide +kernel
def interval72:Interval:=⟨5,14688918,14729710,0,0,0,-296679537078198544,[⟨10,3,0,1396694,29562019,643348435⟩,⟨17,5,1,1237018,27087457,28374717⟩]⟩
theorem interval72_ok:interval72.valid:=by decide +kernel
def interval73:Interval:=⟨5,14729711,14775811,0,0,0,-296679537078198544,[⟨10,3,0,1396694,29562019,643348435⟩,⟨17,5,1,1237018,26995255,28374717⟩]⟩
theorem interval73_ok:interval73.valid:=by decide +kernel
def interval74:Interval:=⟨5,14775812,14831119,6918190862474594,864773857809324,0,-303535624112096318,[⟨10,3,0,1384804,29562019,674210684⟩,⟨17,5,1,1237018,26884639,18559631⟩]⟩
theorem interval74_ok:interval74.valid:=by decide +kernel
def interval75:Interval:=⟨5,14831120,14900802,7696933253153633,962116656644202,0,-306013228845110156,[⟨10,3,0,1384804,29562019,680293066⟩,⟨17,6,1,1141317,26745273,17562252⟩]⟩
theorem interval75_ok:interval75.valid:=by decide +kernel
def interval76:Interval:=⟨5,14900803,14989071,12198002791796944,1524750348974619,0,-312305379661702983,[⟨8,3,0,1619127,23649615,935079627⟩,⟨17,6,1,1141317,26568735,9408147⟩]⟩
theorem interval76_ok:interval76.valid:=by decide +kernel
def interval77:Interval:=⟨5,14989072,15116034,12198002791796636,1524750348974580,0,-312305379661703061,[⟨8,3,0,1619127,23649615,935079627⟩,⟨17,6,1,1141317,26314809,9408147⟩]⟩
theorem interval77_ok:interval77.valid:=by decide +kernel
def interval78:Interval:=⟨5,15116035,15300738,12648524338829536,1581065542353689,0,-312648524419475373,[⟨8,3,0,1603170,23649615,944372733⟩,⟨18,6,1,1073462,28901603,8926460⟩]⟩
theorem interval78_ok:interval78.valid:=by decide +kernel
def interval79:Interval:=⟨5,15300739,15556655,12648524338815906,1581065542351996,0,-312648524335878924,[⟨8,3,0,1587525,23649615,953679491⟩,⟨18,6,1,1073462,28389769,8926460⟩]⟩
theorem interval79_ok:interval79.valid:=by decide +kernel
def interval80:Interval:=⟨5,15556656,15858763,12909906800138616,1613738350017326,0,-313583016966103020,[⟨8,3,0,1572182,23649615,966053908⟩,⟨18,7,1,994456,27785553,8677726⟩]⟩
theorem interval80_ok:interval80.valid:=by decide +kernel
def interval81:Interval:=⟨5,15858764,16271153,16326530612242,2040816326530,0,-318367350026632,[⟨7,3,0,1703922,20693413,1197717⟩]⟩
theorem interval81_ok:interval81.valid:=by decide +kernel
def interval82:Interval:=⟨5,16271154,16887726,16326530612262124,2040816326531441,0,-318367346888856437,[⟨7,3,0,1668960,20693413,1222807213⟩]⟩
theorem interval82_ok:interval82.valid:=by decide +kernel
def interval83:Interval:=⟨5,16887727,17647309,32653061224489492,4081632653061170,0,-383673469451858588,[⟨7,4,0,1433471,20693413,1423688604⟩]⟩
theorem interval83_ok:interval83.valid:=by decide +kernel
def interval84:Interval:=⟨5,17647310,19777208,18367346938773,2040816326530,0,-387755022096683,[⟨7,4,0,1339046,20693413,1524082⟩]⟩
theorem interval84_ok:interval84.valid:=by decide +kernel
def interval85:Interval:=⟨5,19777209,20693413,56145303971,6238367108,0,-454029280979,[⟨8,5,0,1080753,23649615,1420⟩,⟨29,27,0,229572,85729857,9⟩]⟩
theorem interval85_ok:interval85.valid:=by decide +kernel
def interval86:Interval:=⟨0,3145722,6133446,0,7100591715976,0,-279881508606504,[⟨13,3,0,1384804,38430625,427292⟩]⟩
theorem interval86_ok:interval86.valid:=by decide +kernel
def interval87:Interval:=⟨0,6133447,8290277,0,6944444444444464,0,-279861111004956073,[⟨12,3,0,1408791,35474423,492936457⟩]⟩
theorem interval87_ok:interval87.valid:=by decide +kernel
def interval88:Interval:=⟨0,8290278,10231280,0,3125000000000000,0,-291319444513284864,[⟨12,3,0,1350316,35474423,514282912⟩]⟩
theorem interval88_ok:interval88.valid:=by decide +kernel
def interval89:Interval:=⟨0,10231281,13029274,0,3125000000000000,0,-291319444545792196,[⟨12,3,0,1266221,35474423,548438578⟩]⟩
theorem interval89_ok:interval89.valid:=by decide +kernel
def interval90:Interval:=⟨0,13029275,17132729,0,3000000000000,0,-293000184329304,[⟨10,3,0,1317503,29562019,759012⟩]⟩
theorem interval90_ok:interval90.valid:=by decide +kernel
def interval91:Interval:=⟨0,17132730,20693413,0,52080856124,0,-401159630124,[⟨29,27,0,229572,85729857,518⟩]⟩
theorem interval91_ok:interval91.valid:=by decide +kernel
def interval92:Interval:=⟨1,5242872,7626235,0,0,6508875739644744,-287573964186502654,[⟨13,3,0,1339198,38430625,441843533⟩]⟩
theorem interval92_ok:interval92.valid:=by decide +kernel
def interval93:Interval:=⟨1,7626236,9334271,0,0,6944444444444087,-286805555445822757,[⟨12,3,0,1373114,35474423,505744202⟩]⟩
theorem interval93_ok:interval93.valid:=by decide +kernel
def interval94:Interval:=⟨1,9334272,10587868,738,0,6249999999999173,-288194444300082712,[⟨12,3,0,1339198,35474423,518552480⟩]⟩
theorem interval94_ok:interval94.valid:=by decide +kernel
def interval95:Interval:=⟨1,10587869,12284800,7000000000000,3500000000000,0,-297500008448440,[⟨10,3,0,1486010,29562019,672943⟩]⟩
theorem interval95_ok:interval95.valid:=by decide +kernel
def interval96:Interval:=⟨1,12284801,14823698,6000000000000192,3000000000000032,0,-299000000214382840,[⟨10,3,0,1396694,29562019,715976442⟩]⟩
theorem interval96_ok:interval96.valid:=by decide +kernel
def interval97:Interval:=⟨1,14823699,18623641,5000000000000088,2499999999999996,0,-301500000188977000,[⟨10,3,0,1276156,29562019,783603259⟩]⟩
theorem interval97_ok:interval97.valid:=by decide +kernel
def interval98:Interval:=⟨1,18623642,20693413,104161712247,52080856124,0,-505321342372,[⟨29,27,0,229572,85729857,518⟩]⟩
theorem interval98_ok:interval98.valid:=by decide +kernel
def interval99:Interval:=⟨2,7340022,9134238,0,0,6944444444444,-293750061250256,[⟨12,3,0,1384804,35474423,501475⟩]⟩
theorem interval99_ok:interval99.valid:=by decide +kernel
def interval100:Interval:=⟨2,9134239,10443966,0,0,5917159763314696,-294674556292393408,[⟨13,3,0,1256440,38430625,470946465⟩]⟩
theorem interval100_ok:interval100.valid:=by decide +kernel
def interval101:Interval:=⟨2,10443967,11391790,2999999999998529,999999999999613,5000000000001394,-296000000041988199,[⟨10,3,0,1513665,29562019,660648162⟩]⟩
theorem interval101_ok:interval101.valid:=by decide +kernel
def interval102:Interval:=⟨2,11391791,12271442,13000000000000,3500000000000,0,-303500008613020,[⟨10,3,0,1486010,29562019,672943⟩]⟩
theorem interval102_ok:interval102.valid:=by decide +kernel
def interval103:Interval:=⟨2,12271443,13567718,11999999999999906,3000000000000044,0,-305000000017771012,[⟨10,3,0,1433623,29562019,697533452⟩]⟩
theorem interval103_ok:interval103.valid:=by decide +kernel
def interval104:Interval:=⟨2,13567719,15383745,10000000000001010,2500000000000430,0,-306499999934439906,[⟨10,3,0,1373114,29562019,728271651⟩]⟩
theorem interval104_ok:interval104.valid:=by decide +kernel
def interval105:Interval:=⟨2,15383746,18249273,9375000000000020,2343750000000000,0,-308593750104158470,[⟨8,3,0,1486010,23649615,1051473409⟩]⟩
theorem interval105_ok:interval105.valid:=by decide +kernel
def interval106:Interval:=⟨2,18249274,20693413,196908442331,49227110583,0,-623761910247,[⟨29,27,0,229572,85729857,518⟩]⟩
theorem interval106_ok:interval106.valid:=by decide +kernel
def interval107:Interval:=⟨3,9437172,10662181,0,0,6249999999999684,-300694444300080320,[⟨12,3,0,1339198,35474423,518552480⟩]⟩
theorem interval107_ok:interval107.valid:=by decide +kernel
def interval108:Interval:=⟨3,10662182,11533732,0,0,7000000000,-301164030020,[⟨10,3,0,1513665,29562019,661⟩]⟩
theorem interval108_ok:interval108.valid:=by decide +kernel
def interval109:Interval:=⟨3,11533733,12188701,0,0,6000000000002,-302000008613016,[⟨10,3,0,1486010,29562019,672943⟩]⟩
theorem interval109_ok:interval109.valid:=by decide +kernel
def interval110:Interval:=⟨3,12188702,12712925,6172839506166233,1234567901233236,3703703703705558,-304938271620724593,[⟨9,3,0,1587525,26605817,777668321⟩]⟩
theorem interval110_ok:interval110.valid:=by decide +kernel
def interval111:Interval:=⟨3,12712926,13198913,16999999999999966,2999999999999998,0,-310000000210802862,[⟨10,3,0,1446371,29562019,691385544⟩]⟩
theorem interval111_ok:interval111.valid:=by decide +kernel
def interval112:Interval:=⟨3,13198914,13903445,17187499999999640,3124999999999589,0,-310937500136547633,[⟨8,3,0,1668960,23649615,936211773⟩]⟩
theorem interval112_ok:interval112.valid:=by decide +kernel
def interval113:Interval:=⟨3,13903446,14846307,17283950617284136,3086419753086490,0,-310493827031401686,[⟨9,3,0,1499710,26605817,823204420⟩]⟩
theorem interval113_ok:interval113.valid:=by decide +kernel
def interval114:Interval:=⟨3,14846308,16189660,14999999999999928,2499999999999982,0,-311499999951703086,[⟨10,3,0,1350316,29562019,740567393⟩]⟩
theorem interval114_ok:interval114.valid:=by decide +kernel
def interval115:Interval:=⟨3,16189661,18153669,14814814814815,2469135802469,0,-312345748755720,[⟨9,3,0,1373114,26605817,899101⟩]⟩
theorem interval115_ok:interval115.valid:=by decide +kernel
def interval116:Interval:=⟨3,18153670,20693413,32812500000,5468750000,0,-430547519534,[⟨8,5,0,1080753,23649615,1446⟩]⟩
theorem interval116_ok:interval116.valid:=by decide +kernel
def interval117:Interval:=⟨6,15728622,15834387,0,0,0,-297635104264003534,[⟨9,3,0,1459347,26605817,765947311⟩,⟨16,5,1,1327957,21921901,27825827⟩]⟩
theorem interval117_ok:interval117.valid:=by decide +kernel
def interval118:Interval:=⟨6,15834388,15948675,0,0,0,-297635104264003534,[⟨9,3,0,1459347,26605817,765947311⟩,⟨16,5,1,1327957,21693325,27825827⟩]⟩
theorem interval118_ok:interval118.valid:=by decide +kernel
def interval119:Interval:=⟨6,15948676,16071684,0,0,0,-297635104099610336,[⟨9,3,0,1446371,26605817,772818945⟩,⟨16,5,1,1338893,21447307,27598547⟩]⟩
theorem interval119_ok:interval119.valid:=by decide +kernel
def interval120:Interval:=⟨6,16071685,16207058,0,0,0,-292459166333203513,[⟨9,3,0,1446371,26605817,749326417⟩,⟨20,3,1,1246808,33001367,24486280⟩]⟩
theorem interval120_ok:interval120.valid:=by decide +kernel
def interval121:Interval:=⟨6,16207059,16345780,0,0,0,-291539464325823,[⟨9,3,0,1446371,26605817,753143⟩,⟨18,3,1,1433623,26811519,25328⟩]⟩
theorem interval121_ok:interval121.valid:=by decide +kernel
def interval122:Interval:=⟨6,16345781,16481219,0,0,0,-294286026209991298,[⟨9,3,0,1433623,26605817,769702596⟩,⟨18,3,1,1433623,26540641,22862453⟩]⟩
theorem interval122_ok:interval122.valid:=by decide +kernel
def interval123:Interval:=⟨6,16481220,16628108,0,0,0,-295076317047162922,[⟨9,3,0,1433623,26605817,769313113⟩,⟨19,3,1,1339198,29203065,22059544⟩]⟩
theorem interval123_ok:interval123.valid:=by decide +kernel
def interval124:Interval:=⟨6,16628109,16823924,0,0,0,-308483458790736576,[⟨7,3,0,1668960,20693413,1157921930⟩,⟨18,4,1,1296347,25855231,12633449⟩]⟩
theorem interval124_ok:interval124.valid:=by decide +kernel
def interval125:Interval:=⟨6,16823925,17094216,0,0,0,-310606715843099432,[⟨7,3,0,1652012,20693413,1177670194⟩,⟨18,5,1,1183006,25314647,12181932⟩]⟩
theorem interval125_ok:interval125.valid:=by decide +kernel
def interval126:Interval:=⟨6,17094217,17647855,0,0,0,-363018020556316,[⟨7,4,0,1433471,20693413,1296668⟩,⟨18,5,1,1183006,24207369,23277⟩]⟩
theorem interval126_ok:interval126.valid:=by decide +kernel
def interval127:Interval:=⟨6,17647856,19161701,20408163265306,2040816326531,0,-389795835058117,[⟨7,4,0,1361467,20693413,1498983⟩]⟩
theorem interval127_ok:interval127.valid:=by decide +kernel
def interval128:Interval:=⟨6,19161702,20693413,0,0,0,-391766434176,[⟨7,4,0,1296347,20693413,1574⟩]⟩
theorem interval128_ok:interval128.valid:=by decide +kernel
def interval129:Interval:=⟨7,17825772,19014134,587,0,0,-358320373385830827,[⟨7,4,0,1372961,20693413,1336635014⟩,⟨18,4,1,1350163,21474811,23037366⟩]⟩
theorem interval129_ok:interval129.valid:=by decide +kernel
def interval130:Interval:=⟨7,19014135,20693413,0,0,0,-391766434176,[⟨7,4,0,1296347,20693413,1574⟩]⟩
theorem interval130_ok:interval130.valid:=by decide +kernel
def interval131:Interval:=⟨8,19922922,20693413,0,0,0,-391766434176,[⟨7,4,0,1296347,20693413,1574⟩]⟩
theorem interval131_ok:interval131.valid:=by decide +kernel
theorem interval_cover (b W:ℕ) (hb:b≤8)
  (hlo:(3+2*b)*wY-3≤W) (hhi:W≤20693413):
  ∃ c:Interval,c.valid∧c.b=b∧c.lower≤W∧W≤c.upper:=by
 norm_num[wY] at hlo
 interval_cases b
 ·by_cases split10231280:W≤10231280
  ·by_cases split6133446:W≤6133446
   ·exact ⟨interval86,interval86_ok,rfl,by change 3145722≤W; omega,by change W≤6133446; omega⟩
   ·by_cases split8290277:W≤8290277
    ·exact ⟨interval87,interval87_ok,rfl,by change 6133447≤W; omega,by change W≤8290277; omega⟩
    ·exact ⟨interval88,interval88_ok,rfl,by change 8290278≤W; omega,by change W≤10231280; omega⟩
  ·by_cases split13029274:W≤13029274
   ·exact ⟨interval89,interval89_ok,rfl,by change 10231281≤W; omega,by change W≤13029274; omega⟩
   ·by_cases split17132729:W≤17132729
    ·exact ⟨interval90,interval90_ok,rfl,by change 13029275≤W; omega,by change W≤17132729; omega⟩
    ·exact ⟨interval91,interval91_ok,rfl,by change 17132730≤W; omega,by change W≤20693413; omega⟩
 ·by_cases split10587868:W≤10587868
  ·by_cases split7626235:W≤7626235
   ·exact ⟨interval92,interval92_ok,rfl,by change 5242872≤W; omega,by change W≤7626235; omega⟩
   ·by_cases split9334271:W≤9334271
    ·exact ⟨interval93,interval93_ok,rfl,by change 7626236≤W; omega,by change W≤9334271; omega⟩
    ·exact ⟨interval94,interval94_ok,rfl,by change 9334272≤W; omega,by change W≤10587868; omega⟩
  ·by_cases split14823698:W≤14823698
   ·by_cases split12284800:W≤12284800
    ·exact ⟨interval95,interval95_ok,rfl,by change 10587869≤W; omega,by change W≤12284800; omega⟩
    ·exact ⟨interval96,interval96_ok,rfl,by change 12284801≤W; omega,by change W≤14823698; omega⟩
   ·by_cases split18623641:W≤18623641
    ·exact ⟨interval97,interval97_ok,rfl,by change 14823699≤W; omega,by change W≤18623641; omega⟩
    ·exact ⟨interval98,interval98_ok,rfl,by change 18623642≤W; omega,by change W≤20693413; omega⟩
 ·by_cases split12271442:W≤12271442
  ·by_cases split10443966:W≤10443966
   ·by_cases split9134238:W≤9134238
    ·exact ⟨interval99,interval99_ok,rfl,by change 7340022≤W; omega,by change W≤9134238; omega⟩
    ·exact ⟨interval100,interval100_ok,rfl,by change 9134239≤W; omega,by change W≤10443966; omega⟩
   ·by_cases split11391790:W≤11391790
    ·exact ⟨interval101,interval101_ok,rfl,by change 10443967≤W; omega,by change W≤11391790; omega⟩
    ·exact ⟨interval102,interval102_ok,rfl,by change 11391791≤W; omega,by change W≤12271442; omega⟩
  ·by_cases split15383745:W≤15383745
   ·by_cases split13567718:W≤13567718
    ·exact ⟨interval103,interval103_ok,rfl,by change 12271443≤W; omega,by change W≤13567718; omega⟩
    ·exact ⟨interval104,interval104_ok,rfl,by change 13567719≤W; omega,by change W≤15383745; omega⟩
   ·by_cases split18249273:W≤18249273
    ·exact ⟨interval105,interval105_ok,rfl,by change 15383746≤W; omega,by change W≤18249273; omega⟩
    ·exact ⟨interval106,interval106_ok,rfl,by change 18249274≤W; omega,by change W≤20693413; omega⟩
 ·by_cases split13198913:W≤13198913
  ·by_cases split11533732:W≤11533732
   ·by_cases split10662181:W≤10662181
    ·exact ⟨interval107,interval107_ok,rfl,by change 9437172≤W; omega,by change W≤10662181; omega⟩
    ·exact ⟨interval108,interval108_ok,rfl,by change 10662182≤W; omega,by change W≤11533732; omega⟩
   ·by_cases split12188701:W≤12188701
    ·exact ⟨interval109,interval109_ok,rfl,by change 11533733≤W; omega,by change W≤12188701; omega⟩
    ·by_cases split12712925:W≤12712925
     ·exact ⟨interval110,interval110_ok,rfl,by change 12188702≤W; omega,by change W≤12712925; omega⟩
     ·exact ⟨interval111,interval111_ok,rfl,by change 12712926≤W; omega,by change W≤13198913; omega⟩
  ·by_cases split14846307:W≤14846307
   ·by_cases split13903445:W≤13903445
    ·exact ⟨interval112,interval112_ok,rfl,by change 13198914≤W; omega,by change W≤13903445; omega⟩
    ·exact ⟨interval113,interval113_ok,rfl,by change 13903446≤W; omega,by change W≤14846307; omega⟩
   ·by_cases split16189660:W≤16189660
    ·exact ⟨interval114,interval114_ok,rfl,by change 14846308≤W; omega,by change W≤16189660; omega⟩
    ·by_cases split18153669:W≤18153669
     ·exact ⟨interval115,interval115_ok,rfl,by change 16189661≤W; omega,by change W≤18153669; omega⟩
     ·exact ⟨interval116,interval116_ok,rfl,by change 18153670≤W; omega,by change W≤20693413; omega⟩
 ·by_cases split13978839:W≤13978839
  ·by_cases split13047604:W≤13047604
   ·by_cases split12189141:W≤12189141
    ·exact ⟨interval0,interval0_ok,rfl,by change 11534322≤W; omega,by change W≤12189141; omega⟩
    ·by_cases split12679897:W≤12679897
     ·exact ⟨interval1,interval1_ok,rfl,by change 12189142≤W; omega,by change W≤12679897; omega⟩
     ·exact ⟨interval2,interval2_ok,rfl,by change 12679898≤W; omega,by change W≤13047604; omega⟩
   ·by_cases split13557388:W≤13557388
    ·by_cases split13331057:W≤13331057
     ·exact ⟨interval3,interval3_ok,rfl,by change 13047605≤W; omega,by change W≤13331057; omega⟩
     ·exact ⟨interval4,interval4_ok,rfl,by change 13331058≤W; omega,by change W≤13557388; omega⟩
    ·by_cases split13754470:W≤13754470
     ·exact ⟨interval5,interval5_ok,rfl,by change 13557389≤W; omega,by change W≤13754470; omega⟩
     ·exact ⟨interval6,interval6_ok,rfl,by change 13754471≤W; omega,by change W≤13978839; omega⟩
  ·by_cases split15071332:W≤15071332
   ·by_cases split14266129:W≤14266129
    ·exact ⟨interval7,interval7_ok,rfl,by change 13978840≤W; omega,by change W≤14266129; omega⟩
    ·by_cases split14630069:W≤14630069
     ·exact ⟨interval8,interval8_ok,rfl,by change 14266130≤W; omega,by change W≤14630069; omega⟩
     ·exact ⟨interval9,interval9_ok,rfl,by change 14630070≤W; omega,by change W≤15071332; omega⟩
   ·by_cases split16677897:W≤16677897
    ·by_cases split15712235:W≤15712235
     ·exact ⟨interval10,interval10_ok,rfl,by change 15071333≤W; omega,by change W≤15712235; omega⟩
     ·exact ⟨interval11,interval11_ok,rfl,by change 15712236≤W; omega,by change W≤16677897; omega⟩
    ·by_cases split18024482:W≤18024482
     ·exact ⟨interval12,interval12_ok,rfl,by change 16677898≤W; omega,by change W≤18024482; omega⟩
     ·exact ⟨interval13,interval13_ok,rfl,by change 18024483≤W; omega,by change W≤20693413; omega⟩
 ·by_cases split14276981:W≤14276981
  ·by_cases split14109015:W≤14109015
   ·by_cases split14010596:W≤14010596
    ·by_cases split13857613:W≤13857613
     ·by_cases split13760754:W≤13760754
      ·by_cases split13701716:W≤13701716
       ·exact ⟨interval14,interval14_ok,rfl,by change 13631472≤W; omega,by change W≤13701716; omega⟩
       ·exact ⟨interval15,interval15_ok,rfl,by change 13701717≤W; omega,by change W≤13760754; omega⟩
      ·by_cases split13812412:W≤13812412
       ·exact ⟨interval16,interval16_ok,rfl,by change 13760755≤W; omega,by change W≤13812412; omega⟩
       ·exact ⟨interval17,interval17_ok,rfl,by change 13812413≤W; omega,by change W≤13857613; omega⟩
     ·by_cases split13931771:W≤13931771
      ·by_cases split13897164:W≤13897164
       ·exact ⟨interval18,interval18_ok,rfl,by change 13857614≤W; omega,by change W≤13897164; omega⟩
       ·exact ⟨interval19,interval19_ok,rfl,by change 13897165≤W; omega,by change W≤13931771; omega⟩
      ·by_cases split13961622:W≤13961622
       ·exact ⟨interval20,interval20_ok,rfl,by change 13931772≤W; omega,by change W≤13961622; omega⟩
       ·by_cases split13987741:W≤13987741
        ·exact ⟨interval21,interval21_ok,rfl,by change 13961623≤W; omega,by change W≤13987741; omega⟩
        ·exact ⟨interval22,interval22_ok,rfl,by change 13987742≤W; omega,by change W≤14010596; omega⟩
    ·by_cases split14068838:W≤14068838
     ·by_cases split14047132:W≤14047132
      ·by_cases split14030593:W≤14030593
       ·exact ⟨interval23,interval23_ok,rfl,by change 14010597≤W; omega,by change W≤14030593; omega⟩
       ·exact ⟨interval24,interval24_ok,rfl,by change 14030594≤W; omega,by change W≤14047132; omega⟩
      ·by_cases split14059535:W≤14059535
       ·exact ⟨interval25,interval25_ok,rfl,by change 14047133≤W; omega,by change W≤14059535; omega⟩
       ·exact ⟨interval26,interval26_ok,rfl,by change 14059536≤W; omega,by change W≤14068838; omega⟩
     ·by_cases split14084368:W≤14084368
      ·by_cases split14076515:W≤14076515
       ·exact ⟨interval27,interval27_ok,rfl,by change 14068839≤W; omega,by change W≤14076515; omega⟩
       ·exact ⟨interval28,interval28_ok,rfl,by change 14076516≤W; omega,by change W≤14084368; omega⟩
      ·by_cases split14092399:W≤14092399
       ·exact ⟨interval29,interval29_ok,rfl,by change 14084369≤W; omega,by change W≤14092399; omega⟩
       ·by_cases split14100614:W≤14100614
        ·exact ⟨interval30,interval30_ok,rfl,by change 14092400≤W; omega,by change W≤14100614; omega⟩
        ·exact ⟨interval31,interval31_ok,rfl,by change 14100615≤W; omega,by change W≤14109015; omega⟩
   ·by_cases split14189302:W≤14189302
    ·by_cases split14143889:W≤14143889
     ·by_cases split14126289:W≤14126289
      ·by_cases split14117608:W≤14117608
       ·exact ⟨interval32,interval32_ok,rfl,by change 14109016≤W; omega,by change W≤14117608; omega⟩
       ·exact ⟨interval33,interval33_ok,rfl,by change 14117609≤W; omega,by change W≤14126289; omega⟩
      ·by_cases split14135050:W≤14135050
       ·exact ⟨interval34,interval34_ok,rfl,by change 14126290≤W; omega,by change W≤14135050; omega⟩
       ·exact ⟨interval35,interval35_ok,rfl,by change 14135051≤W; omega,by change W≤14143889; omega⟩
     ·by_cases split14161809:W≤14161809
      ·by_cases split14152809:W≤14152809
       ·exact ⟨interval36,interval36_ok,rfl,by change 14143890≤W; omega,by change W≤14152809; omega⟩
       ·exact ⟨interval37,interval37_ok,rfl,by change 14152810≤W; omega,by change W≤14161809; omega⟩
      ·by_cases split14170891:W≤14170891
       ·exact ⟨interval38,interval38_ok,rfl,by change 14161810≤W; omega,by change W≤14170891; omega⟩
       ·by_cases split14180055:W≤14180055
        ·exact ⟨interval39,interval39_ok,rfl,by change 14170892≤W; omega,by change W≤14180055; omega⟩
        ·exact ⟨interval40,interval40_ok,rfl,by change 14180056≤W; omega,by change W≤14189302; omega⟩
    ·by_cases split14227131:W≤14227131
     ·by_cases split14208046:W≤14208046
      ·by_cases split14198631:W≤14198631
       ·exact ⟨interval41,interval41_ok,rfl,by change 14189303≤W; omega,by change W≤14198631; omega⟩
       ·exact ⟨interval42,interval42_ok,rfl,by change 14198632≤W; omega,by change W≤14208046; omega⟩
      ·by_cases split14217545:W≤14217545
       ·exact ⟨interval43,interval43_ok,rfl,by change 14208047≤W; omega,by change W≤14217545; omega⟩
       ·exact ⟨interval44,interval44_ok,rfl,by change 14217546≤W; omega,by change W≤14227131; omega⟩
     ·by_cases split14246563:W≤14246563
      ·by_cases split14236803:W≤14236803
       ·exact ⟨interval45,interval45_ok,rfl,by change 14227132≤W; omega,by change W≤14236803; omega⟩
       ·exact ⟨interval46,interval46_ok,rfl,by change 14236804≤W; omega,by change W≤14246563; omega⟩
      ·by_cases split14256430:W≤14256430
       ·exact ⟨interval47,interval47_ok,rfl,by change 14246564≤W; omega,by change W≤14256430; omega⟩
       ·by_cases split14266516:W≤14266516
        ·exact ⟨interval48,interval48_ok,rfl,by change 14256431≤W; omega,by change W≤14266516; omega⟩
        ·exact ⟨interval49,interval49_ok,rfl,by change 14266517≤W; omega,by change W≤14276981; omega⟩
  ·by_cases split14568306:W≤14568306
   ·by_cases split14392210:W≤14392210
    ·by_cases split14323754:W≤14323754
     ·by_cases split14299435:W≤14299435
      ·by_cases split14288122:W≤14288122
       ·exact ⟨interval50,interval50_ok,rfl,by change 14276982≤W; omega,by change W≤14288122; omega⟩
       ·exact ⟨interval51,interval51_ok,rfl,by change 14288123≤W; omega,by change W≤14299435; omega⟩
      ·by_cases split14311406:W≤14311406
       ·exact ⟨interval52,interval52_ok,rfl,by change 14299436≤W; omega,by change W≤14311406; omega⟩
       ·exact ⟨interval53,interval53_ok,rfl,by change 14311407≤W; omega,by change W≤14323754; omega⟩
     ·by_cases split14349633:W≤14349633
      ·by_cases split14336492:W≤14336492
       ·exact ⟨interval54,interval54_ok,rfl,by change 14323755≤W; omega,by change W≤14336492; omega⟩
       ·exact ⟨interval55,interval55_ok,rfl,by change 14336493≤W; omega,by change W≤14349633; omega⟩
      ·by_cases split14363190:W≤14363190
       ·exact ⟨interval56,interval56_ok,rfl,by change 14349634≤W; omega,by change W≤14363190; omega⟩
       ·by_cases split14377317:W≤14377317
        ·exact ⟨interval57,interval57_ok,rfl,by change 14363191≤W; omega,by change W≤14377317; omega⟩
        ·exact ⟨interval58,interval58_ok,rfl,by change 14377318≤W; omega,by change W≤14392210; omega⟩
    ·by_cases split14460296:W≤14460296
     ·by_cases split14424459:W≤14424459
      ·by_cases split14407909:W≤14407909
       ·exact ⟨interval59,interval59_ok,rfl,by change 14392211≤W; omega,by change W≤14407909; omega⟩
       ·exact ⟨interval60,interval60_ok,rfl,by change 14407910≤W; omega,by change W≤14424459; omega⟩
      ·by_cases split14441905:W≤14441905
       ·exact ⟨interval61,interval61_ok,rfl,by change 14424460≤W; omega,by change W≤14441905; omega⟩
       ·exact ⟨interval62,interval62_ok,rfl,by change 14441906≤W; omega,by change W≤14460296; omega⟩
     ·by_cases split14500117:W≤14500117
      ·by_cases split14479681:W≤14479681
       ·exact ⟨interval63,interval63_ok,rfl,by change 14460297≤W; omega,by change W≤14479681; omega⟩
       ·exact ⟨interval64,interval64_ok,rfl,by change 14479682≤W; omega,by change W≤14500117; omega⟩
      ·by_cases split14521659:W≤14521659
       ·exact ⟨interval65,interval65_ok,rfl,by change 14500118≤W; omega,by change W≤14521659; omega⟩
       ·by_cases split14544368:W≤14544368
        ·exact ⟨interval66,interval66_ok,rfl,by change 14521660≤W; omega,by change W≤14544368; omega⟩
        ·exact ⟨interval67,interval67_ok,rfl,by change 14544369≤W; omega,by change W≤14568306; omega⟩
   ·by_cases split14989071:W≤14989071
    ·by_cases split14688917:W≤14688917
     ·by_cases split14621357:W≤14621357
      ·by_cases split14593540:W≤14593540
       ·exact ⟨interval68,interval68_ok,rfl,by change 14568307≤W; omega,by change W≤14593540; omega⟩
       ·exact ⟨interval69,interval69_ok,rfl,by change 14593541≤W; omega,by change W≤14621357; omega⟩
      ·by_cases split14652821:W≤14652821
       ·exact ⟨interval70,interval70_ok,rfl,by change 14621358≤W; omega,by change W≤14652821; omega⟩
       ·exact ⟨interval71,interval71_ok,rfl,by change 14652822≤W; omega,by change W≤14688917; omega⟩
     ·by_cases split14775811:W≤14775811
      ·by_cases split14729710:W≤14729710
       ·exact ⟨interval72,interval72_ok,rfl,by change 14688918≤W; omega,by change W≤14729710; omega⟩
       ·exact ⟨interval73,interval73_ok,rfl,by change 14729711≤W; omega,by change W≤14775811; omega⟩
      ·by_cases split14831119:W≤14831119
       ·exact ⟨interval74,interval74_ok,rfl,by change 14775812≤W; omega,by change W≤14831119; omega⟩
       ·by_cases split14900802:W≤14900802
        ·exact ⟨interval75,interval75_ok,rfl,by change 14831120≤W; omega,by change W≤14900802; omega⟩
        ·exact ⟨interval76,interval76_ok,rfl,by change 14900803≤W; omega,by change W≤14989071; omega⟩
    ·by_cases split15858763:W≤15858763
     ·by_cases split15300738:W≤15300738
      ·by_cases split15116034:W≤15116034
       ·exact ⟨interval77,interval77_ok,rfl,by change 14989072≤W; omega,by change W≤15116034; omega⟩
       ·exact ⟨interval78,interval78_ok,rfl,by change 15116035≤W; omega,by change W≤15300738; omega⟩
      ·by_cases split15556655:W≤15556655
       ·exact ⟨interval79,interval79_ok,rfl,by change 15300739≤W; omega,by change W≤15556655; omega⟩
       ·exact ⟨interval80,interval80_ok,rfl,by change 15556656≤W; omega,by change W≤15858763; omega⟩
     ·by_cases split16887726:W≤16887726
      ·by_cases split16271153:W≤16271153
       ·exact ⟨interval81,interval81_ok,rfl,by change 15858764≤W; omega,by change W≤16271153; omega⟩
       ·exact ⟨interval82,interval82_ok,rfl,by change 16271154≤W; omega,by change W≤16887726; omega⟩
      ·by_cases split17647309:W≤17647309
       ·exact ⟨interval83,interval83_ok,rfl,by change 16887727≤W; omega,by change W≤17647309; omega⟩
       ·by_cases split19777208:W≤19777208
        ·exact ⟨interval84,interval84_ok,rfl,by change 17647310≤W; omega,by change W≤19777208; omega⟩
        ·exact ⟨interval85,interval85_ok,rfl,by change 19777209≤W; omega,by change W≤20693413; omega⟩
 ·by_cases split16481219:W≤16481219
  ·by_cases split16071684:W≤16071684
   ·by_cases split15834387:W≤15834387
    ·exact ⟨interval117,interval117_ok,rfl,by change 15728622≤W; omega,by change W≤15834387; omega⟩
    ·by_cases split15948675:W≤15948675
     ·exact ⟨interval118,interval118_ok,rfl,by change 15834388≤W; omega,by change W≤15948675; omega⟩
     ·exact ⟨interval119,interval119_ok,rfl,by change 15948676≤W; omega,by change W≤16071684; omega⟩
   ·by_cases split16207058:W≤16207058
    ·exact ⟨interval120,interval120_ok,rfl,by change 16071685≤W; omega,by change W≤16207058; omega⟩
    ·by_cases split16345780:W≤16345780
     ·exact ⟨interval121,interval121_ok,rfl,by change 16207059≤W; omega,by change W≤16345780; omega⟩
     ·exact ⟨interval122,interval122_ok,rfl,by change 16345781≤W; omega,by change W≤16481219; omega⟩
  ·by_cases split17094216:W≤17094216
   ·by_cases split16628108:W≤16628108
    ·exact ⟨interval123,interval123_ok,rfl,by change 16481220≤W; omega,by change W≤16628108; omega⟩
    ·by_cases split16823924:W≤16823924
     ·exact ⟨interval124,interval124_ok,rfl,by change 16628109≤W; omega,by change W≤16823924; omega⟩
     ·exact ⟨interval125,interval125_ok,rfl,by change 16823925≤W; omega,by change W≤17094216; omega⟩
   ·by_cases split17647855:W≤17647855
    ·exact ⟨interval126,interval126_ok,rfl,by change 17094217≤W; omega,by change W≤17647855; omega⟩
    ·by_cases split19161701:W≤19161701
     ·exact ⟨interval127,interval127_ok,rfl,by change 17647856≤W; omega,by change W≤19161701; omega⟩
     ·exact ⟨interval128,interval128_ok,rfl,by change 19161702≤W; omega,by change W≤20693413; omega⟩
 ·by_cases split19014134:W≤19014134
  ·exact ⟨interval129,interval129_ok,rfl,by change 17825772≤W; omega,by change W≤19014134; omega⟩
  ·exact ⟨interval130,interval130_ok,rfl,by change 19014135≤W; omega,by change W≤20693413; omega⟩
 ·exact ⟨interval131,interval131_ok,rfl,by change 19922922≤W; omega,by change W≤20693413; omega⟩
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
private theorem fee60 (t:Ticket) (k H:ℕ) (ht:H≤t.height) (hh:H≤458):
 localSize (t.mu k) t.s 1 t.height-localSize (t.mu k-k) (t.s-3) 1 (t.height-H) ≤
 (t.orderCost k:ℤ)+(rankKerD t.m t.s:ℤ)*((458+t.s+2*t.m+1:ℕ):ℤ):=by
 let μ:=t.mu k
 let a:=rankKerD (μ-k) (t.s-3)
 have μmax:μ≤t.m:=Nat.sub_le _ _
 have rle:a≤rankKerD μ t.s:=
  (rankKerD_mono_left _ (Nat.sub_le _ _)).trans (rankKerD_mono_right _ (Nat.sub_le _ _))
 have le:rankKerD μ t.s≤rankKerD t.m t.s:=rankKerD_mono_left _ μmax
 have pow:localMoment (μ-k) (t.s-3)+a*H≤rankKerD t.m t.s*(458+t.s+2*t.m):=by
  have h₁:t.s-3+2*(μ-k)+H≤458+t.s+2*t.m:=by omega
  have h₂:=Nat.mul_le_mul (rle.trans le) h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right (local_cost _ _) _).trans h₂
 have q:(t.orderCost k:ℤ)=(t.height:ℤ)*((rankKerD μ t.s:ℤ)-a):=by
  rw[Ticket.orderCost,←fmR_eq,←fmR_eq,Nat.cast_mul,Nat.cast_sub rle]
 have lc:(localMoment (μ-k) (t.s-3):ℤ)+a*H≤
  (rankKerD t.m t.s:ℤ)*((458+t.s+2*t.m:ℕ):ℤ):=by exact_mod_cast pow
 have nn:(0:ℤ)≤localMoment μ t.s:=Int.natCast_nonneg _
 have na:(0:ℤ)≤a:=by positivity
 have rat:(rankKerD μ t.s:ℤ)≤rankKerD t.m t.s:=by exact_mod_cast le
 change localSize μ t.s 1 t.height-localSize (μ-k) (t.s-3) 1 (t.height-H)≤_
 unfold localSize
 rw[q,Nat.cast_sub ht,Nat.cast_add (458+t.s+2*t.m) 1]
 simp only[Nat.cast_one,one_mul]
 dsimp only[a] at lc na ⊢
 nlinarith only[lc,nn,na,rat]
private theorem budget60 {ι:Type*} [Fintype ι] (t:Ticket) {lower W H:ℕ} (k:ι→ℕ)
 (hlo:lower≤W) (hN:Fintype.card ι=N) (ht:H≤t.height) (hh:H≤458)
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
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => BiPoly (Polynomial Fld)
theorem cubicRecovery60 (u₀ u₁:Idx→Fld) {W:ℕ}
  (f:KerDIdx wY W 3→Polynomial Fld)
  (F:ContactPoly (Polynomial Fld)) (hF:F = ∑ e,cC (f e)*kerDBasisPoly e.1)
  (hirr:Irreducible F) (hD:F.natDegree=3)
  (hW:wdeg wY F=W) (hZ:wYZ 1 F≤455)
  (k:Idx→ℕ)
  (hk: ∀ i:Idx,let L:= ∑ e,locC (f e) *
    kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ 1 i) e.1
   twOrdGE L (k i)∧∃ p q,p+q=k i∧twCoeff L p q≠0)
  (c:Interval) (t:Ticket) (ht:t.valid c.upper=true)
  (hlo:c.lower≤W) (hhi:W≤c.upper) (hWmin:3*(wY-1)≤W)
  (hs:(↑(∑ i,t.orderCost (k i)):ℤ)<t.base c.lower)
:
 ∃ R:Tri,R≠0∧R.natDegree≤t.degree c.upper∧
  (∀ j a,((R.coeff j).coeff a).natDegree≤t.resultantHeight) ∧
  ∀(z:Fld) (P:Fld[X]) (S:Finset Idx),P.natDegree≤wY→A≤S.card →
   (∀ i∈S,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
   evalContact (evalZContact F z) P=0 → triEval (F.coeff 3) z P≠0 → triEval R z P=0:=by
 classical
 unfold Ticket.valid at ht
 obtain ⟨_,hdeg,cap,load,_⟩:=of_decide_eq_true ht
 let H:=mixed 1 F
 let μ (i:Idx):=t.mu (k i)
 let axis:=BinaryIRSProfile.domain
 let y:=linePow u₀ u₁ 1
 have seed:H≤458:=by have h:=at_most_input 1 F;dsimp[H];omega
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
  exact degZ_resultant_le F G 3 t.s 458 t.height
   (fun j a b=> (natDegree_Z_le_of_wYZ hZ j a b).trans (by decide)) rightCap
 refine ⟨R,proper,degree,hRZ,?_⟩
 intro z P S deg many hit van nonzero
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
  have pt (i:Idx):t.m≤μ i+t.tilt*cubicMultiplicity (k i):=by
   have mo:cubicMultiplicity (min (k i) t.m)≤cubicMultiplicity (k i):=
    max_le_max (min_le_left _ _) (by omega)
   have:=Nat.mul_le_mul_left t.tilt mo
   unfold μ Ticket.mu
   omega
  have pts:=Finset.sum_le_sum (s:=S) (fun i _=>pt i)
  simp only[Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum] at pts
  simp only[Nat.cast_id] at pts
  rw[Nat.mul_comm S.card] at pts
  have aa:=Nat.mul_le_mul_left t.m many
  have bb:=Nat.mul_le_mul_left t.tilt (gap.trans (Nat.sub_le_sub_right hhi (3*(wY-1))))
  rw[←Finset.mul_sum]
  rw[Nat.mul_assoc,Nat.mul_assoc] at load
  clear * - pts aa bb load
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
  (hdeg:F.natDegree=3) (hW:wdeg wY F≤20693413) (hZ:wYZ 1 F≤455)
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
 have hheight: ∀ j i,((f3.coeff j).coeff i).natDegree≤455:=
  natDegree_Z_le_of_wYZ hZ 3
 classical
 let S_f3:=S.filter fun z=> triEval f3 z (P z)=0
 let S_d3:=S.filter fun z=> ¬ (evalZBiPoly f3 z≠0 ∧
  (evalZBiPoly f3 z).natDegree=f3.natDegree)
 let clean:=S.filter fun z=> triEval f3 z (P z)≠0 ∧
  (evalZBiPoly f3 z≠0∧(evalZBiPoly f3 z).natDegree=f3.natDegree)
 have liftMatch: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i:=
  fun z hz i hi=> (hmatch z hz i).mp hi
 have hs3:(S_f3.card:ℚ)≤99999999545:=by
  refine (card_le_of_biPoly_pow u₀ u₁ 1 le_rfl f3 16 455 hf3 hdeg3 hheight S_f3 P Az
   (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).1) (fun z hz=> (Finset.mem_filter.mp hz).2)
   (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.1)
   (fun z hz i hi=> by simpa only [pow_one] using liftMatch z (Finset.mem_filter.mp hz).1 i hi)
   (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.2)).trans ?_
  unfold arklibBoundPowQ;norm_num[N,wY,A]
 have hsd3:S_d3.card≤455:=card_evalZBiPoly_good_deg_le f3 hf3 hheight S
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
   have ht':=List.all_eq_true.mp hc.1 t ht
   obtain ⟨R,ne,deg,high,van⟩:=cubicRecovery60 u₀ u₁ f F hF hirr hdeg rfl hZ k hk c t ht'
    hcl hcu hWmin hs
   unfold Ticket.valid at ht'
   have cap:=(of_decide_eq_true ht').2.2.2.2
   exact (card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R (t.degree c.upper) t.resultantHeight ne deg high
    clean P Az (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).1)
    (fun z hz=> by
     obtain ⟨hzS,hne,_⟩:=Finset.mem_filter.mp hz
     exact van z (P z) (Az z) (hP z hzS).1 (hP z hzS).2.1 (liftMatch z hzS) (hvan z hzS) hne)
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
 have hs3n:S_f3.card≤99999999545:=by exact_mod_cast hs3
 have hcleann:clean.card≤quotCap:=by exact_mod_cast hclean
 unfold quotCap at hcleann
 omega
