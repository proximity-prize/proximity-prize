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
abbrev A:ℕ:=1477780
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
/-- Store twice the tilt so the intercept can have the same parity.
    An odd tilt allows an odd total demand.  At odd multiplicities both
    terms have the same residue, so the integer local order is exact. -/
def Ticket.demand (t:Ticket):ℕ:=2*t.m-t.tilt%2
def Ticket.mu (t:Ticket) (k:ℕ):ℕ:=
 t.m-(t.tilt%2+t.tilt*cubicMultiplicity (min k t.m))/2
def Ticket.degree (t:Ticket) (upper:ℕ):ℕ:=
 (3*t.weight+t.s*(upper-3*(wY-1)))/wY
def Ticket.resultantHeight (t:Ticket):ℕ:=3*t.height+t.s*471
def Ticket.orderCost (t:Ticket) (k:ℕ):ℕ:=
 t.height*(fmR (t.mu k) t.s-fmR (t.mu k-k) (t.s-3))
def Ticket.base (t:Ticket) (lower:ℕ):ℤ:=
 (fmE wY t.weight t.s:ℤ)*(t.height+1-(t.weight/(wY-1):ℕ)) -
 (fmE wY (t.weight-lower) (t.s-3):ℤ)*(t.height+1) -
 N*fmR t.m t.s*((471+t.s+2*t.m+1:ℕ):ℤ)
def Ticket.valid (upper:ℕ) (t:Ticket):Bool:=
 decide (0<t.m∧3≤t.s∧471+t.s+2*t.m+t.weight/(wY-1)≤t.height∧
  t.weight+t.tilt*(upper-3*(wY-1))<t.demand*A ∧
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
/- Lowering the agreement by 81 lowers each ticket weight by 162*m.
Quadrupling each height and the interval's fit, mult, lead and floor
preserves both pointwise inequalities and amortizes the fixed seed cost. -/
def interval0a:Interval:=⟨4,11534322,11861731,0,0,899418240000002816,-46170136320000000000,[⟨10,3,0,14990304,29555599,10000000000⟩]⟩
theorem interval0a_ok:interval0a.valid:=by decide +kernel
def interval0b:Interval:=⟨4,11861732,12189141,0,0,891204059999992576,-45748475080000007424,[⟨10,3,0,14853401,29555599,10000000000⟩]⟩
theorem interval0b_ok:interval0b.valid:=by decide +kernel
def interval1a:Interval:=⟨4,12189142,12434519,0,0,883138620000005760,-45334449160000000000,[⟨10,3,0,14718977,29555599,10000000000⟩]⟩
theorem interval1a_ok:interval1a.valid:=by decide +kernel
def interval1b:Interval:=⟨4,12434520,12679897,0,0,883138620000005760,-45334449160000000000,[⟨10,3,0,14718977,29555599,10000000000⟩]⟩
theorem interval1b_ok:interval1b.valid:=by decide +kernel
def interval2a:Interval:=⟨4,12679898,12863751,0,0,875217839999997696,-44927849120000002304,[⟨10,3,0,14586964,29555599,10000000000⟩]⟩
theorem interval2a_ok:interval2a.valid:=by decide +kernel
def interval2b:Interval:=⟨4,12863752,13047604,0,0,875217839999997696,-44927849120000002304,[⟨10,3,0,14586964,29555599,10000000000⟩]⟩
theorem interval2b_ok:interval2b.valid:=by decide +kernel
def interval3a:Interval:=⟨4,13047605,13189331,867437879999997056,144572979999999520,578291919999998080,-44673050820000004800,[⟨10,3,0,14457298,29555599,10000000000⟩]⟩
theorem interval3a_ok:interval3a.valid:=by decide +kernel
def interval3b:Interval:=⟨4,13189332,13331057,867437879999997056,144572979999999520,578291919999998080,-44673050820000004800,[⟨10,3,0,14457298,29555599,10000000000⟩]⟩
theorem interval3b_ok:interval3b.valid:=by decide +kernel
def interval4a:Interval:=⟨4,13331058,13444223,859795020000078080,143299170000013024,573196679999981056,-44279443530000012960,[⟨10,3,0,14329917,29555599,10000000000⟩]⟩
theorem interval4a_ok:interval4a.valid:=by decide +kernel
def interval4b:Interval:=⟨4,13444224,13557388,859795020000078080,143299170000013024,573196679999981056,-44279443530000012960,[⟨10,3,0,14329917,29555599,10000000000⟩]⟩
theorem interval4b_ok:interval4b.valid:=by decide +kernel
def interval5a:Interval:=⟨4,13557389,13655929,924994859999985792,154165809999997632,462497430000001792,-38695618310000001152,[⟨9,3,0,15416581,26600039,10000000000⟩]⟩
theorem interval5a_ok:interval5a.valid:=by decide +kernel
def interval5b:Interval:=⟨4,13655930,13754470,924994859999985792,154165809999997632,462497430000001792,-38695618310000001152,[⟨9,3,0,15416581,26600039,10000000000⟩]⟩
theorem interval5b_ok:interval5b.valid:=by decide +kernel
def interval6a:Interval:=⟨4,13754471,13866655,2168604099999993344,333631399999998464,0,-33529955700000004608,[⟨8,3,0,16681570,23644479,10000000000⟩]⟩
theorem interval6a_ok:interval6a.valid:=by decide +kernel
def interval6b:Interval:=⟨4,13866656,13978839,2168604099999993344,333631399999998464,0,-33529955700000004608,[⟨8,3,0,16681570,23644479,10000000000⟩]⟩
theorem interval6b_ok:interval6b.valid:=by decide +kernel
def interval7a:Interval:=⟨4,13978840,14122484,1985336600000025088,305436400000003136,152718199999992704,-38637704600000012480,[⟨9,3,0,15271820,26600039,10000000000⟩]⟩
theorem interval7a_ok:interval7a.valid:=by decide +kernel
def interval7b:Interval:=⟨4,14122485,14266129,2146586806126444800,330244124019453120,0,-33684900649720088480,[⟨7,3,0,17971894,20688919,4593897060⟩,⟨9,3,0,15271820,26600039,5406102940⟩]⟩
theorem interval7b_ok:interval7b.valid:=by decide +kernel
def interval8a:Interval:=⟨4,14266130,14448099,2135745162836397824,328576178897906752,0,-33514770248090916260,[⟨7,3,0,17971894,20688919,4570694926⟩,⟨9,3,0,15129753,26600039,5429305074⟩]⟩
theorem interval8a_ok:interval8a.valid:=by decide +kernel
def interval8b:Interval:=⟨4,14448100,14630069,2125012536427211008,326925005604187008,0,-33346350571867209348,[⟨7,3,0,17775475,20688919,4597978473⟩,⟨9,3,0,15129753,26600039,5402021527⟩]⟩
theorem interval8b_ok:interval8b.valid:=by decide +kernel
def interval9a:Interval:=⟨4,14630070,14850701,2103867870000000256,323671979999999872,0,-32529033990000001152,[⟨8,3,0,16183599,23644479,10000000000⟩]⟩
theorem interval9a_ok:interval9a.valid:=by decide +kernel
def interval9b:Interval:=⟨4,14850702,15071332,2103867870000000256,323671979999999872,0,-32529033990000001152,[⟨8,3,0,16183599,23644479,10000000000⟩]⟩
theorem interval9b_ok:interval9b.valid:=by decide +kernel
def interval10a:Interval:=⟨4,15071333,15391784,1762656500000008192,240362250000001344,0,-32448903749999998784,[⟨8,3,0,16024150,23644479,10000000000⟩]⟩
theorem interval10a_ok:interval10a.valid:=by decide +kernel
def interval10b:Interval:=⟨4,15391785,15712235,1745459319999991296,238017179999998592,0,-32132319300000004224,[⟨8,3,0,15867812,23644479,10000000000⟩]⟩
theorem interval10b_ok:interval10b.valid:=by decide +kernel
def interval11a:Interval:=⟨4,15712236,16195066,2158310033267065600,308330004752437504,0,-29830927959687159464,[⟨7,4,0,15129596,20688919,5094815565⟩,⟨8,3,0,15714496,23644479,4905184435⟩]⟩
theorem interval11a_ok:interval11a.valid:=by decide +kernel
def interval11b:Interval:=⟨4,16195067,16677897,2599317699999992320,371331099999998592,0,-27478501400000004992,[⟨7,4,0,14853244,20688919,10000000000⟩]⟩
theorem interval11b_ok:interval11b.valid:=by decide +kernel
def interval12a:Interval:=⟨4,16677898,17351190,1155854699999991808,165122099999999168,0,-25593925500000002496,[⟨7,3,0,16512210,20688919,10000000000⟩]⟩
theorem interval12a_ok:interval12a.valid:=by decide +kernel
def interval12b:Interval:=⟨4,17351191,18024482,1132851930000007296,161835990000001024,0,-25084578450000000128,[⟨7,3,0,16183599,20688919,10000000000⟩]⟩
theorem interval12b_ok:interval12b.valid:=by decide +kernel
def interval13:Interval:=⟨4,18024483,20693413,1036761920000000000,129595240000000000,0,-24493500360000000000,[⟨7,4,0,12959524,20688919,10000000000⟩]⟩
theorem interval13_ok:interval13.valid:=by decide +kernel
def interval14a:Interval:=⟨5,13631472,13666594,0,0,716495849999994112,-44995939380000005888,[⟨10,3,0,14329917,29555599,10000000000⟩]⟩
theorem interval14a_ok:interval14a.valid:=by decide +kernel
def interval14b:Interval:=⟨5,13666595,13701716,0,0,716495849999994112,-44995939380000005888,[⟨10,3,0,14329917,29555599,10000000000⟩]⟩
theorem interval14b_ok:interval14b.valid:=by decide +kernel
def interval15a:Interval:=⟨5,13701717,13731235,0,0,616663239999999360,-39312281550000000640,[⟨9,3,0,15416581,26600039,10000000000⟩]⟩
theorem interval15a_ok:interval15a.valid:=by decide +kernel
def interval15b:Interval:=⟨5,13731236,13760754,0,0,616663239999999360,-39312281550000000640,[⟨9,3,0,15416581,26600039,10000000000⟩]⟩
theorem interval15b_ok:interval15b.valid:=by decide +kernel
def interval16a:Interval:=⟨5,13760755,13786583,0,0,616663239999999360,-39312281550000000640,[⟨9,3,0,15416581,26600039,10000000000⟩]⟩
theorem interval16a_ok:interval16a.valid:=by decide +kernel
def interval16b:Interval:=⟨5,13786584,13812412,0,0,616663239999999360,-39312281550000000640,[⟨9,3,0,15416581,26600039,10000000000⟩]⟩
theorem interval16b_ok:interval16b.valid:=by decide +kernel
def interval17a:Interval:=⟨5,13812413,13835013,0,0,616663239999999360,-39312281550000000640,[⟨9,3,0,15416581,26600039,10000000000⟩]⟩
theorem interval17a_ok:interval17a.valid:=by decide +kernel
def interval17b:Interval:=⟨5,13835014,13857613,0,0,616663239999999360,-39312281550000000640,[⟨9,3,0,15416581,26600039,10000000000⟩]⟩
theorem interval17b_ok:interval17b.valid:=by decide +kernel
def interval18a:Interval:=⟨5,13857614,13877389,0,0,616663239999999360,-39312281550000000640,[⟨9,3,0,15416581,26600039,10000000000⟩]⟩
theorem interval18a_ok:interval18a.valid:=by decide +kernel
def interval18b:Interval:=⟨5,13877390,13897164,0,0,616663239999999360,-39312281550000000640,[⟨9,3,0,15416581,26600039,10000000000⟩]⟩
theorem interval18b_ok:interval18b.valid:=by decide +kernel
def interval19a:Interval:=⟨5,13897165,13914468,0,0,616663239999999360,-39312281550000000640,[⟨9,3,0,15416581,26600039,10000000000⟩]⟩
theorem interval19a_ok:interval19a.valid:=by decide +kernel
def interval19ba:Interval:=⟨5,13914469,13923120,0,0,616663239999999360,-39312281550000000640,[⟨9,3,0,15416581,26600039,10000000000⟩]⟩
theorem interval19ba_ok:interval19ba.valid:=by decide +kernel
def interval19bb:Interval:=⟨5,13923121,13931771,0,0,616663239999999360,-39312281550000000640,[⟨9,3,0,15416581,26600039,10000000000⟩]⟩
theorem interval19bb_ok:interval19bb.valid:=by decide +kernel
def interval20aa:Interval:=⟨5,13931772,13939234,0,0,616663239999999360,-39312281550000000640,[⟨9,3,0,15416581,26600039,10000000000⟩]⟩
theorem interval20aa_ok:interval20aa.valid:=by decide +kernel
def interval20ab:Interval:=⟨5,13939235,13946697,0,0,610872800000001920,-38943141000000000000,[⟨9,3,0,15271820,26600039,10000000000⟩]⟩
theorem interval20ab_ok:interval20ab.valid:=by decide +kernel
def interval20ba:Interval:=⟨5,13946698,13954160,0,0,610872800000001920,-38943141000000000000,[⟨9,3,0,15271820,26600039,10000000000⟩]⟩
theorem interval20ba_ok:interval20ba.valid:=by decide +kernel
def interval20bb:Interval:=⟨5,13954161,13961622,0,0,610872800000001920,-38943141000000000000,[⟨9,3,0,15271820,26600039,10000000000⟩]⟩
theorem interval20bb_ok:interval20bb.valid:=by decide +kernel
def interval21aa:Interval:=⟨5,13961623,13968152,0,0,610872800000001920,-38943141000000000000,[⟨9,3,0,15271820,26600039,10000000000⟩]⟩
theorem interval21aa_ok:interval21aa.valid:=by decide +kernel
def interval21ab:Interval:=⟨5,13968153,13974682,0,0,610872800000001920,-38943141000000000000,[⟨9,3,0,15271820,26600039,10000000000⟩]⟩
theorem interval21ab_ok:interval21ab.valid:=by decide +kernel
def interval21ba:Interval:=⟨5,13974683,13981212,0,0,610872800000001920,-38943141000000000000,[⟨9,3,0,15271820,26600039,10000000000⟩]⟩
theorem interval21ba_ok:interval21ba.valid:=by decide +kernel
def interval21bb:Interval:=⟨5,13981213,13987741,0,0,610872800000001920,-38943141000000000000,[⟨9,3,0,15271820,26600039,10000000000⟩]⟩
theorem interval21bb_ok:interval21bb.valid:=by decide +kernel
def interval22aa:Interval:=⟨5,13987742,13993455,0,0,610872800000001920,-38943141000000000000,[⟨9,3,0,15271820,26600039,10000000000⟩]⟩
theorem interval22aa_ok:interval22aa.valid:=by decide +kernel
def interval22aba:Interval:=⟨5,13993456,13996312,0,0,610872800000001920,-38943141000000000000,[⟨9,3,0,15271820,26600039,10000000000⟩]⟩
theorem interval22aba_ok:interval22aba.valid:=by decide +kernel
def interval22abb:Interval:=⟨5,13996313,13999169,0,0,610872800000001920,-38943141000000000000,[⟨9,3,0,15271820,26600039,10000000000⟩]⟩
theorem interval22abb_ok:interval22abb.valid:=by decide +kernel
def interval22baa:Interval:=⟨5,13999170,14002026,0,0,610872800000001920,-38943141000000000000,[⟨9,3,0,15271820,26600039,10000000000⟩]⟩
theorem interval22baa_ok:interval22baa.valid:=by decide +kernel
def interval22bab:Interval:=⟨5,14002027,14004883,0,0,610872800000001920,-38943141000000000000,[⟨9,3,0,15271820,26600039,10000000000⟩]⟩
theorem interval22bab_ok:interval22bab.valid:=by decide +kernel
def interval22bba:Interval:=⟨5,14004884,14007740,0,0,610872800000001920,-38943141000000000000,[⟨9,3,0,15271820,26600039,10000000000⟩]⟩
theorem interval22bba_ok:interval22bba.valid:=by decide +kernel
def interval22bbb:Interval:=⟨5,14007741,14010596,0,0,610872800000001920,-38943141000000000000,[⟨9,3,0,15271820,26600039,10000000000⟩]⟩
theorem interval22bbb_ok:interval22bbb.valid:=by decide +kernel
def interval23aaa:Interval:=⟨5,14010597,14013096,0,0,610872800000001920,-38943141000000000000,[⟨9,3,0,15271820,26600039,10000000000⟩]⟩
theorem interval23aaa_ok:interval23aaa.valid:=by decide +kernel
def interval23aab:Interval:=⟨5,14013097,14015596,0,0,610872800000001920,-38943141000000000000,[⟨9,3,0,15271820,26600039,10000000000⟩]⟩
theorem interval23aab_ok:interval23aab.valid:=by decide +kernel
def interval23aba:Interval:=⟨5,14015597,14018096,0,0,610872800000001920,-38943141000000000000,[⟨9,3,0,15271820,26600039,10000000000⟩]⟩
theorem interval23aba_ok:interval23aba.valid:=by decide +kernel
def interval23abb:Interval:=⟨5,14018097,14020595,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,29025186,719323207⟩]⟩
theorem interval23abb_ok:interval23abb.valid:=by decide +kernel
def interval23baa:Interval:=⟨5,14020596,14023095,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,29022686,719323207⟩]⟩
theorem interval23baa_ok:interval23baa.valid:=by decide +kernel
def interval23bab:Interval:=⟨5,14023096,14025594,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,29020187,719323207⟩]⟩
theorem interval23bab_ok:interval23bab.valid:=by decide +kernel
def interval23bb:Interval:=⟨5,14025595,14030593,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,29015188,719323207⟩]⟩
theorem interval23bb_ok:interval23bb.valid:=by decide +kernel
def interval24aa:Interval:=⟨5,14030594,14034728,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,29011053,719323207⟩]⟩
theorem interval24aa_ok:interval24aa.valid:=by decide +kernel
def interval24ab:Interval:=⟨5,14034729,14038863,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,29006918,719323207⟩]⟩
theorem interval24ab_ok:interval24ab.valid:=by decide +kernel
def interval24ba:Interval:=⟨5,14038864,14042998,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,29002783,719323207⟩]⟩
theorem interval24ba_ok:interval24ba.valid:=by decide +kernel
def interval24bb:Interval:=⟨5,14042999,14047132,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28998649,719323207⟩]⟩
theorem interval24bb_ok:interval24bb.valid:=by decide +kernel
def interval25a:Interval:=⟨5,14047133,14053334,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28992447,719323207⟩]⟩
theorem interval25a_ok:interval25a.valid:=by decide +kernel
def interval25b:Interval:=⟨5,14053335,14059535,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28986246,719323207⟩]⟩
theorem interval25b_ok:interval25b.valid:=by decide +kernel
def interval26a:Interval:=⟨5,14059536,14064187,0,14728,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28981594,719323207⟩]⟩
theorem interval26a_ok:interval26a.valid:=by decide +kernel
def interval26b:Interval:=⟨5,14064188,14068838,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28976943,719323207⟩]⟩
theorem interval26b_ok:interval26b.valid:=by decide +kernel
def interval27a:Interval:=⟨5,14068839,14072677,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28973104,719323207⟩]⟩
theorem interval27a_ok:interval27a.valid:=by decide +kernel
def interval27b:Interval:=⟨5,14072678,14076515,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28969266,719323207⟩]⟩
theorem interval27b_ok:interval27b.valid:=by decide +kernel
def interval28a:Interval:=⟨5,14076516,14080442,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28965339,719323207⟩]⟩
theorem interval28a_ok:interval28a.valid:=by decide +kernel
def interval28b:Interval:=⟨5,14080443,14084368,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28961413,719323207⟩]⟩
theorem interval28b_ok:interval28b.valid:=by decide +kernel
def interval29:Interval:=⟨5,14084369,14092399,40914,0,0,-39378532834202641380,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28953382,719323207⟩]⟩
theorem interval29_ok:interval29.valid:=by decide +kernel
def interval30:Interval:=⟨5,14092400,14100614,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28945167,719323207⟩]⟩
theorem interval30_ok:interval30.valid:=by decide +kernel
def interval31:Interval:=⟨5,14100615,14109015,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28936766,719323207⟩]⟩
theorem interval31_ok:interval31.valid:=by decide +kernel
def interval32:Interval:=⟨5,14109016,14117608,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28928173,719323207⟩]⟩
theorem interval32_ok:interval32.valid:=by decide +kernel
def interval33:Interval:=⟨5,14117609,14126289,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28919492,719323207⟩]⟩
theorem interval33_ok:interval33.valid:=by decide +kernel
def interval34:Interval:=⟨5,14126290,14135050,1707792,243611,0,-39378532834202602981,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28910731,719323207⟩]⟩
theorem interval34_ok:interval34.valid:=by decide +kernel
def interval35:Interval:=⟨5,14135051,14143889,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28901892,719323207⟩]⟩
theorem interval35_ok:interval35.valid:=by decide +kernel
def interval36:Interval:=⟨5,14143890,14152809,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28892972,719323207⟩]⟩
theorem interval36_ok:interval36.valid:=by decide +kernel
def interval37:Interval:=⟨5,14152810,14161809,385390,0,0,-39378532834202985856,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28883972,719323207⟩]⟩
theorem interval37_ok:interval37.valid:=by decide +kernel
def interval38:Interval:=⟨5,14161810,14170891,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28874890,719323207⟩]⟩
theorem interval38_ok:interval38.valid:=by decide +kernel
def interval39:Interval:=⟨5,14170892,14180055,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28865726,719323207⟩]⟩
theorem interval39_ok:interval39.valid:=by decide +kernel
def interval40:Interval:=⟨5,14180056,14189302,270548,0,0,-39378532834202871014,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28856479,719323207⟩]⟩
theorem interval40_ok:interval40.valid:=by decide +kernel
def interval41:Interval:=⟨5,14189303,14198631,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28847150,719323207⟩]⟩
theorem interval41_ok:interval41.valid:=by decide +kernel
def interval42:Interval:=⟨5,14198632,14208046,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28837735,719323207⟩]⟩
theorem interval42_ok:interval42.valid:=by decide +kernel
def interval43:Interval:=⟨5,14208047,14217545,192286,0,0,-39378532834202792752,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28828236,719323207⟩]⟩
theorem interval43_ok:interval43.valid:=by decide +kernel
def interval44:Interval:=⟨5,14217546,14227131,0,804,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28818650,719323207⟩]⟩
theorem interval44_ok:interval44.valid:=by decide +kernel
def interval45:Interval:=⟨5,14227132,14236803,0,10239,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28808978,719323207⟩]⟩
theorem interval45_ok:interval45.valid:=by decide +kernel
def interval46:Interval:=⟨5,14236804,14246563,0,10239,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28799218,719323207⟩]⟩
theorem interval46_ok:interval46.valid:=by decide +kernel
def interval47:Interval:=⟨5,14246564,14256430,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28789351,719323207⟩]⟩
theorem interval47_ok:interval47.valid:=by decide +kernel
def interval48:Interval:=⟨5,14256431,14266516,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28779265,719323207⟩]⟩
theorem interval48_ok:interval48.valid:=by decide +kernel
def interval49:Interval:=⟨5,14266517,14276981,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28768800,719323207⟩]⟩
theorem interval49_ok:interval49.valid:=by decide +kernel
def interval50:Interval:=⟨5,14276982,14288122,0,0,0,-39378532834202600466,[⟨9,3,0,15271820,26600039,9280676793⟩,⟨14,3,1,14329917,28757659,719323207⟩]⟩
theorem interval50_ok:interval50.valid:=by decide +kernel
def interval51:Interval:=⟨5,14288123,14299435,0,0,0,-39038334408354006243,[⟨9,3,0,15129753,26600039,9286891159⟩,⟨14,3,1,14329917,28746346,713108841⟩]⟩
theorem interval51_ok:interval51.valid:=by decide +kernel
def interval52:Interval:=⟨5,14299436,14311406,0,0,0,-39038334408354006243,[⟨9,3,0,15129753,26600039,9286891159⟩,⟨14,3,1,14329917,28734375,713108841⟩]⟩
theorem interval52_ok:interval52.valid:=by decide +kernel
def interval53:Interval:=⟨5,14311407,14323754,2315155,326045,0,-39038334408354039083,[⟨9,3,0,15129753,26600039,9286891159⟩,⟨14,3,1,14329917,28722027,713108841⟩]⟩
theorem interval53_ok:interval53.valid:=by decide +kernel
def interval54:Interval:=⟨5,14323755,14336492,0,0,0,-39038334408354006243,[⟨9,3,0,15129753,26600039,9286891159⟩,⟨14,3,1,14329917,28709289,713108841⟩]⟩
theorem interval54_ok:interval54.valid:=by decide +kernel
def interval55:Interval:=⟨5,14336493,14349633,0,0,0,-39038334408354006243,[⟨9,3,0,15129753,26600039,9286891159⟩,⟨14,3,1,14329917,28696148,713108841⟩]⟩
theorem interval55_ok:interval55.valid:=by decide +kernel
def interval56:Interval:=⟨5,14349634,14363190,0,0,0,-39038334408354006243,[⟨9,3,0,15129753,26600039,9286891159⟩,⟨14,3,1,14329917,28682591,713108841⟩]⟩
theorem interval56_ok:interval56.valid:=by decide +kernel
def interval57:Interval:=⟨5,14363191,14377317,0,0,0,-39432452743947144174,[⟨9,3,0,15129753,26600039,9299305282⟩,⟨15,3,1,13386352,31624024,700694718⟩]⟩
theorem interval57_ok:interval57.valid:=by decide +kernel
def interval58:Interval:=⟨5,14377318,14392210,0,0,0,-39432452743947144174,[⟨9,3,0,15129753,26600039,9299305282⟩,⟨15,3,1,13386352,31609131,700694718⟩]⟩
theorem interval58_ok:interval58.valid:=by decide +kernel
def interval59:Interval:=⟨5,14392211,14407909,0,0,0,-39432452743947144174,[⟨9,3,0,15129753,26600039,9299305282⟩,⟨15,3,1,13386352,31593432,700694718⟩]⟩
theorem interval59_ok:interval59.valid:=by decide +kernel
def interval60:Interval:=⟨5,14407910,14424459,0,0,0,-39432452743947144174,[⟨9,3,0,15129753,26600039,9299305282⟩,⟨15,3,1,13386352,31576882,700694718⟩]⟩
theorem interval60_ok:interval60.valid:=by decide +kernel
def interval61:Interval:=⟨5,14424460,14441905,573430,82073,0,-39432452743947144174,[⟨9,3,0,15129753,26600039,9299305282⟩,⟨15,3,1,13386352,31559436,700694718⟩]⟩
theorem interval61_ok:interval61.valid:=by decide +kernel
def interval62:Interval:=⟨5,14441906,14460296,0,0,0,-39432452743947144174,[⟨9,3,0,15129753,26600039,9299305282⟩,⟨15,3,1,13386352,31541045,700694718⟩]⟩
theorem interval62_ok:interval62.valid:=by decide +kernel
def interval63:Interval:=⟨5,14460297,14479681,0,0,0,-39432452743947144174,[⟨9,3,0,15129753,26600039,9299305282⟩,⟨15,3,1,13386352,31521660,700694718⟩]⟩
theorem interval63_ok:interval63.valid:=by decide +kernel
def interval64:Interval:=⟨5,14479682,14500117,0,0,0,-44388700914813964522,[⟨10,3,0,13960894,29555599,9200393789⟩,⟨15,3,1,13386352,31501224,799606211⟩]⟩
theorem interval64_ok:interval64.valid:=by decide +kernel
def interval65:Interval:=⟨5,14500118,14521659,0,0,0,-44388700914813964522,[⟨10,3,0,13960894,29555599,9200393789⟩,⟨15,3,1,13386352,31479682,799606211⟩]⟩
theorem interval65_ok:interval65.valid:=by decide +kernel
def interval66:Interval:=⟨5,14521660,14544368,0,0,0,-44388700914813964522,[⟨10,3,0,13960894,29555599,9200393789⟩,⟨15,3,1,13386352,31456973,799606211⟩]⟩
theorem interval66_ok:interval66.valid:=by decide +kernel
def interval67:Interval:=⟨5,14544369,14568306,0,0,0,-44388700914813964522,[⟨10,3,0,13960894,29555599,9200393789⟩,⟨15,3,1,13386352,31433035,799606211⟩]⟩
theorem interval67_ok:interval67.valid:=by decide +kernel
def interval68:Interval:=⟨5,14568307,14593540,0,0,0,-44388700914813964522,[⟨10,3,0,13960894,29555599,9200393789⟩,⟨15,3,1,13386352,31407801,799606211⟩]⟩
theorem interval68_ok:interval68.valid:=by decide +kernel
def interval69:Interval:=⟨5,14593541,14621357,0,0,0,-44388700914813964522,[⟨10,3,0,13960894,29555599,9200393789⟩,⟨15,3,1,13386352,31379984,799606211⟩]⟩
theorem interval69_ok:interval69.valid:=by decide +kernel
def interval70:Interval:=⟨5,14621358,14652821,0,0,0,-44388700914813964522,[⟨10,3,0,13960894,29555599,9200393789⟩,⟨15,3,1,13386352,31348520,799606211⟩]⟩
theorem interval70_ok:interval70.valid:=by decide +kernel
def interval71:Interval:=⟨5,14652822,14688917,0,0,0,-44388700914813964522,[⟨10,3,0,13960894,29555599,9200393789⟩,⟨15,3,1,13386352,31312424,799606211⟩]⟩
theorem interval71_ok:interval71.valid:=by decide +kernel
def interval72:Interval:=⟨5,14688918,14729710,0,0,0,-44388700914813964522,[⟨10,3,0,13960894,29555599,9200393789⟩,⟨15,3,1,13386352,31271631,799606211⟩]⟩
theorem interval72_ok:interval72.valid:=by decide +kernel
def interval73:Interval:=⟨5,14729711,14775811,0,0,0,-44388700914813964522,[⟨10,3,0,13960894,29555599,9200393789⟩,⟨15,3,1,13386352,31225530,799606211⟩]⟩
theorem interval73_ok:interval73.valid:=by decide +kernel
def interval74:Interval:=⟨5,14775812,14831119,0,0,0,-44388700914813964522,[⟨10,3,0,13960894,29555599,9200393789⟩,⟨15,3,1,13386352,31170222,799606211⟩]⟩
theorem interval74_ok:interval74.valid:=by decide +kernel
def interval75a:Interval:=⟨5,14831120,14865961,1102477698742934144,137809712342867664,0,-43832101632512154172,[⟨10,3,0,13842074,29555599,9748443526⟩,⟨17,6,2,11413086,26804041,251556474⟩]⟩
theorem interval75a_ok:interval75a.valid:=by decide +kernel
def interval75b:Interval:=⟨5,14865962,14900802,1102477698742934144,137809712342867664,0,-43832101632512154172,[⟨10,3,0,13842074,29555599,9748443526⟩,⟨17,6,2,11413086,26734359,251556474⟩]⟩
theorem interval75b_ok:interval75b.valid:=by decide +kernel
def interval76a:Interval:=⟨5,14900803,14944937,1102477698742934144,137809712342867664,0,-43832101632512154172,[⟨10,3,0,13842074,29555599,9748443526⟩,⟨17,6,2,11413086,26646089,251556474⟩]⟩
theorem interval76a_ok:interval76a.valid:=by decide +kernel
def interval76b:Interval:=⟨5,14944938,14989071,1102477698742934144,137809712342867664,0,-43832101632512154172,[⟨10,3,0,13842074,29555599,9748443526⟩,⟨17,6,2,11413086,26557821,251556474⟩]⟩
theorem interval76b_ok:interval76b.valid:=by decide +kernel
def interval77a:Interval:=⟨5,14989072,15052553,1290888106782515200,161361013347813632,0,-33050599107347140226,[⟨8,3,0,16183599,23644479,9900434890⟩,⟨17,6,2,11413086,26430857,99565110⟩]⟩
theorem interval77a_ok:interval77a.valid:=by decide +kernel
def interval77b:Interval:=⟨5,15052554,15116034,1290888106782515200,161361013347813632,0,-33050599107347140226,[⟨8,3,0,16183599,23644479,9900434890⟩,⟨17,6,2,11413086,26303895,99565110⟩]⟩
theorem interval77b_ok:interval77b.valid:=by decide +kernel
def interval78a:Interval:=⟨5,15116035,15208386,1326197266052444672,165774658256555296,0,-32781185149129108408,[⟨8,3,0,16024150,23644479,9906409636⟩,⟨18,6,2,10735025,29074751,93590364⟩]⟩
theorem interval78a_ok:interval78a.valid:=by decide +kernel
def interval78b:Interval:=⟨5,15208387,15300738,1326197266052444672,165774658256555296,0,-32781185149129108408,[⟨8,3,0,16024150,23644479,9906409636⟩,⟨18,6,2,10735025,28890047,93590364⟩]⟩
theorem interval78b_ok:interval78b.valid:=by decide +kernel
def interval79a:Interval:=⟨5,15300739,15428697,1326197266052444672,165774658256555296,0,-32781185149129108408,[⟨8,3,0,16024150,23644479,9906409636⟩,⟨18,6,2,10735025,28634129,93590364⟩]⟩
theorem interval79a_ok:interval79a.valid:=by decide +kernel
def interval79b:Interval:=⟨5,15428698,15556655,1313378281676054272,164172285209506432,0,-32464323162731361088,[⟨8,3,0,15867812,23644479,9907314278⟩,⟨18,6,2,10735025,28378213,92685722⟩]⟩
theorem interval79b_ok:interval79b.valid:=by decide +kernel
def interval80a:Interval:=⟨5,15556656,15707709,1336648735612211456,167081091951526304,0,-32467340745538789462,[⟨8,3,0,15867812,23644479,9910174914⟩,⟨18,7,2,9946907,28076105,89825086⟩]⟩
theorem interval80a_ok:interval80a.valid:=by decide +kernel
def interval80b:Interval:=⟨5,15707710,15858763,1323848830819644928,165481103852456256,0,-32156429688861011568,[⟨8,3,0,15714496,23644479,9911035090⟩,⟨18,7,2,9946907,27773997,88964910⟩]⟩
theorem interval80b_ok:interval80b.valid:=by decide +kernel
def interval81a:Interval:=⟨5,15858764,16064958,1362474640000002048,170309330000000256,0,-26568255480000000256,[⟨7,3,0,17030933,20688919,10000000000⟩]⟩
theorem interval81a_ok:interval81a.valid:=by decide +kernel
def interval81b:Interval:=⟨5,16064959,16271153,1362474640000002048,170309330000000256,0,-26568255480000000256,[⟨7,3,0,17030933,20688919,10000000000⟩]⟩
theorem interval81b_ok:interval81b.valid:=by decide +kernel
def interval82a:Interval:=⟨5,16271154,16579440,1348355279999999744,168544409999999968,0,-26292927960000000064,[⟨7,3,0,16854441,20688919,10000000000⟩]⟩
theorem interval82a_ok:interval82a.valid:=by decide +kernel
def interval82b:Interval:=⟨5,16579441,16887726,1334525600000002816,166815700000000352,0,-26023249200000000352,[⟨7,3,0,16681570,20688919,10000000000⟩]⟩
theorem interval82b_ok:interval82b.valid:=by decide +kernel
def interval83:Interval:=⟨5,16887727,17647309,0,0,0,-21428829360000000000,[⟨6,4,0,15416424,17733359,10000000000⟩]⟩
theorem interval83_ok:interval83.valid:=by decide +kernel
def interval84a:Interval:=⟨5,17647310,18712259,1245772529999995648,138419169999999264,0,-26299642300000003744,[⟨7,4,0,13841917,20688919,10000000000⟩]⟩
theorem interval84a_ok:interval84a.valid:=by decide +kernel
def interval84b:Interval:=⟨5,18712260,19777208,1204757549999984128,133861949999998224,0,-25433770500000003664,[⟨7,4,0,13386195,20688919,10000000000⟩]⟩
theorem interval84b_ok:interval84b.valid:=by decide +kernel
def interval85:Interval:=⟨5,19777209,20693413,3927815151153644032,436423905683738176,0,-31782867195478470299,[⟨8,5,0,10806517,23644479,9937235843⟩,⟨29,27,0,2331007,85711239,62764157⟩]⟩
theorem interval85_ok:interval85.valid:=by decide +kernel
def interval86a:Interval:=⟨0,3145722,4639584,0,1862889210000000512,0,-67637208240000000000,[⟨13,3,0,14329917,38422279,10000000000⟩]⟩
theorem interval86a_ok:interval86a.valid:=by decide +kernel
def interval86b:Interval:=⟨0,4639585,6133446,0,1661048880000004608,0,-65473010019999995392,[⟨13,3,0,13842074,38422279,10000000000⟩]⟩
theorem interval86b_ok:interval86b.valid:=by decide +kernel
def interval87a:Interval:=⟨0,6133447,7211862,0,1590302780000003584,0,-57973764979999996416,[⟨12,3,0,14457298,35466719,10000000000⟩]⟩
theorem interval87a_ok:interval87a.valid:=by decide +kernel
def interval87b:Interval:=⟨0,7211863,8290277,0,1408177200000002560,0,-56749541159999994880,[⟨12,3,0,14081772,35466719,10000000000⟩]⟩
theorem interval87b_ok:interval87b.valid:=by decide +kernel
def interval88a:Interval:=⟨0,8290278,9260779,0,1384207399999999232,0,-55783558220000002304,[⟨12,3,0,13842074,35466719,10000000000⟩]⟩
theorem interval88a_ok:interval88a.valid:=by decide +kernel
def interval88b:Interval:=⟨0,9260780,10231280,0,607385069999999360,0,-56621785970000003200,[⟨12,3,0,13497446,35466719,10000000000⟩]⟩
theorem interval88b_ok:interval88b.valid:=by decide +kernel
def interval89a:Interval:=⟨0,10231281,11630277,0,587870010000002304,0,-54802548709999993088,[⟨12,3,0,13063778,35466719,10000000000⟩]⟩
theorem interval89a_ok:interval89a.valid:=by decide +kernel
def interval89b:Interval:=⟨0,11630278,13029274,0,569569905000002496,0,-53096572254999992512,[⟨12,3,0,12657109,35466719,10000000000⟩]⟩
theorem interval89b_ok:interval89b.valid:=by decide +kernel
def interval90a:Interval:=⟨0,13029275,15081002,0,415262219999998912,0,-40557276820000007616,[⟨10,3,0,13842074,29555599,10000000000⟩]⟩
theorem interval90a_ok:interval90a.valid:=by decide +kernel
def interval90b:Interval:=⟨0,15081003,17132729,0,395086860000000128,0,-38586816659999999360,[⟨10,3,0,13169562,29555599,10000000000⟩]⟩
theorem interval90b_ok:interval90b.valid:=by decide +kernel
def interval91:Interval:=⟨0,17132730,20693413,0,10209810659999991808,0,-78624866110000073728,[⟨29,27,0,2331007,85711239,10000000000⟩]⟩
theorem interval91_ok:interval91.valid:=by decide +kernel
def interval92a:Interval:=⟨1,5242872,6434553,0,0,1647031080000003328,-66567506150000000000,[⟨13,3,0,13725259,38422279,10000000000⟩]⟩
theorem interval92a_ok:interval92a.valid:=by decide +kernel
def interval92b:Interval:=⟨1,6434554,7626235,0,0,1472498719999997184,-65057670720000005632,[⟨13,3,0,13386352,38422279,10000000000⟩]⟩
theorem interval92b_ok:interval92b.valid:=by decide +kernel
def interval93a:Interval:=⟨1,7626236,8480253,0,0,1408177200000002560,-58157718359999997440,[⟨12,3,0,14081772,35466719,10000000000⟩]⟩
theorem interval93a_ok:interval93a.valid:=by decide +kernel
def interval93b:Interval:=⟨1,8480254,9334271,0,0,1372525900000001280,-56685319669999998720,[⟨12,3,0,13725259,35466719,10000000000⟩]⟩
theorem interval93b_ok:interval93b.valid:=by decide +kernel
def interval94a:Interval:=⟨1,9334272,9961070,0,0,1224936000000003072,-56483159999999993856,[⟨12,3,0,13610400,35466719,10000000000⟩]⟩
theorem interval94a_ok:interval94a.valid:=by decide +kernel
def interval94b:Interval:=⟨1,9961071,10587868,0,0,1204771679999998464,-55553360800000004608,[⟨12,3,0,13386352,35466719,10000000000⟩]⟩
theorem interval94b_ok:interval94b.valid:=by decide +kernel
def interval95a:Interval:=⟨1,10587869,11436334,1059082710000005504,529541355000002752,0,-45011015174999997248,[⟨10,3,0,15129753,29555599,10000000000⟩]⟩
theorem interval95a_ok:interval95a.valid:=by decide +kernel
def interval95b:Interval:=⟨1,11436335,12284800,1039738070000009216,519869035000000128,0,-44188867975000008832,[⟨10,3,0,14853401,29555599,10000000000⟩]⟩
theorem interval95b_ok:interval95b.valid:=by decide +kernel
def interval96a:Interval:=⟨1,12284801,13554249,859795020000007040,429897510000003520,0,-42846451829999989440,[⟨10,3,0,14329917,29555599,10000000000⟩]⟩
theorem interval96a_ok:interval96a.valid:=by decide +kernel
def interval96b:Interval:=⟨1,13554250,14823698,837653640000013440,418826820000002240,0,-41743073060000002240,[⟨10,3,0,13960894,29555599,10000000000⟩]⟩
theorem interval96b_ok:interval96b.valid:=by decide +kernel
def interval97a:Interval:=⟨1,14823699,16723670,663853599999999488,331926799999999744,0,-40030372080000001792,[⟨10,3,0,13277072,29555599,10000000000⟩]⟩
theorem interval97a_ok:interval97a.valid:=by decide +kernel
def interval97b:Interval:=⟨1,16723671,18623641,637819200000002688,318909600000001344,0,-38460497759999993280,[⟨10,3,0,12756384,29555599,10000000000⟩]⟩
theorem interval97b_ok:interval97b.valid:=by decide +kernel
def interval98:Interval:=⟨1,18623642,20693413,20419621319999983616,10209810659999991808,0,-99044487430000057344,[⟨29,27,0,2331007,85711239,10000000000⟩]⟩
theorem interval98_ok:interval98.valid:=by decide +kernel
def interval99a:Interval:=⟨2,7340022,8237130,0,0,1408177200000002560,-59565895560000000000,[⟨12,3,0,14081772,35466719,10000000000⟩]⟩
theorem interval99a_ok:interval99a.valid:=by decide +kernel
def interval99b:Interval:=⟨2,8237131,9134238,0,0,1384207399999999232,-58551973020000000768,[⟨12,3,0,13842074,35466719,10000000000⟩]⟩
theorem interval99b_ok:interval99b.valid:=by decide +kernel
def interval100a:Interval:=⟨2,9134239,9789102,0,0,1275638399999996416,-63526792320000007168,[⟨13,3,0,12756384,38422279,10000000000⟩]⟩
theorem interval100a_ok:interval100a.valid:=by decide +kernel
def interval100b:Interval:=⟨2,9789103,10443966,0,0,1255936699999997696,-62545647660000004608,[⟨13,3,0,12559367,38422279,10000000000⟩]⟩
theorem interval100b_ok:interval100b.valid:=by decide +kernel
def interval101a:Interval:=⟨2,10443967,10917878,0,0,1194936480000006144,-56294785279999993856,[⟨12,3,0,13277072,35466719,10000000000⟩]⟩
theorem interval101a_ok:interval101a.valid:=by decide +kernel
def interval101b:Interval:=⟨2,10917879,11391790,391913340000034112,130637780000011360,914464459999981824,-55651694280000020448,[⟨12,3,0,13063778,35466719,10000000000⟩]⟩
theorem interval101b_ok:interval101b.valid:=by decide +kernel
def interval102a:Interval:=⟨2,11391791,11831616,449709119999983616,149903039999994560,749515200000008320,-44371299839999994240,[⟨10,3,0,14990304,29555599,10000000000⟩]⟩
theorem interval102a_ok:interval102a.valid:=by decide +kernel
def interval102b:Interval:=⟨2,11831617,12271442,1930942130000001792,519869035000000128,0,-45080072035000001408,[⟨10,3,0,14853401,29555599,10000000000⟩]⟩
theorem interval102b_ok:interval102b.valid:=by decide +kernel
def interval103a:Interval:=⟨2,12271443,12919580,1750435679999995392,437608919999998848,0,-44490240200000003456,[⟨10,3,0,14586964,29555599,10000000000⟩]⟩
theorem interval103a_ok:interval103a.valid:=by decide +kernel
def interval103b:Interval:=⟨2,12919581,13567718,1719590040000014080,429897510000003520,0,-43706246849999996480,[⟨10,3,0,14329917,29555599,10000000000⟩]⟩
theorem interval103b_ok:interval103b.valid:=by decide +kernel
def interval104a:Interval:=⟨2,13567719,14475732,1689812639999992320,422453159999998080,0,-42949404600000005760,[⟨10,3,0,14081772,29555599,10000000000⟩]⟩
theorem interval104a_ok:interval104a.valid:=by decide +kernel
def interval104b:Interval:=⟨2,14475733,15383745,1372525900000009984,343131475000002496,0,-42067918834999992512,[⟨10,3,0,13725259,29555599,10000000000⟩]⟩
theorem interval104b_ok:interval104b.valid:=by decide +kernel
def interval105a:Interval:=⟨2,15383746,16816509,924994860000003584,231248715000000896,0,-30447747474999997312,[⟨8,3,0,15416581,23644479,10000000000⟩]⟩
theorem interval105a_ok:interval105a.valid:=by decide +kernel
def interval105b:Interval:=⟨2,16816510,18249273,891204060000001536,222801015000000384,0,-29335466974999998848,[⟨8,3,0,14853401,23644479,10000000000⟩]⟩
theorem interval105b_ok:interval105b.valid:=by decide +kernel
def interval106:Interval:=⟨2,18249274,20693413,38601475920000040960,9650368980000010240,0,-122261317149999948800,[⟨29,27,0,2331007,85711239,10000000000⟩]⟩
theorem interval106_ok:interval106.valid:=by decide +kernel
def interval107a:Interval:=⟨3,9437172,10049676,0,0,1214770139999998720,-58443941180000001280,[⟨12,3,0,13497446,35466719,10000000000⟩]⟩
theorem interval107a_ok:interval107a.valid:=by decide +kernel
def interval107b:Interval:=⟨3,10049677,10662181,0,0,1204771679999998464,-57962904160000001536,[⟨12,3,0,13386352,35466719,10000000000⟩]⟩
theorem interval107b_ok:interval107b.valid:=by decide +kernel
def interval108a:Interval:=⟨3,10662182,11097957,0,0,1069027399999997696,-45968178200000002304,[⟨10,3,0,15271820,29555599,10000000000⟩]⟩
theorem interval108a_ok:interval108a.valid:=by decide +kernel
def interval108b:Interval:=⟨3,11097958,11533732,0,0,1059082710000005504,-45540556530000000000,[⟨10,3,0,15129753,29555599,10000000000⟩]⟩
theorem interval108b_ok:interval108b.valid:=by decide +kernel
def interval109a:Interval:=⟨3,11533733,11861217,0,0,899418240000002816,-45270718079999997184,[⟨10,3,0,14990304,29555599,10000000000⟩]⟩
theorem interval109a_ok:interval109a.valid:=by decide +kernel
def interval109b:Interval:=⟨3,11861218,12188701,0,0,891204059999992576,-44857271020000014848,[⟨10,3,0,14853401,29555599,10000000000⟩]⟩
theorem interval109b_ok:interval109b.valid:=by decide +kernel
def interval110a:Interval:=⟨3,12188702,12450813,0,0,801207500000007424,-39259167499999992576,[⟨9,3,0,16024150,26600039,10000000000⟩]⟩
theorem interval110a_ok:interval110a.valid:=by decide +kernel
def interval110b:Interval:=⟨3,12450814,12712925,793390599999987968,158678119999997600,476034360000001664,-39193495640000002208,[⟨9,3,0,15867812,26600039,10000000000⟩]⟩
theorem interval110b_ok:interval110b.valid:=by decide +kernel
def interval111a:Interval:=⟨3,12712926,12955919,729348200000012928,145869640000002592,583478559999992576,-44344370560000014496,[⟨10,3,0,14586964,29555599,10000000000⟩]⟩
theorem interval111a_ok:interval111a.valid:=by decide +kernel
def interval111b:Interval:=⟨3,12955920,13198913,2457740659999991808,433718939999998528,0,-44817623800000004416,[⟨10,3,0,14457298,29555599,10000000000⟩]⟩
theorem interval111b_ok:interval111b.valid:=by decide +kernel
def interval112a:Interval:=⟨3,13198914,13551179,1853988509999999744,337088819999999936,0,-33540337590000000192,[⟨8,3,0,16854441,23644479,10000000000⟩]⟩
theorem interval112a_ok:interval112a.valid:=by decide +kernel
def interval112b:Interval:=⟨3,13551180,13903445,1834972699999992576,333631399999998464,0,-33196324300000004608,[⟨8,3,0,16681570,23644479,10000000000⟩]⟩
theorem interval112b_ok:interval112b.valid:=by decide +kernel
def interval113a:Interval:=⟨3,13903446,14374876,2118165420000006656,378243825000001984,0,-38051328794999996736,[⟨9,3,0,15129753,26600039,10000000000⟩]⟩
theorem interval113a_ok:interval113a.valid:=by decide +kernel
def interval113b:Interval:=⟨3,14374877,14846307,2098642559999999232,374757599999999680,0,-37700614560000001472,[⟨9,3,0,14990304,26600039,10000000000⟩]⟩
theorem interval113b_ok:interval113b.valid:=by decide +kernel
def interval114a:Interval:=⟨3,14846308,15517984,2058788850000006144,343131475000002496,0,-42754181784999992512,[⟨10,3,0,13725259,29555599,10000000000⟩]⟩
theorem interval114a_ok:interval114a.valid:=by decide +kernel
def interval114b:Interval:=⟨3,15517985,16189660,2024616900000015872,337436150000001152,0,-42044544290000007808,[⟨10,3,0,13497446,29555599,10000000000⟩]⟩
theorem interval114b_ok:interval114b.valid:=by decide +kernel
def interval115a:Interval:=⟨3,16189661,17171665,1689812640000010240,281635440000000960,0,-35626883160000003520,[⟨9,3,0,14081772,26600039,10000000000⟩]⟩
theorem interval115a_ok:interval115a.valid:=by decide +kernel
def interval115b:Interval:=⟨3,17171666,18153669,1647031079999994368,274505179999999808,0,-34724905270000000576,[⟨9,3,0,13725259,26600039,10000000000⟩]⟩
theorem interval115b_ok:interval115b.valid:=by decide +kernel
def interval116:Interval:=⟨3,18153670,20693413,2269368570000001024,378228094999999424,0,-29771954335000007360,[⟨8,5,0,10806517,23644479,10000000000⟩]⟩
theorem interval116_ok:interval116.valid:=by decide +kernel
def interval117a:Interval:=⟨6,15728622,15781504,0,0,0,-37479834113062455456,[⟨9,3,0,14586964,26600039,9649527816⟩,⟨16,5,2,13276758,22017395,350472184⟩]⟩
theorem interval117a_ok:interval117a.valid:=by decide +kernel
def interval117b:Interval:=⟨6,15781505,15834387,0,0,0,-37479834113062455456,[⟨9,3,0,14586964,26600039,9649527816⟩,⟨16,5,2,13276758,21911629,350472184⟩]⟩
theorem interval117b_ok:interval117b.valid:=by decide +kernel
def interval118a:Interval:=⟨6,15834388,15891531,0,0,0,-37479834113062455456,[⟨9,3,0,14586964,26600039,9649527816⟩,⟨16,5,2,13276758,21797341,350472184⟩]⟩
theorem interval118a_ok:interval118a.valid:=by decide +kernel
def interval118b:Interval:=⟨6,15891532,15948675,0,0,0,-37479834113062455456,[⟨9,3,0,14586964,26600039,9649527816⟩,⟨16,5,2,13276758,21683053,350472184⟩]⟩
theorem interval118b_ok:interval118b.valid:=by decide +kernel
def interval119a:Interval:=⟨6,15948676,16010180,0,0,0,-37479834113062455456,[⟨9,3,0,14586964,26600039,9649527816⟩,⟨16,5,2,13276758,21560043,350472184⟩]⟩
theorem interval119a_ok:interval119a.valid:=by decide +kernel
def interval119b:Interval:=⟨6,16010181,16071684,0,0,0,-37168789146658417536,[⟨9,3,0,14457298,26600039,9655273798⟩,⟨16,5,2,13386038,21437035,344726202⟩]⟩
theorem interval119b_ok:interval119b.valid:=by decide +kernel
def interval120a:Interval:=⟨6,16071685,16139371,0,0,0,-37777867801966172884,[⟨9,3,0,14457298,26600039,9683577236⟩,⟨20,3,2,12463123,33123901,316422764⟩]⟩
theorem interval120a_ok:interval120a.valid:=by decide +kernel
def interval120b:Interval:=⟨6,16139372,16207058,0,0,0,-37777867801966172884,[⟨9,3,0,14457298,26600039,9683577236⟩,⟨20,3,2,12463123,32988527,316422764⟩]⟩
theorem interval120b_ok:interval120b.valid:=by decide +kernel
def interval121a:Interval:=⟨6,16207059,16276419,0,0,0,-37433667818118482183,[⟨9,3,0,14457298,26600039,9674645177⟩,⟨18,3,2,14329917,26938685,325354823⟩]⟩
theorem interval121a_ok:interval121a.valid:=by decide +kernel
def interval121b:Interval:=⟨6,16276420,16345780,0,0,0,-37433667818118482183,[⟨9,3,0,14457298,26600039,9674645177⟩,⟨18,3,2,14329917,26799963,325354823⟩]⟩
theorem interval121b_ok:interval121b.valid:=by decide +kernel
def interval122a:Interval:=⟨6,16345781,16413500,0,0,0,-37114485030000000000,[⟨9,3,0,14329917,26600039,9677419355⟩,⟨18,3,2,14329917,26664523,322580645⟩]⟩
theorem interval122a_ok:interval122a.valid:=by decide +kernel
def interval122b:Interval:=⟨6,16413501,16481219,0,0,0,-37114485030687836016,[⟨9,3,0,14329917,26600039,9711538462⟩,⟨18,3,2,14329917,26529085,288461538⟩]⟩
theorem interval122b_ok:interval122b.valid:=by decide +kernel
def interval123a:Interval:=⟨6,16481220,16554664,0,0,0,-37270247089478009670,[⟨9,3,0,14329917,26600039,9721255053⟩,⟨19,3,2,13386352,29337755,278744947⟩]⟩
theorem interval123a_ok:interval123a.valid:=by decide +kernel
def interval123b:Interval:=⟨6,16554665,16628108,0,0,0,-37270247089478009670,[⟨9,3,0,14329917,26600039,9721255053⟩,⟨19,3,2,13386352,29190867,278744947⟩]⟩
theorem interval123b_ok:interval123b.valid:=by decide +kernel
def interval124a:Interval:=⟨6,16628109,16726016,0,0,0,-26340968532182233320,[⟨7,3,0,16681570,20688919,9892091910⟩,⟨18,4,2,12959524,26039491,107908090⟩]⟩
theorem interval124a_ok:interval124a.valid:=by decide +kernel
def interval124b:Interval:=⟨6,16726017,16823924,0,0,0,-26340968532182233320,[⟨7,3,0,16681570,20688919,9892091910⟩,⟨18,4,2,12959524,25843675,107908090⟩]⟩
theorem interval124b_ok:interval124b.valid:=by decide +kernel
def interval125:Interval:=⟨6,16823925,17094216,0,0,0,-22056040450000000000,[⟨6,4,0,15867655,17733359,10000000000⟩]⟩
theorem interval125_ok:interval125.valid:=by decide +kernel
def interval126:Interval:=⟨6,17094217,17647855,6308974,0,0,-21428829360006308974,[⟨6,4,0,15416424,17733359,10000000000⟩]⟩
theorem interval126_ok:interval126.valid:=by decide +kernel
def interval127a:Interval:=⟨6,17647856,18404778,1396073700000011264,139607370000001120,0,-26665007670000001184,[⟨7,4,0,13960737,20688919,10000000000⟩]⟩
theorem interval127a_ok:interval127a.valid:=by decide +kernel
def interval127b:Interval:=⟨6,18404779,19161701,1361024300000002304,136102430000000224,0,-25995564130000000288,[⟨7,4,0,13610243,20688919,10000000000⟩]⟩
theorem interval127b_ok:interval127b.valid:=by decide +kernel
def interval128:Interval:=⟨6,19161702,20693413,0,0,0,-24882286080000000000,[⟨7,4,0,12959524,20688919,10000000000⟩]⟩
theorem interval128_ok:interval128.valid:=by decide +kernel
def interval129a:Interval:=⟨7,17825772,18419953,0,0,0,-26781625431547616256,[⟨7,4,0,13960737,20688919,9824899544⟩,⟨18,4,2,13276915,22651617,175100456⟩]⟩
theorem interval129a_ok:interval129a.valid:=by decide +kernel
def interval129b:Interval:=⟨7,18419954,19014134,0,0,0,-26344784864774020800,[⟨7,4,0,13725102,20688919,9830567925⟩,⟨18,4,2,13497289,21463255,169432075⟩]⟩
theorem interval129b_ok:interval129b.valid:=by decide +kernel
def interval130:Interval:=⟨7,19014135,20693413,0,0,0,-24882286080000000000,[⟨7,4,0,12959524,20688919,10000000000⟩]⟩
theorem interval130_ok:interval130.valid:=by decide +kernel
def interval131:Interval:=⟨8,19922922,20693413,0,0,0,-24882286080000000000,[⟨7,4,0,12959524,20688919,10000000000⟩]⟩
theorem interval131_ok:interval131.valid:=by decide +kernel
theorem interval_cover (b W:ℕ) (hb:b≤8)
  (hlo:(3+2*b)*wY-3≤W) (hhi:W≤20693413):
  ∃ c:Interval,c.valid∧c.b=b∧c.lower≤W∧W≤c.upper:=by
 norm_num[wY] at hlo
 interval_cases b
 ·by_cases split10231280:W≤10231280
  ·by_cases split6133446:W≤6133446
   ·by_cases split4639584:W≤4639584
    ·exact ⟨interval86a,interval86a_ok,rfl,by change 3145722≤W; omega,by change W≤4639584; omega⟩
    ·exact ⟨interval86b,interval86b_ok,rfl,by change 4639585≤W; omega,by change W≤6133446; omega⟩
   ·by_cases split8290277:W≤8290277
    ·by_cases split7211862:W≤7211862
     ·exact ⟨interval87a,interval87a_ok,rfl,by change 6133447≤W; omega,by change W≤7211862; omega⟩
     ·exact ⟨interval87b,interval87b_ok,rfl,by change 7211863≤W; omega,by change W≤8290277; omega⟩
    ·by_cases split9260779:W≤9260779
     ·exact ⟨interval88a,interval88a_ok,rfl,by change 8290278≤W; omega,by change W≤9260779; omega⟩
     ·exact ⟨interval88b,interval88b_ok,rfl,by change 9260780≤W; omega,by change W≤10231280; omega⟩
  ·by_cases split13029274:W≤13029274
   ·by_cases split11630277:W≤11630277
    ·exact ⟨interval89a,interval89a_ok,rfl,by change 10231281≤W; omega,by change W≤11630277; omega⟩
    ·exact ⟨interval89b,interval89b_ok,rfl,by change 11630278≤W; omega,by change W≤13029274; omega⟩
   ·by_cases split17132729:W≤17132729
    ·by_cases split15081002:W≤15081002
     ·exact ⟨interval90a,interval90a_ok,rfl,by change 13029275≤W; omega,by change W≤15081002; omega⟩
     ·exact ⟨interval90b,interval90b_ok,rfl,by change 15081003≤W; omega,by change W≤17132729; omega⟩
    ·exact ⟨interval91,interval91_ok,rfl,by change 17132730≤W; omega,by change W≤20693413; omega⟩
 ·by_cases split10587868:W≤10587868
  ·by_cases split7626235:W≤7626235
   ·by_cases split6434553:W≤6434553
    ·exact ⟨interval92a,interval92a_ok,rfl,by change 5242872≤W; omega,by change W≤6434553; omega⟩
    ·exact ⟨interval92b,interval92b_ok,rfl,by change 6434554≤W; omega,by change W≤7626235; omega⟩
   ·by_cases split9334271:W≤9334271
    ·by_cases split8480253:W≤8480253
     ·exact ⟨interval93a,interval93a_ok,rfl,by change 7626236≤W; omega,by change W≤8480253; omega⟩
     ·exact ⟨interval93b,interval93b_ok,rfl,by change 8480254≤W; omega,by change W≤9334271; omega⟩
    ·by_cases split9961070:W≤9961070
     ·exact ⟨interval94a,interval94a_ok,rfl,by change 9334272≤W; omega,by change W≤9961070; omega⟩
     ·exact ⟨interval94b,interval94b_ok,rfl,by change 9961071≤W; omega,by change W≤10587868; omega⟩
  ·by_cases split14823698:W≤14823698
   ·by_cases split12284800:W≤12284800
    ·by_cases split11436334:W≤11436334
     ·exact ⟨interval95a,interval95a_ok,rfl,by change 10587869≤W; omega,by change W≤11436334; omega⟩
     ·exact ⟨interval95b,interval95b_ok,rfl,by change 11436335≤W; omega,by change W≤12284800; omega⟩
    ·by_cases split13554249:W≤13554249
     ·exact ⟨interval96a,interval96a_ok,rfl,by change 12284801≤W; omega,by change W≤13554249; omega⟩
     ·exact ⟨interval96b,interval96b_ok,rfl,by change 13554250≤W; omega,by change W≤14823698; omega⟩
   ·by_cases split18623641:W≤18623641
    ·by_cases split16723670:W≤16723670
     ·exact ⟨interval97a,interval97a_ok,rfl,by change 14823699≤W; omega,by change W≤16723670; omega⟩
     ·exact ⟨interval97b,interval97b_ok,rfl,by change 16723671≤W; omega,by change W≤18623641; omega⟩
    ·exact ⟨interval98,interval98_ok,rfl,by change 18623642≤W; omega,by change W≤20693413; omega⟩
 ·by_cases split12271442:W≤12271442
  ·by_cases split10443966:W≤10443966
   ·by_cases split9134238:W≤9134238
    ·by_cases split8237130:W≤8237130
     ·exact ⟨interval99a,interval99a_ok,rfl,by change 7340022≤W; omega,by change W≤8237130; omega⟩
     ·exact ⟨interval99b,interval99b_ok,rfl,by change 8237131≤W; omega,by change W≤9134238; omega⟩
    ·by_cases split9789102:W≤9789102
     ·exact ⟨interval100a,interval100a_ok,rfl,by change 9134239≤W; omega,by change W≤9789102; omega⟩
     ·exact ⟨interval100b,interval100b_ok,rfl,by change 9789103≤W; omega,by change W≤10443966; omega⟩
   ·by_cases split11391790:W≤11391790
    ·by_cases split10917878:W≤10917878
     ·exact ⟨interval101a,interval101a_ok,rfl,by change 10443967≤W; omega,by change W≤10917878; omega⟩
     ·exact ⟨interval101b,interval101b_ok,rfl,by change 10917879≤W; omega,by change W≤11391790; omega⟩
    ·by_cases split11831616:W≤11831616
     ·exact ⟨interval102a,interval102a_ok,rfl,by change 11391791≤W; omega,by change W≤11831616; omega⟩
     ·exact ⟨interval102b,interval102b_ok,rfl,by change 11831617≤W; omega,by change W≤12271442; omega⟩
  ·by_cases split15383745:W≤15383745
   ·by_cases split13567718:W≤13567718
    ·by_cases split12919580:W≤12919580
     ·exact ⟨interval103a,interval103a_ok,rfl,by change 12271443≤W; omega,by change W≤12919580; omega⟩
     ·exact ⟨interval103b,interval103b_ok,rfl,by change 12919581≤W; omega,by change W≤13567718; omega⟩
    ·by_cases split14475732:W≤14475732
     ·exact ⟨interval104a,interval104a_ok,rfl,by change 13567719≤W; omega,by change W≤14475732; omega⟩
     ·exact ⟨interval104b,interval104b_ok,rfl,by change 14475733≤W; omega,by change W≤15383745; omega⟩
   ·by_cases split18249273:W≤18249273
    ·by_cases split16816509:W≤16816509
     ·exact ⟨interval105a,interval105a_ok,rfl,by change 15383746≤W; omega,by change W≤16816509; omega⟩
     ·exact ⟨interval105b,interval105b_ok,rfl,by change 16816510≤W; omega,by change W≤18249273; omega⟩
    ·exact ⟨interval106,interval106_ok,rfl,by change 18249274≤W; omega,by change W≤20693413; omega⟩
 ·by_cases split13198913:W≤13198913
  ·by_cases split11533732:W≤11533732
   ·by_cases split10662181:W≤10662181
    ·by_cases split10049676:W≤10049676
     ·exact ⟨interval107a,interval107a_ok,rfl,by change 9437172≤W; omega,by change W≤10049676; omega⟩
     ·exact ⟨interval107b,interval107b_ok,rfl,by change 10049677≤W; omega,by change W≤10662181; omega⟩
    ·by_cases split11097957:W≤11097957
     ·exact ⟨interval108a,interval108a_ok,rfl,by change 10662182≤W; omega,by change W≤11097957; omega⟩
     ·exact ⟨interval108b,interval108b_ok,rfl,by change 11097958≤W; omega,by change W≤11533732; omega⟩
   ·by_cases split12188701:W≤12188701
    ·by_cases split11861217:W≤11861217
     ·exact ⟨interval109a,interval109a_ok,rfl,by change 11533733≤W; omega,by change W≤11861217; omega⟩
     ·exact ⟨interval109b,interval109b_ok,rfl,by change 11861218≤W; omega,by change W≤12188701; omega⟩
    ·by_cases split12712925:W≤12712925
     ·by_cases split12450813:W≤12450813
      ·exact ⟨interval110a,interval110a_ok,rfl,by change 12188702≤W; omega,by change W≤12450813; omega⟩
      ·exact ⟨interval110b,interval110b_ok,rfl,by change 12450814≤W; omega,by change W≤12712925; omega⟩
     ·by_cases split12955919:W≤12955919
      ·exact ⟨interval111a,interval111a_ok,rfl,by change 12712926≤W; omega,by change W≤12955919; omega⟩
      ·exact ⟨interval111b,interval111b_ok,rfl,by change 12955920≤W; omega,by change W≤13198913; omega⟩
  ·by_cases split14846307:W≤14846307
   ·by_cases split13903445:W≤13903445
    ·by_cases split13551179:W≤13551179
     ·exact ⟨interval112a,interval112a_ok,rfl,by change 13198914≤W; omega,by change W≤13551179; omega⟩
     ·exact ⟨interval112b,interval112b_ok,rfl,by change 13551180≤W; omega,by change W≤13903445; omega⟩
    ·by_cases split14374876:W≤14374876
     ·exact ⟨interval113a,interval113a_ok,rfl,by change 13903446≤W; omega,by change W≤14374876; omega⟩
     ·exact ⟨interval113b,interval113b_ok,rfl,by change 14374877≤W; omega,by change W≤14846307; omega⟩
   ·by_cases split16189660:W≤16189660
    ·by_cases split15517984:W≤15517984
     ·exact ⟨interval114a,interval114a_ok,rfl,by change 14846308≤W; omega,by change W≤15517984; omega⟩
     ·exact ⟨interval114b,interval114b_ok,rfl,by change 15517985≤W; omega,by change W≤16189660; omega⟩
    ·by_cases split18153669:W≤18153669
     ·by_cases split17171665:W≤17171665
      ·exact ⟨interval115a,interval115a_ok,rfl,by change 16189661≤W; omega,by change W≤17171665; omega⟩
      ·exact ⟨interval115b,interval115b_ok,rfl,by change 17171666≤W; omega,by change W≤18153669; omega⟩
     ·exact ⟨interval116,interval116_ok,rfl,by change 18153670≤W; omega,by change W≤20693413; omega⟩
 ·by_cases split13978839:W≤13978839
  ·by_cases split13047604:W≤13047604
   ·by_cases split12189141:W≤12189141
    ·by_cases split11861731:W≤11861731
     ·exact ⟨interval0a,interval0a_ok,rfl,by change 11534322≤W; omega,by change W≤11861731; omega⟩
     ·exact ⟨interval0b,interval0b_ok,rfl,by change 11861732≤W; omega,by change W≤12189141; omega⟩
    ·by_cases split12679897:W≤12679897
     ·by_cases split12434519:W≤12434519
      ·exact ⟨interval1a,interval1a_ok,rfl,by change 12189142≤W; omega,by change W≤12434519; omega⟩
      ·exact ⟨interval1b,interval1b_ok,rfl,by change 12434520≤W; omega,by change W≤12679897; omega⟩
     ·by_cases split12863751:W≤12863751
      ·exact ⟨interval2a,interval2a_ok,rfl,by change 12679898≤W; omega,by change W≤12863751; omega⟩
      ·exact ⟨interval2b,interval2b_ok,rfl,by change 12863752≤W; omega,by change W≤13047604; omega⟩
   ·by_cases split13557388:W≤13557388
    ·by_cases split13331057:W≤13331057
     ·by_cases split13189331:W≤13189331
      ·exact ⟨interval3a,interval3a_ok,rfl,by change 13047605≤W; omega,by change W≤13189331; omega⟩
      ·exact ⟨interval3b,interval3b_ok,rfl,by change 13189332≤W; omega,by change W≤13331057; omega⟩
     ·by_cases split13444223:W≤13444223
      ·exact ⟨interval4a,interval4a_ok,rfl,by change 13331058≤W; omega,by change W≤13444223; omega⟩
      ·exact ⟨interval4b,interval4b_ok,rfl,by change 13444224≤W; omega,by change W≤13557388; omega⟩
    ·by_cases split13754470:W≤13754470
     ·by_cases split13655929:W≤13655929
      ·exact ⟨interval5a,interval5a_ok,rfl,by change 13557389≤W; omega,by change W≤13655929; omega⟩
      ·exact ⟨interval5b,interval5b_ok,rfl,by change 13655930≤W; omega,by change W≤13754470; omega⟩
     ·by_cases split13866655:W≤13866655
      ·exact ⟨interval6a,interval6a_ok,rfl,by change 13754471≤W; omega,by change W≤13866655; omega⟩
      ·exact ⟨interval6b,interval6b_ok,rfl,by change 13866656≤W; omega,by change W≤13978839; omega⟩
  ·by_cases split15071332:W≤15071332
   ·by_cases split14266129:W≤14266129
    ·by_cases split14122484:W≤14122484
     ·exact ⟨interval7a,interval7a_ok,rfl,by change 13978840≤W; omega,by change W≤14122484; omega⟩
     ·exact ⟨interval7b,interval7b_ok,rfl,by change 14122485≤W; omega,by change W≤14266129; omega⟩
    ·by_cases split14630069:W≤14630069
     ·by_cases split14448099:W≤14448099
      ·exact ⟨interval8a,interval8a_ok,rfl,by change 14266130≤W; omega,by change W≤14448099; omega⟩
      ·exact ⟨interval8b,interval8b_ok,rfl,by change 14448100≤W; omega,by change W≤14630069; omega⟩
     ·by_cases split14850701:W≤14850701
      ·exact ⟨interval9a,interval9a_ok,rfl,by change 14630070≤W; omega,by change W≤14850701; omega⟩
      ·exact ⟨interval9b,interval9b_ok,rfl,by change 14850702≤W; omega,by change W≤15071332; omega⟩
   ·by_cases split16677897:W≤16677897
    ·by_cases split15712235:W≤15712235
     ·by_cases split15391784:W≤15391784
      ·exact ⟨interval10a,interval10a_ok,rfl,by change 15071333≤W; omega,by change W≤15391784; omega⟩
      ·exact ⟨interval10b,interval10b_ok,rfl,by change 15391785≤W; omega,by change W≤15712235; omega⟩
     ·by_cases split16195066:W≤16195066
      ·exact ⟨interval11a,interval11a_ok,rfl,by change 15712236≤W; omega,by change W≤16195066; omega⟩
      ·exact ⟨interval11b,interval11b_ok,rfl,by change 16195067≤W; omega,by change W≤16677897; omega⟩
    ·by_cases split18024482:W≤18024482
     ·by_cases split17351190:W≤17351190
      ·exact ⟨interval12a,interval12a_ok,rfl,by change 16677898≤W; omega,by change W≤17351190; omega⟩
      ·exact ⟨interval12b,interval12b_ok,rfl,by change 17351191≤W; omega,by change W≤18024482; omega⟩
     ·exact ⟨interval13,interval13_ok,rfl,by change 18024483≤W; omega,by change W≤20693413; omega⟩
 ·by_cases split14276981:W≤14276981
  ·by_cases split14109015:W≤14109015
   ·by_cases split14010596:W≤14010596
    ·by_cases split13857613:W≤13857613
     ·by_cases split13760754:W≤13760754
      ·by_cases split13701716:W≤13701716
       ·by_cases split13666594:W≤13666594
        ·exact ⟨interval14a,interval14a_ok,rfl,by change 13631472≤W; omega,by change W≤13666594; omega⟩
        ·exact ⟨interval14b,interval14b_ok,rfl,by change 13666595≤W; omega,by change W≤13701716; omega⟩
       ·by_cases split13731235:W≤13731235
        ·exact ⟨interval15a,interval15a_ok,rfl,by change 13701717≤W; omega,by change W≤13731235; omega⟩
        ·exact ⟨interval15b,interval15b_ok,rfl,by change 13731236≤W; omega,by change W≤13760754; omega⟩
      ·by_cases split13812412:W≤13812412
       ·by_cases split13786583:W≤13786583
        ·exact ⟨interval16a,interval16a_ok,rfl,by change 13760755≤W; omega,by change W≤13786583; omega⟩
        ·exact ⟨interval16b,interval16b_ok,rfl,by change 13786584≤W; omega,by change W≤13812412; omega⟩
       ·by_cases split13835013:W≤13835013
        ·exact ⟨interval17a,interval17a_ok,rfl,by change 13812413≤W; omega,by change W≤13835013; omega⟩
        ·exact ⟨interval17b,interval17b_ok,rfl,by change 13835014≤W; omega,by change W≤13857613; omega⟩
     ·by_cases split13931771:W≤13931771
      ·by_cases split13897164:W≤13897164
       ·by_cases split13877389:W≤13877389
        ·exact ⟨interval18a,interval18a_ok,rfl,by change 13857614≤W; omega,by change W≤13877389; omega⟩
        ·exact ⟨interval18b,interval18b_ok,rfl,by change 13877390≤W; omega,by change W≤13897164; omega⟩
       ·by_cases split13914468:W≤13914468
        ·exact ⟨interval19a,interval19a_ok,rfl,by change 13897165≤W; omega,by change W≤13914468; omega⟩
        ·by_cases split13923120:W≤13923120
         ·exact ⟨interval19ba,interval19ba_ok,rfl,by change 13914469≤W; omega,by change W≤13923120; omega⟩
         ·exact ⟨interval19bb,interval19bb_ok,rfl,by change 13923121≤W; omega,by change W≤13931771; omega⟩
      ·by_cases split13961622:W≤13961622
       ·by_cases split13946697:W≤13946697
        ·by_cases split13939234:W≤13939234
         ·exact ⟨interval20aa,interval20aa_ok,rfl,by change 13931772≤W; omega,by change W≤13939234; omega⟩
         ·exact ⟨interval20ab,interval20ab_ok,rfl,by change 13939235≤W; omega,by change W≤13946697; omega⟩
        ·by_cases split13954160:W≤13954160
         ·exact ⟨interval20ba,interval20ba_ok,rfl,by change 13946698≤W; omega,by change W≤13954160; omega⟩
         ·exact ⟨interval20bb,interval20bb_ok,rfl,by change 13954161≤W; omega,by change W≤13961622; omega⟩
       ·by_cases split13987741:W≤13987741
        ·by_cases split13974682:W≤13974682
         ·by_cases split13968152:W≤13968152
          ·exact ⟨interval21aa,interval21aa_ok,rfl,by change 13961623≤W; omega,by change W≤13968152; omega⟩
          ·exact ⟨interval21ab,interval21ab_ok,rfl,by change 13968153≤W; omega,by change W≤13974682; omega⟩
         ·by_cases split13981212:W≤13981212
          ·exact ⟨interval21ba,interval21ba_ok,rfl,by change 13974683≤W; omega,by change W≤13981212; omega⟩
          ·exact ⟨interval21bb,interval21bb_ok,rfl,by change 13981213≤W; omega,by change W≤13987741; omega⟩
        ·by_cases split13999169:W≤13999169
         ·by_cases split13993455:W≤13993455
          ·exact ⟨interval22aa,interval22aa_ok,rfl,by change 13987742≤W; omega,by change W≤13993455; omega⟩
          ·by_cases split13996312:W≤13996312
           ·exact ⟨interval22aba,interval22aba_ok,rfl,by change 13993456≤W; omega,by change W≤13996312; omega⟩
           ·exact ⟨interval22abb,interval22abb_ok,rfl,by change 13996313≤W; omega,by change W≤13999169; omega⟩
         ·by_cases split14004883:W≤14004883
          ·by_cases split14002026:W≤14002026
           ·exact ⟨interval22baa,interval22baa_ok,rfl,by change 13999170≤W; omega,by change W≤14002026; omega⟩
           ·exact ⟨interval22bab,interval22bab_ok,rfl,by change 14002027≤W; omega,by change W≤14004883; omega⟩
          ·by_cases split14007740:W≤14007740
           ·exact ⟨interval22bba,interval22bba_ok,rfl,by change 14004884≤W; omega,by change W≤14007740; omega⟩
           ·exact ⟨interval22bbb,interval22bbb_ok,rfl,by change 14007741≤W; omega,by change W≤14010596; omega⟩
    ·by_cases split14068838:W≤14068838
     ·by_cases split14047132:W≤14047132
      ·by_cases split14030593:W≤14030593
       ·by_cases split14020595:W≤14020595
        ·by_cases split14015596:W≤14015596
         ·by_cases split14013096:W≤14013096
          ·exact ⟨interval23aaa,interval23aaa_ok,rfl,by change 14010597≤W; omega,by change W≤14013096; omega⟩
          ·exact ⟨interval23aab,interval23aab_ok,rfl,by change 14013097≤W; omega,by change W≤14015596; omega⟩
         ·by_cases split14018096:W≤14018096
          ·exact ⟨interval23aba,interval23aba_ok,rfl,by change 14015597≤W; omega,by change W≤14018096; omega⟩
          ·exact ⟨interval23abb,interval23abb_ok,rfl,by change 14018097≤W; omega,by change W≤14020595; omega⟩
        ·by_cases split14025594:W≤14025594
         ·by_cases split14023095:W≤14023095
          ·exact ⟨interval23baa,interval23baa_ok,rfl,by change 14020596≤W; omega,by change W≤14023095; omega⟩
          ·exact ⟨interval23bab,interval23bab_ok,rfl,by change 14023096≤W; omega,by change W≤14025594; omega⟩
         ·exact ⟨interval23bb,interval23bb_ok,rfl,by change 14025595≤W; omega,by change W≤14030593; omega⟩
       ·by_cases split14038863:W≤14038863
        ·by_cases split14034728:W≤14034728
         ·exact ⟨interval24aa,interval24aa_ok,rfl,by change 14030594≤W; omega,by change W≤14034728; omega⟩
         ·exact ⟨interval24ab,interval24ab_ok,rfl,by change 14034729≤W; omega,by change W≤14038863; omega⟩
        ·by_cases split14042998:W≤14042998
         ·exact ⟨interval24ba,interval24ba_ok,rfl,by change 14038864≤W; omega,by change W≤14042998; omega⟩
         ·exact ⟨interval24bb,interval24bb_ok,rfl,by change 14042999≤W; omega,by change W≤14047132; omega⟩
      ·by_cases split14059535:W≤14059535
       ·by_cases split14053334:W≤14053334
        ·exact ⟨interval25a,interval25a_ok,rfl,by change 14047133≤W; omega,by change W≤14053334; omega⟩
        ·exact ⟨interval25b,interval25b_ok,rfl,by change 14053335≤W; omega,by change W≤14059535; omega⟩
       ·by_cases split14064187:W≤14064187
        ·exact ⟨interval26a,interval26a_ok,rfl,by change 14059536≤W; omega,by change W≤14064187; omega⟩
        ·exact ⟨interval26b,interval26b_ok,rfl,by change 14064188≤W; omega,by change W≤14068838; omega⟩
     ·by_cases split14084368:W≤14084368
      ·by_cases split14076515:W≤14076515
       ·by_cases split14072677:W≤14072677
        ·exact ⟨interval27a,interval27a_ok,rfl,by change 14068839≤W; omega,by change W≤14072677; omega⟩
        ·exact ⟨interval27b,interval27b_ok,rfl,by change 14072678≤W; omega,by change W≤14076515; omega⟩
       ·by_cases split14080442:W≤14080442
        ·exact ⟨interval28a,interval28a_ok,rfl,by change 14076516≤W; omega,by change W≤14080442; omega⟩
        ·exact ⟨interval28b,interval28b_ok,rfl,by change 14080443≤W; omega,by change W≤14084368; omega⟩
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
        ·by_cases split14865961:W≤14865961
         ·exact ⟨interval75a,interval75a_ok,rfl,by change 14831120≤W; omega,by change W≤14865961; omega⟩
         ·exact ⟨interval75b,interval75b_ok,rfl,by change 14865962≤W; omega,by change W≤14900802; omega⟩
        ·by_cases split14944937:W≤14944937
         ·exact ⟨interval76a,interval76a_ok,rfl,by change 14900803≤W; omega,by change W≤14944937; omega⟩
         ·exact ⟨interval76b,interval76b_ok,rfl,by change 14944938≤W; omega,by change W≤14989071; omega⟩
    ·by_cases split15858763:W≤15858763
     ·by_cases split15300738:W≤15300738
      ·by_cases split15116034:W≤15116034
       ·by_cases split15052553:W≤15052553
        ·exact ⟨interval77a,interval77a_ok,rfl,by change 14989072≤W; omega,by change W≤15052553; omega⟩
        ·exact ⟨interval77b,interval77b_ok,rfl,by change 15052554≤W; omega,by change W≤15116034; omega⟩
       ·by_cases split15208386:W≤15208386
        ·exact ⟨interval78a,interval78a_ok,rfl,by change 15116035≤W; omega,by change W≤15208386; omega⟩
        ·exact ⟨interval78b,interval78b_ok,rfl,by change 15208387≤W; omega,by change W≤15300738; omega⟩
      ·by_cases split15556655:W≤15556655
       ·by_cases split15428697:W≤15428697
        ·exact ⟨interval79a,interval79a_ok,rfl,by change 15300739≤W; omega,by change W≤15428697; omega⟩
        ·exact ⟨interval79b,interval79b_ok,rfl,by change 15428698≤W; omega,by change W≤15556655; omega⟩
       ·by_cases split15707709:W≤15707709
        ·exact ⟨interval80a,interval80a_ok,rfl,by change 15556656≤W; omega,by change W≤15707709; omega⟩
        ·exact ⟨interval80b,interval80b_ok,rfl,by change 15707710≤W; omega,by change W≤15858763; omega⟩
     ·by_cases split16887726:W≤16887726
      ·by_cases split16271153:W≤16271153
       ·by_cases split16064958:W≤16064958
        ·exact ⟨interval81a,interval81a_ok,rfl,by change 15858764≤W; omega,by change W≤16064958; omega⟩
        ·exact ⟨interval81b,interval81b_ok,rfl,by change 16064959≤W; omega,by change W≤16271153; omega⟩
       ·by_cases split16579440:W≤16579440
        ·exact ⟨interval82a,interval82a_ok,rfl,by change 16271154≤W; omega,by change W≤16579440; omega⟩
        ·exact ⟨interval82b,interval82b_ok,rfl,by change 16579441≤W; omega,by change W≤16887726; omega⟩
      ·by_cases split17647309:W≤17647309
       ·exact ⟨interval83,interval83_ok,rfl,by change 16887727≤W; omega,by change W≤17647309; omega⟩
       ·by_cases split19777208:W≤19777208
        ·by_cases split18712259:W≤18712259
         ·exact ⟨interval84a,interval84a_ok,rfl,by change 17647310≤W; omega,by change W≤18712259; omega⟩
         ·exact ⟨interval84b,interval84b_ok,rfl,by change 18712260≤W; omega,by change W≤19777208; omega⟩
        ·exact ⟨interval85,interval85_ok,rfl,by change 19777209≤W; omega,by change W≤20693413; omega⟩
 ·by_cases split16481219:W≤16481219
  ·by_cases split16071684:W≤16071684
   ·by_cases split15834387:W≤15834387
    ·by_cases split15781504:W≤15781504
     ·exact ⟨interval117a,interval117a_ok,rfl,by change 15728622≤W; omega,by change W≤15781504; omega⟩
     ·exact ⟨interval117b,interval117b_ok,rfl,by change 15781505≤W; omega,by change W≤15834387; omega⟩
    ·by_cases split15948675:W≤15948675
     ·by_cases split15891531:W≤15891531
      ·exact ⟨interval118a,interval118a_ok,rfl,by change 15834388≤W; omega,by change W≤15891531; omega⟩
      ·exact ⟨interval118b,interval118b_ok,rfl,by change 15891532≤W; omega,by change W≤15948675; omega⟩
     ·by_cases split16010180:W≤16010180
      ·exact ⟨interval119a,interval119a_ok,rfl,by change 15948676≤W; omega,by change W≤16010180; omega⟩
      ·exact ⟨interval119b,interval119b_ok,rfl,by change 16010181≤W; omega,by change W≤16071684; omega⟩
   ·by_cases split16207058:W≤16207058
    ·by_cases split16139371:W≤16139371
     ·exact ⟨interval120a,interval120a_ok,rfl,by change 16071685≤W; omega,by change W≤16139371; omega⟩
     ·exact ⟨interval120b,interval120b_ok,rfl,by change 16139372≤W; omega,by change W≤16207058; omega⟩
    ·by_cases split16345780:W≤16345780
     ·by_cases split16276419:W≤16276419
      ·exact ⟨interval121a,interval121a_ok,rfl,by change 16207059≤W; omega,by change W≤16276419; omega⟩
      ·exact ⟨interval121b,interval121b_ok,rfl,by change 16276420≤W; omega,by change W≤16345780; omega⟩
     ·by_cases split16413500:W≤16413500
      ·exact ⟨interval122a,interval122a_ok,rfl,by change 16345781≤W; omega,by change W≤16413500; omega⟩
      ·exact ⟨interval122b,interval122b_ok,rfl,by change 16413501≤W; omega,by change W≤16481219; omega⟩
  ·by_cases split17094216:W≤17094216
   ·by_cases split16628108:W≤16628108
    ·by_cases split16554664:W≤16554664
     ·exact ⟨interval123a,interval123a_ok,rfl,by change 16481220≤W; omega,by change W≤16554664; omega⟩
     ·exact ⟨interval123b,interval123b_ok,rfl,by change 16554665≤W; omega,by change W≤16628108; omega⟩
    ·by_cases split16823924:W≤16823924
     ·by_cases split16726016:W≤16726016
      ·exact ⟨interval124a,interval124a_ok,rfl,by change 16628109≤W; omega,by change W≤16726016; omega⟩
      ·exact ⟨interval124b,interval124b_ok,rfl,by change 16726017≤W; omega,by change W≤16823924; omega⟩
     ·exact ⟨interval125,interval125_ok,rfl,by change 16823925≤W; omega,by change W≤17094216; omega⟩
   ·by_cases split17647855:W≤17647855
    ·exact ⟨interval126,interval126_ok,rfl,by change 17094217≤W; omega,by change W≤17647855; omega⟩
    ·by_cases split19161701:W≤19161701
     ·by_cases split18404778:W≤18404778
      ·exact ⟨interval127a,interval127a_ok,rfl,by change 17647856≤W; omega,by change W≤18404778; omega⟩
      ·exact ⟨interval127b,interval127b_ok,rfl,by change 18404779≤W; omega,by change W≤19161701; omega⟩
     ·exact ⟨interval128,interval128_ok,rfl,by change 19161702≤W; omega,by change W≤20693413; omega⟩
 ·by_cases split19014134:W≤19014134
  ·by_cases split18419953:W≤18419953
   ·exact ⟨interval129a,interval129a_ok,rfl,by change 17825772≤W; omega,by change W≤18419953; omega⟩
   ·exact ⟨interval129b,interval129b_ok,rfl,by change 18419954≤W; omega,by change W≤19014134; omega⟩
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
private theorem fee60 (t:Ticket) (k H:ℕ) (ht:H≤t.height) (hh:H≤471):
 localSize (t.mu k) t.s 1 t.height-localSize (t.mu k-k) (t.s-3) 1 (t.height-H) ≤
 (t.orderCost k:ℤ)+(rankKerD t.m t.s:ℤ)*((471+t.s+2*t.m+1:ℕ):ℤ):=by
 let μ:=t.mu k
 let a:=rankKerD (μ-k) (t.s-3)
 have μmax:μ≤t.m:=Nat.sub_le _ _
 have rle:a≤rankKerD μ t.s:=
  (rankKerD_mono_left _ (Nat.sub_le _ _)).trans (rankKerD_mono_right _ (Nat.sub_le _ _))
 have le:rankKerD μ t.s≤rankKerD t.m t.s:=rankKerD_mono_left _ μmax
 have pow:localMoment (μ-k) (t.s-3)+a*H≤rankKerD t.m t.s*(471+t.s+2*t.m):=by
  have h₁:t.s-3+2*(μ-k)+H≤471+t.s+2*t.m:=by omega
  have h₂:=Nat.mul_le_mul (rle.trans le) h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right (local_cost _ _) _).trans h₂
 have q:(t.orderCost k:ℤ)=(t.height:ℤ)*((rankKerD μ t.s:ℤ)-a):=by
  rw[Ticket.orderCost,←fmR_eq,←fmR_eq,Nat.cast_mul,Nat.cast_sub rle]
 have lc:(localMoment (μ-k) (t.s-3):ℤ)+a*H≤
  (rankKerD t.m t.s:ℤ)*((471+t.s+2*t.m:ℕ):ℤ):=by exact_mod_cast pow
 have nn:(0:ℤ)≤localMoment μ t.s:=Int.natCast_nonneg _
 have na:(0:ℤ)≤a:=by positivity
 have rat:(rankKerD μ t.s:ℤ)≤rankKerD t.m t.s:=by exact_mod_cast le
 change localSize μ t.s 1 t.height-localSize (μ-k) (t.s-3) 1 (t.height-H)≤_
 unfold localSize
 rw[q,Nat.cast_sub ht,Nat.cast_add (471+t.s+2*t.m) 1]
 simp only[Nat.cast_one,one_mul]
 dsimp only[a] at lc na ⊢
 nlinarith only[lc,nn,na,rat]
private theorem budget60 {ι:Type*} [Fintype ι] (t:Ticket) {lower W H:ℕ} (k:ι→ℕ)
 (hlo:lower≤W) (hN:Fintype.card ι=N) (ht:H≤t.height) (hh:H≤471)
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
  (hW:wdeg wY F=W) (hZ:wYZ 1 F≤468)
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
 have seed:H≤471:=by have h:=at_most_input 1 F;dsimp[H];omega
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
  exact degZ_resultant_le F G 3 t.s 471 t.height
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
  have pt (i:Idx):t.demand≤2*μ i+t.tilt*cubicMultiplicity (k i):=by
   have mo:cubicMultiplicity (min (k i) t.m)≤cubicMultiplicity (k i):=
    max_le_max (min_le_left _ _) (by omega)
   have:=Nat.mul_le_mul_left t.tilt mo
   unfold μ Ticket.mu Ticket.demand
   omega
  have pts:=Finset.sum_le_sum (s:=S) (fun i _=>pt i)
  simp only[Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum] at pts
  simp only[Nat.cast_id] at pts
  rw[Nat.mul_comm S.card] at pts
  have aa:=Nat.mul_le_mul_left t.demand many
  have bb:=Nat.mul_le_mul_left t.tilt (gap.trans (Nat.sub_le_sub_right hhi (3*(wY-1))))
  rw[←Finset.mul_sum]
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
  (hdeg:F.natDegree=3) (hW:wdeg wY F≤20693413) (hZ:wYZ 1 F≤130)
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
 have hheight: ∀ j i,((f3.coeff j).coeff i).natDegree≤130:=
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
  refine (card_le_of_biPoly_pow u₀ u₁ 1 le_rfl f3 16 130 hf3 hdeg3 hheight S_f3 P Az
   (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).1) (fun z hz=> (Finset.mem_filter.mp hz).2)
   (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.1)
   (fun z hz i hi=> by simpa only [pow_one] using liftMatch z (Finset.mem_filter.mp hz).1 i hi)
   (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.2)).trans ?_
  unfold arklibBoundPowQ;norm_num[N,wY,A]
 have hsd3:S_d3.card≤130:=card_evalZBiPoly_good_deg_le f3 hf3 hheight S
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
   obtain ⟨R,ne,deg,high,van⟩:=cubicRecovery60 u₀ u₁ f F hF hirr hdeg rfl (hZ.trans (by decide)) k hk c t ht'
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
 have hs3n:S_f3.card≤99999999532:=by exact_mod_cast hs3
 have hcleann:clean.card≤quotCap:=by exact_mod_cast hclean
 unfold quotCap at hcleann
 omega
