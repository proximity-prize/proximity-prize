import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.GroupOfCubicMiss45
import ProximityPrize.SubmissionBinaryLower.TotalDegreeColumns6407
set_option linter.all false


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
abbrev A:ℕ:=1477620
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
def Interval.fitCost (c:Interval) (k:ℕ):ℤ:=
 -(c.fit:ℤ)+(c.mult:ℤ)*cubicMultiplicity k
def Interval.missCost (c:Interval) (k:ℕ):ℤ:=
 (c.mult:ℤ) * ↑(leadingMultiplicity c.b k)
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
 -(c.fit:ℤ)*A+(c.mult:ℤ)*(c.upper-3*(wY-1):ℕ) +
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
  (hmult:(∑ i,if i∈fit then cubicMultiplicity (k i) else leadingMultiplicity c.b (k i))≤c.upper-3*(wY-1))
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

def row65_0:Interval:=⟨0,3145722,5339183,0,810109655999999872,0,-7290986904000000256,[⟨16,5,0,11251523,47283839,0,1000000000⟩]⟩
theorem row65_0_ok:row65_0.valid:=by decide +kernel
def row65_1:Interval:=⟨0,5339184,7532644,0,439999740999999360,0,-7415605391000001920,[⟨16,4,0,10731701,47283839,0,1000000000⟩]⟩
theorem row65_1_ok:row65_1.valid:=by decide +kernel
def row65_2:Interval:=⟨0,7532645,8629375,0,678699414000000384,0,-6665436035999999232,[⟨16,5,0,10129842,47283839,0,1000000000⟩]⟩
theorem row65_2_ok:row65_2.valid:=by decide +kernel
def row65_3:Interval:=⟨0,8629376,9726106,0,304537644999999936,0,-7525026970000000320,[⟨16,5,0,9823795,47283839,0,1000000000⟩]⟩
theorem row65_3_ok:row65_3.valid:=by decide +kernel
def row65_4:Interval:=⟨0,9726107,11919567,0,285557305999999840,0,-7056028916000000800,[⟨16,5,0,9211526,47283839,0,1000000000⟩]⟩
theorem row65_4_ok:row65_4.valid:=by decide +kernel
def row65_5:Interval:=⟨0,11919568,14113029,0,248451400500000480,0,-6786646150499997600,[⟨16,5,0,8717593,47283839,0,1000000000⟩]⟩
theorem row65_5_ok:row65_5.valid:=by decide +kernel
def row65_6:Interval:=⟨0,14113030,16306490,0,234613083000000160,0,-6408641582999999200,[⟨16,5,0,8232038,47283839,0,1000000000⟩]⟩
theorem row65_6_ok:row65_6.valid:=by decide +kernel
def row65_7:Interval:=⟨0,16306491,20693413,0,194351014000000000,0,-5950131044000000000,[⟨16,5,0,7475039,47283839,0,1000000000⟩]⟩
theorem row65_7_ok:row65_7.valid:=by decide +kernel
def row65_8:Interval:=⟨1,5242872,7174189,0,0,762609960000009728,-7626099600000000000,[⟨16,5,0,10591805,47283839,0,1000000000⟩]⟩
theorem row65_8_ok:row65_8.valid:=by decide +kernel
def row65_9:Interval:=⟨1,7174190,8139848,0,0,687263756000003456,-7436809299999996544,[⟨16,5,0,10257668,47283839,0,1000000000⟩]⟩
theorem row65_9_ok:row65_9.valid:=by decide +kernel
def row65_10:Interval:=⟨1,8139849,9105507,0,0,670345921000022784,-7253743174999977216,[⟨16,5,0,10005163,47283839,0,1000000000⟩]⟩
theorem row65_10_ok:row65_10.valid:=by decide +kernel
def row65_11:Interval:=⟨1,9105508,10071166,0,0,601802504000000512,-7134271619999998976,[⟨16,5,0,9706492,47283839,0,1000000000⟩]⟩
theorem row65_11_ok:row65_11.valid:=by decide +kernel
def row65_12:Interval:=⟨1,10071167,11036825,587765828000000640,293882914000001344,0,-7849517831999996608,[⟨16,5,0,9480094,47283839,0,1000000000⟩]⟩
theorem row65_12_ok:row65_12.valid:=by decide +kernel
def row65_13:Interval:=⟨1,11036826,12002484,571114611999999936,285557305999999904,0,-7627143528000000416,[⟨16,5,0,9211526,47283839,0,1000000000⟩]⟩
theorem row65_13_ok:row65_13.valid:=by decide +kernel
def row65_14:Interval:=⟨1,12002485,12968142,510592092000003904,255296046000001600,0,-7484205137999995904,[⟨16,5,0,8957756,47283839,0,1000000000⟩]⟩
theorem row65_14_ok:row65_14.valid:=by decide +kernel
def row65_15:Interval:=⟨1,12968143,14899460,486468779999997056,243234389999999488,0,-7130608170000002560,[⟨16,5,0,8534540,47283839,0,1000000000⟩]⟩
theorem row65_15_ok:row65_15.valid:=by decide +kernel
def row65_16:Interval:=⟨1,14899461,16830778,423774416000001344,211887208000000256,0,-6910782783999999552,[⟨16,5,0,8149508,47283839,0,1000000000⟩]⟩
theorem row65_16_ok:row65_16.valid:=by decide +kernel
def row65_17:Interval:=⟨1,16830779,20693413,388702027999990080,194351013999992640,0,-6338833072000056320,[⟨16,5,0,7475039,47283839,0,1000000000⟩]⟩
theorem row65_17_ok:row65_17.valid:=by decide +kernel
def row65_18:Interval:=⟨2,7340022,9009195,0,0,425941907000000384,-8030563271000000000,[⟨16,4,0,10388827,47283839,0,1000000000⟩]⟩
theorem row65_18_ok:row65_18.valid:=by decide +kernel
def row65_19:Interval:=⟨2,9009196,9843782,0,0,605417042000000128,-7782538426999999872,[⟨16,5,0,9764791,47283839,0,1000000000⟩]⟩
theorem row65_19_ok:row65_19.valid:=by decide +kernel
def row65_20:Interval:=⟨2,9843783,10678369,0,0,591213213999999360,-7599950509000001280,[⟨16,5,0,9535697,47283839,0,1000000000⟩]⟩
theorem row65_20_ok:row65_20.valid:=by decide +kernel
def row65_21:Interval:=⟨2,10678370,11512956,45373154999972960,15124384999978258,75621924999996448,-4476817960000088774,[⟨10,3,0,15124385,29552399,0,1000000000⟩]⟩
theorem row65_21_ok:row65_21.valid:=by decide +kernel
def row65_22:Interval:=⟨2,11512957,12347543,193025781000000896,51968479500000528,0,-4506409579499999312,[⟨10,3,0,14848137,29552399,0,1000000000⟩]⟩
theorem row65_22_ok:row65_22.valid:=by decide +kernel
def row65_23:Interval:=⟨2,12347544,13182130,1015588493999984384,253897123499994816,0,-7950988867500020672,[⟨16,5,0,8908671,47283839,0,1000000000⟩]⟩
theorem row65_23_ok:row65_23.valid:=by decide +kernel
def row65_24:Interval:=⟨2,13182131,14016717,993805602000003840,248451400500000544,0,-7780451752500001120,[⟨16,5,0,8717593,47283839,0,1000000000⟩]⟩
theorem row65_24_ok:row65_24.valid:=by decide +kernel
def row65_25:Interval:=⟨2,14016718,15685891,823871460000007424,205967865000002624,0,-6998525114999992128,[⟨15,5,0,8764590,44328599,0,1000000000⟩]⟩
theorem row65_25_ok:row65_25.valid:=by decide +kernel
def row65_26:Interval:=⟨2,15685892,17355065,834992080000002176,208748020000000352,0,-7225892999999999712,[⟨16,5,0,8028770,47283839,0,1000000000⟩]⟩
theorem row65_26_ok:row65_26.valid:=by decide +kernel
def row65_27:Interval:=⟨2,17355066,20693413,151241216000000416,37810303999999936,0,-2900590464000001120,[⟨8,5,0,10802944,23641919,0,1000000000⟩]⟩
theorem row65_27_ok:row65_27.valid:=by decide +kernel
def row65_28:Interval:=⟨3,9437172,10140687,2832,0,601802504000002176,-8337876628000002832,[⟨16,5,0,9706492,47283839,0,1000000000⟩]⟩
theorem row65_28_ok:row65_28.valid:=by decide +kernel
def row65_29:Interval:=⟨3,10140688,10844202,0,0,591213214000002816,-8191163723000000000,[⟨16,5,0,9535697,47283839,0,1000000000⟩]⟩
theorem row65_29_ok:row65_29.valid:=by decide +kernel
def row65_30:Interval:=⟨3,10844203,11547717,0,0,104473447999998080,-5667684554000003840,[⟨12,3,0,13059181,35462879,0,1000000000⟩]⟩
theorem row65_30_ok:row65_30.valid:=by decide +kernel
def row65_31:Interval:=⟨3,11547718,11899475,0,0,525056982000003584,-7958758463999996416,[⟨16,5,0,9211526,47283839,0,1000000000⟩]⟩
theorem row65_31_ok:row65_31.valid:=by decide +kernel
def row65_32:Interval:=⟨3,11899476,12251232,0,0,522098853000001024,-7913919455999998976,[⟨16,5,0,9159629,47283839,0,1000000000⟩]⟩
theorem row65_32_ok:row65_32.valid:=by decide +kernel
def row65_33:Interval:=⟨3,12251233,12602990,63759509999988304,12751901999997540,76511412000002512,-5559829272000000500,[⟨12,3,0,12751902,35462879,0,1000000000⟩]⟩
theorem row65_33_ok:row65_33.valid:=by decide +kernel
def row65_34:Interval:=⟨3,12602991,12954747,72908994999862208,14581798999972318,58327196000051928,-4432866895999952126,[⟨10,3,0,14581799,29552399,0,1000000000⟩]⟩
theorem row65_34_ok:row65_34.valid:=by decide +kernel
def row65_35:Interval:=⟨3,12954748,13306505,245687094000009920,43356546000014136,0,-4480176419999957592,[⟨10,3,0,14452182,29552399,0,1000000000⟩]⟩
theorem row65_35_ok:row65_35.valid:=by decide +kernel
def row65_36:Interval:=⟨3,13306506,13658262,763747115999996672,133077149000003200,0,-5791748962999990400,[⟨12,4,0,11571926,35462879,0,1000000000⟩]⟩
theorem row65_36_ok:row65_36.valid:=by decide +kernel
def row65_37:Interval:=⟨3,13658263,14361777,211741390000001216,37810962500001096,0,-3803782827499996712,[⟨9,3,0,15124385,26597159,0,1000000000⟩]⟩
theorem row65_37_ok:row65_37.valid:=by decide +kernel
def row65_38:Interval:=⟨3,14361778,15065292,789248475000011776,136803069000002272,0,-6135091479000000416,[⟨13,4,0,10523313,38418119,0,1000000000⟩]⟩
theorem row65_38_ok:row65_38.valid:=by decide +kernel
def row65_39:Interval:=⟨3,15065293,15768808,1229180612999998720,204863435499999616,0,-7370724881500002176,[⟨15,5,0,8717593,44328599,0,1000000000⟩]⟩
theorem row65_39_ok:row65_39.valid:=by decide +kernel
def row65_40:Interval:=⟨3,15768809,16472323,1284197928000007424,214032988000001344,0,-7836900175999998016,[⟨16,5,0,8232038,47283839,0,1000000000⟩]⟩
theorem row65_40_ok:row65_40.valid:=by decide +kernel
def row65_41:Interval:=⟨3,16472324,17879353,1166624553000000512,194437425499999808,0,-6995610351500002240,[⟨15,5,0,8273933,44328599,0,1000000000⟩]⟩
theorem row65_41_ok:row65_41.valid:=by decide +kernel
def row65_42:Interval:=⟨3,17879354,20693413,77730335999999952,12955055999999976,0,-2422595472000000216,[⟨7,4,0,12955056,20686679,0,1000000000⟩]⟩
theorem row65_42_ok:row65_42.valid:=by decide +kernel
def row65_43:Interval:=⟨4,11534322,12106765,0,0,102821672000000144,-5680897378000000000,[⟨12,3,0,12852709,35462879,0,1000000000⟩]⟩
theorem row65_43_ok:row65_43.valid:=by decide +kernel
def row65_44:Interval:=⟨4,12106766,12392987,0,0,519173783999995008,-8388755352000004992,[⟨16,5,0,9108312,47283839,0,1000000000⟩]⟩
theorem row65_44_ok:row65_44.valid:=by decide +kernel
def row65_45:Interval:=⟨4,12392988,12679208,0,0,290530655999997696,-6402848688000002304,[⟨13,4,0,11174256,38418119,0,1000000000⟩]⟩
theorem row65_45_ok:row65_45.valid:=by decide +kernel
def row65_46:Interval:=⟨4,12679209,12965430,0,0,87490794000006656,-4491194092000000000,[⟨10,3,0,14581799,29552399,0,1000000000⟩]⟩
theorem row65_46_ok:row65_46.valid:=by decide +kernel
def row65_47:Interval:=⟨4,12965431,13108541,0,0,86713091999996752,-4451272056000003248,[⟨10,3,0,14452182,29552399,0,1000000000⟩]⟩
theorem row65_47_ok:row65_47.valid:=by decide +kernel
def row65_48:Interval:=⟨4,13108542,13251651,86713091999995952,14452181999999360,57808728000001648,-4465724237999999152,[⟨10,3,0,14452182,29552399,0,1000000000⟩]⟩
theorem row65_48_ok:row65_48.valid:=by decide +kernel
def row65_49:Interval:=⟨4,13251652,13394762,86713091999995216,14452181999999188,57808728000001400,-4465724237999999500,[⟨10,3,0,14452182,29552399,0,1000000000⟩]⟩
theorem row65_49_ok:row65_49.valid:=by decide +kernel
def row65_50:Interval:=⟨4,13394763,13537873,85949088000034944,14324848000005834,57299391999989576,-4426378032000009180,[⟨10,3,0,14324848,29552399,0,1000000000⟩]⟩
theorem row65_50_ok:row65_50.valid:=by decide +kernel
def row65_51:Interval:=⟨4,13537874,13680984,92466641999971296,15411106999996122,46233321000003960,-3868187856999999918,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_51_ok:row65_51.valid:=by decide +kernel
def row65_52:Interval:=⟨4,13680985,13824094,200344391000040480,30822214000007032,15411106999992206,-3899010071000005320,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_52_ok:row65_52.valid:=by decide +kernel
def row65_53:Interval:=⟨4,13824095,13967205,198463199999932288,30532799999985212,15266400000009444,-3862399200000026360,[⟨9,3,0,15266400,26597159,0,1000000000⟩]⟩
theorem row65_53_ok:row65_53.valid:=by decide +kernel
def row65_54:Interval:=⟨4,13967206,14110316,216268810386500256,33286590816008800,0,-3883811715328047570,[⟨9,3,0,15266400,26597159,0,985483599⟩,⟨13,5,1,12954990,25975905,0,14516401⟩]⟩
theorem row65_54_ok:row65_54.valid:=by decide +kernel
def row65_55:Interval:=⟨4,14110317,14253427,216268810386504128,33286590816009008,0,-3883811715328046946,[⟨9,3,0,15266400,26597159,0,985483599⟩,⟨13,5,1,12954990,25832794,0,14516401⟩]⟩
theorem row65_55_ok:row65_55.valid:=by decide +kernel
def row65_56:Interval:=⟨4,14253428,14396538,214261359719604352,32977617974236040,0,-3847761392546681334,[⟨9,3,0,15124385,26597159,0,985503746⟩,⟨13,5,1,12852577,25689683,0,14496254⟩]⟩
theorem row65_56_ok:row65_56.valid:=by decide +kernel
def row65_57:Interval:=⟨4,14396539,14682760,211363456378936992,32517454827523800,0,-3316780392433483670,[⟨7,3,0,17769121,20686679,0,457499485⟩,⟨9,3,0,14984988,26597159,0,542500515⟩]⟩
theorem row65_57_ok:row65_57.valid:=by decide +kernel
def row65_58:Interval:=⟨4,14682761,14968981,210311906999316992,32355677999911500,0,-3251745639000265500,[⟨8,3,0,16177839,23641919,0,1000000000⟩]⟩
theorem row65_58_ok:row65_58.valid:=by decide +kernel
def row65_59:Interval:=⟨4,14968982,15255203,220991875462890752,31570267923270028,0,-3054423421427000250,[⟨7,4,0,15558518,20686679,0,507282698⟩,⟨8,3,0,16018449,23641919,0,492717302⟩]⟩
theorem row65_59_ok:row65_59.valid:=by decide +kernel
def row65_60:Interval:=⟨4,15255204,15541424,315653123039023040,45093303291288784,0,-3051313523009438328,[⟨7,4,0,15411041,20686679,0,650230835⟩,⟨8,4,0,14324782,23641919,0,349769165⟩]⟩
theorem row65_60_ok:row65_60.valid:=by decide +kernel
def row65_61:Interval:=⟨4,15541425,16113867,308987631016314432,44141090145187544,0,-2986880433074339960,[⟨7,4,0,15124319,20686679,0,648566798⟩,⟨8,4,0,13955897,23641919,0,351433202⟩]⟩
theorem row65_61_ok:row65_61.valid:=by decide +kernel
def row65_62:Interval:=⟨4,16113868,16686311,531646538999999616,74183238000000000,0,-3400065075000000000,[⟨8,5,0,12363873,23641919,0,1000000000⟩]⟩
theorem row65_62_ok:row65_62.valid:=by decide +kernel
def row65_63:Interval:=⟨4,16686312,17258754,523681562999966464,73071845999993488,0,-3349126275000025072,[⟨8,5,0,12178641,23641919,0,1000000000⟩]⟩
theorem row65_63_ok:row65_63.valid:=by decide +kernel
def row65_64:Interval:=⟨4,17258755,20693413,0,0,0,-1939869683000000000,[⟨6,4,0,13955897,17731439,0,1000000000⟩]⟩
theorem row65_64_ok:row65_64.valid:=by decide +kernel
def row65_65:Interval:=⟨5,13631472,13659057,0,0,71624239999999648,-4498002272000000352,[⟨10,3,0,14324848,29552399,0,1000000000⟩]⟩
theorem row65_65_ok:row65_65.valid:=by decide +kernel
def row65_66:Interval:=⟨5,13659058,13672850,0,0,71624239999979648,-4498002272000020352,[⟨10,3,0,14324848,29552399,0,1000000000⟩]⟩
theorem row65_66_ok:row65_66.valid:=by decide +kernel
def row65_67:Interval:=⟨5,13672851,13686643,0,0,71624239999996104,-4498002272000003896,[⟨10,3,0,14324848,29552399,0,1000000000⟩]⟩
theorem row65_67_ok:row65_67.valid:=by decide +kernel
def row65_68:Interval:=⟨5,13686644,13700436,0,0,71624239999998424,-4498002272000001576,[⟨10,3,0,14324848,29552399,0,1000000000⟩]⟩
theorem row65_68_ok:row65_68.valid:=by decide +kernel
def row65_69:Interval:=⟨5,13700437,13714229,0,0,71624240000000464,-4498002272000000000,[⟨10,3,0,14324848,29552399,0,1000000000⟩]⟩
theorem row65_69_ok:row65_69.valid:=by decide +kernel
def row65_70:Interval:=⟨5,13714230,13728022,0,0,71624240000000432,-4498002272000000000,[⟨10,3,0,14324848,29552399,0,1000000000⟩]⟩
theorem row65_70_ok:row65_70.valid:=by decide +kernel
def row65_71:Interval:=⟨5,13728023,13741814,0,0,61644427999963568,-3929832285000036432,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_71_ok:row65_71.valid:=by decide +kernel
def row65_72:Interval:=⟨5,13741815,13748711,0,0,61644427999963568,-3929832285000036432,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_72_ok:row65_72.valid:=by decide +kernel
def row65_73:Interval:=⟨5,13748712,13755607,0,0,61644427999963568,-3929832285000036432,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_73_ok:row65_73.valid:=by decide +kernel
def row65_74:Interval:=⟨5,13755608,13762504,0,0,61644428000009600,-3929832285000000000,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_74_ok:row65_74.valid:=by decide +kernel
def row65_75:Interval:=⟨5,13762505,13769400,0,0,61644428000009600,-3929832285000000000,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_75_ok:row65_75.valid:=by decide +kernel
def row65_76:Interval:=⟨5,13769401,13776297,0,0,61644427999998656,-3929832285000001344,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_76_ok:row65_76.valid:=by decide +kernel
def row65_77:Interval:=⟨5,13776298,13783193,0,0,61644427999992288,-3929832285000007712,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_77_ok:row65_77.valid:=by decide +kernel
def row65_78:Interval:=⟨5,13783194,13790090,0,0,61644428000006256,-3929832285000000000,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_78_ok:row65_78.valid:=by decide +kernel
def row65_79:Interval:=⟨5,13790091,13793538,0,0,61644428000006256,-3929832285000000000,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_79_ok:row65_79.valid:=by decide +kernel
def row65_80:Interval:=⟨5,13793539,13796986,0,0,61644427999994568,-3929832285000005432,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_80_ok:row65_80.valid:=by decide +kernel
def row65_81:Interval:=⟨5,13796987,13800435,0,0,61644427999994568,-3929832285000005432,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_81_ok:row65_81.valid:=by decide +kernel
def row65_82:Interval:=⟨5,13800436,13803883,0,0,61644427999994568,-3929832285000005432,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_82_ok:row65_82.valid:=by decide +kernel
def row65_83:Interval:=⟨5,13803884,13807331,0,0,61644428000003848,-3929832285000000000,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_83_ok:row65_83.valid:=by decide +kernel
def row65_84:Interval:=⟨5,13807332,13810779,0,0,61644428000003848,-3929832285000000000,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_84_ok:row65_84.valid:=by decide +kernel
def row65_85:Interval:=⟨5,13810780,13814228,0,0,61644428000003848,-3929832285000000000,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_85_ok:row65_85.valid:=by decide +kernel
def row65_86:Interval:=⟨5,13814229,13815952,0,0,61644428000003848,-3929832285000000000,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_86_ok:row65_86.valid:=by decide +kernel
def row65_87:Interval:=⟨5,13815953,13817676,0,0,61644428000003848,-3929832285000000000,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_87_ok:row65_87.valid:=by decide +kernel
def row65_88:Interval:=⟨5,13817677,13819400,0,0,61644428000003848,-3929832285000000000,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_88_ok:row65_88.valid:=by decide +kernel
def row65_89:Interval:=⟨5,13819401,13821124,0,0,61644428000006552,-3929832285000000000,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_89_ok:row65_89.valid:=by decide +kernel
def row65_90:Interval:=⟨5,13821125,13822848,0,0,61644428000006552,-3929832285000000000,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_90_ok:row65_90.valid:=by decide +kernel
def row65_91:Interval:=⟨5,13822849,13824572,0,0,61644428000003848,-3929832285000000000,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_91_ok:row65_91.valid:=by decide +kernel
def row65_92:Interval:=⟨5,13824573,13826297,18787,0,61644427999996120,-3929832285000022667,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_92_ok:row65_92.valid:=by decide +kernel
def row65_93:Interval:=⟨5,13826298,13828021,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_93_ok:row65_93.valid:=by decide +kernel
def row65_94:Interval:=⟨5,13828022,13828883,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_94_ok:row65_94.valid:=by decide +kernel
def row65_95:Interval:=⟨5,13828884,13829745,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_95_ok:row65_95.valid:=by decide +kernel
def row65_96:Interval:=⟨5,13829746,13830607,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_96_ok:row65_96.valid:=by decide +kernel
def row65_97:Interval:=⟨5,13830608,13831469,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_97_ok:row65_97.valid:=by decide +kernel
def row65_98:Interval:=⟨5,13831470,13832331,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_98_ok:row65_98.valid:=by decide +kernel
def row65_99:Interval:=⟨5,13832332,13833193,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_99_ok:row65_99.valid:=by decide +kernel
def row65_100:Interval:=⟨5,13833194,13834055,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_100_ok:row65_100.valid:=by decide +kernel
def row65_101:Interval:=⟨5,13834056,13834486,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_101_ok:row65_101.valid:=by decide +kernel
def row65_102:Interval:=⟨5,13834487,13834917,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_102_ok:row65_102.valid:=by decide +kernel
def row65_103:Interval:=⟨5,13834918,13835348,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_103_ok:row65_103.valid:=by decide +kernel
def row65_104:Interval:=⟨5,13835349,13835779,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_104_ok:row65_104.valid:=by decide +kernel
def row65_105:Interval:=⟨5,13835780,13836210,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_105_ok:row65_105.valid:=by decide +kernel
def row65_106:Interval:=⟨5,13836211,13836641,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_106_ok:row65_106.valid:=by decide +kernel
def row65_107:Interval:=⟨5,13836642,13837072,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_107_ok:row65_107.valid:=by decide +kernel
def row65_108:Interval:=⟨5,13837073,13837288,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_108_ok:row65_108.valid:=by decide +kernel
def row65_109:Interval:=⟨5,13837289,13837503,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_109_ok:row65_109.valid:=by decide +kernel
def row65_110:Interval:=⟨5,13837504,13837719,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_110_ok:row65_110.valid:=by decide +kernel
def row65_111:Interval:=⟨5,13837720,13837934,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_111_ok:row65_111.valid:=by decide +kernel
def row65_112:Interval:=⟨5,13837935,13838150,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_112_ok:row65_112.valid:=by decide +kernel
def row65_113:Interval:=⟨5,13838151,13838365,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_113_ok:row65_113.valid:=by decide +kernel
def row65_114:Interval:=⟨5,13838366,13838581,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_114_ok:row65_114.valid:=by decide +kernel
def row65_115:Interval:=⟨5,13838582,13838689,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_115_ok:row65_115.valid:=by decide +kernel
def row65_116:Interval:=⟨5,13838690,13838796,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_116_ok:row65_116.valid:=by decide +kernel
def row65_117:Interval:=⟨5,13838797,13838904,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_117_ok:row65_117.valid:=by decide +kernel
def row65_118:Interval:=⟨5,13838905,13839012,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_118_ok:row65_118.valid:=by decide +kernel
def row65_119:Interval:=⟨5,13839013,13839120,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_119_ok:row65_119.valid:=by decide +kernel
def row65_120:Interval:=⟨5,13839121,13839227,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_120_ok:row65_120.valid:=by decide +kernel
def row65_121:Interval:=⟨5,13839228,13839335,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_121_ok:row65_121.valid:=by decide +kernel
def row65_122:Interval:=⟨5,13839336,13839443,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_122_ok:row65_122.valid:=by decide +kernel
def row65_123:Interval:=⟨5,13839444,13839497,0,0,61644427999997840,-3929832285000002160,[⟨9,3,0,15411107,26597159,0,1000000000⟩]⟩
theorem row65_123_ok:row65_123.valid:=by decide +kernel
def row65_124:Interval:=⟨5,13839498,13839551,0,0,27134861983311984,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35178139,208119,39599569⟩]⟩
theorem row65_124_ok:row65_124.valid:=by decide +kernel
def row65_125:Interval:=⟨5,13839552,13839658,0,0,27134861983311984,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35178019,208166,39599569⟩]⟩
theorem row65_125_ok:row65_125.valid:=by decide +kernel
def row65_126:Interval:=⟨5,13839659,13839766,0,0,27134861983311984,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35177989,208259,39599569⟩]⟩
theorem row65_126_ok:row65_126.valid:=by decide +kernel
def row65_127:Interval:=⟨5,13839767,13839874,0,0,27134861983311984,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35177961,208353,39599569⟩]⟩
theorem row65_127_ok:row65_127.valid:=by decide +kernel
def row65_128:Interval:=⟨5,13839875,13839982,0,0,27134861983311984,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35177935,208448,39599569⟩]⟩
theorem row65_128_ok:row65_128.valid:=by decide +kernel
def row65_129:Interval:=⟨5,13839983,13840089,0,0,27134861983311984,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35177909,208542,39599569⟩]⟩
theorem row65_129_ok:row65_129.valid:=by decide +kernel
def row65_130:Interval:=⟨5,13840090,13840305,0,0,27134861983316872,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35177667,208637,39599569⟩]⟩
theorem row65_130_ok:row65_130.valid:=by decide +kernel
def row65_131:Interval:=⟨5,13840306,13840520,0,0,27134861983316872,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35177615,208826,39599569⟩]⟩
theorem row65_131_ok:row65_131.valid:=by decide +kernel
def row65_132:Interval:=⟨5,13840521,13840736,0,0,27134861983316872,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35177557,209013,39599569⟩]⟩
theorem row65_132_ok:row65_132.valid:=by decide +kernel
def row65_133:Interval:=⟨5,13840737,13840951,0,0,27134861983316872,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35177505,209202,39599569⟩]⟩
theorem row65_133_ok:row65_133.valid:=by decide +kernel
def row65_134:Interval:=⟨5,13840952,13841382,0,0,27134861983316872,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35177021,209391,39599569⟩]⟩
theorem row65_134_ok:row65_134.valid:=by decide +kernel
def row65_135:Interval:=⟨5,13841383,13841813,0,0,27134861983316872,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35176911,209767,39599569⟩]⟩
theorem row65_135_ok:row65_135.valid:=by decide +kernel
def row65_136:Interval:=⟨5,13841814,13842244,0,0,27134861983316872,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35176805,210145,39599569⟩]⟩
theorem row65_136_ok:row65_136.valid:=by decide +kernel
def row65_137:Interval:=⟨5,13842245,13842675,0,0,27134861983316872,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35176695,210521,39599569⟩]⟩
theorem row65_137_ok:row65_137.valid:=by decide +kernel
def row65_138:Interval:=⟨5,13842676,13843537,0,0,27134861983316872,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35175727,210899,39599569⟩]⟩
theorem row65_138_ok:row65_138.valid:=by decide +kernel
def row65_139:Interval:=⟨5,13843538,13844399,0,0,27134861983316872,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35175513,211654,39599569⟩]⟩
theorem row65_139_ok:row65_139.valid:=by decide +kernel
def row65_140:Interval:=⟨5,13844400,13845261,0,0,27134861983317352,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35175297,212408,39599569⟩]⟩
theorem row65_140_ok:row65_140.valid:=by decide +kernel
def row65_141:Interval:=⟨5,13845262,13846123,0,0,27134861983317940,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35175081,213162,39599569⟩]⟩
theorem row65_141_ok:row65_141.valid:=by decide +kernel
def row65_142:Interval:=⟨5,13846124,13846985,0,0,27134861983317940,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35174865,213916,39599569⟩]⟩
theorem row65_142_ok:row65_142.valid:=by decide +kernel
def row65_143:Interval:=⟨5,13846986,13848709,0,0,27134861983317940,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35172927,214671,39599569⟩]⟩
theorem row65_143_ok:row65_143.valid:=by decide +kernel
def row65_144:Interval:=⟨5,13848710,13850433,0,0,27134861983317816,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35172495,216179,39599569⟩]⟩
theorem row65_144_ok:row65_144.valid:=by decide +kernel
def row65_145:Interval:=⟨5,13850434,13852157,0,0,27134861983317816,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35172065,217688,39599569⟩]⟩
theorem row65_145_ok:row65_145.valid:=by decide +kernel
def row65_146:Interval:=⟨5,13852158,13855606,0,0,27134861983317372,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35168183,219196,39599569⟩]⟩
theorem row65_146_ok:row65_146.valid:=by decide +kernel
def row65_147:Interval:=⟨5,13855607,13859054,0,0,27134861983317372,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35167321,222213,39599569⟩]⟩
theorem row65_147_ok:row65_147.valid:=by decide +kernel
def row65_148:Interval:=⟨5,13859055,13862502,0,0,27134861983317372,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35166459,225230,39599569⟩]⟩
theorem row65_148_ok:row65_148.valid:=by decide +kernel
def row65_149:Interval:=⟨5,13862503,13865950,0,0,27134861983309432,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35165597,228247,39599569⟩]⟩
theorem row65_149_ok:row65_149.valid:=by decide +kernel
def row65_150:Interval:=⟨5,13865951,13872847,0,0,27134861983309432,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35157837,231264,39599569⟩]⟩
theorem row65_150_ok:row65_150.valid:=by decide +kernel
def row65_151:Interval:=⟨5,13872848,13879743,0,0,27134861983317812,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35156117,237300,39599569⟩]⟩
theorem row65_151_ok:row65_151.valid:=by decide +kernel
def row65_152:Interval:=⟨5,13879744,13886640,0,0,27134861983313452,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35154391,243334,39599569⟩]⟩
theorem row65_152_ok:row65_152.valid:=by decide +kernel
def row65_153:Interval:=⟨5,13886641,13893536,0,0,27134861983316268,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35152667,249368,39599569⟩]⟩
theorem row65_153_ok:row65_153.valid:=by decide +kernel
def row65_154:Interval:=⟨5,13893537,13907329,0,0,27134861983321764,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35137149,255402,39599569⟩]⟩
theorem row65_154_ok:row65_154.valid:=by decide +kernel
def row65_155:Interval:=⟨5,13907330,13921122,0,0,27134861983295488,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35133703,267472,39599569⟩]⟩
theorem row65_155_ok:row65_155.valid:=by decide +kernel
def row65_156:Interval:=⟨5,13921123,13934915,0,0,27134861983315532,-3996225129414029250,[⟨9,3,0,15411107,26597159,0,960400431⟩,⟨19,3,2,12458750,35130253,279540,39599569⟩]⟩
theorem row65_156_ok:row65_156.valid:=by decide +kernel
def row65_157:Interval:=⟨5,13934916,13948708,0,0,26890070005044468,-3960173946995850000,[⟨9,3,0,15266400,26597159,0,960757671⟩,⟨19,3,2,12458750,35126795,291604,39242329⟩]⟩
theorem row65_157_ok:row65_157.valid:=by decide +kernel
def row65_158:Interval:=⟨5,13948709,13962500,0,0,26890070005044396,-3960173946995850000,[⟨9,3,0,15266400,26597159,0,960757671⟩,⟨19,3,2,12458750,35123347,303672,39242329⟩]⟩
theorem row65_158_ok:row65_158.valid:=by decide +kernel
def row65_159:Interval:=⟨5,13962501,13990086,0,0,26890070005088476,-3960173946995850000,[⟨9,3,0,15266400,26597159,0,960757671⟩,⟨19,3,2,12458750,35092311,315740,39242329⟩]⟩
theorem row65_159_ok:row65_159.valid:=by decide +kernel
def row65_160:Interval:=⟨5,13990087,14017672,0,0,26890070005084816,-3960173946995850000,[⟨9,3,0,15266400,26597159,0,960757671⟩,⟨19,3,2,12458750,35085415,339878,39242329⟩]⟩
theorem row65_160_ok:row65_160.valid:=by decide +kernel
def row65_161:Interval:=⟨5,14017673,14045258,0,0,26890070005091240,-3960173946995850000,[⟨9,3,0,15266400,26597159,0,960757671⟩,⟨19,3,2,12458750,35077665,363589,39242329⟩]⟩
theorem row65_161_ok:row65_161.valid:=by decide +kernel
def row65_162:Interval:=⟨5,14045259,14072843,0,0,26890070005119896,-3960173946995850000,[⟨9,3,0,15266400,26597159,0,960757671⟩,⟨19,3,2,12458750,35063875,384279,39242329⟩]⟩
theorem row65_162_ok:row65_162.valid:=by decide +kernel
def row65_163:Interval:=⟨5,14072844,14100429,0,0,26890070005084768,-3960173946995850000,[⟨9,3,0,15266400,26597159,0,960757671⟩,⟨19,3,2,12458750,35050081,404968,39242329⟩]⟩
theorem row65_163_ok:row65_163.valid:=by decide +kernel
def row65_164:Interval:=⟨5,14100430,14128015,0,0,27265126052216344,-3957200283551801472,[⟨9,3,0,15266400,26597159,0,956260164⟩,⟨18,4,2,12270624,32081049,425658,43739836⟩]⟩
theorem row65_164_ok:row65_164.valid:=by decide +kernel
def row65_165:Interval:=⟨5,14128016,14183186,0,0,27265126052214520,-3957200283551801472,[⟨9,3,0,15266400,26597159,0,956260164⟩,⟨18,4,2,12270624,32012085,446347,43739836⟩]⟩
theorem row65_165_ok:row65_165.valid:=by decide +kernel
def row65_166:Interval:=⟨5,14183187,14238358,0,0,27265126052207300,-3957200283551801472,[⟨9,3,0,15266400,26597159,0,956260164⟩,⟨18,4,2,12270624,31984497,487725,43739836⟩]⟩
theorem row65_166_ok:row65_166.valid:=by decide +kernel
def row65_167:Interval:=⟨5,14238359,14293529,0,0,27265126052222440,-3957200283551801472,[⟨9,3,0,15266400,26597159,0,956260164⟩,⟨18,4,2,12270624,31956913,529104,43739836⟩]⟩
theorem row65_167_ok:row65_167.valid:=by decide +kernel
def row65_168:Interval:=⟨5,14293530,14348701,74196,10433,25868696713690236,-3909236603034234359,[⟨9,3,0,15124385,26597159,0,952720914⟩,⟨17,5,2,11998878,28974075,570477,47279086⟩]⟩
theorem row65_168_ok:row65_168.valid:=by decide +kernel
def row65_169:Interval:=⟨5,14348702,14403872,0,0,25868696713697712,-3909236603034212328,[⟨9,3,0,15124385,26597159,0,952720914⟩,⟨17,5,2,11998878,28946491,611856,47279086⟩]⟩
theorem row65_169_ok:row65_169.valid:=by decide +kernel
def row65_170:Interval:=⟨5,14403873,14459043,0,0,25868696713687168,-3909236603034212328,[⟨9,3,0,15124385,26597159,0,952720914⟩,⟨17,5,2,11998878,28918905,653234,47279086⟩]⟩
theorem row65_170_ok:row65_170.valid:=by decide +kernel
def row65_171:Interval:=⟨5,14459044,14514214,0,0,25868696713720748,-3909236603034212328,[⟨9,3,0,15124385,26597159,0,952720914⟩,⟨17,5,2,11998878,28891321,694613,47279086⟩]⟩
theorem row65_171_ok:row65_171.valid:=by decide +kernel
def row65_172:Interval:=⟨5,14514215,14569386,0,0,31133542025114944,-4410966913960930736,[⟨10,3,0,13955963,29552399,0,947548080⟩,⟨17,5,2,11910972,28863731,735990,52451920⟩,⟨9,3,0,15124385,26597159,0,0⟩]⟩
theorem row65_172_ok:row65_172.valid:=by decide +kernel
def row65_173:Interval:=⟨5,14569387,14624557,0,0,29771756514384736,-4380417775292640351,[⟨10,3,0,13955963,29552399,0,948117431⟩,⟨16,5,2,12751770,25880907,777369,51882569⟩,⟨9,3,0,15124385,26597159,0,0⟩]⟩
theorem row65_173_ok:row65_173.valid:=by decide +kernel
def row65_174:Interval:=⟨5,14624558,14734900,0,0,24404422420248100,-3845779835625839108,[⟨9,3,0,14984988,26597159,0,953321789⟩,⟨16,5,2,12751770,25742969,818743,46678211⟩]⟩
theorem row65_174_ok:row65_174.valid:=by decide +kernel
def row65_175:Interval:=⟨5,14734901,14845243,0,0,29519500253050232,-4343302470676060896,[⟨10,3,0,13837187,29552399,0,948153544⟩,⟨16,5,2,12652531,25687797,901500,51846456⟩,⟨9,3,0,14984988,26597159,0,0⟩]⟩
theorem row65_175_ok:row65_175.valid:=by decide +kernel
def row65_176:Interval:=⟨5,14845244,14955586,0,0,29519500252626580,-4343302470676484548,[⟨10,3,0,13837187,29552399,0,948153544⟩,⟨16,5,2,12652531,25632627,984258,51846456⟩,⟨9,3,0,14984988,26597159,0,0⟩]⟩
theorem row65_176_ok:row65_176.valid:=by decide +kernel
def row65_177:Interval:=⟨5,14955587,15176272,135368480842281584,16921060105284914,0,-3273258212554648441,[⟨8,3,0,16018449,23641919,0,980894777⟩,⟨16,5,2,12652531,25356757,1067009,19105223⟩,⟨9,3,0,14848137,26597159,0,0⟩]⟩
theorem row65_177_ok:row65_177.valid:=by decide +kernel
def row65_178:Interval:=⟨5,15176273,15396957,135348356986591056,16918544623323536,0,-3272771610752098388,[⟨8,3,0,16018449,23641919,0,980748957⟩,⟨16,5,2,12554826,25246405,1232518,19251043⟩,⟨9,3,0,14713763,26597159,0,0⟩]⟩
theorem row65_178_ok:row65_178.valid:=by decide +kernel
def row65_179:Interval:=⟨5,15396958,15617643,143544345943370624,17943043242921084,0,-2944453396029789976,[⟨7,4,0,15411041,20686679,0,945992074⟩,⟨16,5,2,12458618,25136063,1398033,54007926⟩,⟨9,3,0,14713763,26597159,0,0⟩]⟩
theorem row65_179_ok:row65_179.valid:=by decide +kernel
def row65_180:Interval:=⟨5,15617644,15838329,0,0,0,-4056772109500117050,[⟨8,5,0,12751770,23641919,0,84471865⟩,⟨9,4,0,13164859,26597159,0,780449265⟩,⟨17,5,2,11654815,27980949,1563542,135078870⟩,⟨9,3,0,14581799,26597159,0,0⟩]⟩
theorem row65_180_ok:row65_180.valid:=by decide +kernel
def row65_181:Interval:=⟨5,15838330,16279700,60317121528798160,7539640191098233,0,-3726556922166480431,[⟨9,3,0,14452182,26597159,0,956441988⟩,⟨16,5,2,12363873,24473985,1729051,43558012⟩]⟩
theorem row65_181_ok:row65_181.valid:=by decide +kernel
def row65_182:Interval:=⟨5,16279701,16721071,0,0,0,-4685518465822774006,[⟨9,5,0,11654815,26597159,0,648214212⟩,⟨12,5,0,9823795,35462879,0,158646546⟩,⟨19,5,2,10257668,33076935,2039037,193139243⟩,⟨9,3,0,14324848,26597159,0,0⟩]⟩
theorem row65_182_ok:row65_182.valid:=by decide +kernel
def row65_183:Interval:=⟨5,16721072,17162442,0,0,0,-4596779956703994767,[⟨10,5,0,10802944,29552399,0,791352239⟩,⟨12,5,0,9706492,35462879,0,9369616⟩,⟨17,5,2,11409443,26835407,2314884,199278145⟩,⟨9,3,0,14076795,26597159,0,0⟩]⟩
theorem row65_183_ok:row65_183.valid:=by decide +kernel
def row65_184:Interval:=⟨5,17162443,20693413,0,0,0,-1939869683000000000,[⟨6,4,0,13955897,17731439,0,1000000000⟩]⟩
theorem row65_184_ok:row65_184.valid:=by decide +kernel
def row65_185:Interval:=⟨6,15728622,15767409,0,0,0,-3708279576377967181,[⟨9,3,0,14581799,26597159,0,926409221⟩,⟨12,4,1,14984922,21363572,0,73590779⟩]⟩
theorem row65_185_ok:row65_185.valid:=by decide +kernel
def row65_186:Interval:=⟨6,15767410,15806196,0,0,0,-3708279576377967181,[⟨9,3,0,14581799,26597159,0,926409221⟩,⟨12,4,1,14984922,21324785,0,73590779⟩]⟩
theorem row65_186_ok:row65_186.valid:=by decide +kernel
def row65_187:Interval:=⟨6,15806197,15844984,0,3940,0,-3708279576377967181,[⟨9,3,0,14581799,26597159,0,926409221⟩,⟨12,4,1,14984922,21285997,0,73590779⟩]⟩
theorem row65_187_ok:row65_187.valid:=by decide +kernel
def row65_188:Interval:=⟨6,15844985,15883771,0,0,0,-3708279576377967181,[⟨9,3,0,14581799,26597159,0,926409221⟩,⟨12,4,1,14984922,21247210,0,73590779⟩]⟩
theorem row65_188_ok:row65_188.valid:=by decide +kernel
def row65_189:Interval:=⟨6,15883772,15922559,0,0,0,-3708279576377967181,[⟨9,3,0,14581799,26597159,0,926409221⟩,⟨12,4,1,14984922,21208422,0,73590779⟩]⟩
theorem row65_189_ok:row65_189.valid:=by decide +kernel
def row65_190:Interval:=⟨6,15922560,15961346,0,0,0,-3708279576377967181,[⟨9,3,0,14581799,26597159,0,926409221⟩,⟨12,4,1,14984922,21169635,0,73590779⟩]⟩
theorem row65_190_ok:row65_190.valid:=by decide +kernel
def row65_191:Interval:=⟨6,15961347,16038921,0,0,0,-3772098702537325153,[⟨9,3,0,14581799,26597159,0,931071117⟩,⟨14,3,1,14324848,27002540,0,68928883⟩]⟩
theorem row65_191_ok:row65_191.valid:=by decide +kernel
def row65_192:Interval:=⟨6,16038922,16116496,0,0,0,-3740860723309043582,[⟨9,3,0,14452182,26597159,0,931641939⟩,⟨14,3,1,14324848,26924965,0,68358061⟩]⟩
theorem row65_192_ok:row65_192.valid:=by decide +kernel
def row65_193:Interval:=⟨6,16116497,16194071,0,0,0,-3740860723309043582,[⟨9,3,0,14452182,26597159,0,931641939⟩,⟨14,3,1,14324848,26847390,0,68358061⟩]⟩
theorem row65_193_ok:row65_193.valid:=by decide +kernel
def row65_194:Interval:=⟨6,16194072,16271646,0,0,0,-3740860723309043582,[⟨9,3,0,14452182,26597159,0,931641939⟩,⟨14,3,1,14324848,26769815,0,68358061⟩]⟩
theorem row65_194_ok:row65_194.valid:=by decide +kernel
def row65_195:Interval:=⟨6,16271647,16349220,0,0,0,-3740860723309043582,[⟨9,3,0,14452182,26597159,0,931641939⟩,⟨14,3,1,14324848,26692241,0,68358061⟩]⟩
theorem row65_195_ok:row65_195.valid:=by decide +kernel
def row65_196:Interval:=⟨6,16349221,16388008,0,0,0,-3740860723309043582,[⟨9,3,0,14452182,26597159,0,931641939⟩,⟨14,3,1,14324848,26653453,0,68358061⟩]⟩
theorem row65_196_ok:row65_196.valid:=by decide +kernel
def row65_197:Interval:=⟨6,16388009,16426795,0,0,0,-3710135632000000000,[⟨9,3,0,14324848,26597159,0,932203390⟩,⟨14,3,1,14324848,26614666,0,67796610⟩]⟩
theorem row65_197_ok:row65_197.valid:=by decide +kernel
def row65_198:Interval:=⟨6,16426796,16504370,0,0,0,-3710135632000000000,[⟨9,3,0,14324848,26597159,0,945454545⟩,⟨14,3,1,14324848,26537091,0,54545455⟩]⟩
theorem row65_198_ok:row65_198.valid:=by decide +kernel
def row65_199:Interval:=⟨6,16504371,16581945,14477,0,0,-3681237605090128373,[⟨9,3,0,14324848,26597159,0,944493683⟩,⟨13,3,1,15558584,23504276,0,55506317⟩]⟩
theorem row65_199_ok:row65_199.valid:=by decide +kernel
def row65_200:Interval:=⟨6,16581946,16659520,27133,2812,0,-3694508674293404676,[⟨9,3,0,14324848,26597159,0,946550152⟩,⟨13,4,1,13837121,23426701,0,53449848⟩]⟩
theorem row65_200_ok:row65_200.valid:=by decide +kernel
def row65_201:Interval:=⟨6,16659521,16737095,0,0,0,-3694508674293407488,[⟨9,3,0,14324848,26597159,0,946550152⟩,⟨13,4,1,13837121,23349126,0,53449848⟩]⟩
theorem row65_201_ok:row65_201.valid:=by decide +kernel
def row65_202:Interval:=⟨6,16737096,16814670,0,0,0,-3671834224041734658,[⟨9,3,0,14199738,26597159,0,948520099⟩,⟨13,5,1,12458618,23271551,0,51479901⟩]⟩
theorem row65_202_ok:row65_202.valid:=by decide +kernel
def row65_203:Interval:=⟨6,16814671,16969819,0,0,0,-2822558482521329550,[⟨7,4,0,14713697,20686679,0,963595790⟩,⟨13,5,1,12363873,23116402,0,36404210⟩]⟩
theorem row65_203_ok:row65_203.valid:=by decide +kernel
def row65_204:Interval:=⟨6,16969820,20693413,0,0,0,-1939869683000000000,[⟨6,4,0,13955897,17731439,0,1000000000⟩]⟩
theorem row65_204_ok:row65_204.valid:=by decide +kernel
def row65_205:Interval:=⟨7,17825772,20693413,0,0,0,-1939869683000000000,[⟨6,4,0,13955897,17731439,0,1000000000⟩]⟩
theorem row65_205_ok:row65_205.valid:=by decide +kernel
def row65_206:Interval:=⟨8,19922922,20693413,0,0,0,-3168723732884058698,[⟨8,5,0,10802944,23641919,0,959952649⟩,⟨14,5,1,11097914,22348048,0,40047351⟩]⟩
theorem row65_206_ok:row65_206.valid:=by decide +kernel
theorem interval_cover (b W:ℕ) (hb:b≤8)
  (hlo:(3+2*b)*wY-3≤W) (hhi:W≤20693413):
  ∃ c:Interval,c.valid∧c.b=b∧c.lower≤W∧W≤c.upper:=by
 norm_num[wY] at hlo
 interval_cases b
 ·by_cases cut9726106:W≤9726106
  ·by_cases cut7532644:W≤7532644
   ·by_cases cut5339183:W≤5339183
    ·exact ⟨row65_0,row65_0_ok,rfl,by change 3145722≤W; omega,by change W≤5339183; omega⟩
    ·exact ⟨row65_1,row65_1_ok,rfl,by change 5339184≤W; omega,by change W≤7532644; omega⟩
   ·by_cases cut8629375:W≤8629375
    ·exact ⟨row65_2,row65_2_ok,rfl,by change 7532645≤W; omega,by change W≤8629375; omega⟩
    ·exact ⟨row65_3,row65_3_ok,rfl,by change 8629376≤W; omega,by change W≤9726106; omega⟩
  ·by_cases cut14113029:W≤14113029
   ·by_cases cut11919567:W≤11919567
    ·exact ⟨row65_4,row65_4_ok,rfl,by change 9726107≤W; omega,by change W≤11919567; omega⟩
    ·exact ⟨row65_5,row65_5_ok,rfl,by change 11919568≤W; omega,by change W≤14113029; omega⟩
   ·by_cases cut16306490:W≤16306490
    ·exact ⟨row65_6,row65_6_ok,rfl,by change 14113030≤W; omega,by change W≤16306490; omega⟩
    ·exact ⟨row65_7,row65_7_ok,rfl,by change 16306491≤W; omega,by change W≤20693413; omega⟩
 ·by_cases cut11036825:W≤11036825
  ·by_cases cut8139848:W≤8139848
   ·by_cases cut7174189:W≤7174189
    ·exact ⟨row65_8,row65_8_ok,rfl,by change 5242872≤W; omega,by change W≤7174189; omega⟩
    ·exact ⟨row65_9,row65_9_ok,rfl,by change 7174190≤W; omega,by change W≤8139848; omega⟩
   ·by_cases cut9105507:W≤9105507
    ·exact ⟨row65_10,row65_10_ok,rfl,by change 8139849≤W; omega,by change W≤9105507; omega⟩
    ·by_cases cut10071166:W≤10071166
     ·exact ⟨row65_11,row65_11_ok,rfl,by change 9105508≤W; omega,by change W≤10071166; omega⟩
     ·exact ⟨row65_12,row65_12_ok,rfl,by change 10071167≤W; omega,by change W≤11036825; omega⟩
  ·by_cases cut12968142:W≤12968142
   ·by_cases cut12002484:W≤12002484
    ·exact ⟨row65_13,row65_13_ok,rfl,by change 11036826≤W; omega,by change W≤12002484; omega⟩
    ·exact ⟨row65_14,row65_14_ok,rfl,by change 12002485≤W; omega,by change W≤12968142; omega⟩
   ·by_cases cut14899460:W≤14899460
    ·exact ⟨row65_15,row65_15_ok,rfl,by change 12968143≤W; omega,by change W≤14899460; omega⟩
    ·by_cases cut16830778:W≤16830778
     ·exact ⟨row65_16,row65_16_ok,rfl,by change 14899461≤W; omega,by change W≤16830778; omega⟩
     ·exact ⟨row65_17,row65_17_ok,rfl,by change 16830779≤W; omega,by change W≤20693413; omega⟩
 ·by_cases cut12347543:W≤12347543
  ·by_cases cut9843782:W≤9843782
   ·by_cases cut9009195:W≤9009195
    ·exact ⟨row65_18,row65_18_ok,rfl,by change 7340022≤W; omega,by change W≤9009195; omega⟩
    ·exact ⟨row65_19,row65_19_ok,rfl,by change 9009196≤W; omega,by change W≤9843782; omega⟩
   ·by_cases cut10678369:W≤10678369
    ·exact ⟨row65_20,row65_20_ok,rfl,by change 9843783≤W; omega,by change W≤10678369; omega⟩
    ·by_cases cut11512956:W≤11512956
     ·exact ⟨row65_21,row65_21_ok,rfl,by change 10678370≤W; omega,by change W≤11512956; omega⟩
     ·exact ⟨row65_22,row65_22_ok,rfl,by change 11512957≤W; omega,by change W≤12347543; omega⟩
  ·by_cases cut14016717:W≤14016717
   ·by_cases cut13182130:W≤13182130
    ·exact ⟨row65_23,row65_23_ok,rfl,by change 12347544≤W; omega,by change W≤13182130; omega⟩
    ·exact ⟨row65_24,row65_24_ok,rfl,by change 13182131≤W; omega,by change W≤14016717; omega⟩
   ·by_cases cut15685891:W≤15685891
    ·exact ⟨row65_25,row65_25_ok,rfl,by change 14016718≤W; omega,by change W≤15685891; omega⟩
    ·by_cases cut17355065:W≤17355065
     ·exact ⟨row65_26,row65_26_ok,rfl,by change 15685892≤W; omega,by change W≤17355065; omega⟩
     ·exact ⟨row65_27,row65_27_ok,rfl,by change 17355066≤W; omega,by change W≤20693413; omega⟩
 ·by_cases cut12954747:W≤12954747
  ·by_cases cut11547717:W≤11547717
   ·by_cases cut10140687:W≤10140687
    ·exact ⟨row65_28,row65_28_ok,rfl,by change 9437172≤W; omega,by change W≤10140687; omega⟩
    ·by_cases cut10844202:W≤10844202
     ·exact ⟨row65_29,row65_29_ok,rfl,by change 10140688≤W; omega,by change W≤10844202; omega⟩
     ·exact ⟨row65_30,row65_30_ok,rfl,by change 10844203≤W; omega,by change W≤11547717; omega⟩
   ·by_cases cut12251232:W≤12251232
    ·by_cases cut11899475:W≤11899475
     ·exact ⟨row65_31,row65_31_ok,rfl,by change 11547718≤W; omega,by change W≤11899475; omega⟩
     ·exact ⟨row65_32,row65_32_ok,rfl,by change 11899476≤W; omega,by change W≤12251232; omega⟩
    ·by_cases cut12602990:W≤12602990
     ·exact ⟨row65_33,row65_33_ok,rfl,by change 12251233≤W; omega,by change W≤12602990; omega⟩
     ·exact ⟨row65_34,row65_34_ok,rfl,by change 12602991≤W; omega,by change W≤12954747; omega⟩
  ·by_cases cut15065292:W≤15065292
   ·by_cases cut13658262:W≤13658262
    ·by_cases cut13306505:W≤13306505
     ·exact ⟨row65_35,row65_35_ok,rfl,by change 12954748≤W; omega,by change W≤13306505; omega⟩
     ·exact ⟨row65_36,row65_36_ok,rfl,by change 13306506≤W; omega,by change W≤13658262; omega⟩
    ·by_cases cut14361777:W≤14361777
     ·exact ⟨row65_37,row65_37_ok,rfl,by change 13658263≤W; omega,by change W≤14361777; omega⟩
     ·exact ⟨row65_38,row65_38_ok,rfl,by change 14361778≤W; omega,by change W≤15065292; omega⟩
   ·by_cases cut16472323:W≤16472323
    ·by_cases cut15768808:W≤15768808
     ·exact ⟨row65_39,row65_39_ok,rfl,by change 15065293≤W; omega,by change W≤15768808; omega⟩
     ·exact ⟨row65_40,row65_40_ok,rfl,by change 15768809≤W; omega,by change W≤16472323; omega⟩
    ·by_cases cut17879353:W≤17879353
     ·exact ⟨row65_41,row65_41_ok,rfl,by change 16472324≤W; omega,by change W≤17879353; omega⟩
     ·exact ⟨row65_42,row65_42_ok,rfl,by change 17879354≤W; omega,by change W≤20693413; omega⟩
 ·by_cases cut13967205:W≤13967205
  ·by_cases cut13108541:W≤13108541
   ·by_cases cut12392987:W≤12392987
    ·by_cases cut12106765:W≤12106765
     ·exact ⟨row65_43,row65_43_ok,rfl,by change 11534322≤W; omega,by change W≤12106765; omega⟩
     ·exact ⟨row65_44,row65_44_ok,rfl,by change 12106766≤W; omega,by change W≤12392987; omega⟩
    ·by_cases cut12679208:W≤12679208
     ·exact ⟨row65_45,row65_45_ok,rfl,by change 12392988≤W; omega,by change W≤12679208; omega⟩
     ·by_cases cut12965430:W≤12965430
      ·exact ⟨row65_46,row65_46_ok,rfl,by change 12679209≤W; omega,by change W≤12965430; omega⟩
      ·exact ⟨row65_47,row65_47_ok,rfl,by change 12965431≤W; omega,by change W≤13108541; omega⟩
   ·by_cases cut13537873:W≤13537873
    ·by_cases cut13251651:W≤13251651
     ·exact ⟨row65_48,row65_48_ok,rfl,by change 13108542≤W; omega,by change W≤13251651; omega⟩
     ·by_cases cut13394762:W≤13394762
      ·exact ⟨row65_49,row65_49_ok,rfl,by change 13251652≤W; omega,by change W≤13394762; omega⟩
      ·exact ⟨row65_50,row65_50_ok,rfl,by change 13394763≤W; omega,by change W≤13537873; omega⟩
    ·by_cases cut13680984:W≤13680984
     ·exact ⟨row65_51,row65_51_ok,rfl,by change 13537874≤W; omega,by change W≤13680984; omega⟩
     ·by_cases cut13824094:W≤13824094
      ·exact ⟨row65_52,row65_52_ok,rfl,by change 13680985≤W; omega,by change W≤13824094; omega⟩
      ·exact ⟨row65_53,row65_53_ok,rfl,by change 13824095≤W; omega,by change W≤13967205; omega⟩
  ·by_cases cut14968981:W≤14968981
   ·by_cases cut14253427:W≤14253427
    ·by_cases cut14110316:W≤14110316
     ·exact ⟨row65_54,row65_54_ok,rfl,by change 13967206≤W; omega,by change W≤14110316; omega⟩
     ·exact ⟨row65_55,row65_55_ok,rfl,by change 14110317≤W; omega,by change W≤14253427; omega⟩
    ·by_cases cut14396538:W≤14396538
     ·exact ⟨row65_56,row65_56_ok,rfl,by change 14253428≤W; omega,by change W≤14396538; omega⟩
     ·by_cases cut14682760:W≤14682760
      ·exact ⟨row65_57,row65_57_ok,rfl,by change 14396539≤W; omega,by change W≤14682760; omega⟩
      ·exact ⟨row65_58,row65_58_ok,rfl,by change 14682761≤W; omega,by change W≤14968981; omega⟩
   ·by_cases cut16113867:W≤16113867
    ·by_cases cut15255203:W≤15255203
     ·exact ⟨row65_59,row65_59_ok,rfl,by change 14968982≤W; omega,by change W≤15255203; omega⟩
     ·by_cases cut15541424:W≤15541424
      ·exact ⟨row65_60,row65_60_ok,rfl,by change 15255204≤W; omega,by change W≤15541424; omega⟩
      ·exact ⟨row65_61,row65_61_ok,rfl,by change 15541425≤W; omega,by change W≤16113867; omega⟩
    ·by_cases cut16686311:W≤16686311
     ·exact ⟨row65_62,row65_62_ok,rfl,by change 16113868≤W; omega,by change W≤16686311; omega⟩
     ·by_cases cut17258754:W≤17258754
      ·exact ⟨row65_63,row65_63_ok,rfl,by change 16686312≤W; omega,by change W≤17258754; omega⟩
      ·exact ⟨row65_64,row65_64_ok,rfl,by change 17258755≤W; omega,by change W≤20693413; omega⟩
 ·by_cases cut13839551:W≤13839551
  ·by_cases cut13828883:W≤13828883
   ·by_cases cut13793538:W≤13793538
    ·by_cases cut13741814:W≤13741814
     ·by_cases cut13686643:W≤13686643
      ·by_cases cut13659057:W≤13659057
       ·exact ⟨row65_65,row65_65_ok,rfl,by change 13631472≤W; omega,by change W≤13659057; omega⟩
       ·by_cases cut13672850:W≤13672850
        ·exact ⟨row65_66,row65_66_ok,rfl,by change 13659058≤W; omega,by change W≤13672850; omega⟩
        ·exact ⟨row65_67,row65_67_ok,rfl,by change 13672851≤W; omega,by change W≤13686643; omega⟩
      ·by_cases cut13714229:W≤13714229
       ·by_cases cut13700436:W≤13700436
        ·exact ⟨row65_68,row65_68_ok,rfl,by change 13686644≤W; omega,by change W≤13700436; omega⟩
        ·exact ⟨row65_69,row65_69_ok,rfl,by change 13700437≤W; omega,by change W≤13714229; omega⟩
       ·by_cases cut13728022:W≤13728022
        ·exact ⟨row65_70,row65_70_ok,rfl,by change 13714230≤W; omega,by change W≤13728022; omega⟩
        ·exact ⟨row65_71,row65_71_ok,rfl,by change 13728023≤W; omega,by change W≤13741814; omega⟩
     ·by_cases cut13769400:W≤13769400
      ·by_cases cut13755607:W≤13755607
       ·by_cases cut13748711:W≤13748711
        ·exact ⟨row65_72,row65_72_ok,rfl,by change 13741815≤W; omega,by change W≤13748711; omega⟩
        ·exact ⟨row65_73,row65_73_ok,rfl,by change 13748712≤W; omega,by change W≤13755607; omega⟩
       ·by_cases cut13762504:W≤13762504
        ·exact ⟨row65_74,row65_74_ok,rfl,by change 13755608≤W; omega,by change W≤13762504; omega⟩
        ·exact ⟨row65_75,row65_75_ok,rfl,by change 13762505≤W; omega,by change W≤13769400; omega⟩
      ·by_cases cut13783193:W≤13783193
       ·by_cases cut13776297:W≤13776297
        ·exact ⟨row65_76,row65_76_ok,rfl,by change 13769401≤W; omega,by change W≤13776297; omega⟩
        ·exact ⟨row65_77,row65_77_ok,rfl,by change 13776298≤W; omega,by change W≤13783193; omega⟩
       ·by_cases cut13790090:W≤13790090
        ·exact ⟨row65_78,row65_78_ok,rfl,by change 13783194≤W; omega,by change W≤13790090; omega⟩
        ·exact ⟨row65_79,row65_79_ok,rfl,by change 13790091≤W; omega,by change W≤13793538; omega⟩
    ·by_cases cut13815952:W≤13815952
     ·by_cases cut13803883:W≤13803883
      ·by_cases cut13796986:W≤13796986
       ·exact ⟨row65_80,row65_80_ok,rfl,by change 13793539≤W; omega,by change W≤13796986; omega⟩
       ·by_cases cut13800435:W≤13800435
        ·exact ⟨row65_81,row65_81_ok,rfl,by change 13796987≤W; omega,by change W≤13800435; omega⟩
        ·exact ⟨row65_82,row65_82_ok,rfl,by change 13800436≤W; omega,by change W≤13803883; omega⟩
      ·by_cases cut13810779:W≤13810779
       ·by_cases cut13807331:W≤13807331
        ·exact ⟨row65_83,row65_83_ok,rfl,by change 13803884≤W; omega,by change W≤13807331; omega⟩
        ·exact ⟨row65_84,row65_84_ok,rfl,by change 13807332≤W; omega,by change W≤13810779; omega⟩
       ·by_cases cut13814228:W≤13814228
        ·exact ⟨row65_85,row65_85_ok,rfl,by change 13810780≤W; omega,by change W≤13814228; omega⟩
        ·exact ⟨row65_86,row65_86_ok,rfl,by change 13814229≤W; omega,by change W≤13815952; omega⟩
     ·by_cases cut13822848:W≤13822848
      ·by_cases cut13819400:W≤13819400
       ·by_cases cut13817676:W≤13817676
        ·exact ⟨row65_87,row65_87_ok,rfl,by change 13815953≤W; omega,by change W≤13817676; omega⟩
        ·exact ⟨row65_88,row65_88_ok,rfl,by change 13817677≤W; omega,by change W≤13819400; omega⟩
       ·by_cases cut13821124:W≤13821124
        ·exact ⟨row65_89,row65_89_ok,rfl,by change 13819401≤W; omega,by change W≤13821124; omega⟩
        ·exact ⟨row65_90,row65_90_ok,rfl,by change 13821125≤W; omega,by change W≤13822848; omega⟩
      ·by_cases cut13826297:W≤13826297
       ·by_cases cut13824572:W≤13824572
        ·exact ⟨row65_91,row65_91_ok,rfl,by change 13822849≤W; omega,by change W≤13824572; omega⟩
        ·exact ⟨row65_92,row65_92_ok,rfl,by change 13824573≤W; omega,by change W≤13826297; omega⟩
       ·by_cases cut13828021:W≤13828021
        ·exact ⟨row65_93,row65_93_ok,rfl,by change 13826298≤W; omega,by change W≤13828021; omega⟩
        ·exact ⟨row65_94,row65_94_ok,rfl,by change 13828022≤W; omega,by change W≤13828883; omega⟩
   ·by_cases cut13837503:W≤13837503
    ·by_cases cut13834486:W≤13834486
     ·by_cases cut13831469:W≤13831469
      ·by_cases cut13829745:W≤13829745
       ·exact ⟨row65_95,row65_95_ok,rfl,by change 13828884≤W; omega,by change W≤13829745; omega⟩
       ·by_cases cut13830607:W≤13830607
        ·exact ⟨row65_96,row65_96_ok,rfl,by change 13829746≤W; omega,by change W≤13830607; omega⟩
        ·exact ⟨row65_97,row65_97_ok,rfl,by change 13830608≤W; omega,by change W≤13831469; omega⟩
      ·by_cases cut13833193:W≤13833193
       ·by_cases cut13832331:W≤13832331
        ·exact ⟨row65_98,row65_98_ok,rfl,by change 13831470≤W; omega,by change W≤13832331; omega⟩
        ·exact ⟨row65_99,row65_99_ok,rfl,by change 13832332≤W; omega,by change W≤13833193; omega⟩
       ·by_cases cut13834055:W≤13834055
        ·exact ⟨row65_100,row65_100_ok,rfl,by change 13833194≤W; omega,by change W≤13834055; omega⟩
        ·exact ⟨row65_101,row65_101_ok,rfl,by change 13834056≤W; omega,by change W≤13834486; omega⟩
     ·by_cases cut13836210:W≤13836210
      ·by_cases cut13835348:W≤13835348
       ·by_cases cut13834917:W≤13834917
        ·exact ⟨row65_102,row65_102_ok,rfl,by change 13834487≤W; omega,by change W≤13834917; omega⟩
        ·exact ⟨row65_103,row65_103_ok,rfl,by change 13834918≤W; omega,by change W≤13835348; omega⟩
       ·by_cases cut13835779:W≤13835779
        ·exact ⟨row65_104,row65_104_ok,rfl,by change 13835349≤W; omega,by change W≤13835779; omega⟩
        ·exact ⟨row65_105,row65_105_ok,rfl,by change 13835780≤W; omega,by change W≤13836210; omega⟩
      ·by_cases cut13837072:W≤13837072
       ·by_cases cut13836641:W≤13836641
        ·exact ⟨row65_106,row65_106_ok,rfl,by change 13836211≤W; omega,by change W≤13836641; omega⟩
        ·exact ⟨row65_107,row65_107_ok,rfl,by change 13836642≤W; omega,by change W≤13837072; omega⟩
       ·by_cases cut13837288:W≤13837288
        ·exact ⟨row65_108,row65_108_ok,rfl,by change 13837073≤W; omega,by change W≤13837288; omega⟩
        ·exact ⟨row65_109,row65_109_ok,rfl,by change 13837289≤W; omega,by change W≤13837503; omega⟩
    ·by_cases cut13838796:W≤13838796
     ·by_cases cut13838150:W≤13838150
      ·by_cases cut13837719:W≤13837719
       ·exact ⟨row65_110,row65_110_ok,rfl,by change 13837504≤W; omega,by change W≤13837719; omega⟩
       ·by_cases cut13837934:W≤13837934
        ·exact ⟨row65_111,row65_111_ok,rfl,by change 13837720≤W; omega,by change W≤13837934; omega⟩
        ·exact ⟨row65_112,row65_112_ok,rfl,by change 13837935≤W; omega,by change W≤13838150; omega⟩
      ·by_cases cut13838581:W≤13838581
       ·by_cases cut13838365:W≤13838365
        ·exact ⟨row65_113,row65_113_ok,rfl,by change 13838151≤W; omega,by change W≤13838365; omega⟩
        ·exact ⟨row65_114,row65_114_ok,rfl,by change 13838366≤W; omega,by change W≤13838581; omega⟩
       ·by_cases cut13838689:W≤13838689
        ·exact ⟨row65_115,row65_115_ok,rfl,by change 13838582≤W; omega,by change W≤13838689; omega⟩
        ·exact ⟨row65_116,row65_116_ok,rfl,by change 13838690≤W; omega,by change W≤13838796; omega⟩
     ·by_cases cut13839227:W≤13839227
      ·by_cases cut13839012:W≤13839012
       ·by_cases cut13838904:W≤13838904
        ·exact ⟨row65_117,row65_117_ok,rfl,by change 13838797≤W; omega,by change W≤13838904; omega⟩
        ·exact ⟨row65_118,row65_118_ok,rfl,by change 13838905≤W; omega,by change W≤13839012; omega⟩
       ·by_cases cut13839120:W≤13839120
        ·exact ⟨row65_119,row65_119_ok,rfl,by change 13839013≤W; omega,by change W≤13839120; omega⟩
        ·exact ⟨row65_120,row65_120_ok,rfl,by change 13839121≤W; omega,by change W≤13839227; omega⟩
      ·by_cases cut13839443:W≤13839443
       ·by_cases cut13839335:W≤13839335
        ·exact ⟨row65_121,row65_121_ok,rfl,by change 13839228≤W; omega,by change W≤13839335; omega⟩
        ·exact ⟨row65_122,row65_122_ok,rfl,by change 13839336≤W; omega,by change W≤13839443; omega⟩
       ·by_cases cut13839497:W≤13839497
        ·exact ⟨row65_123,row65_123_ok,rfl,by change 13839444≤W; omega,by change W≤13839497; omega⟩
        ·exact ⟨row65_124,row65_124_ok,rfl,by change 13839498≤W; omega,by change W≤13839551; omega⟩
  ·by_cases cut13907329:W≤13907329
   ·by_cases cut13844399:W≤13844399
    ·by_cases cut13840520:W≤13840520
     ·by_cases cut13839874:W≤13839874
      ·by_cases cut13839658:W≤13839658
       ·exact ⟨row65_125,row65_125_ok,rfl,by change 13839552≤W; omega,by change W≤13839658; omega⟩
       ·by_cases cut13839766:W≤13839766
        ·exact ⟨row65_126,row65_126_ok,rfl,by change 13839659≤W; omega,by change W≤13839766; omega⟩
        ·exact ⟨row65_127,row65_127_ok,rfl,by change 13839767≤W; omega,by change W≤13839874; omega⟩
      ·by_cases cut13840089:W≤13840089
       ·by_cases cut13839982:W≤13839982
        ·exact ⟨row65_128,row65_128_ok,rfl,by change 13839875≤W; omega,by change W≤13839982; omega⟩
        ·exact ⟨row65_129,row65_129_ok,rfl,by change 13839983≤W; omega,by change W≤13840089; omega⟩
       ·by_cases cut13840305:W≤13840305
        ·exact ⟨row65_130,row65_130_ok,rfl,by change 13840090≤W; omega,by change W≤13840305; omega⟩
        ·exact ⟨row65_131,row65_131_ok,rfl,by change 13840306≤W; omega,by change W≤13840520; omega⟩
     ·by_cases cut13841813:W≤13841813
      ·by_cases cut13840951:W≤13840951
       ·by_cases cut13840736:W≤13840736
        ·exact ⟨row65_132,row65_132_ok,rfl,by change 13840521≤W; omega,by change W≤13840736; omega⟩
        ·exact ⟨row65_133,row65_133_ok,rfl,by change 13840737≤W; omega,by change W≤13840951; omega⟩
       ·by_cases cut13841382:W≤13841382
        ·exact ⟨row65_134,row65_134_ok,rfl,by change 13840952≤W; omega,by change W≤13841382; omega⟩
        ·exact ⟨row65_135,row65_135_ok,rfl,by change 13841383≤W; omega,by change W≤13841813; omega⟩
      ·by_cases cut13842675:W≤13842675
       ·by_cases cut13842244:W≤13842244
        ·exact ⟨row65_136,row65_136_ok,rfl,by change 13841814≤W; omega,by change W≤13842244; omega⟩
        ·exact ⟨row65_137,row65_137_ok,rfl,by change 13842245≤W; omega,by change W≤13842675; omega⟩
       ·by_cases cut13843537:W≤13843537
        ·exact ⟨row65_138,row65_138_ok,rfl,by change 13842676≤W; omega,by change W≤13843537; omega⟩
        ·exact ⟨row65_139,row65_139_ok,rfl,by change 13843538≤W; omega,by change W≤13844399; omega⟩
    ·by_cases cut13855606:W≤13855606
     ·by_cases cut13846985:W≤13846985
      ·by_cases cut13845261:W≤13845261
       ·exact ⟨row65_140,row65_140_ok,rfl,by change 13844400≤W; omega,by change W≤13845261; omega⟩
       ·by_cases cut13846123:W≤13846123
        ·exact ⟨row65_141,row65_141_ok,rfl,by change 13845262≤W; omega,by change W≤13846123; omega⟩
        ·exact ⟨row65_142,row65_142_ok,rfl,by change 13846124≤W; omega,by change W≤13846985; omega⟩
      ·by_cases cut13850433:W≤13850433
       ·by_cases cut13848709:W≤13848709
        ·exact ⟨row65_143,row65_143_ok,rfl,by change 13846986≤W; omega,by change W≤13848709; omega⟩
        ·exact ⟨row65_144,row65_144_ok,rfl,by change 13848710≤W; omega,by change W≤13850433; omega⟩
       ·by_cases cut13852157:W≤13852157
        ·exact ⟨row65_145,row65_145_ok,rfl,by change 13850434≤W; omega,by change W≤13852157; omega⟩
        ·exact ⟨row65_146,row65_146_ok,rfl,by change 13852158≤W; omega,by change W≤13855606; omega⟩
     ·by_cases cut13872847:W≤13872847
      ·by_cases cut13862502:W≤13862502
       ·by_cases cut13859054:W≤13859054
        ·exact ⟨row65_147,row65_147_ok,rfl,by change 13855607≤W; omega,by change W≤13859054; omega⟩
        ·exact ⟨row65_148,row65_148_ok,rfl,by change 13859055≤W; omega,by change W≤13862502; omega⟩
       ·by_cases cut13865950:W≤13865950
        ·exact ⟨row65_149,row65_149_ok,rfl,by change 13862503≤W; omega,by change W≤13865950; omega⟩
        ·exact ⟨row65_150,row65_150_ok,rfl,by change 13865951≤W; omega,by change W≤13872847; omega⟩
      ·by_cases cut13886640:W≤13886640
       ·by_cases cut13879743:W≤13879743
        ·exact ⟨row65_151,row65_151_ok,rfl,by change 13872848≤W; omega,by change W≤13879743; omega⟩
        ·exact ⟨row65_152,row65_152_ok,rfl,by change 13879744≤W; omega,by change W≤13886640; omega⟩
       ·by_cases cut13893536:W≤13893536
        ·exact ⟨row65_153,row65_153_ok,rfl,by change 13886641≤W; omega,by change W≤13893536; omega⟩
        ·exact ⟨row65_154,row65_154_ok,rfl,by change 13893537≤W; omega,by change W≤13907329; omega⟩
   ·by_cases cut14403872:W≤14403872
    ·by_cases cut14045258:W≤14045258
     ·by_cases cut13948708:W≤13948708
      ·by_cases cut13921122:W≤13921122
       ·exact ⟨row65_155,row65_155_ok,rfl,by change 13907330≤W; omega,by change W≤13921122; omega⟩
       ·by_cases cut13934915:W≤13934915
        ·exact ⟨row65_156,row65_156_ok,rfl,by change 13921123≤W; omega,by change W≤13934915; omega⟩
        ·exact ⟨row65_157,row65_157_ok,rfl,by change 13934916≤W; omega,by change W≤13948708; omega⟩
      ·by_cases cut13990086:W≤13990086
       ·by_cases cut13962500:W≤13962500
        ·exact ⟨row65_158,row65_158_ok,rfl,by change 13948709≤W; omega,by change W≤13962500; omega⟩
        ·exact ⟨row65_159,row65_159_ok,rfl,by change 13962501≤W; omega,by change W≤13990086; omega⟩
       ·by_cases cut14017672:W≤14017672
        ·exact ⟨row65_160,row65_160_ok,rfl,by change 13990087≤W; omega,by change W≤14017672; omega⟩
        ·exact ⟨row65_161,row65_161_ok,rfl,by change 14017673≤W; omega,by change W≤14045258; omega⟩
     ·by_cases cut14183186:W≤14183186
      ·by_cases cut14100429:W≤14100429
       ·by_cases cut14072843:W≤14072843
        ·exact ⟨row65_162,row65_162_ok,rfl,by change 14045259≤W; omega,by change W≤14072843; omega⟩
        ·exact ⟨row65_163,row65_163_ok,rfl,by change 14072844≤W; omega,by change W≤14100429; omega⟩
       ·by_cases cut14128015:W≤14128015
        ·exact ⟨row65_164,row65_164_ok,rfl,by change 14100430≤W; omega,by change W≤14128015; omega⟩
        ·exact ⟨row65_165,row65_165_ok,rfl,by change 14128016≤W; omega,by change W≤14183186; omega⟩
      ·by_cases cut14293529:W≤14293529
       ·by_cases cut14238358:W≤14238358
        ·exact ⟨row65_166,row65_166_ok,rfl,by change 14183187≤W; omega,by change W≤14238358; omega⟩
        ·exact ⟨row65_167,row65_167_ok,rfl,by change 14238359≤W; omega,by change W≤14293529; omega⟩
       ·by_cases cut14348701:W≤14348701
        ·exact ⟨row65_168,row65_168_ok,rfl,by change 14293530≤W; omega,by change W≤14348701; omega⟩
        ·exact ⟨row65_169,row65_169_ok,rfl,by change 14348702≤W; omega,by change W≤14403872; omega⟩
    ·by_cases cut14955586:W≤14955586
     ·by_cases cut14569386:W≤14569386
      ·by_cases cut14459043:W≤14459043
       ·exact ⟨row65_170,row65_170_ok,rfl,by change 14403873≤W; omega,by change W≤14459043; omega⟩
       ·by_cases cut14514214:W≤14514214
        ·exact ⟨row65_171,row65_171_ok,rfl,by change 14459044≤W; omega,by change W≤14514214; omega⟩
        ·exact ⟨row65_172,row65_172_ok,rfl,by change 14514215≤W; omega,by change W≤14569386; omega⟩
      ·by_cases cut14734900:W≤14734900
       ·by_cases cut14624557:W≤14624557
        ·exact ⟨row65_173,row65_173_ok,rfl,by change 14569387≤W; omega,by change W≤14624557; omega⟩
        ·exact ⟨row65_174,row65_174_ok,rfl,by change 14624558≤W; omega,by change W≤14734900; omega⟩
       ·by_cases cut14845243:W≤14845243
        ·exact ⟨row65_175,row65_175_ok,rfl,by change 14734901≤W; omega,by change W≤14845243; omega⟩
        ·exact ⟨row65_176,row65_176_ok,rfl,by change 14845244≤W; omega,by change W≤14955586; omega⟩
     ·by_cases cut15838329:W≤15838329
      ·by_cases cut15396957:W≤15396957
       ·by_cases cut15176272:W≤15176272
        ·exact ⟨row65_177,row65_177_ok,rfl,by change 14955587≤W; omega,by change W≤15176272; omega⟩
        ·exact ⟨row65_178,row65_178_ok,rfl,by change 15176273≤W; omega,by change W≤15396957; omega⟩
       ·by_cases cut15617643:W≤15617643
        ·exact ⟨row65_179,row65_179_ok,rfl,by change 15396958≤W; omega,by change W≤15617643; omega⟩
        ·exact ⟨row65_180,row65_180_ok,rfl,by change 15617644≤W; omega,by change W≤15838329; omega⟩
      ·by_cases cut16721071:W≤16721071
       ·by_cases cut16279700:W≤16279700
        ·exact ⟨row65_181,row65_181_ok,rfl,by change 15838330≤W; omega,by change W≤16279700; omega⟩
        ·exact ⟨row65_182,row65_182_ok,rfl,by change 16279701≤W; omega,by change W≤16721071; omega⟩
       ·by_cases cut17162442:W≤17162442
        ·exact ⟨row65_183,row65_183_ok,rfl,by change 16721072≤W; omega,by change W≤17162442; omega⟩
        ·exact ⟨row65_184,row65_184_ok,rfl,by change 17162443≤W; omega,by change W≤20693413; omega⟩
 ·by_cases cut16271646:W≤16271646
  ·by_cases cut15922559:W≤15922559
   ·by_cases cut15806196:W≤15806196
    ·by_cases cut15767409:W≤15767409
     ·exact ⟨row65_185,row65_185_ok,rfl,by change 15728622≤W; omega,by change W≤15767409; omega⟩
     ·exact ⟨row65_186,row65_186_ok,rfl,by change 15767410≤W; omega,by change W≤15806196; omega⟩
    ·by_cases cut15844984:W≤15844984
     ·exact ⟨row65_187,row65_187_ok,rfl,by change 15806197≤W; omega,by change W≤15844984; omega⟩
     ·by_cases cut15883771:W≤15883771
      ·exact ⟨row65_188,row65_188_ok,rfl,by change 15844985≤W; omega,by change W≤15883771; omega⟩
      ·exact ⟨row65_189,row65_189_ok,rfl,by change 15883772≤W; omega,by change W≤15922559; omega⟩
   ·by_cases cut16038921:W≤16038921
    ·by_cases cut15961346:W≤15961346
     ·exact ⟨row65_190,row65_190_ok,rfl,by change 15922560≤W; omega,by change W≤15961346; omega⟩
     ·exact ⟨row65_191,row65_191_ok,rfl,by change 15961347≤W; omega,by change W≤16038921; omega⟩
    ·by_cases cut16116496:W≤16116496
     ·exact ⟨row65_192,row65_192_ok,rfl,by change 16038922≤W; omega,by change W≤16116496; omega⟩
     ·by_cases cut16194071:W≤16194071
      ·exact ⟨row65_193,row65_193_ok,rfl,by change 16116497≤W; omega,by change W≤16194071; omega⟩
      ·exact ⟨row65_194,row65_194_ok,rfl,by change 16194072≤W; omega,by change W≤16271646; omega⟩
  ·by_cases cut16581945:W≤16581945
   ·by_cases cut16388008:W≤16388008
    ·by_cases cut16349220:W≤16349220
     ·exact ⟨row65_195,row65_195_ok,rfl,by change 16271647≤W; omega,by change W≤16349220; omega⟩
     ·exact ⟨row65_196,row65_196_ok,rfl,by change 16349221≤W; omega,by change W≤16388008; omega⟩
    ·by_cases cut16426795:W≤16426795
     ·exact ⟨row65_197,row65_197_ok,rfl,by change 16388009≤W; omega,by change W≤16426795; omega⟩
     ·by_cases cut16504370:W≤16504370
      ·exact ⟨row65_198,row65_198_ok,rfl,by change 16426796≤W; omega,by change W≤16504370; omega⟩
      ·exact ⟨row65_199,row65_199_ok,rfl,by change 16504371≤W; omega,by change W≤16581945; omega⟩
   ·by_cases cut16737095:W≤16737095
    ·by_cases cut16659520:W≤16659520
     ·exact ⟨row65_200,row65_200_ok,rfl,by change 16581946≤W; omega,by change W≤16659520; omega⟩
     ·exact ⟨row65_201,row65_201_ok,rfl,by change 16659521≤W; omega,by change W≤16737095; omega⟩
    ·by_cases cut16814670:W≤16814670
     ·exact ⟨row65_202,row65_202_ok,rfl,by change 16737096≤W; omega,by change W≤16814670; omega⟩
     ·by_cases cut16969819:W≤16969819
      ·exact ⟨row65_203,row65_203_ok,rfl,by change 16814671≤W; omega,by change W≤16969819; omega⟩
      ·exact ⟨row65_204,row65_204_ok,rfl,by change 16969820≤W; omega,by change W≤20693413; omega⟩
 ·exact ⟨row65_205,row65_205_ok,rfl,by change 17825772≤W; omega,by change W≤20693413; omega⟩
 ·exact ⟨row65_206,row65_206_ok,rfl,by change 19922922≤W; omega,by change W≤20693413; omega⟩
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
   obtain ⟨t,ht,hs,hcredit,b5⟩:=choose65 c hc k (Az z₀) BinaryIRSProfile.card_index (hP z₀ hzS).2.1
    (by rw[hcb];exact hm.trans (Nat.sub_le_sub_right hcu _)) (by
     rw[hcb]
     exact hlead.trans (hdlc.trans (Nat.sub_le_sub_right (Nat.sub_le_sub_right hcu _) _)))
   have hWmin:3*(wY-1)≤W:=by norm_num[wY] at hlo ⊢;omega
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
