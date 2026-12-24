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
abbrev A:ℕ:=1477860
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
def Ticket.mu (t:Ticket) (k:ℕ):ℕ:=t.m-t.tilt*cubicMultiplicity (min k t.m)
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
/- Lowering the agreement by 81 lowers each ticket weight by 162*m.
Quadrupling each height and the interval's fit, mult, lead and floor
preserves both pointwise inequalities and amortizes the fixed seed cost. -/
def interval0:Interval:=⟨4,11534322,12189141,0,0,891370199999998976,-45757003600000001024,[⟨10,3,0,14856170,29557199,10000000000⟩]⟩
theorem interval0_ok:interval0.valid:=by decide +kernel
def interval1:Interval:=⟨4,12189142,12679897,0,0,883303260000003456,-45342900680000000000,[⟨10,3,0,14721721,29557199,10000000000⟩]⟩
theorem interval1_ok:interval1.valid:=by decide +kernel
def interval2:Interval:=⟨4,12679898,13047604,0,0,875380979999995648,-44936223640000004352,[⟨10,3,0,14589683,29557199,10000000000⟩]⟩
theorem interval2_ok:interval2.valid:=by decide +kernel
def interval3:Interval:=⟨4,13047605,13331057,867599579999947008,144599929999991168,578399720000009088,-44681378369999999744,[⟨10,3,0,14459993,29557199,10000000000⟩]⟩
theorem interval3_ok:interval3.valid:=by decide +kernel
def interval4:Interval:=⟨4,13331058,13557388,859955279999962112,143325879999993696,573303520000010304,-44287696919999996000,[⟨10,3,0,14332588,29557199,10000000000⟩]⟩
theorem interval4_ok:interval4.valid:=by decide +kernel
def interval5a:Interval:=⟨4,13557389,13655929,925167300000024832,154194550000004160,462583649999994688,-38702832050000004032,[⟨9,3,0,15419455,26601479,10000000000⟩]⟩
theorem interval5a_ok:interval5a.valid:=by decide +kernel
def interval5b:Interval:=⟨4,13655930,13754470,925167300000024832,154194550000004160,462583649999994688,-38702832050000004032,[⟨9,3,0,15419455,26601479,10000000000⟩]⟩
theorem interval5b_ok:interval5b.valid:=by decide +kernel
def interval6a:Interval:=⟨4,13754471,13866655,2169008400000001024,333693600000000128,0,-33536206800000000384,[⟨8,3,0,16684680,23645759,10000000000⟩]⟩
theorem interval6a_ok:interval6a.valid:=by decide +kernel
def interval6b:Interval:=⟨4,13866656,13978839,2169008400000001024,333693600000000128,0,-33536206800000000384,[⟨8,3,0,16684680,23645759,10000000000⟩]⟩
theorem interval6b_ok:interval6b.valid:=by decide +kernel
def interval7a:Interval:=⟨4,13978840,14122484,1985706709999983616,305493339999998144,152746670000003520,-38644907509999996672,[⟨9,3,0,15274667,26601479,10000000000⟩]⟩
theorem interval7a_ok:interval7a.valid:=by decide +kernel
def interval7b:Interval:=⟨4,14122485,14266129,2146986957329715200,330305685743034176,0,-33691179946343289656,[⟨7,3,0,17975244,20690039,4593897108⟩,⟨9,3,0,15274667,26601479,5406102892⟩]⟩
theorem interval7b_ok:interval7b.valid:=by decide +kernel
def interval8a:Interval:=⟨4,14266130,14448099,2136143253598707968,328637423630570304,0,-33521017209872038106,[⟨7,3,0,17975244,20690039,4570694891⟩,⟨9,3,0,15132573,26601479,5429305109⟩]⟩
theorem interval8a_ok:interval8a.valid:=by decide +kernel
def interval8b:Interval:=⟨4,14448100,14630069,2125408605496317184,326985939307126144,0,-33352565809764665166,[⟨7,3,0,17778788,20690039,4597978491⟩,⟨9,3,0,15132573,26601479,5402021509⟩]⟩
theorem interval8b_ok:interval8b.valid:=by decide +kernel
def interval9a:Interval:=⟨4,14630070,14850701,2104260079999993344,323732319999998656,0,-32535098160000004032,[⟨8,3,0,16186616,23645759,10000000000⟩]⟩
theorem interval9a_ok:interval9a.valid:=by decide +kernel
def interval9b:Interval:=⟨4,14850702,15071332,2104260079999993344,323732319999998656,0,-32535098160000004032,[⟨8,3,0,16186616,23645759,10000000000⟩]⟩
theorem interval9b_ok:interval9b.valid:=by decide +kernel
def interval10a:Interval:=⟨4,15071333,15391784,1762985070000002816,240407055000000384,0,-32454952425000000128,[⟨8,3,0,16027137,23645759,10000000000⟩]⟩
theorem interval10a_ok:interval10a.valid:=by decide +kernel
def interval10b:Interval:=⟨4,15391785,15712235,1745784699999997184,238061549999999392,0,-32138309250000002656,[⟨8,3,0,15870770,23645759,10000000000⟩]⟩
theorem interval10b_ok:interval10b.valid:=by decide +kernel
def interval11a:Interval:=⟨4,15712236,16195066,2158712318603654912,308387474086235840,0,-29836488117708103582,[⟨7,4,0,15132416,20690039,5094815562⟩,⟨8,3,0,15717425,23645759,4905184438⟩]⟩
theorem interval11a_ok:interval11a.valid:=by decide +kernel
def interval11b:Interval:=⟨4,16195067,16677897,2599802274999998464,371400324999999744,0,-27483624050000000768,[⟨7,4,0,14856013,20690039,10000000000⟩]⟩
theorem interval11b_ok:interval11b.valid:=by decide +kernel
def interval12a:Interval:=⟨4,16677898,17351190,1156070090000005376,165152870000000448,0,-25598694850000002240,[⟨7,3,0,16515287,20690039,10000000000⟩]⟩
theorem interval12a_ok:interval12a.valid:=by decide +kernel
def interval12b:Interval:=⟨4,17351191,18024482,1133063119999979648,161866159999997088,0,-25089254800000008736,[⟨7,3,0,16186616,20690039,10000000000⟩]⟩
theorem interval12b_ok:interval12b.valid:=by decide +kernel
def interval13:Interval:=⟨4,18024483,20693413,1036955120000016000,129619390000002000,0,-24498064709999998000,[⟨7,4,0,12961939,20690039,10000000000⟩]⟩
theorem interval13_ok:interval13.valid:=by decide +kernel
def interval14:Interval:=⟨5,13631472,13701716,0,0,716629400000003968,-45004326320000000000,[⟨10,3,0,14332588,29557199,10000000000⟩]⟩
theorem interval14_ok:interval14.valid:=by decide +kernel
def interval15a:Interval:=⟨5,13701717,13731235,0,0,616778199999998848,-39319610250000001152,[⟨9,3,0,15419455,26601479,10000000000⟩]⟩
theorem interval15a_ok:interval15a.valid:=by decide +kernel
def interval15b:Interval:=⟨5,13731236,13760754,0,0,616778199999998848,-39319610250000001152,[⟨9,3,0,15419455,26601479,10000000000⟩]⟩
theorem interval15b_ok:interval15b.valid:=by decide +kernel
def interval16a:Interval:=⟨5,13760755,13786583,0,0,616778199999998848,-39319610250000001152,[⟨9,3,0,15419455,26601479,10000000000⟩]⟩
theorem interval16a_ok:interval16a.valid:=by decide +kernel
def interval16b:Interval:=⟨5,13786584,13812412,0,0,616778199999998848,-39319610250000001152,[⟨9,3,0,15419455,26601479,10000000000⟩]⟩
theorem interval16b_ok:interval16b.valid:=by decide +kernel
def interval17a:Interval:=⟨5,13812413,13835013,0,0,616778199999998848,-39319610250000001152,[⟨9,3,0,15419455,26601479,10000000000⟩]⟩
theorem interval17a_ok:interval17a.valid:=by decide +kernel
def interval17b:Interval:=⟨5,13835014,13857613,0,0,616778199999998848,-39319610250000001152,[⟨9,3,0,15419455,26601479,10000000000⟩]⟩
theorem interval17b_ok:interval17b.valid:=by decide +kernel
def interval18a:Interval:=⟨5,13857614,13877389,0,0,616778199999998848,-39319610250000001152,[⟨9,3,0,15419455,26601479,10000000000⟩]⟩
theorem interval18a_ok:interval18a.valid:=by decide +kernel
def interval18b:Interval:=⟨5,13877390,13897164,0,0,616778199999998848,-39319610250000001152,[⟨9,3,0,15419455,26601479,10000000000⟩]⟩
theorem interval18b_ok:interval18b.valid:=by decide +kernel
def interval19a:Interval:=⟨5,13897165,13914468,0,0,616778199999998848,-39319610250000001152,[⟨9,3,0,15419455,26601479,10000000000⟩]⟩
theorem interval19a_ok:interval19a.valid:=by decide +kernel
def interval19b:Interval:=⟨5,13914469,13931771,0,0,616778199999998848,-39319610250000001152,[⟨9,3,0,15419455,26601479,10000000000⟩]⟩
theorem interval19b_ok:interval19b.valid:=by decide +kernel
def interval20a:Interval:=⟨5,13931772,13946697,0,0,610986679999996288,-38950400850000003712,[⟨9,3,0,15274667,26601479,10000000000⟩]⟩
theorem interval20a_ok:interval20a.valid:=by decide +kernel
def interval20b:Interval:=⟨5,13946698,13961622,0,0,610986679999996288,-38950400850000003712,[⟨9,3,0,15274667,26601479,10000000000⟩]⟩
theorem interval20b_ok:interval20b.valid:=by decide +kernel
def interval21a:Interval:=⟨5,13961623,13974682,0,0,610986679999996288,-38950400850000003712,[⟨9,3,0,15274667,26601479,10000000000⟩]⟩
theorem interval21a_ok:interval21a.valid:=by decide +kernel
def interval21b:Interval:=⟨5,13974683,13987741,0,0,610986679999996288,-38950400850000003712,[⟨9,3,0,15274667,26601479,10000000000⟩]⟩
theorem interval21b_ok:interval21b.valid:=by decide +kernel
def interval22a:Interval:=⟨5,13987742,13999169,0,0,610986679999996288,-38950400850000003712,[⟨9,3,0,15274667,26601479,10000000000⟩]⟩
theorem interval22a_ok:interval22a.valid:=by decide +kernel
def interval22b:Interval:=⟨5,13999170,14010596,0,0,610986679999996288,-38950400850000003712,[⟨9,3,0,15274667,26601479,10000000000⟩]⟩
theorem interval22b_ok:interval22b.valid:=by decide +kernel
def interval23a:Interval:=⟨5,14010597,14020595,0,0,610986679999996288,-38950400850000003712,[⟨9,3,0,15274667,26601479,10000000000⟩]⟩
theorem interval23a_ok:interval23a.valid:=by decide +kernel
def interval23b:Interval:=⟨5,14020596,14030593,0,0,610986679999996288,-38950400850000003712,[⟨9,3,0,15274667,26601479,10000000000⟩]⟩
theorem interval23b_ok:interval23b.valid:=by decide +kernel
def interval24a:Interval:=⟨5,14030594,14038863,0,0,610986679999996288,-38950400850000003712,[⟨9,3,0,15274667,26601479,10000000000⟩]⟩
theorem interval24a_ok:interval24a.valid:=by decide +kernel
def interval24b:Interval:=⟨5,14038864,14047132,0,0,610986679999996288,-38950400850000003712,[⟨9,3,0,15274667,26601479,10000000000⟩]⟩
theorem interval24b_ok:interval24b.valid:=by decide +kernel
def interval25a:Interval:=⟨5,14047133,14053334,0,0,610986679999996288,-38950400850000003712,[⟨9,3,0,15274667,26601479,10000000000⟩]⟩
theorem interval25a_ok:interval25a.valid:=by decide +kernel
def interval25b:Interval:=⟨5,14053335,14059535,0,0,610986679999996288,-38950400850000003712,[⟨9,3,0,15274667,26601479,10000000000⟩]⟩
theorem interval25b_ok:interval25b.valid:=by decide +kernel
def interval26a:Interval:=⟨5,14059536,14064187,0,0,610986679999996288,-38950400850000003712,[⟨9,3,0,15274667,26601479,10000000000⟩]⟩
theorem interval26a_ok:interval26a.valid:=by decide +kernel
def interval26b:Interval:=⟨5,14064188,14068838,0,0,610986679999996288,-38950400850000003712,[⟨9,3,0,15274667,26601479,10000000000⟩]⟩
theorem interval26b_ok:interval26b.valid:=by decide +kernel
def interval27:Interval:=⟨5,14068839,14076515,0,0,0,-39781648901188719672,[⟨9,3,0,15274667,26601479,9651538344⟩,⟨20,3,1,11917494,37252813,348461656⟩]⟩
theorem interval27_ok:interval27.valid:=by decide +kernel
def interval28:Interval:=⟨5,14076516,14084368,0,0,0,-39781648901188719672,[⟨9,3,0,15274667,26601479,9651538344⟩,⟨20,3,1,11917494,37237107,348461656⟩]⟩
theorem interval28_ok:interval28.valid:=by decide +kernel
def interval29:Interval:=⟨5,14084369,14092399,0,0,0,-39781648901188719672,[⟨9,3,0,15274667,26601479,9651538344⟩,⟨20,3,1,11917494,37221045,348461656⟩]⟩
theorem interval29_ok:interval29.valid:=by decide +kernel
def interval30:Interval:=⟨5,14092400,14100614,0,0,0,-39781648901188719672,[⟨9,3,0,15274667,26601479,9651538344⟩,⟨20,3,1,11917494,37204615,348461656⟩]⟩
theorem interval30_ok:interval30.valid:=by decide +kernel
def interval31:Interval:=⟨5,14100615,14109015,0,0,0,-39781648901188719672,[⟨9,3,0,15274667,26601479,9651538344⟩,⟨20,3,1,11917494,37187813,348461656⟩]⟩
theorem interval31_ok:interval31.valid:=by decide +kernel
def interval32:Interval:=⟨5,14109016,14117608,0,0,0,-39781648901188719672,[⟨9,3,0,15274667,26601479,9651538344⟩,⟨20,3,1,11917494,37170627,348461656⟩]⟩
theorem interval32_ok:interval32.valid:=by decide +kernel
def interval33:Interval:=⟨5,14117609,14126289,0,0,0,-39781648901188719672,[⟨9,3,0,15274667,26601479,9651538344⟩,⟨20,3,1,11917494,37153265,348461656⟩]⟩
theorem interval33_ok:interval33.valid:=by decide +kernel
def interval34:Interval:=⟨5,14126290,14135050,0,0,0,-39781648901188719672,[⟨9,3,0,15274667,26601479,9651538344⟩,⟨20,3,1,11917494,37135743,348461656⟩]⟩
theorem interval34_ok:interval34.valid:=by decide +kernel
def interval35:Interval:=⟨5,14135051,14143889,0,0,0,-39781648901188719672,[⟨9,3,0,15274667,26601479,9651538344⟩,⟨20,3,1,11917494,37118065,348461656⟩]⟩
theorem interval35_ok:interval35.valid:=by decide +kernel
def interval36:Interval:=⟨5,14143890,14152809,0,0,0,-39781648901188719672,[⟨9,3,0,15274667,26601479,9651538344⟩,⟨20,3,1,11917494,37100225,348461656⟩]⟩
theorem interval36_ok:interval36.valid:=by decide +kernel
def interval37:Interval:=⟨5,14152810,14161809,0,0,0,-39781648901188719672,[⟨9,3,0,15274667,26601479,9651538344⟩,⟨20,3,1,11917494,37082225,348461656⟩]⟩
theorem interval37_ok:interval37.valid:=by decide +kernel
def interval38:Interval:=⟨5,14161810,14170891,0,0,0,-39781648901188719672,[⟨9,3,0,15274667,26601479,9651538344⟩,⟨20,3,1,11917494,37064061,348461656⟩]⟩
theorem interval38_ok:interval38.valid:=by decide +kernel
def interval39:Interval:=⟨5,14170892,14180055,0,0,0,-39781648901188719672,[⟨9,3,0,15274667,26601479,9651538344⟩,⟨20,3,1,11917494,37045733,348461656⟩]⟩
theorem interval39_ok:interval39.valid:=by decide +kernel
def interval40:Interval:=⟨5,14180056,14189302,0,0,0,-39781648901188719672,[⟨9,3,0,15274667,26601479,9651538344⟩,⟨20,3,1,11917494,37027239,348461656⟩]⟩
theorem interval40_ok:interval40.valid:=by decide +kernel
def interval41:Interval:=⟨5,14189303,14198631,0,0,0,-39781648901188719672,[⟨9,3,0,15274667,26601479,9651538344⟩,⟨20,3,1,11917494,37008581,348461656⟩]⟩
theorem interval41_ok:interval41.valid:=by decide +kernel
def interval42:Interval:=⟨5,14198632,14208046,0,0,0,-39781648901188719672,[⟨9,3,0,15274667,26601479,9651538344⟩,⟨20,3,1,11917494,36989751,348461656⟩]⟩
theorem interval42_ok:interval42.valid:=by decide +kernel
def interval43:Interval:=⟨5,14208047,14217545,0,0,0,-39781648901188719672,[⟨9,3,0,15274667,26601479,9651538344⟩,⟨20,3,1,11917494,36970753,348461656⟩]⟩
theorem interval43_ok:interval43.valid:=by decide +kernel
def interval44:Interval:=⟨5,14217546,14227131,0,0,0,-39781648901188719672,[⟨9,3,0,15274667,26601479,9651538344⟩,⟨20,3,1,11917494,36951581,348461656⟩]⟩
theorem interval44_ok:interval44.valid:=by decide +kernel
def interval45:Interval:=⟨5,14227132,14236803,0,0,0,-39781648901188719672,[⟨9,3,0,15274667,26601479,9651538344⟩,⟨20,3,1,11917494,36932237,348461656⟩]⟩
theorem interval45_ok:interval45.valid:=by decide +kernel
def interval46:Interval:=⟨5,14236804,14246563,0,0,0,-39781648901188719672,[⟨9,3,0,15274667,26601479,9651538344⟩,⟨20,3,1,11917494,36912717,348461656⟩]⟩
theorem interval46_ok:interval46.valid:=by decide +kernel
def interval47:Interval:=⟨5,14246564,14256430,0,0,0,-39601558028610759885,[⟨9,3,0,15274667,26601479,9647337421⟩,⟨19,3,1,12758762,33937263,352662579⟩]⟩
theorem interval47_ok:interval47.valid:=by decide +kernel
def interval48:Interval:=⟨5,14256431,14266516,0,0,0,-39601558028610759885,[⟨9,3,0,15274667,26601479,9647337421⟩,⟨19,3,1,12758762,33917091,352662579⟩]⟩
theorem interval48_ok:interval48.valid:=by decide +kernel
def interval49:Interval:=⟨5,14266517,14276981,0,0,0,-39319693512601884110,[⟨9,3,0,15274667,26601479,9627666026⟩,⟨17,4,1,13388690,27984721,372333974⟩]⟩
theorem interval49_ok:interval49.valid:=by decide +kernel
def interval50:Interval:=⟨5,14276982,14288122,0,0,0,-39319693512601884110,[⟨9,3,0,15274667,26601479,9627666026⟩,⟨17,4,1,13388690,27962439,372333974⟩]⟩
theorem interval50_ok:interval50.valid:=by decide +kernel
def interval51:Interval:=⟨5,14288123,14299435,0,0,0,-38967415465226892320,[⟨9,3,0,15132573,26601479,9631001888⟩,⟨17,4,1,13388690,27939813,368998112⟩]⟩
theorem interval51_ok:interval51.valid:=by decide +kernel
def interval52:Interval:=⟨5,14299436,14311406,0,0,0,-38967415465226892320,[⟨9,3,0,15132573,26601479,9631001888⟩,⟨17,4,1,13388690,27915871,368998112⟩]⟩
theorem interval52_ok:interval52.valid:=by decide +kernel
def interval53:Interval:=⟨5,14311407,14323754,0,0,0,-38967415465226892320,[⟨9,3,0,15132573,26601479,9631001888⟩,⟨17,4,1,13388690,27891175,368998112⟩]⟩
theorem interval53_ok:interval53.valid:=by decide +kernel
def interval54:Interval:=⟨5,14323755,14336492,0,0,0,-38967415465226892320,[⟨9,3,0,15132573,26601479,9631001888⟩,⟨17,4,1,13388690,27865699,368998112⟩]⟩
theorem interval54_ok:interval54.valid:=by decide +kernel
def interval55:Interval:=⟨5,14336493,14349633,0,0,0,-38967415465226892320,[⟨9,3,0,15132573,26601479,9631001888⟩,⟨17,4,1,13388690,27839417,368998112⟩]⟩
theorem interval55_ok:interval55.valid:=by decide +kernel
def interval56:Interval:=⟨5,14349634,14363190,0,0,0,-38967415465226892320,[⟨9,3,0,15132573,26601479,9631001888⟩,⟨17,4,1,13388690,27812303,368998112⟩]⟩
theorem interval56_ok:interval56.valid:=by decide +kernel
def interval57:Interval:=⟨5,14363191,14377317,0,0,0,-38819579320481340309,[⟨9,3,0,15132573,26601479,9634104673⟩,⟨16,5,1,13171702,24828329,365895327⟩]⟩
theorem interval57_ok:interval57.valid:=by decide +kernel
def interval58:Interval:=⟨5,14377318,14392210,0,0,0,-38819579320481340309,[⟨9,3,0,15132573,26601479,9634104673⟩,⟨16,5,1,13171702,24798543,365895327⟩]⟩
theorem interval58_ok:interval58.valid:=by decide +kernel
def interval59:Interval:=⟨5,14392211,14407909,0,0,0,-38819579320481340309,[⟨9,3,0,15132573,26601479,9634104673⟩,⟨16,5,1,13171702,24767145,365895327⟩]⟩
theorem interval59_ok:interval59.valid:=by decide +kernel
def interval60:Interval:=⟨5,14407910,14424459,0,0,0,-38819579320481340309,[⟨9,3,0,15132573,26601479,9634104673⟩,⟨16,5,1,13171702,24734045,365895327⟩]⟩
theorem interval60_ok:interval60.valid:=by decide +kernel
def interval61:Interval:=⟨5,14424460,14441905,0,0,0,-38819579320481340309,[⟨9,3,0,15132573,26601479,9634104673⟩,⟨16,5,1,13171702,24699153,365895327⟩]⟩
theorem interval61_ok:interval61.valid:=by decide +kernel
def interval62:Interval:=⟨5,14441906,14460296,0,0,0,-38819579320481340309,[⟨9,3,0,15132573,26601479,9634104673⟩,⟨16,5,1,13171702,24662371,365895327⟩]⟩
theorem interval62_ok:interval62.valid:=by decide +kernel
def interval63:Interval:=⟨5,14460297,14479681,0,0,0,-38819579320481340309,[⟨9,3,0,15132573,26601479,9634104673⟩,⟨16,5,1,13171702,24623601,365895327⟩]⟩
theorem interval63_ok:interval63.valid:=by decide +kernel
def interval64:Interval:=⟨5,14479682,14500117,0,0,0,-38819579320481340309,[⟨9,3,0,15132573,26601479,9634104673⟩,⟨16,5,1,13171702,24582729,365895327⟩]⟩
theorem interval64_ok:interval64.valid:=by decide +kernel
def interval65:Interval:=⟨5,14500118,14521659,0,0,0,-38819579320481340309,[⟨9,3,0,15132573,26601479,9634104673⟩,⟨16,5,1,13171702,24539645,365895327⟩]⟩
theorem interval65_ok:interval65.valid:=by decide +kernel
def interval66:Interval:=⟨5,14521660,14544368,0,0,0,-38819579320481340309,[⟨9,3,0,15132573,26601479,9634104673⟩,⟨16,5,1,13171702,24494227,365895327⟩]⟩
theorem interval66_ok:interval66.valid:=by decide +kernel
def interval67:Interval:=⟨5,14544369,14568306,0,0,0,-38819579320481340309,[⟨9,3,0,15132573,26601479,9634104673⟩,⟨16,5,1,13171702,24446351,365895327⟩]⟩
theorem interval67_ok:interval67.valid:=by decide +kernel
def interval68:Interval:=⟨5,14568307,14593540,0,0,0,-38819579320481340309,[⟨9,3,0,15132573,26601479,9634104673⟩,⟨16,5,1,13171702,24395883,365895327⟩]⟩
theorem interval68_ok:interval68.valid:=by decide +kernel
def interval69:Interval:=⟨5,14593541,14621357,0,0,0,-44156528725817302620,[⟨10,3,0,13963496,29557199,9577687965⟩,⟨17,5,1,12370334,27295969,422312035⟩]⟩
theorem interval69_ok:interval69.valid:=by decide +kernel
def interval70:Interval:=⟨5,14621358,14652821,0,0,0,-44156528725817302620,[⟨10,3,0,13963496,29557199,9577687965⟩,⟨17,5,1,12370334,27233041,422312035⟩]⟩
theorem interval70_ok:interval70.valid:=by decide +kernel
def interval71:Interval:=⟨5,14652822,14688917,0,0,0,-44156528725817302620,[⟨10,3,0,13963496,29557199,9577687965⟩,⟨17,5,1,12370334,27160849,422312035⟩]⟩
theorem interval71_ok:interval71.valid:=by decide +kernel
def interval72:Interval:=⟨5,14688918,14729710,0,0,0,-44156528725817302620,[⟨10,3,0,13963496,29557199,9577687965⟩,⟨17,5,1,12370334,27079263,422312035⟩]⟩
theorem interval72_ok:interval72.valid:=by decide +kernel
def interval73:Interval:=⟨5,14729711,14775811,0,0,0,-44156528725817302620,[⟨10,3,0,13963496,29557199,9577687965⟩,⟨17,5,1,12370334,26987061,422312035⟩]⟩
theorem interval73_ok:interval73.valid:=by decide +kernel
def interval74:Interval:=⟨5,14775812,14831119,1006728299822681216,125841037477836128,0,-44170204154737513708,[⟨10,3,0,13963496,29557199,9729925441⟩,⟨17,5,1,12370334,26876445,270074559⟩]⟩
theorem interval74_ok:interval74.valid:=by decide +kernel
def interval75:Interval:=⟨5,14831120,14900802,1102683189421433984,137835398677679376,0,-43840271492894710596,[⟨10,3,0,13844654,29557199,9748443542⟩,⟨17,6,1,11415214,26737079,251556458⟩]⟩
theorem interval75_ok:interval75.valid:=by decide +kernel
def interval76:Interval:=⟨5,14900803,14989071,1102683189423281920,137835398677908640,0,-43840271492894252068,[⟨10,3,0,13844654,29557199,9748443542⟩,⟨17,6,1,11415214,26560541,251556458⟩]⟩
theorem interval76_ok:interval76.valid:=by decide +kernel
def interval77a:Interval:=⟨5,14989072,15052553,1291128758785844480,161391094848229952,0,-33056760519031399748,[⟨8,3,0,16186616,23645759,9900434893⟩,⟨17,6,1,11415214,26433577,99565107⟩]⟩
theorem interval77a_ok:interval77a.valid:=by decide +kernel
def interval77b:Interval:=⟨5,15052554,15116034,1291128758785844480,161391094848229952,0,-33056760519031399748,[⟨8,3,0,16186616,23645759,9900434893⟩,⟨17,6,1,11415214,26306615,99565107⟩]⟩
theorem interval77b_ok:interval77b.valid:=by decide +kernel
def interval78a:Interval:=⟨5,15116035,15208386,1326444477283681536,165805559660459488,0,-32787295761857900140,[⟨8,3,0,16027137,23645759,9906409635⟩,⟨18,6,1,10737026,29077631,93590365⟩]⟩
theorem interval78a_ok:interval78a.valid:=by decide +kernel
def interval78b:Interval:=⟨5,15208387,15300738,1326444477283681536,165805559660459488,0,-32787295761857900140,[⟨8,3,0,16027137,23645759,9906409635⟩,⟨18,6,1,10737026,28892927,93590365⟩]⟩
theorem interval78b_ok:interval78b.valid:=by decide +kernel
def interval79a:Interval:=⟨5,15300739,15428697,1326444477283681536,165805559660459488,0,-32787295761857900140,[⟨8,3,0,16027137,23645759,9906409635⟩,⟨18,6,1,10737026,28637009,93590365⟩]⟩
theorem interval79a_ok:interval79a.valid:=by decide +kernel
def interval79b:Interval:=⟨5,15428698,15556655,1313623115045752320,164202889380719648,0,-32470374998731446552,[⟨8,3,0,15870770,23645759,9907314276⟩,⟨18,6,1,10737026,28381093,92685724⟩]⟩
theorem interval79b_ok:interval79b.valid:=by decide +kernel
def interval80a:Interval:=⟨5,15556656,15707709,1336897906833716224,167112238354214848,0,-32473393140781345024,[⟨8,3,0,15870770,23645759,9910174912⟩,⟨18,7,1,9948761,28078985,89825088⟩]⟩
theorem interval80a_ok:interval80a.valid:=by decide +kernel
def interval80b:Interval:=⟨5,15707710,15858763,1324095580918656000,165511947614831584,0,-32162423275108512382,[⟨8,3,0,15717425,23645759,9911035090⟩,⟨18,7,1,9948761,27776877,88964910⟩]⟩
theorem interval80b_ok:interval80b.valid:=by decide +kernel
def interval81a:Interval:=⟨5,15858764,16064958,1362728559999997184,170341069999999648,0,-26573206920000000704,[⟨7,3,0,17034107,20690039,10000000000⟩]⟩
theorem interval81a_ok:interval81a.valid:=by decide +kernel
def interval81b:Interval:=⟨5,16064959,16271153,1362728559999997184,170341069999999648,0,-26573206920000000704,[⟨7,3,0,17034107,20690039,10000000000⟩]⟩
theorem interval81b_ok:interval81b.valid:=by decide +kernel
def interval82a:Interval:=⟨5,16271154,16579440,1348606639999996416,168575829999999552,0,-26297829480000000896,[⟨7,3,0,16857583,20690039,10000000000⟩]⟩
theorem interval82a_ok:interval82a.valid:=by decide +kernel
def interval82b:Interval:=⟨5,16579441,16887726,1334774400000000512,166846800000000064,0,-26028100800000000064,[⟨7,3,0,16684680,20690039,10000000000⟩]⟩
theorem interval82b_ok:interval82b.valid:=by decide +kernel
def interval83:Interval:=⟨5,16887727,17647309,482344,70784,0,-21432824219999929216,[⟨6,4,0,15419298,17734319,10000000000⟩]⟩
theorem interval83_ok:interval83.valid:=by decide +kernel
def interval84a:Interval:=⟨5,17647310,18712259,1246004730000001024,138444970000000112,0,-26304544300000000016,[⟨7,4,0,13844497,20690039,10000000000⟩]⟩
theorem interval84a_ok:interval84a.valid:=by decide +kernel
def interval84b:Interval:=⟨5,18712260,19777208,1204982099999996160,133886899999999808,0,-25438511000000000384,[⟨7,4,0,13388690,20690039,10000000000⟩]⟩
theorem interval84b_ok:interval84b.valid:=by decide +kernel
def interval85:Interval:=⟨5,19777209,20693413,3928547541461120512,436505282384568832,0,-31788793518317912032,[⟨8,5,0,10808532,23645759,9937235852⟩,⟨29,27,0,2331442,85715879,62764148⟩]⟩
theorem interval85_ok:interval85.valid:=by decide +kernel
def interval86:Interval:=⟨0,3145722,6133446,0,1661358480000005888,0,-65485213419999994112,[⟨13,3,0,13844654,38424359,10000000000⟩]⟩
theorem interval86_ok:interval86.valid:=by decide +kernel
def interval87:Interval:=⟨0,6133447,8290277,0,1408439700000005888,0,-56760119909999988224,[⟨12,3,0,14084397,35468639,10000000000⟩]⟩
theorem interval87_ok:interval87.valid:=by decide +kernel
def interval88:Interval:=⟨0,8290278,10231280,0,607498290000001408,0,-56632340589999995776,[⟨12,3,0,13499962,35468639,10000000000⟩]⟩
theorem interval88_ok:interval88.valid:=by decide +kernel
def interval89:Interval:=⟨0,10231281,13029274,0,569676059999997248,0,-53106468260000013760,[⟨12,3,0,12659468,35468639,10000000000⟩]⟩
theorem interval89_ok:interval89.valid:=by decide +kernel
def interval90:Interval:=⟨0,13029275,17132729,0,395160480000003008,0,-38594006879999984960,[⟨10,3,0,13172016,29557199,10000000000⟩]⟩
theorem interval90_ok:interval90.valid:=by decide +kernel
def interval91:Interval:=⟨0,17132730,20693413,0,10211715960000002048,0,-78639538659999985664,[⟨29,27,0,2331442,85715879,10000000000⟩]⟩
theorem interval91_ok:interval91.valid:=by decide +kernel
def interval92:Interval:=⟨1,5242872,7626235,0,0,1472773170000003584,-65069796419999996416,[⟨13,3,0,13388847,38424359,10000000000⟩]⟩
theorem interval92_ok:interval92.valid:=by decide +kernel
def interval93:Interval:=⟨1,7626236,9334271,0,0,1372781800000000256,-56695888339999999744,[⟨12,3,0,13727818,35468639,10000000000⟩]⟩
theorem interval93_ok:interval93.valid:=by decide +kernel
def interval94:Interval:=⟨1,9334272,10587868,0,0,1204996229999997184,-55563715050000008448,[⟨12,3,0,13388847,35468639,10000000000⟩]⟩
theorem interval94_ok:interval94.valid:=by decide +kernel
def interval95:Interval:=⟨1,10587869,12284800,1039931899999988480,519965949999998656,0,-44197105750000004032,[⟨10,3,0,14856170,29557199,10000000000⟩]⟩
theorem interval95_ok:interval95.valid:=by decide +kernel
def interval96:Interval:=⟨1,12284801,14823698,837809759999998976,418904879999999488,0,-41750853040000002560,[⟨10,3,0,13963496,29557199,10000000000⟩]⟩
theorem interval96_ok:interval96.valid:=by decide +kernel
def interval97:Interval:=⟨1,14823699,18623641,637938099999999488,318969049999999744,0,-38467667430000001792,[⟨10,3,0,12758762,29557199,10000000000⟩]⟩
theorem interval97_ok:interval97.valid:=by decide +kernel
def interval98:Interval:=⟨1,18623642,20693413,20423431920000004096,10211715960000002048,0,-99062970579999989760,[⟨29,27,0,2331442,85715879,10000000000⟩]⟩
theorem interval98_ok:interval98.valid:=by decide +kernel
def interval99:Interval:=⟨2,7340022,9134238,0,0,1384465400000003328,-58562886420000000000,[⟨12,3,0,13844654,35468639,10000000000⟩]⟩
theorem interval99_ok:interval99.valid:=by decide +kernel
def interval100:Interval:=⟨2,9134239,10443966,0,0,1256170800000004864,-62557305839999995136,[⟨13,3,0,12561708,38424359,10000000000⟩]⟩
theorem interval100_ok:interval100.valid:=by decide +kernel
def interval101:Interval:=⟨2,10443967,11391790,391986390000273216,130662130000096112,914634909999869568,-55662067380000115312,[⟨12,3,0,13066213,35468639,10000000000⟩]⟩
theorem interval101_ok:interval101.valid:=by decide +kernel
def interval102a:Interval:=⟨2,11391791,11831616,449792939999991168,149930979999997056,749654900000003072,-44379570079999999744,[⟨10,3,0,14993098,29557199,10000000000⟩]⟩
theorem interval102a_ok:interval102a.valid:=by decide +kernel
def interval102b:Interval:=⟨2,11831617,12271442,1931302099999996416,519965949999998656,0,-45088475950000004032,[⟨10,3,0,14856170,29557199,10000000000⟩]⟩
theorem interval102b_ok:interval102b.valid:=by decide +kernel
def interval103:Interval:=⟨2,12271443,13567718,1719910559999995392,429977639999998848,0,-43714393400000003456,[⟨10,3,0,14332588,29557199,10000000000⟩]⟩
theorem interval103_ok:interval103.valid:=by decide +kernel
def interval104:Interval:=⟨2,13567719,15383745,1372781800000009216,343195450000002304,0,-42075762169999993088,[⟨10,3,0,13727818,29557199,10000000000⟩]⟩
theorem interval104_ok:interval104.valid:=by decide +kernel
def interval105a:Interval:=⟨2,15383746,16816509,925167299999998208,231291824999999552,0,-30453423625000002240,[⟨8,3,0,15419455,23645759,10000000000⟩]⟩
theorem interval105a_ok:interval105a.valid:=by decide +kernel
def interval105b:Interval:=⟨2,16816510,18249273,891370199999998976,222842549999999744,0,-29340935750000001280,[⟨8,3,0,14856170,23645759,10000000000⟩]⟩
theorem interval105b_ok:interval105b.valid:=by decide +kernel
def interval106:Interval:=⟨2,18249274,20693413,38608679519999991808,9652169879999997952,0,-122284132900000014336,[⟨29,27,0,2331442,85715879,10000000000⟩]⟩
theorem interval106_ok:interval106.valid:=by decide +kernel
def interval107:Interval:=⟨3,9437172,10662181,0,0,1204996229999997184,-57973707510000002816,[⟨12,3,0,13388847,35468639,10000000000⟩]⟩
theorem interval107_ok:interval107.valid:=by decide +kernel
def interval108a:Interval:=⟨3,10662182,11097957,0,0,1069226690000002432,-45976747670000000000,[⟨10,3,0,15274667,29557199,10000000000⟩]⟩
theorem interval108a_ok:interval108a.valid:=by decide +kernel
def interval108b:Interval:=⟨3,11097958,11533732,0,0,1059280110000004864,-45549044730000000000,[⟨10,3,0,15132573,29557199,10000000000⟩]⟩
theorem interval108b_ok:interval108b.valid:=by decide +kernel
def interval109:Interval:=⟨3,11533733,12188701,0,0,891370199999998976,-44865633400000002048,[⟨10,3,0,14856170,29557199,10000000000⟩]⟩
theorem interval109_ok:interval109.valid:=by decide +kernel
def interval110a:Interval:=⟨3,12188702,12450813,0,0,801356850000001280,-39266485649999998720,[⟨9,3,0,16027137,26601479,10000000000⟩]⟩
theorem interval110a_ok:interval110a.valid:=by decide +kernel
def interval110b:Interval:=⟨3,12450814,12712925,793538499999968384,158707699999993664,476123100000007680,-39200801899999997376,[⟨9,3,0,15870770,26601479,10000000000⟩]⟩
theorem interval110b_ok:interval110b.valid:=by decide +kernel
def interval111:Interval:=⟨3,12712926,13198913,2458198809999991808,433799789999995712,0,-44825978300000021824,[⟨10,3,0,14459993,29557199,10000000000⟩]⟩
theorem interval111_ok:interval111.valid:=by decide +kernel
def interval112a:Interval:=⟨3,13198914,13551179,1854334129999997184,337151659999999104,0,-33546590170000003456,[⟨8,3,0,16857583,23645759,10000000000⟩]⟩
theorem interval112a_ok:interval112a.valid:=by decide +kernel
def interval112b:Interval:=⟨3,13551180,13903445,1835314800000000768,333693600000000128,0,-33202513200000000128,[⟨8,3,0,16684680,23645759,10000000000⟩]⟩
theorem interval112b_ok:interval112b.valid:=by decide +kernel
def interval113a:Interval:=⟨3,13903446,14374876,2118560219999996416,378314324999999872,0,-38058421095000000384,[⟨9,3,0,15132573,26601479,10000000000⟩]⟩
theorem interval113a_ok:interval113a.valid:=by decide +kernel
def interval113b:Interval:=⟨3,14374877,14846307,2099033720000003072,374827449999999296,0,-37707641470000008000,[⟨9,3,0,14993098,26601479,10000000000⟩]⟩
theorem interval113b_ok:interval113b.valid:=by decide +kernel
def interval114:Interval:=⟨3,14846308,16189660,2024994300000013568,337499050000000768,0,-42052381630000008192,[⟨10,3,0,13499962,29557199,10000000000⟩]⟩
theorem interval114_ok:interval114.valid:=by decide +kernel
def interval115:Interval:=⟨3,16189661,18153669,1647338160000000256,274556360000000064,0,-34731379539999999808,[⟨9,3,0,13727818,26601479,10000000000⟩]⟩
theorem interval115_ok:interval115.valid:=by decide +kernel
def interval116:Interval:=⟨3,18153670,20693413,2269791719999991808,378298619999999360,0,-29777505660000003200,[⟨8,5,0,10808532,23645759,10000000000⟩]⟩
theorem interval116_ok:interval116.valid:=by decide +kernel
def interval117:Interval:=⟨6,15728622,15834387,0,0,0,-37486820350268958552,[⟨9,3,0,14589683,26601479,9649527821⟩,⟨16,5,1,13279233,21914189,350472179⟩]⟩
theorem interval117_ok:interval117.valid:=by decide +kernel
def interval118:Interval:=⟨6,15834388,15948675,0,0,0,-37486820350268958552,[⟨9,3,0,14589683,26601479,9649527821⟩,⟨16,5,1,13279233,21685613,350472179⟩]⟩
theorem interval118_ok:interval118.valid:=by decide +kernel
def interval119:Interval:=⟨6,15948676,16071684,0,0,0,-37175717790149864257,[⟨9,3,0,14459993,26601479,9655273791⟩,⟨16,5,1,13388533,21439595,344726209⟩]⟩
theorem interval119_ok:interval119.valid:=by decide +kernel
def interval120:Interval:=⟨6,16071685,16207058,0,0,0,-37784909987589768710,[⟨9,3,0,14459993,26601479,9683577230⟩,⟨20,3,1,12465446,32991727,316422770⟩]⟩
theorem interval120_ok:interval120.valid:=by decide +kernel
def interval121:Interval:=⟨6,16207059,16345780,0,0,0,-37440645845858434073,[⟨9,3,0,14459993,26601479,9674645171⟩,⟨18,3,1,14332588,26802843,325354829⟩]⟩
theorem interval121_ok:interval121.valid:=by decide +kernel
def interval122:Interval:=⟨6,16345781,16481219,0,0,0,-37121402920687964224,[⟨9,3,0,14332588,26601479,9711538462⟩,⟨18,3,1,14332588,26531965,288461538⟩]⟩
theorem interval122_ok:interval122.valid:=by decide +kernel
def interval123:Interval:=⟨6,16481220,16628108,0,0,0,-37277194002449149950,[⟨9,3,0,14332588,26601479,9721255050⟩,⟨19,3,1,13388847,29193907,278744950⟩]⟩
theorem interval123_ok:interval123.valid:=by decide +kernel
def interval124a:Interval:=⟨6,16628109,16726016,0,0,0,-26345879341800755952,[⟨7,3,0,16684680,20690039,9892091901⟩,⟨18,4,1,12961939,26042371,107908099⟩]⟩
theorem interval124a_ok:interval124a.valid:=by decide +kernel
def interval124b:Interval:=⟨6,16726017,16823924,0,0,0,-26345879341800755952,[⟨7,3,0,16684680,20690039,9892091901⟩,⟨18,4,1,12961939,25846555,107908099⟩]⟩
theorem interval124b_ok:interval124b.valid:=by decide +kernel
def interval125:Interval:=⟨6,16823925,17094216,1628921,152137,0,-22060152070000259688,[⟨6,4,0,15870613,17734319,10000000000⟩]⟩
theorem interval125_ok:interval125.valid:=by decide +kernel
def interval126:Interval:=⟨6,17094217,17647855,0,0,0,-27498233931297966200,[⟨7,4,0,14332431,20690039,9823685795⟩,⟨18,5,1,11830504,24198693,176314205⟩]⟩
theorem interval126_ok:interval126.valid:=by decide +kernel
def interval127a:Interval:=⟨6,17647856,18404778,1396333900000001792,139633390000000192,0,-26669977490000000064,[⟨7,4,0,13963339,20690039,10000000000⟩]⟩
theorem interval127a_ok:interval127a.valid:=by decide +kernel
def interval127b:Interval:=⟨6,18404779,19161701,1361277900000006400,136127790000000192,0,-26000407890000004672,[⟨7,4,0,13612779,20690039,10000000000⟩]⟩
theorem interval127b_ok:interval127b.valid:=by decide +kernel
def interval128:Interval:=⟨6,19161702,20693413,0,0,0,-24886922880000000000,[⟨7,4,0,12961939,20690039,10000000000⟩]⟩
theorem interval128_ok:interval128.valid:=by decide +kernel
def interval129:Interval:=⟨7,17825772,19014134,0,0,0,-26349696745998804720,[⟨7,4,0,13727661,20690039,9830567918⟩,⟨18,4,1,13499805,21466135,169432082⟩]⟩
theorem interval129_ok:interval129.valid:=by decide +kernel
def interval130:Interval:=⟨7,19014135,20693413,0,0,0,-24886922880000000000,[⟨7,4,0,12961939,20690039,10000000000⟩]⟩
theorem interval130_ok:interval130.valid:=by decide +kernel
def interval131:Interval:=⟨8,19922922,20693413,0,0,0,-24886922880000000000,[⟨7,4,0,12961939,20690039,10000000000⟩]⟩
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
    ·by_cases split11831616:W≤11831616
     ·exact ⟨interval102a,interval102a_ok,rfl,by change 11391791≤W; omega,by change W≤11831616; omega⟩
     ·exact ⟨interval102b,interval102b_ok,rfl,by change 11831617≤W; omega,by change W≤12271442; omega⟩
  ·by_cases split15383745:W≤15383745
   ·by_cases split13567718:W≤13567718
    ·exact ⟨interval103,interval103_ok,rfl,by change 12271443≤W; omega,by change W≤13567718; omega⟩
    ·exact ⟨interval104,interval104_ok,rfl,by change 13567719≤W; omega,by change W≤15383745; omega⟩
   ·by_cases split18249273:W≤18249273
    ·by_cases split16816509:W≤16816509
     ·exact ⟨interval105a,interval105a_ok,rfl,by change 15383746≤W; omega,by change W≤16816509; omega⟩
     ·exact ⟨interval105b,interval105b_ok,rfl,by change 16816510≤W; omega,by change W≤18249273; omega⟩
    ·exact ⟨interval106,interval106_ok,rfl,by change 18249274≤W; omega,by change W≤20693413; omega⟩
 ·by_cases split13198913:W≤13198913
  ·by_cases split11533732:W≤11533732
   ·by_cases split10662181:W≤10662181
    ·exact ⟨interval107,interval107_ok,rfl,by change 9437172≤W; omega,by change W≤10662181; omega⟩
    ·by_cases split11097957:W≤11097957
     ·exact ⟨interval108a,interval108a_ok,rfl,by change 10662182≤W; omega,by change W≤11097957; omega⟩
     ·exact ⟨interval108b,interval108b_ok,rfl,by change 11097958≤W; omega,by change W≤11533732; omega⟩
   ·by_cases split12188701:W≤12188701
    ·exact ⟨interval109,interval109_ok,rfl,by change 11533733≤W; omega,by change W≤12188701; omega⟩
    ·by_cases split12712925:W≤12712925
     ·by_cases split12450813:W≤12450813
      ·exact ⟨interval110a,interval110a_ok,rfl,by change 12188702≤W; omega,by change W≤12450813; omega⟩
      ·exact ⟨interval110b,interval110b_ok,rfl,by change 12450814≤W; omega,by change W≤12712925; omega⟩
     ·exact ⟨interval111,interval111_ok,rfl,by change 12712926≤W; omega,by change W≤13198913; omega⟩
  ·by_cases split14846307:W≤14846307
   ·by_cases split13903445:W≤13903445
    ·by_cases split13551179:W≤13551179
     ·exact ⟨interval112a,interval112a_ok,rfl,by change 13198914≤W; omega,by change W≤13551179; omega⟩
     ·exact ⟨interval112b,interval112b_ok,rfl,by change 13551180≤W; omega,by change W≤13903445; omega⟩
    ·by_cases split14374876:W≤14374876
     ·exact ⟨interval113a,interval113a_ok,rfl,by change 13903446≤W; omega,by change W≤14374876; omega⟩
     ·exact ⟨interval113b,interval113b_ok,rfl,by change 14374877≤W; omega,by change W≤14846307; omega⟩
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
       ·exact ⟨interval14,interval14_ok,rfl,by change 13631472≤W; omega,by change W≤13701716; omega⟩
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
        ·exact ⟨interval19b,interval19b_ok,rfl,by change 13914469≤W; omega,by change W≤13931771; omega⟩
      ·by_cases split13961622:W≤13961622
       ·by_cases split13946697:W≤13946697
        ·exact ⟨interval20a,interval20a_ok,rfl,by change 13931772≤W; omega,by change W≤13946697; omega⟩
        ·exact ⟨interval20b,interval20b_ok,rfl,by change 13946698≤W; omega,by change W≤13961622; omega⟩
       ·by_cases split13987741:W≤13987741
        ·by_cases split13974682:W≤13974682
         ·exact ⟨interval21a,interval21a_ok,rfl,by change 13961623≤W; omega,by change W≤13974682; omega⟩
         ·exact ⟨interval21b,interval21b_ok,rfl,by change 13974683≤W; omega,by change W≤13987741; omega⟩
        ·by_cases split13999169:W≤13999169
         ·exact ⟨interval22a,interval22a_ok,rfl,by change 13987742≤W; omega,by change W≤13999169; omega⟩
         ·exact ⟨interval22b,interval22b_ok,rfl,by change 13999170≤W; omega,by change W≤14010596; omega⟩
    ·by_cases split14068838:W≤14068838
     ·by_cases split14047132:W≤14047132
      ·by_cases split14030593:W≤14030593
       ·by_cases split14020595:W≤14020595
        ·exact ⟨interval23a,interval23a_ok,rfl,by change 14010597≤W; omega,by change W≤14020595; omega⟩
        ·exact ⟨interval23b,interval23b_ok,rfl,by change 14020596≤W; omega,by change W≤14030593; omega⟩
       ·by_cases split14038863:W≤14038863
        ·exact ⟨interval24a,interval24a_ok,rfl,by change 14030594≤W; omega,by change W≤14038863; omega⟩
        ·exact ⟨interval24b,interval24b_ok,rfl,by change 14038864≤W; omega,by change W≤14047132; omega⟩
      ·by_cases split14059535:W≤14059535
       ·by_cases split14053334:W≤14053334
        ·exact ⟨interval25a,interval25a_ok,rfl,by change 14047133≤W; omega,by change W≤14053334; omega⟩
        ·exact ⟨interval25b,interval25b_ok,rfl,by change 14053335≤W; omega,by change W≤14059535; omega⟩
       ·by_cases split14064187:W≤14064187
        ·exact ⟨interval26a,interval26a_ok,rfl,by change 14059536≤W; omega,by change W≤14064187; omega⟩
        ·exact ⟨interval26b,interval26b_ok,rfl,by change 14064188≤W; omega,by change W≤14068838; omega⟩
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
