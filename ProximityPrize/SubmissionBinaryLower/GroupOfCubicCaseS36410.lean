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
abbrev A:ℕ:=1477140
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
abbrev quotCap:ℕ:=49_999_000_000_000_000
structure Ticket where
 m:ℕ
 s:ℕ
 tilt:ℕ
 height:ℕ
 weight:ℕ
 multiplier:ℕ
/-- The doubled tilt and the demand have matching parity. A hit of
positive order k contributes 4k-3 to the polar bound. -/
def Ticket.demand (t:Ticket):ℕ:=2*t.m-t.tilt%2
def Ticket.mu (t:Ticket) (k:ℕ):ℕ:=
 t.m-(t.tilt%2+t.tilt*(4*min k t.m-3))/2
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
  t.weight+t.tilt*(2*upper-3*(wY-1))<t.demand*A ∧
  max (t.resultantHeight:ℚ) (arklibBoundPowQ 1 (t.degree upper) t.resultantHeight)≤quotCap)
structure Interval where
 lower:ℕ
 upper:ℕ
 ceiling:ℤ
 tickets:List Ticket
def Interval.cutoff (c:Interval):ℕ:=
 c.tickets.foldr (fun t n=> max t.m n) 0
def Interval.orderCost (c:Interval) (k:ℕ):ℤ:=
 (c.tickets.map (fun t=> (t.multiplier:ℤ)*t.orderCost k)).sum
def Interval.base (c:Interval):ℤ:=
 (c.tickets.map (fun t=> (t.multiplier:ℤ)*t.base c.lower)).sum
def Interval.valid (c:Interval):Prop:=
 c.tickets.all (Ticket.valid c.upper)=true ∧
 (List.range (c.cutoff+1)).all (fun k=>decide (c.orderCost k≤c.ceiling))=true ∧
 (N:ℤ)*c.ceiling<c.base
instance (c:Interval):Decidable c.valid:=by
 unfold Interval.valid
 infer_instance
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
theorem sum_orderCost {ι:Type*} [Fintype ι] (tickets:List Ticket) (k:ι→ℕ):
  (∑ i,(tickets.map (fun t=> (t.multiplier:ℤ)*t.orderCost (k i))).sum) =
  (tickets.map (fun t=> (t.multiplier:ℤ) * ↑(∑ i,t.orderCost (k i)))).sum:=by
 induction tickets with
 | nil=> simp
 | cons t ts ih=>
  simp only[List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih,Nat.cast_sum,Finset.mul_sum]
theorem exists_ticket {ι:Type*} [Fintype ι] (c:Interval) (hc:c.valid) (k:ι→ℕ)
  (hN:Fintype.card ι=N):
  ∃ t∈c.tickets,(↑(∑ i,t.orderCost (k i)):ℤ)<t.base c.lower:=by
 classical
 by_contra! hnone
 have per (i:ι) (_:i∈Finset.univ): c.orderCost (k i)≤c.ceiling:=by
  rw[← clipped_orderCost c (k i)]
  exact of_decide_eq_true (List.all_eq_true.mp hc.2.1 _ (List.mem_range.mpr (by omega)))
 have tally:=Finset.sum_le_sum per
 rw[Finset.sum_const,Finset.card_univ,hN,nsmul_eq_mul] at tally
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
 exact (not_lt_of_ge (hcost.trans tally)) hc.2.2
def pol71_0_sub0:Interval:=⟨3145722,3294465,682907853221839413,[⟨13,3,0,14831229,38405639,76217157⟩,⟨25,5,1,8264511,68936651,9887486⟩]⟩
theorem pol71_0_sub0_ok:pol71_0_sub0.valid:=by decide +kernel
def pol71_0_sub1:Interval:=⟨3294466,3443209,682907853221839413,[⟨13,3,0,14831229,38405639,76217157⟩,⟨25,5,1,8264511,68639163,9887486⟩]⟩
theorem pol71_0_sub1_ok:pol71_0_sub1.valid:=by decide +kernel
def pol71_1_sub0:Interval:=⟨3443210,3594243,11503349836307831152,[⟨12,3,0,16000208,35451359,1367140631⟩,⟨26,5,1,7902547,71291375,176002288⟩]⟩
theorem pol71_1_sub0_ok:pol71_1_sub0.valid:=by decide +kernel
def pol71_1_sub1:Interval:=⟨3594244,3745276,3815608609517375496,[⟨12,3,0,15844107,35451359,457942072⟩,⟨26,5,1,7941192,70989309,58095059⟩]⟩
theorem pol71_1_sub1_ok:pol71_1_sub1.valid:=by decide +kernel
def pol71_2_sub0:Interval:=⟨3745277,3899358,3756836263441937023,[⟨12,3,0,15844107,35451359,459044819⟩,⟨24,5,1,8661223,64772585,58095059⟩]⟩
theorem pol71_2_sub0_ok:pol71_2_sub0.valid:=by decide +kernel
def pol71_2_sub1:Interval:=⟨3899359,4053440,11161613676314839874,[⟨12,3,0,15691022,35451359,1377134457⟩,⟨24,5,1,8661223,64464421,172601242⟩]⟩
theorem pol71_2_sub1_ok:pol71_2_sub1.valid:=by decide +kernel
def pol71_3_sub0:Interval:=⟨4053441,4210133,6587739888050733727,[⟨12,3,0,15691022,35451359,864791834⟩,⟨21,4,1,10055719,55288195,86300621⟩]⟩
theorem pol71_3_sub0_ok:pol71_3_sub0.valid:=by decide +kernel
def pol71_3_sub1:Interval:=⟨4210134,4366826,6628786008665871309,[⟨12,3,0,15691022,35451359,870180078⟩,⟨21,4,1,10118373,54974809,86300621⟩]⟩
theorem pol71_3_sub1_ok:pol71_3_sub1.valid:=by decide +kernel
def pol71_4_sub0:Interval:=⟨4366827,4520512,6591070590206655300,[⟨12,3,0,15540866,35451359,867089550⟩,⟨22,4,1,9581100,57621717,85474763⟩]⟩
theorem pol71_4_sub0_ok:pol71_4_sub0.valid:=by decide +kernel
def pol71_4_sub1:Interval:=⟨4520513,4674197,13260376048428657698,[⟨12,3,0,15540866,35451359,1744471303⟩,⟨22,4,1,9637963,57314347,170949526⟩]⟩
theorem pol71_4_sub1_ok:pol71_4_sub1.valid:=by decide +kernel
def pol71_5_sub0:Interval:=⟨4674198,4827679,1172807182525937870,[⟨13,3,0,14308535,38405639,145030013⟩,⟨21,4,1,10118373,54053103,14308535⟩]⟩
theorem pol71_5_sub0_ok:pol71_5_sub0.valid:=by decide +kernel
def pol71_5_sub1:Interval:=⟨4827680,4981161,3509559649159548768,[⟨13,3,0,14183568,38405639,437817959⟩,⟨21,4,1,10181813,53746139,42550704⟩]⟩
theorem pol71_5_sub1_ok:pol71_5_sub1.valid:=by decide +kernel
def pol71_6_sub0:Interval:=⟨4981162,5135303,126482341674871728,[⟨13,3,0,14183568,38405639,15668627⟩,⟨22,4,1,9695504,56392135,1519668⟩]⟩
theorem pol71_6_sub0_ok:pol71_6_sub0.valid:=by decide +kernel
def pol71_6_sub1:Interval:=⟨5135304,5289444,13285261164046173120,[⟨13,3,0,14060765,38405639,1667626688⟩,⟨22,4,1,9695504,56083853,154668415⟩]⟩
theorem pol71_6_sub1_ok:pol71_6_sub1.valid:=by decide +kernel
def pol71_7_sub0:Interval:=⟨5289445,5443887,430027132948575284,[⟨12,3,0,15107162,35451359,59348894⟩,⟨20,4,1,10790708,49866407,5395415⟩]⟩
theorem pol71_7_sub0_ok:pol71_7_sub0.valid:=by decide +kernel
def pol71_7_sub1:Interval:=⟨5443888,5598329,430027132948575284,[⟨12,3,0,15107162,35451359,59348894⟩,⟨20,4,1,10790708,49557523,5395415⟩]⟩
theorem pol71_7_sub1_ok:pol71_7_sub1.valid:=by decide +kernel
def pol71_8_sub0:Interval:=⟨5598330,5758158,440138288188644878,[⟨12,3,0,15107162,35451359,59915813⟩,⟨22,4,1,9753737,55146425,5395415⟩]⟩
theorem pol71_8_sub0_ok:pol71_8_sub0.valid:=by decide +kernel
def pol71_8_sub1:Interval:=⟨5758159,5917986,3052571696105737092,[⟨12,3,0,14967924,35451359,419410691⟩,⟨22,4,1,9753737,54826769,37419810⟩]⟩
theorem pol71_8_sub1_ok:pol71_8_sub1.valid:=by decide +kernel
def pol71_9_sub0:Interval:=⟨5917987,6083661,6171891582808520772,[⟨12,3,0,14967924,35451359,842243861⟩,⟨23,4,1,9306562,57449699,74839620⟩]⟩
theorem pol71_9_sub0_ok:pol71_9_sub0.valid:=by decide +kernel
def pol71_9_sub1:Interval:=⟨6083662,6249335,6115526603943581937,[⟨12,3,0,14831229,35451359,842243861⟩,⟨23,4,1,9306562,57118351,74156145⟩]⟩
theorem pol71_9_sub1_ok:pol71_9_sub1.valid:=by decide +kernel
def pol71_10_sub0:Interval:=⟨6249336,6418006,1779792125786197138,[⟨12,3,0,14831229,35451359,232569154⟩,⟨26,5,1,8019626,65643849,24718715⟩]⟩
theorem pol71_10_sub0_ok:pol71_10_sub0.valid:=by decide +kernel
def pol71_10_sub1:Interval:=⟨6418007,6586676,2645527802620074064,[⟨12,3,0,14697008,35451359,348853731⟩,⟨26,5,1,8019626,65306509,36742520⟩]⟩
theorem pol71_10_sub1_ok:pol71_10_sub1.valid:=by decide +kernel
def pol71_11_sub0:Interval:=⟨6586677,6754557,2645527802620074064,[⟨12,3,0,14697008,35451359,348853731⟩,⟨26,5,1,8019626,64970747,36742520⟩]⟩
theorem pol71_11_sub0_ok:pol71_11_sub0.valid:=by decide +kernel
def pol71_11_sub1:Interval:=⟨6754558,6922437,2634812879140197756,[⟨12,3,0,14565194,35451359,350585118⟩,⟨26,5,1,8059428,64634987,36412985⟩]⟩
theorem pol71_11_sub1_ok:pol71_11_sub1.valid:=by decide +kernel
def pol71_12_sub0:Interval:=⟨6922438,7091023,12966236102802997692,[⟨13,3,0,13477323,38405639,1698040244⟩,⟨22,4,1,9872327,52480695,148250553⟩]⟩
theorem pol71_12_sub0_ok:pol71_12_sub0.valid:=by decide +kernel
def pol71_12_sub1:Interval:=⟨7091024,7259608,13045542656829779160,[⟨13,3,0,13477323,38405639,1708426120⟩,⟨22,4,1,9932710,52143525,148250553⟩]⟩
theorem pol71_12_sub1_ok:pol71_12_sub1.valid:=by decide +kernel
def pol71_13_sub0:Interval:=⟨7259609,7426212,11867898289526081436,[⟨12,3,0,14435724,35451359,1702328153⟩,⟨21,4,1,10443731,48856037,144357240⟩]⟩
theorem pol71_13_sub0_ok:pol71_13_sub0.valid:=by decide +kernel
def pol71_13_sub1:Interval:=⟨7426213,7592816,1183947403589281445,[⟨12,3,0,14308535,35451359,171334679⟩,⟨21,4,1,10511330,48522829,14308535⟩]⟩
theorem pol71_13_sub1_ok:pol71_13_sub1.valid:=by decide +kernel
def pol71_14_sub0:Interval:=⟨7592817,7760998,5979854910292292680,[⟨12,3,0,14308535,35451359,859469896⟩,⟨22,4,1,9993836,51140745,71542675⟩]⟩
theorem pol71_14_sub0_ok:pol71_14_sub0.valid:=by decide +kernel
def pol71_14_sub1:Interval:=⟨7760999,7929180,740953552811876208,[⟨12,3,0,14183568,35451359,107433737⟩,⟨22,4,1,9993836,50804381,8864730⟩]⟩
theorem pol71_14_sub1_ok:pol71_14_sub1.valid:=by decide +kernel
def pol71_15_sub0:Interval:=⟨7929181,8101632,498806725482105264,[⟨12,3,0,14183568,35451359,71833651⟩,⟨23,4,1,9524904,53413757,5909820⟩]⟩
theorem pol71_15_sub0_ok:pol71_15_sub0.valid:=by decide +kernel
def pol71_15_sub1:Interval:=⟨8101633,8274083,3736218346653079840,[⟨12,3,0,14060765,35451359,546094496⟩,⟨23,4,1,9524904,53068855,42182295⟩]⟩
theorem pol71_15_sub1_ok:pol71_15_sub1.valid:=by decide +kernel
def pol71_16_sub0:Interval:=⟨8274084,8452762,11144870814425353805,[⟨12,3,0,14060765,35451359,1639082197⟩,⟨22,4,1,10055719,49757217,126546885⟩]⟩
theorem pol71_16_sub0_ok:pol71_16_sub0.valid:=by decide +kernel
def pol71_16_sub1:Interval:=⟨8452763,8631440,11049205309529491590,[⟨12,3,0,13940070,35451359,1639082197⟩,⟨22,4,1,10055719,49399861,125460630⟩]⟩
theorem pol71_16_sub1_ok:pol71_16_sub1.valid:=by decide +kernel
def pol71_17_sub0:Interval:=⟨8631441,8813265,368683934027682000,[⟨10,3,0,16321825,29542799,65917968⟩,⟨23,4,1,9581100,51990491,4570111⟩]⟩
theorem pol71_17_sub0_ok:pol71_17_sub0.valid:=by decide +kernel
def pol71_17_sub1:Interval:=⟨8813266,8995089,380224348282506000,[⟨10,3,0,16159416,29542799,68664550⟩,⟨23,4,1,9581100,51626843,4713163⟩]⟩
theorem pol71_17_sub1_ok:pol71_17_sub1.valid:=by decide +kernel
def pol71_18_sub0:Interval:=⟨8995090,9178054,144691612274961024,[⟨10,3,0,16159416,29542799,25592864⟩,⟨23,5,1,9306496,51260913,2019927⟩]⟩
theorem pol71_18_sub0_ok:pol71_18_sub0.valid:=by decide +kernel
def pol71_18_sub1:Interval:=⟨9178055,9361018,71633030929296256,[⟨10,3,0,16000208,29542799,12796432⟩,⟨23,5,1,9306496,50894985,1000013⟩]⟩
theorem pol71_18_sub1_ok:pol71_18_sub1.valid:=by decide +kernel
def pol71_19_sub0:Interval:=⟨9361019,9547011,1097937761693389441,[⟨12,3,0,13704791,35451359,159129992⟩,⟨25,5,1,8524821,56431559,13704791⟩]⟩
theorem pol71_19_sub0_ok:pol71_19_sub0.valid:=by decide +kernel
def pol71_19_sub1:Interval:=⟨9547012,9733004,1088749873301835855,[⟨12,3,0,13590105,35451359,159129992⟩,⟨25,5,1,8524821,56059573,13590105⟩]⟩
theorem pol71_19_sub1_ok:pol71_19_sub1.valid:=by decide +kernel
def pol71_20_sub0:Interval:=⟨9733005,9922300,654695236774039119,[⟨12,3,0,13590105,35451359,94969315⟩,⟨26,5,1,8140227,58635261,8154063⟩]⟩
theorem pol71_20_sub0_ok:pol71_20_sub0.valid:=by decide +kernel
def pol71_20_sub1:Interval:=⟨9922301,10111595,9787995837024700854,[⟨12,3,0,13477323,35451359,1431716650⟩,⟨26,5,1,8181238,58256671,121295907⟩]⟩
theorem pol71_20_sub1_ok:pol71_20_sub1.valid:=by decide +kernel
def pol71_21_sub0:Interval:=⟨10111596,10304911,10834967342575286592,[⟨12,3,0,13477323,35451359,1672884752⟩,⟨21,4,1,10862888,43098639,121295907⟩]⟩
theorem pol71_21_sub0_ok:pol71_21_sub0.valid:=by decide +kernel
def pol71_21_sub1:Interval:=⟨10304912,10498227,2686447155490911296,[⟨12,3,0,13366396,35451359,418221188⟩,⟨21,4,1,10862888,42712007,30074391⟩]⟩
theorem pol71_21_sub1_ok:pol71_21_sub1.valid:=by decide +kernel
def pol71_22_sub0:Interval:=⟨10498228,10691392,8805250204827225450,[⟨10,3,0,15393558,29542799,1680710767⟩,⟨22,4,1,10311109,45279957,107754906⟩]⟩
theorem pol71_22_sub0_ok:pol71_22_sub0.valid:=by decide +kernel
def pol71_22_sub1:Interval:=⟨10691393,10884556,632965350799880700,[⟨10,3,0,15393558,29542799,120817882⟩,⟨22,4,1,10376996,44893629,7696779⟩]⟩
theorem pol71_22_sub1_ok:pol71_22_sub1.valid:=by decide +kernel
def pol71_23_sub0:Interval:=⟨10884557,11080519,9773150621756548950,[⟨10,3,0,15249015,29542799,1936561286⟩,⟨20,3,1,12256717,38593143,106743105⟩]⟩
theorem pol71_23_sub0_ok:pol71_23_sub0.valid:=by decide +kernel
def pol71_23_sub1:Interval:=⟨11080520,11276481,1729569375414468000,[⟨10,3,0,15249015,29542799,343327915⟩,⟨20,3,1,12349925,38201219,18298818⟩]⟩
theorem pol71_23_sub1_ok:pol71_23_sub1.valid:=by decide +kernel
def pol71_24_sub0:Interval:=⟨11276482,11476537,585458451462062350,[⟨10,3,0,15107162,29542799,114881041⟩,⟨22,4,1,10443731,43709667,6474498⟩]⟩
theorem pol71_24_sub0_ok:pol71_24_sub0.valid:=by decide +kernel
def pol71_24_sub1:Interval:=⟨11476538,11676592,585458451462062350,[⟨10,3,0,15107162,29542799,114881041⟩,⟨22,4,1,10443731,43309557,6474498⟩]⟩
theorem pol71_24_sub1_ok:pol71_24_sub1.valid:=by decide +kernel
def pol71_25_sub0:Interval:=⟨11676593,11885535,104895405246573032,[⟨10,3,0,14967924,29542799,20243538⟩,⟨24,5,1,8997128,48800231,1247327⟩]⟩
theorem pol71_25_sub0_ok:pol71_25_sub0.valid:=by decide +kernel
def pol71_25_sub1:Interval:=⟨11885536,12094478,59392825666394584,[⟨10,3,0,14831229,29542799,11567736⟩,⟨24,5,1,8997128,48382345,706249⟩]⟩
theorem pol71_25_sub1_ok:pol71_25_sub1.valid:=by decide +kernel
def pol71_26_sub0:Interval:=⟨12094479,12313999,3740373864847176186,[⟨10,3,0,14831229,29542799,733870595⟩,⟨23,5,1,9469298,44989023,44493687⟩]⟩
theorem pol71_26_sub0_ok:pol71_26_sub0.valid:=by decide +kernel
def pol71_26_sub1:Interval:=⟨12314000,12533520,3706523890545407072,[⟨10,3,0,14697008,29542799,733870595⟩,⟨23,5,1,9469298,44549981,44091024⟩]⟩
theorem pol71_26_sub1_ok:pol71_26_sub1.valid:=by decide +kernel
def pol71_27_sub0:Interval:=⟨12533521,12763942,3673280951567054996,[⟨10,3,0,14565194,29542799,733870595⟩,⟨23,5,1,9469298,44089137,43695582⟩]⟩
theorem pol71_27_sub0_ok:pol71_27_sub0.valid:=by decide +kernel
def pol71_27_sub1:Interval:=⟨12763943,12994364,1231608580071512692,[⟨10,3,0,14565194,29542799,246058315⟩,⟨23,5,1,9524838,43628293,14565194⟩]⟩
theorem pol71_27_sub1_ok:pol71_27_sub1.valid:=by decide +kernel
def pol71_28_sub0:Interval:=⟨12994365,13226514,338387222719857300,[⟨10,3,0,14435724,29542799,68664550⟩,⟨24,4,1,9581100,46118273,3608931⟩]⟩
theorem pol71_28_sub0_ok:pol71_28_sub0.valid:=by decide +kernel
def pol71_28_sub1:Interval:=⟨13226515,13458663,4048756738510144595,[⟨10,3,0,14308535,29542799,828864818⟩,⟨24,4,1,9637963,45653975,42925605⟩]⟩
theorem pol71_28_sub1_ok:pol71_28_sub1.valid:=by decide +kernel
def pol71_29_sub0:Interval:=⟨13458664,13683569,2669533458505669460,[⟨10,3,0,14308535,29542799,549764933⟩,⟨23,4,1,10118373,42249883,28617070⟩]⟩
theorem pol71_29_sub0_ok:pol71_29_sub0.valid:=by decide +kernel
def pol71_29_sub1:Interval:=⟨13683570,13908474,7988428999790535744,[⟨10,3,0,14183568,29542799,1659635519⟩,⟨23,4,1,10181813,41800073,85101408⟩]⟩
theorem pol71_29_sub1_ok:pol71_29_sub1.valid:=by decide +kernel
def pol71_30_sub0:Interval:=⟨13908475,14148845,1596221134920531900,[⟨9,3,0,15249015,26588519,387481544⟩,⟨21,4,1,11396516,35410771,15249015⟩]⟩
theorem pol71_30_sub0_ok:pol71_30_sub0.valid:=by decide +kernel
def pol71_30_sub1:Interval:=⟨14148846,14389215,796274238722192615,[⟨9,3,0,15107162,26588519,195110003⟩,⟨21,4,1,11477059,34930031,7553581⟩]⟩
theorem pol71_30_sub1_ok:pol71_30_sub1.valid:=by decide +kernel
def pol71_31_sub0:Interval:=⟨14389216,14647272,442667297567248446,[⟨9,3,0,15107162,26588519,108012513⟩,⟨21,5,1,10649121,34413917,4316332⟩]⟩
theorem pol71_31_sub0_ok:pol71_31_sub0.valid:=by decide +kernel
def pol71_31_sub1:Interval:=⟨14647273,14905328,1023370532707239948,[⟨9,3,0,14967924,26588519,252029197⟩,⟨21,5,1,10649121,33897805,9978616⟩]⟩
theorem pol71_31_sub1_ok:pol71_31_sub1.valid:=by decide +kernel
def pol71_32_sub0:Interval:=⟨14905329,15191334,467740543816796590,[⟨10,3,0,13821429,29542799,101853270⟩,⟨20,5,1,11317030,30371513,4607143⟩]⟩
theorem pol71_32_sub0_ok:pol71_32_sub0.valid:=by decide +kernel
def pol71_32_sub1:Interval:=⟨15191335,15477339,1391379949620738830,[⟨10,3,0,13704791,29542799,305559810⟩,⟨20,5,1,11317030,29799503,13704791⟩]⟩
theorem pol71_32_sub1_ok:pol71_32_sub1.valid:=by decide +kernel
def pol71_33_sub0:Interval:=⟨15477340,15772275,5184034731099308436,[⟨8,3,0,15844107,23634239,1545513728⟩,⟨19,5,1,12074326,26255351,47532321⟩]⟩
theorem pol71_33_sub0_ok:pol71_33_sub0.valid:=by decide +kernel
def pol71_33_sub1:Interval:=⟨15772276,16067211,2566973418395979428,[⟨8,3,0,15691022,23634239,772756864⟩,⟨19,5,1,12074326,25665479,23536533⟩]⟩
theorem pol71_33_sub1_ok:pol71_33_sub1.valid:=by decide +kernel
def pol71_34_sub0:Interval:=⟨16067212,16377863,376414259447822562,[⟨9,3,0,14435724,26588519,97318184⟩,⟨19,5,1,12164773,25044175,3608931⟩]⟩
theorem pol71_34_sub0_ok:pol71_34_sub0.valid:=by decide +kernel
def pol71_34_sub1:Interval:=⟨16377864,16688515,1492391127956796570,[⟨9,3,0,14308535,26588519,389272736⟩,⟨19,5,1,12164773,24422871,14308535⟩]⟩
theorem pol71_34_sub1_ok:pol71_34_sub1.valid:=by decide +kernel
def pol71_35_sub0:Interval:=⟨16688516,17002007,19911739300729209,[⟨8,4,0,13590039,23634239,5395321⟩,⟨21,5,1,10790642,29704447,382818⟩]⟩
theorem pol71_35_sub0_ok:pol71_35_sub0.valid:=by decide +kernel
def pol71_35_sub1:Interval:=⟨17002008,17315499,5490185545015864254,[⟨8,4,0,13477257,23634239,1553383546⟩,⟨21,5,1,10862822,29077463,67386285⟩]⟩
theorem pol71_35_sub1_ok:pol71_35_sub1.valid:=by decide +kernel
def pol71_36:Interval:=⟨17315500,20693413,1937660556,[⟨6,4,0,13940004,17725679,1⟩]⟩
theorem pol71_36_ok:pol71_36.valid:=by decide +kernel
theorem interval_cover (W:ℕ) (hlo:3*(wY-1)≤W) (hhi:W≤20693413):
  ∃ c:Interval,c.valid∧c.lower≤W∧W≤c.upper:=by
 norm_num[wY] at hlo
 by_cases cut18:W≤8995089
 ·by_cases cut9:W≤5917986
  ·by_cases cut4:W≤4366826
   ·by_cases cut2:W≤3745276
    ·by_cases cut1:W≤3443209
     ·by_cases hpol71_0_3294465:W≤3294465
      ·exact ⟨pol71_0_sub0,pol71_0_sub0_ok,by change 3145722≤W; omega,by change W≤3294465; omega⟩
      ·exact ⟨pol71_0_sub1,pol71_0_sub1_ok,by change 3294466≤W; omega,by change W≤3443209; omega⟩
     ·by_cases hpol71_1_3594243:W≤3594243
      ·exact ⟨pol71_1_sub0,pol71_1_sub0_ok,by change 3443210≤W; omega,by change W≤3594243; omega⟩
      ·exact ⟨pol71_1_sub1,pol71_1_sub1_ok,by change 3594244≤W; omega,by change W≤3745276; omega⟩
    ·by_cases cut3:W≤4053440
     ·by_cases hpol71_2_3899358:W≤3899358
      ·exact ⟨pol71_2_sub0,pol71_2_sub0_ok,by change 3745277≤W; omega,by change W≤3899358; omega⟩
      ·exact ⟨pol71_2_sub1,pol71_2_sub1_ok,by change 3899359≤W; omega,by change W≤4053440; omega⟩
     ·by_cases hpol71_3_4210133:W≤4210133
      ·exact ⟨pol71_3_sub0,pol71_3_sub0_ok,by change 4053441≤W; omega,by change W≤4210133; omega⟩
      ·exact ⟨pol71_3_sub1,pol71_3_sub1_ok,by change 4210134≤W; omega,by change W≤4366826; omega⟩
   ·by_cases cut6:W≤4981161
    ·by_cases cut5:W≤4674197
     ·by_cases hpol71_4_4520512:W≤4520512
      ·exact ⟨pol71_4_sub0,pol71_4_sub0_ok,by change 4366827≤W; omega,by change W≤4520512; omega⟩
      ·exact ⟨pol71_4_sub1,pol71_4_sub1_ok,by change 4520513≤W; omega,by change W≤4674197; omega⟩
     ·by_cases hpol71_5_4827679:W≤4827679
      ·exact ⟨pol71_5_sub0,pol71_5_sub0_ok,by change 4674198≤W; omega,by change W≤4827679; omega⟩
      ·exact ⟨pol71_5_sub1,pol71_5_sub1_ok,by change 4827680≤W; omega,by change W≤4981161; omega⟩
    ·by_cases cut7:W≤5289444
     ·by_cases hpol71_6_5135303:W≤5135303
      ·exact ⟨pol71_6_sub0,pol71_6_sub0_ok,by change 4981162≤W; omega,by change W≤5135303; omega⟩
      ·exact ⟨pol71_6_sub1,pol71_6_sub1_ok,by change 5135304≤W; omega,by change W≤5289444; omega⟩
     ·by_cases cut8:W≤5598329
      ·by_cases hpol71_7_5443887:W≤5443887
       ·exact ⟨pol71_7_sub0,pol71_7_sub0_ok,by change 5289445≤W; omega,by change W≤5443887; omega⟩
       ·exact ⟨pol71_7_sub1,pol71_7_sub1_ok,by change 5443888≤W; omega,by change W≤5598329; omega⟩
      ·by_cases hpol71_8_5758158:W≤5758158
       ·exact ⟨pol71_8_sub0,pol71_8_sub0_ok,by change 5598330≤W; omega,by change W≤5758158; omega⟩
       ·exact ⟨pol71_8_sub1,pol71_8_sub1_ok,by change 5758159≤W; omega,by change W≤5917986; omega⟩
  ·by_cases cut13:W≤7259608
   ·by_cases cut11:W≤6586676
    ·by_cases cut10:W≤6249335
     ·by_cases hpol71_9_6083661:W≤6083661
      ·exact ⟨pol71_9_sub0,pol71_9_sub0_ok,by change 5917987≤W; omega,by change W≤6083661; omega⟩
      ·exact ⟨pol71_9_sub1,pol71_9_sub1_ok,by change 6083662≤W; omega,by change W≤6249335; omega⟩
     ·by_cases hpol71_10_6418006:W≤6418006
      ·exact ⟨pol71_10_sub0,pol71_10_sub0_ok,by change 6249336≤W; omega,by change W≤6418006; omega⟩
      ·exact ⟨pol71_10_sub1,pol71_10_sub1_ok,by change 6418007≤W; omega,by change W≤6586676; omega⟩
    ·by_cases cut12:W≤6922437
     ·by_cases hpol71_11_6754557:W≤6754557
      ·exact ⟨pol71_11_sub0,pol71_11_sub0_ok,by change 6586677≤W; omega,by change W≤6754557; omega⟩
      ·exact ⟨pol71_11_sub1,pol71_11_sub1_ok,by change 6754558≤W; omega,by change W≤6922437; omega⟩
     ·by_cases hpol71_12_7091023:W≤7091023
      ·exact ⟨pol71_12_sub0,pol71_12_sub0_ok,by change 6922438≤W; omega,by change W≤7091023; omega⟩
      ·exact ⟨pol71_12_sub1,pol71_12_sub1_ok,by change 7091024≤W; omega,by change W≤7259608; omega⟩
   ·by_cases cut15:W≤7929180
    ·by_cases cut14:W≤7592816
     ·by_cases hpol71_13_7426212:W≤7426212
      ·exact ⟨pol71_13_sub0,pol71_13_sub0_ok,by change 7259609≤W; omega,by change W≤7426212; omega⟩
      ·exact ⟨pol71_13_sub1,pol71_13_sub1_ok,by change 7426213≤W; omega,by change W≤7592816; omega⟩
     ·by_cases hpol71_14_7760998:W≤7760998
      ·exact ⟨pol71_14_sub0,pol71_14_sub0_ok,by change 7592817≤W; omega,by change W≤7760998; omega⟩
      ·exact ⟨pol71_14_sub1,pol71_14_sub1_ok,by change 7760999≤W; omega,by change W≤7929180; omega⟩
    ·by_cases cut16:W≤8274083
     ·by_cases hpol71_15_8101632:W≤8101632
      ·exact ⟨pol71_15_sub0,pol71_15_sub0_ok,by change 7929181≤W; omega,by change W≤8101632; omega⟩
      ·exact ⟨pol71_15_sub1,pol71_15_sub1_ok,by change 8101633≤W; omega,by change W≤8274083; omega⟩
     ·by_cases cut17:W≤8631440
      ·by_cases hpol71_16_8452762:W≤8452762
       ·exact ⟨pol71_16_sub0,pol71_16_sub0_ok,by change 8274084≤W; omega,by change W≤8452762; omega⟩
       ·exact ⟨pol71_16_sub1,pol71_16_sub1_ok,by change 8452763≤W; omega,by change W≤8631440; omega⟩
      ·by_cases hpol71_17_8813265:W≤8813265
       ·exact ⟨pol71_17_sub0,pol71_17_sub0_ok,by change 8631441≤W; omega,by change W≤8813265; omega⟩
       ·exact ⟨pol71_17_sub1,pol71_17_sub1_ok,by change 8813266≤W; omega,by change W≤8995089; omega⟩
 ·by_cases cut27:W≤12533520
  ·by_cases cut22:W≤10498227
   ·by_cases cut20:W≤9733004
    ·by_cases cut19:W≤9361018
     ·by_cases hpol71_18_9178054:W≤9178054
      ·exact ⟨pol71_18_sub0,pol71_18_sub0_ok,by change 8995090≤W; omega,by change W≤9178054; omega⟩
      ·exact ⟨pol71_18_sub1,pol71_18_sub1_ok,by change 9178055≤W; omega,by change W≤9361018; omega⟩
     ·by_cases hpol71_19_9547011:W≤9547011
      ·exact ⟨pol71_19_sub0,pol71_19_sub0_ok,by change 9361019≤W; omega,by change W≤9547011; omega⟩
      ·exact ⟨pol71_19_sub1,pol71_19_sub1_ok,by change 9547012≤W; omega,by change W≤9733004; omega⟩
    ·by_cases cut21:W≤10111595
     ·by_cases hpol71_20_9922300:W≤9922300
      ·exact ⟨pol71_20_sub0,pol71_20_sub0_ok,by change 9733005≤W; omega,by change W≤9922300; omega⟩
      ·exact ⟨pol71_20_sub1,pol71_20_sub1_ok,by change 9922301≤W; omega,by change W≤10111595; omega⟩
     ·by_cases hpol71_21_10304911:W≤10304911
      ·exact ⟨pol71_21_sub0,pol71_21_sub0_ok,by change 10111596≤W; omega,by change W≤10304911; omega⟩
      ·exact ⟨pol71_21_sub1,pol71_21_sub1_ok,by change 10304912≤W; omega,by change W≤10498227; omega⟩
   ·by_cases cut24:W≤11276481
    ·by_cases cut23:W≤10884556
     ·by_cases hpol71_22_10691392:W≤10691392
      ·exact ⟨pol71_22_sub0,pol71_22_sub0_ok,by change 10498228≤W; omega,by change W≤10691392; omega⟩
      ·exact ⟨pol71_22_sub1,pol71_22_sub1_ok,by change 10691393≤W; omega,by change W≤10884556; omega⟩
     ·by_cases hpol71_23_11080519:W≤11080519
      ·exact ⟨pol71_23_sub0,pol71_23_sub0_ok,by change 10884557≤W; omega,by change W≤11080519; omega⟩
      ·exact ⟨pol71_23_sub1,pol71_23_sub1_ok,by change 11080520≤W; omega,by change W≤11276481; omega⟩
    ·by_cases cut25:W≤11676592
     ·by_cases hpol71_24_11476537:W≤11476537
      ·exact ⟨pol71_24_sub0,pol71_24_sub0_ok,by change 11276482≤W; omega,by change W≤11476537; omega⟩
      ·exact ⟨pol71_24_sub1,pol71_24_sub1_ok,by change 11476538≤W; omega,by change W≤11676592; omega⟩
     ·by_cases cut26:W≤12094478
      ·by_cases hpol71_25_11885535:W≤11885535
       ·exact ⟨pol71_25_sub0,pol71_25_sub0_ok,by change 11676593≤W; omega,by change W≤11885535; omega⟩
       ·exact ⟨pol71_25_sub1,pol71_25_sub1_ok,by change 11885536≤W; omega,by change W≤12094478; omega⟩
      ·by_cases hpol71_26_12313999:W≤12313999
       ·exact ⟨pol71_26_sub0,pol71_26_sub0_ok,by change 12094479≤W; omega,by change W≤12313999; omega⟩
       ·exact ⟨pol71_26_sub1,pol71_26_sub1_ok,by change 12314000≤W; omega,by change W≤12533520; omega⟩
  ·by_cases cut32:W≤14905328
   ·by_cases cut29:W≤13458663
    ·by_cases cut28:W≤12994364
     ·by_cases hpol71_27_12763942:W≤12763942
      ·exact ⟨pol71_27_sub0,pol71_27_sub0_ok,by change 12533521≤W; omega,by change W≤12763942; omega⟩
      ·exact ⟨pol71_27_sub1,pol71_27_sub1_ok,by change 12763943≤W; omega,by change W≤12994364; omega⟩
     ·by_cases hpol71_28_13226514:W≤13226514
      ·exact ⟨pol71_28_sub0,pol71_28_sub0_ok,by change 12994365≤W; omega,by change W≤13226514; omega⟩
      ·exact ⟨pol71_28_sub1,pol71_28_sub1_ok,by change 13226515≤W; omega,by change W≤13458663; omega⟩
    ·by_cases cut30:W≤13908474
     ·by_cases hpol71_29_13683569:W≤13683569
      ·exact ⟨pol71_29_sub0,pol71_29_sub0_ok,by change 13458664≤W; omega,by change W≤13683569; omega⟩
      ·exact ⟨pol71_29_sub1,pol71_29_sub1_ok,by change 13683570≤W; omega,by change W≤13908474; omega⟩
     ·by_cases cut31:W≤14389215
      ·by_cases hpol71_30_14148845:W≤14148845
       ·exact ⟨pol71_30_sub0,pol71_30_sub0_ok,by change 13908475≤W; omega,by change W≤14148845; omega⟩
       ·exact ⟨pol71_30_sub1,pol71_30_sub1_ok,by change 14148846≤W; omega,by change W≤14389215; omega⟩
      ·by_cases hpol71_31_14647272:W≤14647272
       ·exact ⟨pol71_31_sub0,pol71_31_sub0_ok,by change 14389216≤W; omega,by change W≤14647272; omega⟩
       ·exact ⟨pol71_31_sub1,pol71_31_sub1_ok,by change 14647273≤W; omega,by change W≤14905328; omega⟩
   ·by_cases cut34:W≤16067211
    ·by_cases cut33:W≤15477339
     ·by_cases hpol71_32_15191334:W≤15191334
      ·exact ⟨pol71_32_sub0,pol71_32_sub0_ok,by change 14905329≤W; omega,by change W≤15191334; omega⟩
      ·exact ⟨pol71_32_sub1,pol71_32_sub1_ok,by change 15191335≤W; omega,by change W≤15477339; omega⟩
     ·by_cases hpol71_33_15772275:W≤15772275
      ·exact ⟨pol71_33_sub0,pol71_33_sub0_ok,by change 15477340≤W; omega,by change W≤15772275; omega⟩
      ·exact ⟨pol71_33_sub1,pol71_33_sub1_ok,by change 15772276≤W; omega,by change W≤16067211; omega⟩
    ·by_cases cut35:W≤16688515
     ·by_cases hpol71_34_16377863:W≤16377863
      ·exact ⟨pol71_34_sub0,pol71_34_sub0_ok,by change 16067212≤W; omega,by change W≤16377863; omega⟩
      ·exact ⟨pol71_34_sub1,pol71_34_sub1_ok,by change 16377864≤W; omega,by change W≤16688515; omega⟩
     ·by_cases cut36:W≤17315499
      ·by_cases hpol71_35_17002007:W≤17002007
       ·exact ⟨pol71_35_sub0,pol71_35_sub0_ok,by change 16688516≤W; omega,by change W≤17002007; omega⟩
       ·exact ⟨pol71_35_sub1,pol71_35_sub1_ok,by change 17002008≤W; omega,by change W≤17315499; omega⟩
      ·exact ⟨pol71_36,pol71_36_ok,by change 17315500≤W; omega,by change W≤20693413; omega⟩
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
:
 ∃ R:Tri,R≠0∧R.natDegree≤t.degree c.upper∧
  (∀ j a,((R.coeff j).coeff a).natDegree≤t.resultantHeight) ∧
  ∀(z:Fld) (P:Fld[X]) (S:Finset Idx),P.natDegree≤wY→A≤S.card →
   (∀ i∈S,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
   evalContact (evalZContact F z) P=0 →
   triEval (CubicPolar67.polar F) z P≠0 → triEval R z P=0:=by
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
 intro z P S deg many hit van nonzero
 have hv : (CubicPolar67.polar (evalZContact F z)).eval P ≠ 0 := by
  rw [CubicPolar67.special]
  exact nonzero
 have hdegz : (evalZContact F z).natDegree ≤ 3 :=
  (natDegree_map_le).trans hD.le
 have gap:(∑ i,if i∈S then 4*k i-3 else 0)≤2*W-3*(wY-1):=by
  refine CubicPolar67.hit_bound BinaryIRSProfile.domain (fun i=> (linePow u₀ u₁ 1 i).eval z)
   S deg (fun i hi=> by simpa [eval_linePow] using hit i hi)
   (fun e=> (f e).eval z) (evalZContact F z) ?_ hdegz
   (specialize_degree wY W F hW.le z) hWmin hv k
   (fun i=>twOrdGE_evalZLocal_sum (BinaryIRSProfile.domain i) (linePow u₀ u₁ 1 i) f z (hk i).1)
  rw [hF,evalZContact_sum_kerD]
 have hbudget: t.weight<∑ i∈S,2*μ i:=by
  have pt (i:Idx): (if i∈S then t.demand else 0)≤
    (if i∈S then 2*μ i else 0)+t.tilt*(if i∈S then 4*k i-3 else 0):=by
   by_cases hi:i∈S
   ·simp only [if_pos hi]
    have q:=Nat.mul_le_mul_left t.tilt (show 4*min (k i) t.m-3≤4*k i-3 by omega)
    unfold μ Ticket.mu Ticket.demand
    omega
   ·simp[hi]
  have pts:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pt i)
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter,←Finset.sum_filter] at pts
  have fs:(Finset.univ:Finset Idx).filter (·∈S)=S:=by ext i;simp
  rw[fs,Finset.sum_const,smul_eq_mul,mul_comm] at pts
  have aa:=Nat.mul_le_mul_left t.demand many
  have bb:=Nat.mul_le_mul_left t.tilt (gap.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hhi) (3*(wY-1))))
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
 have hweight:=wdegBiDom_coeff_le_of_wdeg (W:=W) (le_refl (wdeg wY F)) 3 hf3
 have hWmin:3*(wY-1)≤W:=by omega
 classical
 let zeros:=S.filter fun z=>triEval (CubicPolar67.polar F) z (P z)=0
 let clean:=S.filter fun z=>triEval (CubicPolar67.polar F) z (P z)≠0
 have liftMatch: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i:=
  fun z hz i hi=> (hmatch z hz i).mp hi
 have pNonzero : CubicPolar67.polar F ≠ 0 :=
  CubicPolar67.polar_ne F hirr hdeg hirr.prime
 have free:(zeros.card:ℚ)≤1000000000000:=by
  refine (card_le_of_biPoly_pow u₀ u₁ 1 le_rfl (CubicPolar67.polar F) 38 390 pNonzero
    (CubicPolar67.y_bound (B:=19) F hW (by decide)) (CubicPolar67.seed_bound F hZ)
    zeros P Az (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).1) (fun z hz=>(Finset.mem_filter.mp hz).2)
    (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.1)
    (fun z hz i hi=> by simpa only [pow_one] using liftMatch z (Finset.mem_filter.mp hz).1 i hi)
    (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.2)).trans ?_
  unfold arklibBoundPowQ
  norm_num[N,wY,A]
 have hclean:(clean.card:ℚ)≤quotCap:=by
   obtain ⟨f,hF,_⟩:=(mem_kerD_iff_exists_unique_coords (wY:=wY) (W:=W) (s:=3) (by decide) F).mp
    ⟨hD,hdeg.le,le_rfl⟩
   let L (i:Idx):= ∑ e,locC (f e) *
    kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ 1 i) e.1
   let k (i:Idx):=exactTwOrd (L i)
   have hL (i:Idx):L i≠0:=localShift_ne_zero _ _ f (hF ▸ hirr.ne_zero)
   have hk (i:Idx):twOrdGE (L i) (k i)∧∃ p q,p+q=k i∧twCoeff (L i) p q≠0:=
    ⟨twOrdGE_exactTwOrd (hL i),exists_twCoeff_exactTwOrd (hL i)⟩
   obtain ⟨c,hc,hcl,hcu⟩:=interval_cover W hWmin hW
   obtain ⟨t,ht,hs⟩:=exists_ticket c hc k BinaryIRSProfile.card_index
   have ht':=List.all_eq_true.mp hc.1 t ht
   obtain ⟨R,ne,deg,high,van⟩:=cubicRecovery60 u₀ u₁ f F hF hirr hdeg rfl (hZ.trans (by decide)) k hk c t ht'
    hcl hcu hWmin hs
   unfold Ticket.valid at ht'
   have cap:=(of_decide_eq_true ht').2.2.2.2
   exact (card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R (t.degree c.upper) t.resultantHeight ne deg high
    clean P Az (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).1)
    (fun z hz=> by
     obtain ⟨hzS,hne⟩:=Finset.mem_filter.mp hz
     exact van z (P z) (Az z) (hP z hzS).1 (hP z hzS).2.1 (liftMatch z hzS) (hvan z hzS) hne)
    (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.1)
    (fun z hz i hi=>by simpa only [pow_one] using liftMatch z (Finset.mem_filter.mp hz).1 i hi)
    (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.2)).trans cap
 have hsub:S ⊆ clean ∪ zeros:=by
  intro z hz
  by_cases test:triEval (CubicPolar67.polar F) z (P z)=0 <;> simp[clean,zeros,hz,test]
 have hsplit:=(Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
 have hzn:zeros.card≤1000000000000:=by exact_mod_cast free
 have hcleann:clean.card≤quotCap:=by exact_mod_cast hclean
 unfold quotCap at hcleann
 omega
