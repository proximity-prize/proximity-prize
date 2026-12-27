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
abbrev A:ℕ:=1477060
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
def pol71_0:Interval:=⟨3145722,3423351,7929657795008316108,[⟨13,3,0,14828460,38403559,885168957⟩,⟨25,5,1,8262968,68674959,114831043⟩]⟩
theorem pol71_0_ok:pol71_0.valid:=by decide +kernel
def pol71_1:Interval:=⟨3423352,3696704,7451264280872433088,[⟨12,3,0,15997222,35449439,887420777⟩,⟨26,5,1,7939709,71082373,112579223⟩]⟩
theorem pol71_1_ok:pol71_1.valid:=by decide +kernel
def pol71_2:Interval:=⟨3696705,3985374,7263286093685639315,[⟨12,3,0,15841149,35449439,887660841⟩,⟨24,5,1,8659606,64596793,112339159⟩]⟩
theorem pol71_2_ok:pol71_2.valid:=by decide +kernel
def pol71_3:Interval:=⟨3985375,4277959,6925204952530034788,[⟨12,3,0,15688093,35449439,909261586⟩,⟨21,4,1,10053842,55149263,90738414⟩]⟩
theorem pol71_3_ok:pol71_3.valid:=by decide +kernel
def pol71_4:Interval:=⟨4277960,4561284,6814230895749075463,[⟨12,3,0,15537965,35449439,910881389⟩,⟨20,4,1,10647199,51628493,89118611⟩]⟩
theorem pol71_4_ok:pol71_4.valid:=by decide +kernel
def pol71_5:Interval:=⟨4561285,4840534,7357686227518161500,[⟨13,3,0,14305864,38403559,910709975⟩,⟨21,4,1,10116484,54024113,89290025⟩]⟩
theorem pol71_5_ok:pol71_5.valid:=by decide +kernel
def pol71_6:Interval:=⟨4840535,5105109,7308032833480175075,[⟨13,3,0,14180921,38403559,910709975⟩,⟨21,4,1,10179912,53494963,89290025⟩]⟩
theorem pol71_6_ok:pol71_6.valid:=by decide +kernel
def pol71_7:Interval:=⟨5105110,5358958,7246143074805648154,[⟨13,3,0,14058140,38403559,914282979⟩,⟨16,3,1,14180921,38216665,13573736⟩,⟨22,4,1,9693694,55941385,72143285⟩]⟩
theorem pol71_7_ok:pol71_7.valid:=by decide +kernel
def pol71_8:Interval:=⟨5358959,5643689,6799865094175047250,[⟨12,3,0,15104342,35449439,623361375⟩,⟨13,3,0,13937468,38403559,292723645⟩,⟨20,4,1,10788693,49463683,83914980⟩]⟩
theorem pol71_8_ok:pol71_8.valid:=by decide +kernel
def pol71_9:Interval:=⟨5643690,5940719,6861591308553500790,[⟨12,3,0,14965130,35449439,903458701⟩,⟨24,5,1,8752975,60686103,96541299⟩]⟩
theorem pol71_9_ok:pol71_9.valid:=by decide +kernel
def pol71_10:Interval:=⟨5940720,6244511,6809361087171922380,[⟨12,3,0,14828460,35449439,903458701⟩,⟨24,5,1,8752975,60078519,96541299⟩]⟩
theorem pol71_10_ok:pol71_10.valid:=by decide +kernel
def pol71_11:Interval:=⟨6244512,6559560,6749191227939994912,[⟨12,3,0,14694264,35449439,905040146⟩,⟨24,5,1,8752975,59448421,94959854⟩]⟩
theorem pol71_11_ok:pol71_11.valid:=by decide +kernel
def pol71_12:Interval:=⟨6559561,6872301,6750701921964307040,[⟨12,3,0,14562475,35449439,905862419⟩,⟨25,5,1,8391081,61777059,94137581⟩]⟩
theorem pol71_12_ok:pol71_12.valid:=by decide +kernel
def pol71_13:Interval:=⟨6872302,7185415,6750701921964307040,[⟨12,3,0,14562475,35449439,905862419⟩,⟨25,5,1,8391081,61150831,94137581⟩]⟩
theorem pol71_13_ok:pol71_13.valid:=by decide +kernel
def pol71_14:Interval:=⟨7185416,7495231,7248805603131374656,[⟨13,3,0,13363901,38403559,905103186⟩,⟨26,5,1,8057923,63485319,94896814⟩]⟩
theorem pol71_14_ok:pol71_14.valid:=by decide +kernel
def pol71_15:Interval:=⟨7495232,7804687,6421759273838232928,[⟨12,3,0,14305864,35449439,923156059⟩,⟨22,4,1,9991970,51049927,76843941⟩]⟩
theorem pol71_15_ok:pol71_15.valid:=by decide +kernel
def pol71_16:Interval:=⟨7804688,8118062,6272591122138329639,[⟨12,3,0,14180921,35449439,925368357⟩,⟨19,3,1,12254429,41560817,9399300⟩,⟨20,4,1,11159448,44514937,65232343⟩]⟩
theorem pol71_16_ok:pol71_16.valid:=by decide +kernel
def pol71_17:Interval:=⟨8118063,8445074,6269025651256746320,[⟨12,3,0,14058140,35449439,927927905⟩,⟨21,4,1,10577834,46815033,72072095⟩]⟩
theorem pol71_17_ok:pol71_17.valid:=by decide +kernel
def pol71_18:Interval:=⟨8445075,8772676,6264705892126073900,[⟨12,3,0,13937468,35449439,928899073⟩,⟨22,4,1,10116484,49113949,71100927⟩]⟩
theorem pol71_18_ok:pol71_18.valid:=by decide +kernel
def pol71_19:Interval:=⟨8772677,9113728,5325485874398573440,[⟨10,3,0,16156400,29541199,926443354⟩,⟨25,5,1,8478720,57294205,73556646⟩]⟩
theorem pol71_19_ok:pol71_19.valid:=by decide +kernel
def pol71_20:Interval:=⟨9113729,9457709,5320824668867883960,[⟨10,3,0,15997222,29541199,927108068⟩,⟨26,5,1,8138708,59560363,72891932⟩]⟩
theorem pol71_20_ok:pol71_20.valid:=by decide +kernel
def pol71_21:Interval:=⟨9457710,9806340,6302373813317386168,[⟨12,3,0,13587568,35449439,921317176⟩,⟨25,5,1,8523229,55908981,78682824⟩]⟩
theorem pol71_21_ok:pol71_21.valid:=by decide +kernel
def pol71_22:Interval:=⟨9806341,10161482,6301409750648173408,[⟨12,3,0,13474807,35449439,921896377⟩,⟨26,5,1,8179710,58152817,78103623⟩]⟩
theorem pol71_22_ok:pol71_22.valid:=by decide +kernel
def pol71_23:Interval:=⟨10161483,10521225,5991461475394039850,[⟨12,3,0,13363901,35449439,932913925⟩,⟨21,4,1,10860860,42662731,67086075⟩]⟩
theorem pol71_23_ok:pol71_23.valid:=by decide +kernel
def pol71_24:Interval:=⟨10521226,10877603,4794822320085435295,[⟨10,3,0,15390684,29541199,946794755⟩,⟨19,3,1,13041875,36041735,53205245⟩]⟩
theorem pol71_24_ok:pol71_24.valid:=by decide +kernel
def pol71_25:Interval:=⟨10877604,11237006,4781854932002326858,[⟨10,3,0,15246169,29541199,949398603⟩,⟨20,3,1,12347620,38277049,50601397⟩]⟩
theorem pol71_25_ok:pol71_25.valid:=by decide +kernel
def pol71_26:Interval:=⟨11237007,11588701,4742862729520225002,[⟨10,3,0,15104342,29541199,949398603⟩,⟨20,3,1,12442239,37573659,50601397⟩]⟩
theorem pol71_26_ok:pol71_26.valid:=by decide +kernel
def pol71_27:Interval:=⟨11588702,11974384,4915473225548654145,[⟨10,3,0,14965130,29541199,941901797⟩,⟨25,5,1,8613665,51572893,58098203⟩]⟩
theorem pol71_27_ok:pol71_27.valid:=by decide +kernel
def pol71_28:Interval:=⟨11974385,12377626,4804531270544478560,[⟨10,3,0,14828460,29541199,942836936⟩,⟨23,5,1,9467530,44858169,57163064⟩]⟩
theorem pol71_28_ok:pol71_28.valid:=by decide +kernel
def pol71_29:Interval:=⟨12377627,12800931,4724741338658737760,[⟨10,3,0,14562475,29541199,944114044⟩,⟨23,5,1,9523060,44011559,55885956⟩]⟩
theorem pol71_29_ok:pol71_29.valid:=by decide +kernel
def pol71_30:Interval:=⟨12800932,13241490,4751927210897078458,[⟨10,3,0,14433029,29541199,944132791⟩,⟨25,5,1,8659606,49038681,55867209⟩]⟩
theorem pol71_30_ok:pol71_30.valid:=by decide +kernel
def pol71_31:Interval:=⟨13241491,13659058,4557433537140227960,[⟨10,3,0,14305864,29541199,951023485⟩,⟨21,4,1,11314984,36387065,48976515⟩]⟩
theorem pol71_31_ok:pol71_31.valid:=by decide +kernel
def pol71_32:Interval:=⟨13659059,14070367,4522125711561703615,[⟨10,3,0,14180921,29541199,951023485⟩,⟨21,4,1,11394389,35564447,48976515⟩]⟩
theorem pol71_32_ok:pol71_32.valid:=by decide +kernel
def pol71_33:Interval:=⟨14070368,14530095,3948690551406140000,[⟨9,3,0,15104342,26587079,962815000⟩,⟨22,4,1,10788693,37599111,37185000⟩]⟩
theorem pol71_33_ok:pol71_33.valid:=by decide +kernel
def pol71_34:Interval:=⟨14530096,15009113,4445268050718697978,[⟨10,3,0,13818849,29541199,956524518⟩,⟨22,5,1,10116418,36641075,43475482⟩]⟩
theorem pol71_34_ok:pol71_34.valid:=by decide +kernel
def pol71_35:Interval:=⟨15009114,15533538,4411529663193921384,[⟨10,3,0,13702233,29541199,956524518⟩,⟨22,5,1,10179846,35592225,43475482⟩]⟩
theorem pol71_35_ok:pol71_35.valid:=by decide +kernel
def pol71_36:Interval:=⟨15533539,16079049,3223051022841404578,[⟨8,3,0,15688093,23632959,970442386⟩,⟨19,5,1,12072072,25638843,29557614⟩]⟩
theorem pol71_36_ok:pol71_36.valid:=by decide +kernel
def pol71_37:Interval:=⟨16079050,16661040,3697179842398785952,[⟨9,3,0,14305864,26587079,964546088⟩,⟨19,5,1,12162502,24474861,35453912⟩]⟩
theorem pol71_37_ok:pol71_37.valid:=by decide +kernel
def pol71_38:Interval:=⟨16661041,17219166,3649496768036759470,[⟨9,3,0,14058140,26587079,972492593⟩,⟨20,4,1,12734937,26312729,27507407⟩]⟩
theorem pol71_38_ok:pol71_38.valid:=by decide +kernel
def pol71_39:Interval:=⟨17219167,18267217,2696989689563970700,[⟨7,4,0,14058074,20678839,982297370⟩,⟨20,5,1,11556525,24216627,17702630⟩]⟩
theorem pol71_39_ok:pol71_39.valid:=by decide +kernel
def pol71_40:Interval:=⟨18267218,20693413,1937298878000000000,[⟨6,4,0,13937402,17724719,1000000000⟩]⟩
theorem pol71_40_ok:pol71_40.valid:=by decide +kernel
theorem interval_cover (W:ℕ) (hlo:3*(wY-1)≤W) (hhi:W≤20693413):
  ∃ c:Interval,c.valid∧c.lower≤W∧W≤c.upper:=by
 norm_num[wY] at hlo
 by_cases cut20:W≤9113728
 ·by_cases cut10:W≤5940719
  ·by_cases cut5:W≤4561284
   ·by_cases cut2:W≤3696704
    ·by_cases cut1:W≤3423351
     ·exact ⟨pol71_0,pol71_0_ok,by change 3145722≤W; omega,by change W≤3423351; omega⟩
     ·exact ⟨pol71_1,pol71_1_ok,by change 3423352≤W; omega,by change W≤3696704; omega⟩
    ·by_cases cut3:W≤3985374
     ·exact ⟨pol71_2,pol71_2_ok,by change 3696705≤W; omega,by change W≤3985374; omega⟩
     ·by_cases cut4:W≤4277959
      ·exact ⟨pol71_3,pol71_3_ok,by change 3985375≤W; omega,by change W≤4277959; omega⟩
      ·exact ⟨pol71_4,pol71_4_ok,by change 4277960≤W; omega,by change W≤4561284; omega⟩
   ·by_cases cut7:W≤5105109
    ·by_cases cut6:W≤4840534
     ·exact ⟨pol71_5,pol71_5_ok,by change 4561285≤W; omega,by change W≤4840534; omega⟩
     ·exact ⟨pol71_6,pol71_6_ok,by change 4840535≤W; omega,by change W≤5105109; omega⟩
    ·by_cases cut8:W≤5358958
     ·exact ⟨pol71_7,pol71_7_ok,by change 5105110≤W; omega,by change W≤5358958; omega⟩
     ·by_cases cut9:W≤5643689
      ·exact ⟨pol71_8,pol71_8_ok,by change 5358959≤W; omega,by change W≤5643689; omega⟩
      ·exact ⟨pol71_9,pol71_9_ok,by change 5643690≤W; omega,by change W≤5940719; omega⟩
  ·by_cases cut15:W≤7495231
   ·by_cases cut12:W≤6559560
    ·by_cases cut11:W≤6244511
     ·exact ⟨pol71_10,pol71_10_ok,by change 5940720≤W; omega,by change W≤6244511; omega⟩
     ·exact ⟨pol71_11,pol71_11_ok,by change 6244512≤W; omega,by change W≤6559560; omega⟩
    ·by_cases cut13:W≤6872301
     ·exact ⟨pol71_12,pol71_12_ok,by change 6559561≤W; omega,by change W≤6872301; omega⟩
     ·by_cases cut14:W≤7185415
      ·exact ⟨pol71_13,pol71_13_ok,by change 6872302≤W; omega,by change W≤7185415; omega⟩
      ·exact ⟨pol71_14,pol71_14_ok,by change 7185416≤W; omega,by change W≤7495231; omega⟩
   ·by_cases cut17:W≤8118062
    ·by_cases cut16:W≤7804687
     ·exact ⟨pol71_15,pol71_15_ok,by change 7495232≤W; omega,by change W≤7804687; omega⟩
     ·exact ⟨pol71_16,pol71_16_ok,by change 7804688≤W; omega,by change W≤8118062; omega⟩
    ·by_cases cut18:W≤8445074
     ·exact ⟨pol71_17,pol71_17_ok,by change 8118063≤W; omega,by change W≤8445074; omega⟩
     ·by_cases cut19:W≤8772676
      ·exact ⟨pol71_18,pol71_18_ok,by change 8445075≤W; omega,by change W≤8772676; omega⟩
      ·exact ⟨pol71_19,pol71_19_ok,by change 8772677≤W; omega,by change W≤9113728; omega⟩
 ·by_cases cut30:W≤12800931
  ·by_cases cut25:W≤10877603
   ·by_cases cut22:W≤9806340
    ·by_cases cut21:W≤9457709
     ·exact ⟨pol71_20,pol71_20_ok,by change 9113729≤W; omega,by change W≤9457709; omega⟩
     ·exact ⟨pol71_21,pol71_21_ok,by change 9457710≤W; omega,by change W≤9806340; omega⟩
    ·by_cases cut23:W≤10161482
     ·exact ⟨pol71_22,pol71_22_ok,by change 9806341≤W; omega,by change W≤10161482; omega⟩
     ·by_cases cut24:W≤10521225
      ·exact ⟨pol71_23,pol71_23_ok,by change 10161483≤W; omega,by change W≤10521225; omega⟩
      ·exact ⟨pol71_24,pol71_24_ok,by change 10521226≤W; omega,by change W≤10877603; omega⟩
   ·by_cases cut27:W≤11588701
    ·by_cases cut26:W≤11237006
     ·exact ⟨pol71_25,pol71_25_ok,by change 10877604≤W; omega,by change W≤11237006; omega⟩
     ·exact ⟨pol71_26,pol71_26_ok,by change 11237007≤W; omega,by change W≤11588701; omega⟩
    ·by_cases cut28:W≤11974384
     ·exact ⟨pol71_27,pol71_27_ok,by change 11588702≤W; omega,by change W≤11974384; omega⟩
     ·by_cases cut29:W≤12377626
      ·exact ⟨pol71_28,pol71_28_ok,by change 11974385≤W; omega,by change W≤12377626; omega⟩
      ·exact ⟨pol71_29,pol71_29_ok,by change 12377627≤W; omega,by change W≤12800931; omega⟩
  ·by_cases cut35:W≤15009113
   ·by_cases cut32:W≤13659058
    ·by_cases cut31:W≤13241490
     ·exact ⟨pol71_30,pol71_30_ok,by change 12800932≤W; omega,by change W≤13241490; omega⟩
     ·exact ⟨pol71_31,pol71_31_ok,by change 13241491≤W; omega,by change W≤13659058; omega⟩
    ·by_cases cut33:W≤14070367
     ·exact ⟨pol71_32,pol71_32_ok,by change 13659059≤W; omega,by change W≤14070367; omega⟩
     ·by_cases cut34:W≤14530095
      ·exact ⟨pol71_33,pol71_33_ok,by change 14070368≤W; omega,by change W≤14530095; omega⟩
      ·exact ⟨pol71_34,pol71_34_ok,by change 14530096≤W; omega,by change W≤15009113; omega⟩
   ·by_cases cut38:W≤16661040
    ·by_cases cut36:W≤15533538
     ·exact ⟨pol71_35,pol71_35_ok,by change 15009114≤W; omega,by change W≤15533538; omega⟩
     ·by_cases cut37:W≤16079049
      ·exact ⟨pol71_36,pol71_36_ok,by change 15533539≤W; omega,by change W≤16079049; omega⟩
      ·exact ⟨pol71_37,pol71_37_ok,by change 16079050≤W; omega,by change W≤16661040; omega⟩
    ·by_cases cut39:W≤17219166
     ·exact ⟨pol71_38,pol71_38_ok,by change 16661041≤W; omega,by change W≤17219166; omega⟩
     ·by_cases cut40:W≤18267217
      ·exact ⟨pol71_39,pol71_39_ok,by change 17219167≤W; omega,by change W≤18267217; omega⟩
      ·exact ⟨pol71_40,pol71_40_ok,by change 18267218≤W; omega,by change W≤20693413; omega⟩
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
