import ProximityPrize.SubmissionBinaryLower.GroupOfRegularExceptions
import Mathlib.Tactic
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.GroupOfCubicMiss45
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407
set_option autoImplicit false
section
set_option Elab.async false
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
open B6401KerDOrders B6401KerD2 B6401FarkasVerifier B6401HybridP64 B6401IntFarkas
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
      · exact ⟨0,by simp [hnz]⟩
      · have hmem:(k,j,i)∈coords:=by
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
    · rw [Finset.sum_eq_single k]
      · rw [Polynomial.coeff_monomial_same,finset_sum_coeff]
        by_cases hj:j∈(R.coeff k).support
        · rw [Finset.sum_eq_single j]
          · rw [Polynomial.coeff_monomial_same,finset_sum_coeff]
            by_cases hi:i∈((R.coeff k).coeff j).support
            · rw [Finset.sum_eq_single i]
              · rw [Polynomial.coeff_monomial_same]
              · intro i' _ hne;simp [Polynomial.coeff_monomial,hne]
              · intro h;exact absurd hi h
            · rw [Finset.sum_eq_zero]
              · apply halg_inj;rw [← hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hi),mul_zero]
              · intro i' hi';simp [Polynomial.coeff_monomial,show i'≠i from fun h=> hi (h ▸ hi')]
          · intro j' _ hne;simp [Polynomial.coeff_monomial,hne]
          · intro h;exact absurd hj h
        · rw [Finset.sum_eq_zero]
          · rw [Polynomial.coeff_zero];apply halg_inj
            rw [← hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hj),Polynomial.coeff_zero,mul_zero]
          · intro j' hj';simp [Polynomial.coeff_monomial,show j'≠j from fun h=> hj (h ▸ hj')]
      · intro k' _ hne;simp [Polynomial.coeff_monomial,hne]
      · intro h;exact absurd hk h
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.coeff_zero,Polynomial.coeff_zero];apply halg_inj
        rw [← hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hk),Polynomial.coeff_zero,Polynomial.coeff_zero,mul_zero]
      · intro k' hk';simp [Polynomial.coeff_monomial,show k'≠k from fun h=> hk (h ▸ hk')]
  refine ⟨?_, ?_⟩
  · intro hu
    have h0:=Polynomial.natDegree_eq_zero_of_isUnit hu
    have h1:(liftCRat F).natDegree=F.natDegree:=
      Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ (Polynomial.map_injective _ halg_inj)) F
    omega
  · intro a b hab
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
        calc F*cC (da*db)=cC (da*db)*F:=by ring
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
      calc y1*(liftCRat U*cC (alg d1)*(u⁻¹:_))
          = (liftCRat U*(cC (alg d1)*y1))*(u⁻¹:_):=by ring
        _=cC (alg (da*db))*(u⁻¹:_):=by rw [← hlift_c]
        _=(u:_)*(u⁻¹:_):=by rw [hu]
        _=1:=Units.mul_inv u
    have hF_dvd_AB:F ∣ A*B:=⟨cC (da*db),by rw [← hprod];ring⟩
    rcases hF_prime.dvd_or_dvd hF_dvd_AB with hFA | hFB
    · right;exact hunit_of_dvd db A B b hdb hB hprod hFA
    · left;exact hunit_of_dvd da B A a hda hA (hprod.trans (by ring)) hFB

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
  · exact Polynomial.natDegree_mul_le.trans (by
      have h1:(((i:ℕ):Polynomial Fld)+1).natDegree=0:=by
        rw [show ((i:ℕ):Polynomial Fld)+1=Polynomial.C ((i:Fld)+1) by simp]
        exact Polynomial.natDegree_C _
      rw [h1,add_zero];exact hD k j (i+1))
  · cases k with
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
        · simp only [Polynomial.coeff_one];split_ifs
          · exact Nat.le_of_eq Polynomial.natDegree_one
          · exact Nat.le_of_eq Polynomial.natDegree_zero
        · simp only [Polynomial.coeff_zero,Polynomial.natDegree_zero,le_refl]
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
    · simp only [Units.val_one,one_zsmul,le_refl]
    · simp only [Units.val_neg,Units.val_one,neg_zsmul,one_zsmul,Polynomial.coeff_neg,Polynomial.natDegree_neg,le_refl]
  refine (hsmul _ _).trans ?_
  refine (hprod Finset.univ (fun t=> Polynomial.sylvester F G dF dG (σ t) t) (fun t _ j' i'=> ?_) j i).trans
    (by simp only [Finset.card_univ,Fintype.card_fin,le_refl])
  simp only [Polynomial.sylvester,Matrix.of_apply]
  refine Fin.addCases (fun r=> ?_) (fun r=> ?_) t
  · simp only [Fin.addCases_left];split_ifs
    · exact hG _ j' i'
    · simp only [Polynomial.coeff_zero,Polynomial.natDegree_zero,Nat.zero_le]
  · simp only [Fin.addCases_right];split_ifs
    · exact hF _ j' i'
    · simp only [Polynomial.coeff_zero,Polynomial.natDegree_zero,Nat.zero_le]

/-- **Irreducible `contactDeriv F ≠ 0` elimination (`deg_R = 1`, `q₀ ∈ {1, 2}`):**
Whenever `F ∈ ContactPoly (Polynomial Fld)` is irreducible with `F.natDegree = 1`,
`wdeg wY F ≤ 13345478` (so `deg_Y ≤ 12`), `deg_Z F ≤ 3850`, and `contactDeriv F ≠ 0`,
`Res_R(F, contactDeriv F)` eliminates `R` and gives `(S.card : ℚ) ≤ 10000000000000` (`10^13`)! -/
lemma card_le_of_contactDeriv_ne_zero
    (u₀ u₁:Idx→Fld) {q₀:ℕ} (hq₀:q₀=1∨q₀=2)
    {F:ContactPoly (Polynomial Fld)} (hirr:Irreducible F) (hFdeg:F.natDegree=1)
    (hWF:wdeg wY F≤13345478) (hDZ: ∀ k j i,(((F.coeff k).coeff j).coeff i).natDegree≤3850)
    (hDne:contactDeriv F≠0)
    (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
    (hP: ∀ z∈S,(P z).natDegree≤wY)
    (hFvan: ∀ z∈S,evalContact (evalZContact F z) (P z)=0)
    (hcard: ∀ z∈S,A≤(Az z).card)
    (hmatch: ∀ z∈S, ∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q₀*u₁ i)
    (hbad: ∀ z∈S,BadOn6401 u₀ u₁ (Az z)):
    (S.card:ℚ)≤(10000000000000:ℚ):=by
  classical
  have hwY1:1≤wY:=by norm_num [wY]
  have hndvd: ¬ F ∣ contactDeriv F:=by rw [dvd_contactDeriv_iff wY hwY1 hirr.ne_zero];exact hDne
  let dD:=(contactDeriv F).natDegree
  have hdD_le:dD≤2:=by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero];intro k hk
    rw [coeff_contactDeriv]
    have hk1:F.coeff k=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hk2:F.coeff (k - 1)=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [hk1,hk2,dXBi_zero,Polynomial.derivative_zero,ite_self,add_zero]
  let R_el:BiPoly (Polynomial Fld):=Polynomial.resultant F (contactDeriv F) 1 dD
  have hRel_ne:R_el≠0:=by
    have hprim:F.IsPrimitive:=hirr.isPrimitive (by omega)
    let ι:BiPoly (Polynomial Fld) →+* FractionRing (BiPoly (Polynomial Fld)):=
      algebraMap (BiPoly (Polynomial Fld)) (FractionRing (BiPoly (Polynomial Fld)))
    have hι:Function.Injective ι:=
      IsFractionRing.injective (BiPoly (Polynomial Fld)) (FractionRing (BiPoly (Polynomial Fld)))
    have hirrK:Irreducible (F.map ι):=hprim.irreducible_iff_irreducible_map_fraction_map.mp hirr
    have hndvdK: ¬ F.map ι ∣ (contactDeriv F).map ι:=fun h=>
      hndvd (hprim.dvd_of_fraction_map_dvd_fraction_map h)
    have hcop:IsCoprime (F.map ι) ((contactDeriv F).map ι):=by
      refine EuclideanDomain.isCoprime_of_dvd (x:=F.map ι) (y:=(contactDeriv F).map ι) (fun h=> hirrK.ne_zero h.1) ?_
      intro p hp _ hpF hpD
      rcases hpF with ⟨q,hq⟩
      rcases hirrK.isUnit_or_isUnit hq with hu | hqu
      · exact hp hu
      · rcases hqu with ⟨u,hu⟩
        have hdvd_p:F.map ι ∣ p:=⟨(u⁻¹:_),by rw [hq, ← hu,mul_assoc,Units.mul_inv,mul_one]⟩
        exact hndvdK (hdvd_p.trans hpD)
    intro h0
    have hresK:Polynomial.resultant (F.map ι) ((contactDeriv F).map ι)
        (F.map ι).natDegree ((contactDeriv F).map ι).natDegree=0:=by
      rw [Polynomial.natDegree_map_eq_of_injective hι,Polynomial.natDegree_map_eq_of_injective hι,
        Polynomial.resultant_map_map,hFdeg,show Polynomial.resultant F (contactDeriv F) 1 dD=0 from h0,map_zero]
    exact Polynomial.resultant_ne_zero _ _ hcop hresK
  have hRel_B:R_el.natDegree≤36:=by
    have hW_D:wdeg wY (contactDeriv F)≤13345478:=by
      have h1:=wdeg_contactDeriv_add_one_le wY hwY1 F hDne;omega
    have hdeg_coeff: ∀ (Q:ContactPoly (Polynomial Fld)),wdeg wY Q≤13345478 → ∀ k,(Q.coeff k).natDegree≤12:=by
      intro Q hWQ k
      by_cases hk:Q.coeff k=0
      · simp [hk]
      · have h1:=wdegBiDom_le_of_wdeg_coeff hWQ k
        have h2:=wdegBiDom_ge_natDegree_mul wY (Q.coeff k) hk
        have hle:=h2.trans h1
        have hw:wY=1048575:=rfl
        rw [hw] at hle;omega
    unfold R_el Polynomial.resultant
    rw [Matrix.det_apply]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=> ?_)
    dsimp only [Function.comp_apply]
    have hsmul: ∀ (u:ℤˣ) (p:BiPoly (Polynomial Fld)),(u • p).natDegree≤p.natDegree:=fun u p=> by
      rw [Units.smul_def];rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    refine (hsmul _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    calc ∑ i:Fin (1+dD),(Polynomial.sylvester F (contactDeriv F) 1 dD (σ i) i).natDegree
        ≤ ∑ _i:Fin (1+dD),12:=by
          apply Finset.sum_le_sum;intro i _
          simp only [Polynomial.sylvester,Matrix.of_apply]
          refine Fin.addCases (fun r=> ?_) (fun r=> ?_) i
          · simp only [Fin.addCases_left];split_ifs
            · exact hdeg_coeff _ hW_D _
            · simp
          · simp only [Fin.addCases_right];split_ifs
            · exact hdeg_coeff F hWF _
            · simp
      _=(1+dD)*12:=by simp
      _≤36:=by omega
  have hRel_H: ∀ j a,((R_el.coeff j).coeff a).natDegree≤11550:=fun j a=>
    (degZ_resultant_contact_le F (contactDeriv F) 1 dD 3850 hDZ (degZ_contactDeriv_le hDZ) j a).trans
      (by omega)
  have hcurve: ∀ z∈S,triEval R_el z (P z)=0:=by
    intro z hz
    have hFP:=hFvan z hz
    have hDP:evalContact (evalZContact (contactDeriv F) z) (P z)=0:=by
      rw [evalZContact_contactDeriv,evalContact_contactDeriv,hFP,Polynomial.derivative_zero]
    exact triEval_resultant_eq_zero F (contactDeriv F) 1 dD (le_of_eq hFdeg) le_rfl (by omega) z (P z) hFP hDP
  have hark:=card_le_of_biPoly_pow u₀ u₁ q₀ (by rcases hq₀ with rfl | rfl <;> omega)
    R_el 36 11550 hRel_ne hRel_B hRel_H S P Az hP hcurve hcard hmatch hbad
  refine hark.trans (max_le (by norm_num) ?_)
  rcases hq₀ with rfl | rfl <;> (unfold arklibBoundPowQ;norm_num [N,wY,A])

/-! ### Part 2: Master `LineExactAgreementBound` and `ProtocolClaim 6401` -/

end B6401Main
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6410CubicCase
open Polynomial ReedSolomon PolynomialDifferential
open B6401Params hiding A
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

abbrev A:ℕ:=1478741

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
  · rw [ordinaryUnifiedPowerFactorAtOrHeight_zero]
    exact le_max_left _ _
  · rw [ordinaryUnifiedPowerFactorAtOrHeight_of_pos N wY q B H A (wY+1) hB]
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
    · have hval:last.val+1=q:=by dsimp [last];omega
      simp [hval]
    · intro b _ hb
      have hne:b.val+1≠q:=by
        intro h;apply hb;exact Fin.ext (by dsimp [last];omega)
      simp [hne]
    · intro h;exact absurd (Finset.mem_univ last) h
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
      · simp [h0]
      · exact (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm=>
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
    · exact P64Shorten.natDegree_le_of_degree_lt_nat (hPvec_deg 0) le_rfl
    · exact P64Shorten.natDegree_le_of_degree_lt_nat (hPvec_deg ⟨q,by omega⟩) le_rfl
    · intro i hi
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

def Ticket.resultantHeight (t:Ticket):ℕ:=3*t.height+t.s*373

def Ticket.columns (t:Ticket) (lower:ℕ):ℕ:=
  fmE wY t.weight t.s - fmE wY (t.weight - lower) (t.s - 3)

def Ticket.orderCost (t:Ticket) (k:ℕ):ℕ:=
  (t.height - 372)*(fmR t.m t.s - fmR (t.m-k) (t.s-3))

def Ticket.base (t:Ticket) (lower:ℕ):ℤ:=
  (t.columns lower:ℤ)*(t.height+1 - (t.weight/wY):ℕ) - N*fmR t.m t.s*373

def Ticket.valid (upper:ℕ) (t:Ticket):Bool:=
  decide (0 < t.m∧3≤t.s∧373≤t.height∧t.weight/wY≤t.height ∧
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
  · exact Nat.mul_le_mul_left _ (max_le_max ha (by omega))
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (max_le_max hc (by omega))) _

theorem le_cutoff {c:Interval} {t:Ticket} (ht:t∈c.tickets):t.m≤c.cutoff:=by
  unfold Interval.cutoff
  revert ht
  induction c.tickets with
  | nil=> simp
  | cons t' ts ih=>
    simp only [List.mem_cons,List.foldr_cons]
    rintro (rfl | hh)
    · exact le_max_left _ _
    · exact (ih hh).trans (le_max_right _ _)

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
    · rw [if_pos hf];change c.orderCost j=_ at hr;linarith [h.2]
    · have hM:c.missCost j≤c.missCost (k i):=by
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

def interval0 : Interval := ⟨0, 3145722, 4177913, 0, 0, 21197836501, -31036041650, [⟨21, 17, 840319, 50⟩]⟩
theorem interval0_ok : interval0.valid := by decide +kernel
def interval1 : Interval := ⟨0, 4177914, 5210105, 0, 0, 20095461757, -32596154250, [⟨23, 17, 714417, 50⟩]⟩
theorem interval1_ok : interval1.valid := by decide +kernel
def interval2 : Interval := ⟨0, 5210106, 6242297, 0, 0, 18447178356, -35497272894, [⟨25, 17, 623647, 50⟩]⟩
theorem interval2_ok : interval2.valid := by decide +kernel
def interval3 : Interval := ⟨0, 6242298, 7274489, 0, 0, 18214130785, -39716313215, [⟨28, 17, 536765, 50⟩]⟩
theorem interval3_ok : interval3.valid := by decide +kernel
def interval4 : Interval := ⟨0, 7274490, 8306681, 0, 0, 17301445908, -45623666276, [⟨31, 17, 471067, 50⟩]⟩
theorem interval4_ok : interval4.valid := by decide +kernel
def interval5 : Interval := ⟨0, 8306682, 9338873, 0, 0, 18284067539, -61314044922, [⟨39, 17, 377422, 50⟩]⟩
theorem interval5_ok : interval5.valid := by decide +kernel
def interval6 : Interval := ⟨0, 9338874, 10371065, 0, 0, 7728772642, -68530088324, [⟨32, 17, 419647, 50⟩]⟩
theorem interval6_ok : interval6.valid := by decide +kernel
def interval7 : Interval := ⟨0, 10371066, 11403257, 0, 0, 6473790291, -51388855327, [⟨26, 17, 460328, 50⟩]⟩
theorem interval7_ok : interval7.valid := by decide +kernel
def interval8 : Interval := ⟨0, 11403258, 12435449, 0, 0, 5805676702, -44562040894, [⟨24, 17, 460328, 50⟩]⟩
theorem interval8_ok : interval8.valid := by decide +kernel
def interval9 : Interval := ⟨0, 12435450, 13467641, 0, 0, 4915585436, -36182442692, [⟨21, 17, 471067, 50⟩]⟩
theorem interval9_ok : interval9.valid := by decide +kernel
def interval10 : Interval := ⟨0, 13467642, 14499833, 0, 0, 4135392680, -34218785200, [⟨20, 17, 460328, 50⟩]⟩
theorem interval10_ok : interval10.valid := by decide +kernel
def interval11 : Interval := ⟨0, 14499834, 15532025, 0, 0, 3716583639, -30860937105, [⟨19, 17, 450066, 50⟩]⟩
theorem interval11_ok : interval11.valid := by decide +kernel
def interval12 : Interval := ⟨0, 15532026, 16564217, 0, 0, 3316019114, -27781499880, [⟨18, 17, 440249, 50⟩]⟩
theorem interval12_ok : interval12.valid := by decide +kernel
def interval13 : Interval := ⟨0, 16564218, 17596409, 0, 0, 3169063347, -26548896915, [⟨18, 17, 420741, 50⟩]⟩
theorem interval13_ok : interval13.valid := by decide +kernel
def interval14 : Interval := ⟨0, 17596410, 18628601, 0, 0, 2752235755, -27385258715, [⟨18, 17, 402882, 50⟩]⟩
theorem interval14_ok : interval14.valid := by decide +kernel
def interval15 : Interval := ⟨0, 18628602, 19660793, 0, 0, 2640094179, -26267983047, [⟨18, 17, 386469, 50⟩]⟩
theorem interval15_ok : interval15.valid := by decide +kernel
def interval16 : Interval := ⟨0, 19660794, 20692985, 0, 0, 2542551309, -25296194737, [⟨18, 17, 372193, 50⟩]⟩
theorem interval16_ok : interval16.valid := by decide +kernel
def interval17 : Interval := ⟨0, 20692986, 20702373, 0, 0, 2536688603, -25339213123, [⟨18, 17, 372193, 50⟩]⟩
theorem interval17_ok : interval17.valid := by decide +kernel
def interval18 : Interval := ⟨1, 5242872, 6275063, 0, 0, 18376405880, -53737337100, [⟨25, 17, 621254, 50⟩]⟩
theorem interval18_ok : interval18.valid := by decide +kernel
def interval19 : Interval := ⟨1, 6275064, 7307255, 0, 0, 18153890261, -57738636000, [⟨28, 17, 534989, 50⟩]⟩
theorem interval19_ok : interval19.valid := by decide +kernel
def interval20 : Interval := ⟨1, 7307256, 8339447, 0, 0, 17524466486, -65280317028, [⟨32, 17, 459020, 50⟩]⟩
theorem interval20_ok : interval20.valid := by decide +kernel
def interval21 : Interval := ⟨1, 8339448, 9371639, 0, 0, 18241330113, -79648739774, [⟨39, 17, 377422, 50⟩]⟩
theorem interval21_ok : interval21.valid := by decide +kernel
def interval22 : Interval := ⟨1, 9371640, 10403831, 0, 0, 5820856150, -53470562450, [⟨24, 7, 649871, 50⟩]⟩
theorem interval22_ok : interval22.valid := by decide +kernel
def interval23 : Interval := ⟨1, 10403832, 11436023, 0, 0, 589559395, -27151594910, [⟨12, 3, 1308950, 50⟩]⟩
theorem interval23_ok : interval23.valid := by decide +kernel
def interval24 : Interval := ⟨1, 11436024, 12468215, 0, 0, 221430748, -22042484156, [⟨10, 3, 1474838, 50⟩]⟩
theorem interval24_ok : interval24.valid := by decide +kernel
def interval25 : Interval := ⟨1, 12468216, 13500407, 0, 0, 5519220524, -70706628728, [⟨30, 14, 414634, 50⟩]⟩
theorem interval25_ok : interval25.valid := by decide +kernel
def interval26 : Interval := ⟨1, 13500408, 14532599, 0, 0, 5662843398, -64835622306, [⟨29, 16, 387522, 50⟩]⟩
theorem interval26_ok : interval26.valid := by decide +kernel
def interval27 : Interval := ⟨1, 14532600, 15564791, 0, 0, 4776754210, -49890622070, [⟨24, 17, 401878, 50⟩]⟩
theorem interval27_ok : interval27.valid := by decide +kernel
def interval28 : Interval := ⟨1, 15564792, 16596983, 0, 0, 3465346387, -40239725565, [⟨20, 17, 419647, 50⟩]⟩
theorem interval28_ok : interval28.valid := by decide +kernel
def interval29 : Interval := ⟨1, 16596984, 17629175, 0, 0, 3096386896, -36453862420, [⟨19, 17, 411094, 50⟩]⟩
theorem interval29_ok : interval29.valid := by decide +kernel
def interval30 : Interval := ⟨1, 17629176, 18661367, 0, 0, 4158054201, -44540750645, [⟨24, 20, 324515, 50⟩]⟩
theorem interval30_ok : interval30.valid := by decide +kernel
def interval31 : Interval := ⟨1, 18661368, 19693559, 0, 0, 2640094179, -31548171405, [⟨18, 17, 386469, 50⟩]⟩
theorem interval31_ok : interval31.valid := by decide +kernel
def interval32 : Interval := ⟨1, 19693560, 20702373, 0, 0, 2285807312, -32170543042, [⟨18, 17, 372193, 50⟩]⟩
theorem interval32_ok : interval32.valid := by decide +kernel
def interval33 : Interval := ⟨2, 7340022, 8372213, 0, 0, 17524466486, -82551133500, [⟨32, 17, 457719, 50⟩]⟩
theorem interval33_ok : interval33.valid := by decide +kernel
def interval34 : Interval := ⟨2, 8372214, 9404405, 0, 0, 18241330338, -97653212800, [⟨39, 17, 376540, 50⟩]⟩
theorem interval34_ok : interval34.valid := by decide +kernel
def interval35 : Interval := ⟨2, 9404406, 10436597, 0, 0, 4374681938, -48941104124, [⟨20, 6, 777348, 50⟩]⟩
theorem interval35_ok : interval35.valid := by decide +kernel
def interval36 : Interval := ⟨2, 10436598, 11468789, 0, 0, 589559395, -27741154305, [⟨12, 3, 1308950, 50⟩]⟩
theorem interval36_ok : interval36.valid := by decide +kernel
def interval37 : Interval := ⟨2, 11468790, 11984885, 0, 0, 545704202, -30279474496, [⟨13, 3, 1211603, 50⟩]⟩
theorem interval37_ok : interval37.valid := by decide +kernel
def interval38 : Interval := ⟨2, 11984886, 12500981, 0, 0, 541674895, -30055857610, [⟨13, 3, 1202658, 50⟩]⟩
theorem interval38_ok : interval38.valid := by decide +kernel
def interval39 : Interval := ⟨2, 12500982, 13017077, 0, 0, 393559500, -18890856000, [⟨9, 3, 1574610, 50⟩]⟩
theorem interval39_ok : interval39.valid := by decide +kernel
def interval40 : Interval := ⟨2, 13017078, 13275125, 0, 0, 556645502, -32245388996, [⟨14, 3, 1112328, 50⟩]⟩
theorem interval40_ok : interval40.valid := by decide +kernel
def interval41 : Interval := ⟨2, 13275126, 13533173, 0, 0, 552868995, -32026652010, [⟨14, 3, 1104785, 50⟩]⟩
theorem interval41_ok : interval41.valid := by decide +kernel
def interval42 : Interval := ⟨2, 13533174, 13791221, 0, 0, 178076503, -21805771491, [⟨10, 3, 1423302, 50⟩]⟩
theorem interval42_ok : interval42.valid := by decide +kernel
def interval43 : Interval := ⟨2, 13791222, 14049269, 0, 0, 178076503, -21805771491, [⟨10, 3, 1423302, 50⟩]⟩
theorem interval43_ok : interval43.valid := by decide +kernel
def interval44 : Interval := ⟨2, 14049270, 14565365, 0, 0, 175017999, -21431223303, [⟨10, 3, 1398861, 50⟩]⟩
theorem interval44_ok : interval44.valid := by decide +kernel
def interval45 : Interval := ⟨2, 14565366, 15081461, 0, 0, 147620499, -18530694605, [⟨9, 3, 1488310, 50⟩]⟩
theorem interval45_ok : interval45.valid := by decide +kernel
def interval46 : Interval := ⟨2, 15081462, 15597557, 0, 0, 147620499, -18356580003, [⟨9, 3, 1474838, 50⟩]⟩
theorem interval46_ok : interval46.valid := by decide +kernel
def interval47 : Interval := ⟨2, 15597558, 16629749, 0, 0, 275278398, -15602415356, [⟨8, 4, 1375121, 50⟩]⟩
theorem interval47_ok : interval47.valid := by decide +kernel
def interval48 : Interval := ⟨2, 16629750, 17661941, 0, 0, 2587372488, -40656563286, [⟨18, 12, 511927, 50⟩]⟩
theorem interval48_ok : interval48.valid := by decide +kernel
def interval49 : Interval := ⟨2, 17661942, 18694133, 0, 0, 2691711688, -42243199560, [⟨19, 17, 394024, 50⟩]⟩
theorem interval49_ok : interval49.valid := by decide +kernel
def interval50 : Interval := ⟨2, 18694134, 19726325, 0, 0, 2584333928, -40556274360, [⟨19, 17, 378308, 50⟩]⟩
theorem interval50_ok : interval50.valid := by decide +kernel
def interval51 : Interval := ⟨2, 19726326, 20702373, 0, 0, 4782051541, -60326722045, [⟨29, 27, 230685, 50⟩]⟩
theorem interval51_ok : interval51.valid := by decide +kernel
def interval52 : Interval := ⟨3, 9437172, 10469363, 0, 0, 4374681938, -53047008000, [⟨20, 6, 773652, 50⟩]⟩
theorem interval52_ok : interval52.valid := by decide +kernel
def interval53 : Interval := ⟨3, 10469364, 11501555, 0, 0, 589559395, -28330713700, [⟨12, 3, 1308950, 50⟩]⟩
theorem interval53_ok : interval53.valid := by decide +kernel
def interval54 : Interval := ⟨3, 11501556, 12017651, 0, 0, 545704209, -30825178691, [⟨13, 3, 1211603, 50⟩]⟩
theorem interval54_ok : interval54.valid := by decide +kernel
def interval55 : Interval := ⟨3, 12017652, 12533747, 0, 0, 541674902, -30597532498, [⟨13, 3, 1202658, 50⟩]⟩
theorem interval55_ok : interval55.valid := by decide +kernel
def interval56 : Interval := ⟨3, 12533748, 13049843, 0, 0, 438370500, -22064648500, [⟨10, 3, 1461607, 50⟩]⟩
theorem interval56_ok : interval56.valid := by decide +kernel
def interval57 : Interval := ⟨3, 13049844, 13307891, 0, 0, 556645502, -32802034498, [⟨14, 3, 1112328, 50⟩]⟩
theorem interval57_ok : interval57.valid := by decide +kernel
def interval58 : Interval := ⟨3, 13307892, 13565939, 0, 0, 552868995, -32579521005, [⟨14, 3, 1104785, 50⟩]⟩
theorem interval58_ok : interval58.valid := by decide +kernel
def interval59 : Interval := ⟨3, 13565940, 13774835, 0, 0, 467674802, -29835943246, [⟨13, 3, 1168163, 50⟩]⟩
theorem interval59_ok : interval59.valid := by decide +kernel
def interval60 : Interval := ⟨3, 13774836, 13983731, 229480950, 38246825, 305974600, -18855684725, [⟨9, 3, 1530245, 50⟩]⟩
theorem interval60_ok : interval60.valid := by decide +kernel
def interval61 : Interval := ⟨3, 13983732, 14088179, 250674000, 41779000, 250674000, -16335589000, [⟨8, 3, 1671532, 50⟩]⟩
theorem interval61_ok : interval61.valid := by decide +kernel
def interval62 : Interval := ⟨3, 14088180, 14192627, 0, 0, 305974600, -18893931550, [⟨9, 3, 1530245, 50⟩]⟩
theorem interval62_ok : interval62.valid := by decide +kernel
def interval63 : Interval := ⟨3, 14192628, 14297075, 0, 0, 303483600, -18717366300, [⟨9, 3, 1516006, 50⟩]⟩
theorem interval63_ok : interval63.valid := by decide +kernel
def interval64 : Interval := ⟨3, 14297076, 14401523, 0, 0, 303483600, -18717366300, [⟨9, 3, 1516006, 50⟩]⟩
theorem interval64_ok : interval64.valid := by decide +kernel
def interval65 : Interval := ⟨3, 14401524, 14466035, 655021600, 81877700, 81877700, -16457417700, [⟨8, 3, 1637926, 50⟩]⟩
theorem interval65_ok : interval65.valid := by decide +kernel
def interval66 : Interval := ⟨3, 14466036, 14530547, 655021600, 81877700, 81877700, -16457417700, [⟨8, 3, 1637926, 50⟩]⟩
theorem interval66_ok : interval66.valid := by decide +kernel
def interval67 : Interval := ⟨3, 14530548, 14659571, 750829000, 93853625, 112624350, -19014744425, [⟨9, 3, 1502030, 50⟩]⟩
theorem interval67_ok : interval67.valid := by decide +kernel
def interval68 : Interval := ⟨3, 14659572, 14788595, 750829000, 93853625, 112624350, -19014744425, [⟨9, 3, 1502030, 50⟩]⟩
theorem interval68_ok : interval68.valid := by decide +kernel
def interval69 : Interval := ⟨3, 14788596, 14917619, 750829000, 93853625, 112624350, -19014744425, [⟨9, 3, 1502030, 50⟩]⟩
theorem interval69_ok : interval69.valid := by decide +kernel
def interval70 : Interval := ⟨3, 14917620, 15046643, 529077600, 66134700, 44089800, -13629843600, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval70_ok : interval70.valid := by decide +kernel
def interval71 : Interval := ⟨3, 15046644, 15175667, 529077600, 66134700, 44089800, -13629843600, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval71_ok : interval71.valid := by decide +kernel
def interval72 : Interval := ⟨3, 15175668, 15304691, 523416900, 65427112, 43618075, -13484007466, [⟨7, 3, 1743058, 50⟩]⟩
theorem interval72_ok : interval72.valid := by decide +kernel
def interval73 : Interval := ⟨3, 15304692, 15433715, 523416900, 65427112, 43618075, -13484007466, [⟨7, 3, 1743058, 50⟩]⟩
theorem interval73_ok : interval73.valid := by decide +kernel
def interval74 : Interval := ⟨3, 15433716, 15562739, 737233000, 92154125, 110584950, -18670425725, [⟨9, 3, 1474838, 50⟩]⟩
theorem interval74_ok : interval74.valid := by decide +kernel
def interval75 : Interval := ⟨3, 15562740, 15691763, 730617502, 91327188, 109592626, -18502888184, [⟨9, 3, 1461607, 50⟩]⟩
theorem interval75_ok : interval75.valid := by decide +kernel
def interval76 : Interval := ⟨3, 15691764, 15820787, 730617502, 91327188, 109592625, -18502888187, [⟨9, 3, 1461607, 50⟩]⟩
theorem interval76_ok : interval76.valid := by decide +kernel
def interval77 : Interval := ⟨3, 15820788, 15949811, 730617502, 91327188, 109592625, -18502888187, [⟨9, 3, 1461607, 50⟩]⟩
theorem interval77_ok : interval77.valid := by decide +kernel
def interval78 : Interval := ⟨3, 15949812, 16078835, 724120000, 90515000, 108618000, -18338339000, [⟨9, 3, 1448612, 50⟩]⟩
theorem interval78_ok : interval78.valid := by decide +kernel
def interval79 : Interval := ⟨3, 16078836, 16207859, 724120000, 90515000, 108618000, -18338339000, [⟨9, 3, 1448612, 50⟩]⟩
theorem interval79_ok : interval79.valid := by decide +kernel
def interval80 : Interval := ⟨3, 16207860, 16336883, 511852200, 63981525, 42654350, -13201521325, [⟨7, 3, 1706546, 50⟩]⟩
theorem interval80_ok : interval80.valid := by decide +kernel
def interval81 : Interval := ⟨3, 16336884, 16465907, 648451200, 81056400, 0, -11185783200, [⟨6, 4, 1621500, 50⟩]⟩
theorem interval81_ok : interval81.valid := by decide +kernel
def interval82 : Interval := ⟨3, 16465908, 17498099, 0, 0, 0, -10835341900, [⟨6, 4, 1559414, 50⟩]⟩
theorem interval82_ok : interval82.valid := by decide +kernel
def interval83 : Interval := ⟨3, 17498100, 18530291, 0, 0, 0, -10435661300, [⟨6, 4, 1501906, 50⟩]⟩
theorem interval83_ok : interval83.valid := by decide +kernel
def interval84 : Interval := ⟨3, 18530292, 19562483, 0, 0, 89600924, -12856661228, [⟨7, 5, 1193596, 50⟩]⟩
theorem interval84_ok : interval84.valid := by decide +kernel
def interval85 : Interval := ⟨3, 19562484, 20594675, 0, 0, 97915399, -15695081755, [⟨8, 6, 978297, 50⟩]⟩
theorem interval85_ok : interval85.valid := by decide +kernel
def interval86 : Interval := ⟨3, 20594676, 20702373, 0, 0, 2244430140, -45289995600, [⟨19, 17, 364614, 50⟩]⟩
theorem interval86_ok : interval86.valid := by decide +kernel
def interval87 : Interval := ⟨4, 11534322, 12050417, 0, 0, 545704209, -31370882900, [⟨13, 3, 1211603, 50⟩]⟩
theorem interval87_ok : interval87.valid := by decide +kernel
def interval88 : Interval := ⟨4, 12050418, 12566513, 0, 0, 541674902, -31139207400, [⟨13, 3, 1202658, 50⟩]⟩
theorem interval88_ok : interval88.valid := by decide +kernel
def interval89 : Interval := ⟨4, 12566514, 13082609, 0, 0, 434472000, -22302896000, [⟨10, 3, 1448612, 50⟩]⟩
theorem interval89_ok : interval89.valid := by decide +kernel
def interval90 : Interval := ⟨4, 13082610, 13340657, 0, 0, 576849901, -36035926400, [⟨15, 3, 1047928, 50⟩]⟩
theorem interval90_ok : interval90.valid := by decide +kernel
def interval91 : Interval := ⟨4, 13340658, 13598705, 157133400, 26188900, 523778000, -36062115300, [⟨15, 3, 1047928, 50⟩]⟩
theorem interval91_ok : interval91.valid := by decide +kernel
def interval92 : Interval := ⟨4, 13598706, 13807601, 165661950, 27610325, 496985850, -33160000325, [⟨14, 3, 1104785, 50⟩]⟩
theorem interval92_ok : interval92.valid := by decide +kernel
def interval93 : Interval := ⟨4, 13807602, 14016497, 229480950, 38246825, 305974600, -19161659325, [⟨9, 3, 1530245, 50⟩]⟩
theorem interval93_ok : interval93.valid := by decide +kernel
def interval94 : Interval := ⟨4, 14016498, 14120945, 0, 0, 306334400, -19199546350, [⟨9, 3, 1530245, 50⟩]⟩
theorem interval94_ok : interval94.valid := by decide +kernel
def interval95 : Interval := ⟨4, 14120946, 14225393, 0, 0, 306334400, -19199546350, [⟨9, 3, 1530245, 50⟩]⟩
theorem interval95_ok : interval95.valid := by decide +kernel
def interval96 : Interval := ⟨4, 14225394, 14329841, 0, 0, 303483600, -19020849900, [⟨9, 3, 1516006, 50⟩]⟩
theorem interval96_ok : interval96.valid := by decide +kernel
def interval97 : Interval := ⟨4, 14329842, 14434289, 303126800, 37890850, 227345100, -19134879250, [⟨9, 3, 1516006, 50⟩]⟩
theorem interval97_ok : interval97.valid := by decide +kernel
def interval98 : Interval := ⟨4, 14434290, 14498801, 303126800, 37890850, 227345100, -19134879250, [⟨9, 3, 1516006, 50⟩]⟩
theorem interval98_ok : interval98.valid := by decide +kernel
def interval99 : Interval := ⟨4, 14498802, 14563313, 303126800, 37890850, 227345100, -19134879250, [⟨9, 3, 1516006, 50⟩]⟩
theorem interval99_ok : interval99.valid := by decide +kernel
def interval100 : Interval := ⟨4, 14563314, 14627825, 300331600, 37541450, 225248700, -18958432250, [⟨9, 3, 1502030, 50⟩]⟩
theorem interval100_ok : interval100.valid := by decide +kernel
def interval101 : Interval := ⟨4, 14627826, 14692337, 300331600, 37541450, 225248700, -18958432250, [⟨9, 3, 1502030, 50⟩]⟩
theorem interval101_ok : interval101.valid := by decide +kernel
def interval102 : Interval := ⟨4, 14692338, 14724593, 356574800, 44571850, 89143700, -13756581650, [⟨7, 3, 1781166, 50⟩]⟩
theorem interval102_ok : interval102.valid := by decide +kernel
def interval103 : Interval := ⟨4, 14724594, 14756849, 356574800, 44571850, 89143700, -13756581650, [⟨7, 3, 1781166, 50⟩]⟩
theorem interval103_ok : interval103.valid := by decide +kernel
def interval104 : Interval := ⟨4, 14756850, 14789105, 356574800, 44571850, 89143700, -13756581650, [⟨7, 3, 1781166, 50⟩]⟩
theorem interval104_ok : interval104.valid := by decide +kernel
def interval105 : Interval := ⟨4, 14789106, 14821361, 356574800, 44571850, 89143700, -13756581650, [⟨7, 3, 1781166, 50⟩]⟩
theorem interval105_ok : interval105.valid := by decide +kernel
def interval106 : Interval := ⟨4, 14821362, 14853617, 356158800, 44519850, 89039700, -13756633650, [⟨7, 3, 1781166, 50⟩]⟩
theorem interval106_ok : interval106.valid := by decide +kernel
def interval107 : Interval := ⟨4, 14853618, 14885873, 356158800, 44519850, 89039700, -13756633650, [⟨7, 3, 1781166, 50⟩]⟩
theorem interval107_ok : interval107.valid := by decide +kernel
def interval108 : Interval := ⟨4, 14885874, 14918129, 356158800, 44519850, 89039700, -13756633650, [⟨7, 3, 1781166, 50⟩]⟩
theorem interval108_ok : interval108.valid := by decide +kernel
def interval109 : Interval := ⟨4, 14918130, 14950385, 352718400, 44089800, 88179600, -13607798700, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval109_ok : interval109.valid := by decide +kernel
def interval110 : Interval := ⟨4, 14950386, 14982641, 352718400, 44089800, 88179600, -13607798700, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval110_ok : interval110.valid := by decide +kernel
def interval111 : Interval := ⟨4, 14982642, 15014897, 352718400, 44089800, 88179600, -13607798700, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval111_ok : interval111.valid := by decide +kernel
def interval112 : Interval := ⟨4, 15014898, 15047153, 352718400, 44089800, 88179600, -13607798700, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval112_ok : interval112.valid := by decide +kernel
def interval113 : Interval := ⟨4, 15047154, 15079409, 352718400, 44089800, 88179600, -13607798700, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval113_ok : interval113.valid := by decide +kernel
def interval114 : Interval := ⟨4, 15079410, 15111665, 352718400, 44089800, 88179600, -13607798700, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval114_ok : interval114.valid := by decide +kernel
def interval115 : Interval := ⟨4, 15111666, 15143921, 352718400, 44089800, 88179600, -13607798700, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval115_ok : interval115.valid := by decide +kernel
def interval116 : Interval := ⟨4, 15143922, 15176177, 352718400, 44089800, 88179600, -13607798700, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval116_ok : interval116.valid := by decide +kernel
def interval117 : Interval := ⟨4, 15176178, 15208433, 352718400, 44089800, 88179600, -13607798700, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval117_ok : interval117.valid := by decide +kernel
def interval118 : Interval := ⟨4, 15208434, 15240689, 352306800, 44038350, 88076700, -13607850150, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval118_ok : interval118.valid := by decide +kernel
def interval119 : Interval := ⟨4, 15240690, 15272945, 352306800, 44038350, 88076700, -13607850150, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval119_ok : interval119.valid := by decide +kernel
def interval120 : Interval := ⟨4, 15272946, 15305201, 348944600, 43618075, 87236150, -13462198425, [⟨7, 3, 1743058, 50⟩]⟩
theorem interval120_ok : interval120.valid := by decide +kernel
def interval121 : Interval := ⟨4, 15305202, 15337457, 348944600, 43618075, 87236150, -13462198425, [⟨7, 3, 1743058, 50⟩]⟩
theorem interval121_ok : interval121.valid := by decide +kernel
def interval122 : Interval := ⟨4, 15337458, 15369713, 348944600, 43618075, 87236150, -13462198425, [⟨7, 3, 1743058, 50⟩]⟩
theorem interval122_ok : interval122.valid := by decide +kernel
def interval123 : Interval := ⟨4, 15369714, 15401969, 348944600, 43618075, 87236150, -13462198425, [⟨7, 3, 1743058, 50⟩]⟩
theorem interval123_ok : interval123.valid := by decide +kernel
def interval124 : Interval := ⟨4, 15401970, 15434225, 348944600, 43618075, 87236150, -13462198425, [⟨7, 3, 1743058, 50⟩]⟩
theorem interval124_ok : interval124.valid := by decide +kernel
def interval125 : Interval := ⟨4, 15434226, 15466481, 348944600, 43618075, 87236150, -13462198425, [⟨7, 3, 1743058, 50⟩]⟩
theorem interval125_ok : interval125.valid := by decide +kernel
def interval126 : Interval := ⟨4, 15466482, 15498737, 348537200, 43567150, 87134300, -13462249350, [⟨7, 3, 1743058, 50⟩]⟩
theorem interval126_ok : interval126.valid := by decide +kernel
def interval127 : Interval := ⟨4, 15498738, 15530993, 348537200, 43567150, 87134300, -13462249350, [⟨7, 3, 1743058, 50⟩]⟩
theorem interval127_ok : interval127.valid := by decide +kernel
def interval128 : Interval := ⟨4, 15530994, 15595505, 668414400, 83551800, 0, -11530148400, [⟨6, 4, 1671408, 50⟩]⟩
theorem interval128_ok : interval128.valid := by decide +kernel
def interval129 : Interval := ⟨4, 15595506, 15724529, 668414400, 83551800, 0, -11530148400, [⟨6, 4, 1671408, 50⟩]⟩
theorem interval129_ok : interval129.valid := by decide +kernel
def interval130 : Interval := ⟨4, 15724530, 15853553, 661624800, 82703100, 0, -11413027800, [⟨6, 4, 1654434, 50⟩]⟩
theorem interval130_ok : interval130.valid := by decide +kernel
def interval131 : Interval := ⟨4, 15853554, 15982577, 775906650, 86211850, 0, -13535260450, [⟨7, 3, 1724609, 50⟩]⟩
theorem interval131_ok : interval131.valid := by decide +kernel
def interval132 : Interval := ⟨4, 15982578, 16111601, 767778300, 85308700, 0, -13393465900, [⟨7, 3, 1706546, 50⟩]⟩
theorem interval132_ok : interval132.valid := by decide +kernel
def interval133 : Interval := ⟨4, 16111602, 16240625, 767778300, 85308700, 0, -13393465900, [⟨7, 3, 1706546, 50⟩]⟩
theorem interval133_ok : interval133.valid := by decide +kernel
def interval134 : Interval := ⟨4, 16240626, 16369649, 759818700, 84424300, 0, -13254615100, [⟨7, 3, 1688858, 50⟩]⟩
theorem interval134_ok : interval134.valid := by decide +kernel
def interval135 : Interval := ⟨4, 16369650, 16498673, 648451200, 81056400, 0, -11185783200, [⟨6, 4, 1621500, 50⟩]⟩
theorem interval135_ok : interval135.valid := by decide +kernel
def interval136 : Interval := ⟨4, 16498674, 17530865, 0, 0, 0, -10835341900, [⟨6, 4, 1559414, 50⟩]⟩
theorem interval136_ok : interval136.valid := by decide +kernel
def interval137 : Interval := ⟨4, 17530866, 18563057, 0, 0, 0, -10435661300, [⟨6, 4, 1501906, 50⟩]⟩
theorem interval137_ok : interval137.valid := by decide +kernel
def interval138 : Interval := ⟨4, 18563058, 19595249, 0, 0, 0, -13304447600, [⟨7, 5, 1193596, 50⟩]⟩
theorem interval138_ok : interval138.valid := by decide +kernel
def interval139 : Interval := ⟨4, 19595250, 20627441, 0, 0, 0, -12833939900, [⟨7, 5, 1151398, 50⟩]⟩
theorem interval139_ok : interval139.valid := by decide +kernel
def interval140 : Interval := ⟨4, 20627442, 20702373, 1265293886, 97330299, 0, -16282584597, [⟨8, 6, 972452, 50⟩]⟩
theorem interval140_ok : interval140.valid := by decide +kernel
def interval141 : Interval := ⟨5, 13631472, 13836271, 0, 0, 309239602, -19690857750, [⟨9, 3, 1544753, 50⟩]⟩
theorem interval141_ok : interval141.valid := by decide +kernel
def interval142 : Interval := ⟨5, 13836272, 13938671, 0, 0, 306334798, -19505880750, [⟨9, 3, 1530245, 50⟩]⟩
theorem interval142_ok : interval142.valid := by decide +kernel
def interval143 : Interval := ⟨5, 13938672, 14041071, 0, 0, 306334798, -19505880750, [⟨9, 3, 1530245, 50⟩]⟩
theorem interval143_ok : interval143.valid := by decide +kernel
def interval144 : Interval := ⟨5, 14041072, 14143471, 0, 0, 306334802, -19505880750, [⟨9, 3, 1530245, 50⟩]⟩
theorem interval144_ok : interval144.valid := by decide +kernel
def interval145 : Interval := ⟨5, 14143472, 14245871, 0, 0, 306334802, -19505880750, [⟨9, 3, 1530245, 50⟩]⟩
theorem interval145_ok : interval145.valid := by decide +kernel
def interval146 : Interval := ⟨5, 14245872, 14348271, 0, 0, 303483998, -19324333500, [⟨9, 3, 1516006, 50⟩]⟩
theorem interval146_ok : interval146.valid := by decide +kernel
def interval147 : Interval := ⟨5, 14348272, 14450671, 303126800, 37890850, 227345100, -19362224350, [⟨9, 3, 1516006, 50⟩]⟩
theorem interval147_ok : interval147.valid := by decide +kernel
def interval148 : Interval := ⟨5, 14450672, 14515183, 303126800, 37890850, 227345100, -19362224350, [⟨9, 3, 1516006, 50⟩]⟩
theorem interval148_ok : interval148.valid := by decide +kernel
def interval149 : Interval := ⟨5, 14515184, 14579695, 303126800, 37890850, 227345100, -19362224350, [⟨9, 3, 1516006, 50⟩]⟩
theorem interval149_ok : interval149.valid := by decide +kernel
def interval150 : Interval := ⟨5, 14579696, 14644207, 300331600, 37541450, 225248700, -19183680950, [⟨9, 3, 1502030, 50⟩]⟩
theorem interval150_ok : interval150.valid := by decide +kernel
def interval151 : Interval := ⟨5, 14644208, 14676463, 356574800, 44571850, 89143700, -13845725350, [⟨7, 3, 1781166, 50⟩]⟩
theorem interval151_ok : interval151.valid := by decide +kernel
def interval152 : Interval := ⟨5, 14676464, 14708719, 356574800, 44571850, 89143700, -13845725350, [⟨7, 3, 1781166, 50⟩]⟩
theorem interval152_ok : interval152.valid := by decide +kernel
def interval153 : Interval := ⟨5, 14708720, 14740975, 356574800, 44571850, 89143700, -13845725350, [⟨7, 3, 1781166, 50⟩]⟩
theorem interval153_ok : interval153.valid := by decide +kernel
def interval154 : Interval := ⟨5, 14740976, 14773231, 356574800, 44571850, 89143700, -13845725350, [⟨7, 3, 1781166, 50⟩]⟩
theorem interval154_ok : interval154.valid := by decide +kernel
def interval155 : Interval := ⟨5, 14773232, 14805487, 356574800, 44571850, 89143700, -13845725350, [⟨7, 3, 1781166, 50⟩]⟩
theorem interval155_ok : interval155.valid := by decide +kernel
def interval156 : Interval := ⟨5, 14805488, 14837743, 356574800, 44571850, 89143700, -13845725350, [⟨7, 3, 1781166, 50⟩]⟩
theorem interval156_ok : interval156.valid := by decide +kernel
def interval157 : Interval := ⟨5, 14837744, 14869999, 356158800, 44519850, 89039700, -13845673350, [⟨7, 3, 1781166, 50⟩]⟩
theorem interval157_ok : interval157.valid := by decide +kernel
def interval158 : Interval := ⟨5, 14870000, 14902255, 356158800, 44519850, 89039700, -13845673350, [⟨7, 3, 1781166, 50⟩]⟩
theorem interval158_ok : interval158.valid := by decide +kernel
def interval159 : Interval := ⟨5, 14902256, 14934511, 356158800, 44519850, 89039700, -13845673350, [⟨7, 3, 1781166, 50⟩]⟩
theorem interval159_ok : interval159.valid := by decide +kernel
def interval160 : Interval := ⟨5, 14934512, 14966767, 352718400, 44089800, 88179600, -13695978300, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval160_ok : interval160.valid := by decide +kernel
def interval161 : Interval := ⟨5, 14966768, 14999023, 352718400, 44089800, 88179600, -13695978300, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval161_ok : interval161.valid := by decide +kernel
def interval162 : Interval := ⟨5, 14999024, 15031279, 352718400, 44089800, 88179600, -13695978300, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval162_ok : interval162.valid := by decide +kernel
def interval163 : Interval := ⟨5, 15031280, 15063535, 352718400, 44089800, 88179600, -13695978300, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval163_ok : interval163.valid := by decide +kernel
def interval164 : Interval := ⟨5, 15063536, 15095791, 352718400, 44089800, 88179600, -13695978300, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval164_ok : interval164.valid := by decide +kernel
def interval165 : Interval := ⟨5, 15095792, 15128047, 352718400, 44089800, 88179600, -13695978300, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval165_ok : interval165.valid := by decide +kernel
def interval166 : Interval := ⟨5, 15128048, 15160303, 352718400, 44089800, 88179600, -13695978300, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval166_ok : interval166.valid := by decide +kernel
def interval167 : Interval := ⟨5, 15160304, 15192559, 352718400, 44089800, 88179600, -13695978300, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval167_ok : interval167.valid := by decide +kernel
def interval168 : Interval := ⟨5, 15192560, 15224815, 352718400, 44089800, 88179600, -13695978300, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval168_ok : interval168.valid := by decide +kernel
def interval169 : Interval := ⟨5, 15224816, 15257071, 352306800, 44038350, 88076700, -13695926850, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval169_ok : interval169.valid := by decide +kernel
def interval170 : Interval := ⟨5, 15257072, 15289327, 352306800, 44038350, 88076700, -13695926850, [⟨7, 3, 1761906, 50⟩]⟩
theorem interval170_ok : interval170.valid := by decide +kernel
def interval171 : Interval := ⟨5, 15289328, 15321583, 348944600, 43618075, 87236150, -13549434575, [⟨7, 3, 1743058, 50⟩]⟩
theorem interval171_ok : interval171.valid := by decide +kernel
def interval172 : Interval := ⟨5, 15321584, 15353839, 348944600, 43618075, 87236150, -13549434575, [⟨7, 3, 1743058, 50⟩]⟩
theorem interval172_ok : interval172.valid := by decide +kernel
def interval173 : Interval := ⟨5, 15353840, 15386095, 348537200, 43567150, 87134300, -13549383650, [⟨7, 3, 1743058, 50⟩]⟩
theorem interval173_ok : interval173.valid := by decide +kernel
def interval174 : Interval := ⟨5, 15386096, 15418351, 348537200, 43567150, 87134300, -13549383650, [⟨7, 3, 1743058, 50⟩]⟩
theorem interval174_ok : interval174.valid := by decide +kernel
def interval175 : Interval := ⟨5, 15418352, 15450607, 348537200, 43567150, 87134300, -13549383650, [⟨7, 3, 1743058, 50⟩]⟩
theorem interval175_ok : interval175.valid := by decide +kernel
def interval176 : Interval := ⟨5, 15450608, 15482863, 348537200, 43567150, 87134300, -13549383650, [⟨7, 3, 1743058, 50⟩]⟩
theorem interval176_ok : interval176.valid := by decide +kernel
def interval177 : Interval := ⟨5, 15482864, 15515119, 348537200, 43567150, 87134300, -13549383650, [⟨7, 3, 1743058, 50⟩]⟩
theorem interval177_ok : interval177.valid := by decide +kernel
def interval178 : Interval := ⟨5, 15515120, 15547375, 348537200, 43567150, 87134300, -13549383650, [⟨7, 3, 1743058, 50⟩]⟩
theorem interval178_ok : interval178.valid := by decide +kernel
def interval179 : Interval := ⟨5, 15547376, 15611887, 668414400, 83551800, 0, -11530148400, [⟨6, 4, 1671408, 50⟩]⟩
theorem interval179_ok : interval179.valid := by decide +kernel
def interval180 : Interval := ⟨5, 15611888, 15740911, 668414400, 83551800, 0, -11530148400, [⟨6, 4, 1671408, 50⟩]⟩
theorem interval180_ok : interval180.valid := by decide +kernel
def interval181 : Interval := ⟨5, 15740912, 15869935, 661624800, 82703100, 0, -11413027800, [⟨6, 4, 1654434, 50⟩]⟩
theorem interval181_ok : interval181.valid := by decide +kernel
def interval182 : Interval := ⟨5, 15869936, 15998959, 767778300, 85308700, 0, -13393465900, [⟨7, 3, 1706546, 50⟩]⟩
theorem interval182_ok : interval182.valid := by decide +kernel
def interval183 : Interval := ⟨5, 15998960, 16127983, 767778300, 85308700, 0, -13393465900, [⟨7, 3, 1706546, 50⟩]⟩
theorem interval183_ok : interval183.valid := by decide +kernel
def interval184 : Interval := ⟨5, 16127984, 16257007, 767778300, 85308700, 0, -13393465900, [⟨7, 3, 1706546, 50⟩]⟩
theorem interval184_ok : interval184.valid := by decide +kernel
def interval185 : Interval := ⟨5, 16257008, 16386031, 759818700, 84424300, 0, -13254615100, [⟨7, 3, 1688858, 50⟩]⟩
theorem interval185_ok : interval185.valid := by decide +kernel
def interval186 : Interval := ⟨5, 16386032, 16515055, 648451200, 81056400, 0, -11185783200, [⟨6, 4, 1621500, 50⟩]⟩
theorem interval186_ok : interval186.valid := by decide +kernel
def interval187 : Interval := ⟨5, 16515056, 17547247, 0, 0, 0, -10835341900, [⟨6, 4, 1559414, 50⟩]⟩
theorem interval187_ok : interval187.valid := by decide +kernel
def interval188 : Interval := ⟨5, 17547248, 18579439, 0, 0, 0, -10435661300, [⟨6, 4, 1501906, 50⟩]⟩
theorem interval188_ok : interval188.valid := by decide +kernel
def interval189 : Interval := ⟨5, 18579440, 19611631, 0, 0, 0, -13304447600, [⟨7, 5, 1193596, 50⟩]⟩
theorem interval189_ok : interval189.valid := by decide +kernel
def interval190 : Interval := ⟨5, 19611632, 20643823, 0, 0, 0, -12833939900, [⟨7, 5, 1151398, 50⟩]⟩
theorem interval190_ok : interval190.valid := by decide +kernel
def interval191 : Interval := ⟨5, 20643824, 20702373, 1265293886, 97330299, 0, -16282584597, [⟨8, 6, 972452, 50⟩]⟩
theorem interval191_ok : interval191.valid := by decide +kernel
def interval192 : Interval := ⟨6, 15728622, 15857645, 1315111500, 146123500, 109592625, -18922993250, [⟨9, 3, 1461607, 50⟩]⟩
theorem interval192_ok : interval192.valid := by decide +kernel
def interval193 : Interval := ⟨6, 15857646, 15986669, 776814300, 86312700, 0, -13535462150, [⟨7, 3, 1724609, 50⟩]⟩
theorem interval193_ok : interval193.valid := by decide +kernel
def interval194 : Interval := ⟨6, 15986670, 16115693, 768676950, 85408550, 0, -13393665600, [⟨7, 3, 1706546, 50⟩]⟩
theorem interval194_ok : interval194.valid := by decide +kernel
def interval195 : Interval := ⟨6, 16115694, 16244717, 768676950, 85408550, 0, -13393665600, [⟨7, 3, 1706546, 50⟩]⟩
theorem interval195_ok : interval195.valid := by decide +kernel
def interval196 : Interval := ⟨6, 16244718, 16373741, 760708350, 84523150, 0, -13254812800, [⟨7, 3, 1688858, 50⟩]⟩
theorem interval196_ok : interval196.valid := by decide +kernel
def interval197 : Interval := ⟨6, 16373742, 16502765, 759818700, 84424300, 0, -13254615100, [⟨7, 3, 1688858, 50⟩]⟩
theorem interval197_ok : interval197.valid := by decide +kernel
def interval198 : Interval := ⟨6, 16502766, 16760813, 0, 0, 0, -11155778600, [⟨6, 4, 1605520, 50⟩]⟩
theorem interval198_ok : interval198.valid := by decide +kernel
def interval199 : Interval := ⟨6, 16760814, 17793005, 0, 0, 0, -10732579200, [⟨6, 4, 1544628, 50⟩]⟩
theorem interval199_ok : interval199.valid := by decide +kernel
def interval200 : Interval := ⟨6, 17793006, 18825197, 0, 0, 0, -10340300350, [⟨6, 4, 1488185, 50⟩]⟩
theorem interval200_ok : interval200.valid := by decide +kernel
def interval201 : Interval := ⟨6, 18825198, 19857389, 0, 0, 0, -13207609850, [⟨7, 5, 1184911, 50⟩]⟩
theorem interval201_ok : interval201.valid := by decide +kernel
def interval202 : Interval := ⟨6, 19857390, 20702373, 0, 0, 0, -12833939900, [⟨7, 5, 1151398, 50⟩]⟩
theorem interval202_ok : interval202.valid := by decide +kernel
def interval203 : Interval := ⟨7, 17825772, 18857963, 0, 0, 0, -10340300350, [⟨6, 4, 1488185, 50⟩]⟩
theorem interval203_ok : interval203.valid := by decide +kernel
def interval204 : Interval := ⟨7, 18857964, 19890155, 0, 0, 0, -13112165850, [⟨7, 5, 1176351, 50⟩]⟩
theorem interval204_ok : interval204.valid := by decide +kernel
def interval205 : Interval := ⟨7, 19890156, 20702373, 0, 0, 0, -12833939900, [⟨7, 5, 1151398, 50⟩]⟩
theorem interval205_ok : interval205.valid := by decide +kernel
def interval206 : Interval := ⟨8, 19922922, 20702373, 0, 0, 0, -12833939900, [⟨7, 5, 1151398, 50⟩]⟩
theorem interval206_ok : interval206.valid := by decide +kernel

theorem interval_cover (b W:ℕ) (hb:b≤8)
    (hlo:(3+2*b)*wY-3≤W) (hhi:W≤20702373):
    ∃ c:Interval,c.valid∧c.b=b∧c.lower≤W∧W≤c.upper:=by
  norm_num [wY] at hlo
  interval_cases b
  · by_cases split12435449 : W ≤ 12435449
    · by_cases split7274489 : W ≤ 7274489
      · by_cases split5210105 : W ≤ 5210105
        · by_cases split4177913 : W ≤ 4177913
          · exact ⟨interval0, interval0_ok, rfl, by change 3145722 ≤ W; omega, by change W ≤ 4177913; omega⟩
          · exact ⟨interval1, interval1_ok, rfl, by change 4177914 ≤ W; omega, by change W ≤ 5210105; omega⟩
        · by_cases split6242297 : W ≤ 6242297
          · exact ⟨interval2, interval2_ok, rfl, by change 5210106 ≤ W; omega, by change W ≤ 6242297; omega⟩
          · exact ⟨interval3, interval3_ok, rfl, by change 6242298 ≤ W; omega, by change W ≤ 7274489; omega⟩
      · by_cases split9338873 : W ≤ 9338873
        · by_cases split8306681 : W ≤ 8306681
          · exact ⟨interval4, interval4_ok, rfl, by change 7274490 ≤ W; omega, by change W ≤ 8306681; omega⟩
          · exact ⟨interval5, interval5_ok, rfl, by change 8306682 ≤ W; omega, by change W ≤ 9338873; omega⟩
        · by_cases split10371065 : W ≤ 10371065
          · exact ⟨interval6, interval6_ok, rfl, by change 9338874 ≤ W; omega, by change W ≤ 10371065; omega⟩
          · by_cases split11403257 : W ≤ 11403257
            · exact ⟨interval7, interval7_ok, rfl, by change 10371066 ≤ W; omega, by change W ≤ 11403257; omega⟩
            · exact ⟨interval8, interval8_ok, rfl, by change 11403258 ≤ W; omega, by change W ≤ 12435449; omega⟩
    · by_cases split16564217 : W ≤ 16564217
      · by_cases split14499833 : W ≤ 14499833
        · by_cases split13467641 : W ≤ 13467641
          · exact ⟨interval9, interval9_ok, rfl, by change 12435450 ≤ W; omega, by change W ≤ 13467641; omega⟩
          · exact ⟨interval10, interval10_ok, rfl, by change 13467642 ≤ W; omega, by change W ≤ 14499833; omega⟩
        · by_cases split15532025 : W ≤ 15532025
          · exact ⟨interval11, interval11_ok, rfl, by change 14499834 ≤ W; omega, by change W ≤ 15532025; omega⟩
          · exact ⟨interval12, interval12_ok, rfl, by change 15532026 ≤ W; omega, by change W ≤ 16564217; omega⟩
      · by_cases split18628601 : W ≤ 18628601
        · by_cases split17596409 : W ≤ 17596409
          · exact ⟨interval13, interval13_ok, rfl, by change 16564218 ≤ W; omega, by change W ≤ 17596409; omega⟩
          · exact ⟨interval14, interval14_ok, rfl, by change 17596410 ≤ W; omega, by change W ≤ 18628601; omega⟩
        · by_cases split19660793 : W ≤ 19660793
          · exact ⟨interval15, interval15_ok, rfl, by change 18628602 ≤ W; omega, by change W ≤ 19660793; omega⟩
          · by_cases split20692985 : W ≤ 20692985
            · exact ⟨interval16, interval16_ok, rfl, by change 19660794 ≤ W; omega, by change W ≤ 20692985; omega⟩
            · exact ⟨interval17, interval17_ok, rfl, by change 20692986 ≤ W; omega, by change W ≤ 20702373; omega⟩
  · by_cases split12468215 : W ≤ 12468215
    · by_cases split8339447 : W ≤ 8339447
      · by_cases split6275063 : W ≤ 6275063
        · exact ⟨interval18, interval18_ok, rfl, by change 5242872 ≤ W; omega, by change W ≤ 6275063; omega⟩
        · by_cases split7307255 : W ≤ 7307255
          · exact ⟨interval19, interval19_ok, rfl, by change 6275064 ≤ W; omega, by change W ≤ 7307255; omega⟩
          · exact ⟨interval20, interval20_ok, rfl, by change 7307256 ≤ W; omega, by change W ≤ 8339447; omega⟩
      · by_cases split10403831 : W ≤ 10403831
        · by_cases split9371639 : W ≤ 9371639
          · exact ⟨interval21, interval21_ok, rfl, by change 8339448 ≤ W; omega, by change W ≤ 9371639; omega⟩
          · exact ⟨interval22, interval22_ok, rfl, by change 9371640 ≤ W; omega, by change W ≤ 10403831; omega⟩
        · by_cases split11436023 : W ≤ 11436023
          · exact ⟨interval23, interval23_ok, rfl, by change 10403832 ≤ W; omega, by change W ≤ 11436023; omega⟩
          · exact ⟨interval24, interval24_ok, rfl, by change 11436024 ≤ W; omega, by change W ≤ 12468215; omega⟩
    · by_cases split16596983 : W ≤ 16596983
      · by_cases split14532599 : W ≤ 14532599
        · by_cases split13500407 : W ≤ 13500407
          · exact ⟨interval25, interval25_ok, rfl, by change 12468216 ≤ W; omega, by change W ≤ 13500407; omega⟩
          · exact ⟨interval26, interval26_ok, rfl, by change 13500408 ≤ W; omega, by change W ≤ 14532599; omega⟩
        · by_cases split15564791 : W ≤ 15564791
          · exact ⟨interval27, interval27_ok, rfl, by change 14532600 ≤ W; omega, by change W ≤ 15564791; omega⟩
          · exact ⟨interval28, interval28_ok, rfl, by change 15564792 ≤ W; omega, by change W ≤ 16596983; omega⟩
      · by_cases split18661367 : W ≤ 18661367
        · by_cases split17629175 : W ≤ 17629175
          · exact ⟨interval29, interval29_ok, rfl, by change 16596984 ≤ W; omega, by change W ≤ 17629175; omega⟩
          · exact ⟨interval30, interval30_ok, rfl, by change 17629176 ≤ W; omega, by change W ≤ 18661367; omega⟩
        · by_cases split19693559 : W ≤ 19693559
          · exact ⟨interval31, interval31_ok, rfl, by change 18661368 ≤ W; omega, by change W ≤ 19693559; omega⟩
          · exact ⟨interval32, interval32_ok, rfl, by change 19693560 ≤ W; omega, by change W ≤ 20702373; omega⟩
  · by_cases split13533173 : W ≤ 13533173
    · by_cases split11468789 : W ≤ 11468789
      · by_cases split9404405 : W ≤ 9404405
        · by_cases split8372213 : W ≤ 8372213
          · exact ⟨interval33, interval33_ok, rfl, by change 7340022 ≤ W; omega, by change W ≤ 8372213; omega⟩
          · exact ⟨interval34, interval34_ok, rfl, by change 8372214 ≤ W; omega, by change W ≤ 9404405; omega⟩
        · by_cases split10436597 : W ≤ 10436597
          · exact ⟨interval35, interval35_ok, rfl, by change 9404406 ≤ W; omega, by change W ≤ 10436597; omega⟩
          · exact ⟨interval36, interval36_ok, rfl, by change 10436598 ≤ W; omega, by change W ≤ 11468789; omega⟩
      · by_cases split12500981 : W ≤ 12500981
        · by_cases split11984885 : W ≤ 11984885
          · exact ⟨interval37, interval37_ok, rfl, by change 11468790 ≤ W; omega, by change W ≤ 11984885; omega⟩
          · exact ⟨interval38, interval38_ok, rfl, by change 11984886 ≤ W; omega, by change W ≤ 12500981; omega⟩
        · by_cases split13017077 : W ≤ 13017077
          · exact ⟨interval39, interval39_ok, rfl, by change 12500982 ≤ W; omega, by change W ≤ 13017077; omega⟩
          · by_cases split13275125 : W ≤ 13275125
            · exact ⟨interval40, interval40_ok, rfl, by change 13017078 ≤ W; omega, by change W ≤ 13275125; omega⟩
            · exact ⟨interval41, interval41_ok, rfl, by change 13275126 ≤ W; omega, by change W ≤ 13533173; omega⟩
    · by_cases split15597557 : W ≤ 15597557
      · by_cases split14049269 : W ≤ 14049269
        · by_cases split13791221 : W ≤ 13791221
          · exact ⟨interval42, interval42_ok, rfl, by change 13533174 ≤ W; omega, by change W ≤ 13791221; omega⟩
          · exact ⟨interval43, interval43_ok, rfl, by change 13791222 ≤ W; omega, by change W ≤ 14049269; omega⟩
        · by_cases split14565365 : W ≤ 14565365
          · exact ⟨interval44, interval44_ok, rfl, by change 14049270 ≤ W; omega, by change W ≤ 14565365; omega⟩
          · by_cases split15081461 : W ≤ 15081461
            · exact ⟨interval45, interval45_ok, rfl, by change 14565366 ≤ W; omega, by change W ≤ 15081461; omega⟩
            · exact ⟨interval46, interval46_ok, rfl, by change 15081462 ≤ W; omega, by change W ≤ 15597557; omega⟩
      · by_cases split17661941 : W ≤ 17661941
        · by_cases split16629749 : W ≤ 16629749
          · exact ⟨interval47, interval47_ok, rfl, by change 15597558 ≤ W; omega, by change W ≤ 16629749; omega⟩
          · exact ⟨interval48, interval48_ok, rfl, by change 16629750 ≤ W; omega, by change W ≤ 17661941; omega⟩
        · by_cases split18694133 : W ≤ 18694133
          · exact ⟨interval49, interval49_ok, rfl, by change 17661942 ≤ W; omega, by change W ≤ 18694133; omega⟩
          · by_cases split19726325 : W ≤ 19726325
            · exact ⟨interval50, interval50_ok, rfl, by change 18694134 ≤ W; omega, by change W ≤ 19726325; omega⟩
            · exact ⟨interval51, interval51_ok, rfl, by change 19726326 ≤ W; omega, by change W ≤ 20702373; omega⟩
  · by_cases split14788595 : W ≤ 14788595
    · by_cases split13774835 : W ≤ 13774835
      · by_cases split12533747 : W ≤ 12533747
        · by_cases split11501555 : W ≤ 11501555
          · by_cases split10469363 : W ≤ 10469363
            · exact ⟨interval52, interval52_ok, rfl, by change 9437172 ≤ W; omega, by change W ≤ 10469363; omega⟩
            · exact ⟨interval53, interval53_ok, rfl, by change 10469364 ≤ W; omega, by change W ≤ 11501555; omega⟩
          · by_cases split12017651 : W ≤ 12017651
            · exact ⟨interval54, interval54_ok, rfl, by change 11501556 ≤ W; omega, by change W ≤ 12017651; omega⟩
            · exact ⟨interval55, interval55_ok, rfl, by change 12017652 ≤ W; omega, by change W ≤ 12533747; omega⟩
        · by_cases split13307891 : W ≤ 13307891
          · by_cases split13049843 : W ≤ 13049843
            · exact ⟨interval56, interval56_ok, rfl, by change 12533748 ≤ W; omega, by change W ≤ 13049843; omega⟩
            · exact ⟨interval57, interval57_ok, rfl, by change 13049844 ≤ W; omega, by change W ≤ 13307891; omega⟩
          · by_cases split13565939 : W ≤ 13565939
            · exact ⟨interval58, interval58_ok, rfl, by change 13307892 ≤ W; omega, by change W ≤ 13565939; omega⟩
            · exact ⟨interval59, interval59_ok, rfl, by change 13565940 ≤ W; omega, by change W ≤ 13774835; omega⟩
      · by_cases split14297075 : W ≤ 14297075
        · by_cases split14088179 : W ≤ 14088179
          · by_cases split13983731 : W ≤ 13983731
            · exact ⟨interval60, interval60_ok, rfl, by change 13774836 ≤ W; omega, by change W ≤ 13983731; omega⟩
            · exact ⟨interval61, interval61_ok, rfl, by change 13983732 ≤ W; omega, by change W ≤ 14088179; omega⟩
          · by_cases split14192627 : W ≤ 14192627
            · exact ⟨interval62, interval62_ok, rfl, by change 14088180 ≤ W; omega, by change W ≤ 14192627; omega⟩
            · exact ⟨interval63, interval63_ok, rfl, by change 14192628 ≤ W; omega, by change W ≤ 14297075; omega⟩
        · by_cases split14466035 : W ≤ 14466035
          · by_cases split14401523 : W ≤ 14401523
            · exact ⟨interval64, interval64_ok, rfl, by change 14297076 ≤ W; omega, by change W ≤ 14401523; omega⟩
            · exact ⟨interval65, interval65_ok, rfl, by change 14401524 ≤ W; omega, by change W ≤ 14466035; omega⟩
          · by_cases split14530547 : W ≤ 14530547
            · exact ⟨interval66, interval66_ok, rfl, by change 14466036 ≤ W; omega, by change W ≤ 14530547; omega⟩
            · by_cases split14659571 : W ≤ 14659571
              · exact ⟨interval67, interval67_ok, rfl, by change 14530548 ≤ W; omega, by change W ≤ 14659571; omega⟩
              · exact ⟨interval68, interval68_ok, rfl, by change 14659572 ≤ W; omega, by change W ≤ 14788595; omega⟩
    · by_cases split15949811 : W ≤ 15949811
      · by_cases split15304691 : W ≤ 15304691
        · by_cases split15046643 : W ≤ 15046643
          · by_cases split14917619 : W ≤ 14917619
            · exact ⟨interval69, interval69_ok, rfl, by change 14788596 ≤ W; omega, by change W ≤ 14917619; omega⟩
            · exact ⟨interval70, interval70_ok, rfl, by change 14917620 ≤ W; omega, by change W ≤ 15046643; omega⟩
          · by_cases split15175667 : W ≤ 15175667
            · exact ⟨interval71, interval71_ok, rfl, by change 15046644 ≤ W; omega, by change W ≤ 15175667; omega⟩
            · exact ⟨interval72, interval72_ok, rfl, by change 15175668 ≤ W; omega, by change W ≤ 15304691; omega⟩
        · by_cases split15562739 : W ≤ 15562739
          · by_cases split15433715 : W ≤ 15433715
            · exact ⟨interval73, interval73_ok, rfl, by change 15304692 ≤ W; omega, by change W ≤ 15433715; omega⟩
            · exact ⟨interval74, interval74_ok, rfl, by change 15433716 ≤ W; omega, by change W ≤ 15562739; omega⟩
          · by_cases split15691763 : W ≤ 15691763
            · exact ⟨interval75, interval75_ok, rfl, by change 15562740 ≤ W; omega, by change W ≤ 15691763; omega⟩
            · by_cases split15820787 : W ≤ 15820787
              · exact ⟨interval76, interval76_ok, rfl, by change 15691764 ≤ W; omega, by change W ≤ 15820787; omega⟩
              · exact ⟨interval77, interval77_ok, rfl, by change 15820788 ≤ W; omega, by change W ≤ 15949811; omega⟩
      · by_cases split16465907 : W ≤ 16465907
        · by_cases split16207859 : W ≤ 16207859
          · by_cases split16078835 : W ≤ 16078835
            · exact ⟨interval78, interval78_ok, rfl, by change 15949812 ≤ W; omega, by change W ≤ 16078835; omega⟩
            · exact ⟨interval79, interval79_ok, rfl, by change 16078836 ≤ W; omega, by change W ≤ 16207859; omega⟩
          · by_cases split16336883 : W ≤ 16336883
            · exact ⟨interval80, interval80_ok, rfl, by change 16207860 ≤ W; omega, by change W ≤ 16336883; omega⟩
            · exact ⟨interval81, interval81_ok, rfl, by change 16336884 ≤ W; omega, by change W ≤ 16465907; omega⟩
        · by_cases split18530291 : W ≤ 18530291
          · by_cases split17498099 : W ≤ 17498099
            · exact ⟨interval82, interval82_ok, rfl, by change 16465908 ≤ W; omega, by change W ≤ 17498099; omega⟩
            · exact ⟨interval83, interval83_ok, rfl, by change 17498100 ≤ W; omega, by change W ≤ 18530291; omega⟩
          · by_cases split19562483 : W ≤ 19562483
            · exact ⟨interval84, interval84_ok, rfl, by change 18530292 ≤ W; omega, by change W ≤ 19562483; omega⟩
            · by_cases split20594675 : W ≤ 20594675
              · exact ⟨interval85, interval85_ok, rfl, by change 19562484 ≤ W; omega, by change W ≤ 20594675; omega⟩
              · exact ⟨interval86, interval86_ok, rfl, by change 20594676 ≤ W; omega, by change W ≤ 20702373; omega⟩
  · by_cases split15079409 : W ≤ 15079409
    · by_cases split14563313 : W ≤ 14563313
      · by_cases split13807601 : W ≤ 13807601
        · by_cases split13082609 : W ≤ 13082609
          · by_cases split12050417 : W ≤ 12050417
            · exact ⟨interval87, interval87_ok, rfl, by change 11534322 ≤ W; omega, by change W ≤ 12050417; omega⟩
            · by_cases split12566513 : W ≤ 12566513
              · exact ⟨interval88, interval88_ok, rfl, by change 12050418 ≤ W; omega, by change W ≤ 12566513; omega⟩
              · exact ⟨interval89, interval89_ok, rfl, by change 12566514 ≤ W; omega, by change W ≤ 13082609; omega⟩
          · by_cases split13340657 : W ≤ 13340657
            · exact ⟨interval90, interval90_ok, rfl, by change 13082610 ≤ W; omega, by change W ≤ 13340657; omega⟩
            · by_cases split13598705 : W ≤ 13598705
              · exact ⟨interval91, interval91_ok, rfl, by change 13340658 ≤ W; omega, by change W ≤ 13598705; omega⟩
              · exact ⟨interval92, interval92_ok, rfl, by change 13598706 ≤ W; omega, by change W ≤ 13807601; omega⟩
        · by_cases split14225393 : W ≤ 14225393
          · by_cases split14016497 : W ≤ 14016497
            · exact ⟨interval93, interval93_ok, rfl, by change 13807602 ≤ W; omega, by change W ≤ 14016497; omega⟩
            · by_cases split14120945 : W ≤ 14120945
              · exact ⟨interval94, interval94_ok, rfl, by change 14016498 ≤ W; omega, by change W ≤ 14120945; omega⟩
              · exact ⟨interval95, interval95_ok, rfl, by change 14120946 ≤ W; omega, by change W ≤ 14225393; omega⟩
          · by_cases split14434289 : W ≤ 14434289
            · by_cases split14329841 : W ≤ 14329841
              · exact ⟨interval96, interval96_ok, rfl, by change 14225394 ≤ W; omega, by change W ≤ 14329841; omega⟩
              · exact ⟨interval97, interval97_ok, rfl, by change 14329842 ≤ W; omega, by change W ≤ 14434289; omega⟩
            · by_cases split14498801 : W ≤ 14498801
              · exact ⟨interval98, interval98_ok, rfl, by change 14434290 ≤ W; omega, by change W ≤ 14498801; omega⟩
              · exact ⟨interval99, interval99_ok, rfl, by change 14498802 ≤ W; omega, by change W ≤ 14563313; omega⟩
      · by_cases split14853617 : W ≤ 14853617
        · by_cases split14724593 : W ≤ 14724593
          · by_cases split14627825 : W ≤ 14627825
            · exact ⟨interval100, interval100_ok, rfl, by change 14563314 ≤ W; omega, by change W ≤ 14627825; omega⟩
            · by_cases split14692337 : W ≤ 14692337
              · exact ⟨interval101, interval101_ok, rfl, by change 14627826 ≤ W; omega, by change W ≤ 14692337; omega⟩
              · exact ⟨interval102, interval102_ok, rfl, by change 14692338 ≤ W; omega, by change W ≤ 14724593; omega⟩
          · by_cases split14789105 : W ≤ 14789105
            · by_cases split14756849 : W ≤ 14756849
              · exact ⟨interval103, interval103_ok, rfl, by change 14724594 ≤ W; omega, by change W ≤ 14756849; omega⟩
              · exact ⟨interval104, interval104_ok, rfl, by change 14756850 ≤ W; omega, by change W ≤ 14789105; omega⟩
            · by_cases split14821361 : W ≤ 14821361
              · exact ⟨interval105, interval105_ok, rfl, by change 14789106 ≤ W; omega, by change W ≤ 14821361; omega⟩
              · exact ⟨interval106, interval106_ok, rfl, by change 14821362 ≤ W; omega, by change W ≤ 14853617; omega⟩
        · by_cases split14950385 : W ≤ 14950385
          · by_cases split14885873 : W ≤ 14885873
            · exact ⟨interval107, interval107_ok, rfl, by change 14853618 ≤ W; omega, by change W ≤ 14885873; omega⟩
            · by_cases split14918129 : W ≤ 14918129
              · exact ⟨interval108, interval108_ok, rfl, by change 14885874 ≤ W; omega, by change W ≤ 14918129; omega⟩
              · exact ⟨interval109, interval109_ok, rfl, by change 14918130 ≤ W; omega, by change W ≤ 14950385; omega⟩
          · by_cases split15014897 : W ≤ 15014897
            · by_cases split14982641 : W ≤ 14982641
              · exact ⟨interval110, interval110_ok, rfl, by change 14950386 ≤ W; omega, by change W ≤ 14982641; omega⟩
              · exact ⟨interval111, interval111_ok, rfl, by change 14982642 ≤ W; omega, by change W ≤ 15014897; omega⟩
            · by_cases split15047153 : W ≤ 15047153
              · exact ⟨interval112, interval112_ok, rfl, by change 15014898 ≤ W; omega, by change W ≤ 15047153; omega⟩
              · exact ⟨interval113, interval113_ok, rfl, by change 15047154 ≤ W; omega, by change W ≤ 15079409; omega⟩
    · by_cases split15498737 : W ≤ 15498737
      · by_cases split15272945 : W ≤ 15272945
        · by_cases split15176177 : W ≤ 15176177
          · by_cases split15111665 : W ≤ 15111665
            · exact ⟨interval114, interval114_ok, rfl, by change 15079410 ≤ W; omega, by change W ≤ 15111665; omega⟩
            · by_cases split15143921 : W ≤ 15143921
              · exact ⟨interval115, interval115_ok, rfl, by change 15111666 ≤ W; omega, by change W ≤ 15143921; omega⟩
              · exact ⟨interval116, interval116_ok, rfl, by change 15143922 ≤ W; omega, by change W ≤ 15176177; omega⟩
          · by_cases split15208433 : W ≤ 15208433
            · exact ⟨interval117, interval117_ok, rfl, by change 15176178 ≤ W; omega, by change W ≤ 15208433; omega⟩
            · by_cases split15240689 : W ≤ 15240689
              · exact ⟨interval118, interval118_ok, rfl, by change 15208434 ≤ W; omega, by change W ≤ 15240689; omega⟩
              · exact ⟨interval119, interval119_ok, rfl, by change 15240690 ≤ W; omega, by change W ≤ 15272945; omega⟩
        · by_cases split15369713 : W ≤ 15369713
          · by_cases split15305201 : W ≤ 15305201
            · exact ⟨interval120, interval120_ok, rfl, by change 15272946 ≤ W; omega, by change W ≤ 15305201; omega⟩
            · by_cases split15337457 : W ≤ 15337457
              · exact ⟨interval121, interval121_ok, rfl, by change 15305202 ≤ W; omega, by change W ≤ 15337457; omega⟩
              · exact ⟨interval122, interval122_ok, rfl, by change 15337458 ≤ W; omega, by change W ≤ 15369713; omega⟩
          · by_cases split15434225 : W ≤ 15434225
            · by_cases split15401969 : W ≤ 15401969
              · exact ⟨interval123, interval123_ok, rfl, by change 15369714 ≤ W; omega, by change W ≤ 15401969; omega⟩
              · exact ⟨interval124, interval124_ok, rfl, by change 15401970 ≤ W; omega, by change W ≤ 15434225; omega⟩
            · by_cases split15466481 : W ≤ 15466481
              · exact ⟨interval125, interval125_ok, rfl, by change 15434226 ≤ W; omega, by change W ≤ 15466481; omega⟩
              · exact ⟨interval126, interval126_ok, rfl, by change 15466482 ≤ W; omega, by change W ≤ 15498737; omega⟩
      · by_cases split16240625 : W ≤ 16240625
        · by_cases split15724529 : W ≤ 15724529
          · by_cases split15530993 : W ≤ 15530993
            · exact ⟨interval127, interval127_ok, rfl, by change 15498738 ≤ W; omega, by change W ≤ 15530993; omega⟩
            · by_cases split15595505 : W ≤ 15595505
              · exact ⟨interval128, interval128_ok, rfl, by change 15530994 ≤ W; omega, by change W ≤ 15595505; omega⟩
              · exact ⟨interval129, interval129_ok, rfl, by change 15595506 ≤ W; omega, by change W ≤ 15724529; omega⟩
          · by_cases split15982577 : W ≤ 15982577
            · by_cases split15853553 : W ≤ 15853553
              · exact ⟨interval130, interval130_ok, rfl, by change 15724530 ≤ W; omega, by change W ≤ 15853553; omega⟩
              · exact ⟨interval131, interval131_ok, rfl, by change 15853554 ≤ W; omega, by change W ≤ 15982577; omega⟩
            · by_cases split16111601 : W ≤ 16111601
              · exact ⟨interval132, interval132_ok, rfl, by change 15982578 ≤ W; omega, by change W ≤ 16111601; omega⟩
              · exact ⟨interval133, interval133_ok, rfl, by change 16111602 ≤ W; omega, by change W ≤ 16240625; omega⟩
        · by_cases split17530865 : W ≤ 17530865
          · by_cases split16369649 : W ≤ 16369649
            · exact ⟨interval134, interval134_ok, rfl, by change 16240626 ≤ W; omega, by change W ≤ 16369649; omega⟩
            · by_cases split16498673 : W ≤ 16498673
              · exact ⟨interval135, interval135_ok, rfl, by change 16369650 ≤ W; omega, by change W ≤ 16498673; omega⟩
              · exact ⟨interval136, interval136_ok, rfl, by change 16498674 ≤ W; omega, by change W ≤ 17530865; omega⟩
          · by_cases split19595249 : W ≤ 19595249
            · by_cases split18563057 : W ≤ 18563057
              · exact ⟨interval137, interval137_ok, rfl, by change 17530866 ≤ W; omega, by change W ≤ 18563057; omega⟩
              · exact ⟨interval138, interval138_ok, rfl, by change 18563058 ≤ W; omega, by change W ≤ 19595249; omega⟩
            · by_cases split20627441 : W ≤ 20627441
              · exact ⟨interval139, interval139_ok, rfl, by change 19595250 ≤ W; omega, by change W ≤ 20627441; omega⟩
              · exact ⟨interval140, interval140_ok, rfl, by change 20627442 ≤ W; omega, by change W ≤ 20702373; omega⟩
  · by_cases split15128047 : W ≤ 15128047
    · by_cases split14708719 : W ≤ 14708719
      · by_cases split14348271 : W ≤ 14348271
        · by_cases split14041071 : W ≤ 14041071
          · by_cases split13836271 : W ≤ 13836271
            · exact ⟨interval141, interval141_ok, rfl, by change 13631472 ≤ W; omega, by change W ≤ 13836271; omega⟩
            · by_cases split13938671 : W ≤ 13938671
              · exact ⟨interval142, interval142_ok, rfl, by change 13836272 ≤ W; omega, by change W ≤ 13938671; omega⟩
              · exact ⟨interval143, interval143_ok, rfl, by change 13938672 ≤ W; omega, by change W ≤ 14041071; omega⟩
          · by_cases split14143471 : W ≤ 14143471
            · exact ⟨interval144, interval144_ok, rfl, by change 14041072 ≤ W; omega, by change W ≤ 14143471; omega⟩
            · by_cases split14245871 : W ≤ 14245871
              · exact ⟨interval145, interval145_ok, rfl, by change 14143472 ≤ W; omega, by change W ≤ 14245871; omega⟩
              · exact ⟨interval146, interval146_ok, rfl, by change 14245872 ≤ W; omega, by change W ≤ 14348271; omega⟩
        · by_cases split14579695 : W ≤ 14579695
          · by_cases split14450671 : W ≤ 14450671
            · exact ⟨interval147, interval147_ok, rfl, by change 14348272 ≤ W; omega, by change W ≤ 14450671; omega⟩
            · by_cases split14515183 : W ≤ 14515183
              · exact ⟨interval148, interval148_ok, rfl, by change 14450672 ≤ W; omega, by change W ≤ 14515183; omega⟩
              · exact ⟨interval149, interval149_ok, rfl, by change 14515184 ≤ W; omega, by change W ≤ 14579695; omega⟩
          · by_cases split14644207 : W ≤ 14644207
            · exact ⟨interval150, interval150_ok, rfl, by change 14579696 ≤ W; omega, by change W ≤ 14644207; omega⟩
            · by_cases split14676463 : W ≤ 14676463
              · exact ⟨interval151, interval151_ok, rfl, by change 14644208 ≤ W; omega, by change W ≤ 14676463; omega⟩
              · exact ⟨interval152, interval152_ok, rfl, by change 14676464 ≤ W; omega, by change W ≤ 14708719; omega⟩
      · by_cases split14902255 : W ≤ 14902255
        · by_cases split14805487 : W ≤ 14805487
          · by_cases split14740975 : W ≤ 14740975
            · exact ⟨interval153, interval153_ok, rfl, by change 14708720 ≤ W; omega, by change W ≤ 14740975; omega⟩
            · by_cases split14773231 : W ≤ 14773231
              · exact ⟨interval154, interval154_ok, rfl, by change 14740976 ≤ W; omega, by change W ≤ 14773231; omega⟩
              · exact ⟨interval155, interval155_ok, rfl, by change 14773232 ≤ W; omega, by change W ≤ 14805487; omega⟩
          · by_cases split14837743 : W ≤ 14837743
            · exact ⟨interval156, interval156_ok, rfl, by change 14805488 ≤ W; omega, by change W ≤ 14837743; omega⟩
            · by_cases split14869999 : W ≤ 14869999
              · exact ⟨interval157, interval157_ok, rfl, by change 14837744 ≤ W; omega, by change W ≤ 14869999; omega⟩
              · exact ⟨interval158, interval158_ok, rfl, by change 14870000 ≤ W; omega, by change W ≤ 14902255; omega⟩
        · by_cases split14999023 : W ≤ 14999023
          · by_cases split14934511 : W ≤ 14934511
            · exact ⟨interval159, interval159_ok, rfl, by change 14902256 ≤ W; omega, by change W ≤ 14934511; omega⟩
            · by_cases split14966767 : W ≤ 14966767
              · exact ⟨interval160, interval160_ok, rfl, by change 14934512 ≤ W; omega, by change W ≤ 14966767; omega⟩
              · exact ⟨interval161, interval161_ok, rfl, by change 14966768 ≤ W; omega, by change W ≤ 14999023; omega⟩
          · by_cases split15063535 : W ≤ 15063535
            · by_cases split15031279 : W ≤ 15031279
              · exact ⟨interval162, interval162_ok, rfl, by change 14999024 ≤ W; omega, by change W ≤ 15031279; omega⟩
              · exact ⟨interval163, interval163_ok, rfl, by change 15031280 ≤ W; omega, by change W ≤ 15063535; omega⟩
            · by_cases split15095791 : W ≤ 15095791
              · exact ⟨interval164, interval164_ok, rfl, by change 15063536 ≤ W; omega, by change W ≤ 15095791; omega⟩
              · exact ⟨interval165, interval165_ok, rfl, by change 15095792 ≤ W; omega, by change W ≤ 15128047; omega⟩
    · by_cases split15547375 : W ≤ 15547375
      · by_cases split15321583 : W ≤ 15321583
        · by_cases split15224815 : W ≤ 15224815
          · by_cases split15160303 : W ≤ 15160303
            · exact ⟨interval166, interval166_ok, rfl, by change 15128048 ≤ W; omega, by change W ≤ 15160303; omega⟩
            · by_cases split15192559 : W ≤ 15192559
              · exact ⟨interval167, interval167_ok, rfl, by change 15160304 ≤ W; omega, by change W ≤ 15192559; omega⟩
              · exact ⟨interval168, interval168_ok, rfl, by change 15192560 ≤ W; omega, by change W ≤ 15224815; omega⟩
          · by_cases split15257071 : W ≤ 15257071
            · exact ⟨interval169, interval169_ok, rfl, by change 15224816 ≤ W; omega, by change W ≤ 15257071; omega⟩
            · by_cases split15289327 : W ≤ 15289327
              · exact ⟨interval170, interval170_ok, rfl, by change 15257072 ≤ W; omega, by change W ≤ 15289327; omega⟩
              · exact ⟨interval171, interval171_ok, rfl, by change 15289328 ≤ W; omega, by change W ≤ 15321583; omega⟩
        · by_cases split15418351 : W ≤ 15418351
          · by_cases split15353839 : W ≤ 15353839
            · exact ⟨interval172, interval172_ok, rfl, by change 15321584 ≤ W; omega, by change W ≤ 15353839; omega⟩
            · by_cases split15386095 : W ≤ 15386095
              · exact ⟨interval173, interval173_ok, rfl, by change 15353840 ≤ W; omega, by change W ≤ 15386095; omega⟩
              · exact ⟨interval174, interval174_ok, rfl, by change 15386096 ≤ W; omega, by change W ≤ 15418351; omega⟩
          · by_cases split15482863 : W ≤ 15482863
            · by_cases split15450607 : W ≤ 15450607
              · exact ⟨interval175, interval175_ok, rfl, by change 15418352 ≤ W; omega, by change W ≤ 15450607; omega⟩
              · exact ⟨interval176, interval176_ok, rfl, by change 15450608 ≤ W; omega, by change W ≤ 15482863; omega⟩
            · by_cases split15515119 : W ≤ 15515119
              · exact ⟨interval177, interval177_ok, rfl, by change 15482864 ≤ W; omega, by change W ≤ 15515119; omega⟩
              · exact ⟨interval178, interval178_ok, rfl, by change 15515120 ≤ W; omega, by change W ≤ 15547375; omega⟩
      · by_cases split16257007 : W ≤ 16257007
        · by_cases split15869935 : W ≤ 15869935
          · by_cases split15611887 : W ≤ 15611887
            · exact ⟨interval179, interval179_ok, rfl, by change 15547376 ≤ W; omega, by change W ≤ 15611887; omega⟩
            · by_cases split15740911 : W ≤ 15740911
              · exact ⟨interval180, interval180_ok, rfl, by change 15611888 ≤ W; omega, by change W ≤ 15740911; omega⟩
              · exact ⟨interval181, interval181_ok, rfl, by change 15740912 ≤ W; omega, by change W ≤ 15869935; omega⟩
          · by_cases split15998959 : W ≤ 15998959
            · exact ⟨interval182, interval182_ok, rfl, by change 15869936 ≤ W; omega, by change W ≤ 15998959; omega⟩
            · by_cases split16127983 : W ≤ 16127983
              · exact ⟨interval183, interval183_ok, rfl, by change 15998960 ≤ W; omega, by change W ≤ 16127983; omega⟩
              · exact ⟨interval184, interval184_ok, rfl, by change 16127984 ≤ W; omega, by change W ≤ 16257007; omega⟩
        · by_cases split17547247 : W ≤ 17547247
          · by_cases split16386031 : W ≤ 16386031
            · exact ⟨interval185, interval185_ok, rfl, by change 16257008 ≤ W; omega, by change W ≤ 16386031; omega⟩
            · by_cases split16515055 : W ≤ 16515055
              · exact ⟨interval186, interval186_ok, rfl, by change 16386032 ≤ W; omega, by change W ≤ 16515055; omega⟩
              · exact ⟨interval187, interval187_ok, rfl, by change 16515056 ≤ W; omega, by change W ≤ 17547247; omega⟩
          · by_cases split19611631 : W ≤ 19611631
            · by_cases split18579439 : W ≤ 18579439
              · exact ⟨interval188, interval188_ok, rfl, by change 17547248 ≤ W; omega, by change W ≤ 18579439; omega⟩
              · exact ⟨interval189, interval189_ok, rfl, by change 18579440 ≤ W; omega, by change W ≤ 19611631; omega⟩
            · by_cases split20643823 : W ≤ 20643823
              · exact ⟨interval190, interval190_ok, rfl, by change 19611632 ≤ W; omega, by change W ≤ 20643823; omega⟩
              · exact ⟨interval191, interval191_ok, rfl, by change 20643824 ≤ W; omega, by change W ≤ 20702373; omega⟩
  · by_cases split16373741 : W ≤ 16373741
    · by_cases split15986669 : W ≤ 15986669
      · by_cases split15857645 : W ≤ 15857645
        · exact ⟨interval192, interval192_ok, rfl, by change 15728622 ≤ W; omega, by change W ≤ 15857645; omega⟩
        · exact ⟨interval193, interval193_ok, rfl, by change 15857646 ≤ W; omega, by change W ≤ 15986669; omega⟩
      · by_cases split16115693 : W ≤ 16115693
        · exact ⟨interval194, interval194_ok, rfl, by change 15986670 ≤ W; omega, by change W ≤ 16115693; omega⟩
        · by_cases split16244717 : W ≤ 16244717
          · exact ⟨interval195, interval195_ok, rfl, by change 16115694 ≤ W; omega, by change W ≤ 16244717; omega⟩
          · exact ⟨interval196, interval196_ok, rfl, by change 16244718 ≤ W; omega, by change W ≤ 16373741; omega⟩
    · by_cases split17793005 : W ≤ 17793005
      · by_cases split16502765 : W ≤ 16502765
        · exact ⟨interval197, interval197_ok, rfl, by change 16373742 ≤ W; omega, by change W ≤ 16502765; omega⟩
        · by_cases split16760813 : W ≤ 16760813
          · exact ⟨interval198, interval198_ok, rfl, by change 16502766 ≤ W; omega, by change W ≤ 16760813; omega⟩
          · exact ⟨interval199, interval199_ok, rfl, by change 16760814 ≤ W; omega, by change W ≤ 17793005; omega⟩
      · by_cases split18825197 : W ≤ 18825197
        · exact ⟨interval200, interval200_ok, rfl, by change 17793006 ≤ W; omega, by change W ≤ 18825197; omega⟩
        · by_cases split19857389 : W ≤ 19857389
          · exact ⟨interval201, interval201_ok, rfl, by change 18825198 ≤ W; omega, by change W ≤ 19857389; omega⟩
          · exact ⟨interval202, interval202_ok, rfl, by change 19857390 ≤ W; omega, by change W ≤ 20702373; omega⟩
  · by_cases split18857963 : W ≤ 18857963
    · exact ⟨interval203, interval203_ok, rfl, by change 17825772 ≤ W; omega, by change W ≤ 18857963; omega⟩
    · by_cases split19890155 : W ≤ 19890155
      · exact ⟨interval204, interval204_ok, rfl, by change 18857964 ≤ W; omega, by change W ≤ 19890155; omega⟩
      · exact ⟨interval205, interval205_ok, rfl, by change 19890156 ≤ W; omega, by change W ≤ 20702373; omega⟩
  · exact ⟨interval206, interval206_ok, rfl, by change 19922922 ≤ W; omega, by change W ≤ 20702373; omega⟩

theorem quotient_surplus {ι:Type*} [Fintype ι] (t:Ticket) {lower upper W:ℕ} {k:ι→ℕ}
    (ht:t.valid upper=true) (hlo:lower≤W) (hN:Fintype.card ι=N)
    (h:(↑(∑ i,t.orderCost (k i)):ℤ) < t.base lower):
    let V:=varsKerDExact wY t.weight t.s - varsKerDExact wY (t.weight-W) (t.s-3)
    N*rankKerD t.m t.s*(t.height+1)+V*(t.weight/wY) <
      V*(t.height+1)+(∑ i:ι,rankKerD (t.m - min (k i) t.m) (t.s-3))*(t.height-373+1):=by
  classical
  dsimp only
  unfold Ticket.valid at ht
  obtain ⟨_,_,hH,hwidth,_⟩:=of_decide_eq_true ht
  let R:=rankKerD t.m t.s
  let V:=varsKerDExact wY t.weight t.s - varsKerDExact wY (t.weight-W) (t.s-3)
  let U:= ∑ i:ι,rankKerD (t.m - min (k i) t.m) (t.s-3)
  let cost:=t.height - 373+1
  have hcost:t.height - 372=cost:=by dsimp [cost];omega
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
  have hbase:t.base lower≤(V:ℤ)*↑(t.height+1-t.weight/wY) - N*(R:ℤ)*373:=by
    unfold Ticket.base
    rw [← fmR_eq]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hV) (by positivity)) _
  rw [hsum] at h
  have he:(↑(t.height+1-t.weight/wY):ℤ)=(t.height:ℤ)+1-(t.weight/wY:ℕ):=by
    rw [Nat.cast_sub (by omega)]
    push_cast <;> rfl
  rw [he] at hbase
  have hd:(cost:ℤ)+373=(t.height:ℤ)+1:=by
    change (↑(t.height - 373):ℤ)+1+373=(t.height:ℤ)+1
    rw [Nat.cast_sub hH]
    ring
  have hbase':t.base lower≤(V:ℤ)*((cost:ℤ)+373-(t.weight/wY:ℕ)) - N*(R:ℤ)*373:=by
    rw [hd]
    exact hbase
  change N*R*(t.height+1)+V*(t.weight/wY) < V*(t.height+1)+U*cost
  have hfin:(N:ℤ)*(R:ℤ)*((t.height:ℤ)+1)+(V:ℤ)*(t.weight/wY:ℕ) <
      (V:ℤ)*((t.height:ℤ)+1)+(U:ℤ)*(cost:ℤ):=by
    let common:ℤ:=(N:ℤ)*(R:ℤ)*373+(V:ℤ)*(t.weight/wY:ℕ)+(U:ℤ)*(cost:ℤ)
    have hs:(cost:ℤ)*(N*(R:ℤ)-(U:ℤ))+common <
        (V:ℤ)*((cost:ℤ)+373-(t.weight/wY:ℕ)) - N*(R:ℤ)*373+common:=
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
    (hW:wdeg wY F=W) (hZ:wYZ 1 F≤373)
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
      (dy:=1) (d:=3) (D_ZF:=373) (W_F:=W)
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
    degZ_resultant_le F G 3 t.s 373 t.height (natDegree_Z_le_of_wYZ hZ) hGZ
  have hΦvan: ∀ z∈S,triEval Φ z (P z)=0:=by
    intro z hz
    have onG:evalContact (evalZContact G z) (P z)=0:=by
      apply hGvan A (by unfold Ticket.weight A;have hpos:1≤2*1478741*t.m:=Nat.le_trans (by decide) (Nat.mul_le_mul_left (2*1478741) hm);omega) z (P z) (hP z hz) (Az z) (hfit z hz)
      · intro i hi;rw [eval_linePow,pow_one];exact hmatch z hz i hi
      · exact hF ▸ hvan z hz
    exact triEval_resultant_eq_zero F G 3 t.s hD.le hGdeg (by omega) z (P z) (hvan z hz) onG
  exact (card_le_of_biPoly_pow u₀ u₁ 1 le_rfl Φ (t.degree c.upper) t.resultantHeight hΦ hB hHZ
    S P Az hP hΦvan hfit (by simpa only [pow_one] using hmatch) hbad).trans hcap

/-- The degree-three bound uses the leading slope coefficient for the
interpolation budget. No resultant of two slope coefficients is needed. -/
theorem cubic
    (u₀ u₁:Idx→Fld) (F:ContactPoly (Polynomial Fld))
    (hirr:Irreducible F) (hD:contactDeriv F=0)
    (hdeg:F.natDegree=3) (hW:wdeg wY F≤20702373) (hZ:wYZ 1 F≤373)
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
    change W≤20702373 at hW
    rw [hw] at hlo
    omega
  have hdeg3:f3.natDegree≤16:=by omega
  have hheight: ∀ j i,((f3.coeff j).coeff i).natDegree≤373:=
    natDegree_Z_le_of_wYZ hZ 3
  classical
  let S_f3:=S.filter fun z=> triEval f3 z (P z)=0
  let S_d3:=S.filter fun z=> ¬ (evalZBiPoly f3 z≠0 ∧
    (evalZBiPoly f3 z).natDegree=f3.natDegree)
  let clean:=S.filter fun z=> triEval f3 z (P z)≠0 ∧
    (evalZBiPoly f3 z≠0∧(evalZBiPoly f3 z).natDegree=f3.natDegree)
  have liftMatch: ∀ z∈S, ∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i:=
    fun z hz i hi=> (hmatch z hz i).mp hi
  have hs3:(S_f3.card:ℚ)≤99999999627:=by
    refine (card_le_of_biPoly_pow u₀ u₁ 1 le_rfl f3 16 373 hf3 hdeg3 hheight S_f3 P Az
      (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).1) (fun z hz=> (Finset.mem_filter.mp hz).2)
      (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.1)
      (fun z hz i hi=> by simpa only [pow_one] using liftMatch z (Finset.mem_filter.mp hz).1 i hi)
      (fun z hz=> (hP z (Finset.mem_filter.mp hz).1).2.2)).trans ?_
    unfold arklibBoundPowQ;norm_num [N,wY,A]
  have hsd3:S_d3.card≤373:=card_evalZBiPoly_good_deg_le f3 hf3 hheight S
  have hclean:(clean.card:ℚ)≤quotCap:=by
    by_cases hnon:clean.Nonempty
    · obtain ⟨z₀,hz₀⟩:=hnon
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
          · rw [if_pos hi,liftMatch z₀ hzS i hi,hFz]
            exact cubic_biMultGE (by decide) _ _ _ (by simpa [eval_linePow] using hloc i)
          · rw [if_neg hi]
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
    · simp [Finset.not_nonempty_iff_eq_empty.mp hnon,quotCap]
  have hsub:S ⊆ clean ∪ (S_f3 ∪ S_d3):=by
    intro z hz
    simp only [Finset.mem_union,Finset.mem_filter,clean,S_f3,S_d3,hz,true_and]
    tauto
  have hsplit:S.card≤clean.card+(S_f3.card+S_d3.card):=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have hs3n:S_f3.card≤99999999627:=by exact_mod_cast hs3
  have hcleann:clean.card≤quotCap:=by exact_mod_cast hclean
  unfold quotCap at hcleann
  omega

end
end ProximityPrize.SubmissionBinaryLower.B6410CubicCase
end
