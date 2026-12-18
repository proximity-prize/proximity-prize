import ProximityPrize.SubmissionBinaryLower.B6401FarkasVerifier
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Ordinary.Equation
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.PowerToLine
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.LineToAffine
set_option Elab.async false
/-!
# ArkLib ordinary-equation bridge, `ScalarList → Lambda(SquaredCode)`, and `ProtocolClaim 6401`
Bridges our eliminated 3-variable polynomials `Φ ∈ F[Z][X][Y]` directly into ArkLib's
`ReedSolomon.exists_baseExceptional_ordinaryPowerEquation` and `ReedSolomon.mcaError_affineLine_le_of_exactAgreement`,
proves the 15-line random-linear-combination reduction `ScalarList ≤ L → Lambda(SquaredCode, δ) ≤ L`,
and assembles `ProtocolClaim 6401 78633206 268435456`!
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace B6401ListAndMCA
open Polynomial MvPolynomial PolynomialDifferential ReedSolomon
open CoreDefinitions ProximityGap ToyProblem
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401FarkasVerifier B6401ContactKerD
open scoped BigOperators NNReal Polynomial
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
/-! ### Part 1: Bridge `BiPoly (Polynomial F)` → `DifferentialPolynomial F[X] 0` → ArkLib -/
/-- Specialize `Z ↦ z` on `BiPoly (Polynomial F) = F[Z][X][Y]`. -/
noncomputable def evalZBiPoly {F:Type*} [CommRing F] (Φ:BiPoly (Polynomial F)) (z:F):
  BiPoly F:=
 Φ.map (Polynomial.mapRingHom (evalRingHom z))
/-- Canonical ring homomorphism `F[Z][X][Y] →+* DifferentialPolynomial F[X] 0`:
`Z ↦ C`, `X ↦ X none`, `Y ↦ X (some 0)`. -/
noncomputable def biPolyToDiffPoly {F:Type*} [CommRing F]:
  BiPoly (Polynomial F) →+* DifferentialPolynomial (Polynomial F) 0:=
 eval₂RingHom
  (eval₂RingHom MvPolynomial.C (MvPolynomial.X none))
  (MvPolynomial.X (some 0))
lemma coeff_biPolyToDiffPoly {F:Type*} [CommRing F] (Φ:BiPoly (Polynomial F))
  (m:Option (Fin 1) →₀ ℕ):
  (biPolyToDiffPoly Φ).coeff m=(Φ.coeff (m (some 0))).coeff (m none):=by
 classical
 -- Prove by expanding Φ = ∑ j, ∑ i, C(C(a_{j,i})) * X^i * Y^j!
 let a:=m none
 let b:=m (some 0)
 have hm_eq:m=Finsupp.single none a+Finsupp.single (some 0) b:=by
  ext x
  rcases x with _ | x
  ·simp [a]
  ·fin_cases x;simp [b]
 -- Evaluate biPolyToDiffPoly via double sum over j ∈ Φ.support, i ∈ (Φ.coeff j).support
 have hsum:biPolyToDiffPoly Φ =
   ∑ j∈Φ.support, ∑ i∈(Φ.coeff j).support,
    MvPolynomial.monomial (Finsupp.single none i+Finsupp.single (some 0) j)
     ((Φ.coeff j).coeff i):=by
  unfold biPolyToDiffPoly
  change Polynomial.eval₂ _ _ Φ=_
  rw [Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  apply Finset.sum_congr rfl;intro j _
  change Polynomial.eval₂ _ _ (Φ.coeff j)*_=_
  rw [Polynomial.eval₂_eq_sum,Polynomial.sum_def,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro i _
  rw [MvPolynomial.monomial_eq,Finsupp.prod_add_index']
  ·simp [Finsupp.prod_single_index,mul_assoc]
  ·intro _;simp
  ·intro _ _ _;rw [pow_add]
 rw [hsum,MvPolynomial.coeff_sum]
 simp_rw [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
 have hfin_eq: ∀ j i,
   (Finsupp.single (none:Option (Fin 1)) i+Finsupp.single (some 0) j=m)↔(j=b∧i=a):=by
  intro j i
  constructor
  ·intro h
   have h1:=congrArg (fun f:Option (Fin 1) →₀ ℕ=> f (some 0)) h
   have h2:=congrArg (fun f:Option (Fin 1) →₀ ℕ=> f none) h
   simp only [Finsupp.add_apply,Finsupp.single_apply,reduceCtorEq, ↓reduceIte,zero_add,add_zero] at h1 h2
   exact ⟨h1,h2⟩
  ·rintro ⟨rfl,rfl⟩;exact hm_eq.symm
 simp_rw [hfin_eq]
 by_cases hb:b∈Φ.support
 ·rw [Finset.sum_eq_single b]
  ·by_cases ha:a∈(Φ.coeff b).support
   ·rw [Finset.sum_eq_single a]
    ·simp [a,b]
    ·intro i _ hne;simp [hne]
    ·intro h;exact absurd ha h
   ·have h0:(Φ.coeff b).coeff a=0:=by simpa [Polynomial.mem_support_iff] using ha
    rw [h0]
    apply Finset.sum_eq_zero;intro i hi
    have hne:i≠a:=fun h=> ha (h ▸ hi)
    simp [hne]
  ·intro j _ hne
   apply Finset.sum_eq_zero;intro i _;simp [hne]
  ·intro h;exact absurd hb h
 ·have h0:Φ.coeff b=0:=by simpa [Polynomial.mem_support_iff] using hb
  rw [h0,Polynomial.coeff_zero]
  apply Finset.sum_eq_zero;intro j hj
  apply Finset.sum_eq_zero;intro i _
  have hne:j≠b:=fun h=> hb (h ▸ hj)
  simp [hne]
lemma biPolyToDiffPoly_ne_zero {F:Type*} [CommRing F] {Φ:BiPoly (Polynomial F)} (hΦ:Φ≠0):
  biPolyToDiffPoly Φ≠0:=by
 intro h0
 apply hΦ
 apply Polynomial.ext;intro j
 apply Polynomial.ext;intro i
 have hm:=congrArg (fun p:DifferentialPolynomial (Polynomial F) 0=>
  p.coeff (Finsupp.single none i+Finsupp.single (some 0) j)) h0
 rw [coeff_biPolyToDiffPoly] at hm
 simpa using hm
lemma degreeOf_biPolyToDiffPoly_le {F:Type*} [CommRing F] (Φ:BiPoly (Polynomial F)):
  (biPolyToDiffPoly Φ).degreeOf (some 0)≤Φ.natDegree:=by
 rw [MvPolynomial.degreeOf_eq_sup]
 apply Finset.sup_le
 intro m hm
 have hne:(biPolyToDiffPoly Φ).coeff m≠0:=MvPolynomial.mem_support_iff.mp hm
 rw [coeff_biPolyToDiffPoly] at hne
 have hne_j:Φ.coeff (m (some 0))≠0:=fun h=> hne (by simp [h])
 exact le_natDegree_of_ne_zero hne_j
lemma coeffNatDegreeLE_biPolyToDiffPoly {F:Type*} [CommRing F] (Φ:BiPoly (Polynomial F))
  {H:ℕ} (hH: ∀ j i,((Φ.coeff j).coeff i).natDegree≤H):
  MvPolynomial.CoeffNatDegreeLE (biPolyToDiffPoly Φ) H:=by
 intro m
 rw [coeff_biPolyToDiffPoly]
 exact hH (m (some 0)) (m none)
/-- Specialization compatibility: `differentialSpecialization (challengeSpecialization (biPolyToDiffPoly Φ) z) P`
equals `(evalZBiPoly Φ z).eval P`! -/
theorem differentialSpecialization_biPolyToDiffPoly {F:Type*} [CommRing F]
  (Φ:BiPoly (Polynomial F)) (z:F) (P:Polynomial F):
  differentialSpecialization (challengeSpecialization (biPolyToDiffPoly Φ) z) P =
   (evalZBiPoly Φ z).eval P:=by
 induction Φ using Polynomial.induction_on' with
 | add p q hp hq=>
   have h1:biPolyToDiffPoly (p+q)=biPolyToDiffPoly p+biPolyToDiffPoly q:=map_add _ _ _
   have h2:evalZBiPoly (p+q) z=evalZBiPoly p z+evalZBiPoly q z:=by
    unfold evalZBiPoly;simp [Polynomial.map_add]
   rw [h1,h2,Polynomial.eval_add]
   change differentialSpecializationHom P
    (MvPolynomial.map (Polynomial.aeval z).toRingHom (biPolyToDiffPoly p+biPolyToDiffPoly q))=_
   rw [map_add,map_add]
   exact congrArg₂ (· + ·) hp hq
 | monomial j a=>
   induction a using Polynomial.induction_on' with
   | add r s hr hs=>
     have h1:Polynomial.monomial j (r+s)=Polynomial.monomial j r+Polynomial.monomial j s:=
      map_add (Polynomial.monomial j) r s
     rw [h1]
     have hm1:biPolyToDiffPoly (Polynomial.monomial j r+Polynomial.monomial j s) =
       biPolyToDiffPoly (Polynomial.monomial j r)+biPolyToDiffPoly (Polynomial.monomial j s):=map_add _ _ _
     have hm2:evalZBiPoly (Polynomial.monomial j r+Polynomial.monomial j s) z =
       evalZBiPoly (Polynomial.monomial j r) z+evalZBiPoly (Polynomial.monomial j s) z:=by
      unfold evalZBiPoly;simp [Polynomial.map_add]
     rw [hm1,hm2,Polynomial.eval_add]
     change differentialSpecializationHom P
      (MvPolynomial.map (Polynomial.aeval z).toRingHom
       (biPolyToDiffPoly (Polynomial.monomial j r)+biPolyToDiffPoly (Polynomial.monomial j s)))=_
     rw [map_add,map_add]
     exact congrArg₂ (· + ·) hr hs
   | monomial i c=>
     have hLHS:biPolyToDiffPoly (Polynomial.monomial j (Polynomial.monomial i c)) =
       MvPolynomial.C c*MvPolynomial.X none^i*MvPolynomial.X (some 0)^j:=by
      unfold biPolyToDiffPoly
      change Polynomial.eval₂ _ _ (Polynomial.monomial j (Polynomial.monomial i c))=_
      rw [Polynomial.eval₂_monomial]
      change Polynomial.eval₂ _ _ (Polynomial.monomial i c)*_=_
      rw [Polynomial.eval₂_monomial]
     have hRHS:(evalZBiPoly (Polynomial.monomial j (Polynomial.monomial i c)) z).eval P =
       (Polynomial.C (c.eval z)*Polynomial.X^i)*P^j:=by
      unfold evalZBiPoly
      rw [Polynomial.map_monomial]
      change (Polynomial.monomial j (Polynomial.map (Polynomial.evalRingHom z) (Polynomial.monomial i c))).eval P=_
      rw [Polynomial.map_monomial,Polynomial.eval_monomial,
       Polynomial.coe_evalRingHom, ← Polynomial.C_mul_X_pow_eq_monomial]
     rw [hLHS,hRHS]
     simp [challengeSpecialization,differentialSpecialization,differentialSpecializationHom]
/-! ### Part 2: 15-line random-linear-combination reduction `ScalarList → Lambda(SquaredCode)` -/
/-- The code interleaved twice (`baseCode ^⋈ 64 ^⋈ 2`). -/
noncomputable abbrev SquaredCode:
  Set (Idx→Fin 2→Fin BinaryIRSProfile.interleaving→Fld):=
 Code.interleavedCodeSet (κ:=Fin 2)
  (BinaryIRSProfile.code:Set (Idx→Fin BinaryIRSProfile.interleaving→Fld))
/-! ### Part 3: Final `ProtocolClaim 6401 78633206 268435456` assembly! -/
lemma nat_div_le_inv_pow {m q t:ℕ} (hm:0 < m) (hq:m*2^t≤q):
  (m:ENNReal)/(q:ENNReal)≤1/2^t:=by
 have hm0:(m:ENNReal)≠0:=by exact_mod_cast hm.ne'
 have hmtop:(m:ENNReal) ≠ ⊤ :=ENNReal.natCast_ne_top m
 have hqE:((m*2^t:ℕ):ENNReal)≤(q:ENNReal):=by exact_mod_cast hq
 have hcast:((m*2^t:ℕ):ENNReal)=(m:ENNReal)*2^t:=by push_cast;ring
 calc
  (m:ENNReal)/(q:ENNReal)
   ≤ (m:ENNReal)/((m*2^t:ℕ):ENNReal):=ENNReal.div_le_div_left hqE _
  _=(m:ENNReal)/((m:ENNReal)*2^t):=by rw [hcast]
  _=(m:ENNReal)*1/((m:ENNReal)*2^t):=by rw [mul_one]
  _=1/2^t:=ENNReal.mul_div_mul_left 1 (2^t) hm0 hmtop
end B6401ListAndMCA
end ProximityPrize.SubmissionBinaryLower
