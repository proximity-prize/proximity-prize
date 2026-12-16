import ProximityPrize.SubmissionBinaryLower.RegularLocator
import ProximityPrize.SubmissionBinaryLower.RegularExceptions
import ProximityPrize.SubmissionBinaryLower.WitnessRootLoad
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedRegular

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem B6402FibreSlice
open B6402MissedFibres P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I]
local notation (priority := high) "X" => Polynomial.X

def ord (m k s : ℕ) : ℕ := 2*m+s*(2*k-1)

theorem zero_of_root_orders (x : I↪K) (Q : K[X]) (n : I→ℕ)
    (root : ∀ i,(X-C (x i))^(n i)∣Q) (load : Q.natDegree<∑ i,n i) : Q=0 := by
  have dv : (∏ i : I,(X-C (x i))^(n i))∣Q := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ ne
      apply IsCoprime.pow
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr (fun e => ne (x.injective e))))
    · exact fun i _ => root i
  by_contra q
  have d := natDegree_le_of_dvd dv q
  rw [natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at d
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one] at d
  omega

/-- Mixed regular-fibre capture with independently specified primary and
miss orders at every site. Spatial nodes are indexed in one ambient field.
Only the nominated seed value is used. -/
theorem mixed_capture {w W WF s J : ℕ}
    (hw : 1<w) (hs : 1≤s)
    (x : I↪K) (y : I→K[X]) (m k b rho : I→ℕ) (kpos : ∀ i,1≤k i)
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1)
    (Fne : F≠0) (lin : F.natDegree=1) (inv : contactDeriv F=0)
    (ordF : ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
    (z : K) (c : I→K[X])
    (shape : ∀ i,ordinateHom (x i) (y i) (F.coeff 1)=monomial (rho i) (c i))
    (retained : ∀ i,(c i).eval z≠0)
    (u : Global K w W s 0 0) (v : Aux K m k s 1 0 0 0)
    (qcap : (resultant F (source 0 0 u) 1 s).natDegree≤J+4*s)
    (prim : ∀ i,twOrdGE (localized (x i) (y i) (decode (width 0 0) u)-
      localized (x i) (y i) fc*multiplier (decode (localWidth 0 0) (v i))) (m i))
    (tests : ∀ i,∀ l<b i,∀ j,ord (m i) (k i) s≤2*l+j → j≤J+4*s →
      ((phi F (x i) (y i) u).coeff j).coeff (2*l)=0)
    (P : K[X]) (pd : P.natDegree≤w) (onF : evalContact (evalZContact F z) P=0)
    (load : W<∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i) :
    triEval (resultant F (source 0 0 u) 1 s) z P=0 := by
  let G := source 0 0 u
  have hw0 : 0<w := by omega
  obtain ⟨Gi,Gs,Gw,_⟩ := source_bounds hw0 u
  have Ftop : F.coeff 1≠0 := by rw [←lin,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr Fne
  have ordR (i : I) : OrdGE (resultant F G 1 s) (x i) (y i) (ord (m i) (k i) s) := by
    rw [heq]
    have o := ordGE_resultant_deg1_ge hw0 hs (x i) (y i) fc (decode (width 0 0) u)
      (decode (localWidth 0 0) (v i)) (heq ▸ Ftop) (ordF i) (prim i)
    simpa only [G,source,ord,show k i≠0 by have := kpos i; omega,if_false] using o
  have loc (i : I) : C ((X : (Polynomial K)[X])-C (C (x i)))^(2*b i)∣resultant F G 1 s := by
    apply B6402RegularLocator.locator_of_tests F G (x i) (y i) (b i) s J (ord (m i) (k i) s)
      lin.le Gs inv Gi _ qcap (ordR i) (tests i)
    rintro ⟨a,e⟩
    have zero : evalXAt (F.coeff 1) (x i)=0 := by simp [evalXAt,e]
    have mon : monomial (rho i) (c i)=0 := by
      rw [←shape i]
      change taylor (y i) (evalXAt (F.coeff 1) (x i))=0
      simp [zero]
    apply retained i
    have hc := congrArg (fun p : (Polynomial K)[X] => p.coeff (rho i)) mon
    simpa using congrArg (fun p : K[X] => p.eval z) hc
  let n (i : I) := if P.eval (x i)=(y i).eval z then 2*m i else 2*b i
  have pow (i : I) : (X-C (x i))^(n i)∣evalContact (evalZContact G z) P := by
    by_cases fit : P.eval (x i)=(y i).eval z
    · rw [show n i=2*m i by simp [n,fit]]
      exact B6402WitnessRootLoad.fitted (x i) (y i) z P fc (decode (width 0 0) u)
        (multiplier (decode (localWidth 0 0) (v i))) (m i) (prim i) (heq ▸ onF) fit
    · rw [show n i=2*b i by simp [n,fit]]
      exact B6402RegularWitness.miss_of_monomial F G (x i) (y i) z P s (b i) lin.le Gs onF
        (rho i) (c i) (shape i) (retained i) fit (loc i)
  have dG := natDegree_evalContact_le w W hw.le (evalZContact G z) P pd
    (B6402WitnessRootLoad.specialize_degree w W G Gw z)
  have gone := zero_of_root_orders x (evalContact (evalZContact G z) P) n pow (dG.trans_lt load)
  exact triEval_resultant_eq_zero F G 1 s lin.le Gs (by omega) z P onF gone

end ProximityPrize.SubmissionBinaryLower.B6407MixedRegular
