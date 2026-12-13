import ProximityPrize.SubmissionBinaryLower.NativeCases6430
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6407Table4Common B6407ExteriorNative B6407ScaledShearPullback
open B6407NativePlace B6407TerminalResultant
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

private theorem pure_resultant {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]}
    (data : NativePureSquareData s p q r) :
    10*spatialDegree data.rootK-2*((D.gj 2).natDegree:ℤ)≤8*((D.W_F:ℤ)-5242874)-2097176 := by
  have nz (P : K[X]) (pn : P≠0) : planeMap P≠0 :=
    fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
  have mn : Ndom≠0 := fun z => by have h := locator_degree; rw [z,natDegree_zero] at h; omega
  have a := nz _ D.g2_ne_zero
  have rr := nz _ D.ResY_ne_zero
  have lam := nz _ (C_ne_zero.mpr locator_structure.2.1)
  have e := congrArg spatialDegree data.resultant_eq
  rw [spatialDegree_mul (mul_ne_zero rr a) lam,spatialDegree_mul rr a,
    spatialDegree_mul (pow_ne_zero 11 (nz _ mn)) (pow_ne_zero 10 data.rootK_ne),
    spatialDegree_pow (nz _ mn),spatialDegree_pow data.rootK_ne,
    spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
    spatialDegree_algebraMap,natDegree_C,locator_degree] at e
  have lo := D.hWF_lo
  have hi := D.natDegree_ResY_le_col1
  change 5242875≤D.W_F+1 at lo
  change D.ResY.natDegree≤8*D.W_F-20971500+4+(D.gj 2).natDegree at hi
  clear * - e hi lo; omega

private theorem pure_arithmetic (k a t n m v z : ℤ) (hn : 0 ≤ n) (hm : 0 ≤ m) (hv : 0 ≤ v)
    (resultant : 10*k-2*a ≤ 8*t-2097176) (lower : -n ≤ k)
    (finite : 3*a ≤ 10*k+9*(n+m)+4*n-27*v) (den : z ≤ a) :
    261568000 < 1000*t+2208*n+1103*m-1077*v-112*z := by
  linarith

theorem pure_pricing6430 : PureSquarePricing := by
  intro u₀ u₁ q hq f window geom gate plane S P Az native gap z hz d low s p0 bn flat den red stable
  apply payment_of_square_beta6430 hq window plane native gap d low den red stable
  obtain ⟨p,Q,r,data,qn,_,p2,q2,r2,_,finite⟩ :=
    low_representative_pure_square_rows d low geom s p0 bn flat
  have lower := data.root_degree_lower6430 bn qn p2 q2 r2 low.orderCap d.primitiveFibre
  have zle : (denominator (d.D.gj 2)).natDegree ≤ (d.D.gj 2).natDegree := by
    obtain ⟨g,gn,_,fact⟩ := B6407ExteriorHasse.denominator_factor (d.D.gj 2) d.D.g2_ne_zero
    have hdn : denominator (d.D.gj 2) ≠ 0 := fun h => d.D.g2_ne_zero (by simpa [h] using fact.symm)
    have hd := congrArg Polynomial.natDegree fact
    rw [Polynomial.natDegree_mul gn hdn] at hd
    omega
  rw [Nat.cast_add] at finite
  unfold Square6430.BetaObjective
  exact pure_arithmetic _ _ _ _ _ _ _ (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (pure_resultant data) lower finite (by exact_mod_cast zle)

theorem native_pricing6430 : JetStabilizedPricing := native_cases6430 pure_pricing6430

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
