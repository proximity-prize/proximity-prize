import ProximityPrize.SubmissionBinaryLower.BandGeometryRep6411
import ProximityPrize.SubmissionBinaryLower.NativePlaceOddClassify6407
import ProximityPrize.SubmissionBinaryLower.OrdinaryFamilyTickets6407
import ProximityPrize.SubmissionBinaryLower.GateOrdinarySmallLabels6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceSquareBranch6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data
open B6407NativeLabelAssembly B6407P0Profile B6407ScaledShearPullback B6407TerminalResultant
open B6401Params B6401FactorBound B6402HardFactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 1700000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]

theorem native_representative_beta_gates {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (native : NativeAt f z P Az)
    (low : GeometricRepresentative native) (geometry : B6407SmallGateOrdinary.Geometry f) :
    7*native.D.W_F+2097152+8<8*(native.D.n2+native.D.n3)+23*wY + min (8*native.D.n3) (native.D.W_F-5242874) ∧
      native.D.W_F+1-5*wY+2*(native.D.n0+native.D.n1)<433774 := by
  have cap (i : I) : f.k i≤3 := native.orders ▸ low.orderCap i
  have hs := B6407GateOrdinary.same_counts native cap
  constructor
  · rw [native.weight,hs.2.2.1,hs.2.2.2]
    exact geometry.fourth
  · rw [native.weight,hs.1,hs.2.1]
    have pl := geometry.plane
    norm_num [wY]
    omega

/-- The actual low representative supplies all geometry and fit-slack
inputs to the 27-fold reduced-leading bound. -/
theorem low_representative_odd_degree_bound {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (native : NativeAt f z P Az)
    (low : LowRepresentative native) (geometry : B6407SmallGateOrdinary.Geometry f)
    (S : KerD45Syzygy native.D) (p0 : S.P0=0) (bn : native.D.gj 1≠0) :
    let D := native.D
    let slack := min 20971
      (G_val D.W_F D.k D.Az-((D.Az.filter (fun i => D.k i=0)).card : ℤ)).toNat
    27*((denominator (D.gj 2)).natDegree : ℤ) ≤
      2*(9*(D.W_F : ℤ)-25*(wY : ℤ)+5-11*2097152+11*D.n0+10*D.n1-18*D.n3)+
        7*((D.W_F+1-5*wY : ℕ) : ℤ)+10*slack+20*D.n0-4*D.n1+
        16*(nativeFiniteOneSites D).card+16*(nativeExceptionalTwoSites D).card+20*D.n3 := by
  let D := native.D
  obtain ⟨highGate,planeGate⟩ := native_representative_beta_gates native low geometry
  let g := (G_val D.W_F D.k D.Az-((D.Az.filter (fun i => D.k i=0)).card : ℤ)).toNat
  have sx : D.W_F-wY+1-fitLoad D≤g := fit_slack_le_signed_gap D
  have gy : g≤20971 := by
    have hi := low.gapHi
    change G_val D.W_F D.k D.Az≤20971 at hi
    unfold g
    omega
  exact native_zero_P0_profile_odd_bound S p0 bn low.orderCap (fun i _ => native.primitiveFibre i)
    highGate planeGate _ (le_min (sx.trans gy) sx)



theorem native_representative_marker_sites {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (native : NativeAt f z P Az) :
    nativeFiniteOneSites native.D =
        Finset.univ.filter (fun i => f.k i=1 ∧ B6407LabelFibre.exceptional f i) ∧
      nativeExceptionalTwoSites native.D =
        Finset.univ.filter (fun i => f.k i=2 ∧ B6407LabelFibre.exceptional f i) := by
  constructor
  · ext i
    simp only [nativeFiniteOneSites,Finset.mem_filter,Finset.mem_univ,true_and,native.orders,native.slopeFibre]
  · rw [nativeExceptionalTwoSites_fibre]
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,native.orders,native.slopeFibre]


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
