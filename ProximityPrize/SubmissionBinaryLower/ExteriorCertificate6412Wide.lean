import ProximityPrize.SubmissionBinaryLower.ExteriorNativeRank6412Wide
import ProximityPrize.SubmissionBinaryLower.ExteriorNativeFactor6412Wide
import ProximityPrize.SubmissionBinaryLower.ExteriorPrice6412Wide
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalSupport
open B6407MixedGradedShear B6407NativeLabelAssembly
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407HybridP64 (linePow eval_linePow)
open B6407LabelFibre (exceptional)
open B6407MixedTotal (regular three)
open B6401FactorBound (G_val)
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

open B6407NativePlace
theorem concrete_exterior_certificate6412Wide {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (window : ResidualWindow f) {z : K} {P : K[X]} {Az : Finset I}
    (native : NativeAt f z P Az) (cap : ∀ i,f.k i≤3)
    (mid : (f.F.coeff 1).coeff 2=0) (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (rho : K[X]) (pn : rho≠0) (away : ∀ i : I,rho.eval (BinaryIRSProfile.domain i)≠0)
    (jetFactor : NativeExteriorFactor641112Wide plan6412Wide f d rho)
    (x : Fin 21 → ℚ) (s2e : ℚ)
    (rows : let a:=nativeProfileWide native d.natDegree
            ExteriorShapes6412Wide.NativeRows x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1
              ((a.wf-5242874:ℤ):ℚ) s2e rho.natDegree) :
    let p:=plan6412Wide
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K),Q≠0 ∧ Q.natDegree≤p.J+4*p.s ∧
      E.card≤2097152*(mixed q f.F) ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤q*p.seed+p.s*(mixed q f.F)) ∧
      weightedSupportDegree Q wY+2*p.b*(regular f).card≤ spatialCap12Wide p f+p.s*(f.WF-(wY-1)) ∧
      (∀ i,resultantOrder (primary p f i) (f.k i) p.s≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*p.b else 0)) ∧
      ∀ z∉E,∀ (P : K[X]) (fits : Finset I),P.natDegree≤wY → evalContact (evalZContact f.F z) P=0 →
        (∀ i,i∈fits ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        IsCoprime rho (((evalZContact f.F z).coeff 1).eval P) →
        spatialCap12Wide p f<(∑ i,if i∈fits then 2*primary p f i else 2*missed p f i) →
        BCHKSSubstitutionVanish.triEval Q z P=0 := by
  let a:=nativeProfileWide native d.natDegree
  have pass:=nativeRows_pass6412Wide false a rho.natDegree x s2e rows
  have rank:=surplus_of_exterior_rows6412Wide false hq f window native cap d red rho pass
  have seed : mixed q f.F≤q*plan6412Wide.seed :=
    window.height.le.trans (by simpa only [Nat.mul_comm 40 q] using Nat.mul_le_mul_left q (by decide : 40≤plan6412Wide.seed))
  have wf : wY-1≤f.WF := (by decide : wY-1≤5242874).trans window.lower
  exact model_exterior_capture_r0641112Wide plan6412Wide rfl f mid d red (by decide) seed (by decide) wf rho pn away jetFactor rank
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
