import ProximityPrize.SubmissionBinaryLower.FourthAb47
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionInfinity6434
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6407TerminalResultant (planeMap planeValue)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6407Table4Common
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val)
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407LowTangent
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- The remaining pricing statement after the representative is selected from
seeds with stable native reduced denominator degree. -/
def Tame47 (D:KerD45Data):Prop:=
  1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
    1109437*(D.n3:ℤ)-74473*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+
      29000*(B6407H16Total.nativeExceptional D:ℤ) < 280550000000

def GTame47 {D:KerD45Data} (s:KerD45Syzygy D):Prop:=B6407NativePlace.GInput47 s∧Tame47 D

open B6407NativePlace in
def Labels47 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (P:K→ K[X]) (Az:K→ Finset I)
    (test: ∀ {D:KerD45Data},KerD45Syzygy D→Prop) (z:K):Prop:=
  ∃ d:NativeAt f z (P z) (Az z), ∃ s:KerD45Syzygy d.D,test s

open B6407NativePlace in
def Separate49:Prop:=
  ∀ {u₀ u₁:I→ K} {q:ℕ},q=1∨q=2 → ∀ f:Model u₀ u₁ q,ResidualWindow f →
    ∀ (P:K→ K[X]) (Az:K→ Finset I) (V:Finset K),1000≤ V.card →
      (∀ z∈V,Labels47 f P Az (@GTame47) z) → ∀ z, ¬ Labels47 f P Az (@AbInput47) z

open B6407NativePlace in
def ScalarLaw51:Prop:=
  ∀ {u:I→ K} (f:Model u (fun _=>0) 1) (U:Finset K) (P:K→ K[X]) (Az:K→ Finset I),
    5242874≤f.WF → (∀z y,evalZContact f.F z=evalZContact f.F y) → 21000000000<U.card →
    (∀z∈U,∃d:NativeAt f z (P z) (Az z), ∃s:KerD45Syzygy d.D,
      (∀i,d.D.k i≤3) ∧ (GTame47 s ∨ AbInput47 s)) →
    (U.image P).card<1650000000000000

open B6407NativePlace in
def Close47:Prop:=Separate49 ∧ ScalarLaw51 ∧
  ∀ {u₀ u₁:I→ K} {q:ℕ},q=1∨q=2 → ∀ f:Model u₀ u₁ q,ResidualWindow f →
    ∀ (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I),
      (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
      (∀ z∈S,G_val f.WF f.k (Az z)<64601) →
    (∃nn:ℕ,∀ z∈S,∀ d:NativeAt f z (P z) (Az z),(denominator (d.D.gj 2)).natDegree=nn) →
    (∀z∈S,BadOn6407 u₀ u₁ (Az z)) →
    ∀ W:Finset K,W ⊆ S→10000000000000000≤ W.card →
    ∀ cap:ℕ,(((∀ z∈W,Labels47 f P Az (@GTame47) z)∧cap=5080000000000000000) ∨
      ((∀ z∈W,Labels47 f P Az (@AbInput47) z)∧cap=5080000000000000000)) →
    FamilyPayment u₀ u₁ q W P Az (cap*q)

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
