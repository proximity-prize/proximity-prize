import ProximityPrize.SubmissionBinaryLower.H16TotalProfiles6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407H16Total

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402HardFactor B6407NativeLabelAssembly B6407Table4Common
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count same_counts)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

noncomputable def exceptionalCount {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  count f.k 2-(regular f).card

noncomputable def nativeExceptional (D : KerD45Data) : ℕ :=
  (Finset.univ.filter fun i : I => D.k i=2 ∧
    D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).card

theorem exceptional_eq_native {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) :
    exceptionalCount f=nativeExceptional d.D := by
  classical
  let B := Finset.univ.filter (fun i : I => f.k i=2)
  have eq := Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
  have s : B.filter (fun i => ¬exceptional f i)=regular f := by
    unfold B regular
    rw [Finset.filter_filter]
  have e : (B.filter (exceptional f)).card=nativeExceptional d.D := by
    unfold nativeExceptional
    apply congrArg Finset.card
    ext i
    simp only [B,Finset.mem_filter,Finset.mem_univ,true_and,d.orders,d.slopeFibre]
  rw [s,e] at eq
  change B.card-(regular f).card=nativeExceptional d.D
  omega

end ProximityPrize.SubmissionBinaryLower.B6407H16Total
