import ProximityPrize.SubmissionBinaryLower.BetaMarkedProfile6407
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceLowRepresentative6407

namespace ProximityPrize.SubmissionBinaryLower.B6407LowTangent
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor B6407LabelFibre
open scoped Classical
set_option autoImplicit false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

noncomputable def regularOnes {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter (fun i => f.k i=1 ∧ ¬exceptional f i)

theorem regular_one_count {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    (regularOnes f).card=B6407GateOrdinary.count f.k 1-(B6407BetaMarked.finiteOnes f).card := by
  classical
  let allOnes := Finset.univ.filter (fun i : I => f.k i=1)
  have h := Finset.card_filter_add_card_filter_not (s:=allOnes) (exceptional f)
  have e₀ : allOnes.filter (exceptional f)=B6407BetaMarked.finiteOnes f := by
    simp only [allOnes,B6407BetaMarked.finiteOnes,Bool.true_eq,ite_true,Finset.filter_filter]
  have e₁ : allOnes.filter (fun i => ¬exceptional f i)=regularOnes f := by
    simp only [allOnes,regularOnes,Finset.filter_filter]
  rw [e₀,e₁] at h
  change (B6407BetaMarked.finiteOnes f).card+(regularOnes f).card=B6407GateOrdinary.count f.k 1 at h
  omega

end ProximityPrize.SubmissionBinaryLower.B6407LowTangent
