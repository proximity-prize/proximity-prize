import ProximityPrize.SubmissionLower.PriceSchedule7029

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-! Three rectangular helpers with shared static content. -/

namespace Koala7014.ReverseCheck

open Koala7000.IsolatedJet22J (p7000)
open Koala7014.Bezout4Cap
open Koala7000.StaticDiff (T7000 b7000 Cstat csConst cpConst)
open Koala7000.MiddleBanks (BankRow WindowCert)
open Koala7000.Cascade26A (bankCap)
open Koala7014.CascadePair (eAxis coord5 extraGuards)
open Koala7024

open Koala7000.MiddleBanks (win19)

private theorem checked_plain : ordinaryProof win19 := by decide +kernel

private theorem checked_small : exceptionalProof win19 .small := by decide +kernel

private theorem checked_four : exceptionalProof win19 .four := by decide +kernel

private theorem checked_six : exceptionalProof win19 .six := by decide +kernel

private theorem checked_large : exceptionalProof win19 .large := by decide +kernel

private theorem checked_wide : exceptionalProof win19 .wide := by decide +kernel

theorem win19_budget : Budget win19 := by
  refine ⟨checked_plain,?_⟩
  intro e hne
  cases e with
  | plain => exact False.elim (hne rfl)
  | small => exact checked_small
  | four => exact checked_four
  | six => exact checked_six
  | large => exact checked_large
  | wide => exact checked_wide

end Koala7014.ReverseCheck
