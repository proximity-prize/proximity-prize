import ProximityPrize.SubmissionLower.ReverseCheck7014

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


deriving instance DecidableEq for BankRow

def coeffRow (r : BankRow) (m : ℕ) : BankRow := {r with g := m, A := 25000}

def replaceFirst (W : WindowCert) (r last : BankRow) (res : Bool) : WindowCert :=
  { W with ones := fun i => if i = 4 then r else W.ones i, h1 := last, residual := res }

def xPlan (W : WindowCert) : WindowCert := { W with h1 := W.skI, residual := false }

def yPlan (W : WindowCert) : WindowCert := replaceFirst W (coeffRow W.skI W.mI) W.skT true

def tPlan (W : WindowCert) : WindowCert := replaceFirst W (coeffRow W.skT W.mT) W.h0 false

def iPlan (W : WindowCert) : WindowCert := replaceFirst W (coeffRow W.skI W.mI) W.h0 false

def uPlan (W : WindowCert) : WindowCert := { W with h1 := W.skU, residual := false }

def uCap (W : WindowCert) : Class4 := rowClass4 (coeffRow W.skU W.mU)

def uPair (W : WindowCert) (e : Reserve) : ℕ :=
  fee ((pricing (iPlan W)).rates e.upper (uCap W)) e.upper

def staticPrice (W : WindowCert) : ℕ :=
  let f := (rowClass4 W.h0).1
  let k := b7000 + W.hi
  csConst k * (J4 f).toNat + cpConst k * (f.1 * f.1)

def middleCap : ℕ := 274174513604449124

def ordinaryTotal (W : WindowCert) : ℕ :=
  staticPrice W + cost (xPlan W) .plain + cost (yPlan W) .plain + slopeCost (tPlan W) .plain

def firstTotal (W : WindowCert) (e : Reserve) : ℕ :=
  staticPrice W + cost (xPlan W) e + e.fee W (pricing (xPlan W)) +
    cost (yPlan W) e + slopeCost (tPlan W) .plain

def secondTotal (W : WindowCert) (e : Reserve) : ℕ :=
  staticPrice W + cost (xPlan W) e + slopeCost (iPlan W) e + e.fee W (pricing (uPlan W)) + uPair W e

def ordinaryProof (W : WindowCert) : Prop :=
  W.ones 4 = W.ones 5 ∧ W.h0.A ≤ 25000 ∧ W.skU.u ≤ W.mU ∧
  common (xPlan W) ∧ common (yPlan W) ∧ common (tPlan W) ∧ common (iPlan W) ∧ common (uPlan W) ∧
  checks (xPlan W) .plain ∧ checks (yPlan W) .plain ∧ slopeChecks (tPlan W) .plain ∧
  ordinaryTotal W ≤ middleCap

instance (W : WindowCert) : Decidable (ordinaryProof W) := by unfold ordinaryProof; infer_instance

def exceptionalProof (W : WindowCert) (e : Reserve) : Prop :=
  checks (xPlan W) e ∧ checks (yPlan W) e ∧ slopeChecks (iPlan W) e ∧
  e.guards W (pricing (xPlan W)) ∧ e.guards W (pricing (uPlan W)) ∧
  (pricing (iPlan W)).guards e.upper (uCap W) = true ∧
  firstTotal W e ≤ middleCap ∧ secondTotal W e ≤ middleCap

instance (W : WindowCert) (e : Reserve) : Decidable (exceptionalProof W e) := by
  unfold exceptionalProof; infer_instance

structure Budget (W : WindowCert) : Prop where
  plain : ordinaryProof W
  other : ∀ e : Reserve, e ≠ .plain → exceptionalProof W e

end Koala7014.ReverseCheck
