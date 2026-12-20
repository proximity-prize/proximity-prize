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

def middleCap : ℕ := 273589188281376674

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

structure LongBudget (W : WindowCert) : Prop where
  plain : ordinaryProof W
  other : ∀ e : Reserve, e ≠ .plain → exceptionalProof W e


def directTotal (W : WindowCert) (e : Reserve) : ℕ :=
  staticPrice W + cost (xPlan W) e + slopeCost (iPlan W) .plain

def sharedProof (W : WindowCert) : Prop :=
  W.ones 4 = W.ones 5 ∧ W.h0.A ≤ 25000 ∧ W.skU.u ≤ W.mU ∧
  common (xPlan W) ∧ common (yPlan W) ∧ common (tPlan W) ∧ common (iPlan W) ∧ common (uPlan W)

instance (W : WindowCert) : Decidable (sharedProof W) := by unfold sharedProof; infer_instance

def directPlain (W : WindowCert) : Prop :=
  sharedProof W ∧ checks (xPlan W) .plain ∧ slopeChecks (iPlan W) .plain ∧
  directTotal W .plain ≤ middleCap

instance (W : WindowCert) : Decidable (directPlain W) := by unfold directPlain; infer_instance

def directExceptional (W : WindowCert) (e : Reserve) : Prop :=
  checks (xPlan W) e ∧ e.guards W (pricing (xPlan W)) ∧
  directTotal W e + e.fee W (pricing (xPlan W)) ≤ middleCap

instance (W : WindowCert) (e : Reserve) : Decidable (directExceptional W e) := by
  unfold directExceptional; infer_instance

structure ShortBudget (W : WindowCert) : Prop where
  plain : directPlain W
  other : ∀ e : Reserve, e ≠ .plain → directExceptional W e

def Budget (W : WindowCert) : Prop := LongBudget W ∨ ShortBudget W

lemma Budget.shared {W : WindowCert} (b : Budget W) : sharedProof W := by
  rcases b with hl | hs
  · obtain ⟨a,b,c,d,e,f,g,h,_⟩ := hl.plain
    exact ⟨a,b,c,d,e,f,g,h⟩
  · exact hs.plain.1

end Koala7014.ReverseCheck
