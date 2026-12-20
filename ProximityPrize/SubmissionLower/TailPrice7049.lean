import ProximityPrize.SubmissionLower.TailSetup7049

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.MiddleBanks (WindowCert BankRow)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7000.Cascade26A
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024
open Koala7024.Contact
open scoped Classical BigOperators

noncomputable section


def topRate (s t : Rate) : Rate := fun i => max (s i) (t i)

def over (s t : Rate) (x : Class4) := fee (diff s t) x

def twice (R : Pricing) (x y z : Class4) : Rate :=
  fun i => R.rates x y i + R.rates x z i

def twiceOK (R : Pricing) (x y z : Class4) : Prop :=
  Chamber4 y.1 ∧ Chamber4 z.1 ∧ R.guards x y = true ∧ R.guards x z = true

def tighten (x y : Class4) : Class4 := trim (minClass x y)

def roomY (x : Class4) : Class4 :=
  ((max x.1.1 (x.1.2.1+1),x.1.2.1+1,1,x.1.2.2.2+1),x.2)

def narrowFee (R : Pricing) (s : Rate) (x : Class4) :=
  if x.1.2.1 = 0 then 0 else over s (R.rates (slopeX x) (roomY x)) x

def narrowOK (R : Pricing) (x : Class4) : Prop :=
  x.1.2.1 ≠ 0 → Chamber4 (slopeX x).1 ∧ Chamber4 (roomY x).1 ∧
    R.guards (slopeX x) (roomY x) = true

def endFee (R : Pricing) (b : Boundary) (s : Rate) (x : Class4) :=
  let r := twice R x b.small b.second
  let y := tighten x b.room
  over s r x + (if y.1.2.2.1 = 0 then 0 else over (topRate s r) (twice R y b.large b.second) y)

def endOK (R : Pricing) (b : Boundary) (x : Class4) : Prop :=
  let y := tighten x b.room
  slopeOK x b.small ∧ twiceOK R x b.small b.second ∧
    (y.1.2.2.1 ≠ 0 → twiceOK R y b.large b.second)

def tailFee (R : Pricing) (b : Boundary) : List Lot → Rate → Class4 → ℕ
  | [], s, x => if x.1.2.2.1 = 0 then narrowFee R s x else endFee R b s x
  | a :: xs, s, x =>
    if x.1.2.2.1 = 0 then narrowFee R s x
    else let r := R.rates x a.cap
         over s r x + tailFee R b xs (topRate s r) (nextBox x a)

def tailOK (R : Pricing) (b : Boundary) : List Lot → Class4 → Prop
  | [], x => if x.1.2.2.1 = 0 then narrowOK R x else endOK R b x
  | a :: xs, x =>
    if x.1.2.2.1 = 0 then narrowOK R x
    else Chamber4 a.cap.1 ∧ R.guards x a.cap = true ∧ tailOK R b xs (nextBox x a)

instance (R : Pricing) (x y z : Class4) : Decidable (twiceOK R x y z) := by
  unfold twiceOK Chamber4;infer_instance
instance (R : Pricing) (x : Class4) : Decidable (narrowOK R x) := by
  unfold narrowOK Chamber4;infer_instance
instance (R : Pricing) (b : Boundary) (x : Class4) : Decidable (endOK R b x) := by
  unfold endOK;dsimp only;infer_instance
instance (R : Pricing) (b : Boundary) (xs : List Lot) (x : Class4) :
    Decidable (tailOK R b xs x) := by
  induction xs generalizing x with
  | nil => rw [tailOK];infer_instance
  | cons a xs ih =>
    haveI := ih (nextBox x a)
    rw [tailOK];unfold Chamber4;infer_instance


end
end Koala7049
