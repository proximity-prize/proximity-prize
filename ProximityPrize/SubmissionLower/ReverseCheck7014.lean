import ProximityPrize.SubmissionLower.Fees7024
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-! Numerical verification for the weighted first step and the five later
rows. A reserve accounts for the possible single exceptional factor. -/

namespace Koala7014.ReverseCheck

open Koala7000.IsolatedJet22J (p7000)
open Koala7014.Bezout4Cap
open Koala7000.StaticDiff (T7000 b7000 Cstat csConst cpConst)
open Koala7000.MiddleBanks (BankRow WindowCert)
open Koala7000.Cascade26A (bankCap)
open Koala7014.CascadePair (eAxis coord5 extraGuards)
open Koala7024

def rowClass4 (r : BankRow) : Class4 := (cap4OfRow r.D r.w r.t r.u, r.A)

def movingRow (r : BankRow) (c : Cap4) : BankRow :=
  { r with D := c.1, t := c.2.1, u := c.2.2.1, w := c.2.2.2 }

def movingWindow (W : WindowCert) (a b : Cap4) : WindowCert :=
  { W with h0 := movingRow W.h0 a, h1 := movingRow W.h1 b }

def pricing (W : WindowCert) : Pricing :=
  ⟨b7000 + W.hi, (rowClass4 W.h0).1, W.h0.A, W.h0.g,
    (rowClass4 W.h1).1, W.h1.A, W.h1.g⟩

def base (W : WindowCert) := rowClass4 (W.ones 4)

def staticFee (k : ℕ) (f g : Cap4) : ℕ :=
  csConst k * ((J4 f).toNat + (J4 g).toNat) + cpConst k * (f.1 * f.1 + g.1 * g.1)

def basicFee (W : WindowCert) : ℕ :=
  let c := base W
  cpConst (b7000 + W.hi) * (c.1.1 * c.1.1) + 2 * c.2 + p7000 * c.1.1

/-- Largest admissible class below five coordinate upper bounds. -/
def trim (x : Class4) : Class4 :=
  let d := x.1.1
  let w := x.1.2.2.2
  let t := min (min x.1.2.1 d) w
  let u := min x.1.2.2.1 (min t (w/2))
  ((d,t,u,min w (t+u)),x.2)

lemma trim_ch (x : Class4) : Chamber4 (trim x).1 := by
  unfold Chamber4 trim; dsimp only; omega

lemma trim_le (x : Class4) : leClass4 (trim x) x := by
  unfold trim leClass4 leCap4; dsimp only; omega

lemma trim_upper {x y : Class4} (hx : Chamber4 x.1) (h : leClass4 x y) :
    leClass4 x (trim y) := by
  unfold Chamber4 at hx
  unfold leClass4 leCap4 at h ⊢
  unfold trim; dsimp only; omega

def divClass (x : Class4) (n : ℕ) : Class4 :=
  ((x.1.1/n,x.1.2.1/n,x.1.2.2.1/n,x.1.2.2.2/n),x.2/n)

def subClass (x y : Class4) : Class4 :=
  ((x.1.1-y.1.1,x.1.2.1-y.1.2.1,x.1.2.2.1-y.1.2.2.1,x.1.2.2.2-y.1.2.2.2),x.2-y.2)

def minClass (x y : Class4) : Class4 :=
  ((min x.1.1 y.1.1, min x.1.2.1 y.1.2.1, min x.1.2.2.1 y.1.2.2.1,
      min x.1.2.2.2 y.1.2.2.2), min x.2 y.2)

lemma coord_div (x : Class4) (n : ℕ) (i : Fin 5) :
    coord5 (divClass x n) i = coord5 x i / n := by fin_cases i <;> rfl

lemma coord_sub (x y : Class4) (i : Fin 5) :
    coord5 (subClass x y) i = coord5 x i - coord5 y i := by fin_cases i <;> rfl

lemma coord_min (x y : Class4) (i : Fin 5) :
    coord5 (minClass x y) i = min (coord5 x i) (coord5 y i) := by fin_cases i <;> rfl

inductive Reserve | plain | small | large

def Reserve.loss : Reserve → Class4
  | .plain => zeroClass4
  | .small => ((1,1,1,2),1)
  | .large => ((6,1,1,2),1)

def Reserve.upper : Reserve → Class4
  | .plain => zeroClass4
  | .small => ((5,2,1,2),398)
  | .large => ((7,2,1,2),398)

def Reserve.bank : Reserve → Class4
  | .plain => bankCap (350,118,54,4000000)
  | .small => bankCap (535,152,69,6500000)
  | .large => bankCap (509,178,79,6500000)

lemma Reserve.ch (e : Reserve) : Chamber4 e.upper.1 ∧ Chamber4 e.bank.1 := by
  cases e <;> unfold Chamber4 <;> decide

def Reserve.fee (e : Reserve) (R : Pricing) : ℕ :=
  match e with
  | .plain => 0
  | .small | .large =>
    Koala7024.fee (R.rates e.upper e.bank) e.upper +
    Koala7024.fee (R.rates e.upper e.upper) e.upper + 2 * (398 + 7 * p7000)

def firstCap (W : WindowCert) (e : Reserve) : Class4 :=
  trim (subClass (base W) (scaleClass4 5 e.loss))

/-- The smaller partner may come from a product containing the exceptional
prime, so it uses the full row-eight allowance before removing the reserve. -/
def partnerCap (W : WindowCert) : Class4 :=
  trim ((divClass (rowClass4 (W.ones 8)) 11).1, 398)

def later (j : ℕ) : Fin 10 := ⟨min (5+j) 9, by omega⟩

def remaining (W : WindowCert) (e : Reserve) : ℕ → Class4
  | 0 => trim (divClass (base W) 5)
  | j+1 =>
    let row := W.ones (later j)
    let available := subClass (divClass (rowClass4 row) (row.g+1)) e.loss
    trim (minClass (remaining W e j) available)

lemma remaining_ch (W : WindowCert) (e : Reserve) (j : ℕ) :
    Chamber4 (remaining W e j).1 := by
  cases j <;> rw [remaining] <;> exact trim_ch _

def laterRate (W : WindowCert) (e : Reserve) (j : ℕ) : Rate :=
  (pricing W).rates (remaining W e j) (rowClass4 (W.ones (later j)))

def terminalRate (W : WindowCert) (e : Reserve) : Rate :=
  let R := pricing W
  let x := remaining W e 5
  fun i => R.rates x Reserve.plain.bank i + R.rates x (partnerCap W) i

def diff (a b : Rate) : Rate := fun i => b i - a i

def prefixRate (W : WindowCert) (e : Reserve) : ℕ → Rate
  | 0 => fun i => 5 * (pricing W).early (firstCap W e) i
  | j+1 => fun i => max (prefixRate W e j i) (laterRate W e j i)

def increment (W : WindowCert) (e : Reserve) : ℕ → ℕ
  | 0 => 0
  | j+1 => increment W e j +
      fee (diff (prefixRate W e j) (laterRate W e j)) (remaining W e j)

def tailFee (W : WindowCert) (e : Reserve) : ℕ :=
  increment W e 5 + fee (diff (prefixRate W e 5) (terminalRate W e)) (remaining W e 5)

def cost (W : WindowCert) (e : Reserve) : ℕ :=
  basicFee W + fee ((pricing W).early (firstCap W e)) (firstCap W e) +
    tailFee W e + e.fee (pricing W)

def rowGood (r : BankRow) : Prop :=
  r.u ≤ r.t ∧ r.t ≤ r.D ∧ r.t ≤ r.w ∧ 2 * r.u ≤ r.w ∧ r.D < p7000

instance (r : BankRow) : Decidable (rowGood r) := by unfold rowGood; infer_instance

lemma ch_row {r : BankRow} (h : rowGood r) : Chamber4 (rowClass4 r).1 :=
  chamber4_cap4OfRow h.1 h.2.1 h.2.2.1 h.2.2.2.1

def slopeOK (x y : Class4) : Prop :=
  x.1.1 ≤ y.1.1 ∧ x.1.2.1 + 1 ≤ y.1.2.1 ∧ 1 ≤ y.1.2.2.1 ∧
    x.1.2.2.2 + 1 ≤ y.1.2.2.2 ∧ x.2 ≤ y.2

instance (x y : Class4) : Decidable (slopeOK x y) := by unfold slopeOK; infer_instance

def anchorsOK (W : WindowCert) : Prop :=
  let a := W.ones 8
  let b := W.ones 9
  let w := a.S * T7000 + W.hi * (a.D + a.w)
  a.g = 10 ∧ b.g = 1 ∧ b.A / 2 ≤ 398 ∧
    ((W.hi ≤ 2600 ∧ a.D / 11 ≤ 28 ∧ a.w / 11 ≤ 9 ∧ a.u / 11 ≤ 3 ∧ (w-1) / 11 ≤ 3930000) ∨
     (2601 ≤ W.lo ∧ a.D / 11 ≤ 32 ∧ a.w / 11 ≤ 10 ∧ a.u / 11 ≤ 4 ∧ (w-1) / 11 ≤ 4490000))

instance (W : WindowCert) : Decidable (anchorsOK W) := by unfold anchorsOK; infer_instance

def common (W : WindowCert) : Prop :=
  rowGood W.h0 ∧ rowGood W.h1 ∧ (∀ i, rowGood (W.ones i)) ∧
  (W.ones 4).g = 4 ∧ (base W).2 < p7000 ∧
  (W.ones 4).S * T7000 + W.hi * ((W.ones 4).D + (W.ones 4).w) < p7000 ∧
  slopeOK (trim (divClass (base W) 5)) (rowClass4 (W.ones 5)) ∧ anchorsOK W ∧
  (pricing W).guards Reserve.small.upper Reserve.small.bank = true ∧
  (pricing W).guards Reserve.small.upper Reserve.small.upper = true ∧
  (pricing W).guards Reserve.large.upper Reserve.large.bank = true ∧
  (pricing W).guards Reserve.large.upper Reserve.large.upper = true

instance (W : WindowCert) : Decidable (common W) := by unfold common; infer_instance

def checks (W : WindowCert) (e : Reserve) (limit : ℕ) : Prop :=
  let R := pricing W
  let Q := firstCap W e
  let x := remaining W e 5
  R.guards Q Q = true ∧ extraGuards R.k Q = true ∧
  (∀ j : Fin 5, R.guards (remaining W e j.val) (rowClass4 (W.ones (later j.val))) = true) ∧
  R.guards x Reserve.plain.bank = true ∧ R.guards x (partnerCap W) = true ∧ cost W e ≤ limit

instance (W : WindowCert) (e : Reserve) (limit : ℕ) : Decidable (checks W e limit) := by
  unfold checks; infer_instance

def allChecks (W : WindowCert) (limit : ℕ) : Prop :=
  checks W .plain limit ∧ checks W .small limit ∧ checks W .large limit

lemma allChecks.at_reserve {W : WindowCert} {limit : ℕ} (h : allChecks W limit) (e : Reserve) :
    checks W e limit := by
  cases e
  · exact h.1
  · exact h.2.1
  · exact h.2.2

end Koala7014.ReverseCheck
