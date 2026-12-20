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
open Koala7014.CascadePair (eAxis coord5 extraGuards extraGuardsAsym)
open Koala7024

def rowClass4 (r : BankRow) : Class4 := (cap4OfRow r.D r.w r.t r.u, r.A)

def pricing (W : WindowCert) : Pricing :=
  ⟨b7000 + W.hi, (rowClass4 W.h0).1, W.h0.A, W.h0.g,
    (rowClass4 W.h1).1, W.h1.A, W.h1.g, (W.ones 4).g⟩

def depth (W : WindowCert) : ℕ := (W.ones 4).g

def order (W : WindowCert) : ℕ := depth W + 1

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

inductive Reserve | plain | small | four | six | large | wide | custom (d t w : ℕ)
  deriving DecidableEq

def Reserve.loss : Reserve → Class4
  | .plain => zeroClass4
  | .small => ((1,1,1,2),1)
  | .four => ((4,1,1,2),1)
  | .six => ((6,1,1,2),1)
  | .large => ((7,1,1,2),1)
  | .wide => ((5,1,1,2),1)
  | .custom d t w => ((d,t,1,w),1)

def Reserve.upper : Reserve → Class4
  | .plain => zeroClass4
  | .small => ((5,2,1,2),398)
  | .four => ((4,2,1,2),398)
  | .six => ((6,2,1,2),398)
  | .large => ((7,2,1,2),398)
  | .wide => ((11,3,1,3),398)
  | .custom .. => zeroClass4

def Reserve.bank (e : Reserve) (W : WindowCert) : Class4 :=
  if W.hi ≤ 2600 then
    match e with
    | .plain => bankCap (323,109,54,4200000)
    | .small => bankCap (440,145,69,6500000)
    | .four => bankCap (535,163,74,8500000)
    | .six => bankCap (470,163,75,6500000)
    | .large => bankCap (545,189,90,9500000)
    | .wide => bankCap (355,122,55,6500000)
    | .custom .. => zeroClass4
  else
    match e with
    | .plain => bankCap (384,129,62,4200000)
    | .small => bankCap (571,177,83,6900000)
    | .four => bankCap (770,217,103,9300000)
    | .six => bankCap (633,213,99,8100000)
    | .large => bankCap (754,262,119,11800000)
    | .wide => bankCap (490,165,78,7100000)
    | .custom .. => zeroClass4

lemma Reserve.ch (e : Reserve) (W : WindowCert) :
    Chamber4 e.upper.1 ∧ Chamber4 (e.bank W).1 := by
  unfold Reserve.bank
  split <;> cases e <;> simp only [Reserve.upper,Chamber4,zeroClass4,zeroCap4] <;> decide

def Reserve.fee (e : Reserve) (W : WindowCert) (R : Pricing) : ℕ :=
  Koala7024.fee (R.rates e.upper (e.bank W)) e.upper +
  Koala7024.fee (R.rates e.upper e.upper) e.upper + 2 * (398 + 8 * p7000)

def Reserve.guards (e : Reserve) (W : WindowCert) (R : Pricing) : Prop :=
  R.guards e.upper (e.bank W) = true ∧ R.guards e.upper e.upper = true

instance (e : Reserve) (W : WindowCert) (R : Pricing) : Decidable (e.guards W R) := by
  unfold Reserve.guards; infer_instance

/-- A residual pass knows a prime in the later rows. The first row may
lack its full power, so it receives no initial credit for that prime. -/
def debit (W : WindowCert) (e : Reserve) : Class4 :=
  if W.residual then zeroClass4 else e.loss

def firstCap (W : WindowCert) (e : Reserve) : Class4 :=
  trim (subClass (base W) (scaleClass4 (order W) (debit W e)))

def partnerCap (W : WindowCert) : Class4 :=
  trim ((divClass (rowClass4 (W.ones 8)) ((W.ones 8).g+1)).1, 398)

def later (j : ℕ) : Fin 10 := ⟨min (5+j) 9, by omega⟩

def remaining (W : WindowCert) (e : Reserve) : ℕ → Class4
  | 0 => trim (subClass (trim (divClass (base W) (order W))) (debit W e))
  | j+1 =>
    let row := W.ones (later j)
    let available := subClass (divClass (rowClass4 row) (row.g+1)) (debit W e)
    trim (minClass (remaining W e j) available)

lemma remaining_ch (W : WindowCert) (e : Reserve) (j : ℕ) :
    Chamber4 (remaining W e j).1 := by
  cases j <;> rw [remaining] <;> exact trim_ch _

/-- The exceptional product can be stripped before taking the detecting derivative. -/
def laterCap (W : WindowCert) (e : Reserve) (j : ℕ) : Class4 :=
  let row := W.ones (later j)
  trim (subClass (rowClass4 row) (scaleClass4 (if W.residual then row.g else row.g+1) e.loss))

def laterRate (W : WindowCert) (e : Reserve) (j : ℕ) : Rate :=
  (pricing W).rates (remaining W e j) (laterCap W e j)

def terminalRate (W : WindowCert) (e : Reserve) : Rate :=
  let R := pricing W
  let x := remaining W e 5
  fun i => R.rates x (Reserve.plain.bank W) i + R.rates x (partnerCap W) i

def diff (a b : Rate) : Rate := fun i => b i - a i

def prefixRate (W : WindowCert) (e : Reserve) : ℕ → Rate
  | 0 => fun i => order W * (pricing W).early (firstCap W e) i
  | j+1 => fun i => max (prefixRate W e j i) (laterRate W e j i)

def increment (W : WindowCert) (e : Reserve) : ℕ → ℕ
  | 0 => 0
  | j+1 => increment W e j +
      fee (diff (prefixRate W e j) (laterRate W e j)) (remaining W e j)

def tailFee (W : WindowCert) (e : Reserve) : ℕ :=
  increment W e 5 + fee (diff (prefixRate W e 5) (terminalRate W e)) (remaining W e 5)

def cost (W : WindowCert) (e : Reserve) : ℕ :=
  basicFee W + fee ((pricing W).early (firstCap W e)) (firstCap W e) +
    tailFee W e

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
  b.A / (b.g+1) ≤ 398 ∧
    ((W.hi ≤ 2600 ∧ a.D / (a.g+1) ≤ 41 ∧ a.w / (a.g+1) ≤ 13 ∧
       a.u / (a.g+1) ≤ 6 ∧ (w-1) / (a.g+1) ≤ 6000000) ∨
     (2601 ≤ W.lo ∧ 2600 < W.hi ∧ a.D / (a.g+1) ≤ 46 ∧ a.w / (a.g+1) ≤ 14 ∧
       a.u / (a.g+1) ≤ 7 ∧ (w-1) / (a.g+1) ≤ 6560000))

instance (W : WindowCert) : Decidable (anchorsOK W) := by unfold anchorsOK; infer_instance

def common (W : WindowCert) : Prop :=
  rowGood W.h0 ∧ rowGood W.h1 ∧ (∀ i, rowGood (W.ones i)) ∧
  1 ≤ depth W ∧ (base W).2 < p7000 ∧ anchorsOK W

instance (W : WindowCert) : Decidable (common W) := by unfold common; infer_instance

def baseChecks (W : WindowCert) (e : Reserve) : Prop :=
  let R := pricing W
  let Q := firstCap W e
  R.guards Q Q = true ∧ extraGuards R.k Q = true

instance (W : WindowCert) (e : Reserve) : Decidable (baseChecks W e) := by
  unfold baseChecks; infer_instance

def checks (W : WindowCert) (e : Reserve) : Prop :=
  let R := pricing W
  let x := remaining W e 5
  baseChecks W e ∧
    (∀ j : Fin 5, R.guards (remaining W e j.val) (laterCap W e j.val) = true) ∧
    slopeOK (remaining W e 0) (laterCap W e 0) ∧
    R.guards x (Reserve.plain.bank W) = true ∧ R.guards x (partnerCap W) = true

instance (W : WindowCert) (e : Reserve) : Decidable (checks W e) := by
  unfold checks; infer_instance

def slopeX (x : Class4) : Class4 :=
  ((x.1.1, x.1.2.1, 1, max x.1.2.2.2 2), x.2)

def slopeY (x : Class4) : Class4 :=
  ((x.1.1, x.1.2.1+1, 1, x.1.2.2.2+1), x.2)

def slopeRate (W : WindowCert) (e : Reserve) : Rate :=
  let x := remaining W e 0
  (pricing W).rates (slopeX x) (slopeY x)

def slopeFee (W : WindowCert) (e : Reserve) : ℕ :=
  fee (diff (prefixRate W e 0) (slopeRate W e)) (remaining W e 0)

def slopeCost (W : WindowCert) (e : Reserve) : ℕ :=
  basicFee W + fee ((pricing W).early (firstCap W e)) (firstCap W e) + slopeFee W e

def slopeChecks (W : WindowCert) (e : Reserve) : Prop :=
  let x := remaining W e 0
  baseChecks W e ∧ x.1.2.2.1 = 0 ∧ Chamber4 (slopeX x).1 ∧ Chamber4 (slopeY x).1 ∧
    (pricing W).guards (slopeX x) (slopeY x) = true

instance (W : WindowCert) (e : Reserve) : Decidable (slopeChecks W e) := by
  unfold slopeChecks Chamber4; infer_instance

/-- Lift an admissible class with `u = 0` to one with `u = 1` while preserving
`Chamber4` and coordinate domination, so `pairGuardsBool` (`1 ≤ xbar.u`) passes. -/
def clampU (x : Class4) : Class4 :=
  if 1 ≤ x.1.2.2.1 then x
  else ((max x.1.1 2, max x.1.2.1 1, 1, max x.1.2.2.2 2), x.2)

lemma clampU_ch {x : Class4} (hx : Chamber4 x.1) : Chamber4 (clampU x).1 := by
  unfold clampU
  split_ifs with h
  · exact hx
  · unfold Chamber4 at hx ⊢
    dsimp only
    omega

lemma le_clampU (x : Class4) : leClass4 x (clampU x) := by
  unfold clampU
  split_ifs with h
  · exact leClass4_refl x
  · unfold leClass4 leCap4
    dsimp only
    omega

/-- Remaining heavy-factor cap tightened by the moving-factor budget `vm`. -/
def remAt (W : WindowCert) (e : Reserve) (vm : Class4) : ℕ → Class4
  | 0 => trim (minClass (remaining W e 0) (divClass vm (order W)))
  | j + 1 => trim (minClass (remAt W e vm j) (remaining W e (j + 1)))

lemma remAt_ch (W : WindowCert) (e : Reserve) (vm : Class4) (j : ℕ) :
    Chamber4 (remAt W e vm j).1 := by
  cases j <;> rw [remAt] <;> exact trim_ch _

def laterRateAt (W : WindowCert) (e : Reserve) (R : Pricing) (vm : Class4) (j : ℕ) : Rate :=
  R.rates (clampU (remAt W e vm j)) (laterCap W e j)

def terminalRateAt (W : WindowCert) (e : Reserve) (R : Pricing) (vm : Class4) : Rate :=
  let x := clampU (remAt W e vm 5)
  fun i => R.rates x (Reserve.plain.bank W) i + R.rates x (partnerCap W) i

def prefixRateAt (W : WindowCert) (e : Reserve) (R : Pricing) (r0 : Rate) (vm : Class4) : ℕ → Rate
  | 0 => fun i => order W * r0 i
  | j + 1 => fun i => max (prefixRateAt W e R r0 vm j i) (laterRateAt W e R vm j i)

def incrementAt (W : WindowCert) (e : Reserve) (R : Pricing) (r0 : Rate) (vm : Class4) : ℕ → ℕ
  | 0 => 0
  | j + 1 => incrementAt W e R r0 vm j +
      fee (diff (prefixRateAt W e R r0 vm j) (laterRateAt W e R vm j)) (remAt W e vm j)

def tailFeeAt (W : WindowCert) (e : Reserve) (R : Pricing) (r0 : Rate) (vm : Class4) : ℕ :=
  incrementAt W e R r0 vm 5 +
    fee (diff (prefixRateAt W e R r0 vm 5) (terminalRateAt W e R vm)) (remAt W e vm 5)

instance instDecidableChamber4 (s : Cap4) : Decidable (Chamber4 s) := by
  unfold Chamber4; infer_instance

instance instDecidableLeCap4 (x y : Cap4) : Decidable (leCap4 x y) := by
  unfold leCap4; infer_instance

instance instDecidableLeClass4 (x y : Class4) : Decidable (leClass4 x y) := by
  unfold leClass4 leCap4; infer_instance

def cellChecksBool (W : WindowCert) (e : Reserve) (R : Pricing) (Q vm : Class4) : Bool :=
  let P0 := rowClass4 (W.ones 0)
  let g0 := (W.ones 0).g
  decide (Chamber4 Q.1) && decide (leClass4 vm Q) &&
  R.guards Q Q && extraGuards R.k Q &&
  R.guards Q P0 && (decide (g0 = 0) || extraGuardsAsym R.k Q P0) &&
  R.guards (clampU (remAt W e vm 0)) (laterCap W e 0) &&
  R.guards (clampU (remAt W e vm 1)) (laterCap W e 1) &&
  R.guards (clampU (remAt W e vm 2)) (laterCap W e 2) &&
  R.guards (clampU (remAt W e vm 3)) (laterCap W e 3) &&
  R.guards (clampU (remAt W e vm 4)) (laterCap W e 4) &&
  decide (slopeOK (remaining W e 0) (laterCap W e 0)) &&
  R.guards (clampU (remAt W e vm 5)) (Reserve.plain.bank W) &&
  R.guards (clampU (remAt W e vm 5)) (partnerCap W)

def movCostAt (W : WindowCert) (e : Reserve) (R : Pricing) (Q vm : Class4) : ℕ :=
  let r0 := R.combRate Q (rowClass4 (W.ones 0)) (W.ones 0).g
  basicFee W + fee r0 vm + tailFeeAt W e R r0 vm

structure CellChecks (W : WindowCert) (e : Reserve) (R : Pricing) (Q vm : Class4) : Prop where
  qCh : Chamber4 Q.1
  vmLe : leClass4 vm Q
  gQQ : R.guards Q Q = true
  exQ : extraGuards R.k Q = true
  gQP0 : R.guards Q (rowClass4 (W.ones 0)) = true
  exP0 : 1 ≤ (W.ones 0).g → extraGuardsAsym R.k Q (rowClass4 (W.ones 0)) = true
  gLater : ∀ j : Fin 5, R.guards (clampU (remAt W e vm j.val)) (laterCap W e j.val) = true
  slope : slopeOK (remaining W e 0) (laterCap W e 0)
  gBank : R.guards (clampU (remAt W e vm 5)) (Reserve.plain.bank W) = true
  gPartner : R.guards (clampU (remAt W e vm 5)) (partnerCap W) = true

lemma cellChecks_of_bool {W : WindowCert} {e : Reserve} {R : Pricing} {Q vm : Class4}
    (h : cellChecksBool W e R Q vm = true) : CellChecks W e R Q vm := by
  unfold cellChecksBool at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hch, hle⟩, hQQ⟩, hexQ⟩, hQP0⟩, hexP0⟩, hg0⟩, hg1⟩, hg2⟩, hg3⟩, hg4⟩, hsl⟩, hbk⟩, hpt⟩
  refine ⟨hch, hle, hQQ, hexQ, hQP0, ?_, ?_, hsl, hbk, hpt⟩
  · intro hg
    rcases hexP0 with h0 | h1
    · omega
    · exact h1
  · intro j
    fin_cases j
    · exact hg0
    · exact hg1
    · exact hg2
    · exact hg3
    · exact hg4

end Koala7014.ReverseCheck
