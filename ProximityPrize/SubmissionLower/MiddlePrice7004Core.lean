import ProximityPrize.SubmissionLower.IsolatedJetPrice7004
import ProximityPrize.SubmissionLower.StaticDiff7000
import ProximityPrize.SubmissionLower.MiddleBanks7000Core
import ProximityPrize.SubmissionLower.MasterBridge7000

/-! The 70.04 numerical ladder. Formulas follow RKursatV (a7ca19ee)
and jonashertner (ded4c501). The terminal regular and derivative caps
cover every window, including the final one-pole row at height 3290. -/
namespace Koala7000.MiddlePrice7004
open Koala7000.Bezout3Cap
open Koala7000.MiddleBanks (BankRow WindowCert win win0 win1 win2 win3 win4 win5)
open Koala7000.StaticDiff (T7000 b7000 Cstat csConst cpConst)
open Koala7000.IsolatedJet22J (p7000 jetCost7004)
open Koala7000.Closing (midBudget7000)
open scoped BigOperators
def eAxis : Fin 4 → Class3 :=
  ![((1, 0, 0), 0), ((0, 1, 0), 0), ((0, 0, 1), 0), ((0, 0, 0), 1)]

/-- Extract the 4 ordinary coordinates `(d, t, u, a)` of a `Class3`. -/
def coord4 (c : Class3) : Fin 4 → ℕ :=
  ![c.1.1, c.1.2.1, c.1.2.2, c.2]
def pairL0 (p q C0 : Cap3) : Cap3 :=
  (p.1 + q.1 + C0.1 - 3, p.2.1 + q.2.1 + C0.2.1 - 2, p.2.2 + q.2.2 + C0.2.2 - 1)

/-- Envelope class `D = max(r_0 * a_1, A_1)` in ordinary coordinates. -/
def pairDcl (C0 : Cap3) (B0 g0 : ℕ) (C1 : Cap3) (B1 : ℕ) : Class3 :=
  let r0 := g0 + 1
  (maxCap3 (scaleCap3 r0 C0) C1, max (r0 * (B0 + (B0 - 1) * p7000)) (B1 * (p7000 + 1)))

/-- Clipped residual envelope `N = env3(K * L_0 - 10000 * D_jet)`. -/
def pairN (k : ℕ) (p q C0 : Cap3) (B0 g0 : ℕ) (C1 : Cap3) (B1 : ℕ) : Cap3 :=
  let L0 := pairL0 p q C0
  let K := jetCost7004 k L0.1
  let Djet := (pairDcl C0 B0 g0 C1 B1).1
  env3 ((K : ℤ) * L0.1 - 10000 * Djet.1)
    ((K : ℤ) * L0.2.1 - 10000 * Djet.2.1)
    ((K : ℤ) * L0.2.2 - 10000 * Djet.2.2)

/-- Numerator of `r_1 * A_1^hat`: `(C_1, B_1 + floor(B_1 / r_1) * r_1 * p7000)`. -/
def pairA1hat (C1 : Cap3) (B1 g1 : ℕ) : Class3 :=
  let r1 := g1 + 1
  (C1, B1 + (B1 / r1) * r1 * p7000)

/-- Exact computable guard predicate for a `(26.C)` pair step. -/
def pairGuardsBool (k : ℕ) (xbar y : Class3) (C0 : Cap3) (B0 g0 : ℕ) (C1 : Cap3) (B1 g1 : ℕ) : Bool :=
  let L0 := pairL0 xbar.1 y.1 C0
  let R0 : Class3 := (C0, B0)
  let R1 : Class3 := (C1, B1)
  decide (1 ≤ g0) &&
  decide (1 ≤ g1) &&
  decide (1 ≤ B0) &&
  decide (B0 < p7000) &&
  decide (1 ≤ B1) &&
  decide (B1 < p7000) &&
  decide (1 ≤ xbar.1.2.2) &&
  decide (xbar.1.1 < p7000) &&
  decide (1 ≤ y.1.2.2) &&
  decide (1 ≤ y.2) &&
  decide (1 ≤ L0.2.2) &&
  decide (L0.2.2 ≤ L0.2.1) &&
  decide (L0.2.1 ≤ L0.1) &&
  decide (xbar.1.1 + y.1.1 + C0.1 ≤ L0.1 + 3) &&
  decide (xbar.1.2.1 + y.1.2.1 + C0.2.1 ≤ L0.2.1 + 2) &&
  decide (xbar.1.2.2 + y.1.2.2 + C0.2.2 ≤ L0.2.2 + 1) &&
  decide (8 * k * L0.1 < p7000) &&
  decide (M3 xbar.1 y.1 J0Class.1 < (p7000 : ℤ)) &&
  decide (I3 xbar y Y0Class J0Class < (p7000 : ℤ)) &&
  decide (M3 xbar.1 y.1 C0 < (p7000 : ℤ)) &&
  decide (I3 xbar y R0 Y0Class < (p7000 : ℤ)) &&
  decide (I3 xbar y R1 Y0Class < (p7000 : ℤ))

/-- Pure-`Nat` ceiling-safe ordinary-basis rates `(r_d, r_t, r_u, r_a)` for `(26.C)`. -/
def pairRatesNat (k : ℕ) (xbar y : Class3) (C0 : Cap3) (B0 g0 : ℕ) (C1 : Cap3) (B1 g1 : ℕ) : Fin 4 → ℕ :=
  let r0 := g0 + 1
  let r1 := g1 + 1
  let L0 := pairL0 xbar.1 y.1 C0
  let K := jetCost7004 k L0.1
  let A0 : Class3 := (C0, B0 * (p7000 + 1))
  let R0 : Class3 := (C0, B0)
  let R1 : Class3 := (C1, B1)
  let Dcl := pairDcl C0 B0 g0 C1 B1
  let N := pairN k xbar.1 y.1 C0 B0 g0 C1 B1
  let A1hat := pairA1hat C1 B1 g1
  let b0n := max g0 (2 * B0 - 2)
  let b1n := max g1 (2 * B1 - 2)
  let den := r0 * r1 * g0 * g1 * 10000
  fun i =>
    let z := eAxis i
    let off := (I3 z y J0Class J0Class + I3 z y J0Class Y0Class +
      (p7000 : ℤ) * I3 z y J0Class UClass + (Cstat k : ℤ) * I3 z y UClass (xbar.1, 0) +
      I3 z y A0 J0Class + I3 z y A0 UClass).toNat
    let num := (I3 z y A0 Dcl).toNat * (r1 * g0 * g1 * 10000) +
      (I3 z y A1hat (N, 0)).toNat * (r0 * g0 * g1) +
      ((b0n * g1 * (I3 z y R0 (L0, 0)).toNat + b1n * g0 * (I3 z y R1 (L0, 0)).toNat) * K) * (r0 * r1)
    off + (num + den - 1) / den
def ladderCurAux (ones : Fin 9 → BankRow) : ℕ → Class3
  | 0 => (((ones 0).D, (ones 0).t, (ones 0).u), (ones 0).A)
  | j + 1 =>
    let prev := ladderCurAux ones j
    if hj : j + 1 < 9 then
      let r := ones ⟨j + 1, hj⟩
      let d := r.g + 1
      ((min prev.1.1 (r.D / d), min prev.1.2.1 (r.t / d), min prev.1.2.2 (r.u / d)), min prev.2 (r.A / d))
    else prev

/-- Stage caps sequence `cur : Fin 9 → Class3` along the 9 one-pole rows `ones 0..8`. -/
def ladderCur (ones : Fin 9 → BankRow) (j : Fin 9) : Class3 := ladderCurAux ones j.1
def regularCap : Class3 := ((276, 82, 34), 8000000)
def exceptionCap : Class3 := ((25, 8, 3), 3220)

/-- Raw per-stage ordinary-basis rates `rawRate : Fin 10 → Fin 4 → ℕ`. -/
def ladderRawRate (k : ℕ) (ones : Fin 9 → BankRow) (C0 : Cap3) (B0 g0 : ℕ)
    (C1 : Cap3) (B1 g1 : ℕ) : Fin 10 → Fin 4 → ℕ
  | ⟨0, _⟩ => fun i =>
    let p0 : Cap3 := ((ones 0).D, (ones 0).t, (ones 0).u)
    (csConst k) * (M3 (eAxis i).1 p0 p0).toNat
  | ⟨j + 1, hj⟩ =>
    if hlt : j + 1 < 9 then
      let prev := ladderCur ones ⟨j, by omega⟩
      let r := ones ⟨j + 1, hlt⟩
      pairRatesNat k prev ((r.D, r.t, r.u), r.A) C0 B0 g0 C1 B1 g1
    else
      let c8 := ladderCur ones ⟨8, by decide⟩
      fun i => pairRatesNat k c8 regularCap C0 B0 g0 C1 B1 g1 i +
        pairRatesNat k c8 exceptionCap C0 B0 g0 C1 B1 g1 i

/-- Structural recursion helper for `ladderPrefixMax`. -/
def ladderPrefixMaxAux (k : ℕ) (ones : Fin 9 → BankRow) (C0 : Cap3) (B0 g0 : ℕ)
    (C1 : Cap3) (B1 g1 : ℕ) : ℕ → Fin 4 → ℕ
  | 0 => fun i =>
    max (ladderRawRate k ones C0 B0 g0 C1 B1 g1 ⟨0, by decide⟩ i)
        (ladderRawRate k ones C0 B0 g0 C1 B1 g1 ⟨1, by decide⟩ i)
  | j + 1 => fun i =>
    let prev := ladderPrefixMaxAux k ones C0 B0 g0 C1 B1 g1 j i
    if hj : j + 2 < 10 then
      max prev (ladderRawRate k ones C0 B0 g0 C1 B1 g1 ⟨j + 2, hj⟩ i)
    else prev

/-- Prefix-max rate `M_k` across stages `0..9` (`Fin 9` indexed after merging stages 0 and 1 into `M 0`!). -/
def ladderPrefixMax (k : ℕ) (ones : Fin 9 → BankRow) (C0 : Cap3) (B0 g0 : ℕ)
    (C1 : Cap3) (B1 g1 : ℕ) (j : Fin 9) : Fin 4 → ℕ :=
  ladderPrefixMaxAux k ones C0 B0 g0 C1 B1 g1 j.1
def ladderFixedNat (k : ℕ) (ones : Fin 9 → BankRow) (C0_stat C1_stat : Cap3) (selfCascade : Bool) : ℕ :=
  let p0 : Cap3 := ((ones 0).D, (ones 0).t, (ones 0).u)
  let a0 : ℕ := (ones 0).A
  let cs := csConst k
  let cp := cpConst k
  if selfCascade then
    cs * (J3 C1_stat).toNat + cp * (p0.1 * p0.1 + C1_stat.1 * C1_stat.1) + 2 * a0 + p7000 * p0.1
  else
    cs * ((J3 C0_stat).toNat + (J3 C1_stat).toNat) +
      cp * (p0.1 * p0.1 + C0_stat.1 * C0_stat.1 + C1_stat.1 * C1_stat.1) + 2 * a0 + p7000 * p0.1

/-- Total pure-`Nat` ladder upper bound (`Fixed + Abel sum over 4 coordinates`). -/
def ladderBoundNat (k : ℕ) (ones : Fin 9 → BankRow) (C0 C1 C0_stat C1_stat : Cap3)
    (B0 g0 B1 g1 : ℕ) (selfCascade : Bool) : ℕ :=
  let cur := ladderCur ones
  let M := ladderPrefixMax k ones C0 B0 g0 C1 B1 g1
  let abelCoord (i : Fin 4) : ℕ :=
    (∑ j : Fin 8, M ⟨j.1, by omega⟩ i *
      (coord4 (cur ⟨j.1, by omega⟩) i - coord4 (cur ⟨j.1 + 1, by omega⟩) i)) +
    M ⟨8, by decide⟩ i * coord4 (cur ⟨8, by decide⟩) i
  ladderFixedNat k ones C0_stat C1_stat selfCascade +
    (abelCoord 0 + abelCoord 1 + abelCoord 2 + abelCoord 3)

/-- Exact computable guard check for the entire 10-stage ladder (stages 1..9 + `Anchor25Q` ceiling + row g-checks). -/
def ladderGuardsBool (hi : ℕ) (ones : Fin 9 → BankRow) (C0 C1 C0_stat C1_stat : Cap3)
    (B0 g0 B1 g1 : ℕ) : Bool :=
  let k := b7000 + hi
  let cur := ladderCur ones
  let r8 := ones ⟨8, by decide⟩
  let W8 := r8.S * T7000 + hi * (r8.D + r8.w)
  decide (C0.2.2 ≤ C0.2.1 ∧ C0.2.1 ≤ C0.1 ∧ C0.1 < p7000) &&
  decide (C1.2.2 ≤ C1.2.1 ∧ C1.2.1 ≤ C1.1 ∧ C1.1 < p7000) &&
  decide (C0_stat.2.2 ≤ C0_stat.2.1 ∧ C0_stat.2.1 ≤ C0_stat.1 ∧ C0_stat.1 < p7000) &&
  decide (C1_stat.2.2 ≤ C1_stat.2.1 ∧ C1_stat.2.1 ≤ C1_stat.1 ∧ C1_stat.1 < p7000) &&
  decide (∀ j : Fin 9, (ones j).g = j.1 ∧ (ones j).u ≤ (ones j).t ∧ (ones j).t ≤ (ones j).D ∧ (ones j).D < p7000) &&
  decide ((ones 0).A < p7000) &&
  decide (r8.D / 9 ≤ 25 ∧ r8.w / 9 ≤ 8 ∧ r8.u / 9 ≤ 3 ∧ r8.A / 9 ≤ 3220 ∧ (W8 - 1) / 9 ≤ 3480227) &&
  decide (r8.t / 9 ≤ 78 + r8.w / 9) &&
  pairGuardsBool k (cur ⟨0, by decide⟩) (((ones 1).D, (ones 1).t, (ones 1).u), (ones 1).A) C0 B0 g0 C1 B1 g1 &&
  pairGuardsBool k (cur ⟨1, by decide⟩) (((ones 2).D, (ones 2).t, (ones 2).u), (ones 2).A) C0 B0 g0 C1 B1 g1 &&
  pairGuardsBool k (cur ⟨2, by decide⟩) (((ones 3).D, (ones 3).t, (ones 3).u), (ones 3).A) C0 B0 g0 C1 B1 g1 &&
  pairGuardsBool k (cur ⟨3, by decide⟩) (((ones 4).D, (ones 4).t, (ones 4).u), (ones 4).A) C0 B0 g0 C1 B1 g1 &&
  pairGuardsBool k (cur ⟨4, by decide⟩) (((ones 5).D, (ones 5).t, (ones 5).u), (ones 5).A) C0 B0 g0 C1 B1 g1 &&
  pairGuardsBool k (cur ⟨5, by decide⟩) (((ones 6).D, (ones 6).t, (ones 6).u), (ones 6).A) C0 B0 g0 C1 B1 g1 &&
  pairGuardsBool k (cur ⟨6, by decide⟩) (((ones 7).D, (ones 7).t, (ones 7).u), (ones 7).A) C0 B0 g0 C1 B1 g1 &&
  pairGuardsBool k (cur ⟨7, by decide⟩) (((ones 8).D, (ones 8).t, (ones 8).u), (ones 8).A) C0 B0 g0 C1 B1 g1 &&
  (pairGuardsBool k (cur ⟨8, by decide⟩) regularCap C0 B0 g0 C1 B1 g1 &&
   pairGuardsBool k (cur ⟨8, by decide⟩) exceptionCap C0 B0 g0 C1 B1 g1)
def boxCertOK (W : WindowCert) (C0 C1 C0_stat C1_stat : Cap3)
    (B0 g0 B1 g1 : ℕ) (selfCascade : Bool) : Bool :=
  decide (W.h0.S * T7000 + 2 * W.hi * (W.h0.D + W.h0.w) ≤ p7000) &&
  decide (W.h1.S * T7000 + 2 * W.hi * (W.h1.D + W.h1.w) ≤ p7000) &&
  ladderGuardsBool W.hi W.ones C0 C1 C0_stat C1_stat B0 g0 B1 g1 &&
  decide (ladderBoundNat (b7000 + W.hi) W.ones C0 C1 C0_stat C1_stat B0 g0 B1 g1 selfCascade ≤ midBudget7000)


/-- Static and moving caps for the second donor, with both admissible applications of
the ladder. The first child uses the two different donors. The second reuses the
second donor and accounts for its static contribution only once. -/
def CoverAt (W : WindowCert) (S H : Cap3) : Prop :=
  ∃ s m : Cap3, leCap3 S s ∧ leCap3 H m ∧
    (boxCertOK W (W.h0.D, W.h0.t, W.h0.u) m (W.h0.D, W.h0.t, W.h0.u) s
       W.h0.A W.h0.g W.h1.A W.h1.g false = true ∨
     boxCertOK W m m s s W.h1.A W.h1.g W.h1.A W.h1.g true = true)

def PriceChecks : Prop := ∀ (i : Fin 6) (S H : Cap3), Chamber3 S → Chamber3 H →
    leCap3 (addCap3 S H) ((win i).h1.D, (win i).h1.t, (win i).h1.u) → CoverAt (win i) S H


end Koala7000.MiddlePrice7004
