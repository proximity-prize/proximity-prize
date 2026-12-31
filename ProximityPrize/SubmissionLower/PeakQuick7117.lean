import ProximityPrize.SubmissionLower.RibbonSea
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 4000000
namespace Iris71.Geo.Radial.Sea
open Iris71.Certificate
variable [band : Mode]
local infixl:65 " ⊞ₛ " => Nat.add
local infixl:65 " ⊟ₛ " => Nat.sub
local infixl:70 " ⊠ₛ " => Nat.mul
local infixl:70 " ⊘ₛ " => Nat.div
local infixl:70 " ⊡ₛ " => Nat.mod
local infixr:80 " ⋏ₛ " => Nat.pow
local infix:50 " ≤ₙₛ " => Nat.ble
local infix:50 " <ₙₛ " => Nat.blt
def Cue.fastbasic (u : Cue) (r : Ticket) (lo hi : ℕ) : Bool :=
  (840 ≤ₙₛ lo && hi ≤ₙₛ 5526 && 0 <ₙₛ r.y && r.y ≤ₙₛ r.x && 0 <ₙₛ r.al && 0 <ₙₛ r.bl &&
    0 <ₙₛ u.A && 0 <ₙₛ u.B && 0 <ₙₛ u.β && 6 ⊠ₛ r.y ⊠ₛ r.ah <ₙₛ p7000 &&
    r.ah  ⊠ₛ  (r.y ⊠ₛ u.A ⊞ₛ 28892 ⊞ₛ (2 ⊠ₛ r.y ⊟ₛ 1) ⊠ₛ 14446) <ₙₛ p7000 && r.bh ⊠ₛ u.B <ₙₛ p7000)
def Cue.fastcubic (u : Cue) (hi : ℕ) : Bool :=
  let lead := u.μ ⊠ₛ u.β ⊟ₛ scale12
  (scale12 ≤ₙₛ u.μ ⊠ₛ u.β &&
    1000 ⊠ₛ (u.c ⊠ₛ p7000 ⊠ₛ scale12 ⊞ₛ u.β ⊠ₛ scale12) ⊞ₛ 8001 ⊠ₛ p7000 ⊠ₛ scale12 ⋏ₛ 2 ≤ₙₛ
      1000 ⊠ₛ (2 ⊠ₛ lead ⊠ₛ u.t ⊠ₛ p7000 ⊞ₛ u.μ ⊠ₛ (u.slope hi) ⊠ₛ u.β ⊠ₛ p7000 ⊞ₛ u.α ⊠ₛ scale12 ⊠ₛ p7000) &&
    1000 ⊠ₛ (lead ⊠ₛ u.t ⋏ₛ 2 ⊞ₛ 4 ⊠ₛ (u.slope hi) ⊠ₛ scale12 ⋏ₛ 2) ≤ₙₛ 8001 ⊠ₛ u.α ⊠ₛ scale12 ⋏ₛ 2 ⊞ₛ 2000 ⊠ₛ u.c ⊠ₛ u.t ⊠ₛ scale12 &&
    u.c ⊠ₛ u.t ⋏ₛ 2 ≤ₙₛ 4 ⊠ₛ (u.slope hi) ⊠ₛ u.α ⊠ₛ scale12 &&
    89 ⊠ₛ scale12 ⋏ₛ 2 ≤ₙₛ 40 ⊠ₛ lead ⊠ₛ (u.α ⊞ₛ u.slope hi) &&
    u.β ≤ₙₛ p7000 ⊠ₛ (u.α ⊞ₛ u.slope hi))
def Cue.fastfees (u : Cue) (r : Ticket) (hi : ℕ) : Bool :=
  let d := badDegree r.x r.y
  let k := badHeight r.y r.ah r.bh
  let v := scale12 ⊟ₛ (capL hi) ⊠ₛ d
  ((capL hi) ⊠ₛ d <ₙₛ scale12 &&
    ((4 ⊠ₛ scale12 ⋏ₛ 2 ⊞ₛ 5 ⊠ₛ scale12 ⊠ₛ v) ⊠ₛ d ⊞ₛ v ⋏ₛ 2) ⊠ₛ k  ⊞ₛ  (d ⊞ₛ u.μ ⊠ₛ p7000 ⊠ₛ r.bh) ⊠ₛ v ⋏ₛ 2
      ≤ₙₛ r.rate ⊠ₛ 10000000 ⊠ₛ v ⋏ₛ 2)
def Cue.fastpre (u : Cue) (r : Ticket) (lo hi : ℕ) : Bool :=
  u.fastbasic r lo hi && u.fastcubic hi && u.fastfees r hi
namespace Beam
def fastcheck (p : Beam) (B lo : ℕ) := (pad lo ≤ₙₛ p.u ⊞ₛ (p.s ⊟ₛ p.g) && p.u ⊞ₛ (p.s ⊟ₛ p.g) ≤ₙₛ denRoof &&
  0 <ₙₛ p.v && p.z ≤ₙₛ p.v && p.g ⊠ₛ p.v ≤ₙₛ (p.v ⊟ₛ p.z) ⊠ₛ p.s && p.g ≤ₙₛ p.s &&
  p.s ≤ₙₛ 2 ⊠ₛ p.g && p.g ⊠ₛ B ≤ₙₛ p.c)
end Beam
theorem fastBool (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all
theorem Cue.fastbasic_eq (u : Cue) (r : Ticket) (lo hi : ℕ) : Cue.fastbasic u r lo hi = Cue.basic u r lo hi := by
  apply fastBool
  simp only [Cue.fastbasic, Cue.basic, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.blt_eq, and_assoc]
  <;> rfl
theorem Cue.fastcubic_eq (u : Cue) (hi : ℕ) : Cue.fastcubic u hi = Cue.cubic u hi := by
  apply fastBool
  simp only [Cue.fastcubic, Cue.cubic, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.blt_eq, and_assoc]
  <;> rfl
theorem Cue.fastfees_eq (u : Cue) (r : Ticket) (hi : ℕ) : Cue.fastfees u r hi = Cue.fees u r hi := by
  apply fastBool
  simp only [Cue.fastfees, Cue.fees, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.blt_eq, and_assoc]
  <;> rfl
theorem Beam.fastcheck_eq (p : Beam) (B lo : ℕ) : Beam.fastcheck p B lo = Beam.check p B lo := by
  apply fastBool
  simp only [Beam.fastcheck, Beam.check, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.blt_eq, and_assoc]
  <;> rfl
theorem Cue.fastpre_eq (u : Cue) (r : Ticket) (lo hi : ℕ) :
    u.fastpre r lo hi = u.pre r lo hi := by
  simp only [Cue.fastpre,Cue.pre,Cue.fastbasic_eq,Cue.fastcubic_eq,Cue.fastfees_eq]
def fastjets6 (d w : ℕ) :=
  if 2 ⊠ₛ d ≤ₙₛ w then three d
  else 3 ⊠ₛ ((w ⊞ₛ 1) ⊘ₛ 2) ⊠ₛ ((w ⊞ₛ 2) ⊘ₛ 2) ⊠ₛ (2 ⊠ₛ d ⊞ₛ 1 ⊟ₛ w) ⊞ₛ three (w ⊟ₛ d ⊟ₛ 1)
def fastrawMass (x y A B i j : ℕ) :=
  fastjets6 (88022 ⊟ₛ x ⊠ₛ i ⊟ₛ j) (28893 ⊟ₛ y ⊠ₛ i ⊟ₛ 2 ⊠ₛ j)  ⊠ₛ  (A ⊟ₛ i) ⊠ₛ (B ⊟ₛ i)
def fastink (q : Tray) : ℕ → ℕ → ℕ := fastrawMass q.x q.y q.A q.B
def fastflatUnits (q : Tray) (p l : ℕ) (up : Bool) : ℕ :=
  if up then 2 ⊠ₛ ((p ⊟ₛ 1) ⊠ₛ fastink q l 0 ⊞ₛ (p ⊞ₛ 1) ⊠ₛ fastink q (l ⊞ₛ p) 0)
  else 4 ⊠ₛ p ⊠ₛ fastink q (l ⊞ₛ (p ⊞ₛ 1) ⊘ₛ 2) 0
def Pitch.fastflat (d : Pitch) (q : Tray) (p k : ℕ) :=
  sumN k fun i => fastflatUnits q p (p ⊠ₛ i) (decide (d.u ≤ denRoof))
theorem fastjets_eq (d w : ℕ) : fastjets6 d w = jets6 d w := by
  simp only [fastjets6,jets6,Nat.ble_eq]
  <;> rfl
theorem Pitch.fastflat_eq (d : Pitch) (q : Tray) (p k : ℕ) :
    d.fastflat q p k = d.flat q p k := by
  simp only [Pitch.fastflat,Pitch.flat,fastflatUnits,flatUnits,fastink,ink,fastrawMass,rawMass,fastjets_eq]
  <;> rfl
def Pitch.fastunits (d : Pitch) (q : Tray) (p k : ℕ) :=
  4*d.c*wall q + denRoof*d.fastflat q p k +
  4*d.v*column q.A q.B 0 + 4*d.t*column q.A q.B (d.stop 0) +
  (if d.z = 0 then 0 else d.z*d.y*d.diag q p k) - d.u*d.fastflat q p k
theorem Pitch.fastunits_eq (d : Pitch) (q : Tray) (p k : ℕ) :
    d.fastunits q p k = d.units q p k := by
  by_cases h : d.z = 0 <;> simp [Pitch.fastunits,Pitch.units,h,Pitch.fastflat_eq]
def Cue.fasttest (u : Cue) (r : Ticket) (lo hi : ℕ) : Bool :=
  let q := u.box r r.al r.bl
  let d := u.pitch r lo hi
  u.fastpre r lo hi && d.good q u.step u.num &&
    costCheck lo (r.al*u.A) (r.bl*u.B) (d.fastunits q u.step u.num) (wall q)
def Cue.fasttiltTest (u : Cue) (r : Ticket) (lo hi : ℕ) :=
  let q := u.box r r.al r.bl
  let t := u.beam r lo hi
  let d := t.pitch u.B lo
  u.fastpre r lo hi && t.fastcheck u.B lo && d.good q u.step u.num &&
    costCheck lo (r.al*u.A) (r.bl*u.B) (d.fastunits q u.step u.num) (wall q)
def fastverify (peak : Bool) (r : Ticket) (u : Cue) (tilt : Bool) (hi : ℕ) : Bool :=
  easyCheck band.start r || fiveCheck peak r ||
  (if tilt then u.fasttiltTest r band.start hi else u.fasttest r band.start hi)
theorem Cue.fasttest_eq (u : Cue) (r : Ticket) (lo hi : ℕ) : u.fasttest r lo hi = u.test r lo hi := by
  simp only [Cue.fasttest,Cue.test,Cue.fastpre_eq,Pitch.fastunits_eq]
theorem Cue.fasttiltTest_eq (u : Cue) (r : Ticket) (lo hi : ℕ) :
    u.fasttiltTest r lo hi = u.tiltTest r lo hi := by
  simp only [Cue.fasttiltTest,Cue.tiltTest,Cue.fastpre_eq,Beam.fastcheck_eq,Pitch.fastunits_eq]
theorem fastverify_eq (peak : Bool) (r : Ticket) (u : Cue) (t : Bool) (hi : ℕ) :
    fastverify peak r u t hi = verify peak r u t hi := by
  simp only [fastverify,verify,Cue.fasttest_eq,Cue.fasttiltTest_eq]
end Iris71.Geo.Radial.Sea
