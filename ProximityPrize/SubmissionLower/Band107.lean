import ProximityPrize.SubmissionLower.Price107
import ProximityPrize.SubmissionLower.Windows107
import ProximityPrize.SubmissionLower.Cube107
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Aster71.Step14
open Bevel Swell
variable {a b w z p r u i j t l y g d c q v χ L h M : ℕ}
variable {k : Info} {s : Sheet} {x : Window}

def Info.common (k : Info) (M : ℕ) :=
  if k.gap=1 then M*178324 else 0
def Info.first (k : Info) (M : ℕ) :=
  if 0<k.u ∧ 0<M then (M-1)*178324+132078 else 0
def Info.double (k : Info) (M : ℕ) :=
  if (k.u=6 ∨ k.u=7) ∧ 1≤M ∧ M≤7 then (M-1)*178324+264156 else
  if k.u=6 ∧ k.b≤10 ∧ M=8 then 1450846 else 0
def Info.linear0 (k : Info) (M : ℕ) :=
  if k.b≤10 then (if M=7 then 1310710 else if M=8 then 1441781 else if M=9 then 1572852 else 0) else 0
def Info.summit0 (k : Info) (M : ℕ) :=
  if k.parity=1 then (if M=8 ∧ k.b≤13 then 1572852 else if M=10 ∧ k.b≤13 then 1834996 else 0) else
  if k.parity=2 then (if M=9 ∧ k.b≤13 then 1703923 else if M=10 ∧ k.b≤13 then 1757224 else 0) else 0
def Info.slope0 (k : Info) (g M : ℕ) :=
  if 7≤k.b ∧ k.b≤13 ∧ 4≤g ∧ k.b-3=M then 262144+(k.b-1)*131071 else 0
def Info.linear (k : Info) (M : ℕ) :=
  if k.b≤16 then (if M=7 then 1314738 else if M=8 then 1444802 else if M=9 then 1576880 else 0) else 0
def Info.summit (k : Info) (M : ℕ) :=
  if k.parity=1 then (if M=8 ∧ k.b≤16 then 1576880 else if M=10 ∧ k.b≤13 then 1839024 else 0) else
  if k.parity=2 then (if M=9 ∧ k.b≤16 then 1706944 else if M=10 ∧ k.b≤13 then 1757224 else 0) else 0
def Info.slope (k : Info) (g M : ℕ) :=
  if 7≤k.b ∧ k.b≤13 ∧ 4≤g ∧ k.b-3=M then 262144+(k.b-1)*132078 else 0
def Info.crest (k : Info) (g M : ℕ) :=
  if 1≤k.b ∧ k.b<M+g then 262144+(k.b+g-k.u)*132078 else 0

def pickBest (p q : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 < q.1 ∨ (p.1 = q.1 ∧ q.2 < p.2) then q else p

theorem pickBest_le {A B : ℕ} {p q : ℕ × ℕ}
    (hp : p.1 ≤ A + p.2 * B) (hq : q.1 ≤ A + q.2 * B) :
    (pickBest p q).1 ≤ A + (pickBest p q).2 * B := by
  unfold pickBest
  split <;> assumption

def Info.baseBest0 (k : Info) (g M : ℕ) : ℕ × ℕ :=
  let p0 : ℕ × ℕ := (k.common M, 0)
  if k.family=2 then
    let d2 := if (k.u=6 ∨ k.u=7) ∧ 1≤M ∧ M≤7 then 2 else if k.u=6 ∧ k.b≤10 ∧ M=8 then 9 else 0
    pickBest p0 (k.double M, d2)
  else if k.family=1 then
    let dS0 := if k.parity=2 ∧ M=10 ∧ k.b≤13 then 6 else 0
    pickBest (pickBest (pickBest p0 (k.linear0 M, 0)) (k.summit0 M, dS0)) (k.slope0 g M, 0)
  else p0

def Info.baseBest (k : Info) (g M : ℕ) : ℕ × ℕ :=
  let p0 : ℕ × ℕ := (k.common M, 0)
  let p1 : ℕ × ℕ := pickBest p0 (k.first M, if 0<k.u ∧ 0<M then 1 else 0)
  if k.family=2 then
    let d2 := if (k.u=6 ∨ k.u=7) ∧ 1≤M ∧ M≤7 then 2 else if k.u=6 ∧ k.b≤10 ∧ M=8 then 9 else 0
    pickBest p1 (k.double M, d2)
  else if k.family=1 then
    let dL := if k.b≤16 then (if M=7 then 4 else if M=8 then 3 else if M=9 then 4 else 0) else 0
    let dS :=
      if k.parity=1 then (if M=8 ∧ k.b≤16 then 4 else if M=10 ∧ k.b≤13 then 4 else 0) else
      if k.parity=2 then (if M=9 ∧ k.b≤16 then 3 else if M=10 ∧ k.b≤13 then 6 else 0) else 0
    let dSl := if 7≤k.b ∧ k.b≤13 ∧ 4≤g ∧ k.b-3=M then k.b-1 else 0
    pickBest (pickBest (pickBest p1 (k.linear M, dL)) (k.summit M, dS)) (k.slope g M, dSl)
  else p1

def Info.fund0 (k : Info) (g : ℕ) : Stipend :=
  ⟨fun M => (k.baseBest0 g M).1, fun M => (k.baseBest0 g M).2⟩

def Info.fundH (k : Info) (g : ℕ) : Stipend :=
  ⟨fun M => (k.baseBest g M).1, fun M => (k.baseBest g M).2⟩

def Info.fund1 (k : Info) (g : ℕ) : Stipend :=
  ⟨fun M => k.crest g M, fun M => if 1≤k.b ∧ k.b<M+g then k.b+g-k.u else 0⟩

def Info.fundTensor (k : Info) (g : ℕ) : Stipend :=
  ⟨fun M => tensorPrice k.b k.u k.family k.parity g M, fun _ => 15⟩

def Info.fundCube (k : Info) : Stipend :=
  ⟨fun M => if k.family=2 ∧ k.r=3 ∧ k.u=6 then
    (if k.b=11 ∧ M=8 then 1495080 else if k.b=13 ∧ M=10 then 1759236 else 0) else 0,
   fun _ => 15⟩

def stipendFits (T : Stipend) (x : Window) : Bool :=
  decide (262144*x.rebate≤x.wage*(T.floorAt x.order-x.upper) ∧
    x.wage*T.depthAt x.order≤262144*x.decay)

def Info.fundFor (k : Info) (g : ℕ) (x : Window) : Stipend :=
  if stipendFits (k.fund0 g) x then k.fund0 g else
  if stipendFits (k.fundH g) x then k.fundH g else
  if stipendFits (k.fund1 g) x then k.fund1 g else
  if stipendFits (k.fundTensor g) x then k.fundTensor g else k.fundCube

def Sheet.tip (s : Sheet) (k : Info) := if s.z=s.w then k.u else 1
def Sheet.edge (s : Sheet) (k : Info) := if s.z=s.w then k.u else k.r
def Sheet.check (s : Sheet) (k : Info) (g : ℕ) (x : Window) :=
  s.test k g && decide (s.cut≤x.trim ∧ (s.z=s.w → s.p=s.w)) &&
    (if k.family=2 then x.quad (k.fundFor g x) k.b k.u g s.a s.w s.z s.p s.R k.r s.l s.d s.c
     else x.basic (k.fundFor g x) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)

def Covered (k : Info) (g i j : ℕ) : Prop :=
  ∀ L, i≤L → L<j → ∃ s : Sheet,∃ x : Window, x.lower≤L ∧ L≤x.upper ∧ s.check k g x=true

def scan (k : Info) (g i j : ℕ) : List (Sheet × Window) → Bool
  | [] => decide (j≤ i)
  | (s,x)::rest =>
    decide (x.lower≤ i) && s.check k g x && scan k g (x.upper+1) j rest

theorem scanned {xs : List (Sheet × Window)} (hx : scan k g i j xs=true) :
    Covered k g i j := by
  intro L hl hr
  induction xs generalizing i with
  | nil =>
    simp only [scan,decide_eq_true_eq] at hx
    omega
  | cons x xs ih =>
    obtain ⟨s,x⟩ := x
    rw [scan,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
    by_cases hu : L≤x.upper
    · exact ⟨s,x,hx.1.1.trans hl,hu,hx.1.2⟩
    exact ih hx.2 (by omega)

theorem Covered.join (ha : Covered k g i j) (hb : Covered k g j l) : Covered k g i l := by
  intro L hl hr
  by_cases hx : L<j
  · exact ha L hl hx
  exact hb L (by omega) hr

theorem Sheet.terms (hc : s.check k g x=true) :
    s.test k g=true ∧ s.cut≤x.trim ∧ (s.z=s.w → s.p=s.w) ∧
    (if k.family=2 then x.quad (k.fundFor g x) k.b k.u g s.a s.w s.z s.p s.R k.r s.l s.d s.c
      else x.basic (k.fundFor g x) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)=true := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact ⟨hc.1.1,hc.1.2.1,hc.1.2.2,hc.2⟩

-- COVER_PACK_CODEC_V2
def ndList : ℕ → ℕ → List Node
  | 0, _ => []
  | n+1, p => ⟨p &&& 0xfffff, (p >>> 20) &&& 0x3fffffff⟩ :: ndList n (p >>> 50)

def nd (n p : ℕ) : Nodes := ⟨p &&& 0xfffffff, ndList n (p >>> 28)⟩

def sh (p : ℕ) (fast slow : Nodes) : Sheet :=
  ⟨p &&& 0xffffff,
   (p >>> 24) &&& 0xffffff,
   (p >>> 48) &&& 0xffffff,
   (p >>> 72) &&& 0xffffff,
   (p >>> 96) &&& 0xffffff,
   (p >>> 120) &&& 0xffffffff,
   (p >>> 152) &&& 0xffff,
   (p >>> 168) &&& 0xffffffffffffffffffffffff,
   (p >>> 264) &&& 0xffffff,
   p >>> 288,
   fast, slow⟩

def w0 (p : ℕ) : Window :=
  ⟨p &&& 0xffffff,
   (p >>> 24) &&& 0xffffff,
   (p >>> 48) &&& 0xfffff,
   (p >>> 68) &&& 0xffffff,
   (p >>> 92) &&& 0xffff,
   p >>> 108,
   0, 0, 0, 0⟩

def w1 (p : ℕ) : Window :=
  ⟨p &&& 0xffffff,
   (p >>> 24) &&& 0xffffff,
   (p >>> 48) &&& 0xfffff,
   (p >>> 68) &&& 0xffffff,
   (p >>> 92) &&& 0xffff,
   (p >>> 108) &&& 0xffffffffffffffffffff,
   (p >>> 188) &&& 0xff,
   (p >>> 196) &&& 0xfffffffffffffffffff,
   p >>> 272,
   0⟩

def w2 (f9 p : ℕ) : Window :=
  ⟨p &&& 0xffffff,
   (p >>> 24) &&& 0xffffff,
   (p >>> 48) &&& 0xfffff,
   (p >>> 68) &&& 0xffffff,
   (p >>> 92) &&& 0xffff,
   (p >>> 108) &&& 0xffffffffffffffffffff,
   (p >>> 188) &&& 0xff,
   (p >>> 196) &&& 0xfffffffffffffffffff,
   p >>> 272,
   f9⟩

def Sheet.checkWin (s : Sheet) (k : Info) (g : ℕ) (x : Window) : Bool :=
  decide (s.cut≤x.trim ∧ (s.z=s.w → s.p=s.w)) &&
    (if k.family=2 then x.quad (k.fundFor g x) k.b k.u g s.a s.w s.z s.p s.R k.r s.l s.d s.c
     else x.basic (k.fundFor g x) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)

def scanW (s : Sheet) (k : Info) (g : ℕ) : ℕ → List Window → Option ℕ
  | i, [] => some i
  | i, x::rest =>
    if decide (x.lower ≤ i) && s.checkWin k g x then scanW s k g (x.upper + 1) rest else none

def scanG (k : Info) (g : ℕ) : ℕ → ℕ → List (Sheet × List Window) → Bool
  | i, j, [] => decide (j ≤ i)
  | i, j, (s,ws)::rest =>
    if s.test k g then
      match scanW s k g i ws with
      | some i' => scanG k g i' j rest
      | none => false
    else false

theorem scanW_sound {s : Sheet} {k : Info} {g i i' : ℕ} {ws : List Window}
    (ht : s.test k g = true) (hw : scanW s k g i ws = some i') :
    ∀ L, i ≤ L → L < i' → ∃ x : Window, x.lower ≤ L ∧ L ≤ x.upper ∧ s.check k g x = true := by
  induction ws generalizing i with
  | nil =>
    simp only [scanW, Option.some.injEq] at hw
    intro L hl hr; omega
  | cons x rest ih =>
    simp only [scanW] at hw
    split at hw
    · rename_i hok
      rw [Bool.and_eq_true, decide_eq_true_eq] at hok
      intro L hl hr
      by_cases hu : L ≤ x.upper
      · refine ⟨x, Nat.le_trans hok.1 hl, hu, ?_⟩
        unfold Sheet.check
        rw [Bool.and_assoc]
        change s.test k g && s.checkWin k g x = true
        rw [ht, hok.2]
        rfl
      exact ih hw L (by omega) hr
    contradiction

theorem scannedG {gs : List (Sheet × List Window)} (hx : scanG k g i j gs = true) :
    Covered k g i j := by
  intro L hl hr
  induction gs generalizing i with
  | nil =>
    simp only [scanG, decide_eq_true_eq] at hx
    omega
  | cons p rest ih =>
    obtain ⟨s, ws⟩ := p
    simp only [scanG] at hx
    split at hx
    · rename_i ht
      cases hw : scanW s k g i ws with
      | none => rw [hw] at hx; contradiction
      | some i' =>
        rw [hw] at hx
        by_cases hL : L < i'
        · obtain ⟨x, h1, h2, h3⟩ := scanW_sound ht hw L hl hL
          exact ⟨s, x, h1, h2, h3⟩
        exact ih hx (by omega)
    contradiction

end Aster71.Step14
