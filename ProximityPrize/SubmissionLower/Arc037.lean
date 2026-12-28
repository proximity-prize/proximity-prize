-- Optimized Horner-polynomial / pure-Nat kernel evaluator over iwantaname21's 71.12
-- submission be9d010b (commit 31573dfd5); all mathematical theorems preserved.
import ProximityPrize.SubmissionLower.Arc035
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section

section
/-! A finite test sufficient for the full quotient tariff at every possible contact. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {δ : ℕ}

def hot (a w m : ℕ) :=
  let n := max m (a+2*w)
  decide (costFast a w n ≤ n*massFast a w-degFast a w)

def meterTest (b u a w m e δ : ℕ) :=
  decide (b≤a ∧ u≤w ∧ w≤a ∧ w-u≤a-b) &&
    hot (a-b) (w-u) m &&
    Tests.check (fun j => decide (costFast a w (m-e*j) ≤
      δ + costFast (a-b) (w-u) (m-(e+1)*j))) (b+u+1)

theorem hot_sound (ha : w≤a) (h : hot a w m=true) :
    ∃ n,m≤n ∧ Contact.Balanced a w n := by
  let n := max m (a+2*w)
  refine ⟨n,le_max_left ..,le_max_right ..,?_⟩
  have hd : 1*a≤n := by unfold n;omega
  rw [cost_fast ha,linear_fast ha hd,one_mul]
  exact of_decide_eq_true h

theorem meter_sound (h : meterTest b u a w m e δ=true) :
    Contact.Meter b u a w m e δ := by
  simp only [meterTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb,hu,hw,ht⟩,hg⟩,hj⟩ := h
  refine ⟨hb,hu,hot_sound ht hg,fun j h => ?_⟩
  rw [cost_fast hw,cost_fast ht]
  exact of_decide_eq_true (Tests.checked hj (Nat.lt_succ_of_le h))

private def hotFast (a w m : ℕ) :=
  let n := Census.natMax m (a + 2 * w)
  Nat.ble (costFast a w n) (n * massFast a w - degFast a w)

private def meterTestFast (b u a w m e δ : ℕ) :=
  Nat.ble b a && Nat.ble u w && Nat.ble w a && Nat.ble (w - u) (a - b) &&
    hotFast (a - b) (w - u) m &&
    Tests.check (fun j => Nat.ble (costFast a w (m - e * j))
      (δ + costFast (a - b) (w - u) (m - (e + 1) * j))) (b + u + 1)

private theorem hotFast_sound (ha : w ≤ a) (h : hotFast a w m = true) :
    ∃ n, m ≤ n ∧ Contact.Balanced a w n := by
  let n := max m (a + 2 * w)
  refine ⟨n, le_max_left .., le_max_right .., ?_⟩
  have hd : 1 * a ≤ n := by unfold n; omega
  rw [cost_fast ha, linear_fast ha hd, one_mul]
  unfold hotFast at h; dsimp only at h
  rw [Census.natMax_eq, Nat.ble_eq] at h
  exact h

private theorem meterTestFast_sound (h : meterTestFast b u a w m e δ = true) :
    Contact.Meter b u a w m e δ := by
  simp only [meterTestFast, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨hb, hu⟩, hw⟩, ht⟩, hg⟩, hj⟩ := h
  refine ⟨hb, hu, hotFast_sound ht hg, fun j h => ?_⟩
  rw [cost_fast hw, cost_fast ht]
  have hc := Tests.checked hj (Nat.lt_succ_of_le h)
  exact Nat.ble_eq.mp hc

end Aster71.Biv
end
end

end
/- AsterWeightedPoints71 -/
section
/-! Arithmetic of integral affine and convex interpolation along a closed interval. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def OnLine (p q a b c : ℕ) := (p+q)*b=p*a+q*c
def BelowLine (p q a b c : ℕ) := (p+q)*b≤p*a+q*c

theorem weights (hl : a≤b) (hh : b≤c) : ∃ p q,0<p+q ∧ OnLine p q a b c := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hh
  by_cases hz : 0<t+s
  · exact ⟨t,s,hz,by unfold OnLine;ring⟩
  exact ⟨1,0,by decide,by unfold OnLine;simp;omega⟩

theorem OnLine.below (h : OnLine p q a b c) : BelowLine p q a b c := h.le

theorem OnLine.fixed (p q u : ℕ) : OnLine p q u u u := Nat.add_mul _ _ _

theorem OnLine.add (h : OnLine p q a b c) (k : OnLine p q i j l) :
    OnLine p q (a+i) (b+j) (c+l) := by
  unfold OnLine at *
  rw [Nat.mul_add,h,k]
  ring

theorem OnLine.scale (h : OnLine p q a b c) (v : ℕ) :
    OnLine p q (v*a) (v*b) (v*c) := by
  unfold OnLine at *
  rw [mul_left_comm,h]
  ring

theorem OnLine.sub (h : OnLine p q a b c) (k : OnLine p q i j l)
    (ha : i≤a) (hb : j≤b) (hc : l≤c) :
    OnLine p q (a-i) (b-j) (c-l) := by
  unfold OnLine at *
  have hp := Nat.mul_le_mul_left p ha
  have hq := Nat.mul_le_mul_left q hc
  rw [Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
  omega

theorem OnLine.cut (h : OnLine p q a b c) (k : OnLine p q i j l) :
    BelowLine p q (a-i) (b-j) (c-l) := by
  unfold BelowLine
  rw [Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
  omega

theorem BelowLine.add (h : BelowLine p q a b c) (k : BelowLine p q i j l) :
    BelowLine p q (a+i) (b+j) (c+l) := by
  unfold BelowLine at *
  rw [Nat.mul_add,Nat.mul_add p,Nat.mul_add q]
  omega

theorem BelowLine.strict (h : BelowLine p q a b c) (k : OnLine p q i j l)
    (hp : 0<p+q) (ha : a < i) (hc : c < l) : b < j := by
  have h₁ := Nat.mul_le_mul_left p ha
  have h₂ := Nat.mul_le_mul_left q hc
  rw [Nat.mul_succ] at h₁ h₂
  refine Nat.lt_of_mul_lt_mul_left (show (p+q)*b < (p+q)*j from ?_)
  unfold OnLine at k
  unfold BelowLine at h
  omega

end Aster71.Biv
end
end

/- AsterSecant71 -/
section
/-! The smaller-box column cost is convex under affine change of height. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {L D P Q : ℕ}

theorem OnLine.right (h : OnLine p q a b c) (d : ℕ) :
    OnLine p q (a*d) (b*d) (c*d) := by simpa only [mul_comm d] using h.scale d

theorem OnLine.columns (h : OnLine p q i j l) (a w d : ℕ) :
    BelowLine p q (Contact.columns a w w d i) (Contact.columns a w w d j)
      (Contact.columns a w w d l) := by
  simp only [Contact.columns,BelowLine,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => h.cut (OnLine.fixed p q (d*x.degree))

def allowed (d L m e : ℕ) :=
  d≤178353 ∧ e*(L+178353-d)+L≤m*178353

theorem allowed.mono (h : allowed d L m e) (hi : i≤L) : allowed d i m e := by
  exact ⟨h.1,(Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (Nat.add_le_add_right hi _) _)) hi).trans h.2⟩

theorem allowed.fee (h : allowed d L m e) : e*(L+178353-d)≤m*178353 :=
  (Nat.le_add_right _ _).trans h.2

theorem allowed.limit (h : allowed d L m e) : L≤Contact.limitAt d L m e := by
  have := h.2
  unfold Contact.limitAt
  omega

theorem OnLine.limits (h : OnLine p q i j l) (g : OnLine p q a b c)
    (hi : allowed a i m e) (hj : allowed b j m e) (hl : allowed c l m e) :
    OnLine p q (Contact.limitAt a i m e) (Contact.limitAt b j m e) (Contact.limitAt c l m e) := by
  have he := (h.add (OnLine.fixed p q 178353)).sub g (hi.1.trans (Nat.le_add_left _ _))
    (hj.1.trans (Nat.le_add_left _ _)) (hl.1.trans (Nat.le_add_left _ _))
  exact (OnLine.fixed p q _).sub (he.scale e) hi.fee hj.fee hl.fee

def relaxed (d L b u a w m e δ : ℕ) :=
  let n := Contact.limitAt d L m e
  262144*δ+Contact.columns (a-b) (w-u) (w-u) d (n-L)+d*degBox a w < n*sizeBox a w

theorem relaxed.sound {δ : ℕ} (h : relaxed d L b u a w m e δ) :
    Contact.Gain d L b u a w m e δ :=
  Nat.lt_of_add_lt_add_right (lt_of_lt_of_le h (linear_lower a w d _))

theorem interpolate {δ : ℕ} (h₁ : relaxed d i b u a w m e δ)
    (h₂ : relaxed d l b u a w m e δ) (h₃ : allowed d l m e) (hi : i≤j) (hl : j≤l) :
    Contact.Gain d j b u a w m e δ := by
  obtain ⟨p,q,hp,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hb := h₃.mono hl
  have hx := hg.limits (OnLine.fixed p q d) ha hb h₃
  have he := hx.sub hg ha.limit hb.limit h₃.limit
  have hr := (((OnLine.fixed p q (262144*δ)).below.add
    (he.columns (a-b) (w-u) d)).add (OnLine.fixed p q (d*degBox a w)).below)
  exact relaxed.sound (hr.strict (hx.right _) hp h₁ h₂)

end Aster71.Biv
end
end

/- AsterGridStep71 -/
section
/-! A certificate for each interval of heights and a recursive finite covering test. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {δ L : ℕ}

def endTest (d L b u a w m e δ : ℕ) :=
  let n := Contact.limitAt d L m e
  Nat.blt 0 d && Nat.ble w a && Nat.ble (w - u) (a - b) && Nat.ble (d * (w - u)) (n - L) &&
    Nat.blt (262144 * δ + columnsFast (a - b) (w - u) d (n - L) + d * degFast a w) (n * massFast a w)

theorem end_sound (h : endTest d L b u a w m e δ=true) : relaxed d L b u a w m e δ := by
  simp only [endTest,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hd,ha⟩,ht⟩,hw⟩,he⟩ := h
  unfold relaxed
  dsimp only
  rw [columns_fast hd ht hw,deg_fast ha,mass_fast ha]
  exact he

structure Step where
  total : ℕ
  width : ℕ
  depth : ℕ
  step : ℕ
  high : ℕ
  toll : ℕ

def Step.passes (d b u n i : ℕ) (x : Step) :=
  let a := x.total
  let w := x.width
  let m := x.depth
  let e := x.step
  let j := x.high
  let δ := x.toll
  Nat.ble d 178353 && Nat.ble (e * (j + 178353 - d) + j) (m * 178353) &&
    Tests.belowFast b u (a + b) (w + u) n &&
    endTest d i b u a w m e δ && endTest d j b u a w m e δ && meterTestFast b u a w m e δ

def usable (d b u n L : ℕ) :=
  ∃ a w m e δ,Contact.Meter b u a w m e δ ∧ Contact.Gain d L b u a w m e δ ∧
    Tests.Below b u (a+b) (w+u) n

theorem Step.sound {x : Step} (h : x.passes d b u n i=true) (hi : i≤L) (hl : L≤x.high) :
    usable d b u n L := by
  simp only [passes,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨hd,he⟩,hb⟩,h₁⟩,h₂⟩,hm⟩ := h
  exact ⟨_,_,_,_,_,meterTestFast_sound hm,interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hl,
    Tests.belowFast_sound hb⟩

def schedule (d b u n : ℕ) : ℕ → List Step → Bool
  | i,[] => Nat.blt ((b+u)*178353) i
  | i,x::xs => x.passes d b u n i && schedule d b u n (x.high+1) xs

theorem schedule_sound {xs : List Step} (h : schedule d b u n i xs=true)
    (hi : i≤L) (hl : L≤(b+u)*178353) : usable d b u n L := by
  induction xs generalizing i with
  | nil =>
    rw [schedule,Nat.blt_eq] at h
    omega
  | cons x xs ih =>
    rw [schedule,Bool.and_eq_true] at h
    by_cases hx : L≤x.high
    · exact x.sound h.1 hi hx
    exact ih h.2 (by omega)

def gridTest (d b u n : ℕ) (xs : List Step) :=
  Tests.belowFast b u (229+b) (98+u) n && schedule d b u n (d*b) xs

theorem grid_sound {xs : List Step} (h : gridTest d b u n xs=true) :
    Contact.GridCertificate d b u n := by
  rw [gridTest,Bool.and_eq_true] at h
  exact ⟨Tests.belowFast_sound h.1,fun _ hi hl _ _ _ => Or.inl (schedule_sound h.2 hi hl)⟩

end Aster71.Biv
end
end

/- Shared terms of the ordinary and terminal tests. -/
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Biv
def income (b u : ℕ) : ℕ := (
  if u=5 then (if b≤6 then 5000 else if b≤7 then 7520 else if b≤8 then 8860 else if b≤9 then 8980 else if b≤10 then 10288 else if b≤11 then 11643 else if b≤12 then 12997 else if b≤13 then 14352 else if b≤14 then 15707 else if b≤15 then 11200 else if b≤16 then 11510 else if b≤17 then 11770 else if b≤18 then 11880 else 14500) else
  if u=6 then (if b≤2 then 6400 else if b≤3 then 7600 else if b≤4 then 10360 else if b≤5 then 11100 else if b≤6 then 12380 else if b≤7 then 13780 else if b≤8 then 15880 else if b≤9 then 16220 else if b≤10 then 16710 else if b≤11 then 16980 else if b≤12 then 17710 else if b≤13 then 17080 else if b≤14 then 17180 else if b≤15 then 16800 else if b=16 then 17615 else if b≤17 then 17000 else if b≤18 then 14000 else 11600) else
  if u=7 then (if b≤3 then 10930 else if b≤4 then 14660 else if b≤7 then 14970 else if b≤9 then 15120 else if b≤10 then 12900 else if b≤17 then 15500 else if b≤22 then 11620 else 17600) else
  if u=8 then (if b≤5 then 11560 else if b≤12 then 11710 else if b≤18 then 12010 else if b≤21 then 12310 else 12240) else
  if u=9 then (if b≤5 then 16600 else if b≤10 then 14700 else if b≤11 then 13800 else 12320) else
  (17500)) * 10000000000000
def middle (b u : ℕ) : ℕ := (
  if u=5 then (if b≤6 then 5000 else if b≤7 then 7520 else if b≤8 then 8860 else if b≤9 then 8980 else if b≤13 then 8000 else if b≤14 then 10880 else if b≤15 then 11200 else if b≤16 then 11510 else if b≤17 then 11770 else if b≤18 then 11880 else 14500) else
  if u=6 then (if b≤2 then 6400 else if b≤3 then 7600 else if b≤4 then 10360 else if b≤5 then 11100 else if b≤6 then 12380 else if b≤7 then 13780 else if b≤8 then 14100 else if b≤9 then 15100 else if b≤10 then 15400 else if b≤11 then 16100 else if b≤12 then 16400 else if b≤13 then 17080 else if b≤14 then 17180 else if b≤15 then 16800 else if b≤17 then 17000 else if b≤18 then 14000 else 11600) else
  if u=7 then (if b≤3 then 10930 else if b≤4 then 14660 else if b≤7 then 14970 else if b≤9 then 15120 else if b≤10 then 12900 else if b≤17 then 15500 else if b≤22 then 11620 else 17600) else
  if u=8 then (if b≤5 then 11560 else if b≤12 then 11710 else if b≤18 then 12010 else if b≤21 then 12310 else 12240) else
  if u=9 then (if b≤5 then 16600 else if b≤10 then 14700 else if b≤11 then 13800 else 12320) else
  (17500)) * 10000000000000

def narrow (b u : ℕ) :=
  (u=5 ∧ 2≤b ∧ b≤19) ∨
  (u=6 ∧ 2≤b ∧ b≤21) ∨
  (u=7 ∧ 3≤b ∧ b≤23) ∨
  (u=8 ∧ 3≤b ∧ b≤24) ∨
  (u=9 ∧ 3≤b ∧ b≤25) ∨
  (u=10 ∧ 6≤b ∧ b≤23)

def core (b u : ℕ) :=
  (narrow b u ∨
    (u=7 ∧ b=24) ∨ (u=8 ∧ 25≤b ∧ b≤26) ∨ (u=9 ∧ 26≤b ∧ b≤28) ∨
    (u=10 ∧ (b=4 ∨ b=5 ∨ 24≤b ∧ b≤26)) ∨
    (u=11 ∧ (7≤b ∧ b≤14 ∨ 18≤b ∧ b≤21)) ∨ (u=12 ∧ 14≤b ∧ b≤15)) ∧ (u=5 → 15≤b)

end Aster71.Tests
end
/- AsterAlternatives71 -/
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]


open Tests
local notation "jets" => fieldJet E ρ fam
structure PrimeCase (fam : Family) (y : K → Coord → E) (R H : Form k) : Prop
    extends Rich fam y R H (income H.totalDegree (Raw.index H)) where
  band : core H.totalDegree (Raw.index H)
  mixed : Raw.index H = 5 → mixedLead E H
  high : slice H.totalDegree (Raw.index H) (229+H.totalDegree) (98+Raw.index H) <
    income H.totalDegree (Raw.index H)
end Aster71.Contact
end
end
