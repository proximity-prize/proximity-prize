import ProximityPrize.SubmissionLower.Price107
import ProximityPrize.SubmissionLower.Windows107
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
  if k.gap=1 then M*178334 else 0
def Info.double (k : Info) (M : ℕ) :=
  if k.u=6 ∧ k.b≤9 ∧ M=7 then 1284933 else
  if k.u=6 ∧ k.b≤10 ∧ M=8 then 1441783 else 0
def Info.linear (k : Info) (M : ℕ) :=
  if k.b≤10 then (if M=7 then 1310710 else if M=8 then 1441781 else if M=9 then 1572852 else 0) else 0
def Info.summit (k : Info) (M : ℕ) :=
  if k.parity=1 then (if M=8 then 1572852 else if M=10 then 1834996 else 0) else
  if k.parity=2 then (if M=9 then 1703923 else if M=10 then 1757234 else 0) else 0
def Info.slope (k : Info) (g M : ℕ) :=
  if 7≤k.b ∧ k.b≤13 ∧ 4≤g ∧ k.b-3=M then 262144+(k.b-1)*131071 else 0
def Info.depth (k : Info) (M : ℕ) :=
  if k.family=1 ∧ k.parity=2 ∧ M=10 then 6 else 0
def Info.fund (k : Info) (g : ℕ) : Stipend :=
  ⟨fun M => max (k.common M) (if k.family=2 then k.double M else if k.family=1 then
      max (k.linear M) (max (k.summit M) (k.slope g M)) else 0), k.depth⟩

def Sheet.tip (s : Sheet) (k : Info) := if s.z=s.w then k.u else 1
def Sheet.edge (s : Sheet) (k : Info) := if s.z=s.w then k.u else k.r
def Sheet.check (s : Sheet) (k : Info) (g : ℕ) (x : Window) :=
  s.test k g && decide (s.cut≤x.trim ∧ (s.z=s.w → s.p=s.w)) &&
    (if k.family=2 then x.quad (k.fund g) k.b k.u g s.a s.w s.z s.p s.R k.r s.l s.d s.c
     else x.basic (k.fund g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)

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
    (if k.family=2 then x.quad (k.fund g) k.b k.u g s.a s.w s.z s.p s.R k.r s.l s.d s.c
      else x.basic (k.fund g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)=true := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact ⟨hc.1.1,hc.1.2.1,hc.1.2.2,hc.2⟩
end Aster71.Step14
