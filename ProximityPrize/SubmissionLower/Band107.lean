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
  if 23≤M then (if k.gap=1 then 2*Vault.pairOrder M*178324-132078 else 0)
  else if k.gap=1 then M*178324 else 0
def Info.double (k : Info) (M : ℕ) :=
  if k.u=6 ∧ k.b≤7 ∧ M=7 then 1322587 else
  if k.u=6 ∧ k.b≤7 ∧ M=8 then 1500892 else
  if k.u=6 ∧ k.b≤9 ∧ M=7 then 1286696 else
  if k.u=6 ∧ k.b≤10 ∧ M=8 then 1447372 else 0
def Info.linear (k : Info) (M : ℕ) :=
  if k.b≤16 then (if M=7 then 1310710 else if M=8 then 1441781 else if M=9 then 1572852 else 0) else 0
def Info.summit (k : Info) (M : ℕ) :=
  if k.parity=1 then (if M=8 then 1576888 else if M=10 then 1843056 else 0) else
  if k.parity=2 then (if M=9 then 1703923 else if M=10 then 1757224 else 0) else 0
def Info.slope (k : Info) (g M : ℕ) :=
  if 7≤k.b ∧ k.b≤13 ∧ 4≤g ∧ k.b-3=M then 262144+(k.b-1)*131692 else 0
def Info.depth (k : Info) (M : ℕ) :=
  if k.family=1 ∧ k.parity=2 ∧ M=10 then 6 else if k.family=1 ∧ k.parity=1 ∧ M=10 then 8 else if k.family=1 ∧ k.parity=1 ∧ M=8 then 4 else if M=22 then 22 else if M=21 then 12 else if M=19 then 22 else 0
def Info.crest (k : Info) (g M : ℕ) :=
  if k.family=0 ∧ 3≤k.parity ∧ 2*k.parity<k.b+g+M then 262144+k.parity*131071 else 0

def Info.fund (k : Info) (g : ℕ) : Stipend :=
  ⟨fun M => if 23≤M then k.common M else
      if M=22 then (if k.family=1 ∧ k.parity=2 ∧ (k.b+g≤16 ∨ k.b≤12) then 1831168 else 0) else
      if M=21 then (if k.family=1 ∧ k.parity=1 then 3419944 else 0) else
      if M=20 then (if k.family=1 ∧ k.parity=2 then 3014633 else 0) else
      if M=19 then (if k.family=2 ∧ k.u=6 ∧ k.r=3 ∧ k.b≤13 then 2916044 else 0) else max (k.common M) (if k.family=2 then max (k.double M) (if k.u=6 then k.slope g M else 0) else if k.family=1 then
      max (k.linear M) (max (k.summit M) (k.slope g M)) else k.crest g M), k.depth⟩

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
