import ProximityPrize.SubmissionLower.HeadLedger85
import ProximityPrize.SubmissionLower.Solve14Bank

/-!
Head prices at orders 13768, 20138, 20851, 21207, 21411 and 21562. Each of the three volume formulae
is converted to an integer numerator over the same denominator.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
namespace Koala6979.Solve12
noncomputable section
open K1_13 (Shape)
open Join03
open Koala6978.Jet4.Subcase2bCore (shape4)

theorem linear {b j:ℕ} (h:State b j) (hb:b = 1):8 ≤ price b j:=by
  rcases h with h | ⟨hj,_,hi,_⟩
  · omega
  rw [hb,show j = 3 by omega]
  decide

theorem factor_state {w:Word} {H:Head w} {g:Jets} (hg:g ∈ H.factors) :
    State (shape4 g).b (shape4 g).j:=by
  apply subproduct (H:=H)
  have h: ({g}:Finset Jets) ⊆ H.factors:=Finset.singleton_subset_iff.mpr hg
  refine ⟨?_,{g},h,by simp,by simp⟩
  simpa only [Finset.sum_singleton] using H.feasible {g} h

namespace Vol
open Part23 (Caps graphDirection firstCap graphCap lowerCap)
open Proof04 (Form axis p₄ p₅ q₅ combine₄ combine₅ subtractLast)
variable {s:ℕ}

abbrev ZForm (s:ℕ):=Caps s → ℤ
def ax (i:Fin s):ZForm s:=fun x => x i
def cutForm (a b:ZForm s) (n:ℕ):ZForm s:=fun x => a x - n*b x

def Eval (a:ZForm s) (A:Form s):= ∀ x,A x = (a x:ℝ)

theorem eval_ax (i:Fin s):Eval (ax i) (axis i):=by
  intro x
  change (x i:ℝ) = (((x i:ℕ):ℤ):ℝ)
  push_cast <;> rfl

variable {a b:ZForm s} {A B:Form s}

theorem Eval.cut (ha:Eval a A) (hb:Eval b B) (n:ℕ) :
    Eval (cutForm a b n) (A - n • B):=by
  intro x
  simp only [AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,nsmul_eq_mul,
    ha x,hb x,cutForm]
  push_cast <;> rfl

theorem Eval.sub (ha:Eval a A) (hb:Eval b B) :
    Eval (cutForm a b 1) (A-B):=by
  simpa only [one_smul] using ha.cut hb 1

def p4 (v x y:Caps s) (a b:ZForm s):ℤ:=
  6*((a x*b y+a y*b x)*max (b v) 0^2+2*a v*max (b v) 0*b x*b y)

def p5 (v x y:Caps s) (a b:ZForm s):ℤ:=
  24*((a x*b y+a y*b x)*max (b v) 0^3+3*a v*max (b v) 0^2*b x*b y)

def q5 (v x y z:Caps s) (a b:ZForm s):ℤ:=
  24*((a x*b y*b z+a y*b x*b z+a z*b x*b y)*max (b v) 0^2+
    2*a v*max (b v) 0*b x*b y*b z)

def Represents (p:ZForm s → ZForm s → ℤ) (P:Form s → Form s → ℝ):=
  ∀ {a b:ZForm s} {A B:Form s},Eval a A → Eval b B → P A B = (p a b:ℝ)

private theorem pospart (z:ℤ): ((max z 0:ℤ):ℝ) = max (z:ℝ) 0:=by
  rcases le_total z 0 with h | h
  · rw [max_eq_right h,max_eq_right (show (z:ℝ) ≤ 0 by exact_mod_cast h)]
    simp
  · rw [max_eq_left h,max_eq_left (show 0 ≤ (z:ℝ) by exact_mod_cast h)]

theorem rep4 (v x y:Caps s):Represents (p4 v x y) (p₄ v x y):=by
  intro a b A B ha hb
  simp only [p₄,p4,ha v,ha x,ha y,hb v,hb x,hb y,Int.cast_mul,Int.cast_add,
    Int.cast_pow,pospart]
  <;> norm_num

theorem rep5 (v x y:Caps s):Represents (p5 v x y) (p₅ v x y):=by
  intro a b A B ha hb
  simp only [p₅,p5,ha v,ha x,ha y,hb v,hb x,hb y,Int.cast_mul,Int.cast_add,
    Int.cast_pow,pospart]
  <;> norm_num

theorem repThird (v x y z:Caps s):Represents (q5 v x y z) (q₅ v x y z):=by
  intro a b A B ha hb
  simp only [q₅,q5,ha v,ha x,ha y,ha z,hb v,hb x,hb y,hb z,Int.cast_mul,Int.cast_add,
    Int.cast_pow,pospart]
  <;> norm_num

def mix4 (p:ZForm s → ZForm s → ℤ) (a b:ZForm s):=
  24*p a b - 11*p b b + 18*p (cutForm b a 1) (cutForm b a 1) -
    9*p (cutForm b a 2) (cutForm b a 2) + 2*p (cutForm b a 3) (cutForm b a 3)

def mix5 (p:ZForm s → ZForm s → ℤ) (a b:ZForm s):=
  60*p a b - 25*p b b + 48*p (cutForm b a 1) (cutForm b a 1) -
    36*p (cutForm b a 2) (cutForm b a 2) + 16*p (cutForm b a 3) (cutForm b a 3) -
    3*p (cutForm b a 4) (cutForm b a 4)

variable {p:ZForm s → ZForm s → ℤ} {P:Form s → Form s → ℝ}

theorem Represents.four (h:Represents p P) (ha:Eval a A) (hb:Eval b B) :
    combine₄ P A B = (mix4 p a b:ℝ)/864:=by
  unfold combine₄ mix4
  rw [h ha hb,h hb hb,h (hb.sub ha) (hb.sub ha),
    h (hb.cut ha 2) (hb.cut ha 2),h (hb.cut ha 3) (hb.cut ha 3)]
  push_cast <;> rfl

theorem Represents.five (h:Represents p P) (ha:Eval a A) (hb:Eval b B) :
    combine₅ P A B = (mix5 p a b:ℝ)/34560:=by
  unfold combine₅ mix5
  rw [h ha hb,h hb hb,h (hb.sub ha) (hb.sub ha),
    h (hb.cut ha 2) (hb.cut ha 2),h (hb.cut ha 3) (hb.cut ha 3),
    h (hb.cut ha 4) (hb.cut ha 4)]
  push_cast <;> rfl

def last (p:ZForm 3 → ZForm 3 → ℤ):=
  mix5 p (ax 0) (ax 1) - mix5 p (cutForm (ax 0) (ax 2) 1) (cutForm (ax 1) (ax 2) 4)

theorem Represents.last_eq {p:ZForm 3 → ZForm 3 → ℤ} {P:Form 3 → Form 3 → ℝ}
    (h:Represents p P):subtractLast P = (last p:ℝ)/34560:=by
  unfold subtractLast last
  rw [h.five (eval_ax 0) (eval_ax 1),
    h.five ((eval_ax 0).sub (eval_ax 2)) ((eval_ax 1).cut (eval_ax 2) 4),← sub_div,Int.cast_sub]

def y (b j:ℕ):=mix4 (p4 (Proof04.direct b j) ![b,j] ![b-1,j-3]) (ax 0) (ax 1)
def z (b j:ℕ):=last (p5 (graphDirection b j) (firstCap b j) (graphCap b j))
def r (i b j:ℕ):=last (q5 (graphDirection b j) (firstCap b j) (graphCap b j) (Proof04.capAt97 i))

theorem Y_eq (b j:ℕ):Proof04.Y b j = (y b j:ℝ)/864:=
  Represents.four (rep4 (Proof04.direct b j) ![b,j] ![b-1,j-3]) (eval_ax 0) (eval_ax 1)

theorem Z_eq (b j:ℕ):Proof04.Z b j = (z b j:ℝ)/34560:=
  Represents.last_eq (rep5 (graphDirection b j) (firstCap b j) (graphCap b j))

variable [regime87 : ContactRegime87]

theorem R_eq (b j:ℕ):Proof04.R₀ b j = (r regime87.tier b j:ℝ)/34560/contactOrder87:=by
  unfold Proof04.R₀ Proof04.pol5Third
  rw [Represents.last_eq (repThird (graphDirection b j) (firstCap b j) (graphCap b j) lowerCap)] <;> rfl

def li91 (p q r x : Caps 2) : ℤ :=
    36*(p 1:ℤ)*q 1*r 1*(x 0:ℤ) +
    (36*((p 0:ℤ)*q 1*r 1+(p 1:ℤ)*q 0*r 1+(p 1:ℤ)*q 1*r 0)-
      66*(p 1:ℤ)*q 1*r 1)*(x 1:ℤ)

def adj91 (i b j : ℕ) : ℤ :=
  80*li91 ![b-1,j-3] ![b,j] ![(Proof04.capAt97 i) 0,(Proof04.capAt97 i) 1] ![b-2,j-6]

def zmax (b j:ℕ) : ℤ := if b=20 ∧ j=11 then 21136*34560 else if b=14 ∧ j=12 then 16624*34560 else if b=18 ∧ j=11 then 18326*34560 else if b=21 ∧ j=11 then 22541*34560 else if b=22 ∧ j=11 then 23945*34560 else if b=27 ∧ j=10 then 22074*34560 else if b=16 ∧ j=12 then 20496*34560 else if b=31 ∧ j=9 then 17580*34560 else z b j
def rmax (i b j:ℕ) : ℤ := if 7≤j ∧ (j≤b ∨ (b=11 ∧ j=12)) then r i b j - adj91 i b j else r i b j

theorem adj91_eq (b j:ℕ) : Proof04.correction b j = (adj91 regime87.tier b j:ℝ)/34560 := by
  unfold Proof04.correction Proof04.L91 adj91 li91 Proof04.twistCap97
  push_cast
  ring

theorem Zmax_eq (b j:ℕ):Proof04.Zmax91 b j = (zmax b j:ℝ)/34560:=by
  unfold Proof04.Zmax91 zmax
  split
  · norm_num
  split
  · norm_num
  split
  · norm_num
  split
  · norm_num
  split
  · norm_num
  split
  · norm_num
  split
  · norm_num
  split
  · norm_num
  exact Z_eq b j

theorem Rmax_eq (b j:ℕ):Proof04.Rmax91 b j = (rmax regime87.tier b j:ℝ)/34560/contactOrder87:=by
  unfold Proof04.Rmax91 rmax
  split
  · unfold Proof04.R₉₁ Proof04.pol5Third
    rw [adj91_eq b j,Int.cast_sub,sub_div (r regime87.tier b j:ℝ) (adj91 regime87.tier b j:ℝ),
      Represents.last_eq (repThird (graphDirection b j) (firstCap b j) (graphCap b j) Proof04.twistCap97)]
    unfold Proof04.twistCap97
    rfl
  exact R_eq b j

def denominator:ℤ:=741153370443623210944302770227178884608
def common (b j:ℕ):ℤ:=
  288972970596985689749529169649712930155908608*((b:ℤ)^2-1)*(b:ℤ)^2 + 97802881461163421165683050666677696987136000000*y b j
def first (b j:ℕ):ℤ:=
  common b j + 27900998492951014331637827066196115103094900000*zmax b j
def rent (i:ℕ):ℤ:= if i = 1 then 20900762315510824004056294945906584000900 else if i = 2 then 20186060693000670173789538517129480054200 else if i = 3 then 19847199109244917894736910813442108200600 else if i = 4 then 19658098711398672355036461053695146822200 else if i = 5 then 19520431848147526843228163789104294064100 else 30570856443183975435334519728404037522525
def second (i b j:ℕ):ℤ:=
  common b j + 22314541760776108705254797757727427788800000000*zmax b j + rent i*rmax i b j
def third (b j:ℕ):ℤ:=
  common b j + 3057643670460385132234282418213272888010400000*zmax b j

def surcharge (_ : ℕ) : ℕ := 0

theorem surcharge_sub {i j:ℕ} (_h:i+j ≤ 13) :
    surcharge i + surcharge j ≤ surcharge (i+j):=by simp [surcharge]

theorem surcharge_le {j:ℕ} (_h:j ≤ 13) : surcharge j ≤ 0:=le_refl _

def ceiling (b j:ℕ):ℤ:= denominator*((price b j:ℤ) + (surcharge j:ℤ) + 1)
def test (i b j:ℕ):=decide
  (first b j < ceiling b j ∧ third b j < ceiling b j ∧
    second i b j < ceiling b j)

def row (i j:ℕ):=
  every (fun b => if 2 ≤ b ∧ j ≤ 3*b ∧ (j=9 → b≤31) ∧ (j=10 → b≤27) ∧ (j=11 → b≤22) ∧ (j=12 → b≤16) ∧ (j=13 → b≤10) then test i b j else true) (lastB j)

set_option maxHeartbeats 6000000 in
theorem checked99_0 {j:ℕ} (hj:3 ≤ j) (hj' :j ≤ 13):row 0 j = true:=by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 6000000 in
theorem checked99_1 {j:ℕ} (hj:3 ≤ j) (hj' :j ≤ 13):row 1 j = true:=by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 6000000 in
theorem checked99_2 {j:ℕ} (hj:3 ≤ j) (hj' :j ≤ 13):row 2 j = true:=by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 6000000 in
theorem checked99_3 {j:ℕ} (hj:3 ≤ j) (hj' :j ≤ 13):row 3 j = true:=by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 6000000 in
theorem checked99_4 {j:ℕ} (hj:3 ≤ j) (hj' :j ≤ 13):row 4 j = true:=by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 6000000 in
theorem checked99_5 {j:ℕ} (hj:3 ≤ j) (hj' :j ≤ 13):row 5 j = true:=by
  interval_cases j <;> decide +kernel

theorem checked {i j:ℕ} (hi:i ≤ 5) (hj:3 ≤ j) (hj' :j ≤ 13):row i j = true:=by
  interval_cases i
  · exact checked99_0 hj hj'
  · exact checked99_1 hj hj'
  · exact checked99_2 hj hj'
  · exact checked99_3 hj hj'
  · exact checked99_4 hj hj'
  · exact checked99_5 hj hj'

theorem second_default (i b j : ℕ) (h : 5 < i) : second i b j=second 0 b j := by
  have hc : Proof04.capAt97 i = Proof04.capAt97 0 := by
    unfold Proof04.capAt97 capTotal97 capIndex97 K99 largeMax99 largeIdx99 smallMax97 smallIdx97
    simp only [show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega,
      show i ≠ 4 by omega, show i ≠ 5 by omega, if_false]
    rfl
  have hr : rent i = rent 0 := by
    unfold rent
    simp only [show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega,
      show i ≠ 4 by omega, show i ≠ 5 by omega, if_false]
    rfl
  unfold second rmax adj91 r
  rw [hc,hr]

theorem numerator (i:ℕ) {b j:ℕ} (h:Solo b j) (hb:2 ≤ b) :
    first b j < ceiling b j ∧ third b j < ceiling b j ∧
      second i b j < ceiling b j:=by
  obtain ⟨h,h9,h10,h11,h12,h13⟩:=h
  rcases h with h | ⟨hj,hj',hi,hl⟩
  · omega
  have hh (i : ℕ) (h : i ≤ 5) : first b j < ceiling b j ∧ third b j < ceiling b j ∧
      second i b j < ceiling b j:=by
    have hc:=checked h hj hj'
    unfold row at hc
    have htest:=every_spec hc hl
    change (if 2 ≤ b ∧ j ≤ 3*b ∧ (j=9 → b≤31) ∧ (j=10 → b≤27) ∧ (j=11 → b≤22) ∧ (j=12 → b≤16) ∧ (j=13 → b≤10) then test i b j else true) = true at htest
    rw [ite_eq_left ⟨hb,hi,h9,h10,h11,h12,h13⟩] at htest
    exact of_decide_eq_true htest
  rcases le_or_gt i 5 with he|he
  · exact hh _ he
  rw [second_default i b j he]
  exact hh 0 (by decide)

def lam:ℝ:=262144*133500/179516
def rho:ℝ:= (262144-133499:ℝ)/(179516-133499)
def edge (b:ℕ):= ((b:ℝ)^2-1)*((b:ℝ)^2*(2*lam+1))
def singular (b j:ℕ):=3*lam^2*Proof04.Y b j
def g₁ (b j:ℕ):=Proof04.Zmax91 b j*73*(133500:ℝ)^2
def g₂ (b j:ℕ):=Proof04.Rmax91 b j*(133500+4875)*(133500+8336) +
    Proof04.Zmax91 b j*133500*(lam^2/4876)
def g₃ (b j:ℕ):=8*(133500:ℝ)^2*Proof04.Zmax91 b j

theorem first_eq (b j:ℕ) :
    g₁ b j + singular b j + edge b = (first b j:ℝ)/(denominator:ℝ):=by
  unfold g₁ singular edge first common denominator lam
  rw [Y_eq,Zmax_eq]
  push_cast
  ring

theorem second_eq (b j:ℕ) :
    g₂ b j + singular b j + edge b = (second regime87.tier b j:ℝ)/(denominator:ℝ):=by
  unfold g₂ singular edge second common denominator lam
  rw [Y_eq,Zmax_eq,Rmax_eq b j]
  unfold contactOrder87 K99 rent
  split_ifs <;> try omega
  all_goals norm_num <;> first | contradiction | (push_cast; ring)

theorem third_eq (b j:ℕ) :
    g₃ b j + singular b j + edge b = (third b j:ℝ)/(denominator:ℝ):=by
  unfold g₃ singular edge third common denominator lam
  rw [Y_eq,Zmax_eq]
  push_cast
  ring

theorem bound {b j:ℕ} (h:Solo b j) (hb:2 ≤ b) :
    max (g₁ b j) (g₂ b j) + singular b j + edge b <
      (price b j:ℝ) + (surcharge j:ℝ) + 1 ∧
    edge b + singular b j + max (g₃ b j) (g₂ b j) <
      (price b j:ℝ) + (surcharge j:ℝ) + 1:=by
  obtain ⟨h₁,h₃,hs⟩:=numerator regime87.tier h hb
  have pos:0 < (denominator:ℝ):=by unfold denominator; norm_num
  have coe (a:ℤ) (ha:a < ceiling b j) :
      (a:ℝ)/(denominator:ℝ) < (price b j:ℝ) + (surcharge j:ℝ) + 1:=by
    rw [div_lt_iff₀ pos,mul_comm _ (denominator:ℝ)]
    unfold ceiling at ha
    exact_mod_cast ha
  have h₁' :=first_eq b j |>.trans_lt (coe _ h₁)
  have h₂' :=second_eq b j |>.trans_lt (coe _ hs)
  have h₃' :=third_eq b j |>.trans_lt (coe _ h₃)
  constructor
  · rcases le_total (g₁ b j) (g₂ b j) with he | he
    · rw [max_eq_right he]; exact h₂'
    · rw [max_eq_left he]; exact h₁'
  · rcases le_total (g₃ b j) (g₂ b j) with he | he
    · rw [max_eq_right he]
      linarith
    · rw [max_eq_left he]
      linarith

end Vol

end
end Koala6979.Solve12
