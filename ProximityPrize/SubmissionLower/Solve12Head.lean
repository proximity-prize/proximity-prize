import ProximityPrize.SubmissionLower.HeadLedger85
import ProximityPrize.SubmissionLower.Proof04

/-!
Head prices at orders 8728, 10804, 11421, 12116 and 12364.
The two possible common equations have separate section caps. Each branch
uses an exact integer numerator for its three volume formulae.
-/
set_option autoImplicit false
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
open Part23 (Caps graphDirection firstCap graphCap)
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
def r [ContactRegime87] (b j:ℕ) :=
  last (q5 (graphDirection b j) (firstCap b j) (graphCap b j) (Proof04.sectionCap b j))

theorem Y_eq (b j:ℕ):Proof04.Y b j = (y b j:ℝ)/864:=
  Represents.four (rep4 (Proof04.direct b j) ![b,j] ![b-1,j-3]) (eval_ax 0) (eval_ax 1)

theorem Z_eq (b j:ℕ):Proof04.Z b j = (z b j:ℝ)/34560:=
  Represents.last_eq (rep5 (graphDirection b j) (firstCap b j) (graphCap b j))

variable [regime87 : ContactRegime87]

theorem R_eq (b j:ℕ):
    Proof04.R₀At b j (Proof04.sectionCap b j) = (r b j:ℝ)/34560/contactOrder87 := by
  unfold Proof04.R₀At Proof04.pol5Third
  exact congrArg (fun x : ℝ => x / contactOrder87)
    (Represents.last_eq (repThird (graphDirection b j) (firstCap b j) (graphCap b j)
      (Proof04.sectionCap b j)))

def denominator : ℤ := 34560*5626*179536^2
def lambdaNumerator : ℤ := 262144*133500
def common (b j:ℕ):ℤ :=
  34560*5626*179536*(179536+2*lambdaNumerator)*((b:ℤ)^2-1)*(b:ℤ)^2 +
    120*5626*lambdaNumerator^2*y b j
def first (b j:ℕ):ℤ :=
  common b j + 5626*179536^2*73*133500^2*z b j
def second (b j:ℕ) (moving : Bool) : ℤ :=
  letI : ContactRegime87 := pricedRegime87 b moving
  (contactOrder87:ℤ)*(common b j + 133500*lambdaNumerator^2*z b j) +
    179536^2*5626*139125*146025*r b j
def third (b j:ℕ):ℤ :=
  common b j + 5626*179536^2*8*133500^2*z b j

def surcharge (j : ℕ) : ℕ := 16924230411734*j

theorem surcharge_sub {i j:ℕ} (_h:i+j ≤ 12) :
    surcharge i + surcharge j ≤ surcharge (i+j) := by
  simp [surcharge, Nat.mul_add]

theorem surcharge_le {j:ℕ} (h:j ≤ 12) : surcharge j ≤ 203090764940808 :=
  Nat.mul_le_mul_left _ h

def testAt (b j : ℕ) (moving : Bool) :=
  let n := newContactOrder87 (tier88 b)
  let cap := (price b j:ℤ) + (surcharge j:ℤ) + 1
  decide (first b j < denominator*cap ∧ third b j < denominator*cap ∧
    second b j moving < (denominator*n)*cap)

def test (b j:ℕ) := testAt b j false && testAt b j true

def row (j:ℕ):=
  every (fun b => if 2 ≤ b ∧ j ≤ 3*b then test b j else true) (lastB j)

set_option maxHeartbeats 12000000 in
theorem checked {j:ℕ} (hj:3 ≤ j) (hj' :j ≤ 12):row j = true:=by
  interval_cases j <;> decide +kernel

theorem numerator {b j:ℕ} (h:State b j) (hb:2 ≤ b) (moving : Bool) :
    first b j < denominator*((price b j:ℤ) + (surcharge j:ℤ) + 1) ∧
    third b j < denominator*((price b j:ℤ) + (surcharge j:ℤ) + 1) ∧
    second b j moving < (denominator*newContactOrder87 (tier88 b))*
      ((price b j:ℤ) + (surcharge j:ℤ) + 1) := by
  rcases h with h | ⟨hj,hj',hi,hl⟩
  · omega
  have hc:=checked hj hj'
  unfold row at hc
  have htest:=every_spec hc hl
  change (if 2 ≤ b ∧ j ≤ 3*b then test b j else true) = true at htest
  rw [if_pos (And.intro hb hi)] at htest
  have hm : testAt b j false = true ∧ testAt b j true = true := by
    simpa [test] using htest
  cases moving
  · exact of_decide_eq_true hm.1
  · exact of_decide_eq_true hm.2

def lam:ℝ:=262144*133500/179536
def rho:ℝ:= (262144-133499:ℝ)/(179536-133499)
def edge (b:ℕ):= ((b:ℝ)^2-1)*((b:ℝ)^2*(2*lam+1))
def singular (b j:ℕ):=3*lam^2*Proof04.Y b j
def g₁ (b j:ℕ):=Proof04.Z b j*73*(133500:ℝ)^2
def g₂ (b j:ℕ):=Proof04.R₀At b j (Proof04.sectionCap b j)*(133500+5625)*(133500+12525) +
    Proof04.Z b j*133500*(lam^2/5626)
def g₃ (b j:ℕ):=8*(133500:ℝ)^2*Proof04.Z b j

theorem first_eq (b j:ℕ) :
    g₁ b j + singular b j + edge b = (first b j:ℝ)/(denominator:ℝ):=by
  unfold g₁ singular edge first common denominator lambdaNumerator lam
  rw [Y_eq,Z_eq]
  push_cast
  ring

theorem second_eq (b j:ℕ) (moving : Bool) :
    letI : ContactRegime87 := pricedRegime87 b moving
    g₂ b j + singular b j + edge b =
      (second b j moving:ℝ)/((denominator:ℝ)*newContactOrder87 (tier88 b)) := by
  letI : ContactRegime87 := pricedRegime87 b moving
  unfold g₂ singular edge second common denominator lambdaNumerator lam
  rw [Y_eq,Z_eq,R_eq]
  have ho : contactOrder87 = newContactOrder87 (tier88 b) := rfl
  have hn : 0 < (newContactOrder87 (tier88 b):ℝ) := by
    unfold newContactOrder87
    split_ifs <;> norm_num
  rw [ho]
  push_cast
  field_simp [hn.ne'] <;> ring

theorem third_eq (b j:ℕ) :
    g₃ b j + singular b j + edge b = (third b j:ℝ)/(denominator:ℝ):=by
  unfold g₃ singular edge third common denominator lambdaNumerator lam
  rw [Y_eq,Z_eq]
  push_cast
  ring

theorem bound {b j:ℕ} (h:State b j) (hb:2 ≤ b) (moving : Bool) :
    letI : ContactRegime87 := pricedRegime87 b moving
    max (g₁ b j) (g₂ b j) + singular b j + edge b <
      (price b j:ℝ) + (surcharge j:ℝ) + 1 ∧
    edge b + singular b j + max (g₃ b j) (g₂ b j) <
      (price b j:ℝ) + (surcharge j:ℝ) + 1:=by
  letI : ContactRegime87 := pricedRegime87 b moving
  obtain ⟨h₁,h₃,hs⟩ := numerator h hb moving
  have pos : 0 < (denominator:ℝ) := by unfold denominator; norm_num
  have hn : 0 < (newContactOrder87 (tier88 b):ℝ) := by
    unfold newContactOrder87
    split_ifs <;> norm_num
  have coe (a : ℤ) (ha : a < denominator*((price b j:ℤ) + (surcharge j:ℤ) + 1)) :
      (a:ℝ)/(denominator:ℝ) < (price b j:ℝ) + (surcharge j:ℝ) + 1 := by
    rw [div_lt_iff₀ pos,mul_comm _ (denominator:ℝ)]
    exact_mod_cast ha
  have h₂'' : (second b j moving:ℝ)/((denominator:ℝ)*newContactOrder87 (tier88 b)) <
      (price b j:ℝ) + (surcharge j:ℝ) + 1 := by
    rw [div_lt_iff₀ (mul_pos pos hn),mul_comm]
    exact_mod_cast hs
  have h₁' := (first_eq b j).trans_lt (coe _ h₁)
  have h₂' := (second_eq b j moving).trans_lt h₂''
  have h₃' := (third_eq b j).trans_lt (coe _ h₃)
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
