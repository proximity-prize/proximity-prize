import ProximityPrize.SubmissionLower.Solve12Ledger
import ProximityPrize.SubmissionLower.Proof04

/-!
Exact comparison of the mixed volumes on the head states. Work over
integers until the last step. In particular the floor is taken after
adding the three contributions, and the maximum in each positive
part is applied before evaluating the polarized polynomial.
The triangular pole strip gives order 15146. Every mixed-volume test
then fits the recomputed price, with zero surcharge on every state.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
namespace Koala6979.Solve12
noncomputable section
open K1_13 (Shape)
open Join03
open Koala6978.Jet4.Subcase2bCore (shape4)

theorem state_of_short {x:Shape} (h:Feasible x.b x.j)
    (hi:x.j ≤ 2*x.b+x.t) (ht:3*x.t ≤ x.j)
    (hp:x.b = 0 ∧ x.j = 0 ∧ x.t = 0 ∨ 1 ≤ x.b ∧ 1 ≤ x.t) :
    State x.b x.j:=by
  rcases h with h | h
  · exact Or.inl h
  rcases hp with ⟨hb,hj,_⟩ | ⟨hb,ht'⟩
  · exact Or.inl ⟨hb,hj⟩
  rw [sum_eq] at h
  exact allowed h (by omega) (by omega)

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
def r (b j:ℕ):=last (q5 (graphDirection b j) (firstCap b j) (graphCap b j) lowerCap)

theorem Y_eq (b j:ℕ):Proof04.Y b j = (y b j:ℝ)/864:=
  Represents.four (rep4 (Proof04.direct b j) ![b,j] ![b-1,j-3]) (eval_ax 0) (eval_ax 1)

theorem Z_eq (b j:ℕ):Proof04.Z b j = (z b j:ℝ)/34560:=
  Represents.last_eq (rep5 (graphDirection b j) (firstCap b j) (graphCap b j))

theorem R_eq (b j:ℕ):Proof04.R₀ b j = (r b j:ℝ)/34560/15146:=by
  unfold Proof04.R₀ Proof04.pol5Third
  rw [Represents.last_eq (repThird (graphDirection b j) (firstCap b j) (graphCap b j) lowerCap)] <;> rfl

/- The Taylor prefix now has length 133471 before common hits.
Clear the coefficients at lambda = 262144 * 133500 / 179633 and
rho = 128645 / 46134. The q5 term also divides by contact order 15146. -/
def denominator:ℤ:=15146 * 666081865508870064719881535616

def common (b j:ℕ):ℤ:=
  259533715885479441408423167092031616*((b:ℤ)^2-1)*(b:ℤ)^2 +
  87781955531192892752875160076288000000*y b j
def first (b j:ℕ):ℤ:=
  15146 * (common b j + 7447865197228688544460412682553515625*z b j)
def second (b j:ℕ):ℤ:=
  15146 * (common b j + 40651077310822131303813243863040000000*z b j) +
    375497291523923591372368008501357000*r b j
def third (b j:ℕ):ℤ:=
  15146 * (common b j + 2747934612862374886794886272715800000*z b j)

/-- No additional fee is needed at order 15146. -/
def surcharge (_j : ℕ) : ℕ := 0

theorem surcharge_sub {i j:ℕ} (_h:i+j ≤ 11) :
    surcharge i + surcharge j ≤ surcharge (i+j) := le_rfl

theorem surcharge_le {j:ℕ} (_h:j ≤ 11) : surcharge j ≤ 0 := le_rfl

def test (b j:ℕ):=decide
  (first b j ≤ second b j ∧ third b j ≤ second b j ∧
    second b j < denominator*((price b j:ℤ) + (surcharge j:ℤ) + 1))

def row (j:ℕ):=
  every (fun b => if 2 ≤ b ∧ j ≤ 3*b then test b j else true) (lastB j)

set_option maxHeartbeats 6000000 in
theorem checked {j:ℕ} (hj:3 ≤ j) (hj' :j ≤ 11):row j = true:=by
  interval_cases j <;> decide +kernel

theorem numerator {b j:ℕ} (h:State b j) (hb:2 ≤ b) :
    first b j ≤ second b j ∧ third b j ≤ second b j ∧
      second b j < denominator*((price b j:ℤ) + (surcharge j:ℤ) + 1):=by
  rcases h with h | ⟨hj,hj',hi,hl⟩
  · omega
  have hc:=checked hj hj'
  unfold row at hc
  have htest:=every_spec hc hl
  change (if 2 ≤ b ∧ j ≤ 3*b then test b j else true) = true at htest
  rw [if_pos (And.intro hb hi)] at htest
  exact of_decide_eq_true htest

def lam:ℝ:=262144*133500/179633
def rho:ℝ:= (262144-133499:ℝ)/(179633-133499)
def edge (b:ℕ):= ((b:ℝ)^2-1)*((b:ℝ)^2*(2*lam+1))
def singular (b j:ℕ):=3*lam^2*Proof04.Y b j
def g₁ (b j:ℕ):=Proof04.Z b j*rho^3*(133500:ℝ)^2
def g₂ (b j:ℕ):=Proof04.R₀ b j*(133500+3800)*(133500+8400) +
    Proof04.Z b j*133500*(lam^2/3801+(133500+3800)*(lam/4601))
def g₃ (b j:ℕ):=8*(133500:ℝ)^2*Proof04.Z b j

theorem first_eq (b j:ℕ) :
    g₁ b j + singular b j + edge b = (first b j:ℝ)/(denominator:ℝ):=by
  unfold g₁ singular edge first common denominator lam rho
  rw [Y_eq,Z_eq]
  push_cast
  ring

theorem second_eq (b j:ℕ) :
    g₂ b j + singular b j + edge b = (second b j:ℝ)/(denominator:ℝ):=by
  unfold g₂ singular edge second common denominator lam
  rw [Y_eq,Z_eq,R_eq]
  push_cast
  ring

theorem third_eq (b j:ℕ) :
    g₃ b j + singular b j + edge b = (third b j:ℝ)/(denominator:ℝ):=by
  unfold g₃ singular edge third common denominator lam
  rw [Y_eq,Z_eq]
  push_cast
  ring

theorem bound {b j:ℕ} (h:State b j) (hb:2 ≤ b) :
    max (g₁ b j) (g₂ b j) + singular b j + edge b <
      (price b j:ℝ) + (surcharge j:ℝ) + 1 ∧
    edge b + singular b j + max (g₃ b j) (g₂ b j) <
      (price b j:ℝ) + (surcharge j:ℝ) + 1:=by
  obtain ⟨h₁,h₃,hs⟩:=numerator h hb
  have pos:0 < (denominator:ℝ):=by unfold denominator; norm_num
  have coe (a:ℤ) (ha:a ≤ second b j) :
      (a:ℝ)/(denominator:ℝ) < (price b j:ℝ) + (surcharge j:ℝ) + 1:=by
    rw [div_lt_iff₀ pos,mul_comm _ (denominator:ℝ)]
    exact_mod_cast ha.trans_lt hs
  have h₁' :=first_eq b j |>.trans_lt (coe _ h₁)
  have h₂' :=second_eq b j |>.trans_lt (coe _ le_rfl)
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
