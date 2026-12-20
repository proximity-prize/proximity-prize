import ProximityPrize.SubmissionLower.HeadLedger85
import ProximityPrize.SubmissionLower.Proof04

/-!
Head prices at order 10076. Each of the three volume formulae
is converted to an integer numerator over the same denominator.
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

/-- The row for b ≥ 12 and j ≥ 7 exhausts the available weight
after 1988 layers, before it supplies the required mass. -/
theorem factor_tight {w:Word} {H:Head w} {g:Jets} (hg:g ∈ H.factors) :
    (shape4 g).b + 5*(shape4 g).j ≤ 47 ∧ ((shape4 g).b < 12 ∨ (shape4 g).j < 7):=by
  have early:Early w g:=fun r W hW =>
    (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun f:Jets => f) hg) _).trans (H.early r W hW)
  have hn:=(H.irr g hg).ne_zero
  refine ⟨early_weight_tight hn early,?_⟩
  by_contra! bad
  let d:=Part28.earlyLayer (shape4 g).b (shape4 g).j
  have hd:Proof08.Caps 12 7 d:=Proof08.early_caps bad.1 bad.2
  have h:=Proof08.rect_segment hd.box 32160 12 0 1988 (by decide)
    (by decide) (by decide) (by intros; omega)
  rw [show Part41.prefixMass d 0 = 0 by simp [Part41.prefixMass]] at h
  have p:=Proof08.stop_segment hd 1988 (by decide) 92299
  have term:(∑ i ∈ Finset.range 92299,dim w (14+i+1)) ≤ Part41.prefixMass d 92299:=by
    apply Finset.sum_le_sum
    intro i _
    rw [Nat.add_assoc]
    exact Proof08.individual_rank (source w) hn (H.top g hg).1
      (d:=14) (fun r _ h => early.span r h) (i+1)
  have t:=strong_shifted_mass w
  have num:51840 * (14*Part27.sourceSize) + Proof08.rectSum 32160 12 7 0 1988 <
      51840*857501823622682453:=by decide
  omega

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

theorem R_eq (b j:ℕ):Proof04.R₀ b j = (r b j:ℝ)/34560/10076:=by
  unfold Proof04.R₀ Proof04.pol5Third
  rw [Represents.last_eq (repThird (graphDirection b j) (firstCap b j) (graphCap b j) lowerCap)] <;> rfl

def denominator:ℤ:=920592113632162950231736299383294407680
def common (b j:ℕ):ℤ:=
  357293134643778614489402929936294924409779200*((b:ℤ)^2-1)*(b:ℤ)^2 + 120372526350821312541751913106935479525850480640*y b j
def first (b j:ℕ):ℤ:=
  common b j + 10181642606079264675583248890876522351921932000*z b j
def second (b j:ℕ):ℤ:=
  common b j + 62936300840923964164589695832326368993673740288*z b j + 50313994667015295028252127509120166322273*r b j
def third (b j:ℕ):ℤ:=
  common b j + 3747790899077591323722384791234872550123526144*z b j

def surcharge (j : ℕ) : ℕ :=
  match j with
  | 3 => 578665279853064
  | 4 => 3171757208672258
  | 5 => 6937137775697688
  | 6 => 11029152038039137
  | 7 => 12058973527448222
  | 8 => 12126883550464713
  | 9 => 21000000000000000
  | 10 => 26000000000000000
  | 11 => 31000000000000000
  | 12 => 38000000000000000
  | _ => 0

theorem surcharge_sub {i j:ℕ} (h:i+j ≤ 12) :
    surcharge i + surcharge j ≤ surcharge (i+j):=by
  have tab : ∀ a b : Fin 13, a.val + b.val ≤ 12 →
      surcharge a.val + surcharge b.val ≤ surcharge (a.val+b.val) := by decide +kernel
  exact tab ⟨i,by omega⟩ ⟨j,by omega⟩ h

theorem surcharge_le {j:ℕ} (h:j ≤ 8) : surcharge j ≤ 12126883550464713:=by
  interval_cases j <;> decide

def premium (b j:ℕ):=surcharge j + 12500000000000*(b+5*j)

def test (b j:ℕ):=decide
  (first b j ≤ second b j ∧ third b j ≤ second b j ∧
    second b j < denominator*((price b j:ℤ) + (premium b j:ℤ) + 1))

def row (j:ℕ):=
  every (fun b => if 2 ≤ b ∧ j ≤ 3*b ∧ b + 5*j ≤ 47 ∧ (b < 12 ∨ j < 7) then test b j else true) (lastB j)

set_option maxHeartbeats 6000000 in
theorem checked {j:ℕ} (hj:3 ≤ j) (hj' :j ≤ 12):row j = true:=by
  interval_cases j <;> decide +kernel

theorem numerator {b j:ℕ} (h:State b j) (hb:2 ≤ b)
    (hw:b + 5*j ≤ 47 ∧ (b < 12 ∨ j < 7)) :
    first b j ≤ second b j ∧ third b j ≤ second b j ∧
      second b j < denominator*((price b j:ℤ) + (premium b j:ℤ) + 1):=by
  rcases h with h | ⟨hj,hj',hi,hl⟩
  · omega
  have hc:=checked hj hj'
  unfold row at hc
  have htest:=every_spec hc hl
  change (if 2 ≤ b ∧ j ≤ 3*b ∧ b + 5*j ≤ 47 ∧ (b < 12 ∨ j < 7) then test b j else true) = true at htest
  rw [if_pos (And.intro hb (And.intro hi hw))] at htest
  exact of_decide_eq_true htest

def lam:ℝ:=262144*132616/179147
def rho:ℝ:= (262144-133499:ℝ)/(179597-133499)
def edge (b:ℕ):= ((b:ℝ)^2-1)*((b:ℝ)^2*(2*lam+1))
def singular (b j:ℕ):=3*lam^2*Proof04.Y b j
def g₁ (b j:ℕ):=Proof04.Z b j*rho^3*(132616:ℝ)^2
def g₂ (b j:ℕ):=Proof04.R₀ b j*(132616+3345)*(132616+7365) +
    Proof04.Z b j*132616*(lam^2/3346+(132616+3345)*(lam/4021))
def g₃ (b j:ℕ):=8*(132616:ℝ)^2*Proof04.Z b j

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

theorem bound {b j:ℕ} (h:State b j) (hb:2 ≤ b)
    (hw:b + 5*j ≤ 47 ∧ (b < 12 ∨ j < 7)) :
    max (g₁ b j) (g₂ b j) + singular b j + edge b <
      (price b j:ℝ) + (premium b j:ℝ) + 1 ∧
    edge b + singular b j + max (g₃ b j) (g₂ b j) <
      (price b j:ℝ) + (premium b j:ℝ) + 1:=by
  obtain ⟨h₁,h₃,hs⟩:=numerator h hb hw
  have pos:0 < (denominator:ℝ):=by unfold denominator; norm_num
  have coe (a:ℤ) (ha:a ≤ second b j) :
      (a:ℝ)/(denominator:ℝ) < (price b j:ℝ) + (premium b j:ℝ) + 1:=by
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
