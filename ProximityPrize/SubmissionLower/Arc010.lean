import ProximityPrize.SubmissionLower.RayTailA
import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option autoImplicit false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section JetPrelude
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot7101
open Finset
variable{m W a b c d i j h k s:ℕ}
variable{R:Type*} [CommRing R]
namespace Jet
variable(J:Jet R)
inductive Narrow(l r e H:ℕ):R→ Prop where
 | base (h a b c d:ℕ) (hl:l≤b+2*c+3*d) (hr:b+2*c+3*d≤r)
   (he:l=b+2*c+3*d→e≤c)(hz:d≤H):Narrow l r e H (J.raw h a b c d)
 | zero:Narrow l r e H 0
 | add {x y:R}:Narrow l r e H x→Narrow l r e H y→Narrow l r e H (x+y)
 | sub {x y:R}:Narrow l r e H x→Narrow l r e H y→Narrow l r e H (x-y)
variable{J}{l r e l' r' e' H H':ℕ}{x y:R}
theorem Narrow.mul(hx:J.Narrow l r e H x)(hy:J.Narrow l' r' e' H' y):
  J.Narrow (l+l') (r+r') (e+e') (H+H') (x*y):=by
 induction hx with
 | zero=>rw[zero_mul];exact .zero
 | add _ _ hx hy=>rw[add_mul];exact .add hx hy
 | sub _ _ hx hy=>rw[sub_mul];exact .sub hx hy
 | base h a b c d h₁ h₂ h₃ h₇=>
  induction hy with
  | zero=>rw[mul_zero];exact .zero
  | add _ _ hx hy=>rw[mul_add];exact .add hx hy
  | sub _ _ hx hy=>rw[mul_sub];exact .sub hx hy
  | base k p q s u h₄ h₅ h₆ h₈=>
   rw[raw_mul]
   exact .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
theorem Narrow.expand(hx:J.Narrow l r e H x)(hr:r≤r')(he:e'≤e)(hh:H≤H'):
  J.Narrow l r' e' H' x:=by
 induction hx with
 | zero=>exact .zero
 | add _ _ hx hy=>exact .add hx hy
 | sub _ _ hx hy=>exact .sub hx hy
 | base h a b c d h₁ h₂ h₃ h₇=>
  exact .base _ _ _ _ _ h₁ (h₂.trans hr) (fun h=>he.trans (h₃ h)) (h₇.trans hh)
def Ticket(J:Jet R)(a b c s k H:ℕ):Prop:=
 ∃x,J.t^(a+k)∣x∧J.Narrow (b+2*c) (b+2*c+s) (c+1) H (x-J.raw 0 a b c 0)
theorem Ticket.mul{p q v w f:ℕ}(hu:J.Ticket a b c s k H)(hv:J.Ticket p q v w f H'):
  J.Ticket (a+p) (b+q) (c+v) (s+w) (k+f) (H+H'):=by
 obtain⟨x,hd,hx⟩:=hu
 obtain⟨y,hg,hy⟩:=hv
 refine⟨x*y,?_,?_⟩
 · rw[show a+p+(k+f)=a+k+(p+f) by omega,pow_add]
   exact mul_dvd_mul hd hg
 have hr:J.Narrow (b+2*c) (b+2*c+s) c H (J.raw 0 a b c 0):=
  .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
 have hq:J.Narrow (q+2*v) (q+2*v+w) v H' y:=by
  have ht:J.Narrow (q+2*v) (q+2*v+w) v H' (J.raw 0 p q v 0):=
   .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  simpa only[sub_add_cancel] using (hy.expand le_rfl (Nat.le_succ _) le_rfl).add ht
 have h₁:=hx.mul hq
 have h₂:=hr.mul hy
 rw[show c+1+v=c+(v+1) by omega] at h₁
 have h₃:=h₁.add h₂
 rw[sub_mul,mul_sub,sub_add_sub_cancel,raw_mul] at h₃
 rw[show b+q+2*(c+v)=b+2*c+(q+2*v) by omega,
  show b+2*c+(q+2*v)+(s+w)=b+2*c+s+(q+2*v+w) by omega,add_assoc c v 1]
 exact h₃
theorem Ticket.spare(hu:J.Ticket a b c s k H)(hs:s≤ i)(hh:H≤H'):J.Ticket a b c i k H':=by
 obtain⟨x,hd,hx⟩:=hu
 exact⟨x,hd,hx.expand (by omega) le_rfl hh⟩
end Jet
end Koala73.Pivot7101
end
end JetPrelude

/- SlimSteps71 -/
section
set_option autoImplicit false
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot7101
open Finset
variable{m W a b c d i j h k s:ℕ}
variable{R:Type*} [CommRing R]
namespace Jet
variable{J:Jet R}
theorem Hit.slim_one(hp:J.Hit):J.Ticket 1 0 0 1 1 0:=by
 refine⟨J.L,?_,?_⟩
 · exact hp.next
 rw[show(J.L)-J.raw 0 1 0 0 0 =
   0-J.raw 1 0 1 0 0 by
  unfold L raw
  ring]
 exact .sub (.zero) (.base 1 0 1 0 0 Dp Dp Dp Dp)
theorem Hit.slim_two(hp:J.Hit):J.Ticket 1 0 0 2 2 0:=by
 refine⟨J.M,?_,?_⟩
 · exact hp.third
 rw[show(J.M)-J.raw 0 1 0 0 0 =
   0-J.raw 1 0 1 0 0+J.raw 2 0 0 1 0 by
  unfold M L raw
  ring]
 exact .add (.sub (.zero) (.base 1 0 1 0 0 Dp Dp Dp Dp)) (.base 2 0 0 1 0 Dp Dp Dp Dp)
theorem Hit.slim_three(hp:J.Hit):J.Ticket 1 0 0 3 3 1:=by
 refine⟨J.N,?_,?_⟩
 · exact hp.fourth
 rw[show(J.N)-J.raw 0 1 0 0 0 =
   0-J.raw 1 0 1 0 0+J.raw 2 0 0 1 0-J.raw 3 0 0 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.sub (.zero) (.base 1 0 1 0 0 Dp Dp Dp Dp)) (.base 2 0 0 1 0 Dp Dp Dp Dp)) (.base 3 0 0 0 1 Dp Dp Dp Dp)
theorem Hit.slim_cross(hp:J.Hit):J.Ticket 1 1 0 1 2 0:=by
 refine⟨J.v*J.M+J.t*J.L*J.w,?_,?_⟩
 · exact dvd_add (dvd_mul_of_dvd_right hp.third _) (dvd_mul_of_dvd_left (by rw[pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.next) _)
 rw[show(J.v*J.M+J.t*J.L*J.w)-J.raw 0 1 1 0 0 =
   0-J.raw 1 0 2 0 0+J.raw 1 1 0 1 0 by
  unfold M L raw
  ring]
 exact .add (.sub (.zero) (.base 1 0 2 0 0 Dp Dp Dp Dp)) (.base 1 1 0 1 0 Dp Dp Dp Dp)
theorem Hit.slim_tall(hp:J.Hit):J.Ticket 1 1 0 2 3 1:=by
 refine⟨J.v*J.N-J.t^2*J.L*J.z,?_,?_⟩
 · exact dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw[show 1+3=2+2 by rfl,pow_add];exact mul_dvd_mul dvd_rfl hp.next) _)
 rw[show(J.v*J.N-J.t^2*J.L*J.z)-J.raw 0 1 1 0 0 =
   0-J.raw 1 0 2 0 0+J.raw 2 0 1 1 0-J.raw 2 1 0 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.sub (.zero) (.base 1 0 2 0 0 Dp Dp Dp Dp)) (.base 2 0 1 1 0 Dp Dp Dp Dp)) (.base 2 1 0 0 1 Dp Dp Dp Dp)
theorem Hit.slim_high(hp:J.Hit):J.Ticket 1 0 1 2 3 1:=by
 refine⟨J.w*J.N+J.t*J.M*J.z,?_,?_⟩
 · exact dvd_add (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw[pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.third) _)
 rw[show(J.w*J.N+J.t*J.M*J.z)-J.raw 0 1 0 1 0 =
   0-J.raw 1 0 1 1 0+J.raw 2 0 0 2 0+J.raw 1 1 0 0 1-J.raw 2 0 1 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.add (.sub (.zero) (.base 1 0 1 1 0 Dp Dp Dp Dp)) (.base 2 0 0 2 0 Dp Dp Dp Dp)) (.base 1 1 0 0 1 Dp Dp Dp Dp)) (.base 2 0 1 0 1 Dp Dp Dp Dp)
theorem Hit.slim_cubic(hp:J.Hit):J.Ticket 1 2 0 1 3 1:=by
 refine⟨J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v),?_,?_⟩
 · exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_right (by rw[show 1+3=2*2 by rfl,pow_mul];exact pow_dvd_pow_of_dvd hp.next 2) _)) (by rw[show 1+3=1+2+1 by rfl,pow_add,pow_add,pow_one];exact mul_dvd_mul (mul_dvd_mul (dvd_mul_right _ _) hp.next) (dvd_add hp.first (dvd_mul_right _ _)))
 rw[show(J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v))-J.raw 0 1 2 0 0 =
   0-J.raw 1 0 3 0 0-J.raw 0 2 0 1 0+J.raw 1 1 1 1 0+J.raw 1 1 1 1 0-J.raw 1 2 0 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.add (.sub (.sub (.zero) (.base 1 0 3 0 0 Dp Dp Dp Dp)) (.base 0 2 0 1 0 Dp Dp Dp Dp)) (.base 1 1 1 1 0 Dp Dp Dp Dp)) (.base 1 1 1 1 0 Dp Dp Dp Dp)) (.base 1 2 0 0 1 Dp Dp Dp Dp)
end Jet
end Koala73.Pivot7101
end
end

section
set_option linter.unusedSectionVars false

/- AsterPackTicket71 -/
section
/-! Multiply the selected identities and the unused factors to obtain a triangular replacement. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tickets
open Koala73.Pivot7101 Finset
variable{a b c d e f h i j l k m n p q r s t u w x y z:ℕ}
 {R:Type*} [CommRing R]{J:Jet R}

theorem plain(h:J.Hit)(a b c:ℕ):J.Ticket a b c 0 0 0:=by
 refine⟨J.raw 0 a b c 0,?_,by rw[sub_self];exact .zero⟩
 simp only[Jet.raw,pow_zero,one_mul,mul_one,Nat.add_zero]
 exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h.first _) _) _

theorem multiple(ht:J.Hit)(h:J.Ticket 1 b c s k e)(i:ℕ):
  J.Ticket i (i*b) (i*c) (i*s) (i*k) (i*e):=by
 induction i with
 | zero=>simpa using plain ht 0 0 0
 | succ i ih=>
  simp only[Nat.succ_mul]
  exact ih.mul h

theorem pad(ht:J.Hit)(h:J.Ticket i j l t k r)
  (ha:i≤a)(hb:j≤b)(hc:l≤c)(hs:t≤ s)(he:r≤e):
  J.Ticket a b c s k e:=by
 have hm:=h.mul (plain ht (a-i) (b-j) (c-l))
 rw[Nat.add_sub_of_le ha,Nat.add_sub_of_le hb,Nat.add_sub_of_le hc,
  Nat.add_zero,Nat.add_zero,Nat.add_zero] at hm
 exact hm.spare hs he

theorem allocate(ht:J.Hit)(h:Fits a b c s e k):
  J.Ticket a b c s k e:=by
 obtain⟨j,n,l,u,hj,hp⟩:=slots h
 obtain⟨r,x,y,g,z,hr,he,hb,hg,hu⟩:=distribute hp
 obtain⟨hval,ha,hk,hs,_⟩:=hp
 have hp₁:=(multiple ht ht.slim_one l).mul (multiple ht ht.slim_two (n-r))
 have hp₂:=(multiple ht ht.slim_cross r).mul (multiple ht ht.slim_cubic x)
 have hp₃:=(multiple ht ht.slim_tall y).mul (multiple ht ht.slim_high g)
 have hp₄:=((hp₁.mul hp₂).mul hp₃).mul (multiple ht ht.slim_three z)
 simp only[Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at hp₄
 rw[show l+(n-r)*2+(r*2+x*3)+(y*3+g*3)+z*3=k by omega] at hp₄
 exact pad ht hp₄ (by omega) (by omega) (by omega) (by omega) (by omega)

def limit(b c s e:ℕ):=
 min (min (min (3*s) (2*s+e)) (min (s+b+c) (s+b+e)))
  (min ((6*s+3*b)/4) ((4*s+2*b+e)/3))

def gain(a b c s e:ℕ):=
 min (min (3*a) (2*a+e)) (limit b c s e)

theorem gain_fits(a b c s e:ℕ):Fits a b c s e (gain a b c s e):=by
 unfold gain limit
 constructor<;>omega

end Aster71.Tickets
end
end

/- AsterTicketRows71 -/
section
/-! Eliminate the later rows in derivative-index order, breaking ties by the second-derivative exponent. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tickets
open Koala73.Pivot7101 Finset
variable{a b c d e f h i j l k m n p q r s t u w x y z:ℕ}
 {R:Type*} [CommRing R]{J:Jet R}

variable{F:Type*} [Field F][Algebra F R]{S:Submodule F R}

def saved(w l a b c d:ℕ):=
 a+gain a b c (w-(b+2*c+3*d)) (l-d)

def fee(w l m a b c d:ℕ):=m-saved w l a b c d

theorem unbounded(hw:b+2*c+3*d≤w):
  saved w w a b c d=a+min (3*a) (gap w b c d):=by
 unfold saved gain limit gap
 dsimp only
 omega

theorem narrow_mem{v:R}(h:J.Narrow i w j l v)
  (hs:∀h a b c d,i≤b+2*c+3*d→ b+2*c+3*d≤w →
   (i=b+2*c+3*d→j≤c)→d≤l→J.raw h a b c d∈S):v∈S:=by
 induction h with
 | zero=>exact S.zero_mem
 | add _ _ hx hy=>exact S.add_mem hx hy
 | sub _ _ hx hy=>exact S.sub_mem hx hy
 | base h a b c d h₁ h₂ h₃ h₄=>exact hs h a b c d h₁ h₂ h₃ h₄

theorem exchange(hp:J.Hit)(hw:b+2*c+3*d≤w)(hd:d≤l)
  (hh:fee w l m a b c d≤h)
  (hz:∀v,J.t^m∣v→v∈S)
  (hs:∀h' a' b' c' d',b+2*c+3*d≤b'+2*c'+3*d'→ b'+2*c'+3*d'≤w →
   (b+2*c+3*d=b'+2*c'+3*d'→c<c')→d'≤l→J.raw h' a' b' c' d'∈S):
  J.raw h a b c d∈S:=by
 let s:=w-(b+2*c+3*d)
 obtain⟨v,hv,he⟩:=allocate hp (gain_fits a b c s (l-d))
 have ht:J.Narrow (3*d) (3*d) 0 d (J.raw h 0 0 0 d):=
  .base _ _ _ _ _ (by omega) (by omega) (by omega) le_rfl
 have hm:=he.mul ht
 rw[sub_mul,Jet.raw_mul,zero_add,zero_add] at hm
 have hx:v*J.raw h 0 0 0 d∈S:=by
  apply hz
  have hu:m≤a+gain a b c s (l-d)+h:=by
   unfold fee saved at hh
   unfold s
   omega
  refine(pow_dvd_pow _ hu).trans ?_
  rw[pow_add,Jet.raw]
  exact mul_dvd_mul hv (by simp)
 have hn:=narrow_mem (S:=S) hm (fun _ _ _ _ _ h₁ h₂ h₃ h₄=>
  hs _ _ _ _ _ h₁ (by unfold s at h₂;omega) h₃ (by omega))
 simpa only[sub_sub_cancel,Nat.add_zero] using S.sub_mem hx hn

theorem reduce(hp:J.Hit)
  (hz:∀v,J.t^m∣v→v∈S)
  (hs:∀h a b c d,b+2*c+3*d≤w→d≤l→h<fee w l m a b c d →
   J.raw h a b c d∈S)
  (hw:b+2*c+3*d≤w)(hd:d≤l):J.raw h a b c d∈S:=by
 suffices ∀i j h a b c d,b+2*c+3*d≤w→d≤l→w-(b+2*c+3*d)< i→w-c<j →
   J.raw h a b c d∈S from this (w+1) (w+1) _ _ _ _ _ hw hd (by omega) (by omega)
 intro i
 induction i with
 | zero=>intros;omega
 | succ i ih=>
  intro j
  induction j with
  | zero=>intros;omega
  | succ j jh=>
   intro h a b c d h₁ h₂ h₃ h₄
   by_cases hh:h<fee w l m a b c d
   · exact hs _ _ _ _ _ h₁ h₂ hh
   apply exchange hp h₁ h₂ (le_of_not_gt hh) hz
   intro h' a' b' c' d' h₅ h₆ h₇ h₈
   by_cases h₉:b+2*c+3*d=b'+2*c'+3*d'
   · exact jh _ _ _ _ _ h₆ h₈ (by omega) (by omega)
   exact ih (w+1) _ _ _ _ _ h₆ h₈ (by omega) (by omega)

end Aster71.Tickets
end
end

/- AsterRees71 -/
section
/-! A finitely generated coefficient filtration and its algebra of homogeneous pieces. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}

theorem power_mul(hx:x∈V^m)(hy:y∈V^n):x*y∈V^(m+n):=by
 rw[pow_add]
 exact Submodule.mul_mem_mul hx hy

theorem power_mono(h:1∈V)(hm:m≤n):V^m≤V^n:=by
 induction hm with
 | refl=>exact le_rfl
 | @step l h' ih=>
  rw[pow_succ]
  exact fun x hx=>by simpa using Submodule.mul_mem_mul (ih hx) h

def gradedSpan(E:Type)[Field E][Algebra E F](s:Set F):Subalgebra E (Polynomial F):=
 Algebra.adjoin E (monomial 1 '' s)

theorem graded_noetherian(E:Type)[Field E][Algebra E F](hs:s.Finite):
  IsNoetherianRing (gradedSpan E s):=
 isNoetherianRing_of_fg (Subalgebra.fg_def.mpr ⟨_,hs.image (monomial 1),rfl⟩)

theorem graded_coeff{p:Polynomial F}(hp:p∈gradedSpan E s)(i:ℕ):
  p.coeff i∈(Submodule.span E s)^i:=by
 induction hp using Algebra.adjoin_induction generalizing i with
 | mem p hp=>
  obtain⟨y,hy,rfl⟩:=hp
  rw[coeff_monomial,Finsupp.single_apply]
  split_ifs with h
  · subst i
    rw[pow_one]
    exact Submodule.subset_span hy
  · exact Submodule.zero_mem _
 | algebraMap a=>
  rw[Polynomial.algebraMap_apply,coeff_C]
  split_ifs with h
  · subst i
    rw[pow_zero]
    exact Submodule.mem_one.mpr ⟨a,rfl⟩
  · exact Submodule.zero_mem _
 | add p q _ _ hp hq=>
  rw[coeff_add]
  exact Submodule.add_mem _ (hp i) (hq i)
 | mul p q _ _ hp hq=>
  rw[coeff_mul]
  apply Submodule.sum_mem
  rintro ⟨a,b⟩ h
  rw[←mem_antidiagonal.mp h]
  exact power_mul (hp a) (hq b)

theorem graded_monomial(hx:x∈(Submodule.span E s)^n):
  monomial n x∈gradedSpan E s:=by
 induction n generalizing x with
 | zero=>
  rw[pow_zero] at hx
  obtain⟨a,rfl⟩:=Submodule.mem_one.mp hx
  exact(gradedSpan E s).algebraMap_mem a
 | succ n ih=>
  rw[pow_succ] at hx
  refine Submodule.mul_induction_on (C:=fun z=>monomial (n+1) z∈gradedSpan E s) hx ?_ ?_
  · intro x hx y hy
    rw[←monomial_mul_monomial]
    refine Subalgebra.mul_mem _ (ih hx) ?_
    induction hy using Submodule.span_induction with
    | mem y hy=>exact Algebra.subset_adjoin ⟨y,hy,rfl⟩
    | zero=>rw[map_zero];exact Subalgebra.zero_mem _
    | add _ _ _ _ hu hv=>rw[map_add];exact Subalgebra.add_mem _ hu hv
    | smul r y _ hy=>
     rw[Algebra.smul_def,←C_mul_monomial]
     exact Subalgebra.mul_mem _ ((gradedSpan E s).algebraMap_mem r) hy
  · intro _ _ hx hy;rw[map_add];exact Subalgebra.add_mem _ hx hy

end Aster71
end
end

/- AsterDrop71 -/
section
/-! In large degree the coefficient filtration has no classes killed by every generator. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}

theorem power_drop_mul(h:∀z∈V,z*x∈V^m)
  (hy:y∈V^(n+1)):y*x∈V^(n+m):=by
 rw[pow_succ] at hy
 refine Submodule.mul_induction_on (C:=fun z=>z*x∈V^(n+m)) hy ?_ ?_
 · intro a ha b hb
   rw[mul_assoc]
   exact power_mul ha (h b hb)
 · intro _ _ ha hb;rw[add_mul];exact add_mem ha hb

def stuck(E:Type)[Field E][Algebra E F](s:Set F):Set (gradedSpan E s):=
 {p | ∃m x,x≠0∧p.val=monomial m x ∧
  ∀z∈Submodule.span E s,z*x∈(Submodule.span E s)^m}

theorem stuck_product{p q:gradedSpan E s}(hp:p∈stuck E s)
  (hn:p.val.natDegree≤n):
  (q.val*p.val).coeff (n+1)∈(Submodule.span E s)^n:=by
 obtain⟨m,x,hx,he,hg⟩:=hp
 rw[he,natDegree_monomial_eq _ hx] at hn
 have ha:=power_drop_mul hg (graded_coeff q.property (n-m+1))
 rw[Nat.sub_add_cancel hn] at ha
 change (q.val*p.val).coeff (n+1)∈_
 rw[he,show n+1=n-m+1+m by omega,coeff_mul_monomial]
 exact ha

theorem power_drop(E:Type)[Field E][Algebra E F](hs:s.Finite):
  ∃l:ℕ, ∀n≥l, ∀x∈(Submodule.span E s)^(n+1),
   (∀z∈Submodule.span E s,z*x∈(Submodule.span E s)^(n+1)) →
   x∈(Submodule.span E s)^n:=by
 letI:=graded_noetherian E hs
 let R:=gradedSpan E s
 obtain⟨t,ht,he⟩:=(Submodule.fg_span_iff_fg_span_finset_subset (R:=R) (stuck E s)).mp
  (Ideal.fg_of_isNoetherianRing _)
 refine⟨t.sup (fun p=>p.val.natDegree),fun n hn x hx hz=> ?_⟩
 by_cases h:x=0
 · rw[h];exact zero_mem _
 let p:R:=⟨_,graded_monomial hx⟩
 have hh:p∈Submodule.span R (t:Set R):=by
  rw[←he]
  exact Submodule.subset_span (show p∈stuck E s from ⟨n+1,x,h,rfl,hz⟩)
 have aux (g:R) (hg:g∈Submodule.span R (t:Set R)):
   ∀q:R,(q.val*g.val).coeff (n+1)∈(Submodule.span E s)^n:=by
  induction hg using Submodule.span_induction with
  | mem g hg=>exact fun q=>stuck_product (ht hg) ((le_sup hg).trans hn)
  | zero=>
   intro q
   rw[Subalgebra.coe_zero,mul_zero,coeff_zero]
   exact zero_mem _
  | add g f _ _ hg hf=>
   intro q
   rw[Subalgebra.coe_add,mul_add,coeff_add]
   exact add_mem (hg q) (hf q)
  | smul r g _ hg=>
   intro q
   rw[smul_eq_mul,Subalgebra.coe_mul,←mul_assoc]
   exact hg (q*r)
 have hh':=aux p hh 1
 change (1*monomial (n+1) x).coeff (n+1)∈_ at hh'
 rwa[one_mul,coeff_monomial,Finsupp.single_eq_same] at hh'

end Aster71
end
end

/- AsterMcCoy71 -/
section
/-! A filtered version of the polynomial annihilator lemma. High layers
lose exactly one step when a primitive linear factor is divided out. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}

variable{G H:Polynomial F}{l:ℕ}

theorem diagonal_mem(hg:∀i,G.coeff i∈V)
  (hp:∀i,(G*H).coeff i∈V^(n+1))
  (hh:∀b,j<b→H.coeff b∈V^n)
  (hi:∀a,i<a→ ∀b,G.coeff a*H.coeff b∈V^(n+1)):
  G.coeff i*H.coeff j∈V^(n+1):=by
 have hb:=hp (i+j)
 rw[coeff_mul,←sum_erase_add _ _ (show(i,j)∈antidiagonal (i+j) from mem_antidiagonal.mpr rfl)] at hb
 suffices ∑p∈(antidiagonal (i+j)).erase (i,j),G.coeff p.1*H.coeff p.2∈V^(n+1) by
  simpa only[add_sub_cancel_left] using sub_mem hb this
 apply Submodule.sum_mem
 rintro ⟨a,b⟩ h
 obtain⟨hne,hab⟩:=mem_erase.mp h
 have he:a+b=i+j:=mem_antidiagonal.mp hab
 rcases lt_or_ge i a with ha|ha
 · exact hi a ha b
 have hj:j<b:=by
  by_contra! h
  exact hne (Prod.ext (by change a=i;omega) (by change b=j;omega))
 rw[mul_comm]
 have:=power_mul (hh _ hj) (show G.coeff a∈V^1 by rw[pow_one];exact hg a)
 exact this

theorem filtration_divide(hg:∀i,G.coeff i∈V)
  (hd:∀n≥l, ∀z:F,(∀i,G.coeff i*z∈V^(n+1))→z∈V^n)
  (hn:l≤n)(hp:∀i,(G*H).coeff i∈V^(n+1))(j:ℕ):
  H.coeff j∈V^n:=by
 suffices h:∀t m,l≤ m→ ∀P:Polynomial F,
   (∀i,(G*P).coeff i∈V^(m+1)) →
   (∀i≥t,P.coeff i∈V^m)→ ∀i,P.coeff i∈V^m by
  exact h (H.natDegree+1) n hn H hp
   (fun i hi=>by rw[coeff_eq_zero_of_natDegree_lt hi];exact zero_mem _) j
 intro t
 induction t with
 | zero=>exact fun _ _ _ _ h i=>h i (Nat.zero_le i)
 | succ t ih=>
  intro m hm P hp hh
  refine ih m hm P hp ?_
  intro j hj
  rcases eq_or_lt_of_le hj with rfl|hj'
  · by_contra hne
    have hex:∃i,G.coeff i*P.coeff t∉V^(m+1):=by
     by_contra! h
     exact hne (hd _ hm _ h)
    let s:=G.support.filter (fun a=> ∃b,G.coeff a*P.coeff b∉V^(m+1))
    have hs:s.Nonempty:=by
     obtain⟨i,hi⟩:=hex
     exact⟨i,mem_filter.mpr ⟨mem_support_iff.mpr fun h=>
      hi (by rw[h,zero_mul];exact zero_mem _),t,hi⟩⟩
    let i:=s.max' hs
    have hi (a:ℕ) (ha:i<a) (b:ℕ):G.coeff a*P.coeff b∈V^(m+1):=by
     by_contra hn
     exact ha.not_ge (le_max' s _ (mem_filter.mpr ⟨mem_support_iff.mpr fun h=>
      hn (by rw[h,zero_mul];exact zero_mem _),b,hn⟩))
    have ht:=diagonal_mem (i:=i) (j:=t) hg hp hh hi
    have hm' {b:F} {r:ℕ} (hb:b∈V^r):G.coeff i*b∈V^(r+1):=by
     rw[pow_succ']
     exact Submodule.mul_mem_mul (hg i) hb
    have hp' (a:ℕ):(G*(C (G.coeff i)*P)).coeff a∈V^(m+1+1):=by
     rw[mul_left_comm,coeff_C_mul]
     exact hm' (hp a)
    have hh' (a:ℕ) (ha:t≤a):(C (G.coeff i)*P).coeff a∈V^(m+1):=by
     rw[coeff_C_mul]
     rcases eq_or_lt_of_le ha with rfl|ha'
     · exact ht
     exact hm' (hh _ ha')
    obtain⟨b,hb⟩:=(mem_filter.mp (max'_mem s hs)).2
    have h':=ih (m+1) (Nat.le.step hm) _ hp' hh' b
    rw[coeff_C_mul] at h'
    exact hb h'
  · exact hh _ hj'

end Aster71
end
end

/- AsterFold71 -/
section
/-! Separate two independent polynomial coordinates using distant powers of one indeterminate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}

variable{P:Polynomial (Polynomial F)}{J:ℕ}

def folded(J:ℕ):Polynomial (Polynomial F) →+* Polynomial F:=
 evalRingHom (Polynomial.X^J)

theorem folded_sum(J:ℕ)(hn:P.natDegree<n):
  folded J P= ∑i∈range n,P.coeff i*Polynomial.X^(J*i):=by
 change eval _ _=_
 rw[eval_eq_sum_range' hn]
 simp_rw [pow_mul]

theorem folded_keep(J:ℕ)(h:∀i j,(P.coeff i).coeff j∈V)(l:ℕ):
  (folded J P).coeff l∈V:=by
 rw[folded_sum J (Nat.lt_succ_self _),finsetSum_coeff]
 apply Submodule.sum_mem
 intro i _
 rw[coeff_mul_X_pow']
 split_ifs
 · exact h i _
 · exact zero_mem _

theorem folded_read(h:∀i,(P.coeff i).natDegree<J)(i j:ℕ)(hj:j<J):
  (folded J P).coeff (j+J*i)=(P.coeff i).coeff j:=by
 rw[folded_sum J (show P.natDegree<P.natDegree+i+1 by omega),finsetSum_coeff,
  sum_eq_single i,coeff_mul_X_pow]
 · intro l _ hne
   rw[coeff_mul_X_pow']
   split_ifs with hl
   · have hlt:l< i:=by
      by_contra! hn
      have h':=Nat.mul_le_mul_left J (show i+1≤l by omega)
      rw[Nat.mul_succ] at h'
      omega
     have h':=Nat.mul_le_mul_left J hlt
     rw[Nat.mul_succ] at h'
     exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (h l) (by omega))
   · rfl
 · exact fun h'=>(h' (mem_range.mpr (by omega))).elim

theorem folded_bound(P:Polynomial (Polynomial F)):
  ∃J:ℕ, ∀i,(P.coeff i).natDegree<J:=by
 refine⟨(P.support.sup fun i=>(P.coeff i).natDegree)+1,fun i=> ?_⟩
 by_cases hi:i∈P.support
 · exact Nat.lt_succ_of_le (le_sup (f:=fun i=>(P.coeff i).natDegree) hi)
 rw[notMem_support_iff.mp hi,natDegree_zero]
 omega

end Aster71
end
end

/- AsterFiberLine71 -/
section
/-! The linear equation of the rational evaluation has the original coefficient generators. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}

variable{A B:Polynomial F}{J:ℕ}

def entries(A B:Polynomial F):Set F:=
 Set.range A.coeff ∪ Set.range B.coeff

def tableSpace(E:Type)[Field E][Algebra E F](A B:Polynomial F):=
 Submodule.span E (entries A B)

theorem finite_entries(A B:Polynomial F):(entries A B).Finite:=by
 have h (P:Polynomial F):(Set.range P.coeff).Finite:=by
  apply(Set.finite_singleton (0:F) |>.union (P.support.finite_toSet.image P.coeff)).subset
  rintro _ ⟨i,rfl⟩
  by_cases hi:i∈P.support
  · exact Or.inr ⟨i,hi,rfl⟩
  exact Or.inl (notMem_support_iff.mp hi)
 exact(h A).union (h B)

def fiberLine(A B:Polynomial F):Polynomial (Polynomial F):=
 C A-C B*Polynomial.X

theorem fold_line(A B:Polynomial F)(J:ℕ):
  folded J (fiberLine A B)=A-B*Polynomial.X^J:=by
 change eval _ _=_
 rw[fiberLine,eval_sub,eval_C,eval_mul,eval_C,eval_X]

theorem fold_line_cap(E:Type)[Field E][Algebra E F](A B:Polynomial F)(J i:ℕ):
  (folded J (fiberLine A B)).coeff i∈tableSpace E A B:=by
 rw[fold_line,coeff_sub,coeff_mul_X_pow']
 refine sub_mem (Submodule.subset_span (Or.inl ⟨i,rfl⟩:A.coeff i∈entries A B)) ?_
 split_ifs
 · exact Submodule.subset_span (Or.inr ⟨_,rfl⟩)
 · exact zero_mem _

theorem fold_line_generate(h:A.natDegree<J)(x:F)
  (hx:∀i,(folded J (fiberLine A B)).coeff i*x∈V):
  ∀z∈tableSpace E A B,z*x∈V:=by
 intro z hz
 rw[fold_line] at hx
 induction hz using Submodule.span_induction with
 | mem z hz=>
  rcases hz with ⟨i,rfl⟩|⟨i,rfl⟩
  · rcases lt_or_ge i J with hi|hi
    · have hg:=hx i
      rwa[coeff_sub,coeff_mul_X_pow',ite_eq_right (not_le.mpr hi),sub_zero] at hg
    rw[coeff_eq_zero_of_natDegree_lt (h.trans_le hi),zero_mul]
    exact zero_mem _
  · have hg:=hx (i+J)
    rw[coeff_sub,coeff_mul_X_pow,coeff_eq_zero_of_natDegree_lt (h.trans_le (by omega)),
     zero_sub,neg_mul] at hg
    simpa using neg_mem hg
 | zero=>rw[zero_mul];exact zero_mem _
 | add _ _ _ _ hu hv=>rw[add_mul];exact add_mem hu hv
 | smul r u _ hu=>
  rw[smul_mul_assoc]
  exact V.smul_mem r hu

theorem fiber_divide(h1:1∈tableSpace E A B):
  ∃l:ℕ, ∀n≥l, ∀P:Polynomial (Polynomial F),
  (∀i j,((fiberLine A B*P).coeff i).coeff j∈(tableSpace E A B)^(n+1)) →
   ∀i j,(P.coeff i).coeff j∈(tableSpace E A B)^n:=by
 obtain⟨l,hl⟩:=power_drop E (finite_entries A B)
 refine⟨l,fun n hn P hp i j=> ?_⟩
 obtain⟨L,hL⟩:=folded_bound P
 let J:=L+A.natDegree+j+1
 have hJ:A.natDegree<J:=by unfold J;omega
 rw[←folded_read (J:=J) (P:=P) (fun i=>by unfold J;have:=hL i;omega) i j
  (by unfold J;omega)]
 refine filtration_divide (fold_line_cap E A B J) ?_ hn ?_ _
 · intro n hn x hx
   have hh:=fold_line_generate (V:=(tableSpace E A B)^(n+1)) hJ _ hx
   apply hl n hn _ _ hh
   simpa[tableSpace] using hh _ h1
 · rw[←map_mul]
   exact folded_keep _ hp

end Aster71
end
end

/- AsterFiberRoot71 -/
section
/-! Primitive evaluation relation and the leading coefficient after division. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}

variable{A B:Polynomial F}{P:Polynomial (Polynomial F)}

theorem line_primitive(h:IsCoprime A B):(fiberLine A B).IsPrimitive:=by
 intro r hr
 have ha:=(C_dvd_iff_dvd_coeff _ _).mp hr 0
 have hb:=(C_dvd_iff_dvd_coeff _ _).mp hr 1
 apply h.isUnit_of_dvd'
 · simpa[fiberLine] using ha
 · simpa[fiberLine] using hb

theorem line_factor{H:Type} [Field H][Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H]{u:H}
  (h:IsCoprime A B)(hb:B≠0)
  (hu:algebraMap (Polynomial F) H B*u=algebraMap (Polynomial F) H A)
  (hp:P.eval₂ (algebraMap (Polynomial F) H) u=0):
  fiberLine A B∣P:=by
 let κ:=algebraMap (Polynomial F) H
 have hz:κ B≠0:=(map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr hb
 have he:(fiberLine A B).map κ=C (-(κ B))*(Polynomial.X-C u):=by
  rw[fiberLine,Polynomial.map_sub,map_C,Polynomial.map_mul,map_C,map_X,mul_sub,
   ←map_mul,neg_mul,hu,map_neg,map_neg]
  ring
 have hh:(Polynomial.X-C u)∣P.map κ:=
  dvd_iff_isRoot.mpr (show IsRoot (P.map κ) u by rw[eval₂_eq_eval_map] at hp;exact hp)
 apply(line_primitive h).dvd_of_fraction_map_dvd_fraction_map (K:=H)
 rw[he]
 obtain⟨w,hw⟩:=(show C (-κ B)∣1 from ((isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hz)).map (C (R:=H))).dvd)
 apply dvd_trans _ hh
 exact⟨w,by rw[mul_right_comm,←hw,one_mul]⟩

theorem line_lead(hb:B≠0)(hm:(fiberLine A B*P).natDegree≤ m)
  (h:∀i j,(P.coeff i).coeff j∈V):
  ∃Q:Polynomial F,(∀j,Q.coeff j∈V) ∧
   (fiberLine A B*P).coeff m=B*Q:=by
 by_cases hp:P=0
 · exact⟨0,fun _=>by rw[coeff_zero];exact zero_mem _,by simp[hp]⟩
 have hB:(fiberLine A B).coeff 1= -B:=by simp[fiberLine]
 have he:1≤(fiberLine A B).natDegree:=
  le_natDegree_of_ne_zero (hB ▸ neg_ne_zero.mpr hb)
 have hg:fiberLine A B≠0:=by
  intro hg
  exact(neg_ne_zero.mpr hb) (by rw[←hB,hg,coeff_zero])
 rw[natDegree_mul hg hp] at hm
 cases m with
 | zero=>omega
 | succ m=>
  refine⟨-P.coeff m,fun j=>by rw[coeff_neg];exact neg_mem (h _ _),?_⟩
  rw[fiberLine,sub_mul,mul_right_comm (C B),coeff_sub,coeff_C_mul,coeff_mul_X,
   coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by omega:P.natDegree< m+1),
   mul_zero,zero_sub,mul_neg]

end Aster71
end
end

/- AsterFresh71 -/
section
/-! Changing to an independent center preserves all ranks of constant tuples. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Module
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}

variable{L H:Type} [Field L][Field H][Algebra (Polynomial E) L]
 [IsFractionRing (Polynomial E) L][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H][Algebra L H]{I J:Type}

abbrev lifted(H:Type) [Field H] [Algebra (Polynomial F) H]:F →+* H:=
 (algebraMap (Polynomial F) H).comp C

def Fresh(E F L H:Type)[Field E][Field F][Field L][Field H]
  [Algebra E F][Algebra (Polynomial E) L][Algebra (Polynomial F) H]
  [Algebra L H]:Prop:=
 ∀p:Polynomial E,
  algebraMap L H (algebraMap (Polynomial E) L p) =
   algebraMap (Polynomial F) H (p.map (algebraMap E F))

def stretch(L H:Type)[Field L][Field H][Algebra (Polynomial F) H][Algebra L H]
  (V:Submodule E F):Submodule L H:=
 Submodule.span L (lifted H '' (V:Set F))

local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H

theorem clear_scalar[Finite I](f:I→ L):
  ∃d:Polynomial E,ν d≠0∧ ∃p:I→ Polynomial E, ∀i,ν (p i)=ν d*f i:=by
 obtain⟨d,hd⟩:=IsLocalization.exist_integer_multiples_of_finite
  (nonZeroDivisors (Polynomial E)) f
 have h (i:I):∃p:Polynomial E,ν p=ν d*f i:=by
  obtain⟨p,hp⟩:=hd i
  exact⟨p,hp.trans (Algebra.smul_def ..)⟩
 choose p hp using h
 exact⟨d,(map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr
  (nonZeroDivisors.ne_zero d.property),p,hp⟩

namespace Fresh
variable(h:Fresh E F L H)

include h in
theorem independent[Fintype I]{v:I→F}(hv:LinearIndependent E v):
  LinearIndependent L (lifted H ∘ v):=by
 rw[Fintype.linearIndependent_iff] at hv ⊢
 intro c hc i
 obtain⟨d,hd,p,hp⟩:=clear_scalar (E:=E) c
 have hh: ∑j,(p j).map (algebraMap E F)*C (v j)=0:=by
  apply(IsFractionRing.injective (Polynomial F) H)
  rw[map_sum,map_zero]
  have he:=congrArg (fun a:H=>λ₀ (ν d)*a) hc
  simp only[mul_sum,mul_zero,Algebra.smul_def,Function.comp_apply] at he
  refine Eq.trans (sum_congr rfl fun j _=> ?_) he
  rw[map_mul,←h,hp,map_mul,mul_assoc]
  rfl
 have hp0:p i=0:=by
  ext l
  rw[coeff_zero]
  apply hv (fun i=>(p i).coeff l) _ i
  have hs:=congrArg (fun P:Polynomial F=>P.coeff l) hh
  simp only[finsetSum_coeff,coeff_mul_C,coeff_map,coeff_zero] at hs
  simpa only[Algebra.smul_def] using hs
 exact(mul_eq_zero.mp ((hp i).symm.trans (by rw[hp0,map_zero]))).resolve_left hd

end Fresh
end Aster71
end
end

/- AsterFraction71 -/
section
/-! Extending a tangent derivation along a map to the fraction field
of the quotient. Use explicit quotient-rule witnesses. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open scoped Classical

variable{R E F:Type} [CommRing R][Field E][Field F]
 {φ:R →+* F}{D:Derivation ℤ R R}

def Fractions(φ:R →+* F):Prop:=
 ∀x, ∃a b,φ b≠0∧φ a=x*φ b

def DifferentialAt(φ:R →+* F)(D:Derivation ℤ R R)(x y:F):=
 ∃a b,φ b≠0∧φ a=x*φ b∧φ (D a)=y*φ b+x*φ (D b)

namespace DifferentialAt

variable{x y z w:F}

theorem mapped(φ:R →+* F)(D:Derivation ℤ R R)(a:R):
  DifferentialAt φ D (φ a) (φ (D a)):=
 ⟨a,1,by simp,by simp,by simp⟩

theorem exists_value(h:Fractions φ)(D:Derivation ℤ R R)(x:F):
  ∃y,DifferentialAt φ D x y:=by
 obtain⟨a,b,hb,he⟩:=h x
 refine⟨(φ (D a)-x*φ (D b))/φ b,a,b,hb,he,?_⟩
 rw[div_mul_cancel₀ _ hb,sub_add_cancel]

theorem unique(ht:Tangent D (RingHom.ker φ))
  (h:DifferentialAt φ D x y)(h':DifferentialAt φ D x z):y=z:=by
 obtain⟨a,b,hb,ha,h₁⟩:=h
 obtain⟨c,d,hd,hc,h₂⟩:=h'
 have h₀:a*d-c*b∈RingHom.ker φ:=by
  rw[RingHom.mem_ker,map_sub,map_mul,map_mul,ha,hc]
  ring
 have he:=RingHom.mem_ker.mp (ht _ h₀)
 rw[map_sub,Derivation.leibniz,Derivation.leibniz] at he
 simp only[smul_eq_mul,map_sub,map_add,map_mul,ha,hc,h₁,h₂] at he
 apply mul_left_cancel₀ hb
 apply mul_left_cancel₀ hd
 linear_combination he

theorem add(h:DifferentialAt φ D x y)(h':DifferentialAt φ D z w):
  DifferentialAt φ D (x+z) (y+w):=by
 obtain⟨a,b,hb,ha,h₁⟩:=h
 obtain⟨c,d,hd,hc,h₂⟩:=h'
 refine⟨a*d+c*b,b*d,by rw[map_mul];exact mul_ne_zero hb hd,?_,?_⟩
 · rw[map_add,map_mul,map_mul,map_mul,ha,hc];ring
 simp only[map_add,Derivation.leibniz,smul_eq_mul,map_mul,ha,hc,h₁,h₂]
 ring

theorem mul(h:DifferentialAt φ D x y)(h':DifferentialAt φ D z w):
  DifferentialAt φ D (x*z) (x*w+z*y):=by
 obtain⟨a,b,hb,ha,h₁⟩:=h
 obtain⟨c,d,hd,hc,h₂⟩:=h'
 refine⟨a*c,b*d,by rw[map_mul];exact mul_ne_zero hb hd,?_,?_⟩
 · rw[map_mul,map_mul,ha,hc];ring
 simp only[map_add,Derivation.leibniz,smul_eq_mul,map_mul,ha,hc,h₁,h₂]
 ring

end DifferentialAt

theorem Fractions.extend(h:Fractions φ)(ht:Tangent D (RingHom.ker φ)):
  ∃d:Derivation ℤ F F, ∀a,d (φ a)=φ (D a):=by
 choose g hg using DifferentialAt.exists_value h D
 let f:F →+ F:=
  { toFun:=g
    map_zero':=(hg 0).unique ht (by simpa using DifferentialAt.mapped φ D 0)
    map_add':=fun x y=>(hg _).unique ht ((hg x).add (hg y)) }
 let d:Derivation ℤ F F:=Derivation.mk' f.toIntLinearMap (fun x y=>
  (hg _).unique ht ((hg x).mul (hg y)))
 exact⟨d,fun a=>(hg _).unique ht (DifferentialAt.mapped φ D a)⟩

theorem fraction_point(P:Ideal R)(hp:P.IsPrime):
  ∃(F:Type) (_:Field F) (φ:R →+* F),P=RingHom.ker φ∧Fractions φ:=by
 let _:=hp
 let A:=R ⧸ P
 let F:=FractionRing A
 let ρ:=algebraMap A F
 refine⟨F,inferInstance,ρ.comp (Ideal.Quotient.mk P),?_,?_⟩
 · ext a
   rw[RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff ρ (IsFractionRing.injective A F),
    Ideal.Quotient.eq_zero_iff_mem]
 intro x
 obtain⟨a,b,hb,he⟩:=IsFractionRing.div_surjective (A:=A) x
 obtain⟨u,rfl⟩:=Ideal.Quotient.mk_surjective a
 obtain⟨v,rfl⟩:=Ideal.Quotient.mk_surjective b
 have hv:ρ (Ideal.Quotient.mk P v)≠0:=
  (map_ne_zero_iff ρ (IsFractionRing.injective A F)).mpr (nonZeroDivisors.ne_zero hb)
 exact⟨u,v,hv,(div_eq_iff hv).mp he⟩

end Aster71
end
end

/- AsterSweep71 -/
section
/-! Differentiation in a moving Taylor coordinate. A polynomial is
horizontal exactly when its coefficients solve the Taylor recurrence. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial
open scoped Classical

variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {a b k m n x:ℕ}{A B P Q V W:Polynomial E}

def sweep(d:Derivation ℤ E E):Derivation ℤ (Polynomial E) (Polynomial E):=
 PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs-derivative'.restrictScalars ℤ

theorem sweep_coeff(d:Derivation ℤ E E)(P:Polynomial E)(i:ℕ):
  (sweep d P).coeff i=d (P.coeff i)-(i+1:E)*P.coeff (i+1):=by
 change (PolynomialModule.equivPolynomialSelf (d.mapCoeffs P)-derivative P).coeff i=_
 rw[coeff_sub,coeff_derivative,mul_comm]
 rfl

theorem sweep_C(d:Derivation ℤ E E)(a:E):sweep d (C a)=C (d a):=by
 ext i
 rw[sweep_coeff,coeff_C,coeff_C,coeff_C]
 split_ifs<;>simp_all

theorem sweep_X(d:Derivation ℤ E E):sweep d Polynomial.X= -1:=by
 ext i
 rw[sweep_coeff]
 cases i<;>simp[coeff_X,coeff_one]
 split<;>simp

theorem sweep_degree(d:Derivation ℤ E E)(A:Polynomial E):
  (sweep d A).natDegree≤A.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro i hi
 rw[sweep_coeff,coeff_eq_zero_of_natDegree_lt hi,
  coeff_eq_zero_of_natDegree_lt (show A.natDegree< i+1 by omega),map_zero,mul_zero,sub_zero]

theorem sweep_last(d:Derivation ℤ E E)(A:Polynomial E):
  (sweep d A).coeff A.natDegree=d A.leadingCoeff:=by
 rw[sweep_coeff,coeff_eq_zero_of_natDegree_lt (lt_add_one A.natDegree),mul_zero,sub_zero]
 rfl

def Horizontal(d:Derivation ℤ E E)(n:ℕ)(A:Polynomial E):=
 Polynomial.X^n∣sweep d A

namespace Horizontal

theorem of_zero(h:sweep d A=0):Horizontal d n A:=by rw[Horizontal,h];exact dvd_zero _

theorem mono(h:Horizontal d n A)(hm:m≤n):Horizontal d m A:=
 (pow_dvd_pow _ hm).trans h

theorem add(h:Horizontal d n A)(h':Horizontal d n B):Horizontal d n (A+B):=by
 rw[Horizontal,map_add];exact dvd_add h h'

theorem sub(h:Horizontal d n A)(h':Horizontal d n B):Horizontal d n (A-B):=by
 rw[Horizontal,map_sub];exact dvd_sub h h'

theorem mul(h:Horizontal d n A)(h':Horizontal d n B):Horizontal d n (A*B):=by
 rw[Horizontal,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
 exact dvd_add (dvd_mul_of_dvd_right h' _) (dvd_mul_of_dvd_right h _)

theorem drop(h:Polynomial.X^(n+1)∣A):Horizontal d n A:=by
 rw[Horizontal,Polynomial.X_pow_dvd_iff]
 rw[Polynomial.X_pow_dvd_iff] at h
 intro i hi
 rw[sweep_coeff,h i (by omega),h (i+1) (by omega),map_zero,mul_zero,sub_zero]

theorem recurrence:Horizontal d n A↔
  ∀i<n,d (A.coeff i)=(i+1:E)*A.coeff (i+1):=by
 simp only[Horizontal,Polynomial.X_pow_dvd_iff,sweep_coeff,sub_eq_zero]

theorem extend_order(h:Horizontal d n A)(h₀:A.coeff 0=0)
  (hc:∀i<n,(i+1:E)≠0):Polynomial.X^(n+1)∣A:=by
 apply Polynomial.X_pow_dvd_iff.mpr
 intro i hi
 induction i with
 | zero=>exact h₀
 | succ i ih=>
  exact(mul_eq_zero.mp (((recurrence.mp h _ (by omega)).symm).trans
   (by rw[ih (by omega),map_zero]))).resolve_left (hc i (by omega))

end Horizontal
end Aster71
end
end

/- AsterHorizontal71 -/
section
/-! A single singular shifted determinant on an invariant component
already produces a coprime rational trajectory. Differentiating the
rectangular kernel replaces a separate Wronskian criterion. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial
open scoped Classical

variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {a b k m n x:ℕ}{A B P Q V W:Polynomial E}

theorem square_primitive(h:Approx V W k b A B)
  (hv:¬ Polynomial.X∣V)(hw:¬ Polynomial.X∣W):
  ∃x,k≤x∧x<b∧Nonempty (Primitive V W k x (2*x+2)):=by
 obtain⟨hl,hm⟩:=h.nonzero hv hw
 obtain⟨L,P,Q,hL,hP,hQ,hcop,rfl,rfl⟩:=coprime_pair hl hm
 obtain⟨_,ha,hb,hc⟩:=h
 rw[natDegree_mul hL hP] at ha
 rw[natDegree_mul hL hQ] at hb
 let x:=max (P.natDegree-k) (Q.natDegree+k)
 have hx:x=max (P.natDegree-k) (Q.natDegree+k):=rfl
 refine⟨x,by omega,by omega,⟨⟨P,Q,hP,hQ,hcop,by omega,by omega,by omega,?_⟩⟩⟩
 apply order_cancel_degree hL (by omega:L.natDegree+(2*x+2)≤2*b)
 rwa[show L*(V*P+W*Q)=V*(L*P)+W*(L*Q) by ring]

namespace Primitive
variable(p:Primitive V W k x (2*x+2))

theorem scalar_sweep(hv:¬ Polynomial.X∣V)
  (h₁:Horizontal d (2*x+1) V)(h₂:Horizontal d (2*x+1) W):
  ∃z:E,sweep d p.A=C z*p.A∧sweep d p.B=C z*p.B:=by
 obtain⟨L,hL,hA,hB⟩:=(p.kernel (L:=sweep d p.A) (M:=sweep d p.B) (k:=1)
  hv (by omega) Dp).mp (by
   refine⟨(sweep_degree _ _).trans_lt (Nat.lt_succ_of_le p.capA),
    (Nat.add_le_add_right (sweep_degree _ _) _).trans_lt (Nat.lt_succ_of_le p.capB),?_⟩
   have hh:=Horizontal.drop (d:=d) (n:=2*x+1) p.contact
   have hh':=dvd_add (dvd_mul_of_dvd_right h₁ p.A) (dvd_mul_of_dvd_right h₂ p.B)
   have ht:=dvd_sub hh hh'
   rw[map_add,Derivation.leibniz,Derivation.leibniz] at ht
   simp only[smul_eq_mul] at ht
   convert ht using 1
   ring)
 have he:=eq_C_of_natDegree_eq_zero (show L.natDegree=0 by omega)
 exact⟨L.coeff 0,by rw[←he,hA],by rw[←he,hB]⟩

include p in
theorem normalized(hv:¬ Polynomial.X∣V)
  (h₁:Horizontal d (2*x+1) V)(h₂:Horizontal d (2*x+1) W):
  ∃q:Primitive V W k x (2*x+2),sweep d q.A=0∧sweep d q.B=0:=by
 obtain⟨z,hA,hB⟩:=p.scalar_sweep hv h₁ h₂
 let a:=p.A.leadingCoeff
 have ha:a≠0:=leadingCoeff_ne_zero.mpr p.nonzeroA
 have h₀:d a=z*a:=by
  rw[show a=p.A.leadingCoeff from rfl,←sweep_last,hA,coeff_C_mul]
  rfl
 have hi:d a⁻¹+a⁻¹*z=0:=by
  have ht:=d.leibniz a a⁻¹
  rw[mul_inv_cancel₀ ha,Derivation.map_one_eq_zero,h₀,smul_eq_mul,smul_eq_mul] at ht
  apply mul_left_cancel₀ ha
  rw[mul_zero]
  linear_combination -ht
 have norm {T:Polynomial E} (hT:sweep d T=C z*T):
   sweep d (C a⁻¹*T)=0:=by
  rw[Derivation.leibniz,hT,sweep_C,smul_eq_mul,smul_eq_mul]
  calc
   _=C (d a⁻¹+a⁻¹*z)*T:=by rw[map_add,map_mul];ring
   _=0:=by rw[hi,map_zero,zero_mul]
 have he:C a⁻¹*C a=1:=by rw[←map_mul,inv_mul_cancel₀ ha,map_one]
 have hu:C a⁻¹≠(0:Polynomial E):=left_ne_zero_of_mul_eq_one he
 have hcop:IsCoprime (C a⁻¹*p.A) (C a⁻¹*p.B):=by
  obtain⟨L,M,h⟩:=p.gcd
  refine⟨C a*L,C a*M,?_⟩
  calc
   _=(C a⁻¹*C a)*(L*p.A+M*p.B):=by ring
   _=1:=by rw[he,h,one_mul]
 have hd (T:Polynomial E):(C a⁻¹*T).natDegree=T.natDegree:=
  natDegree_C_mul (inv_ne_zero ha)
 refine⟨⟨_,_,mul_ne_zero hu p.nonzeroA,mul_ne_zero hu p.nonzeroB,hcop,
  (hd _).trans_le p.capA,by rw[hd];exact p.capB,by rw[hd,hd];exact p.full,?_⟩,
  norm hA,norm hB⟩
 rw[show V*(C a⁻¹*p.A)+W*(C a⁻¹*p.B)=C a⁻¹*(V*p.A+W*p.B) by ring]
 exact dvd_mul_of_dvd_right p.contact _

end Primitive
end Aster71
end
end

/- AsterCenter71 -/
section
/-! Horizontal Taylor polynomials are translates of polynomials over the
constant field. In degree below the characteristic, specialization at
the moving center is injective on such polynomials. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial
open scoped Classical

variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {a b k m n x:ℕ}{A B P Q V W:Polynomial E}

variable{u:E}

def coeffDer(d:Derivation ℤ E E):Derivation ℤ (Polynomial E) (Polynomial E):=
 PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs

theorem coeffDer_coeff(d:Derivation ℤ E E)(P:Polynomial E)(i:ℕ):
  (coeffDer d P).coeff i=d (P.coeff i):=rfl

theorem coeffDer_C(d:Derivation ℤ E E)(a:E):
  coeffDer d (C a)=C (d a):=by
 ext i;rw[coeffDer_coeff,coeff_C,coeff_C];split<;>simp

theorem translate_sweep(hu:d u=1)(P:Polynomial E):
  sweep d (taylor u P)=taylor u (coeffDer d P):=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add _ p q,map_add,hp,hq,map_add,map_add]
 | monomial n a=>
  induction n with
  | zero=>
   rw[←C_mul_X_pow_eq_monomial,pow_zero,mul_one,taylor_C,sweep_C,coeffDer_C,taylor_C]
  | succ n ih=>
   have hX:coeffDer d Polynomial.X=0:=by
    ext i;rw[coeffDer_coeff,coeff_X];split<;>simp
   rw[mono_next,taylor_mul,Derivation.leibniz,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,ih,hX,
    taylor_X,map_add _ Polynomial.X,sweep_X,sweep_C,hu,map_one,neg_add_cancel,
    mul_zero,zero_add,mul_zero,zero_add,taylor_mul,taylor_X]

theorem sweep_back(hu:d u=1)(hp:sweep d P=0):
  coeffDer d (taylor (-u) P)=0:=by
 have hh:=translate_sweep hu (taylor (-u) P)
 rw[taylor_taylor,add_neg_cancel,taylor_zero,hp] at hh
 have he:=congrArg (taylor (-u)) hh.symm
 rwa[taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at he

theorem const_zero(hu:d u=1)(hp:coeffDer d P=0)
  (hc:∀i<P.natDegree,(i+1:E)≠0)(he:eval u P=0):P=0:=by
 have hh:Horizontal d P.natDegree (taylor u P):=
  Horizontal.of_zero (by rw[translate_sweep hu,hp,map_zero])
 have h0:(taylor u P).coeff 0=0:=by rw[coeff_zero_eq_eval_zero,taylor_eval,zero_add,he]
 have hs:(taylor u P).natDegree<P.natDegree+1:=by rw[natDegree_taylor];omega
 have h:=small_power hs (hh.extend_order h0 hc)
 have he:=congrArg (taylor (-u)) h
 rwa[taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at he

theorem coeffDer_map(φ:F →+* E)(hd:∀x,d (φ x)=0)(p:Polynomial F):
  coeffDer d (p.map φ)=0:=by
 ext i;rw[coeffDer_coeff,coeff_map,hd,coeff_zero]

end Aster71
end
end

/- AsterFreshBase71 -/
section
/-! Derivations in the two rational function fields. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

def NaturalDeriv(k:Type)[Field k][Algebra (Polynomial k) E]
  (d:Derivation ℤ E E):=
 ∀p:Polynomial k,d (algebraMap (Polynomial k) E p)=algebraMap (Polynomial k) E (derivative p)

theorem fractions_field(k E:Type)[Field k][Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E]:Fractions (algebraMap (Polynomial k) E):=by
 intro z
 obtain⟨p,q,hq,h⟩:=IsFractionRing.div_surjective (Polynomial k) z
 have hn:algebraMap (Polynomial k) E q≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr (nonZeroDivisors.ne_zero hq)
 exact⟨p,q,hn,(div_eq_iff hn).mp h⟩

theorem natural_exists(k E:Type)[Field k][Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E]:∃d:Derivation ℤ E E,NaturalDeriv k d:=by
 let D:Derivation ℤ (Polynomial k) (Polynomial k):=derivative'.restrictScalars ℤ
 apply(fractions_field k E).extend (D:=D)
 intro f hf
 have h0:=IsFractionRing.injective (Polynomial k) E
  ((RingHom.mem_ker.mp hf).trans (map_zero _).symm)
 rw[h0,map_zero]
 exact zero_mem _

theorem NaturalDeriv.var(h:NaturalDeriv k d):d (ν Polynomial.X)=1:=by
 rw[h,derivative_X,map_one]

theorem NaturalDeriv.constant(h:NaturalDeriv k d)(a:k):
  d (lifted E a)=0:=by
 change d (ν (C a))=0
 rw[h,derivative_C,map_zero]

variable[Algebra k F]

def freshMap(k E F H:Type)[Field k][Field E][Field F][Field H]
  [Algebra k F][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  [Algebra (Polynomial F) H][IsFractionRing (Polynomial F) H]:E →+* H:=
 IsFractionRing.lift (g:=(algebraMap (Polynomial F) H).comp (mapRingHom (algebraMap k F)))
  ((IsFractionRing.injective ..).comp (Polynomial.map_injective _ (algebraMap k F).injective))

theorem freshMap_apply(p:Polynomial k):
  freshMap k E F H (ν p)=κ (p.map (algebraMap k F)):=
 IsFractionRing.lift_algebraMap _ p

variable[Algebra E H]

theorem Fresh.deriv(h:Fresh k F E H)
  (he:NaturalDeriv k d)(hf:NaturalDeriv F δ)(a:E):
  δ (algebraMap E H a)=algebraMap E H (d a):=by
 let f:=algebraMap E H
 have hp (p:Polynomial k):δ (f (ν p))=f (d (ν p)):=by
  unfold f
  rw[he,h,h,hf,derivative_map]
 obtain⟨p,q,hq,h'⟩:=fractions_field k E a
 apply mul_left_cancel₀ ((map_ne_zero_iff f f.injective).mpr hq)
 have hh:=hp p
 rw[h',map_mul,Derivation.leibniz,Derivation.leibniz,hp q,map_add,
  smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,map_mul,map_mul] at hh
 exact add_left_cancel hh

end Aster71
end
end

/- AsterSpecial71 -/
section
/-! Specialization of regular rational functions from the independent center. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical Pointwise

variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}

variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}{a b:H}
 {σ:Type}{φ:MvPolynomial σ E →+* F}{ψ:MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

def Same(v x:F)(a:H):=
 ∃p q:Polynomial F,eval v q≠0∧eval v p=x*eval v q∧κ p=a*κ q

theorem Same.add(h:Same v x a)(g:Same v y b):Same v (x+y) (a+b):=by
 obtain⟨p,q,hq,hp,hp'⟩:=h
 obtain⟨r,s,hs,hr,hr'⟩:=g
 refine⟨p*s+q*r,q*s,by rw[eval_mul];exact mul_ne_zero hq hs,?_,?_⟩
 · rw[eval_add,eval_mul,eval_mul,eval_mul,hp,hr];ring
 · rw[map_add,map_mul,map_mul,map_mul,hp',hr'];ring

theorem Same.mul(h:Same v x a)(g:Same v y b):Same v (x*y) (a*b):=by
 obtain⟨p,q,hq,hp,hp'⟩:=h
 obtain⟨r,s,hs,hr,hr'⟩:=g
 refine⟨p*r,q*s,by rw[eval_mul];exact mul_ne_zero hq hs,?_,?_⟩
 · rw[eval_mul,eval_mul,hp,hr];ring
 · rw[map_mul,map_mul,hp',hr'];ring

theorem Same.zero(h:Same v x a)(ha:a=0):x=0:=by
 subst a
 obtain⟨p,q,hq,hp,hp'⟩:=h
 rw[zero_mul] at hp'
 have he:=(map_eq_zero_iff κ (IsFractionRing.injective ..)).mp hp'
 rw[he,eval_zero] at hp
 exact(mul_eq_zero.mp hp.symm).resolve_right hq

theorem same_map(ρ:E →+* F)[Algebra k F]
  (hc:∀a:k,ρ (lifted E a)=algebraMap k F a)
  (p:Polynomial k):
  eval (ρ (ν Polynomial.X)) (p.map (algebraMap k F))=ρ (ν p):=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
  rw[Polynomial.map_add,eval_add,hp,hq,map_add,map_add]
 | monomial n a=>
  rw[←C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,
   map_X,eval_mul,eval_C,eval_X_pow,map_mul,map_mul,map_pow,map_pow,←hc]
  rfl

variable[Algebra k F][Algebra E H]

theorem Fresh.same(h:Fresh k F E H)(ρ:E →+* F)
  (hc:∀a:k,ρ (lifted E a)=algebraMap k F a)(w:E):
  Same (ρ (ν Polynomial.X)) (ρ w) (algebraMap E H w):=by
 obtain⟨p,q,hq,he⟩:=fractions_field k E w
 refine⟨p.map (algebraMap k F),q.map (algebraMap k F),?_,?_,?_⟩
 · rw[same_map ρ hc]
   exact(map_ne_zero_iff _ ρ.injective).mpr hq
 · rw[same_map ρ hc,same_map ρ hc,he,map_mul]
 · rw[←h,←h,he,map_mul]

theorem same_polynomial(hc:∀a,Same v (φ (MvPolynomial.C a)) (ψ (MvPolynomial.C a)))
  (hv:∀i,Same v (φ (MvPolynomial.X i)) (ψ (MvPolynomial.X i)))(p:MvPolynomial σ E):
  Same v (φ p) (ψ p):=by
 induction p using MvPolynomial.induction_on with
 | C a=>exact hc a
 | add _ _ h g=>rw[map_add,map_add];exact h.add g
 | mul_X _ i h=>rw[map_mul,map_mul];exact h.mul (hv i)

theorem same_prime(hc:∀a,Same v (φ (MvPolynomial.C a)) (ψ (MvPolynomial.C a)))
  (hv:∀i,Same v (φ (MvPolynomial.X i)) (ψ (MvPolynomial.X i))):
  RingHom.ker ψ≤RingHom.ker φ:=
 fun p hp=>(same_polynomial hc hv p).zero hp

end Aster71
end
end

/- AsterMinor71 -/
section
/-! A common multiplier for all complementary minors of a shifted pair. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical

variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r c s:ℕ}{w:σ→ℕ}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}

theorem price_pad{I:Type} [Fintype I][DecidableEq I]
  {M:Matrix I I (MvPolynomial σ E)}{l q:ℕ}
  (u v h:I→ℕ)
  (hh:∀i j,Priced w c (h i) (u i) (v j) (M i j))
  (hu:l+(∑i,u i)≤r + ∑i,v i)(ht:(∑i,h i)≤q)
  (hD:WeightCap w c D):
  WeightCap w (r*c+q) (D^l*M.det):=by
 rw[det_apply',mul_sum]
 refine WeightCap.sum fun π _=> ?_
 rw[←map_intCast (MvPolynomial.C (σ:=σ) (R:=E)),mul_left_comm]
 refine WeightCap.scal ?_ _
 by_cases he: ∏i,M (π i) i=0
 · rw[he,mul_zero]
   exact WeightCap.zero
 have hc (i:I):=hh (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
 apply((hD.pow l).mul (WeightCap.prod (fun i _=>(hc i).2))).mono
 rw[sum_add_distrib,←sum_mul,Equiv.sum_comp π h,←add_assoc,←add_mul]
 refine Nat.add_le_add (Nat.mul_le_mul_right c ?_) ht
 have hu':l+((∑i,(u (π i)-v i))+(∑i,v i))≤r + ∑i,v i:=by
  rw[←sum_add_distrib]
  simp_rw [fun i=>Nat.sub_add_cancel (hc i).1]
  rwa[Equiv.sum_comp π u]
 omega

def chooseRows(E:Type)[CommRing E](f:Fin k→ Col a b):=
 (1:Matrix (Col a b) (Col a b) E).submatrix f id

theorem chooseRows_map{R S:Type} [CommRing R][CommRing S]
  (η:R →+* S)(f:Fin k→ Col a b):
  (chooseRows R f).map η=chooseRows S f:=by
 ext i j:1
 simp[chooseRows,Matrix.one_apply]

theorem chooseRows_mul{R:Type} [CommRing R]
  (f:Fin k→ Col a b)(M:Matrix (Col a b) (Fin k) R):
  (chooseRows R f)*M=M.submatrix f id:=by
 ext i j:1
 change ((1:Matrix (Col a b) (Col a b) R)*M) (f i) j=M (f i) j
 exact congrArg (fun N:Matrix (Col a b) (Fin k) R=>N (f i) j) (Matrix.one_mul M)

theorem chooseRows_scale{R:Type} [CommRing R](e:(Fin m ⊕ Fin k) ≃ Col a b)
  (D:R)(P Q:Polynomial R)(f:Fin k→ Col a b):
  D^baseWeight a b*stackDet e (tableau P Q a b m) (chooseRows R f) =
  D^(∑i,index (f i))*stackDet e (panel D P Q a b m) (chooseRows R f):=by
 let g:Fin m ⊕ Fin k→R:=Sum.elim (fun _=>1) (fun i=>D^index (f i))
 let h:Fin m ⊕ Fin k→R:=fun i=>D^index (e i)
 have hg:D^(∑i,index (f i))= ∏i,g i:=by
  simp[g,Fintype.prod_sum_type,prod_pow_eq_pow_sum]
 have hh:D^baseWeight a b= ∏i,h i:=by
  unfold h baseWeight
  rw[prod_pow_eq_pow_sum,Equiv.sum_comp e index]
 rw[hh,hg,stackDet,stackDet,←det_mul_row,←det_mul_column]
 congr 1
 ext i j
 cases i with
 | inl i=>
  change D^index (e j)*shiftRow P Q i (e j)=1*(D^index (e j)*shiftRow P Q i (e j))
  rw[one_mul]
 | inr i=>
  change D^index (e j)*chooseRows R f i (e j)=D^index (f i)*chooseRows R f i (e j)
  simp only[chooseRows,submatrix_apply,id_eq,Matrix.one_apply]
  split_ifs with he
  · rw[he]
  · rw[mul_zero,mul_zero]

theorem Budget.minor(h:Budget w c s n P Q)(hD:WeightCap w c D)
  (e:(Fin m ⊕ Fin k) ≃ Col a b)(f:Fin k→ Col a b)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (hf:(∑i,index (f i))≤tailWeight t k):
  WeightCap w (tariff d x k t*c+m*s)
   (D^(tailWeight t k - ∑i,index (f i)) *
    stackDet e (tableau P Q a b m) (chooseRows _ f)):=by
 let L:Fin m ⊕ Fin k→ℕ:=Sum.elim Fin.val (fun i=>index (f i))
 let J:Fin m ⊕ Fin k→ℕ:=Sum.elim (fun _=>s) (fun _=>0)
 refine price_pad L (fun i=>index (e i)) J ?_ ?_ ?_ hD
 · rintro (i|i) j
   · exact h.row (i.isLt.trans_le hn) (e j)
   · change Priced w c 0 (index (f i)) (index (e j)) (chooseRows _ f i (e j))
     simp only[chooseRows,submatrix_apply,id_eq,Matrix.one_apply]
     split_ifs with he
     · rw[he]
       exact fun _=>⟨le_rfl,WeightCap.one.mono (Nat.zero_le _)⟩
     · exact fun h=>(h rfl).elim
 · rw[Equiv.sum_comp e index,Fintype.sum_sum_type]
   change _+(ladder m+(∑i,index (f i)))≤_+baseWeight a b
   have:=price_identity ha hb hm hd t
   omega
 · simp[J,Fintype.sum_sum_type]

end Aster71
end
end

/- AsterPlate71 -/
section
/-! All rectangular completions share the same normalization of their output. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical

variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r c s:ℕ}{w:σ→ℕ}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}

theorem shift_limit(ha:A.natDegree≤t)(hb:B.natDegree≤t)
  {f:Fin k→ Col a b}(hf:tailWeight t k<(∑i,index (f i))):
  (chooseRows F f*shifts A B a b k).det=0:=by
 rw[chooseRows_mul,det_apply']
 refine sum_eq_zero fun π _=> ?_
 suffices H: ∏i,(shifts A B a b k) (f (π i)) i=0 from (mul_eq_zero_of_right _ H)
 by_contra he
 have hi (i:Fin k):index (f (π i))≤t+i.val:=by
  have hn:=prod_ne_zero_iff.mp he i (mem_univ i)
  by_contra! h
  apply hn
  cases hj:f (π i) with
  | inl j=>
   rw[hj] at h
   change (A*Polynomial.X^i.val).coeff j=0
   exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
    (by rw[natDegree_X_pow];exact(Nat.add_le_add_right ha _).trans_lt h))
  | inr j=>
   rw[hj] at h
   change (B*Polynomial.X^i.val).coeff j=0
   exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
    (by rw[natDegree_X_pow];exact(Nat.add_le_add_right hb _).trans_lt h))
 apply hf.not_ge
 have h:=sum_le_sum (s:=univ) (fun i _=>hi i)
 rw[Equiv.sum_comp π (fun i=>index (f i)),sum_add_distrib] at h
 simpa only[sum_const,card_univ,Fintype.card_fin,smul_eq_mul,tailWeight,ladder] using h

def Fits(φ:MvPolynomial σ E →+* F)(w:σ→ℕ)(m:ℕ)(v:F):=
 ∃g,WeightCap w m g∧φ g=v

theorem Fits.zero:Fits φ w m 0:=⟨0,WeightCap.zero,map_zero _⟩

theorem Fits.sum{ι:Type}{S:Finset ι}{v:ι→F}
  (h:∀i∈S,Fits φ w m (v i)):Fits φ w m (∑i∈S,v i):=by
 choose! g hc he using h
 exact⟨_,WeightCap.sum hc,by rw[map_sum];exact sum_congr rfl he⟩

theorem Fits.scal{v:F}(h:Fits φ w m v)(hc:∀y,φ (MvPolynomial.C y)=ρ y)
  (z:E):Fits φ w m (ρ z*v):=by
 obtain⟨g,hg,rfl⟩:=h
 exact⟨_,hg.scal z,by rw[map_mul,hc]⟩

namespace Common
variable(H:Common φ ρ e D P Q A B)
include H

theorem minor(h:Budget w c s n P Q)(hD:WeightCap w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (f:Fin k→ Col a b):
  Fits φ w (tariff d x k (x+d)*c+m*s)
   (((φ D)^baseWeight a b)⁻¹*((φ D)^tailWeight (x+d) k *
    φ (stackDet e (panel D P Q a b m) (chooseRows _ f)))):=by
 rcases le_or_gt (∑i,index (f i)) (tailWeight (x+d) k) with hf|hf
 · refine⟨_,h.minor hD e f ha hb hm hd hn hf,?_⟩
   apply mul_left_cancel₀ (pow_ne_zero (baseWeight a b) H.unit)
   rw[mul_inv_cancel_left₀ (pow_ne_zero _ H.unit)]
   rw[←map_pow,←map_mul,←map_pow,←map_mul]
   apply congrArg φ
   rw[mul_left_comm,chooseRows_scale,←mul_assoc,←pow_add,Nat.sub_add_cancel hf]
 have hc:=H.mul (chooseRows E f)
 rw[chooseRows_map,chooseRows_map,shift_limit (A:=A) (B:=B)
  (by have:=H.capA;omega) (by have:=H.capB;omega) hf,mul_zero] at hc
 rw[hc,mul_zero,mul_zero]
 exact Fits.zero

theorem all(h:Budget w c s n P Q)(hD:WeightCap w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (N:Matrix (Fin k) (Col a b) E):
  Fits φ w (tariff d x k (x+d)*c+m*s)
   ((((φ D)^baseWeight a b)⁻¹*(φ D)^tailWeight (x+d) k*H.c) *
    (N.map ρ*shifts A B a b k).det):=by
 rw[mul_assoc,mul_assoc,←H.mul,←Matrix.mul_one (N.map MvPolynomial.C),
  stack_sum,map_sum,mul_sum,mul_sum]
 refine Fits.sum fun f _=> ?_
 have hh:=(H.minor h hD ha hb hm hd hn f).scal H.coeff (∏i,N i (f i))
 rw[map_mul,map_prod]
 simp_rw [Matrix.map_apply,H.coeff]
 rw[map_prod] at hh
 rw[mul_left_comm ((φ D)^tailWeight (x+d) k),mul_left_comm (((φ D)^baseWeight a b)⁻¹)]
 exact hh

end Common
end Aster71
end
end

/- AsterVander71 -/
section
/-! Distinct evaluations recover degree-k products in the two blocks independently. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical

variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r c s:ℕ}{w:σ→ℕ}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}

def readRow(u:Fin k→E)(y:Fin k→Bool)(a b:ℕ):Matrix (Fin k) (Col a b) E:=
 Matrix.of fun i j=>eval (u i) (pairColumns (if y i then 1 else 0) (if y i then 0 else 1) j)

theorem readRow_mul(ha:A.natDegree+k≤a)(hb:B.natDegree+k≤b)
  (u:Fin k→E)(y:Fin k→Bool)(ρ:E →+* F)(i j:Fin k):
  ((readRow u y a b).map ρ*shifts A B a b k) i j =
   eval (ρ (u i)) (if y i then A else B)*ρ (u i^j.val):=by
 let U:Polynomial F:=if y i then 1 else 0
 let V:Polynomial F:=if y i then 0 else 1
 let L:=fun i:Fin k=>leval (ρ (u i))
 have hrow (l:Col a b):
   (readRow u y a b).map ρ i l=completion U V L a b i l:=by
  change ρ (eval (u i) (pairColumns _ _ l))=eval (ρ (u i)) (pairColumns U V l)
  cases l<;>cases hy:y i<;>simp[pairColumns,U,V,hy]
 rw[Matrix.mul_apply]
 simp_rw [hrow]
 rw[←Matrix.mul_apply,completion_mul A B U V L ha hb i j]
 change eval _ _=_
 cases hy:y i<;>simp[U,V,hy]

theorem readRow_det(ha:A.natDegree+k≤a)(hb:B.natDegree+k≤b)
  (u:Fin k→E)(y:Fin k→Bool)(ρ:E →+* F):
  ((readRow u y a b).map ρ*shifts A B a b k).det =
   (∏i,eval (ρ (u i)) (if y i then A else B))*ρ (vandermonde u).det:=by
 rw[RingHom.map_det,←det_mul_column]
 congr 1
 ext i j
 exact readRow_mul ha hb u y ρ i j

theorem Common.evals(H:Common φ ρ e D P Q A B)
  (h:Budget w c s n P Q)(hD:WeightCap w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (u:Fin k→E)(hu:Function.Injective u)(y:Fin k→Bool):
  Fits φ w (tariff d x k (x+d)*c+m*s)
   ((((φ D)^baseWeight a b)⁻¹*(φ D)^tailWeight (x+d) k*H.c) *
    ∏i,eval (ρ (u i)) (if y i then A else B)):=by
 have hh:=(H.all h hD ha hb hm hd hn (readRow u y a b)).scal H.coeff
  (vandermonde u).det⁻¹
 rw[readRow_det H.capA H.capB,map_inv₀,←mul_assoc _ _ (ρ (vandermonde u).det),
  mul_left_comm,inv_mul_cancel₀
   ((map_ne_zero_iff _ ρ.injective).mpr (det_vandermonde_ne_zero_iff.mpr hu)),mul_one] at hh
 exact hh

end Aster71
end
end

end
end
end
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterInterpolate71 -/
section
/-! Finite exceptional sets do not affect coefficient extraction over an infinite field. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical

variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r c s:ℕ}{w:σ→ℕ}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}

theorem vander_eval(ρ:E →+* F)(u:Fin k→E)(h:A.natDegree<k):
  (vandermonde u).map ρ *ᵥ toFn k A=fun i=>eval (ρ (u i)) A:=by
 funext i
 have he:=functional_sum (leval (ρ (u i))) 1 (toFn k A)
 rw[ofFn_comp_toFn_eq_id_of_natDegree_lt h,one_mul] at he
 refine Eq.trans ?_ he
 unfold mulVec dotProduct
 refine sum_congr rfl fun j _=> ?_
 change ρ (u i^j.val)*_=eval _ _*_
 rw[one_mul,eval_X_pow,map_pow]

theorem Fits.coeff_of_eval[Infinite E](hc:∀y,φ (MvPolynomial.C y)=ρ y)
  (S:Set E)(hS:S.Finite)(v:F)(w:σ→ℕ)(m:ℕ)
  (h:∀z∉S,Fits φ w m (v*eval (ρ z) A))(l:ℕ):
  Fits φ w m (v*A.coeff l):=by
 let k:=A.natDegree+1
 let e:=hS.infinite_compl.natEmbedding _
 let u:=fun i:Fin k=>(e i.val).val
 have hu:Function.Injective u:=
  fun _ _ h=>Fin.ext (e.injective (Subtype.ext h))
 have hv:=nonsing_inv_mul (vandermonde u)
  (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hu))
 have hI:=congrArg (fun M:Matrix (Fin k) (Fin k) E=>M.map ρ) hv
 rw[Matrix.map_mul,Matrix.map_one] at hI<;>try simp
 have he:((vandermonde u)⁻¹).map ρ *ᵥ (fun i=>eval (ρ (u i)) A)=toFn k A:=by
  rw[←vander_eval ρ u (show A.natDegree<k from Nat.lt_succ_self _),
   mulVec_mulVec,hI,one_mulVec]
 by_cases hl:l<k
 · change Fits φ w m (v*toFn k A ⟨l,hl⟩)
   rw[←he,mulVec,dotProduct,mul_sum]
   refine Fits.sum fun i _=> ?_
   rw[Matrix.map_apply,mul_left_comm]
   exact(h (u i) (e i.val).property).scal hc _
 rw[coeff_eq_zero_of_natDegree_lt (by unfold k at hl;omega),mul_zero]
 exact Fits.zero

end Aster71
end
end

/- AsterBlock71 -/
section
/-! Independent extraction across all columns gives one multiplier for all degree-k products. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical

variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r c s:ℕ}{w:σ→ℕ}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}

theorem Fits.prod_coeff[Infinite E](hc:∀y,φ (MvPolynomial.C y)=ρ y)
  (p:Fin k→ Polynomial F)(v:F)
  (h:∀u:Fin k→E,Function.Injective u →
   Fits φ w m (v * ∏i,eval (ρ (u i)) (p i))) (l:Fin k→ℕ):
  Fits φ w m (v * ∏i,(p i).coeff (l i)):=by
 let g:=fun (s:Finset (Fin k)) (u:Fin k→E) (i:Fin k)=>
  if i∈s then (p i).coeff (l i) else eval (ρ (u i)) (p i)
 have hS (s:Finset (Fin k)) (u:Fin k→E) (hu:∀i∉s, ∀j∉s,u i=u j→i=j):
   Fits φ w m (v * ∏i,g s u i):=by
  induction s using Finset.induction_on generalizing u with
  | empty=>
   simpa[g] using h u (fun i j hh=>hu i (by simp) j (by simp) hh)
  | @insert i s hi ih=>
   rw[←prod_erase_mul _ _ (mem_univ i),←mul_assoc,show g (insert i s) u i=_ from
    if_pos (mem_insert_self i s)]
   refine Fits.coeff_of_eval hc (Set.range u) (Set.finite_range _) _ _ _ ?_ _
   intro z hz
   let u':=Function.update u i z
   have hu':∀a∉s, ∀b∉s,u' a=u' b→a=b:=by
    intro a ha b hb he
    by_cases ha':a=i
    · subst a
      by_contra hb'
      simp only[u',Function.update_self,Function.update_of_ne (Ne.symm hb')] at he
      exact hz ⟨b,he.symm⟩
    by_cases hb':b=i
    · subst b
      simp only[u',Function.update_self,Function.update_of_ne ha'] at he
      exact(hz ⟨a,he⟩).elim
    apply hu a (by simp[ha,ha']) b (by simp[hb,hb'])
    simpa[u',ha',hb'] using he
   have hv:=ih u' hu'
   have he:(∏j∈univ.erase i,g s u' j) =
     ∏j∈univ.erase i,g (insert i s) u j:=by
    apply prod_congr rfl
    intro j hj
    simp[g,u',(mem_erase.mp hj).1]
   rw[←prod_erase_mul _ _ (mem_univ i),he,←mul_assoc] at hv
   simpa only[g,u',if_neg hi,Function.update_self] using hv
 simpa[g] using hS univ (fun _=>0) (by simp)

theorem Common.block[Infinite E](H:Common φ ρ e D P Q A B)
  (h:Budget w c s n P Q)(hD:WeightCap w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n):
  ∃v:F,v≠0∧ ∀(y:Fin k→Bool) (l:Fin k→ℕ),
   Fits φ w (tariff d x k (x+d)*c+m*s)
    (v * ∏i,(if y i then A else B).coeff (l i)):=by
 refine⟨(((φ D)^baseWeight a b)⁻¹*(φ D)^tailWeight (x+d) k*H.c),
  mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ H.unit))
   (pow_ne_zero _ H.unit)) H.ne,fun y l=> ?_⟩
 exact Fits.prod_coeff H.coeff (fun i=>if y i then A else B) _
  (fun u hu=>H.evals h hD ha hb hm hd hn u hu y) l

end Aster71
end
end

/- AsterTangent71 -/
section
/-! Effective tests for invariance of a surface on a regular branch. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

local notation "Coord" => Fin 4
variable{E:Type} [Field E]{n p:ℕ}
 {P:Ideal (MvPolynomial Coord E)}{H F Q:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

theorem Still.divide{R:Type} [CommRing R]{P:Ideal R}{D:Derivation ℤ R R}
  {f g:R}(hp:P.IsPrime)(h:Still D P n (f*g))(hg:g∉P):
  Still D P n f:=by
 intro i hi
 induction i using Nat.strong_induction_on with
 | ind i ih=>
  have hh:Still D P i f:=fun j hj=>ih j hj (hj.trans hi)
  have h₁:=P.sub_mem (h i hi) (hh.leading g)
  rw[sub_sub_cancel] at h₁
  exact(hp.mem_or_mem h₁).resolve_right hg

open UniqueFactorizationMonoid in
theorem prime_at{R:Type} [CommRing R][UniqueFactorizationMonoid R]
  {P:Ideal R}(hp:P.IsPrime){f:R}(hf:f∈P)(hne:f≠0):
  ∃g∈P,Prime g∧g∣f:=by
 have ha:(factors f).prod∈P:=by
  obtain⟨u:Rˣ,hu:(factors f).prod*u=f⟩:=factors_prod hne
  rwa[←hu,Ideal.mul_unit_mem_iff_mem _ u.isUnit] at hf
 obtain⟨q,h₁,h₂⟩:=(hp.multiset_prod_mem_iff_exists_mem _).mp ha
 exact⟨q,h₂,prime_of_factor _ h₁,dvd_of_mem_factors h₁⟩

theorem regular_factor(hp:P.IsPrime)(h:H∈P)
  (h':pderiv 3 H∉P)(he:Still D P n H):
  ∃Q∈P,Prime Q∧Q∣H∧pderiv 3 Q∉P∧Still D P n Q:=by
 have hz:H≠0:=by rintro rfl;exact h' (by simp)
 obtain⟨Q,hQ,hq,g,rfl⟩:=prime_at hp h hz
 rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul] at h'
 have he':g*pderiv 3 Q∉P:=fun hm=>h' (P.add_mem (Ideal.mul_mem_right _ _ hQ) hm)
 exact⟨Q,hQ,hq,dvd_mul_right _ _,fun hm=>he' (Ideal.mul_mem_left _ _ hm),
  Still.divide hp he (fun hg=>he' (Ideal.mul_mem_right _ _ hg))⟩

def ordinary(E σ:Type)[Field E]:Embedding E σ σ where
 tile:=AlgHom.id _ _
 slot:=id
 unit:=fun _=>rfl

theorem ordinary_coeff{σ:Type} [Finite σ]{I:Ideal (MvPolynomial σ E)}
  (hd:dim I=n):
  affineDegree I=n.factorial*coeff (ordinary E σ) I n:=by
 have h:(ordinary E σ).pull I=I:=rfl
 rw[affineDegree,Polynomial.leadingCoeff,
  show(affineHilbertPolynomial I).natDegree=n from hd,coeff,h]

theorem Tangent.test[CharP E p](hp:P.IsPrime)(hd:dim P=2)
  (hq:Prime Q)(hf:F∉Ideal.span {Q})
  (h₁:Still D P n Q)(h₂:Still D P n F)
  (hn:n<p)(hc:(Q.totalDegree:ℚ)*F.totalDegree<n*affineDegree P):
  Tangent D P:=by
 let I:=Ideal.span {Q}
 have hI:=Ideal.isPrime_span_singleton_of_prime hq
 have hi:dim I=3:=by
  have he:=natDegree_affineHilbertPolynomial_span_singleton_add_one hq.ne_zero hI.ne_top
  rw[Nat.card_eq_fintype_card,Fintype.card_fin] at he
  exact Nat.succ.inj he
 have he:dim (I⊔Ideal.span {F})≤2:=(cut_drop hI hf).trans_eq (by rw[hi])
 have h:=coeff_principal (B:=ordinary E Coord) hI hi hf
  (show(ordinary E Coord).lifts F F.totalDegree from ⟨F,le_rfl,rfl⟩)
 have he':I⊔Ideal.span {F}≤Still.ideal D P n:=
  sup_le ((Ideal.span_singleton_le_iff_mem _).mpr h₁) ((Ideal.span_singleton_le_iff_mem _).mpr h₂)
 apply Tangent.of_budget (B:=ordinary E Coord) hp hn he he'
 apply lt_of_le_of_lt h
 rw[←affineDegree_span_singleton hq.ne_zero,ordinary_coeff hi,ordinary_coeff hd] at hc
 norm_num[Nat.factorial] at hc ⊢
 linarith only[hc]

end Aster71
end
end

/- AsterPreserve71 -/
section
/-! Keeping a transverse derivative at any prescribed order near each
sample point. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

local notation "Coord" => Fin 4
variable{E:Type} [Field E]{n p:ℕ}
 {P:Ideal (MvPolynomial Coord E)}{H F Q:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

namespace Tangent

section
variable{R:Type} [CommRing R]{δ:Derivation ℤ R R}{I J:Ideal R}

theorem multiply(h:Tangent δ I)(h':Tangent δ J):Tangent δ (I*J):=by
 intro x hx
 refine Submodule.mul_induction_on hx (fun a ha b hb=> ?_) (fun a b ha hb=> ?_)
 · rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm b]
   exact(I*J).add_mem (Ideal.mul_mem_mul ha (h' _ hb)) (Ideal.mul_mem_mul (h _ ha) hb)
 rw[map_add]
 exact(I*J).add_mem ha hb

theorem power(h:Tangent δ I)(n:ℕ):Tangent δ (I^n):=by
 induction n with
 | zero=>intro _ _;simp
 | succ n ih=>rw[pow_succ];exact ih.multiply h

theorem principal{Q:R}(h:δ Q∈Ideal.span {Q}):Tangent δ (Ideal.span {Q}):=by
 intro f hf
 obtain⟨g,rfl⟩:=Ideal.mem_span_singleton.mp hf
 rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul]
 exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self Q))
  (Ideal.mul_mem_left _ _ h)

theorem inside(h:Tangent δ I)(hI:I≤J){f:R}(hf:f∈I)(n:ℕ):
  Still δ J n f:=fun i hi=>hI (h.still hf n i hi)

end

theorem thickened{σ:Type} [Fintype σ]{d:Derivation ℤ E E}
  {x:σ→E}{V:σ→MvPolynomial σ E}{A:MvPolynomial σ E}
  (hv:∀i,eval x (V i)=eval x A*d (x i))(n:ℕ):
  Tangent (dr d A V) (thick x n):=by
 rw[thick_eq_pow]
 apply Tangent.power
 intro Q hQ
 rw[thick_one,aeval_eq_eval] at hQ ⊢
 rw[dr_eval _ _ _ _ hv,hQ,map_zero,mul_zero]

theorem low[CharP E p][Infinite E](hp:P.IsPrime)(hd:dim P=2)
  (hq:Prime Q)(h:Q∈P)(h':pderiv 3 Q∉P)
  (h₁:Still D P n Q)(hn:n<p)(hl:Q.totalDegree<n)
  (h₂:∀F∈P,(F.totalDegree:ℚ)≤affineDegree P→ Still D P n F):
  Tangent D P:=by
 obtain⟨F,hf,hf₀,hf₁,hf₂⟩:=Projection.projected_equation hp hd h h'
 have hq':=Projection.independent hf₀ hf₁
  (show pderiv 3 Q≠0 by rintro he;exact h' (he.symm ▸ P.zero_mem))
 refine Tangent.test hp hd hq hq' h₁ (h₂ F hf hf₂) hn ?_
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hf₂ (by positivity))
  (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hl) (affineDegree_pos hp.ne_top))

end Tangent
end Aster71
end
end

/- AsterHeavy71 -/
section
/-! Heavy surfaces force differential invariance. Costs are recorded
in units of the two speed caps s and v, with l units to an affine tile. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable{E σ J:Type} [Field E][Fintype σ]{s v l k n p t:ℕ}
 {P:Ideal (MvPolynomial σ E)}{H F g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{B:Box σ}{c:ℚ}{r:ℕ}
 {D:Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E)}

structure Tariff(B:Box σ) (s v:ℕ) (g:MvPolynomial σ E) (k:ℕ):Prop where
 first:WeightCap B.S (k*s) g
 second:WeightCap B.T (k*v) g

omit [Fintype σ] in
theorem Tariff.mono(h:Tariff B s v g k)(hn:k≤n):Tariff B s v g n:=
 ⟨h.first.mono (Nat.mul_le_mul_right _ hn),h.second.mono (Nat.mul_le_mul_right _ hn)⟩

theorem Tariff.allowed(h:Tariff B s v g k)(hl:0<l)
  (ha:l*s≤B.a)(hb:l*v≤B.b):
  Allowed (B.chart E) g ((k:ℚ)/l):=
 ⟨l,k,hl,B.power h.first h.second ha hb,by rw[mul_div_cancel₀ _ (by positivity)]⟩

theorem weight_ordinary{W:σ→ℕ}(hw:∀i,W i≤k)(g:MvPolynomial σ E):
  WeightCap W (g.totalDegree*k) g:=by
 have he:=(WeightCap.of_total (le_refl g.totalDegree)).scale k
 rw[mul_comm]
 exact he.decrease W (by simpa using hw)

structure Heavy(B:Box σ) (P:Ideal (MvPolynomial σ E)) (T:Finset J) (u:J→σ→E)
  (s v l:ℕ)(c:ℚ)(r:ℕ):Prop where
 prime:P.IsPrime
 dim_eq:dim P=2
 sites:∀z∈T,u z∈zeroLocus E P
 scale:0<l
 left:l*s≤B.a
 right:l*v≤B.b
 pos:0≤c
 curves:RateCap (B.chart E) P T u (fun _=>1) 1 c
 excess:¬ Cap (load P T u (fun _=>1)) 2
  (c*((r:ℚ)/l)*coeff (B.chart E) P 2)

namespace Heavy

variable(h:Heavy B P T u s v l c r)
include h

theorem contains(hg:Tariff B s v g k)
  (ht:0<t)(hk:k≤t*r)(hv:∀z∈T,g∈thick (u z) t):
  g∈P:=by
 by_contra hm
 apply h.excess
 refine h.curves.uniform (d:=2) h.pos Dp le_rfl h.prime h.dim_eq hm
  (hg.allowed h.scale h.left h.right) (fun z hz=>Ideal.mem_sup_right (hv z hz)) ht ?_
 rw[mul_left_comm (t:ℚ) c,←mul_div_assoc (t:ℚ),←Nat.cast_mul]
 exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk)
  (by positivity)) h.pos

theorem still(hg:Tariff B s v g k)
  (ht:0<t)(hk:k+n≤t*r)(hv:∀z∈T,g∈thick (u z) t)
  (hd:∀z∈T,Tangent D (thick (u z) t))
  (hstep:∀{a f},Tariff B s v f a→Tariff B s v (D f) (a+1)):
  Still D P n g:=by
 intro i hi
 have hi':Tariff B s v (D^[i] g) (k+i):=by
  clear hi
  induction i with
  | zero=>exact hg
  | succ i ih=>rw[Function.iterate_succ_apply'];exact hstep ih
 exact h.contains hi' ht (by omega) (fun z hz=>(hd z hz).still (hv z hz) n i hi)

end Heavy
end Aster71
end
end

/- AsterScalarTest71 -/
section
/-! Uniform invariance threshold for the scalar chart. For small ordinary
degree a projected equation is used. At larger degree the independent
short interpolation equation leaves at most 18700 relevant derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

local notation "Coord" => Fin 4
variable{E:Type} [Field E]{n p:ℕ}
 {P:Ideal (MvPolynomial Coord E)}{H F Q:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable{B:Box Coord}{s v l r:ℕ}{c:ℚ}{J:Type}
 {T:Finset J}{u:J→ Coord→E}

structure Controlled(B:Box Coord) (D:Derivation ℤ (MvPolynomial Coord E)
  (MvPolynomial Coord E))(T:Finset J)(u:J→ Coord→E)(s v:ℕ):Prop where
 deriv:∀{a f},Tariff B s v f a→Tariff B s v (D f) (a+1)
 samples:∀z∈T,Tangent D (thick (u z) 1)

theorem Speeds.ordinary_charge(h:Speeds B l s v)(F:MvPolynomial Coord E):
  Tariff B s v F (3*F.totalDegree):=by
 have hs:=h.ordinary
 have hv:=h.index
 constructor
 · rw[h.first,mul_comm 3,mul_assoc]
   exact weight_ordinary (by intro i;omega) _
 rw[h.second,mul_comm 3,mul_assoc]
 exact weight_ordinary (by intro i;omega) _

theorem Heavy.impose(h:Heavy B P T u s v l c r)(hs:Speeds B l s v)
  (hc:Controlled B D T u s v)(hf:∀z∈T,eval (u z) F=0)
  (hn:3*F.totalDegree+n≤r):Still D P n F:=by
 exact h.still (hs.ordinary_charge F) (t:=1) Dp (by simpa using hn)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hf z hz))
  hc.samples hc.deriv

theorem Heavy.scalar_tangent[CharP E p][Infinite E]
  (h:Heavy B P T u s v l c r)(hs:Speeds B l s v)(hc:Controlled B D T u s v)
  (hp:18700<p)(hr:49584≤r)
  (hH:H∈P)(hH':pderiv 3 H∉P)(hb:H.totalDegree≤251)
  (hD:D H∈Ideal.span {H})
  (haux:∀Q∈P,Prime Q→Q∣H→pderiv 3 Q∉P →
   ∃F,F∉Ideal.span {Q}∧F.totalDegree≤7652∧ ∀z∈T,eval (u z) F=0):
  Tangent D P:=by
 have ht:=(Tangent.principal hD).inside ((Ideal.span_singleton_le_iff_mem _).mpr hH)
  (Ideal.mem_span_singleton_self H) 18700
 obtain⟨Q,hq,hq',hd,hq₁,hq₂⟩:=regular_factor h.prime hH hH' ht
 have h₀:H≠0:=by rintro rfl;exact hH' (by simp)
 have hb':=(totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
 by_cases he:affineDegree P≤107
 · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
   intro F hf hf'
   have hl:F.totalDegree≤107:=by exact_mod_cast hf'.trans he
   exact h.impose hs hc (fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz F hf) (by omega)
 obtain⟨F,hf,hf',hfv⟩:=haux Q hq hq' hd hq₁
 have t:=h.impose hs hc hfv (n:=18700) (by omega)
 apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
 have h₁:(Q.totalDegree:ℚ)≤251:=by exact_mod_cast hb'
 have h₂:(F.totalDegree:ℚ)≤7652:=by exact_mod_cast hf'
 have h₃:=mul_le_mul h₁ h₂ (by positivity) (by positivity)
 norm_num
 linarith only[h₃,he]

end Aster71
end
end

/- AsterProlong71 -/
section
/-! Restoring the last jet after descending through a singular leading
coefficient. Each prolongation either gives a cheap proper cut or replaces
the equation with one that is linear in the next derivative. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}

inductive Derived(d:Derivation ℤ E E) (H:MvPolynomial Coord E):
  MvPolynomial Coord E→ Prop
 | base:Derived d H H
 | pd {F} (h:Derived d H F) (a:Coord):Derived d H (pderiv a F)
 | up {F} (h:Derived d H F) (a:Coord):Derived d H (dr d 1 (after a) F)

variable{a:Coord}

theorem follows(h:i.val+1=a.val):i<a:=by omega

theorem active.weaken(h:active Q i)(ha:i≤a):active Q a:=
 fun _ hj=>(h _ hj).trans ha

theorem active.shifted(h:active Q i):active (dr d 1 (after i) Q) i:=
 kept_iff.mp (dr_cap d _ _ WeightCap.one (mask_after i) (kept_iff.mpr h))

theorem active.silent(h:active Q i)(ha:i<a):pderiv a Q=0:=
 pderiv_eq_zero_of_notMem_vars fun hv=>(h _ hv).not_gt ha

theorem next_after(h:i.val+1=a.val)(k:Coord):
  (after a k:MvPolynomial Coord E) =
   after i k+if k=i then MvPolynomial.X a else 0:=by
 by_cases hk:k=i
 · subst k
   have h':(⟨i.val+1,by omega⟩:Coord)=a:=Fin.ext h
   simp[after,follows h,h']
 unfold after
 rw[ite_eq_right hk,add_zero]
 split_ifs<;>first | rfl | omega

theorem prolong(d:Derivation ℤ E E)(Q:MvPolynomial Coord E)
  (h:i.val+1=a.val):
  dr d 1 (after a) Q=dr d 1 (after i) Q+MvPolynomial.X a*pderiv i Q:=by
 rw[dr_apply,dr_apply]
 simp only[next_after h,add_mul,ite_mul,zero_mul,sum_add_distrib,
  sum_ite_eq',mem_univ,ite_true,add_assoc]

theorem prolong_pd(d:Derivation ℤ E E)(h:active Q i)(ha:i.val+1=a.val):
  pderiv a (dr d 1 (after a) Q)=pderiv i Q:=by
 have h₁:=(active.shifted (d:=d) h).silent (follows ha)
 have h₂:=(active_pd (j:=i) h).silent (follows ha)
 rw[prolong _ _ ha,map_add,h₁,Derivation.leibniz,h₂]
 simp[pderiv_X]

theorem prolong_value(h:active Q i)(ha:i<a)(hx:Aligned d x a)
  (hQ:eval x Q=0):eval x (dr d 1 (after a) Q)=0:=by
 have hh:=h.weaken ha.le
 have he:=Implicit.correction d (after a) Q a (freeze a x) hx.trimmed
  ((kept_value (kept_iff.mpr hh) x).trans hQ)
 rw[kept_value (kept_iff.mpr hh.shifted),h.silent ha,map_zero,mul_zero] at he
 exact he

theorem Law.next(h:Law Q i b w)(ha:i<a):
  Law (dr d 1 (after a) Q) a b (w+1):=
 ⟨total_of_cap (dr_cap _ _ _ WeightCap.one (after_one a)
  (WeightCap.of_total h.ordinary)),
  dr_cap _ _ _ (WeightCap.one.mono Dp) (after_index a) h.index,
  (h.upper.weaken ha.le).shifted⟩

end Aster71
end
end

/- AsterFull71 -/
section
/-! Reaching a law with nonvanishing separant for every heavy surface
over the original equation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}

variable{R:MvPolynomial Coord E}{c:ℚ}{m:ℕ}

theorem Law.trace[CharP E p](h:Law Q i b w)(hi:i∈Q.vars)
  (hder:Derived d R Q)(hp:b<p)(hP:P≠ ⊤)(hq:Q∈P):
  ∃F k a,Law F k b a∧k≤ i∧a-k.val≤w-i.val∧Derived d R F∧F∈P∧pderiv k F∉P:=by
 induction b using Nat.strong_induction_on generalizing Q i w with
 | ind b ih=>
  by_cases hd:pderiv i Q∈P
  · have hz:=active_partial (h.ordinary.trans_lt hp) hi
    have hv:=has_variable hP hd hz
    let k:=(pderiv i Q).vars.max' hv
    have hk:k∈(pderiv i Q).vars:=max'_mem _ _
    have hl:Law (pderiv i Q) k (b-1) (w-i.val):=
     ⟨total_of_cap ((WeightCap.of_total h.ordinary).pd i),h.index.pd i,
      fun _ ha=>le_max' _ _ ha⟩
    have hb:0<b:=by
     have hi':Q.degreeOf i≠0:=mem_vars_iff_degreeOf_ne_zero.mp hi
     exact(Nat.pos_of_ne_zero hi').trans_le ((degreeOf_le_totalDegree Q _).trans h.ordinary)
    obtain⟨F,m,t,hf,hm,ht,hf',h₁,h₂⟩:=ih (b-1) (by omega) hl hk (hder.pd i) (by omega) hd
    exact⟨F,m,t,⟨hf.ordinary.trans (by omega),hf.index,hf.upper⟩,
     hm.trans (active_pd h.upper _ hk),ht.trans (Nat.sub_le _ _),hf',h₁,h₂⟩
  exact⟨Q,i,w,h,le_rfl,le_rfl,hder,hq,hd⟩

theorem Heavy.prolonged
  (h:Heavy B P T j s v l c m)(hc:Speeds B l s v)
  (hx:∀z∈T,Aligned d (j z) 3)(hb:3*b≤ m)(hQ:Law Q i b w)
  (hder:Derived d R Q)(hq:Q∈P)(h₁:pderiv i Q∉P):
  ∃F a,Law F 3 b a∧a-3≤w-i.val∧Derived d R F∧F∈P∧pderiv 3 F∉P:=by
 generalize he:3-i.val=k
 induction k using Nat.strong_induction_on generalizing i w Q with
 | ind k ih=>
  by_cases hi:i=3
  · subst i
    exact⟨Q,w,hQ,le_rfl,hder,hq,h₁⟩
  let a:Coord:=⟨i.val+1,by omega⟩
  have ha:i.val+1=a.val:=rfl
  let F:=dr d 1 (after a) Q
  have hF:Law F a b (w+1):=hQ.next (follows ha)
  have hf:F∈P:=by
   apply h.contains (hc.ordinary_charge F) (t:=1) Dp
    (by have:=hF.ordinary;omega)
   intro z hz
   rw[thick_one,aeval_eq_eval]
   exact prolong_value hQ.upper (follows ha) ((hx z hz).sub (by omega))
    (by rw[←aeval_eq_eval];exact h.sites z hz Q hq)
  have hf':pderiv a F∉P:=by
   unfold F
   rwa[prolong_pd d hQ.upper ha]
  obtain⟨G,t,hg,h₂,h₃,h₄,h₅⟩:=
   ih (3-a.val) (by omega) hF (hder.up a) hf hf' rfl
  exact⟨G,t,hg,by omega,h₃,h₄,h₅⟩

theorem Heavy.full[CharP E p]
  (h:Heavy B P T j s v l c m)(hc:Speeds B l s v)
  (hx:∀z∈T,Aligned d (j z) 3)(hb:3*b≤ m)(hQ:Law Q 3 b w)
  (hi:3∈Q.vars)(hp:b<p)(hq:Q∈P):
  ∃F a,Law F 3 b a∧a-3≤w-3∧Derived d Q F∧F∈P∧pderiv 3 F∉P:=by
 obtain⟨F,k,t,hF,_,h₁,h₂,h₃,h₄⟩:=
  hQ.trace hi (Derived.base (d:=d) (H:=Q)) hp h.prime.ne_top hq
 obtain⟨G,a,hG,h₅,h₆,h₇,h₈⟩:=h.prolonged hc hx hb hF h₂ h₃ h₄
 exact⟨G,a,hG,h₅.trans h₁,h₆,h₇,h₈⟩

end Aster71
end
end

/- AsterDriven71 -/
section
/-! The implicit motion on a full regular branch controls weighted
orders, both speeds, and the distinguished equation itself. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}

variable{M:Motion E Coord}{R:MvPolynomial Coord E}{c:ℚ}{m:ℕ}

def Motion.differential(M:Motion E Coord)(d:Derivation ℤ E E):=dr d M.D M.v

theorem Motion.Small.growth{W:Coord→ℕ}{k:ℕ}(h:M.Small W s)
  (hQ:WeightCap W (k*s) Q):
  WeightCap W ((k+1)*s) (M.differential d Q):=by
 rw[Nat.succ_mul]
 exact dr_cap _ _ _ h.denom h.velocity hQ

theorem Motion.controlled(h₁:M.Small B.S s)(h₂:M.Small B.T v)
  (h:∀z∈T,M.Regular d (j z)):Controlled B (M.differential d) T j s v:=
 ⟨fun {_ _} hf=>⟨h₁.growth hf.first,h₂.growth hf.second⟩,
  fun z hz=>Tangent.thickened (h z hz).velocity 1⟩

theorem freeze_full(x:Coord→E):freeze 3 x=x:=by
 funext k
 rw[freeze,ite_eq_left (by omega)]

def scalarMotion(d:Derivation ℤ E E)(Q:MvPolynomial Coord E):=
 Implicit.motion d (after 3) Q 3 0

theorem scalar_fixed(d:Derivation ℤ E E)(Q:MvPolynomial Coord E):
  (scalarMotion d Q).differential d Q=0:=by
 have h:=Implicit.delta_Q d (after 3) Q 3
 rw[Implicit.delta,dr_apply] at h
 unfold scalarMotion Motion.differential
 rw[dr_apply]
 simp only[Implicit.motion,mul_assoc]
 rw[←mul_sum,←mul_add,h,mul_zero]

theorem Aligned.full_regular(ha:Aligned d x 3)
  (hQ:eval x Q=0)(hA:eval x (pderiv 3 Q)≠0):
  (scalarMotion d Q).Regular d x:=
 by simpa only[freeze_full,scalarMotion] using ha.regular (fun _ _=>by omega) hQ hA

theorem Law.controlled(hQ:Law Q 3 b w)(hc:Speeds B l s v)
  (hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (hx:∀z∈T,Aligned d (j z) 3)
  (hq:∀z∈T,eval (j z) Q=0)
  (ha:∀z∈T,eval (j z) (pderiv 3 Q)≠0):
  Controlled B ((scalarMotion d Q).differential d) T j s v:=
 Motion.controlled (by rw[hc.first];exact hQ.first hc.ordinary hb)
  (by rw[hc.second];exact hQ.second hw)
  (fun z hz=>(hx z hz).full_regular (hq z hz) (ha z hz))

theorem Heavy.implies_tangent[CharP E p][Infinite E]
  (h:Heavy B P T j s v l c m)(hs:Speeds B l s v)(hp:18700<p)
  (hr:49584≤ m)
  (hQ:Law Q 3 b w)(hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (hx:∀z∈T,Aligned d (j z) 3)
  (ha:∀z∈T,eval (j z) (pderiv 3 Q)≠0)
  (hH:Q∈P)(hH':pderiv 3 Q∉P)(bmax:b≤251)
  (hR:R∈P)(hR':Prime R)(hR'':R.totalDegree≤251)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652 ∧
   ∀z∈T,eval (j z) F=0):
  Tangent ((scalarMotion d Q).differential d) P:=by
 have hv (z:K) (hz:z∈T):eval (j z) Q=0:=by
  rw[←aeval_eq_eval];exact h.sites z hz Q hH
 refine h.scalar_tangent hs (hQ.controlled hs hb hw hx hv ha) hp hr hH hH'
  (hQ.ordinary.trans bmax) (by rw[scalar_fixed];exact Ideal.zero_mem _) ?_
 intro F _ hF _ _
 by_cases hd:F∣R
 · obtain⟨L,hL,hL',hs⟩:=haux
   have hd':R∣F:=(hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
   exact⟨L,fun he=>hL (Ideal.mem_span_singleton.mpr (hd'.trans
    (Ideal.mem_span_singleton.mp he))),hL',hs⟩
 exact⟨R,fun he=>hd (Ideal.mem_span_singleton.mp he),hR''.trans Dp,
  fun z hz=>by rw[←aeval_eq_eval];exact h.sites z hz R hR⟩

end Aster71
end
end

/- AsterCheck71 -/
section
/-! The shifted determinant vanishes on every surface above its target
price. On the regular graph there is margin for two million derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}

variable{M:Motion E Coord}{c:ℚ}

def Motion.check(M:Motion E Coord)(d:Derivation ℤ E E)
  {f:Family}(basis:f.Basis)(ι:K →+* E)(u:E)(n y:ℕ):=
 (square (basis.sourceL ι u M.D (M.flow d) n) (basis.sourceR ι u M.D (M.flow d) n)
  (y+basis.d) (y-basis.d)).det

theorem Motion.Small.check{W:Coord→ℕ}(h:M.Small W s)(d:Derivation ℤ E E)
  (basis:f.Basis)(ι:K →+* E)(u:E){y:ℕ}
  (hy:basis.d≤y)(hn:2*y≤n):
  WeightCap W ((y*y+2*y-basis.d*basis.d)*s) (M.check d basis ι u n y):=by
 have hh:=(basis.source_budget (G:=M.flow d) (n:=n) ι u h.denom
  (fun _ _=>h.flow d _)).square hy hn
 have he:y*y+2*y-basis.d*basis.d=y*y-basis.d*basis.d+2*y:=by
  have:=Nat.mul_le_mul hy hy
  omega
 rw[he,add_mul]
 exact hh

theorem JetData.check(h:JetData f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (basis:f.Basis){y δ:ℕ}(hδ:18807=δ)(hy:δ≤y)(hn:2*y≤n):
  ∀z∈T,M.check d basis ι u n y∈thick (j z) (y-δ):=by
 intro z hz
 have hc:∀a∈T,j a M.value=(translate ι u (f.g a)).coeff 0:=
  by rw[h₀];exact h.init
 have hh:=M.sample_stream hm hc h.constant h.unit h.char z hz
 exact(basis.source_sample ι u z (hm _ hz).unit hh).square (h.inside hz) hδ hy hn

theorem Heavy.singular(h:Heavy B P T j s v l c r.surface)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (hs:M.Small B.S s)(hv:M.Small B.T v):
  M.check d basis ι u n r.x∈P:=by
 obtain⟨hd,hx,_⟩:=hr.bounds
 have h':basis.d≤r.x:=hd.trans (le_trans Dp hx)
 have hfee:Tariff B s v (M.check d basis ι u n r.x) (r.wt basis.d):=
  ⟨hs.check _ _ _ _ h' hn,hv.check _ _ _ _ h' hn⟩
 have ht:=hr.charges.1
 have hw:18807<r.x:=by omega
 generalize hδ:(18807:ℕ)=δ at hw ht
 exact h.contains hfee (t:=r.x-δ) (by omega)
  (ht.le.trans_eq (mul_comm _ _)) (hJ.check hm h₀ basis hδ hw.le hn)

theorem Heavy.singular_graph(h:Heavy B P T j s v l c r.graph)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (hs:M.Small B.S s)(hv:M.Small B.T v):
  Still (M.differential d) P 1600000 (M.check d basis ι u n r.x):=by
 obtain⟨hd,hx,_⟩:=hr.bounds
 have h':basis.d≤r.x:=hd.trans (le_trans Dp hx)
 have hfee:Tariff B s v (M.check d basis ι u n r.x) (r.wt basis.d):=
  ⟨hs.check _ _ _ _ h' hn,hv.check _ _ _ _ h' hn⟩
 have ht:=hr.charges.2.1
 have hw:18807<r.x:=by omega
 generalize hδ:(18807:ℕ)=δ at hw ht
 exact h.still hfee (t:=r.x-δ) (by omega)
  (by rw[mul_comm _ r.graph];omega)
  (hJ.check hm h₀ basis hδ hw.le hn)
  (fun z hz=>Tangent.thickened (hm z hz).velocity _) (Motion.controlled hs hv hm).deriv

end Aster71
end
end

/- AsterInvariant71 -/
section
/-! Reduction of the strong surface estimate to the singular determinant
on an invariant surface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}

variable{R:MvPolynomial Coord E}{c:ℚ}

structure Invariant(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.Basis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:Rate)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) r.surface
 jets:JetData f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(scalarMotion d Q).Regular d (j z)
 speed₁:(scalarMotion d Q).Small B.S s
 speed₂:(scalarMotion d Q).Small B.T v
 tangent:Tangent ((scalarMotion d Q).differential d) P
 singular:(scalarMotion d Q).check d basis ι u n r.x∈P

theorem JetData.toInvariant[CharP E p][Infinite E]
  (h:JetData f ι u d j T 3 n)(hs:Speeds B l s v)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hp:18700<p)
  (hQ:Law Q 3 b w)(hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (ha:∀z∈T,eval (j z) (pderiv 3 Q)≠0)
  (hH:Q∈P)(hH':pderiv 3 Q∉P)(bmax:b≤251)
  (hR:R∈P)(hR':Prime R)(hR'':R.totalDegree≤251)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652 ∧
   ∀z∈T,eval (j z) F=0)
  (ht:Heavy B P T j s v l ((r.c+1:ℚ)/l) r.surface):
  Invariant P T basis ι u d j n r B l s v Q:=by
 have h₁:(scalarMotion d Q).Small B.S s:=by rw[hs.first];exact hQ.first hs.ordinary hb
 have h₂:(scalarMotion d Q).Small B.T v:=by rw[hs.second];exact hQ.second hw
 have hv (z:K) (hz:z∈T):(scalarMotion d Q).Regular d (j z):=
  (h.aligned z hz).full_regular (by rw[←aeval_eq_eval];exact ht.sites z hz Q hH) (ha z hz)
 exact⟨ht,h,hH,hH',hv,h₁,h₂,ht.implies_tangent hs hp hr.bounds.2.2.2.2.2.1
  hQ hb hw h.aligned ha hH hH' bmax hR hR' hR'' haux,
  ht.singular hr hn h hv rfl h₁ h₂⟩

end Aster71
end
end

/- AsterThreshold71 -/
section
/-! Numerical endpoint after discarding the zero separant. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}

theorem Rate.Valid.scalar_end{m:ℕ}(h:r.Valid m):
  ((r.c+1:ℚ)/l)*(r.surface/l)+((r.c+1:ℚ)/l)*(1/l) ≤
   7709500000/(l:ℚ)^2:=by
 rw[div_mul_div_comm,div_mul_div_comm,←add_div,pow_two]
 apply div_le_div_of_nonneg_right _ (by positivity)
 have hh:=h.charges.2.2.1
 have hk:=h.tight
 have ht:(r.c+1)*r.surface+(r.c+1)*1≤7709500000:=by omega
 exact_mod_cast ht

theorem Rate.Valid.scalar_direct{m:ℕ}(h:r.Valid m):
  ((r.c+1:ℚ)/l)*(r.surface/l)≤7709500000/(l:ℚ)^2:=
 by
  have hk:0≤((r.c+1:ℚ)/l)*(1/l):=by positivity
  exact(le_add_of_nonneg_right hk).trans h.scalar_end

end Aster71
end
end

/- AsterStrong71 -/
section
/-! A conditional surface estimate with only the regular invariant
determinant obstruction remaining. The auxiliary equation can have any
degree up to the stated physical cap. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}

theorem JetData.strong[CharP E p][Infinite E]
  (h:JetData f ι u d j T 3 n)(hs:Speeds B l s v)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hn':2*r.beta≤n)
  (hl:l≤r.c)(hp:18700<p)
  (hQ:Law Q 3 b w)(hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (hi:3∈Q.vars)(bmax:b≤251)(hq:Prime Q)
  (haux:∃F,F∉Ideal.span {Q}∧F.totalDegree≤7652∧ ∀z∈T,eval (j z) F=0)
  (hex:∀P,Q∈P→ ∀S⊆T, ∀F,Derived d Q F →
   Invariant P S basis ι u d j n r B l s v F→False):
  RateCap (B.chart E) (Ideal.span {Q}) T j (fun _=>1) 2 (7709500000/(l:ℚ)^2):=by
 intro P hP hprime hdim
 let U:=incident P T j
 let C:=(r.c+1:ℚ)/l
 let A:=C*((r.surface:ℚ)/l)
 let M:=coeff (B.chart E) P 2
 have hm:0≤M:=coeff_nonneg hdim.le
 have hC:0≤C:=by unfold C;positivity
 have hU:U⊆T:=incident_sub
 have hv (z:K) (hz:z∈U):j z∈zeroLocus E P:=(mem_incident.mp hz).2
 have hj:=h.sub hU (le_refl 3)
 have hc:=((hj.curve hQ hi (by omega:b<p) hs hb hw hr hn' hl).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self Q)
 rw[←load_incident]
 by_cases hh:Cap (load P U j (fun _=>1)) 2 (A*M)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hr.scalar_direct hm)
 have he:Heavy B P U j s v l C r.surface:=
  ⟨hprime,hdim,hv,hs.pos,hs.horizontal,hs.vertical,hC,hc,hh⟩
 have hR:49584≤r.surface:=hr.bounds.2.2.2.2.2.1
 obtain⟨F,a,hf,hf',hder,hmem,hunk⟩:=
  he.full hs hj.aligned (by omega) hQ hi (by omega:b<p) hbase
 let S:=U.filter (fun z=>eval (j z) (pderiv 3 F)≠0)
 have hS:S⊆U:=filter_subset _ _
 have hwt:2*(a-3)+1≤v:=by omega
 have ha:Cap (load P S j (fun _=>1)) 2 (A*M):=by
  by_contra h'
  have he':Heavy B P S j s v l C r.surface:=
   ⟨hprime,hdim,fun z hz=>hv z (hS hz),hs.pos,hs.horizontal,hs.vertical,
    hC,hc.sub hS,h'⟩
  obtain⟨G,hg,hg',hg''⟩:=haux
  apply hex P hbase S (Subset.trans hS hU) F hder
  exact(hj.sub hS (le_refl 3)).toInvariant hs hr hn hp hf hb hwt
   (fun z hz=>(mem_filter.mp hz).2) hmem hunk bmax hbase hq (hQ.ordinary.trans bmax)
   ⟨G,hg,hg',fun z hz=>hg'' z (hU (hS hz))⟩ he'
 have ht:=hc.discard (d:=2) hC Dp le_rfl hprime hdim hunk
  (hf.allowed hs hb hwt) (a:=A) ha
 exact cap_mono ht (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hr.scalar_end hm)

end Aster71
end
end

/- AsterOrbit71 -/
section
/-! The coordinate field of an invariant component inherits a derivation.
Its translated stream satisfies the full coefficient recurrence, as soon
as the velocity denominator has its prescribed derivative. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 4)}
 {n a b k x:ℕ}{u:E}{ι:K →+* E}

structure Orbit(φ:MvPolynomial (Fin 4) E →+* F) (M:Motion E (Fin 4))
  (d:Derivation ℤ E E)(δ:Derivation ℤ F F):Prop where
 coeff:∀P,φ (M.differential d P)=φ M.D*δ (φ P)
 denom:φ M.D≠0
 rate:φ M.R=δ (φ M.D)

namespace Orbit

theorem exists_orbit(h:Fractions φ)(ht:Tangent (M.differential d) (RingHom.ker φ))
  (hu:φ M.D≠0)(hr:φ (M.differential d M.D)=φ M.D*φ M.R):
  ∃δ,Orbit φ M d δ:=by
 obtain⟨D,hD⟩:=h.extend ht
 let δ:Derivation ℤ F F:=(φ M.D)⁻¹•D
 have he (P:MvPolynomial (Fin 4) E):φ (M.differential d P)=φ M.D*δ (φ P):=by
  change _=φ M.D*((φ M.D)⁻¹*D (φ P))
  rw[←mul_assoc,mul_inv_cancel₀ hu,one_mul,hD]
 exact⟨δ,he,hu,mul_left_cancel₀ hu (hr.symm.trans (he _))⟩

theorem base(h:Orbit φ M d δ)(c:E):
  δ (φ (C c))=φ (C (d c)):=by
 apply mul_left_cancel₀ h.denom
 rw[←h.coeff,Motion.differential,dr_C,map_mul]

theorem recurrence_aux(δ:Derivation ℤ F F)(a z y:F)(i:ℕ)
  (ha:a≠0)
  (h:a^(i+1)*y=(i+1:F)⁻¹*(a*δ (a^i*z)-(i:F)*(δ a*(a^i*z))))
  (hi:(i+1:F)≠0):
  δ z=(i+1:F)*y:=by
 have h₀:=advance δ a z (δ z/(i+1:F)) i hi (by rw[mul_div_cancel₀ _ hi])
 rw[mul_assoc (i:F)] at h₀
 have he:=mul_left_cancel₀ (pow_ne_zero (i+1) ha) (h.trans h₀)
 rw[he,mul_div_cancel₀ _ hi]

theorem horizontal(h:Orbit φ M d δ)(hc:∀i,i+1<n→(i+1:E)≠0):
  Horizontal δ (n-1) (unwind φ M.D (M.flow d) n):=by
 rw[Horizontal.recurrence]
 intro i hi
 have hi':i+1<n:=by omega
 have hi₀:(i+1:F)≠0:=by
  have he:=(map_ne_zero_iff (φ.comp MvPolynomial.C)
   (RingHom.injective _)).mpr (hc i hi')
  simpa using he
 apply recurrence_aux _ (φ M.D) _ _ _ h.denom _ hi₀
 have hh:=unwind_coeff h.denom (M.flow d) _ hi'
 rw[Motion.flow,Motion.step,←Motion.differential,map_mul,map_sub,map_mul,map_mul,h.coeff,
  h.rate,unwind_coeff h.denom _ i (by omega:i<n)] at hh
 have he:φ (C (i+1:E)⁻¹)=(i+1:F)⁻¹:=by
  change (φ.comp C) _=_
  rw[map_inv₀,map_add,map_natCast,map_one]
 rw[he] at hh
 simpa only[map_natCast,map_add,map_one] using hh.symm

end Orbit
end Aster71
end
end

/- AsterContinuation71 -/
section
/-! A short singular interpolation window on an invariant component
continues all the way through any Taylor prefix below the characteristic. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial
open scoped Classical

variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {a b k m n x:ℕ}{A B P Q V W:Polynomial E}

theorem continuation
  (hc:∀i<n,(i+1:E)≠0)
  (hv:¬ Polynomial.X∣V)(hw:¬ Polynomial.X∣W)
  (h₁:Horizontal d n V)(h₂:Horizontal d n W)
  (hx:k<x)(hn:2*x≤n+1)
  (hs:(square V W (x+k) (x-k)).det=0):
  ∃y,k≤y∧y<x∧ ∃q:Primitive V W k y (n+1),
   sweep d q.A=0∧sweep d q.B=0:=by
 obtain⟨A,B,ha⟩:=approx_of_singular hx hs
 obtain⟨y,hy,hxy,⟨p⟩⟩:=square_primitive ha hv hw
 have hd:2*y+1≤n:=by omega
 obtain⟨q,hA,hB⟩:=p.normalized hv (h₁.mono hd) (h₂.mono hd)
 have H:=(h₁.mul (Horizontal.of_zero hA)).add (h₂.mul (Horizontal.of_zero hB))
 have hcontact:=H.extend_order (X_pow_dvd_iff.mp q.contact 0 (by omega)) hc
 exact⟨y,hy,hxy,⟨q.A,q.B,q.nonzeroA,q.nonzeroB,q.gcd,
  q.capA,q.capB,q.full,hcontact⟩,hA,hB⟩

theorem continue_n(hn:2*x≤n)(hc:∀i,i+1<n→(i+1:E)≠0)
  (hv:¬ Polynomial.X∣V)(hw:¬ Polynomial.X∣W)
  (h₁:Horizontal d (n-1) V)(h₂:Horizontal d (n-1) W)
  (hx:k<x)(hs:(square V W (x+k) (x-k)).det=0):
  ∃y,k≤y∧y<x∧ ∃q:Primitive V W k y n,
   sweep d q.A=0∧sweep d q.B=0:=by
 have hh:=continuation (n:=n-1) (fun i hi=>hc i (by omega)) hv hw h₁ h₂ hx (by omega) hs
 rwa[Nat.sub_add_cancel (by omega:1≤n)] at hh

end Aster71
end
end

/- AsterPair71 -/
section
/-! The reconstructed pair over the differential field of a prime. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 4)}
 {n a b k x:ℕ}{u:E}{ι:K →+* E}

variable{f:Family}{b:f.Basis}

def baseMap(φ:MvPolynomial (Fin 4) E →+* F):E →+* F:=
 φ.comp MvPolynomial.C

def row(φ:MvPolynomial (Fin 4) E →+* F)(ι:K →+* E)(u:E)
  (G:Polynomial F)(P Q:Polynomial K):=
 (translate ι u P).map (baseMap φ)-(translate ι u Q).map (baseMap φ)*G

abbrev ProjectivePair(φ:MvPolynomial (Fin 4) E →+* F) (b:f.Basis)
  (ι:K →+* E)(u:E)(G:Polynomial F)(x n:ℕ):=
 Primitive (row φ ι u G b.P b.Q) (row φ ι u G b.R b.S) b.d x n

namespace Orbit
variable(h:Orbit φ M d δ)
include h

theorem translate_fixed(hc:∀a,d (ι a)=0)(hu:d u=1)(P:Polynomial K):
  sweep δ ((translate ι u P).map (baseMap φ))=0:=by
 have hρ (a:E):δ (baseMap φ a)=baseMap φ (d a):=h.base a
 ext i
 rw[sweep_coeff,coeff_map,coeff_map,hρ,translated_derivative hc hu,
  map_mul,map_add,map_natCast,map_one,sub_self,coeff_zero]

theorem horizontal_row(hc:∀a,d (ι a)=0)(hu:d u=1)
  (hchar:∀i,i+1<n→(i+1:E)≠0)(P Q:Polynomial K):
  Horizontal δ (n-1) (row φ ι u (unwind φ M.D (M.flow d) n) P Q):=
 (Horizontal.of_zero (n:=n-1) (h.translate_fixed hc hu P)).sub
  ((Horizontal.of_zero (n:=n-1) (h.translate_fixed hc hu Q)).mul (h.horizontal hchar))

theorem pair (hc : ∀ a,d (ι a)=0) (hu:d u=1)
  (hchar : ∀ i,i+1<n→(i+1:E)≠0)
  (hf : ∀ i,nodeAt ι u i≠0)
  (hm : ∀ c,φ (MvPolynomial.X M.value)≠baseMap φ c)
  (hx:b.d<x) (hn:2*x≤n) (hs:φ (M.check d b ι u n x)=0) :
  ∃ y,b.d≤y∧y<x ∧
   ∃ q:ProjectivePair φ b ι u (unwind φ M.D (M.flow d) n) y n,
    sweep δ q.A=0∧sweep δ q.B=0:=by
 have hh:=b.source_generic ι u hf (φ:=φ) (ρ:=baseMap φ) (G:=M.flow d)
  (fun _ => rfl) h.denom (by rw [Motion.flow];exact hm) (by omega:0<n)
 have hv:=(hh.presents.square_zero (by omega:x+b.d+(x-b.d)≤n)).mp hs
 have hc' (i:ℕ) (hi:i+1<n):(i+1:F)≠0:=by
  simpa only [map_add,map_natCast,map_one] using
   (map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr (hchar i hi)
 have hm₁:=h.horizontal_row hc hu hchar b.P b.Q
 have hm₂:=h.horizontal_row hc hu hchar b.R b.S
 exact continue_n (d:=δ) (E:=F) (k:=b.d) (x:=x) hn hc' hh.liveL hh.liveR hm₁ hm₂ hx hv

end Orbit
end Aster71
end
end

/- AsterRecon71 -/
section
/-! Applying the reconstructed pair to a moving scalar surface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}

variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}

theorem Heavy.moving (h:Heavy B (RingHom.ker φ) T j s v l c m)
  (h₁:1≤c*((m:ℚ)/l)) (hi:Set.InjOn (fun z => j z 0) (T:Set K)) :
  ∀ a,φ (MvPolynomial.X 0)≠baseMap φ a:=by
 intro a ha
 have hx:MvPolynomial.X 0-C a∈RingHom.ker φ:=by
  rw [RingHom.mem_ker,map_sub]
  exact sub_eq_zero.mpr ha
 have he (z:K) (hz:z∈T):j z 0=a:=by
  have h':=h.sites z hz _ hx
  rwa [aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
 have ht:T.card≤1:=card_le_one.mpr fun z hz y hy => hi hz hy
  ((he z hz).trans (he y hy).symm)
 exact h.excess (load_unit h.dim_eq (le_trans (by exact_mod_cast ht) h₁))

theorem scalar_rate(d:Derivation ℤ E E)(Q:MvPolynomial Coord E):
  (scalarMotion d Q).differential d (scalarMotion d Q).D =
   (scalarMotion d Q).D*(scalarMotion d Q).R:=by
 have he (P:MvPolynomial Coord E):
   (scalarMotion d Q).differential d P =
    pderiv 3 Q*(Implicit.delta d (after 3) Q 3 P):=by
  unfold scalarMotion Motion.differential Implicit.delta
  rw[dr_apply,dr_apply]
  simp only[Implicit.motion,mul_add,mul_sum,mul_assoc]
 rw[he]
 simp only[scalarMotion,Implicit.motion,Derivation.leibniz,smul_eq_mul]
 ring

structure Reconstruction(φ:MvPolynomial Coord E →+* F) (basis:f.Basis)
  (ι:K →+* E)(u:E)(M:Motion E Coord)(d:Derivation ℤ E E)
  (n x:ℕ) where
 deriv:Derivation ℤ F F
 orbit:Orbit φ M d deriv
 moving:∀a,φ (MvPolynomial.X M.value)≠baseMap φ a
 clear:Fractions φ
 size:ℕ
 lower:basis.d≤ size
 upper:size<x
 pair:ProjectivePair φ basis ι u (unwind φ M.D (M.flow d) n) size n
 left:sweep deriv pair.A=0
 right:sweep deriv pair.B=0

theorem Invariant.reconstruct(h:Invariant P T basis ι u d j n r B l s v Q)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤r.surface):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (Reconstruction φ basis ι u (scalarMotion d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P h.heavy.prime
 have hD:φ (scalarMotion d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[scalar_rate,map_mul])
 have hl':=h.heavy.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(r.surface:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩

end Aster71
end
end

/- AsterBack71 -/
section
/-! Normalization at infinity and translation back to the independent physical variable. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical

variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r c s:ℕ}{w:σ→ℕ}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}

def back(ρ:E →+* F)(u:E)(z:F)(A:Polynomial F):=
 C z*taylor (-(ρ u)) A

theorem back_eval(u y:E)(z:F):
  eval (ρ y) (back ρ u z A)=z*eval (ρ (y-u)) A:=by
 rw[back,eval_mul,eval_C,taylor_eval,map_sub,sub_eq_add_neg]

theorem back_degree(ρ:E →+* F)(u:E){z:F}(hz:z≠0)(A:Polynomial F):
  (back ρ u z A).natDegree=A.natDegree:=by
 rw[back,natDegree_C_mul hz,natDegree_taylor]

theorem back_fixed{δ:Derivation ℤ F F}{u:E}
  (hu:δ (ρ u)=1)(hA:sweep δ A=0){z:F}(hz:δ z=0):
  coeffDer δ (back ρ u z A)=0:=by
 rw[back,Derivation.leibniz,sweep_back hu hA,coeffDer_C,hz,map_zero,smul_zero,smul_zero,zero_add]

theorem back_unit(ρ:E →+* F)(u:E)(hA:A≠0):
  (back ρ u A.leadingCoeff⁻¹ A).coeff A.natDegree=1:=by
 rw[back,coeff_C_mul,coeff_taylor_natDegree,
  inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hA)]

theorem back_scale_fixed{δ:Derivation ℤ F F}{v:F}
  (hv:δ v=1)(hA:sweep δ A=0):δ A.leadingCoeff⁻¹=0:=by
 have h:=congrArg (fun p:Polynomial F=>p.coeff A.natDegree) (sweep_back hv hA)
 rw[coeffDer_coeff,coeff_taylor_natDegree,coeff_zero] at h
 rw[Derivation.leibniz_inv,h]
 simp

theorem Common.back[Infinite E](H:Common φ ρ e D P Q A B)
  (h:Budget w c s n P Q)(hD:WeightCap w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (u:E){z:F}(hz:z≠0):
  ∃v:F,v≠0∧ ∀(y:Fin k→Bool) (l:Fin k→ℕ),
   Fits φ w (tariff d x k (x+d)*c+m*s)
    (v * ∏i,(if y i then Aster71.back ρ u z A else Aster71.back ρ u z B).coeff (l i)):=by
 let g:=((φ D)^baseWeight a b)⁻¹*(φ D)^tailWeight (x+d) k*H.c
 have hg:g≠0:=mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ H.unit))
   (pow_ne_zero _ H.unit)) H.ne
 refine⟨g*(z^k)⁻¹,mul_ne_zero hg (inv_ne_zero (pow_ne_zero _ hz)),fun y l=> ?_⟩
 refine Fits.prod_coeff H.coeff
  (fun i=>if y i then Aster71.back ρ u z A else Aster71.back ρ u z B) _ ?_ l
 intro p hp
 have he (i:Fin k):
   eval (ρ (p i)) (if y i then Aster71.back ρ u z A else Aster71.back ρ u z B) =
   z*eval (ρ (p i-u)) (if y i then A else B):=by
  cases hy:y i<;>exact back_eval _ _ _
 simp_rw [he]
 rw[prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_assoc g,
  inv_mul_cancel_left₀ (pow_ne_zero _ hz)]
 exact H.evals h hD ha hb hm hd hn (fun i=>p i-u)
  (fun _ _ h=>hp (sub_left_inj.mp h)) y

end Aster71
end
end

/- AsterBlockBound71 -/
section
/-! Block degree bound with the same constants for scalar and graph motions. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:Rate}{u:E}{ι:K →+* E}

variable{f:Family}{b:f.Basis}

theorem Rate.Valid.block(h:r.Valid a)(hk:k=1000000)
  (hd:a≤x)(hx:x<r.x)(s:ℕ):
  tariff a x k (x+a)*s+(2*x+k)*s≤k*(51000*s):=by
 rw[←add_mul,←mul_assoc]
 apply Nat.mul_le_mul_right
 obtain⟨_,_,_,_,hh⟩:=h.charges
 have h1:=Nat.mul_le_mul hd hd
 have h2:=Nat.mul_le_mul hx.le hx.le
 unfold Rate.wt at hh
 unfold tariff
 rw[←hk] at hh
 have he:k*51000=51000000000:=by rw[hk]
 rw[he]
 have h3:=Nat.mul_le_mul_right k (Nat.add_le_add_right hx.le a)
 rw[mul_comm k (x+a)]
 rw[show r.x+a+2=(r.x+a)+2 from rfl,add_mul] at hh
 omega

namespace Reconstruction
variable(h:Reconstruction φ b ι u M d n x)

def A:=back (baseMap φ) u h.pair.A.leadingCoeff⁻¹ h.pair.A
def B:=back (baseMap φ) u h.pair.A.leadingCoeff⁻¹ h.pair.B

include h in
theorem center(hu:d u=1):h.deriv (baseMap φ u)=1:=by
 have he:h.deriv (baseMap φ u)=baseMap φ (d u):=h.orbit.base _
 rw[he,hu,map_one]

include h in
theorem fixed(hu:d u=1):coeffDer h.deriv h.A=0∧coeffDer h.deriv h.B=0:=
 let hf:=back_scale_fixed (h.center hu) h.left
 ⟨back_fixed (h.center hu) h.left hf,back_fixed (h.center hu) h.right hf⟩

include h in
theorem normalized:h.A.coeff h.pair.A.natDegree=1:=
 back_unit _ _ h.pair.nonzeroA


end Reconstruction
end Aster71
end
end

end
