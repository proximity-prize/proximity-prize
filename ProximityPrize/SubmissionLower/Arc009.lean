-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.RayReport
import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.LinearAlgebra.Vandermonde
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section JetPrelude
noncomputable section
namespace abk.asb
open Finset
variable{m W a b c d i j h k s:ℕ}
variable{R:Type*} [CommRing R]
namespace Jet
variable(J:Jet R)
inductive atF(l r e H:ℕ):R→ Prop where
 | base (h a b c d:ℕ) (hl:l≤b+2*c+3*d) (hr:b+2*c+3*d≤r)
   (he:l=b+2*c+3*d→e≤c)(hz:d≤H):atF l r e H (J.raw h a b c d)
 | zero:atF l r e H 0
 | add {x y:R}:atF l r e H x→atF l r e H y→atF l r e H (x+y)
 | sub {x y:R}:atF l r e H x→atF l r e H y→atF l r e H (x-y)
variable{J}{l r e l' r' e' H H':ℕ}{x y:R}
theorem atF.mul(hx:J.atF l r e H x)(hy:J.atF l' r' e' H' y):
  J.atF (l+l') (r+r') (e+e') (H+H') (x*y):=by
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
   rw[auK]
   exact .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
theorem atF.expand(hx:J.atF l r e H x)(hr:r≤r')(he:e'≤e)(hh:H≤H'):
  J.atF l r' e' H' x:=by
 induction hx with
 | zero=>exact .zero
 | add _ _ hx hy=>exact .add hx hy
 | sub _ _ hx hy=>exact .sub hx hy
 | base h a b c d h₁ h₂ h₃ h₇=>
  exact .base _ _ _ _ _ h₁ (h₂.trans hr) (fun h=>he.trans (h₃ h)) (h₇.trans hh)
def atH(J:Jet R)(a b c s k H:ℕ):Prop:=
 ∃x,J.t^(a+k)∣x∧J.atF (b+2*c) (b+2*c+s) (c+1) H (x-J.raw 0 a b c 0)
theorem atH.mul{p q v w f:ℕ}(hu:J.atH a b c s k H)(hv:J.atH p q v w f H'):
  J.atH (a+p) (b+q) (c+v) (s+w) (k+f) (H+H'):=by
 obtain⟨x,hd,hx⟩:=hu
 obtain⟨y,hg,hy⟩:=hv
 refine⟨x*y,?_,?_⟩
 · rw[show a+p+(k+f)=a+k+(p+f) by omega,pow_add]
   exact mul_dvd_mul hd hg
 have hr:J.atF (b+2*c) (b+2*c+s) c H (J.raw 0 a b c 0):=
  .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
 have hq:J.atF (q+2*v) (q+2*v+w) v H' y:=by
  have ht:J.atF (q+2*v) (q+2*v+w) v H' (J.raw 0 p q v 0):=
   .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  simpa only[sub_add_cancel] using (hy.expand le_rfl (Nat.le_succ _) le_rfl).add ht
 have h₁:=hx.mul hq
 have h₂:=hr.mul hy
 rw[show c+1+v=c+(v+1) by omega] at h₁
 have h₃:=h₁.add h₂
 rw[sub_mul,mul_sub,sub_add_sub_cancel,auK] at h₃
 rw[show b+q+2*(c+v)=b+2*c+(q+2*v) by omega,
  show b+2*c+(q+2*v)+(s+w)=b+2*c+s+(q+2*v+w) by omega,add_assoc c v 1]
 exact h₃
theorem atH.au4(hu:J.atH a b c s k H)(hs:s≤ i)(hh:H≤H'):J.atH a b c i k H':=by
 obtain⟨x,hd,hx⟩:=hu
 exact⟨x,hd,hx.expand (by omega) le_rfl hh⟩
end Jet
end abk.asb
end
end JetPrelude
section
section
noncomputable section
namespace abk.asb
open Finset
variable{m W a b c d i j h k s:ℕ}
variable{R:Type*} [CommRing R]
namespace Jet
variable{J:Jet R}
theorem Hit.auZ(hp:J.Hit):J.atH 1 0 0 1 1 0:=by
 refine⟨J.L,?_,?_⟩
 · exact hp.next
 rw[show(J.L)-J.raw 0 1 0 0 0 =
   0-J.raw 1 0 1 0 0 by
  unfold L raw
  ring]
 exact .sub (.zero) (.base 1 0 1 0 0 Dp Dp Dp Dp)
theorem Hit.au2(hp:J.Hit):J.atH 1 0 0 2 2 0:=by
 refine⟨J.M,?_,?_⟩
 · exact hp.arP
 rw[show(J.M)-J.raw 0 1 0 0 0 =
   0-J.raw 1 0 1 0 0+J.raw 2 0 0 1 0 by
  unfold M L raw
  ring]
 exact .add (.sub (.zero) (.base 1 0 1 0 0 Dp Dp Dp Dp)) (.base 2 0 0 1 0 Dp Dp Dp Dp)
theorem Hit.au1(hp:J.Hit):J.atH 1 0 0 3 3 1:=by
 refine⟨J.N,?_,?_⟩
 · exact hp.aum
 rw[show(J.N)-J.raw 0 1 0 0 0 =
   0-J.raw 1 0 1 0 0+J.raw 2 0 0 1 0-J.raw 3 0 0 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.sub (.zero) (.base 1 0 1 0 0 Dp Dp Dp Dp)) (.base 2 0 0 1 0 Dp Dp Dp Dp)) (.base 3 0 0 0 1 Dp Dp Dp Dp)
theorem Hit.auW(hp:J.Hit):J.atH 1 1 0 1 2 0:=by
 refine⟨J.v*J.M+J.t*J.L*J.w,?_,?_⟩
 · exact dvd_add (dvd_mul_of_dvd_right hp.arP _) (dvd_mul_of_dvd_left (by rw[pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.next) _)
 rw[show(J.v*J.M+J.t*J.L*J.w)-J.raw 0 1 1 0 0 =
   0-J.raw 1 0 2 0 0+J.raw 1 1 0 1 0 by
  unfold M L raw
  ring]
 exact .add (.sub (.zero) (.base 1 0 2 0 0 Dp Dp Dp Dp)) (.base 1 1 0 1 0 Dp Dp Dp Dp)
theorem Hit.au0(hp:J.Hit):J.atH 1 1 0 2 3 1:=by
 refine⟨J.v*J.N-J.t^2*J.L*J.z,?_,?_⟩
 · exact dvd_sub (dvd_mul_of_dvd_right hp.aum _) (dvd_mul_of_dvd_left (by rw[show 1+3=2+2 by rfl,pow_add];exact mul_dvd_mul dvd_rfl hp.next) _)
 rw[show(J.v*J.N-J.t^2*J.L*J.z)-J.raw 0 1 1 0 0 =
   0-J.raw 1 0 2 0 0+J.raw 2 0 1 1 0-J.raw 2 1 0 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.sub (.zero) (.base 1 0 2 0 0 Dp Dp Dp Dp)) (.base 2 0 1 1 0 Dp Dp Dp Dp)) (.base 2 1 0 0 1 Dp Dp Dp Dp)
theorem Hit.auY(hp:J.Hit):J.atH 1 0 1 2 3 1:=by
 refine⟨J.w*J.N+J.t*J.M*J.z,?_,?_⟩
 · exact dvd_add (dvd_mul_of_dvd_right hp.aum _) (dvd_mul_of_dvd_left (by rw[pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.arP) _)
 rw[show(J.w*J.N+J.t*J.M*J.z)-J.raw 0 1 0 1 0 =
   0-J.raw 1 0 1 1 0+J.raw 2 0 0 2 0+J.raw 1 1 0 0 1-J.raw 2 0 1 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.add (.sub (.zero) (.base 1 0 1 1 0 Dp Dp Dp Dp)) (.base 2 0 0 2 0 Dp Dp Dp Dp)) (.base 1 1 0 0 1 Dp Dp Dp Dp)) (.base 2 0 1 0 1 Dp Dp Dp Dp)
theorem Hit.auX(hp:J.Hit):J.atH 1 2 0 1 3 1:=by
 refine⟨J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v),?_,?_⟩
 · exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hp.aum _) (dvd_mul_of_dvd_right (by rw[show 1+3=2*2 by rfl,pow_mul];exact pow_dvd_pow_of_dvd hp.next 2) _)) (by rw[show 1+3=1+2+1 by rfl,pow_add,pow_add,pow_one];exact mul_dvd_mul (mul_dvd_mul (dvd_mul_right _ _) hp.next) (dvd_add hp.first (dvd_mul_right _ _)))
 rw[show(J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v))-J.raw 0 1 2 0 0 =
   0-J.raw 1 0 3 0 0-J.raw 0 2 0 1 0+J.raw 1 1 1 1 0+J.raw 1 1 1 1 0-J.raw 1 2 0 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.add (.sub (.sub (.zero) (.base 1 0 3 0 0 Dp Dp Dp Dp)) (.base 0 2 0 1 0 Dp Dp Dp Dp)) (.base 1 1 1 1 0 Dp Dp Dp Dp)) (.base 1 1 1 1 0 Dp Dp Dp Dp)) (.base 1 2 0 0 1 Dp Dp Dp Dp)
end Jet
end abk.asb
end
end
section
section
/-! Multiply the selected identities and the unused factors to obtain a triangular replacement. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.asd
open abk.asb Finset
variable{a b c d e f h i j l k m n p q r s t u w x y z:ℕ}
 {R:Type*} [CommRing R]{J:Jet R}
theorem plain(h:J.Hit)(a b c:ℕ):J.atH a b c 0 0 0:=by
 refine⟨J.raw 0 a b c 0,?_,by rw[sub_self];exact .zero⟩
 simp only[Jet.raw,pow_zero,one_mul,mul_one,Nat.add_zero]
 exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h.first _) _) _
theorem auB(ht:J.Hit)(h:J.atH 1 b c s k e)(i:ℕ):
  J.atH i (i*b) (i*c) (i*s) (i*k) (i*e):=by
 induction i with
 | zero=>simpa using plain ht 0 0 0
 | succ i ih=>
  simp only[Nat.succ_mul]
  exact ih.mul h
theorem pad(ht:J.Hit)(h:J.atH i j l t k r)
  (ha:i≤a)(hb:j≤b)(hc:l≤c)(hs:t≤ s)(he:r≤e):
  J.atH a b c s k e:=by
 have hm:=h.mul (plain ht (a-i) (b-j) (c-l))
 rw[Nat.add_sub_of_le ha,Nat.add_sub_of_le hb,Nat.add_sub_of_le hc,
  Nat.add_zero,Nat.add_zero,Nat.add_zero] at hm
 exact hm.au4 hs he
theorem atI(ht:J.Hit)(h:ajh a b c s e k):
  J.atH a b c s k e:=by
 obtain⟨j,n,l,u,hj,hp⟩:=slots h
 obtain⟨r,x,y,g,z,hr,he,hb,hg,hu⟩:=asq hp
 obtain⟨hval,ha,hk,hs,_⟩:=hp
 have hp₁:=(auB ht ht.auZ l).mul (auB ht ht.au2 (n-r))
 have hp₂:=(auB ht ht.auW r).mul (auB ht ht.auX x)
 have hp₃:=(auB ht ht.au0 y).mul (auB ht ht.auY g)
 have hp₄:=((hp₁.mul hp₂).mul hp₃).mul (auB ht ht.au1 z)
 simp only[Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at hp₄
 rw[show l+(n-r)*2+(r*2+x*3)+(y*3+g*3)+z*3=k by omega] at hp₄
 exact pad ht hp₄ (by omega) (by omega) (by omega) (by omega) (by omega)
def limit(b c s e:ℕ):=
 min (min (min (3*s) (2*s+e)) (min (s+b+c) (s+b+e)))
  (min ((6*s+3*b)/4) ((4*s+2*b+e)/3))
def aaK(a b c s e:ℕ):=
 min (min (3*a) (2*a+e)) (limit b c s e)
theorem auq(a b c s e:ℕ):ajh a b c s e (aaK a b c s e):=by
 unfold aaK limit
 constructor<;>omega
end aaa.asd
end
end
section
/-! Eliminate the later rows in derivative-index order, breaking ties by the second-derivative exponent. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.asd
open abk.asb Finset
variable{a b c d e f h i j l k m n p q r s t u w x y z:ℕ}
 {R:Type*} [CommRing R]{J:Jet R}
variable{F:Type*} [Field F][Algebra F R]{S:Submodule F R}
def auT(w l a b c d:ℕ):=
 a+aaK a b c (w-(b+2*c+3*d)) (l-d)
def fee(w l m a b c d:ℕ):=m-auT w l a b c d
theorem unbounded(hw:b+2*c+3*d≤w):
  auT w w a b c d=a+min (3*a) (gap w b c d):=by
 unfold auT aaK limit gap
 dsimp only
 omega
theorem auC{v:R}(h:J.atF i w j l v)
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
 obtain⟨v,hv,he⟩:=atI hp (auq a b c s (l-d))
 have ht:J.atF (3*d) (3*d) 0 d (J.raw h 0 0 0 d):=
  .base _ _ _ _ _ (by omega) (by omega) (by omega) le_rfl
 have hm:=he.mul ht
 rw[sub_mul,Jet.auK,zero_add,zero_add] at hm
 have hx:v*J.raw h 0 0 0 d∈S:=by
  apply hz
  have hu:m≤a+aaK a b c s (l-d)+h:=by
   unfold fee auT at hh
   unfold s
   omega
  refine(pow_dvd_pow _ hu).trans ?_
  rw[pow_add,Jet.raw]
  exact mul_dvd_mul hv (by simp)
 have hn:=auC (S:=S) hm (fun _ _ _ _ _ h₁ h₂ h₃ h₄=>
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
end aaa.asd
end
end
section
/-! A finitely generated coefficient filtration and its algebra of homogeneous pieces. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
theorem power_mul(hx:x∈V^m)(hy:y∈V^n):x*y∈V^(m+n):=by
 rw[pow_add]
 exact Submodule.mul_mem_mul hx hy
theorem auI(h:1∈V)(hm:m≤n):V^m≤V^n:=by
 induction hm with
 | refl=>exact le_rfl
 | @step l h' ih=>
  rw[pow_succ]
  exact fun x hx=>by simpa using Submodule.mul_mem_mul (ih hx) h
def aur(E:Type)[Field E][Algebra E F](s:Set F):Subalgebra E (Polynomial F):=
 Algebra.adjoin E (monomial 1 '' s)
theorem auv(E:Type)[Field E][Algebra E F](hs:s.Finite):
  IsNoetherianRing (aur E s):=
 isNoetherianRing_of_fg (Subalgebra.fg_def.mpr ⟨_,hs.image (monomial 1),rfl⟩)
theorem aus{p:Polynomial F}(hp:p∈aur E s)(i:ℕ):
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
theorem auu(hx:x∈(Submodule.span E s)^n):
  monomial n x∈aur E s:=by
 induction n generalizing x with
 | zero=>
  rw[pow_zero] at hx
  obtain⟨a,rfl⟩:=Submodule.mem_one.mp hx
  exact(aur E s).algebraMap_mem a
 | succ n ih=>
  rw[pow_succ] at hx
  refine Submodule.mul_induction_on (C:=fun z=>monomial (n+1) z∈aur E s) hx ?_ ?_
  · intro x hx y hy
    rw[←monomial_mul_monomial]
    refine Subalgebra.mul_mem _ (ih hx) ?_
    induction hy using Submodule.span_induction with
    | mem y hy=>exact Algebra.subset_adjoin ⟨y,hy,rfl⟩
    | zero=>rw[map_zero];exact Subalgebra.zero_mem _
    | add _ _ _ _ hu hv=>rw[map_add];exact Subalgebra.add_mem _ hu hv
    | smul r y _ hy=>
     rw[Algebra.smul_def,←C_mul_monomial]
     exact Subalgebra.mul_mem _ ((aur E s).algebraMap_mem r) hy
  · intro _ _ hx hy;rw[map_add];exact Subalgebra.add_mem _ hx hy
end aaa
end
end
section
/-! In large degree the coefficient filtration has no classes killed by every generator. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
theorem auH(h:∀z∈V,z*x∈V^m)
  (hy:y∈V^(n+1)):y*x∈V^(n+m):=by
 rw[pow_succ] at hy
 refine Submodule.mul_induction_on (C:=fun z=>z*x∈V^(n+m)) hy ?_ ?_
 · intro a ha b hb
   rw[mul_assoc]
   exact power_mul ha (h b hb)
 · intro _ _ ha hb;rw[add_mul];exact add_mem ha hb
def stuck(E:Type)[Field E][Algebra E F](s:Set F):Set (aur E s):=
 {p | ∃m x,x≠0∧p.val=monomial m x ∧
  ∀z∈Submodule.span E s,z*x∈(Submodule.span E s)^m}
theorem au6{p q:aur E s}(hp:p∈stuck E s)
  (hn:p.val.natDegree≤n):
  (q.val*p.val).coeff (n+1)∈(Submodule.span E s)^n:=by
 obtain⟨m,x,hx,he,hg⟩:=hp
 rw[he,natDegree_monomial_eq _ hx] at hn
 have ha:=auH hg (aus q.property (n-m+1))
 rw[Nat.sub_add_cancel hn] at ha
 change (q.val*p.val).coeff (n+1)∈_
 rw[he,show n+1=n-m+1+m by omega,coeff_mul_monomial]
 exact ha
theorem auG(E:Type)[Field E][Algebra E F](hs:s.Finite):
  ∃l:ℕ, ∀n≥l, ∀x∈(Submodule.span E s)^(n+1),
   (∀z∈Submodule.span E s,z*x∈(Submodule.span E s)^(n+1)) →
   x∈(Submodule.span E s)^n:=by
 letI:=auv E hs
 let R:=aur E s
 obtain⟨t,ht,he⟩:=(Submodule.fg_span_iff_fg_span_finset_subset (R:=R) (stuck E s)).mp
  (Ideal.fg_of_isNoetherianRing _)
 refine⟨t.sup (fun p=>p.val.natDegree),fun n hn x hx hz=> ?_⟩
 by_cases h:x=0
 · rw[h];exact zero_mem _
 let p:R:=⟨_,auu hx⟩
 have hh:p∈Submodule.span R (t:Set R):=by
  rw[←he]
  exact Submodule.subset_span (show p∈stuck E s from ⟨n+1,x,h,rfl,hz⟩)
 have aux (g:R) (hg:g∈Submodule.span R (t:Set R)):
   ∀q:R,(q.val*g.val).coeff (n+1)∈(Submodule.span E s)^n:=by
  induction hg using Submodule.span_induction with
  | mem g hg=>exact fun q=>au6 (ht hg) ((le_sup hg).trans hn)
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
end aaa
end
end
section
/-! A filtered version of the polynomial annihilator lemma. High layers
lose exactly one step when a primitive linear factor is divided out. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
variable{G H:Polynomial F}{l:ℕ}
theorem atW(hg:∀i,G.coeff i∈V)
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
theorem auc(hg:∀i,G.coeff i∈V)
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
    have ht:=atW (i:=i) (j:=t) hg hp hh hi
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
end aaa
end
end
section
/-! Separate two independent polynomial coordinates using distant powers of one indeterminate. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
variable{P:Polynomial (Polynomial F)}{J:ℕ}
def auh(J:ℕ):Polynomial (Polynomial F) →+* Polynomial F:=
 evalRingHom (Polynomial.X^J)
theorem aul(J:ℕ)(hn:P.natDegree<n):
  auh J P= ∑i∈range n,P.coeff i*Polynomial.X^(J*i):=by
 change eval _ _=_
 rw[eval_eq_sum_range' hn]
 simp_rw [pow_mul]
theorem auj(J:ℕ)(h:∀i j,(P.coeff i).coeff j∈V)(l:ℕ):
  (auh J P).coeff l∈V:=by
 rw[aul J (Nat.lt_succ_self _),finsetSum_coeff]
 apply Submodule.sum_mem
 intro i _
 rw[coeff_mul_X_pow']
 split_ifs
 · exact h i _
 · exact zero_mem _
theorem auk(h:∀i,(P.coeff i).natDegree<J)(i j:ℕ)(hj:j<J):
  (auh J P).coeff (j+J*i)=(P.coeff i).coeff j:=by
 rw[aul J (show P.natDegree<P.natDegree+i+1 by omega),finsetSum_coeff,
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
theorem aui(P:Polynomial (Polynomial F)):
  ∃J:ℕ, ∀i,(P.coeff i).natDegree<J:=by
 refine⟨(P.support.sup fun i=>(P.coeff i).natDegree)+1,fun i=> ?_⟩
 by_cases hi:i∈P.support
 · exact Nat.lt_succ_of_le (le_sup (f:=fun i=>(P.coeff i).natDegree) hi)
 rw[notMem_support_iff.mp hi,natDegree_zero]
 omega
end aaa
end
end
section
/-! The linear equation of the rational evaluation has the original coefficient generators. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
variable{A B:Polynomial F}{J:ℕ}
def entries(A B:Polynomial F):Set F:=
 Set.range A.coeff ∪ Set.range B.coeff
def avd(E:Type)[Field E][Algebra E F](A B:Polynomial F):=
 Submodule.span E (entries A B)
theorem aud(A B:Polynomial F):(entries A B).Finite:=by
 have h (P:Polynomial F):(Set.range P.coeff).Finite:=by
  apply(Set.finite_singleton (0:F) |>.union (P.support.finite_toSet.image P.coeff)).subset
  rintro _ ⟨i,rfl⟩
  by_cases hi:i∈P.support
  · exact Or.inr ⟨i,hi,rfl⟩
  exact Or.inl (notMem_support_iff.mp hi)
 exact(h A).union (h B)
def aua(A B:Polynomial F):Polynomial (Polynomial F):=
 C A-C B*Polynomial.X
theorem aue(A B:Polynomial F)(J:ℕ):
  auh J (aua A B)=A-B*Polynomial.X^J:=by
 change eval _ _=_
 rw[aua,eval_sub,eval_C,eval_mul,eval_C,eval_X]
theorem auf(E:Type)[Field E][Algebra E F](A B:Polynomial F)(J i:ℕ):
  (auh J (aua A B)).coeff i∈avd E A B:=by
 rw[aue,coeff_sub,coeff_mul_X_pow']
 refine sub_mem (Submodule.subset_span (Or.inl ⟨i,rfl⟩:A.coeff i∈entries A B)) ?_
 split_ifs
 · exact Submodule.subset_span (Or.inr ⟨_,rfl⟩)
 · exact zero_mem _
theorem aug(h:A.natDegree<J)(x:F)
  (hx:∀i,(auh J (aua A B)).coeff i*x∈V):
  ∀z∈avd E A B,z*x∈V:=by
 intro z hz
 rw[aue] at hx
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
theorem aub(h1:1∈avd E A B):
  ∃l:ℕ, ∀n≥l, ∀P:Polynomial (Polynomial F),
  (∀i j,((aua A B*P).coeff i).coeff j∈(avd E A B)^(n+1)) →
   ∀i j,(P.coeff i).coeff j∈(avd E A B)^n:=by
 obtain⟨l,hl⟩:=auG E (aud A B)
 refine⟨l,fun n hn P hp i j=> ?_⟩
 obtain⟨L,hL⟩:=aui P
 let J:=L+A.natDegree+j+1
 have hJ:A.natDegree<J:=by unfold J;omega
 rw[←auk (J:=J) (P:=P) (fun i=>by unfold J;have:=hL i;omega) i j
  (by unfold J;omega)]
 refine auc (auf E A B J) ?_ hn ?_ _
 · intro n hn x hx
   have hh:=aug (V:=(avd E A B)^(n+1)) hJ _ hx
   apply hl n hn _ _ hh
   simpa[avd] using hh _ h1
 · rw[←map_mul]
   exact auj _ hp
end aaa
end
end
section
/-! Primitive evaluation relation and the leading coefficient after division. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
variable{A B:Polynomial F}{P:Polynomial (Polynomial F)}
theorem auz(h:IsCoprime A B):(aua A B).IsPrimitive:=by
 intro r hr
 have ha:=(C_dvd_iff_dvd_coeff _ _).mp hr 0
 have hb:=(C_dvd_iff_dvd_coeff _ _).mp hr 1
 apply h.isUnit_of_dvd'
 · simpa[aua] using ha
 · simpa[aua] using hb
theorem auw{H:Type} [Field H][Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H]{u:H}
  (h:IsCoprime A B)(hb:B≠0)
  (hu:algebraMap (Polynomial F) H B*u=algebraMap (Polynomial F) H A)
  (hp:P.eval₂ (algebraMap (Polynomial F) H) u=0):
  aua A B∣P:=by
 let κ:=algebraMap (Polynomial F) H
 have hz:κ B≠0:=(map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr hb
 have he:(aua A B).map κ=C (-(κ B))*(Polynomial.X-C u):=by
  rw[aua,Polynomial.map_sub,map_C,Polynomial.map_mul,map_C,map_X,mul_sub,
   ←map_mul,neg_mul,hu,map_neg,map_neg]
  ring
 have hh:(Polynomial.X-C u)∣P.map κ:=
  dvd_iff_isRoot.mpr (show IsRoot (P.map κ) u by rw[eval₂_eq_eval_map] at hp;exact hp)
 apply(auz h).dvd_of_fraction_map_dvd_fraction_map (K:=H)
 rw[he]
 obtain⟨w,hw⟩:=(show C (-κ B)∣1 from ((isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hz)).map (C (R:=H))).dvd)
 apply dvd_trans _ hh
 exact⟨w,by rw[mul_right_comm,←hw,one_mul]⟩
theorem auy(hb:B≠0)(hm:(aua A B*P).natDegree≤ m)
  (h:∀i j,(P.coeff i).coeff j∈V):
  ∃Q:Polynomial F,(∀j,Q.coeff j∈V) ∧
   (aua A B*P).coeff m=B*Q:=by
 by_cases hp:P=0
 · exact⟨0,fun _=>by rw[coeff_zero];exact zero_mem _,by simp[hp]⟩
 have hB:(aua A B).coeff 1= -B:=by simp[aua]
 have he:1≤(aua A B).natDegree:=
  le_natDegree_of_ne_zero (hB ▸ neg_ne_zero.mpr hb)
 have hg:aua A B≠0:=by
  intro hg
  exact(neg_ne_zero.mpr hb) (by rw[←hB,hg,coeff_zero])
 rw[natDegree_mul hg hp] at hm
 cases m with
 | zero=>omega
 | succ m=>
  refine⟨-P.coeff m,fun j=>by rw[coeff_neg];exact neg_mem (h _ _),?_⟩
  rw[aua,sub_mul,mul_right_comm (C B),coeff_sub,coeff_C_mul,coeff_mul_X,
   coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by omega:P.natDegree< m+1),
   mul_zero,zero_sub,mul_neg]
end aaa
end
end
section
/-! Changing to an independent center preserves all ranks of constant tuples. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset Module
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F][Algebra E F]{s:Set F}
 {V:Submodule E F}{n m i j:ℕ}{x y:F}
variable{L H:Type} [Field L][Field H][Algebra (Polynomial E) L]
 [IsFractionRing (Polynomial E) L][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H][Algebra L H]{I J:Type}
abbrev afd(H:Type) [Field H] [Algebra (Polynomial F) H]:F →+* H:=
 (algebraMap (Polynomial F) H).comp C
def atz(E F L H:Type)[Field E][Field F][Field L][Field H]
  [Algebra E F][Algebra (Polynomial E) L][Algebra (Polynomial F) H]
  [Algebra L H]:Prop:=
 ∀p:Polynomial E,
  algebraMap L H (algebraMap (Polynomial E) L p) =
   algebraMap (Polynomial F) H (p.map (algebraMap E F))
def aba(L H:Type)[Field L][Field H][Algebra (Polynomial F) H][Algebra L H]
  (V:Submodule E F):Submodule L H:=
 Submodule.span L (afd H '' (V:Set F))
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
theorem atR[Finite I](f:I→ L):
  ∃d:Polynomial E,ν d≠0∧ ∃p:I→ Polynomial E, ∀i,ν (p i)=ν d*f i:=by
 obtain⟨d,hd⟩:=IsLocalization.exist_integer_multiples_of_finite
  (nonZeroDivisors (Polynomial E)) f
 have h (i:I):∃p:Polynomial E,ν p=ν d*f i:=by
  obtain⟨p,hp⟩:=hd i
  exact⟨p,hp.trans (Algebra.smul_def ..)⟩
 choose p hp using h
 exact⟨d,(map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr
  (nonZeroDivisors.ne_zero d.property),p,hp⟩
namespace atz
variable(h:atz E F L H)
include h in
theorem independent[Fintype I]{v:I→F}(hv:LinearIndependent E v):
  LinearIndependent L (afd H ∘ v):=by
 rw[Fintype.linearIndependent_iff] at hv ⊢
 intro c hc i
 obtain⟨d,hd,p,hp⟩:=atR (E:=E) c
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
end atz
end aaa
end
end
section
/-! Extending a tangent derivation along a map to the fraction field
of the quotient. Use explicit quotient-rule witnesses. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open scoped Classical
variable{R E F:Type} [CommRing R][Field E][Field F]
 {φ:R →+* F}{D:Derivation ℤ R R}
def Fractions(φ:R →+* F):Prop:=
 ∀x, ∃a b,φ b≠0∧φ a=x*φ b
def aty(φ:R →+* F)(D:Derivation ℤ R R)(x y:F):=
 ∃a b,φ b≠0∧φ a=x*φ b∧φ (D a)=y*φ b+x*φ (D b)
namespace aty
variable{x y z w:F}
theorem auA(φ:R →+* F)(D:Derivation ℤ R R)(a:R):
  aty φ D (φ a) (φ (D a)):=
 ⟨a,1,by simp,by simp,by simp⟩
theorem exists_value(h:Fractions φ)(D:Derivation ℤ R R)(x:F):
  ∃y,aty φ D x y:=by
 obtain⟨a,b,hb,he⟩:=h x
 refine⟨(φ (D a)-x*φ (D b))/φ b,a,b,hb,he,?_⟩
 rw[div_mul_cancel₀ _ hb,sub_add_cancel]
theorem unique(ht:Tangent D (RingHom.ker φ))
  (h:aty φ D x y)(h':aty φ D x z):y=z:=by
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
theorem add(h:aty φ D x y)(h':aty φ D z w):
  aty φ D (x+z) (y+w):=by
 obtain⟨a,b,hb,ha,h₁⟩:=h
 obtain⟨c,d,hd,hc,h₂⟩:=h'
 refine⟨a*d+c*b,b*d,by rw[map_mul];exact mul_ne_zero hb hd,?_,?_⟩
 · rw[map_add,map_mul,map_mul,map_mul,ha,hc];ring
 simp only[map_add,Derivation.leibniz,smul_eq_mul,map_mul,ha,hc,h₁,h₂]
 ring
theorem mul(h:aty φ D x y)(h':aty φ D z w):
  aty φ D (x*z) (x*w+z*y):=by
 obtain⟨a,b,hb,ha,h₁⟩:=h
 obtain⟨c,d,hd,hc,h₂⟩:=h'
 refine⟨a*c,b*d,by rw[map_mul];exact mul_ne_zero hb hd,?_,?_⟩
 · rw[map_mul,map_mul,ha,hc];ring
 simp only[map_add,Derivation.leibniz,smul_eq_mul,map_mul,ha,hc,h₁,h₂]
 ring
end aty
theorem Fractions.extend(h:Fractions φ)(ht:Tangent D (RingHom.ker φ)):
  ∃d:Derivation ℤ F F, ∀a,d (φ a)=φ (D a):=by
 choose g hg using aty.exists_value h D
 let f:F →+ F:=
  { toFun:=g
    map_zero':=(hg 0).unique ht (by simpa using aty.auA φ D 0)
    map_add':=fun x y=>(hg _).unique ht ((hg x).add (hg y)) }
 let d:Derivation ℤ F F:=Derivation.mk' f.toIntLinearMap (fun x y=>
  (hg _).unique ht ((hg x).mul (hg y)))
 exact⟨d,fun a=>(hg _).unique ht (aty.auA φ D a)⟩
theorem agh(P:Ideal R)(hp:P.IsPrime):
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
end aaa
end
end
section
/-! Differentiation in a moving Taylor coordinate. A polynomial is
horizontal exactly when its coefficients solve the Taylor recurrence. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {a b k m n x:ℕ}{A B P Q V W:Polynomial E}
def ai3(d:Derivation ℤ E E):Derivation ℤ (Polynomial E) (Polynomial E):=
 PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs-derivative'.restrictScalars ℤ
theorem ava(d:Derivation ℤ E E)(P:Polynomial E)(i:ℕ):
  (ai3 d P).coeff i=d (P.coeff i)-(i+1:E)*P.coeff (i+1):=by
 change (PolynomialModule.equivPolynomialSelf (d.mapCoeffs P)-derivative P).coeff i=_
 rw[coeff_sub,coeff_derivative,mul_comm]
 rfl
theorem au7(d:Derivation ℤ E E)(a:E):ai3 d (C a)=C (d a):=by
 ext i
 rw[ava,coeff_C,coeff_C,coeff_C]
 split_ifs<;>simp_all
theorem au8(d:Derivation ℤ E E):ai3 d Polynomial.X= -1:=by
 ext i
 rw[ava]
 cases i<;>simp[coeff_X,coeff_one]
 split<;>simp
theorem avb(d:Derivation ℤ E E)(A:Polynomial E):
  (ai3 d A).natDegree≤A.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro i hi
 rw[ava,coeff_eq_zero_of_natDegree_lt hi,
  coeff_eq_zero_of_natDegree_lt (show A.natDegree< i+1 by omega),map_zero,mul_zero,sub_zero]
theorem avc(d:Derivation ℤ E E)(A:Polynomial E):
  (ai3 d A).coeff A.natDegree=d A.leadingCoeff:=by
 rw[ava,coeff_eq_zero_of_natDegree_lt (lt_add_one A.natDegree),mul_zero,sub_zero]
 rfl
def atE(d:Derivation ℤ E E)(n:ℕ)(A:Polynomial E):=
 Polynomial.X^n∣ai3 d A
namespace atE
theorem of_zero(h:ai3 d A=0):atE d n A:=by rw[atE,h];exact dvd_zero _
theorem mono(h:atE d n A)(hm:m≤n):atE d m A:=
 (pow_dvd_pow _ hm).trans h
theorem add(h:atE d n A)(h':atE d n B):atE d n (A+B):=by
 rw[atE,map_add];exact dvd_add h h'
theorem sub(h:atE d n A)(h':atE d n B):atE d n (A-B):=by
 rw[atE,map_sub];exact dvd_sub h h'
theorem mul(h:atE d n A)(h':atE d n B):atE d n (A*B):=by
 rw[atE,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
 exact dvd_add (dvd_mul_of_dvd_right h' _) (dvd_mul_of_dvd_right h _)
theorem drop(h:Polynomial.X^(n+1)∣A):atE d n A:=by
 rw[atE,Polynomial.X_pow_dvd_iff]
 rw[Polynomial.X_pow_dvd_iff] at h
 intro i hi
 rw[ava,h i (by omega),h (i+1) (by omega),map_zero,mul_zero,sub_zero]
theorem auO:atE d n A↔
  ∀i<n,d (A.coeff i)=(i+1:E)*A.coeff (i+1):=by
 simp only[atE,Polynomial.X_pow_dvd_iff,ava,sub_eq_zero]
theorem at9(h:atE d n A)(h₀:A.coeff 0=0)
  (hc:∀i<n,(i+1:E)≠0):Polynomial.X^(n+1)∣A:=by
 apply Polynomial.X_pow_dvd_iff.mpr
 intro i hi
 induction i with
 | zero=>exact h₀
 | succ i ih=>
  exact(mul_eq_zero.mp (((auO.mp h _ (by omega)).symm).trans
   (by rw[ih (by omega),map_zero]))).resolve_left (hc i (by omega))
end atE
end aaa
end
end
section
/-! A single singular shifted determinant on an invariant component
already produces a coprime rational trajectory. Differentiating the
rectangular kernel replaces a separate Wronskian criterion. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {a b k m n x:ℕ}{A B P Q V W:Polynomial E}
theorem au5(h:Approx V W k b A B)
  (hv:¬ Polynomial.X∣V)(hw:¬ Polynomial.X∣W):
  ∃x,k≤x∧x<b∧Nonempty (Primitive V W k x (2*x+2)):=by
 obtain⟨hl,hm⟩:=h.nonzero hv hw
 obtain⟨L,P,Q,hL,hP,hQ,hcop,rfl,rfl⟩:=atV hl hm
 obtain⟨_,ha,hb,hc⟩:=h
 rw[natDegree_mul hL hP] at ha
 rw[natDegree_mul hL hQ] at hb
 let x:=max (P.natDegree-k) (Q.natDegree+k)
 have hx:x=max (P.natDegree-k) (Q.natDegree+k):=rfl
 refine⟨x,by omega,by omega,⟨⟨P,Q,hP,hQ,hcop,by omega,by omega,by omega,?_⟩⟩⟩
 apply auF hL (by omega:L.natDegree+(2*x+2)≤2*b)
 rwa[show L*(V*P+W*Q)=V*(L*P)+W*(L*Q) by ring]
namespace Primitive
variable(p:Primitive V W k x (2*x+2))
theorem auU(hv:¬ Polynomial.X∣V)
  (h₁:atE d (2*x+1) V)(h₂:atE d (2*x+1) W):
  ∃z:E,ai3 d p.A=C z*p.A∧ai3 d p.B=C z*p.B:=by
 obtain⟨L,hL,hA,hB⟩:=(p.kernel (L:=ai3 d p.A) (M:=ai3 d p.B) (k:=1)
  hv (by omega) Dp).mp (by
   refine⟨(avb _ _).trans_lt (Nat.lt_succ_of_le p.aj7),
    (Nat.add_le_add_right (avb _ _) _).trans_lt (Nat.lt_succ_of_le p.aj8),?_⟩
   have hh:=atE.drop (d:=d) (n:=2*x+1) p.adO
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
  (h₁:atE d (2*x+1) V)(h₂:atE d (2*x+1) W):
  ∃q:Primitive V W k x (2*x+2),ai3 d q.A=0∧ai3 d q.B=0:=by
 obtain⟨z,hA,hB⟩:=p.auU hv h₁ h₂
 let a:=p.A.leadingCoeff
 have ha:a≠0:=leadingCoeff_ne_zero.mpr p.ak2
 have h₀:d a=z*a:=by
  rw[show a=p.A.leadingCoeff from rfl,←avc,hA,coeff_C_mul]
  rfl
 have hi:d a⁻¹+a⁻¹*z=0:=by
  have ht:=d.leibniz a a⁻¹
  rw[mul_inv_cancel₀ ha,Derivation.map_one_eq_zero,h₀,smul_eq_mul,smul_eq_mul] at ht
  apply mul_left_cancel₀ ha
  rw[mul_zero]
  linear_combination -ht
 have norm {T:Polynomial E} (hT:ai3 d T=C z*T):
   ai3 d (C a⁻¹*T)=0:=by
  rw[Derivation.leibniz,hT,au7,smul_eq_mul,smul_eq_mul]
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
 refine⟨⟨_,_,mul_ne_zero hu p.ak2,mul_ne_zero hu p.auE,hcop,
  (hd _).trans_le p.aj7,by rw[hd];exact p.aj8,by rw[hd,hd];exact p.full,?_⟩,
  norm hA,norm hB⟩
 rw[show V*(C a⁻¹*p.A)+W*(C a⁻¹*p.B)=C a⁻¹*(V*p.A+W*p.B) by ring]
 exact dvd_mul_of_dvd_right p.adO _
end Primitive
end aaa
end
end
section
/-! Horizontal Taylor polynomials are translates of polynomials over the
constant field. In degree below the characteristic, specialization at
the moving center is injective on such polynomials. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {a b k m n x:ℕ}{A B P Q V W:Polynomial E}
variable{u:E}
def ab0(d:Derivation ℤ E E):Derivation ℤ (Polynomial E) (Polynomial E):=
 PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs
theorem ab2(d:Derivation ℤ E E)(P:Polynomial E)(i:ℕ):
  (ab0 d P).coeff i=d (P.coeff i):=rfl
theorem ab1(d:Derivation ℤ E E)(a:E):
  ab0 d (C a)=C (d a):=by
 ext i;rw[ab2,coeff_C,coeff_C];split<;>simp
theorem ave(hu:d u=1)(P:Polynomial E):
  ai3 d (taylor u P)=taylor u (ab0 d P):=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add _ p q,map_add,hp,hq,map_add,map_add]
 | monomial n a=>
  induction n with
  | zero=>
   rw[←C_mul_X_pow_eq_monomial,pow_zero,mul_one,taylor_C,au7,ab1,taylor_C]
  | succ n ih=>
   have hX:ab0 d Polynomial.X=0:=by
    ext i;rw[ab2,coeff_X];split<;>simp
   rw[aoq,taylor_mul,Derivation.leibniz,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,ih,hX,
    taylor_X,map_add _ Polynomial.X,au8,au7,hu,map_one,neg_add_cancel,
    mul_zero,zero_add,mul_zero,zero_add,taylor_mul,taylor_X]
theorem au9(hu:d u=1)(hp:ai3 d P=0):
  ab0 d (taylor (-u) P)=0:=by
 have hh:=ave hu (taylor (-u) P)
 rw[taylor_taylor,add_neg_cancel,taylor_zero,hp] at hh
 have he:=congrArg (taylor (-u)) hh.symm
 rwa[taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at he
theorem const_zero(hu:d u=1)(hp:ab0 d P=0)
  (hc:∀i<P.natDegree,(i+1:E)≠0)(he:eval u P=0):P=0:=by
 have hh:atE d P.natDegree (taylor u P):=
  atE.of_zero (by rw[ave hu,hp,map_zero])
 have h0:(taylor u P).coeff 0=0:=by rw[coeff_zero_eq_eval_zero,taylor_eval,zero_add,he]
 have hs:(taylor u P).natDegree<P.natDegree+1:=by rw[natDegree_taylor];omega
 have h:=au3 hs (hh.at9 h0 hc)
 have he:=congrArg (taylor (-u)) h
 rwa[taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at he
theorem atT(φ:F →+* E)(hd:∀x,d (φ x)=0)(p:Polynomial F):
  ab0 d (p.map φ)=0:=by
 ext i;rw[ab2,coeff_map,hd,coeff_zero]
end aaa
end
end
section
/-! Derivations in the two rational function fields. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
def afS(k:Type)[Field k][Algebra (Polynomial k) E]
  (d:Derivation ℤ E E):=
 ∀p:Polynomial k,d (algebraMap (Polynomial k) E p)=algebraMap (Polynomial k) E (derivative p)
theorem aun(k E:Type)[Field k][Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E]:Fractions (algebraMap (Polynomial k) E):=by
 intro z
 obtain⟨p,q,hq,h⟩:=IsFractionRing.div_surjective (Polynomial k) z
 have hn:algebraMap (Polynomial k) E q≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr (nonZeroDivisors.ne_zero hq)
 exact⟨p,q,hn,(div_eq_iff hn).mp h⟩
theorem auD(k E:Type)[Field k][Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E]:∃d:Derivation ℤ E E,afS k d:=by
 let D:Derivation ℤ (Polynomial k) (Polynomial k):=derivative'.restrictScalars ℤ
 apply(aun k E).extend (D:=D)
 intro f hf
 have h0:=IsFractionRing.injective (Polynomial k) E
  ((RingHom.mem_ker.mp hf).trans (map_zero _).symm)
 rw[h0,map_zero]
 exact zero_mem _
theorem afS.var(h:afS k d):d (ν Polynomial.X)=1:=by
 rw[h,derivative_X,map_one]
theorem afS.constant(h:afS k d)(a:k):
  d (afd E a)=0:=by
 change d (ν (C a))=0
 rw[h,derivative_C,map_zero]
variable[Algebra k F]
def auo(k E F H:Type)[Field k][Field E][Field F][Field H]
  [Algebra k F][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  [Algebra (Polynomial F) H][IsFractionRing (Polynomial F) H]:E →+* H:=
 IsFractionRing.lift (g:=(algebraMap (Polynomial F) H).comp (mapRingHom (algebraMap k F)))
  ((IsFractionRing.injective ..).comp (Polynomial.map_injective _ (algebraMap k F).injective))
theorem aup(p:Polynomial k):
  auo k E F H (ν p)=κ (p.map (algebraMap k F)):=
 IsFractionRing.lift_algebraMap _ p
variable[Algebra E H]
theorem atz.deriv(h:atz k F E H)
  (he:afS k d)(hf:afS F δ)(a:E):
  δ (algebraMap E H a)=algebraMap E H (d a):=by
 let f:=algebraMap E H
 have hp (p:Polynomial k):δ (f (ν p))=f (d (ν p)):=by
  unfold f
  rw[he,h,h,hf,derivative_map]
 obtain⟨p,q,hq,h'⟩:=aun k E a
 apply mul_left_cancel₀ ((map_ne_zero_iff f f.injective).mpr hq)
 have hh:=hp p
 rw[h',map_mul,Derivation.leibniz,Derivation.leibniz,hp q,map_add,
  smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,map_mul,map_mul] at hh
 exact add_left_cancel hh
end aaa
end
end
section
/-! Specialization of regular rational functions from the independent center. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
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
def atG(v x:F)(a:H):=
 ∃p q:Polynomial F,eval v q≠0∧eval v p=x*eval v q∧κ p=a*κ q
theorem atG.add(h:atG v x a)(g:atG v y b):atG v (x+y) (a+b):=by
 obtain⟨p,q,hq,hp,hp'⟩:=h
 obtain⟨r,s,hs,hr,hr'⟩:=g
 refine⟨p*s+q*r,q*s,by rw[eval_mul];exact mul_ne_zero hq hs,?_,?_⟩
 · rw[eval_add,eval_mul,eval_mul,eval_mul,hp,hr];ring
 · rw[map_add,map_mul,map_mul,map_mul,hp',hr'];ring
theorem atG.mul(h:atG v x a)(g:atG v y b):atG v (x*y) (a*b):=by
 obtain⟨p,q,hq,hp,hp'⟩:=h
 obtain⟨r,s,hs,hr,hr'⟩:=g
 refine⟨p*r,q*s,by rw[eval_mul];exact mul_ne_zero hq hs,?_,?_⟩
 · rw[eval_mul,eval_mul,hp,hr];ring
 · rw[map_mul,map_mul,hp',hr'];ring
theorem atG.zero(h:atG v x a)(ha:a=0):x=0:=by
 subst a
 obtain⟨p,q,hq,hp,hp'⟩:=h
 rw[zero_mul] at hp'
 have he:=(map_eq_zero_iff κ (IsFractionRing.injective ..)).mp hp'
 rw[he,eval_zero] at hp
 exact(mul_eq_zero.mp hp.symm).resolve_right hq
theorem auQ(ρ:E →+* F)[Algebra k F]
  (hc:∀a:k,ρ (afd E a)=algebraMap k F a)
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
theorem atz.auP(h:atz k F E H)(ρ:E →+* F)
  (hc:∀a:k,ρ (afd E a)=algebraMap k F a)(w:E):
  atG (ρ (ν Polynomial.X)) (ρ w) (algebraMap E H w):=by
 obtain⟨p,q,hq,he⟩:=aun k E w
 refine⟨p.map (algebraMap k F),q.map (algebraMap k F),?_,?_,?_⟩
 · rw[auQ ρ hc]
   exact(map_ne_zero_iff _ ρ.injective).mpr hq
 · rw[auQ ρ hc,auQ ρ hc,he,map_mul]
 · rw[←h,←h,he,map_mul]
theorem auR(hc:∀a,atG v (φ (MvPolynomial.C a)) (ψ (MvPolynomial.C a)))
  (hv:∀i,atG v (φ (MvPolynomial.X i)) (ψ (MvPolynomial.X i)))(p:MvPolynomial σ E):
  atG v (φ p) (ψ p):=by
 induction p using MvPolynomial.induction_on with
 | C a=>exact hc a
 | add _ _ h g=>rw[map_add,map_add];exact h.add g
 | mul_X _ i h=>rw[map_mul,map_mul];exact h.mul (hv i)
theorem auS(hc:∀a,atG v (φ (MvPolynomial.C a)) (ψ (MvPolynomial.C a)))
  (hv:∀i,atG v (φ (MvPolynomial.X i)) (ψ (MvPolynomial.X i))):
  RingHom.ker ψ≤RingHom.ker φ:=
 fun p hp=>(auR hc hv p).zero hp
end aaa
end
end
section
/-! A common multiplier for all complementary minors of a shifted pair. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Matrix Polynomial Finset abk.Geometry
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r c s:ℕ}{w:σ→ℕ}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}
theorem auJ{I:Type} [Fintype I][DecidableEq I]
  {M:Matrix I I (MvPolynomial σ E)}{l q:ℕ}
  (u v h:I→ℕ)
  (hh:∀i j,ajX w c (h i) (u i) (v j) (M i j))
  (hu:l+(∑i,u i)≤r + ∑i,v i)(ht:(∑i,h i)≤q)
  (hD:abo w c D):
  abo w (r*c+q) (D^l*M.det):=by
 rw[det_apply',mul_sum]
 refine abo.sum fun π _=> ?_
 rw[←map_intCast (MvPolynomial.C (σ:=σ) (R:=E)),mul_left_comm]
 refine abo.alo ?_ _
 by_cases he: ∏i,M (π i) i=0
 · rw[he,mul_zero]
   exact abo.zero
 have hc (i:I):=hh (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
 apply((hD.pow l).mul (abo.prod (fun i _=>(hc i).2))).mono
 rw[sum_add_distrib,←sum_mul,Equiv.sum_comp π h,←add_assoc,←add_mul]
 refine Nat.add_le_add (Nat.mul_le_mul_right c ?_) ht
 have hu':l+((∑i,(u (π i)-v i))+(∑i,v i))≤r + ∑i,v i:=by
  rw[←sum_add_distrib]
  simp_rw [fun i=>Nat.sub_add_cancel (hc i).1]
  rwa[Equiv.sum_comp π u]
 omega
def atJ(E:Type)[CommRing E](f:Fin k→ Col a b):=
 (1:Matrix (Col a b) (Col a b) E).submatrix f id
theorem atK{R S:Type} [CommRing R][CommRing S]
  (η:R →+* S)(f:Fin k→ Col a b):
  (atJ R f).map η=atJ S f:=by
 ext i j:1
 simp[atJ,Matrix.one_apply]
theorem atM{R:Type} [CommRing R]
  (f:Fin k→ Col a b)(M:Matrix (Col a b) (Fin k) R):
  (atJ R f)*M=M.submatrix f id:=by
 ext i j:1
 change ((1:Matrix (Col a b) (Col a b) R)*M) (f i) j=M (f i) j
 exact congrArg (fun N:Matrix (Col a b) (Fin k) R=>N (f i) j) (Matrix.one_mul M)
theorem atO{R:Type} [CommRing R](e:(Fin m ⊕ Fin k) ≃ Col a b)
  (D:R)(P Q:Polynomial R)(f:Fin k→ Col a b):
  D^aj3 a b*alH e (alV P Q a b m) (atJ R f) =
  D^(∑i,index (f i))*alH e (ak5 D P Q a b m) (atJ R f):=by
 let g:Fin m ⊕ Fin k→R:=Sum.elim (fun _=>1) (fun i=>D^index (f i))
 let h:Fin m ⊕ Fin k→R:=fun i=>D^index (e i)
 have hg:D^(∑i,index (f i))= ∏i,g i:=by
  simp[g,Fintype.prod_sum_type,prod_pow_eq_pow_sum]
 have hh:D^aj3 a b= ∏i,h i:=by
  unfold h aj3
  rw[prod_pow_eq_pow_sum,Equiv.sum_comp e index]
 rw[hh,hg,alH,alH,←det_mul_row,←det_mul_column]
 congr 1
 ext i j
 cases i with
 | inl i=>
  change D^index (e j)*alu P Q i (e j)=1*(D^index (e j)*alu P Q i (e j))
  rw[one_mul]
 | inr i=>
  change D^index (e j)*atJ R f i (e j)=D^index (f i)*atJ R f i (e j)
  simp only[atJ,submatrix_apply,id_eq,Matrix.one_apply]
  split_ifs with he
  · rw[he]
  · rw[mul_zero,mul_zero]
theorem ajS.minor(h:ajS w c s n P Q)(hD:abo w c D)
  (e:(Fin m ⊕ Fin k) ≃ Col a b)(f:Fin k→ Col a b)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (hf:(∑i,index (f i))≤alX t k):
  abo w (alZ d x k t*c+m*s)
   (D^(alX t k - ∑i,index (f i)) *
    alH e (alV P Q a b m) (atJ _ f)):=by
 let L:Fin m ⊕ Fin k→ℕ:=Sum.elim Fin.val (fun i=>index (f i))
 let J:Fin m ⊕ Fin k→ℕ:=Sum.elim (fun _=>s) (fun _=>0)
 refine auJ L (fun i=>index (e i)) J ?_ ?_ ?_ hD
 · rintro (i|i) j
   · exact h.row (i.isLt.trans_le hn) (e j)
   · change ajX w c 0 (index (f i)) (index (e j)) (atJ _ f i (e j))
     simp only[atJ,submatrix_apply,id_eq,Matrix.one_apply]
     split_ifs with he
     · rw[he]
       exact fun _=>⟨le_rfl,abo.one.mono (Nat.zero_le _)⟩
     · exact fun h=>(h rfl).elim
 · rw[Equiv.sum_comp e index,Fintype.sum_sum_type]
   change _+(akA m+(∑i,index (f i)))≤_+aj3 a b
   have:=ak8 ha hb hm hd t
   omega
 · simp[J,Fintype.sum_sum_type]
end aaa
end
end
section
/-! All rectangular completions share the same normalization of their output. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Matrix Polynomial Finset abk.Geometry
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r c s:ℕ}{w:σ→ℕ}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}
theorem auV(ha:A.natDegree≤t)(hb:B.natDegree≤t)
  {f:Fin k→ Col a b}(hf:alX t k<(∑i,index (f i))):
  (atJ F f*alx A B a b k).det=0:=by
 rw[atM,det_apply']
 refine sum_eq_zero fun π _=> ?_
 suffices H: ∏i,(alx A B a b k) (f (π i)) i=0 from (mul_eq_zero_of_right _ H)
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
 simpa only[sum_const,card_univ,Fintype.card_fin,smul_eq_mul,alX,akA] using h
def ajh(φ:MvPolynomial σ E →+* F)(w:σ→ℕ)(m:ℕ)(v:F):=
 ∃g,abo w m g∧φ g=v
theorem ajh.zero:ajh φ w m 0:=⟨0,abo.zero,map_zero _⟩
theorem ajh.sum{ι:Type}{S:Finset ι}{v:ι→F}
  (h:∀i∈S,ajh φ w m (v i)):ajh φ w m (∑i∈S,v i):=by
 choose! g hc he using h
 exact⟨_,abo.sum hc,by rw[map_sum];exact sum_congr rfl he⟩
theorem ajh.alo{v:F}(h:ajh φ w m v)(hc:∀y,φ (MvPolynomial.C y)=ρ y)
  (z:E):ajh φ w m (ρ z*v):=by
 obtain⟨g,hg,rfl⟩:=h
 exact⟨_,hg.alo z,by rw[map_mul,hc]⟩
namespace Common
variable(H:Common φ ρ e D P Q A B)
include H
theorem minor(h:ajS w c s n P Q)(hD:abo w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (f:Fin k→ Col a b):
  ajh φ w (alZ d x k (x+d)*c+m*s)
   (((φ D)^aj3 a b)⁻¹*((φ D)^alX (x+d) k *
    φ (alH e (ak5 D P Q a b m) (atJ _ f)))):=by
 rcases le_or_gt (∑i,index (f i)) (alX (x+d) k) with hf|hf
 · refine⟨_,h.minor hD e f ha hb hm hd hn hf,?_⟩
   apply mul_left_cancel₀ (pow_ne_zero (aj3 a b) H.unit)
   rw[mul_inv_cancel_left₀ (pow_ne_zero _ H.unit)]
   rw[←map_pow,←map_mul,←map_pow,←map_mul]
   apply congrArg φ
   rw[mul_left_comm,atO,←mul_assoc,←pow_add,Nat.sub_add_cancel hf]
 have hc:=H.mul (atJ E f)
 rw[atK,atK,auV (A:=A) (B:=B)
  (by have:=H.aj7;omega) (by have:=H.aj8;omega) hf,mul_zero] at hc
 rw[hc,mul_zero,mul_zero]
 exact ajh.zero
theorem all(h:ajS w c s n P Q)(hD:abo w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (N:Matrix (Fin k) (Col a b) E):
  ajh φ w (alZ d x k (x+d)*c+m*s)
   ((((φ D)^aj3 a b)⁻¹*(φ D)^alX (x+d) k*H.c) *
    (N.map ρ*alx A B a b k).det):=by
 rw[mul_assoc,mul_assoc,←H.mul,←Matrix.mul_one (N.map MvPolynomial.C),
  alO,map_sum,mul_sum,mul_sum]
 refine ajh.sum fun f _=> ?_
 have hh:=(H.minor h hD ha hb hm hd hn f).alo H.coeff (∏i,N i (f i))
 rw[map_mul,map_prod]
 simp_rw [Matrix.map_apply,H.coeff]
 rw[map_prod] at hh
 rw[mul_left_comm ((φ D)^alX (x+d) k),mul_left_comm (((φ D)^aj3 a b)⁻¹)]
 exact hh
end Common
end aaa
end
end
section
/-! Distinct evaluations recover degree-k products in the two blocks independently. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Matrix Polynomial Finset abk.Geometry
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r c s:ℕ}{w:σ→ℕ}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}
def auL(u:Fin k→E)(y:Fin k→Bool)(a b:ℕ):Matrix (Fin k) (Col a b) E:=
 Matrix.of fun i j=>eval (u i) (ak3 (if y i then 1 else 0) (if y i then 0 else 1) j)
theorem auN(ha:A.natDegree+k≤a)(hb:B.natDegree+k≤b)
  (u:Fin k→E)(y:Fin k→Bool)(ρ:E →+* F)(i j:Fin k):
  ((auL u y a b).map ρ*alx A B a b k) i j =
   eval (ρ (u i)) (if y i then A else B)*ρ (u i^j.val):=by
 let U:Polynomial F:=if y i then 1 else 0
 let V:Polynomial F:=if y i then 0 else 1
 let L:=fun i:Fin k=>leval (ρ (u i))
 have hrow (l:Col a b):
   (auL u y a b).map ρ i l=completion U V L a b i l:=by
  change ρ (eval (u i) (ak3 _ _ l))=eval (ρ (u i)) (ak3 U V l)
  cases l<;>cases hy:y i<;>simp[ak3,U,V,hy]
 rw[Matrix.mul_apply]
 simp_rw [hrow]
 rw[←Matrix.mul_apply,akf A B U V L ha hb i j]
 change eval _ _=_
 cases hy:y i<;>simp[U,V,hy]
theorem auM(ha:A.natDegree+k≤a)(hb:B.natDegree+k≤b)
  (u:Fin k→E)(y:Fin k→Bool)(ρ:E →+* F):
  ((auL u y a b).map ρ*alx A B a b k).det =
   (∏i,eval (ρ (u i)) (if y i then A else B))*ρ (vandermonde u).det:=by
 rw[RingHom.map_det,←det_mul_column]
 congr 1
 ext i j
 exact auN ha hb u y ρ i j
theorem Common.at2(H:Common φ ρ e D P Q A B)
  (h:ajS w c s n P Q)(hD:abo w c D)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n)
  (u:Fin k→E)(hu:Function.Injective u)(y:Fin k→Bool):
  ajh φ w (alZ d x k (x+d)*c+m*s)
   ((((φ D)^aj3 a b)⁻¹*(φ D)^alX (x+d) k*H.c) *
    ∏i,eval (ρ (u i)) (if y i then A else B)):=by
 have hh:=(H.all h hD ha hb hm hd hn (auL u y a b)).alo H.coeff
  (vandermonde u).det⁻¹
 rw[auM H.aj7 H.aj8,map_inv₀,←mul_assoc _ _ (ρ (vandermonde u).det),
  mul_left_comm,inv_mul_cancel₀
   ((map_ne_zero_iff _ ρ.injective).mpr (det_vandermonde_ne_zero_iff.mpr hu)),mul_one] at hh
 exact hh
end aaa
end
end
end
end
