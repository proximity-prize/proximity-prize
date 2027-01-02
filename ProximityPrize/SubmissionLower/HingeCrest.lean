import ProximityPrize.SubmissionLower.Arc029
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
namespace aaa.asd
variable{a b c s e f k:ℕ}
/-- The extra cap is on the sum of the two highest jet exponents.
Only a double or a triple can require one unit of this cap. -/
def bhn(a b c s e f:ℕ):=
 let r:=min e f
 min (aaK a b c s r)
  (min (min (a+f+r) (s+f+r)) ((2*s+b+f+r)/2))
theorem kEu(h:ajh a b c s (min e f) k)
  (hA:k≤a+f+min e f)(hS:k≤ s+f+min e f)
  (hB:2*k≤2*s+b+f+min e f):
  ∃j n l u,j≤e∧j+n≤f∧asc a b c s k j n l u:=by
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩:=h
 let j:=min (min e f) (k/3)
 have hj:j≤e:=by unfold j;omega
 have hf:j≤f:=by unfold j;omega
 have hg:3*j≤k:=by unfold j;omega
 have ha:k≤2*a+j:=by unfold j;omega
 have hs:k≤2*s+j:=by unfold j;omega
 have hb:k≤ s+b+j:=by unfold j;omega
 have hc:3*k≤4*s+2*b+j:=by unfold j;omega
 have hx:k≤a+f+j:=by unfold j;omega
 have hy:k≤ s+f+j:=by unfold j;omega
 have hz:2*k≤2*s+b+f+j:=by unfold j;omega
 let n:=min ((k-3*j)/2) (f-j)
 let l:=k-3*j-2*n
 let u:=k-s
 refine⟨j,n,l,u,hj,by unfold n;omega,?_⟩
 constructor<;>simp only[u,l,n]<;>omega
theorem kEj(a b c s e f:ℕ):
  ∃j n l u,j≤e∧j+n≤f∧asc a b c s (bhn a b c s e f) j n l u:=by
 apply kEu
 · have ho:bhn a b c s e f≤aaK a b c s (min e f):=min_le_left ..
   obtain⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩:=auq a b c s (min e f)
   constructor<;>omega
 all_goals unfold bhn;dsimp only;omega
end aaa.asd
end
section
section JetPrelude
noncomputable section
namespace abk.asb
open Finset
variable{m W a b c d i j h k s:ℕ}
variable{R:Type*} [CommRing R]
namespace Jet
variable(J:Jet R)
inductive kEa(l r e H extraCap:ℕ):R→ Prop where
 | base (h a b c d:ℕ) (hl:l≤b+2*c+3*d) (hr:b+2*c+3*d≤r)
   (he:l=b+2*c+3*d→e≤c)(hz:d≤H)(hp:c+d≤extraCap):kEa l r e H extraCap (J.raw h a b c d)
 | zero:kEa l r e H extraCap 0
 | add {x y:R}:kEa l r e H extraCap x→kEa l r e H extraCap y→kEa l r e H extraCap (x+y)
 | sub {x y:R}:kEa l r e H extraCap x→kEa l r e H extraCap y→kEa l r e H extraCap (x-y)
variable{J}{l r e l' r' e' H H' extraCap extraCap':ℕ}{x y:R}
theorem kEa.mul(hx:J.kEa l r e H extraCap x)(hy:J.kEa l' r' e' H' extraCap' y):
  J.kEa (l+l') (r+r') (e+e') (H+H') (extraCap+extraCap') (x*y):=by
 induction hx with
 | zero=>rw[zero_mul];exact .zero
 | add _ _ hx hy=>rw[add_mul];exact .add hx hy
 | sub _ _ hx hy=>rw[sub_mul];exact .sub hx hy
 | base h a b c d h₁ h₂ h₃ h₇ h₉=>
  induction hy with
  | zero=>rw[mul_zero];exact .zero
  | add _ _ hx hy=>rw[mul_add];exact .add hx hy
  | sub _ _ hx hy=>rw[mul_sub];exact .sub hx hy
  | base k p q s u h₄ h₅ h₆ h₈ h₀=>
   rw[auK]
   exact .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
theorem kEa.expand(hx:J.kEa l r e H extraCap x)(hr:r≤r')(he:e'≤e)(hh:H≤H')(hp:extraCap≤extraCap'):
  J.kEa l r' e' H' extraCap' x:=by
 induction hx with
 | zero=>exact .zero
 | add _ _ hx hy=>exact .add hx hy
 | sub _ _ hx hy=>exact .sub hx hy
 | base h a b c d h₁ h₂ h₃ h₇ h₉=>
  exact .base _ _ _ _ _ h₁ (h₂.trans hr) (fun h=>he.trans (h₃ h)) (h₇.trans hh) (h₉.trans hp)
def kEb(J:Jet R)(a b c s k H extraCap:ℕ):Prop:=
 ∃x,J.t^(a+k)∣x∧J.kEa (b+2*c) (b+2*c+s) (c+1) H (c+extraCap) (x-J.raw 0 a b c 0)
theorem kEb.mul{p q v w f:ℕ}(hu:J.kEb a b c s k H extraCap)(hv:J.kEb p q v w f H' extraCap'):
  J.kEb (a+p) (b+q) (c+v) (s+w) (k+f) (H+H') (extraCap+extraCap'):=by
 obtain⟨x,hd,hx⟩:=hu
 obtain⟨y,hg,hy⟩:=hv
 refine⟨x*y,?_,?_⟩
 · rw[show a+p+(k+f)=a+k+(p+f) by omega,pow_add]
   exact mul_dvd_mul hd hg
 have hr:J.kEa (b+2*c) (b+2*c+s) c H (c+extraCap) (J.raw 0 a b c 0):=
  .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
 have hq:J.kEa (q+2*v) (q+2*v+w) v H' (v+extraCap') y:=by
  have ht:J.kEa (q+2*v) (q+2*v+w) v H' (v+extraCap') (J.raw 0 p q v 0):=
   .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  simpa only[sub_add_cancel] using (hy.expand le_rfl (Nat.le_succ _) le_rfl le_rfl).add ht
 have h₁:=hx.mul hq
 have h₂:=hr.mul hy
 rw[show c+1+v=c+(v+1) by omega] at h₁
 have h₃:=h₁.add h₂
 rw[sub_mul,mul_sub,sub_add_sub_cancel,auK] at h₃
 rw[show b+q+2*(c+v)=b+2*c+(q+2*v) by omega,
  show b+2*c+(q+2*v)+(s+w)=b+2*c+s+(q+2*v+w) by omega,add_assoc c v 1,show c+v+(extraCap+extraCap')=c+extraCap+(v+extraCap') by omega]
 exact h₃
theorem kEb.au4(hu:J.kEb a b c s k H extraCap)(hs:s≤ i)(hh:H≤H')(hp:extraCap≤extraCap'):J.kEb a b c i k H' extraCap':=by
 obtain⟨x,hd,hx⟩:=hu
 exact⟨x,hd,hx.expand (by omega) le_rfl hh (by omega)⟩
end Jet
end abk.asb
end
end JetPrelude
noncomputable section
namespace abk.asb
open Finset
variable{m W a b c d i j h k s:ℕ}
variable{R:Type*} [CommRing R]
namespace Jet
variable{J:Jet R}
theorem Hit.kEf(hp:J.Hit):J.kEb 1 0 0 1 1 0 0:=by
 refine⟨J.L,?_,?_⟩
 · exact hp.next
 rw[show(J.L)-J.raw 0 1 0 0 0 =
   0-J.raw 1 0 1 0 0 by
  unfold L raw
  ring]
 exact .sub (.zero) (.base 1 0 1 0 0 Dp Dp Dp Dp Dp)
theorem Hit.kEi(hp:J.Hit):J.kEb 1 0 0 2 2 0 1:=by
 refine⟨J.M,?_,?_⟩
 · exact hp.arP
 rw[show(J.M)-J.raw 0 1 0 0 0 =
   0-J.raw 1 0 1 0 0+J.raw 2 0 0 1 0 by
  unfold M L raw
  ring]
 exact .add (.sub (.zero) (.base 1 0 1 0 0 Dp Dp Dp Dp Dp)) (.base 2 0 0 1 0 Dp Dp Dp Dp Dp)
theorem Hit.kEh(hp:J.Hit):J.kEb 1 0 0 3 3 1 1:=by
 refine⟨J.N,?_,?_⟩
 · exact hp.aum
 rw[show(J.N)-J.raw 0 1 0 0 0 =
   0-J.raw 1 0 1 0 0+J.raw 2 0 0 1 0-J.raw 3 0 0 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.sub (.zero) (.base 1 0 1 0 0 Dp Dp Dp Dp Dp)) (.base 2 0 0 1 0 Dp Dp Dp Dp Dp)) (.base 3 0 0 0 1 Dp Dp Dp Dp Dp)
theorem Hit.kEc(hp:J.Hit):J.kEb 1 1 0 1 2 0 1:=by
 refine⟨J.v*J.M+J.t*J.L*J.w,?_,?_⟩
 · exact dvd_add (dvd_mul_of_dvd_right hp.arP _) (dvd_mul_of_dvd_left (by rw[pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.next) _)
 rw[show(J.v*J.M+J.t*J.L*J.w)-J.raw 0 1 1 0 0 =
   0-J.raw 1 0 2 0 0+J.raw 1 1 0 1 0 by
  unfold M L raw
  ring]
 exact .add (.sub (.zero) (.base 1 0 2 0 0 Dp Dp Dp Dp Dp)) (.base 1 1 0 1 0 Dp Dp Dp Dp Dp)
theorem Hit.kEg(hp:J.Hit):J.kEb 1 1 0 2 3 1 1:=by
 refine⟨J.v*J.N-J.t^2*J.L*J.z,?_,?_⟩
 · exact dvd_sub (dvd_mul_of_dvd_right hp.aum _) (dvd_mul_of_dvd_left (by rw[show 1+3=2+2 by rfl,pow_add];exact mul_dvd_mul dvd_rfl hp.next) _)
 rw[show(J.v*J.N-J.t^2*J.L*J.z)-J.raw 0 1 1 0 0 =
   0-J.raw 1 0 2 0 0+J.raw 2 0 1 1 0-J.raw 2 1 0 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.sub (.zero) (.base 1 0 2 0 0 Dp Dp Dp Dp Dp)) (.base 2 0 1 1 0 Dp Dp Dp Dp Dp)) (.base 2 1 0 0 1 Dp Dp Dp Dp Dp)
theorem Hit.kEe(hp:J.Hit):J.kEb 1 0 1 2 3 1 1:=by
 refine⟨J.w*J.N+J.t*J.M*J.z,?_,?_⟩
 · exact dvd_add (dvd_mul_of_dvd_right hp.aum _) (dvd_mul_of_dvd_left (by rw[pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.arP) _)
 rw[show(J.w*J.N+J.t*J.M*J.z)-J.raw 0 1 0 1 0 =
   0-J.raw 1 0 1 1 0+J.raw 2 0 0 2 0+J.raw 1 1 0 0 1-J.raw 2 0 1 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.add (.sub (.zero) (.base 1 0 1 1 0 Dp Dp Dp Dp Dp)) (.base 2 0 0 2 0 Dp Dp Dp Dp Dp)) (.base 1 1 0 0 1 Dp Dp Dp Dp Dp)) (.base 2 0 1 0 1 Dp Dp Dp Dp Dp)
theorem Hit.kEd(hp:J.Hit):J.kEb 1 2 0 1 3 1 1:=by
 refine⟨J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v),?_,?_⟩
 · exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hp.aum _) (dvd_mul_of_dvd_right (by rw[show 1+3=2*2 by rfl,pow_mul];exact pow_dvd_pow_of_dvd hp.next 2) _)) (by rw[show 1+3=1+2+1 by rfl,pow_add,pow_add,pow_one];exact mul_dvd_mul (mul_dvd_mul (dvd_mul_right _ _) hp.next) (dvd_add hp.first (dvd_mul_right _ _)))
 rw[show(J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v))-J.raw 0 1 2 0 0 =
   0-J.raw 1 0 3 0 0-J.raw 0 2 0 1 0+J.raw 1 1 1 1 0+J.raw 1 1 1 1 0-J.raw 1 2 0 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.add (.sub (.sub (.zero) (.base 1 0 3 0 0 Dp Dp Dp Dp Dp)) (.base 0 2 0 1 0 Dp Dp Dp Dp Dp)) (.base 1 1 1 1 0 Dp Dp Dp Dp Dp)) (.base 1 1 1 1 0 Dp Dp Dp Dp Dp)) (.base 1 2 0 0 1 Dp Dp Dp Dp Dp)
end Jet
end abk.asb
end
section
section
/-! Multiply the selected identities and the unused factors to obtain a triangular replacement. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.asd.bg6
open abk.asb Finset
variable{a b c d e f h i j l k m n p q r s t u w x y z:ℕ}
 {R:Type*} [CommRing R]{J:Jet R}
theorem plain(h:J.Hit)(a b c:ℕ):J.kEb a b c 0 0 0 0:=by
 refine⟨J.raw 0 a b c 0,?_,by rw[sub_self];exact .zero⟩
 simp only[Jet.raw,pow_zero,one_mul,mul_one,Nat.add_zero]
 exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h.first _) _) _
theorem auB(ht:J.Hit)(h:J.kEb 1 b c s k e f)(i:ℕ):
  J.kEb i (i*b) (i*c) (i*s) (i*k) (i*e) (i*f):=by
 induction i with
 | zero=>simpa using plain ht 0 0 0
 | succ i ih=>
  simp only[Nat.succ_mul]
  exact ih.mul h
theorem pad(ht:J.Hit)(h:J.kEb i j l t k r p)
  (ha:i≤a)(hb:j≤b)(hc:l≤c)(hs:t≤ s)(he:r≤e)(hf:p≤f):
  J.kEb a b c s k e f:=by
 have hm:=h.mul (plain ht (a-i) (b-j) (c-l))
 rw[Nat.add_sub_of_le ha,Nat.add_sub_of_le hb,Nat.add_sub_of_le hc,
  Nat.add_zero,Nat.add_zero,Nat.add_zero,Nat.add_zero] at hm
 exact hm.au4 hs he hf
theorem atI(ht:J.Hit)(he:k=bhn a b c s e f):
  J.kEb a b c s k e f:=by
 obtain⟨j,n,l,u,hj,hf,hp⟩:=(show ∃j n l u,j≤e∧j+n≤f∧asc a b c s k j n l u by rw[he];exact kEj ..)
 obtain⟨r,x,y,g,z,hr,he,hb,hg,hu⟩:=asq hp
 obtain⟨hval,ha,hk,hs,_⟩:=hp
 have hp₁:=(auB ht ht.kEf l).mul (auB ht ht.kEi (n-r))
 have hp₂:=(auB ht ht.kEc r).mul (auB ht ht.kEd x)
 have hp₃:=(auB ht ht.kEg y).mul (auB ht ht.kEe g)
 have hp₄:=((hp₁.mul hp₂).mul hp₃).mul (auB ht ht.kEh z)
 simp only[Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at hp₄
 rw[show l+(n-r)*2+(r*2+x*3)+(y*3+g*3)+z*3=k by omega] at hp₄
 exact pad ht hp₄ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
end aaa.asd.bg6
end
end
section
/-! Eliminate the later rows in derivative-index order, breaking ties by the second-derivative exponent. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.asd.bg6
open abk.asb Finset
variable{a b c d e f h i j l k m n p q r s t u w x y z:ℕ}
 {R:Type*} [CommRing R]{J:Jet R}
variable{F:Type*} [Field F][Algebra F R]{S:Submodule F R}
def auT(w l p a b c d:ℕ):=
 a+bhn a b c (w-(b+2*c+3*d)) (l-d) (p-(c+d))
def fee(w l p m a b c d:ℕ):=m-auT w l p a b c d
theorem auC{v:R}(h:J.kEa i w j l p v)
  (hs:∀h a b c d,i≤b+2*c+3*d→ b+2*c+3*d≤w →
   (i=b+2*c+3*d→j≤c)→d≤l→c+d≤p→J.raw h a b c d∈S):v∈S:=by
 induction h with
 | zero=>exact S.zero_mem
 | add _ _ hx hy=>exact S.add_mem hx hy
 | sub _ _ hx hy=>exact S.sub_mem hx hy
 | base h a b c d h₁ h₂ h₃ h₄ h₅=>exact hs h a b c d h₁ h₂ h₃ h₄ h₅
theorem exchange(hp:J.Hit)(hw:b+2*c+3*d≤w)(hd:d≤l)(hc:c+d≤p)
  (hh:fee w l p m a b c d≤h)
  (hz:∀v,J.t^m∣v→v∈S)
  (hs:∀h' a' b' c' d',b+2*c+3*d≤b'+2*c'+3*d'→ b'+2*c'+3*d'≤w →
   (b+2*c+3*d=b'+2*c'+3*d'→c<c')→d'≤l→c'+d'≤p→J.raw h' a' b' c' d'∈S):
  J.raw h a b c d∈S:=by
 let s:=w-(b+2*c+3*d)
 obtain⟨v,hv,he⟩:=atI hp (show bhn a b c s (l-d) (p-(c+d))=_ from rfl)
 have ht:J.kEa (3*d) (3*d) 0 d d (J.raw h 0 0 0 d):=
  .base _ _ _ _ _ (by omega) (by omega) (by omega) le_rfl (by omega)
 have hm:=he.mul ht
 rw[sub_mul,Jet.auK,zero_add,zero_add] at hm
 have hx:v*J.raw h 0 0 0 d∈S:=by
  apply hz
  have hu:m≤a+bhn a b c s (l-d) (p-(c+d))+h:=by
   unfold fee auT at hh
   unfold s
   omega
  refine(pow_dvd_pow _ hu).trans ?_
  rw[pow_add,Jet.raw]
  exact mul_dvd_mul hv (by simp)
 have hn:=auC (S:=S) hm (fun _ _ _ _ _ h₁ h₂ h₃ h₄ h₅=>
  hs _ _ _ _ _ h₁ (by unfold s at h₂;omega) h₃ (by omega) (by omega))
 simpa only[sub_sub_cancel,Nat.add_zero] using S.sub_mem hx hn
theorem reduce(hp:J.Hit)
  (hz:∀v,J.t^m∣v→v∈S)
  (hs:∀h a b c d,b+2*c+3*d≤w→d≤l→c+d≤p→h<fee w l p m a b c d →
   J.raw h a b c d∈S)
  (hw:b+2*c+3*d≤w)(hd:d≤l)(hc:c+d≤p):J.raw h a b c d∈S:=by
 suffices ∀i j h a b c d,b+2*c+3*d≤w→d≤l→c+d≤p→w-(b+2*c+3*d)< i→w-c<j →
   J.raw h a b c d∈S from this (w+1) (w+1) _ _ _ _ _ hw hd hc (by omega) (by omega)
 intro i
 induction i with
 | zero=>intros;omega
 | succ i ih=>
  intro j
  induction j with
  | zero=>intros;omega
  | succ j jh=>
   intro h a b c d h₁ h₂ hct h₃ h₄
   by_cases hh:h<fee w l p m a b c d
   · exact hs _ _ _ _ _ h₁ h₂ hct hh
   apply exchange hp h₁ h₂ hct (le_of_not_gt hh) hz
   intro h' a' b' c' d' h₅ h₆ h₇ h₈ hct2
   by_cases h₉:b+2*c+3*d=b'+2*c'+3*d'
   · exact jh _ _ _ _ _ h₆ h₈ hct2 (by omega) (by omega)
   exact ih (w+1) _ _ _ _ _ h₆ h₈ hct2 (by omega) (by omega)
end aaa.asd.bg6
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
section
/-! A finite interval checker for all admissible degrees and indices, bounded by each test's list. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
def check(p:ℕ→Bool):ℕ→Bool
 | 0=>true
 | n+1=>p n && check p n
theorem checked{p:ℕ→Bool}(h:check p n=true)(hi:i<n):p i=true:=by
 induction n with
 | zero=>omega
 | succ n ih=>
  rw[check,Bool.and_eq_true] at h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
  · exact h.1
  exact ih h.2 he
def aEO(W:aEl)(p:ℕ→ℕ→Bool):=
 check (fun i=>
  let u:=i+3
  check (fun j=>if u≤3*(j+1) then p (j+1) u else true) (W.limit u)) 111
theorem aP7{p:ℕ→ℕ→Bool}(h:aEO W p=true)
  (ha:possible W b u):p b u=true:=by
 obtain⟨hu,hv,ht,hb⟩:=ha
 obtain⟨i,rfl⟩:∃i,u=i+3:=⟨u-3,by omega⟩
 obtain⟨j,rfl⟩:∃j,b=j+1:=⟨b-1,by omega⟩
 have hh:=checked h (show i<111 by omega)
 have he:=checked hh (show j<W.limit (i+3) from hb)
 exact(ite_eq_left ht).symm.trans he
def aP2(W:aEl):=
 check (fun i=>
  let u:=i+1
  let s:=2*(W.width-1)
  let v:=2*u-1
  decide (v<s∧aPJ W.width u s v (W.agx u))) (109-W.t)
theorem aQa(h:aP2 W=true)
  (hu:0<u)(hv:u+W.t≤109):
  2*u-1<2*(W.width-1) ∧
  aFb W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ))<W.agx u:=by
 obtain⟨i,rfl⟩:∃i,u=i+1:=⟨u-1,by omega⟩
 have hh:=checked h (show i<109-W.t by omega)
 dsimp only at hh
 exact⟨(of_decide_eq_true hh).1,aPK (of_decide_eq_true hh).2⟩
def aP8(W V:aEl)(b u n a v:ℕ):=
 let burden:=n+251+V.agx (109-u-v)
 let m:=target-burden-1
 V.r≤b+a∧V.t≤u+v∧aPe b u (primary.agx u) V.z ∧
  aPe a v (W.agx v) V.z∧burden<target ∧
  (aPo a v m true∨u≤4∧5≤v∧primary.agx v≤ m)
instance:Decidable (aP8 W V b u n a v):=by
 unfold aP8
 dsimp only
 infer_instance
theorem aP9(h:aP8 W V b u n a v):Pair W V b u n a v:=by
 obtain⟨hb,ht,h₁,h₂,h₃,h₄⟩:=h
 refine⟨hb,ht,h₁.sound,h₂.sound,target-(n+251+V.agx (109-u-v))-1,by omega,?_⟩
 exact h₄.imp_left aPt
end aaa.aaq
end
end
section
/-! Integer certificates for the two complementary tests and the terminal small-factor ranges. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
def aQt:aEl:=⟨760,17,8,4,[]⟩
def aQu:aEl:=⟨780,13,5,2,[6]⟩
def aQv:aEl:=⟨800,12,5,1,[7]⟩
def aQw:aEl:=⟨900,12,8,4,[]⟩
def aQx:aEl:=⟨970,6,9,6,[]⟩
def aQy:aEl:=⟨990,8,5,1,[11,5]⟩
def aQk:aEl:=⟨1070,3,7,6,[4]⟩
def aQl:aEl:=⟨1070,3,8,8,[]⟩
def aQm:aEl:=⟨1110,2,6,6,[12,5]⟩
def aQn:aEl:=⟨1350,2,5,1,[17,11,3]⟩
def aQo:aEl:=⟨1350,4,8,4,[]⟩
def aQp:aEl:=⟨1450,7,7,4,[]⟩
def aQq:aEl:=⟨1450,12,6,4,[2]⟩
def aQr:aEl:=⟨1600,5,4,2,[18,14,8]⟩
def aQs:aEl:=⟨1600,11,3,2,[15,12,8,2]⟩
def aQz:=[primary,aQt,aQu,aQv,aQw,aQx,aQy,aQk,
 aQl,aQm,aQn,aQo,aQp,aQq,aQr,aQs]
def Complete:= ∀W∈aQz,W.aEg
def aP0(W V:aEl)(b u n:ℕ):=
 W∈aQz∧V∈aQz∧W.r≤b∧W.t≤u∧aPe b u (primary.agx u) W.z ∧
  n+251+W.agx (109-u)<target ∧
  aEO W (fun e v=>decide (aPo e v (W.agx v) true∨aP8 W V b u n e v))=true ∧
  aEO V (fun e v=>decide (aPo e v (V.agx v) true))=true
instance:Decidable (aP0 W V b u n):=by unfold aP0;infer_instance
theorem aP1(h:aP0 W V b u n)(hc:Complete):
  W.aEg∧V.aEg∧Cascade W V b u n:=by
 obtain⟨hw,hv,hb,hu,h₁,h₂,h₃,h₄⟩:=h
 refine⟨hc W hw,hc V hv,hb,hu,h₁.sound,h₂,fun e v he=> ?_,fun e v he=> ?_⟩
 · exact(of_decide_eq_true (aP7 h₃ he)).imp aPt aP9
 exact aPt (of_decide_eq_true (aP7 h₄ he))
def reduced(u:ℕ):ℕ:=([13,15,17,19,20,20]:List ℕ)[u-3]?.getD 0
def threshold(u:ℕ):ℕ:=
 aPB (([129,111,113,114]:List ℕ)[u-5]?.getD 0)
def terminal(b u:ℕ):=
 (u=5∧13≤b∧b≤17)∨(u=6∧2≤b∧b≤19) ∨
  (u=7∧3≤b∧b≤20)∨(u=8∧3≤b∧b≤20)
instance:Decidable (terminal b u):=by unfold terminal;infer_instance
def aQj(b u n:ℕ):=
 terminal b u∧n=threshold u ∧
 (u=5→aPo b u n false)∧Below b u (251+b) (109+u) n
instance:Decidable (aQj b u n):=by unfold aQj;infer_instance
def aPZ(b u:ℕ):aEl×aEl×ℕ:=
 if u=3 then (aQs,aQq,aPB 40)
 else if u=4 then (aQr,aQp,aPB 45)
 else if u=5 then
  if b≤7 then (aQn,aQo,aPB 65)
  else if b≤11 then (aQy,aQw,aPB 116)
  else if b=12 then (aQv,aQt,threshold 5)
  else (aQu,aQt,threshold 5)
 else if u=6 then (aQm,aQx,threshold 6)
 else if u=7 then (aQk,aQt,threshold 7)
 else (aQl,aQt,threshold 8)
def aP5(b u:ℕ):=
 let p:=aPZ b u
 let n:=p.2.2
 aPo b u (primary.agx u) true ∨
  (aP0 p.1 p.2.1 b u n∧(aPo b u n true∨aQj b u n))
instance:Decidable (aP5 b u):=by unfold aP5;dsimp only;infer_instance
def aP6(b u:ℕ):Bool:=
 if b≤reduced u then decide (aP5 b u) else true
end aaa.aaq
end
end
section
/-! Closed integer checks for every projected test and the complete complementary allocation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
theorem aP3(ht:aQz.all aP2=true)(hw:W∈aQz):
  ∀u:ℕ,0<u→u+W.t≤109 →
   2*u-1<2*(W.width-1) ∧
   aFb W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ))<W.agx u:=
 fun _ hu hv=>aQa (List.all_eq_true.mp ht W hw) hu hv
end aaa.aaq
end
end
section
/-! Exact sum of a positive-part descending arithmetic progression, with no case omitted at a zero endpoint. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def aOe(m s n:ℕ):=
 let j:=min n (m/s+1)
 (2*j*m-j*(j-1)*s)/2
theorem aQc(m s n:ℕ)(h:∀i:ℕ,i<n→i*s≤ m):
  (2*n*m-n*(n-1)*s)/2= ∑i∈range n,(m-i*s):=by
 have he:(∑i∈range n,(m-i*s))+(∑i∈range n,i)*s=n*m:=by
  rw[sum_mul,←sum_add_distrib]
  conv_rhs=>rw[←card_range n,←smul_eq_mul,←sum_const]
  exact sum_congr rfl (fun i hi=>Nat.sub_add_cancel (h i (mem_range.mp hi)))
 have hf:=congrArg (fun z=>z*s) (sum_range_id_mul_two n)
 have hg:2*n*m=2*(∑i∈range n,(m-i*s))+n*(n-1)*s:=by
  linarith only[he,hf]
 rw[hg,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]
theorem aQb(hs:0<s)(m n:ℕ):
  aOe m s n= ∑i∈range n,(m-i*s):=by
 let j:=min n (m/s+1)
 have he (i:ℕ):i<j↔i<n∧i*s≤ m:=by
  rw[show j=min n (m/s+1) from rfl,lt_min_iff,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hs]
 refine(aQc m s j (fun i hi=>((he i).mp hi).2)).trans ?_
 refine sum_subset (range_mono (min_le_left ..)) fun i hi hn=> ?_
 rw[mem_range] at hi hn
 rw[he] at hn
 omega
theorem aP4(f:ℕ→ℕ)(hl:l≤ m)(hm:m≤n):
  ∑i∈range n,f i=((∑i∈range l,f i)+(∑i∈range (m-l),f (l+i)))+
   ∑i∈range (n-m),f (m+i):=by
 rw[←sum_range_add,Nat.add_sub_of_le hl,←sum_range_add,Nat.add_sub_of_le hm]
end aaa.adI
end
end
section
/-! The bounded contact fee splits into three arithmetic progressions with slopes four, three and one. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open abk.Geometry.anM
def aQd(m n e u:ℕ):=
 let l:=min n (min e (u/3)+1)
 let h:=min n (max l ((u-e)/2+1))
 aOe m 4 l+aOe (m-e-3*l) 3 (h-l)+aOe (m-u-h) 1 (n-h)
theorem aQe(m n e u:ℕ):
  aQd m n e u= ∑i∈range n,(m-(i+min (min (3*i) (2*i+e)) u)):=by
 let l:=min n (min e (u/3)+1)
 let h:=min n (max l ((u-e)/2+1))
 have hl:l≤h:=by unfold h l;omega
 have hh:h≤n:=by unfold h;omega
 unfold aQd
 dsimp only
 rw[aQb (by decide),aQb (by decide),aQb (by decide),aP4 _ hl hh]
 refine congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_
 · refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   unfold l at *
   omega
 · refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   unfold h l at *
   omega
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 unfold h l at *
 omega
def aQg(a w l m b c d:ℕ):=
 aQd m (a+1-(b+c+d)) (l-d) (asd.limit b c (w-(b+2*c+3*d)) (l-d))
def aQf(a d n b c r:ℕ):=
 aOe (n-(b+c+r)*d) d (a+1-(b+c+r))
theorem aQi(a w l m:ℕ):
  rows w l (aQg a w l m)=cost a w l m:=by
 refine aG2 fun b c d _ _=> ?_
 rw[aQg,aQe]
 rfl
theorem aQh(hd:0<d)(a w l n:ℕ):
  rows w l (aQf a d n)=aFJ a w l d n:=by
 refine aG2 fun b c r _ _=> ?_
 rw[aQf,aQb hd]
 refine sum_congr rfl fun i _=> ?_
 rw[adW,←Nat.sub_add_eq]
 change n-((b+c+r)*d+i*d)=n-d*(i+b+c+r)
 rw[show(b+c+r)*d+i*d=d*(i+b+c+r) by ring]
end aaa.adI
end
end
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.be3
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
/-- Retain the exponents with n + b + c + d ≤ 314. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def hM3(n:ℕ):=314-n
theorem hM4:Antitone hM3:=by
 intro i j hij
 unfold hM3
 omega
def offset (n : ℕ) := if n ≤ 205 then 0 else n-hM3 n
def bfR(n g:ℕ):Prop:=n≤205∨g≤hM3 n
instance:Decidable (bfR n m):=by unfold bfR;infer_instance
def tiles:=(entries 251 109 30).filter
 (fun x=>x 2+x 3≤47∧bfR x.degree (x 1+x 2+x 3))
theorem afH:x∈tiles↔x.degree≤251∧ord x≤109 ∧
  x 3≤30∧x 2+x 3≤47∧bfR x.degree (x 1+x 2+x 3):=by
 rw[tiles,mem_filter,entry]
 tauto
def charge(m:ℕ)(x:Shape):=
 let i:=offset x.degree
 asd.bg6.fee 109 30 47 (m-i) (x 0-i) (x 1) (x 2) (x 3)
def aav(m:ℕ):= ∑x∈tiles,charge m x
def keys(m:ℕ):=tiles.sigma (fun x=>range (charge m x))
theorem bfU(m:ℕ):(keys m).card=aav m:=by
 simp[keys,card_sigma,aav]
def targets(α:k)(m:ℕ):Submodule k (Image α m):=
 Submodule.span k (Set.range fun j: ↥(keys m)=>col α m j.val.1 j.val.2)
instance bfM:Module.Finite k (targets α m):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem bgc(α:k)(m:ℕ):
  finrank k (targets α m)≤aav m:=by
 rw[targets,←bfU,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem bfT(hx:x∈tiles)(hi:i<charge m x)(α:k):
  col α m x i∈targets α m:=
 Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
theorem bf6(α:k)(h m:ℕ)(ha:a+b+c+d≤251)(hw:b+2*c+3*d≤109)
  (hd:d≤30)(hc:c+d≤47)(htop:bfR (a+b+c+d) (b+c+d)):project α m ((aHr α).raw h a b c d)∈targets α m:=by
 let q:=a+b+c+d
 let i:=offset q
 have hi:i≤a:=by
  unfold i offset q
  unfold bfR at htop
  split<;>omega
 let J:=aHr α
 let U:=(targets α m).comap (project α m)
 let V:=U.comap ((homogeneousComponent q).restrictScalars k)
 let coveredSubspace:=V.comap (LinearMap.mulLeft k (J.u^i))
 have raw (h a b c d:ℕ):J.u^i*J.raw h a b c d=J.raw h (i+a) b c d:=by
  simp only[Jet.raw,pow_add]
  ring
 have hz:∀v,J.t^(m-i)∣v→v∈coveredSubspace:=by
  intro v hv
  change project α m (homogeneousComponent q (J.u^i*v))∈targets α m
  have hh:project α m (homogeneousComponent q (J.u^i*v))=0:=by
   rw[aGV]
   have hh:J.t^m∣J.u^i*v:=by
    refine(pow_dvd_pow _ (show m≤ i+(m-i) by omega)).trans ?_
    rw[pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (adO α).first _) hv
   change aGg α^m∣ _ at hh
   rw[aGg,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
   intro x
   rw[coeff_homogeneousComponent]
   split
   · exact hh x
   exact dvd_zero _
  rw[hh]
  exact Submodule.zero_mem _
 have hs:∀h a b c d,b+2*c+3*d≤109→d≤30→c+d≤47 →
   h<asd.bg6.fee 109 30 47 (m-i) a b c d →
   J.raw h a b c d∈coveredSubspace:=by
  intro h a b c d hw hd hc hh
  change project α m (homogeneousComponent q (J.u^i*J.raw h a b c d))∈targets α m
  rw[raw,homogeneousComponent_of_mem (aGX ..)]
  split
  · rename_i he
    have heq:i+a+b+c+d=q:=by omega
    refine bfT (x:=vec (i+a) b c d) (afH.mpr ?_) ?_ α
    · have he':bfR (i+a+b+c+d) (b+c+d):=by
       have:q≤205∨i=q-hM3 q:=by unfold i offset;split<;>omega
       unfold bfR
       rw[heq]
       omega
      have hq:q≤251:=ha
      rw[adW,ad8]
      exact⟨show i+a+b+c+d≤251 by omega,hw,hd,hc,he'⟩
    rw[charge,adW]
    change h<asd.bg6.fee 109 30 47 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
    rw[heq,show offset q=i by rfl,Nat.add_sub_cancel_left]
    exact hh
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=asd.bg6.reduce (h:=h) (a:=a-i) (adO α) hz hs hw hd hc
 change project α m (homogeneousComponent q (J.u^i*J.raw h (a-i) b c d))∈targets α m at hh
 rw[raw,Nat.add_sub_of_le hi] at hh
 rwa[homogeneousComponent_eq_self (aGX ..)] at hh
theorem bf7(α:k)(h m:ℕ)(ha:a+b+c+d≤251)(hw:b+2*c+3*d≤109)
  (hd:d≤30)(hc:c+d≤47)(htop:bfR (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(aHr α).raw h a b c d)∈targets α m:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←aGd,map_smul]
  exact Submodule.smul_mem _ _ (bf6 α h m ha hw hd hc htop)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial i x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:ahI k):Q*cc Polynomial.X*(aHr α).raw h a b c d =
    Q*(aHr α).raw (h+1) a b c d+α•(Q*(aHr α).raw h a b c d):=by
   rw[aG0,aGd,aGg,aGn,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem bf8(α β:k)(m:ℕ)(ha:a+b+c+d≤251)(hw:b+2*c+3*d≤109)
  (hd:d≤30)(hc:c+d≤47)(htop:bfR (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+aGe α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α m:=by
 rw[add_comm _ (aGe α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=bf7 α 0 m (a:=i) (by omega:i+b+c+d≤251) hw hd hc
  (by
   rcases htop with hl|hg
   · exact Or.inl (by omega)
   exact Or.inr (hg.trans (hM4 (by omega))))
  (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
 simp only[aHr,Jet.raw,pow_zero,one_mul] at ht
 convert ht using 2
 ring
theorem bfW(α β:k)(m:ℕ)(hx:x∈tiles)(P:Polynomial k):
  aFD α β m (monomial x P)∈targets α m:=by
 obtain⟨ha,hw,hl,hc,htop⟩:=afH.mp hx
 rw[adW] at ha
 rw[ad8] at hw
 rw[adW] at htop
 change project α m (aHn α β (monomial x P))∈_
 rw[aGq]
 simp only[map_mul (aHn α β),map_pow (aHn α β),aHo,aHp,Matrix.cons_val]
 have ht:=bf8 α β m ha hw hl hc htop (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change project α m (cc P*(cc (Polynomial.C β)+aGe α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
variable{ι:Type}{pin msg:ι→k}
def collect(k:Type)[Field k](d n:ℕ):=
 aG5 k tiles (fun x=>n-d*x.degree)
def bfS(d n:ℕ):= ∑x∈tiles,(n-d*x.degree)
instance bfG:Module.Finite k (collect k d n):=aHg
theorem bfH:collect k d n≤awu k 251 109 30 d n:=by
 intro F hF
 apply aG7.mpr
 intro x hx
 obtain⟨ha,hb⟩:=aG7.mp hF x hx
 exact⟨(mem_filter.mp ha).1,hb⟩
theorem bcQ(α β:k)(m d n:ℕ):
  (collect k d n).map (aFD α β m)≤targets α m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>bfW α β m (aG7.mp hF x hx).1 _
theorem bfK[Fintype ι](pin msg:ι→k)(m d n:ℕ):
  bfS d n≤Fintype.card ι*aav m+finrank k (aHu pin msg m 251 109 30 d n):=by
 rw[show bfS d n=finrank k (collect k d n) from (aG6 ..).symm]
 refine(aHb (P:=fun i=>Image (pin i) m) (V:=collect k d n)
  (W:=aHu pin msg m 251 109 30 d n) (fun i=>aFD (pin i) (msg i) m)
  (fun G hG he=>aGp.mpr
   ⟨bfH hG,fun i=>aFE.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>
  (Submodule.finrank_mono (bcQ ..)).trans (bgc ..)
theorem kBL[Fintype ι](pin msg:ι→k)(hh:Fintype.card ι*aav m<bfS d n):
  ∃F∈aHu pin msg m 251 109 30 d n,F≠0:=by
 by_contra! he
 have hz:aHu pin msg m 251 109 30 d n= ⊥ :=
  eq_bot_iff.mpr fun F hF=>(Submodule.mem_bot _).mpr (he F hF)
 have ht:=bfK pin msg m d n
 rw[hz,finrank_bot,Nat.add_zero] at ht
 exact hh.not_ge ht
end aaa.adI.be3
end
end
section
section JointRamp
noncomputable section
namespace aaa.adI.be3
open Finset abk.Geometry.anM abk.Geometry abk.asb
open scoped Classical
/-- The cap on c+d adds the segment of slope two to the original row. -/
def hMe(m n r f u:ℕ):=
 let l:=min n (min r (u/3)+1)
 let h:=min n (max l (min f ((u-r)/2)+1))
 let j:=min n (max h (u-(f+r)+1))
 aOe m 4 l+aOe (m-r-3*l) 3 (h-l) +
  aOe (m-(f+r)-2*h) 2 (j-h)+aOe (m-u-j) 1 (n-j)
theorem kD2(m n r f u:ℕ)(hr:r≤f)(l h j:ℕ)
  (hl:l≤h)(hh:h≤j)(hj:j≤n)
  (el:∀a,a<n→(a<l↔a≤r∧3*a≤u))
  (eh:∀a,a<n→l≤a→(a<h↔a≤f∧2*a≤u-r))
  (ej:∀a,a<n→h≤a→(a<j↔a≤u-(f+r))):
  aOe m 4 l+aOe (m-r-3*l) 3 (h-l) +
   aOe (m-(f+r)-2*h) 2 (j-h)+aOe (m-u-j) 1 (n-j) =
   ∑i∈range n,(m-(i+min (min (3*i) (2*i+r)) (min (i+f+r) u))):=by
 rw[aQb Dp,aQb Dp,aQb Dp,aQb Dp]
 conv_rhs=>rw[←Nat.add_sub_of_le hj,sum_range_add,aP4 _ hl hh]
 refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_
 · refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   obtain⟨h1,h2⟩:=(el i (hi.trans_le (hl.trans (hh.trans hj)))).mp hi
   rw[min_eq_left (show 3*i≤2*i+r by omega),
    min_eq_left (le_min (show 3*i≤ i+f+r by omega) h2)]
   omega
 · refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   have hn:l+i<n:=by omega
   have h1:=mt (el (l+i) hn).mpr (by omega)
   obtain⟨h2,h3⟩:=(eh (l+i) hn (by omega)).mp (by omega)
   rw[min_eq_right (show 2*(l+i)+r≤3*(l+i) by omega),
    min_eq_left (le_min (show 2*(l+i)+r≤l+i+f+r by omega) (show 2*(l+i)+r≤u by omega))]
   omega
 · refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   have hn:h+i<n:=by omega
   have h1:=mt (el (h+i) hn).mpr (by omega)
   have h2:=mt (eh (h+i) hn (by omega)).mpr (by omega)
   have h3:=(ej (h+i) hn (by omega)).mp (by omega)
   rw[min_eq_left (show h+i+f+r≤u by omega),
     min_eq_right (le_min (show h+i+f+r≤3*(h+i) by omega) (show h+i+f+r≤2*(h+i)+r by omega))]
   omega
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 have hn:j+i<n:=by omega
 have h1:=mt (el (j+i) hn).mpr (by omega)
 have h2:=mt (eh (j+i) hn (by omega)).mpr (by omega)
 have h3:=mt (ej (j+i) hn (by omega)).mpr (by omega)
 rw[min_eq_right (show u≤j+i+f+r by omega),
   min_eq_right (le_min (show u≤3*(j+i) by omega) (show u≤2*(j+i)+r by omega))]
 omega
theorem hMh(m n r f u:ℕ)(hr:r≤f):
  hMe m n r f u =
   ∑i∈range n,(m-(i+min (min (3*i) (2*i+r)) (min (i+f+r) u))):=by
 let l:=min n (min r (u/3)+1)
 let h:=min n (max l (min f ((u-r)/2)+1))
 let j:=min n (max h (u-(f+r)+1))
 have hl:l≤h:=le_min (min_le_left ..) (le_max_left ..)
 have hh:h≤j:=le_min (min_le_left ..) (le_max_left ..)
 have hj:j≤n:=min_le_left ..
 have el (a:ℕ) (ha:a<n):a<l↔a≤r∧3*a≤u:=by
  unfold l
  rw[lt_min_iff,and_iff_right ha,Nat.lt_succ_iff,le_min_iff,
   Nat.le_div_iff_mul_le Dp,mul_comm]
 have eh (a:ℕ) (ha:a<n) (hb:l≤a):a<h↔a≤f∧2*a≤u-r:=by
  unfold h
  rw[lt_min_iff,and_iff_right ha,lt_max_iff,
   or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff,le_min_iff,
   Nat.le_div_iff_mul_le Dp,mul_comm]
 have ej (a:ℕ) (ha:a<n) (hb:h≤a):a<j↔a≤u-(f+r):=by
  unfold j
  rw[lt_min_iff,and_iff_right ha,lt_max_iff,
   or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff]
 exact kD2 m n r f u hr l h j hl hh hj el eh ej
/-- On the inclined boundary the available room for tickets runs backwards.
The first two pieces decrease, the third is constant, and the last increases. -/
def hMp(m z n r f u:ℕ):=
 let l:=min n (min r (u/3)+1)
 let h:=min n (max l (min f ((u-r)/2)+1))
 let j:=min n (max h (u-(f+r)+1))
 aOe (m-z) 2 l+aOe (m-z-r-l) 1 (h-l) +
  (j-h)*(m-z-(f+r))+aOe (m+n-1-z-u) 1 (n-j)
theorem kD3(m z n r f u:ℕ)(hr:r≤f)(l h j:ℕ)
  (hl:l≤h)(hh:h≤j)(hj:j≤n)
  (el:∀a,a<n→(a<l↔a≤r∧3*a≤u))
  (eh:∀a,a<n→l≤a→(a<h↔a≤f∧2*a≤u-r))
  (ej:∀a,a<n→h≤a→(a<j↔a≤u-(f+r))):
  aOe (m-z) 2 l+aOe (m-z-r-l) 1 (h-l) +
   (j-h)*(m-z-(f+r))+aOe (m+n-1-z-u) 1 (n-j) =
   ∑i∈range n,(m+i-(z+min (min (3*i) (2*i+r)) (min (i+f+r) u))):=by
 rw[aQb Dp,aQb Dp,aQb Dp]
 conv_rhs=>rw[←Nat.add_sub_of_le hj,sum_range_add,aP4 _ hl hh]
 refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_
 · refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   obtain⟨h1,h2⟩:=(el i (hi.trans_le (hl.trans (hh.trans hj)))).mp hi
   rw[min_eq_left (show 3*i≤2*i+r by omega),
    min_eq_left (le_min (show 3*i≤ i+f+r by omega) h2)]
   omega
 · refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   have hn:l+i<n:=by omega
   have h1:=mt (el (l+i) hn).mpr (by omega)
   obtain⟨h2,h3⟩:=(eh (l+i) hn (by omega)).mp (by omega)
   rw[min_eq_right (show 2*(l+i)+r≤3*(l+i) by omega),
    min_eq_left (le_min (show 2*(l+i)+r≤l+i+f+r by omega) (show 2*(l+i)+r≤u by omega))]
   omega
 · have st (x y:ℕ):x*y= ∑_i∈range x,y:=by simp
   rw[st]
   refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   have hn:h+i<n:=by omega
   have h1:=mt (el (h+i) hn).mpr (by omega)
   have h2:=mt (eh (h+i) hn (by omega)).mpr (by omega)
   have h3:=(ej (h+i) hn (by omega)).mp (by omega)
   rw[min_eq_left (show h+i+f+r≤u by omega),
     min_eq_right (le_min (show h+i+f+r≤3*(h+i) by omega) (show h+i+f+r≤2*(h+i)+r by omega))]
   omega
 conv_lhs=>rw[←sum_range_reflect]
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 have hn:j+i<n:=by omega
 have h1:=mt (el (j+i) hn).mpr (by omega)
 have h2:=mt (eh (j+i) hn (by omega)).mpr (by omega)
 have h3:=mt (ej (j+i) hn (by omega)).mpr (by omega)
 rw[min_eq_right (show u≤j+i+f+r by omega),
   min_eq_right (le_min (show u≤3*(j+i) by omega) (show u≤2*(j+i)+r by omega))]
 omega
theorem reverse_eq(m z n r f u:ℕ)(hr:r≤f):
  hMp m z n r f u =
   ∑i∈range n,(m+i-(z+min (min (3*i) (2*i+r)) (min (i+f+r) u))):=by
 let l:=min n (min r (u/3)+1)
 let h:=min n (max l (min f ((u-r)/2)+1))
 let j:=min n (max h (u-(f+r)+1))
 have hl:l≤h:=le_min (min_le_left ..) (le_max_left ..)
 have hh:h≤j:=le_min (min_le_left ..) (le_max_left ..)
 have hj:j≤n:=min_le_left ..
 have el (a:ℕ) (ha:a<n):a<l↔a≤r∧3*a≤u:=by
  unfold l
  rw[lt_min_iff,and_iff_right ha,Nat.lt_succ_iff,le_min_iff,
   Nat.le_div_iff_mul_le Dp,mul_comm]
 have eh (a:ℕ) (ha:a<n) (hb:l≤a):a<h↔a≤f∧2*a≤u-r:=by
  unfold h
  rw[lt_min_iff,and_iff_right ha,lt_max_iff,
   or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff,le_min_iff,
   Nat.le_div_iff_mul_le Dp,mul_comm]
 have ej (a:ℕ) (ha:a<n) (hb:h≤a):a<j↔a≤u-(f+r):=by
  unfold j
  rw[lt_min_iff,and_iff_right ha,lt_max_iff,
   or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff]
 exact kD3 m z n r f u hr l h j hl hh hj el eh ej
def hGv(m b c d:ℕ):=
 let s:=109-(b+2*c+3*d)
 let f:=47-(c+d)
 let r:=min (30-d) f
 let u:=min (asd.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
 hMe m (206-(b+c+d)) r f u
theorem aj4(m b c d:ℕ):
  hGv m b c d= ∑i∈range (206-(b+c+d)),asd.bg6.fee 109 30 47 m i b c d:=by
 dsimp only[hGv]
 rw[hMh _ _ _ _ _ (min_le_right ..)]
 refine sum_congr rfl fun i _=> ?_
 dsimp only[asd.bg6.fee,asd.bg6.auT,asd.bhn,asd.aaK]
 simp only[min_assoc,min_comm,min_left_comm]
end aaa.adI.be3
end
end JointRamp
section JointRows
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.be3
open Finset abk.Geometry.anM abk.Geometry abk.asb
open scoped Classical
/-- Above degree 205 the edge n + b + c + d = 314 cuts each row once. -/
def hM2(g:ℕ):=min (251-205) (109-g)
def clipped(row:ℕ→ℕ→ℕ→ℕ)(b c d:ℕ):=
 if c+d≤47 then row b c d else 0
theorem hMj(F:Shape→ℕ)(row:ℕ→ℕ→ℕ→ℕ)
  (hs:∀b c d,b+2*c+3*d≤109 →
   row b c d= ∑i∈range (206-(b+c+d)+hM2 (b+c+d)),F (vec i b c d)):
  rows 109 30 (clipped row)= ∑x∈tiles,F x:=by
 rw[tiles,sum_filter]
 refine aG2 fun b c d hw _=> ?_
 have h0:∀a,(vec a b c d).degree=a+b+c+d:=by intro a;rw[adW];rfl
 have h1:∀a,(vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3=b+c+d:=fun _=>rfl
 have h2:∀a,(vec a b c d) 2+(vec a b c d) 3=c+d:=fun _=>rfl
 simp only[h0,h1,h2,clipped]
 by_cases hc:c+d≤47
 · simp only[hc,true_and,ite_true,hs b c d hw]
   let t:=206-(b+c+d)+hM2 (b+c+d)
   have ht:t≤251+1-(b+c+d):=by unfold t hM2;omega
   have eq (i:ℕ) (hi:i<251+1-(b+c+d)):
     bfR (i+b+c+d) (b+c+d)↔i<t:=by
    unfold t hM2 bfR hM3
    omega
   refine Eq.trans ?_ (sum_subset (range_mono ht) ?_)
   · refine sum_congr rfl fun i hi=> ?_
     rw[ite_eq_left ((eq i ((mem_range.mp hi).trans_le ht)).mpr (mem_range.mp hi))]
   intro i hi hn
   rw[ite_eq_right (mt (eq i (mem_range.mp hi)).mp (mt mem_range.mpr hn))]
 simp only[hc,false_and,ite_false,sum_const_zero]
def hMq(p q b c d:ℕ):=
 aOe (q-(b+c+d)*p) p (206-(b+c+d)+hM2 (b+c+d))
theorem hMi{p:ℕ}(hp:0<p)(q:ℕ):
  rows 109 30 (clipped (hMq p q))=bfS p q:=by
 refine hMj _ _ ?_
 intro b c d hw
 rw[hMq,aQb hp]
 refine sum_congr rfl fun i _=> ?_
 rw[adW,←Nat.sub_add_eq]
 change q-((b+c+d)*p+i*p)=q-p*(i+b+c+d)
 rw[show(b+c+d)*p+i*p=p*(i+b+c+d) by ring]
/-- Sum a final interval by subtracting its complementary prefix. -/
theorem hMn(F:ℕ→ℕ){t n:ℕ}(h:t≤n):
  (∑i∈range n,F i)-(∑i∈range (n-t),F i) =
  ∑i∈range t,F (n-1-i):=by
 conv_lhs=>lhs;rw[show n=n-t+t by omega,sum_range_add]
 rw[Nat.add_sub_cancel_left]
 conv_lhs=>rw[←sum_range_reflect]
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 rw[show n-t+(t-1-i)=n-1-i by omega]
def hMl(m b c d:ℕ):=
 let g:=b+c+d
 let s:=109-(b+2*c+3*d)
 let f:=47-(c+d)
 let r:=min (30-d) f
 let u:=min (asd.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
 hMp (m+2*g) 314 (109-g) r f u -
  hMp (m+2*g) 314 (109-g-hM2 g) r f u
theorem hMm(m b c d:ℕ)(hw:b+2*c+3*d≤109):
  hMl m b c d =
   ∑j∈range (hM2 (b+c+d)),charge m (vec (206-(b+c+d)+j) b c d):=by
 let g:=b+c+d
 let s:=109-(b+2*c+3*d)
 let f:=47-(c+d)
 let r:=min (30-d) f
 let u:=min (asd.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
 change hMp (m+2*g) 314 (109-g) r f u-hMp (m+2*g) 314 (109-g-hM2 g) r f u=_
 have hr:r≤f:=min_le_right ..
 have hlen:hM2 g≤109-g:=min_le_right ..
 rw[reverse_eq _ _ _ _ _ _ hr,reverse_eq _ _ _ _ _ _ hr,hMn _ hlen]
 refine sum_congr rfl fun j hj=> ?_
 have hj':j<hM2 g:=mem_range.mp hj
 have hg:g≤109:=by unfold g;omega
 let i:=109-g-1-j
 let a:=206-g+j
 have he:a+b+c+d=206+j:=by unfold a g;omega
 have ho:offset (a+b+c+d)=2*(206+j)-314:=by
  rw[offset,he,ite_eq_right (by omega),hM3]
  omega
 have hi:a-(2*(206+j)-314)=i:=by unfold a i;omega
 have hg':asd.bhn i b c s (30-d) f =
   min (min (3*i) (2*i+r)) (min (i+f+r) u):=by
  dsimp only[asd.bhn,asd.aaK,r,u]
  simp only[min_assoc,min_comm,min_left_comm]
 rw[charge,adW]
 change m+2*g+i-(314+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
  asd.bg6.fee 109 30 47 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
 rw[ho,hi,asd.bg6.fee,asd.bg6.auT,←hg']
 have hrel:2*g+i+(2*(206+j)-314)+i=314:=by unfold i;omega
 generalize asd.bhn i b c s (30-d) f=v
 omega
def hMr(m b c d:ℕ):=hGv m b c d+hMl m b c d
theorem hMo(m:ℕ):rows 109 30 (clipped (hMr m))=aav m:=by
 refine hMj _ _ ?_
 intro b c d hw
 rw[hMr,aj4,hMm m b c d hw,sum_range_add]
 refine congrArg₂ Nat.add ?_ rfl
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 rw[charge,adW]
 change _=asd.bg6.fee 109 30 47 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
 rw[offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]
def fRc(g:ℕ→ℕ→ℕ→ℕ)(d:ℕ):=
 if d≤30 then
  loop (fun c=>loop (fun b=>g b c d) (109-3*d-2*c+1)) ((109-3*d)/2+1) else 0
def capacity:=clipped (hMq 131961 (186*178276))
def hMk:=clipped (hMr 186)
end aaa.adI.be3
end
end JointRows
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.be3.hMd
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
/-- Retain the exponents with n + b + c + d ≤ 249. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def hM3(n:ℕ):=249-n
theorem hM4:Antitone hM3:=by
 intro i j hij
 unfold hM3
 omega
def offset (n : ℕ) := if n ≤ 162 then 0 else n-hM3 n
def bfR(n g:ℕ):Prop:=n≤162∨g≤hM3 n
instance:Decidable (bfR n m):=by unfold bfR;infer_instance
def tiles:=(entries 198 87 24).filter
 (fun x=>x 2+x 3≤38∧bfR x.degree (x 1+x 2+x 3))
theorem afH:x∈tiles↔x.degree≤198∧ord x≤87 ∧
  x 3≤24∧x 2+x 3≤38∧bfR x.degree (x 1+x 2+x 3):=by
 rw[tiles,mem_filter,entry]
 tauto
def charge(m:ℕ)(x:Shape):=
 let i:=offset x.degree
 asd.bg6.fee 87 24 38 (m-i) (x 0-i) (x 1) (x 2) (x 3)
def aav(m:ℕ):= ∑x∈tiles,charge m x
def keys(m:ℕ):=tiles.sigma (fun x=>range (charge m x))
theorem bfU(m:ℕ):(keys m).card=aav m:=by
 simp[keys,card_sigma,aav]
def targets(α:k)(m:ℕ):Submodule k (Image α m):=
 Submodule.span k (Set.range fun j: ↥(keys m)=>col α m j.val.1 j.val.2)
instance bfM:Module.Finite k (targets α m):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem bgc(α:k)(m:ℕ):
  finrank k (targets α m)≤aav m:=by
 rw[targets,←bfU,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem bfT(hx:x∈tiles)(hi:i<charge m x)(α:k):
  col α m x i∈targets α m:=
 Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
theorem bf6(α:k)(h m:ℕ)(ha:a+b+c+d≤198)(hw:b+2*c+3*d≤87)
  (hd:d≤24)(hc:c+d≤38)(htop:bfR (a+b+c+d) (b+c+d)):project α m ((aHr α).raw h a b c d)∈targets α m:=by
 let q:=a+b+c+d
 let i:=offset q
 have hi:i≤a:=by
  unfold i offset q
  unfold bfR at htop
  split<;>omega
 let J:=aHr α
 let U:=(targets α m).comap (project α m)
 let V:=U.comap ((homogeneousComponent q).restrictScalars k)
 let coveredSubspace:=V.comap (LinearMap.mulLeft k (J.u^i))
 have raw (h a b c d:ℕ):J.u^i*J.raw h a b c d=J.raw h (i+a) b c d:=by
  simp only[Jet.raw,pow_add]
  ring
 have hz:∀v,J.t^(m-i)∣v→v∈coveredSubspace:=by
  intro v hv
  change project α m (homogeneousComponent q (J.u^i*v))∈targets α m
  have hh:project α m (homogeneousComponent q (J.u^i*v))=0:=by
   rw[aGV]
   have hh:J.t^m∣J.u^i*v:=by
    refine(pow_dvd_pow _ (show m≤ i+(m-i) by omega)).trans ?_
    rw[pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (adO α).first _) hv
   change aGg α^m∣ _ at hh
   rw[aGg,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
   intro x
   rw[coeff_homogeneousComponent]
   split
   · exact hh x
   exact dvd_zero _
  rw[hh]
  exact Submodule.zero_mem _
 have hs:∀h a b c d,b+2*c+3*d≤87→d≤24→c+d≤38 →
   h<asd.bg6.fee 87 24 38 (m-i) a b c d →
   J.raw h a b c d∈coveredSubspace:=by
  intro h a b c d hw hd hc hh
  change project α m (homogeneousComponent q (J.u^i*J.raw h a b c d))∈targets α m
  rw[raw,homogeneousComponent_of_mem (aGX ..)]
  split
  · rename_i he
    have heq:i+a+b+c+d=q:=by omega
    refine bfT (x:=vec (i+a) b c d) (afH.mpr ?_) ?_ α
    · have he':bfR (i+a+b+c+d) (b+c+d):=by
       have:q≤162∨i=q-hM3 q:=by unfold i offset;split<;>omega
       unfold bfR
       rw[heq]
       omega
      have hq:q≤198:=ha
      rw[adW,ad8]
      exact⟨show i+a+b+c+d≤198 by omega,hw,hd,hc,he'⟩
    rw[charge,adW]
    change h<asd.bg6.fee 87 24 38 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
    rw[heq,show offset q=i by rfl,Nat.add_sub_cancel_left]
    exact hh
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=asd.bg6.reduce (h:=h) (a:=a-i) (adO α) hz hs hw hd hc
 change project α m (homogeneousComponent q (J.u^i*J.raw h (a-i) b c d))∈targets α m at hh
 rw[raw,Nat.add_sub_of_le hi] at hh
 rwa[homogeneousComponent_eq_self (aGX ..)] at hh
theorem bf7(α:k)(h m:ℕ)(ha:a+b+c+d≤198)(hw:b+2*c+3*d≤87)
  (hd:d≤24)(hc:c+d≤38)(htop:bfR (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(aHr α).raw h a b c d)∈targets α m:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←aGd,map_smul]
  exact Submodule.smul_mem _ _ (bf6 α h m ha hw hd hc htop)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial i x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:ahI k):Q*cc Polynomial.X*(aHr α).raw h a b c d =
    Q*(aHr α).raw (h+1) a b c d+α•(Q*(aHr α).raw h a b c d):=by
   rw[aG0,aGd,aGg,aGn,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem bf8(α β:k)(m:ℕ)(ha:a+b+c+d≤198)(hw:b+2*c+3*d≤87)
  (hd:d≤24)(hc:c+d≤38)(htop:bfR (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+aGe α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α m:=by
 rw[add_comm _ (aGe α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=bf7 α 0 m (a:=i) (by omega:i+b+c+d≤198) hw hd hc
  (by
   rcases htop with hl|hg
   · exact Or.inl (by omega)
   exact Or.inr (hg.trans (hM4 (by omega))))
  (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
 simp only[aHr,Jet.raw,pow_zero,one_mul] at ht
 convert ht using 2
 ring
theorem bfW(α β:k)(m:ℕ)(hx:x∈tiles)(P:Polynomial k):
  aFD α β m (monomial x P)∈targets α m:=by
 obtain⟨ha,hw,hl,hc,htop⟩:=afH.mp hx
 rw[adW] at ha
 rw[ad8] at hw
 rw[adW] at htop
 change project α m (aHn α β (monomial x P))∈_
 rw[aGq]
 simp only[map_mul (aHn α β),map_pow (aHn α β),aHo,aHp,Matrix.cons_val]
 have ht:=bf8 α β m ha hw hl hc htop (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change project α m (cc P*(cc (Polynomial.C β)+aGe α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
variable{ι:Type}{pin msg:ι→k}
def collect(k:Type)[Field k](d n:ℕ):=
 aG5 k tiles (fun x=>n-d*x.degree)
def bfS(d n:ℕ):= ∑x∈tiles,(n-d*x.degree)
instance bfG:Module.Finite k (collect k d n):=aHg
theorem bfH:collect k d n≤awu k 198 87 24 d n:=by
 intro F hF
 apply aG7.mpr
 intro x hx
 obtain⟨ha,hb⟩:=aG7.mp hF x hx
 exact⟨(mem_filter.mp ha).1,hb⟩
theorem bcQ(α β:k)(m d n:ℕ):
  (collect k d n).map (aFD α β m)≤targets α m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>bfW α β m (aG7.mp hF x hx).1 _
end aaa.adI.be3.hMd
end
section JointRamp
noncomputable section
namespace aaa.adI.be3.hMd
open Finset abk.Geometry.anM abk.Geometry abk.asb
open scoped Classical
def hGv(m b c d:ℕ):=
 let s:=87-(b+2*c+3*d)
 let f:=38-(c+d)
 let r:=min (24-d) f
 let u:=min (asd.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
 hMe m (163-(b+c+d)) r f u
theorem aj4(m b c d:ℕ):
  hGv m b c d= ∑i∈range (163-(b+c+d)),asd.bg6.fee 87 24 38 m i b c d:=by
 dsimp only[hGv]
 rw[hMh _ _ _ _ _ (min_le_right ..)]
 refine sum_congr rfl fun i _=> ?_
 dsimp only[asd.bg6.fee,asd.bg6.auT,asd.bhn,asd.aaK]
 simp only[min_assoc,min_comm,min_left_comm]
end aaa.adI.be3.hMd
end
end JointRamp
section JointRows
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.be3.hMd
open Finset abk.Geometry.anM abk.Geometry abk.asb
open scoped Classical
/-- Above degree 162 the edge n + b + c + d = 249 cuts each row once. -/
def hM2(g:ℕ):=min (198-162) (87-g)
def clipped(row:ℕ→ℕ→ℕ→ℕ)(b c d:ℕ):=
 if c+d≤38 then row b c d else 0
theorem hMj(F:Shape→ℕ)(row:ℕ→ℕ→ℕ→ℕ)
  (hs:∀b c d,b+2*c+3*d≤87 →
   row b c d= ∑i∈range (163-(b+c+d)+hM2 (b+c+d)),F (vec i b c d)):
  rows 87 24 (clipped row)= ∑x∈tiles,F x:=by
 rw[tiles,sum_filter]
 refine aG2 fun b c d hw _=> ?_
 have h0:∀a,(vec a b c d).degree=a+b+c+d:=by intro a;rw[adW];rfl
 have h1:∀a,(vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3=b+c+d:=fun _=>rfl
 have h2:∀a,(vec a b c d) 2+(vec a b c d) 3=c+d:=fun _=>rfl
 simp only[h0,h1,h2,clipped]
 by_cases hc:c+d≤38
 · simp only[hc,true_and,ite_true,hs b c d hw]
   let t:=163-(b+c+d)+hM2 (b+c+d)
   have ht:t≤198+1-(b+c+d):=by unfold t hM2;omega
   have eq (i:ℕ) (hi:i<198+1-(b+c+d)):
     bfR (i+b+c+d) (b+c+d)↔i<t:=by
    unfold t hM2 bfR hM3
    omega
   refine Eq.trans ?_ (sum_subset (range_mono ht) ?_)
   · refine sum_congr rfl fun i hi=> ?_
     rw[ite_eq_left ((eq i ((mem_range.mp hi).trans_le ht)).mpr (mem_range.mp hi))]
   intro i hi hn
   rw[ite_eq_right (mt (eq i (mem_range.mp hi)).mp (mt mem_range.mpr hn))]
 simp only[hc,false_and,ite_false,sum_const_zero]
def hMq(p q b c d:ℕ):=
 aOe (q-(b+c+d)*p) p (163-(b+c+d)+hM2 (b+c+d))
theorem hMi{p:ℕ}(hp:0<p)(q:ℕ):
  rows 87 24 (clipped (hMq p q))=bfS p q:=by
 refine hMj _ _ ?_
 intro b c d hw
 rw[hMq,aQb hp]
 refine sum_congr rfl fun i _=> ?_
 rw[adW,←Nat.sub_add_eq]
 change q-((b+c+d)*p+i*p)=q-p*(i+b+c+d)
 rw[show(b+c+d)*p+i*p=p*(i+b+c+d) by ring]
/-- Sum a final interval by subtracting its complementary prefix. -/
theorem hMn(F:ℕ→ℕ){t n:ℕ}(h:t≤n):
  (∑i∈range n,F i)-(∑i∈range (n-t),F i) =
  ∑i∈range t,F (n-1-i):=by
 conv_lhs=>lhs;rw[show n=n-t+t by omega,sum_range_add]
 rw[Nat.add_sub_cancel_left]
 conv_lhs=>rw[←sum_range_reflect]
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 rw[show n-t+(t-1-i)=n-1-i by omega]
def hMl(m b c d:ℕ):=
 let g:=b+c+d
 let s:=87-(b+2*c+3*d)
 let f:=38-(c+d)
 let r:=min (24-d) f
 let u:=min (asd.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
 hMp (m+2*g) 249 (87-g) r f u -
  hMp (m+2*g) 249 (87-g-hM2 g) r f u
theorem hMm(m b c d:ℕ)(hw:b+2*c+3*d≤87):
  hMl m b c d =
   ∑j∈range (hM2 (b+c+d)),charge m (vec (163-(b+c+d)+j) b c d):=by
 let g:=b+c+d
 let s:=87-(b+2*c+3*d)
 let f:=38-(c+d)
 let r:=min (24-d) f
 let u:=min (asd.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
 change hMp (m+2*g) 249 (87-g) r f u-hMp (m+2*g) 249 (87-g-hM2 g) r f u=_
 have hr:r≤f:=min_le_right ..
 have hlen:hM2 g≤87-g:=min_le_right ..
 rw[reverse_eq _ _ _ _ _ _ hr,reverse_eq _ _ _ _ _ _ hr,hMn _ hlen]
 refine sum_congr rfl fun j hj=> ?_
 have hj':j<hM2 g:=mem_range.mp hj
 have hg:g≤87:=by unfold g;omega
 let i:=87-g-1-j
 let a:=163-g+j
 have he:a+b+c+d=163+j:=by unfold a g;omega
 have ho:offset (a+b+c+d)=2*(163+j)-249:=by
  rw[offset,he,ite_eq_right (by omega),hM3]
  omega
 have hi:a-(2*(163+j)-249)=i:=by unfold a i;omega
 have hg':asd.bhn i b c s (24-d) f =
   min (min (3*i) (2*i+r)) (min (i+f+r) u):=by
  dsimp only[asd.bhn,asd.aaK,r,u]
  simp only[min_assoc,min_comm,min_left_comm]
 rw[charge,adW]
 change m+2*g+i-(249+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
  asd.bg6.fee 87 24 38 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
 rw[ho,hi,asd.bg6.fee,asd.bg6.auT,←hg']
 have hrel:2*g+i+(2*(163+j)-249)+i=249:=by unfold i;omega
 generalize asd.bhn i b c s (24-d) f=v
 omega
def hMr(m b c d:ℕ):=hGv m b c d+hMl m b c d
theorem hMo(m:ℕ):rows 87 24 (clipped (hMr m))=aav m:=by
 refine hMj _ _ ?_
 intro b c d hw
 rw[hMr,aj4,hMm m b c d hw,sum_range_add]
 refine congrArg₂ Nat.add ?_ rfl
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 rw[charge,adW]
 change _=asd.bg6.fee 87 24 38 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
 rw[offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]
def fRc(g:ℕ→ℕ→ℕ→ℕ)(d:ℕ):=
 if d≤24 then
  loop (fun c=>loop (fun b=>g b c d) (87-3*d-2*c+1)) ((87-3*d)/2+1) else 0
def capacity:=clipped (hMq 131961 (147*178276-0))
def hMk(m:ℕ):=clipped (hMr m)
end aaa.adI.be3.hMd
end
end JointRows
noncomputable section
namespace aaa.adI.be3.hMd
open Finset
open scoped Classical
theorem hMs:fRc capacity 0=3147502332426∧fRc (hMk 147) 0=10545096 :=Kq
theorem hMt:fRc capacity 1=2961539760687∧fRc (hMk 147) 1=10077496 :=Kq
theorem hMG:fRc capacity 2=2779736809776∧fRc (hMk 147) 2=9611807 :=Kq
theorem hMT:fRc capacity 3=2602203707556∧fRc (hMk 147) 3=9147603 :=Kq
theorem hMU:fRc capacity 4=2429050681890∧fRc (hMk 147) 4=8684578 :=Kq
theorem hMV:fRc capacity 5=2260387960641∧fRc (hMk 147) 5=8222546 :=Kq
theorem hMW:fRc capacity 6=2096325771672∧fRc (hMk 147) 6=7761441 :=Kq
theorem hMX:fRc capacity 7=1936974342846∧fRc (hMk 147) 7=7301317 :=Kq
end aaa.adI.be3.hMd
end
noncomputable section
namespace aaa.adI.be3.hMd
open Finset
open scoped Classical
theorem hMY:fRc capacity 8=1782443902026∧fRc (hMk 147) 8=6842348 :=Kq
theorem hMZ:fRc capacity 9=1632844677075∧fRc (hMk 147) 9=6384828 :=Kq
theorem hMv:fRc capacity 10=1488286895856∧fRc (hMk 147) 10=5929171 :=Kq
theorem hMw:fRc capacity 11=1348880786232∧fRc (hMk 147) 11=5475911 :=Kq
theorem hMx:fRc capacity 12=1214736576066∧fRc (hMk 147) 12=5025702 :=Kq
theorem hMy:fRc capacity 13=1087698080250∧fRc (hMk 147) 13=4587393 :=Kq
theorem hMz:fRc capacity 14=966163395594∧fRc (hMk 147) 14=4154256 :=Kq
theorem hMA:fRc capacity 15=851997924927∧fRc (hMk 147) 15=3735702 :=Kq
end aaa.adI.be3.hMd
end
noncomputable section
namespace aaa.adI.be3.hMd
open Finset
open scoped Classical
theorem hMC:fRc capacity 16=743578573005∧fRc (hMk 147) 16=3324971 :=Kq
theorem hMD:fRc capacity 17=642792462555∧fRc (hMk 147) 17=2932054 :=Kq
theorem hME:fRc capacity 18=547995174318∧fRc (hMk 147) 18=2550141 :=Kq
theorem hMF:fRc capacity 19=461095682880∧fRc (hMk 147) 19=2189821 :=Kq
theorem hMH:fRc capacity 20=380428459635∧fRc (hMk 147) 20=1844217 :=Kq
theorem hMI:fRc capacity 21=307926475857∧fRc (hMk 147) 21=1524546 :=Kq
theorem hMK:fRc capacity 22=241906392618∧fRc (hMk 147) 22=1223872 :=Kq
theorem hML:fRc capacity 23=184327519725∧fRc (hMk 147) 23=954078 :=Kq
end aaa.adI.be3.hMd
end
noncomputable section
namespace aaa.adI.be3.hMd
open Finset
open scoped Classical
theorem hMM:fRc capacity 24=133489021104∧fRc (hMk 147) 24=708156 :=Kq
theorem hMO:fRc capacity 25=0∧fRc (hMk 147) 25=0 :=Kq
theorem hMP:fRc capacity 26=0∧fRc (hMk 147) 26=0 :=Kq
theorem hMQ:fRc capacity 27=0∧fRc (hMk 147) 27=0 :=Kq
theorem hMR:fRc capacity 28=0∧fRc (hMk 147) 28=0 :=Kq
theorem hMS:fRc capacity 29=0∧fRc (hMk 147) 29=0 :=Kq
end aaa.adI.be3.hMd
end
noncomputable section
namespace aaa.adI.be3.hMd
open Finset
open scoped Classical
theorem table(g:ℕ→ℕ→ℕ→ℕ)(data:ℕ→ℕ)(h:∀i:ℕ,i<30→fRc g i=data i):
  rows 87 24 g=loop data 30:=by
 unfold rows
 rw[show 87/3+1=30 by decide,loop_eq,loop_eq]
 exact sum_congr rfl fun i hi=>h i (mem_range.mp hi)
def hM5(i:ℕ):=([3147502332426,2961539760687,2779736809776,2602203707556,2429050681890,2260387960641,2096325771672,1936974342846,1782443902026,1632844677075,1488286895856,1348880786232,1214736576066,1087698080250,966163395594,851997924927,743578573005,642792462555,547995174318,461095682880,380428459635,307926475857,241906392618,184327519725,133489021104,0,0,0,0,0]:List ℕ)[i]?.getD 0
def hM6(i:ℕ):=([10545096,10077496,9611807,9147603,8684578,8222546,7761441,7301317,6842348,6384828,5929171,5475911,5025702,4587393,4154256,3735702,3324971,2932054,2550141,2189821,1844217,1524546,1223872,954078,708156,0,0,0,0,0]:List ℕ)[i]?.getD 0
theorem values(i:ℕ)(hi:i<30):
  fRc capacity i=hM5 i∧fRc (hMk 147) i=hM6 i:=by
 interval_cases i
 · exact hMs
 · exact hMt
 · exact hMG
 · exact hMT
 · exact hMU
 · exact hMV
 · exact hMW
 · exact hMX
 · exact hMY
 · exact hMZ
 · exact hMv
 · exact hMw
 · exact hMx
 · exact hMy
 · exact hMz
 · exact hMA
 · exact hMC
 · exact hMD
 · exact hME
 · exact hMF
 · exact hMH
 · exact hMI
 · exact hMK
 · exact hML
 · exact hMM
 · exact hMO
 · exact hMP
 · exact hMQ
 · exact hMR
 · exact hMS
theorem ftB:bfS 131961 (147*178276-0)=34230313367217:=by
 rw[←hMi (show 0<131961 by decide) _]
 refine Eq.trans (table capacity hM5 (fun i hi=>(values i hi).1)) ?_
 decide+kernel
theorem ftC:aav 147=130739051:=by
 rw[←hMo 147]
 refine Eq.trans (table (hMk 147) hM6 (fun i hi=>(values i hi).2)) ?_
 decide+kernel
end aaa.adI.be3.hMd
end
end
section
noncomputable section
namespace aaa.adI.be3
open Finset
open scoped Classical
theorem hMs:fRc capacity 0=7843438991556∧fRc hMk 0=26220733 :=Kq
theorem hMU:fRc capacity 4=6394644687300∧fRc hMk 4=22504981 :=Kq
theorem hMY:fRc capacity 8=5059930953060∧fRc hMk 8=18823405 :=Kq
theorem hMx:fRc capacity 12=3848300178084∧fRc hMk 12=15177285 :=Kq
theorem hMC:fRc capacity 16=2768754751620∧fRc hMk 16=11598621 :=Kq
theorem hMH:fRc capacity 20=1847306738130∧fRc hMk 20=8233210 :=Kq
theorem hMM:fRc capacity 24=1099730898210∧fRc hMk 24=5224591 :=Kq
theorem hMR:fRc capacity 28=536417553126∧fRc hMk 28=2727446 :=Kq
theorem kE5:fRc capacity 32=0∧fRc hMk 32=0 :=Kq
theorem kE9:fRc capacity 36=0∧fRc hMk 36=0 :=Kq
end aaa.adI.be3
end
end
section
noncomputable section
namespace aaa.adI.be3
open Finset
open scoped Classical
theorem hMt:fRc capacity 1=7471037680215∧fRc hMk 1=25287506 :=Kq
theorem hMV:fRc capacity 5=6049919544471∧fRc hMk 5=21581858 :=Kq
theorem hMZ:fRc capacity 9=4745132576055∧fRc hMk 9=17907826 :=Kq
theorem hMy:fRc capacity 13=3565679164215∧fRc hMk 13=14274370 :=Kq
theorem hMD:fRc capacity 17=2523355702464∧fRc hMk 17=10734196 :=Kq
theorem hMI:fRc capacity 21=1644420564693∧fRc hMk 21=7445600 :=Kq
theorem hMO:fRc capacity 25=941943279861∧fRc hMk 25=4549173 :=Kq
theorem hMS:fRc capacity 29=426367117620∧fRc hMk 29=2208591 :=Kq
theorem kE6:fRc capacity 33=0∧fRc hMk 33=0 :=Kq
end aaa.adI.be3
end
end
section
noncomputable section
namespace aaa.adI.be3
open Finset
open scoped Classical
theorem hMG:fRc capacity 2=7105344417504∧fRc hMk 2=24357465 :=Kq
theorem hMW:fRc capacity 6=5712465099600∧fRc hMk 6=20660561 :=Kq
theorem hMv:fRc capacity 10=4438167546336∧fRc hMk 10=16994633 :=Kq
theorem hMz:fRc capacity 14=3291454146960∧fRc hMk 14=13376321 :=Kq
theorem hME:fRc capacity 18=2286942520341∧fRc hMk 18=9879616 :=Kq
theorem hMK:fRc capacity 22=1451138537448∧fRc hMk 22=6675463 :=Kq
theorem hMP:fRc capacity 26=794382523920∧fRc hMk 26=3901001 :=Kq
theorem kE3:fRc capacity 30=327195473385∧fRc hMk 30=1729090 :=Kq
theorem kE7:fRc capacity 34=0∧fRc hMk 34=0 :=Kq
end aaa.adI.be3
end
end
section
noncomputable section
namespace aaa.adI.be3
open Finset
open scoped Classical
theorem hMT:fRc capacity 3=6746499865755∧fRc hMk 3=23430090 :=Kq
theorem hMX:fRc capacity 7=5382422015019∧fRc hMk 7=19741050 :=Kq
theorem hMw:fRc capacity 11=4139176526235∧fRc hMk 11=16084266 :=Kq
theorem hMA:fRc capacity 15=3025765788651∧fRc hMk 15=12484058 :=Kq
theorem hMF:fRc capacity 19=2062477224900∧fRc hMk 19=9049716 :=Kq
theorem hML:fRc capacity 23=1270477778031∧fRc hMk 23=5938986 :=Kq
theorem hMQ:fRc capacity 27=660125835450∧fRc hMk 27=3297722 :=Kq
theorem kE4:fRc capacity 31=0∧fRc hMk 31=0 :=Kq
theorem kE8:fRc capacity 35=0∧fRc hMk 35=0 :=Kq
end aaa.adI.be3
end
end
section
section
/-! Control the error term from truncating the last jet. -/
namespace aaa.Trim
open Finset
open scoped Classical
variable{N a b c d i j k m n p r s t v w x y z:ℕ}
def aAd(p N:ℕ)(f:ℕ→ℕ)(x:ℕ):ℕ:=
 ∑i∈range N,f (x-p*i)
theorem aI2{f:ℕ→ℕ}(h:f 0=0)(p N:ℕ):
  aAd p N f 0=0:=by
 simp[aAd,h]
theorem fuZ{f:ℕ→ℕ}(hz:f 0=0)
  (hb:∀x,c*f x≤(x+s)^n)
  (hd:∀t,t^(n+1)+((n+1)*p)*t^n≤(t+p)^(n+1))(N x:ℕ):
  (((n+1)*p)*c)*aAd p N f x≤(x+s+p)^(n+1):=by
 induction N generalizing x with
 | zero=>simp[aAd]
 | succ N ih=>
  have hh:aAd p (N+1) f x=aAd p N f (x-p)+f x:=by
   unfold aAd
   rw[sum_range_succ']
   simp only[Nat.mul_succ,Nat.mul_zero,Nat.sub_zero]
   refine congrArg (· + f x) (sum_congr rfl fun i _=> ?_)
   rw[Nat.add_comm (p*i),Nat.sub_sub]
  have he:(((n+1)*p)*c)*aAd p N f (x-p)≤(x+s)^(n+1):=by
   by_cases h:p≤x
   · simpa only[show x-p+s+p=x+s by omega] using ih (x-p)
   · rw[Nat.sub_eq_zero_of_le (by omega:x≤p),aI2 hz,mul_zero]
     exact Nat.zero_le _
  rw[hh,Nat.mul_add,Nat.mul_assoc _ c (f x)]
  exact(Nat.add_le_add he (Nat.mul_le_mul_left _ (hb x))).trans (hd (x+s))
def correction(R k x:ℕ):ℕ:=
 ∑e∈range (k+1), ∑r∈range (R+1), ∑y∈range (R+1),
  ∑z∈range (R+1),
   let u:=R-(3*r+2*y+2*z)
   let h:=x-(2*e+4*r+3*y+z)
   if 3*r+2*y+2*z≤R then h+(if 0<u then h-2*u else 0) else 0
theorem fyi(n k x:ℕ):
  2880*aAd 2 k (aAd 4 n (aAd 3 n (aAd 1 n id))) x≤(x+10)^5:=by
 have h₁ (x:ℕ):2*aAd 1 n id x≤(x+1)^2:=by
  simpa using fuZ (p:=1) (n:=1) (s:=0) (c:=1) (f:=id) rfl
   (fun _=>by simp) (fun t=>by ring_nf;omega) n x
 have h₂ (x:ℕ):18*aAd 3 n (aAd 1 n id) x≤(x+4)^3:=by
  simpa only[Nat.add_assoc] using fuZ (p:=3) (aI2 rfl 1 n) h₁
   (fun t=>by ring_nf;omega) n x
 have h₃ (x:ℕ):288*aAd 4 n (aAd 3 n (aAd 1 n id)) x≤(x+8)^4:=by
  simpa only[Nat.add_assoc] using fuZ (p:=4) (aI2 (aI2 rfl 1 n) 3 n) h₂
   (fun t=>by ring_nf;omega) n x
 simpa only[Nat.add_assoc] using fuZ (p:=2)
  (aI2 (aI2 (aI2 rfl 1 n) 3 n) 4 n) h₃
  (fun t=>by ring_nf;omega) k x
def error(x:ℕ):=(x+10)^5/1440
theorem fuW(R k x:ℕ):correction R k x≤error x:=by
 have h:correction R k x ≤
   2*aAd 2 (k+1) (aAd 4 (R+1) (aAd 3 (R+1) (aAd 1 (R+1) id))) x:=by
  simp only[aAd,correction,mul_sum,id_eq,one_mul]
  refine sum_le_sum fun e _=>sum_le_sum fun r _=>
   sum_le_sum fun y _=>sum_le_sum fun z _=> ?_
  split_ifs<;>omega
 rw[error,Nat.le_div_iff_mul_le (by decide),Nat.mul_comm]
 have:=fyi (R+1) (k+1) x
 omega
end aaa.Trim
end
section
section
/-! Exact extra rank for one row of the restricted box. -/
namespace aaa.Trim
open Finset asd Biv
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
def cut(b c s e:ℕ):=asd.limit b c s e
def raw(b c s:ℕ):=min (3*s) (min (s+b+c) ((6*s+3*b)/4))
def first(v u m a n j:ℕ):=
 if v<j∧j≤u then m+1-j-(j+2)/3-(m+n-j-a) else 0
def extra(v e w:ℕ):ℕ:=
 ∑i∈range (w+1), ∑j∈range (w+1),
  if j≤v∧2*i+e<j∧j≤3*i then 1 else 0
theorem fx0{N A B:ℕ}(hb:B≤N):
  (∑i∈range N,if A≤ i∧i<B then 1 else 0)=B-A:=by
 rw[←sum_filter]
 have h:(range N).filter (fun i=>A≤ i∧i<B)=Ico A B:=by
  ext i
  rw[mem_filter,mem_range,mem_Ico]
  omega
 rw[h]
 simp
theorem fx1(hu:u≤w)(hv:v≤u)(e i m:ℕ):
  m-(i+min (min (3*i) (2*i+e)) v) =
  m-(i+min (3*i) u) +
   (∑j∈range (w+1),if v<j∧j≤u∧j≤3*i∧j+i≤ m then 1 else 0) +
   (∑j∈range (w+1),if j≤v∧2*i+e<j∧j≤3*i∧j+i≤ m then 1 else 0):=by
 have h₁:=fx0 (N:=w+1) (A:=v+1)
  (B:=min u (min (3*i) (m-i))+1) (by omega)
 have h₂:=fx0 (N:=w+1) (A:=2*i+e+1)
  (B:=min v (min (3*i) (m-i))+1) (by omega)
 have t₁ (j:ℕ):(v<j∧j≤u∧j≤3*i∧j+i≤ m)↔
   v+1≤j∧j< min u (min (3*i) (m-i))+1:=by omega
 have t₂ (j:ℕ):(j≤v∧2*i+e<j∧j≤3*i∧j+i≤ m)↔
   2*i+e+1≤j∧j< min v (min (3*i) (m-i))+1:=by omega
 simp only[t₁,t₂,h₁,h₂]
 omega
theorem fx2(hn:n≤w)(ha:2*w≤a)(hm:4*w≤3*m)
  (hu:u≤w)(v j:ℕ):
  (∑i∈range (a+1-n),if v<j∧j≤u∧j≤3*i∧j+i≤ m then 1 else 0) =
  first v u m a n j:=by
 by_cases h:v<j∧j≤u
 · have hu':=fx0 (N:=a+1-n) (A:=(j+2)/3) (B:=min (a+1-n) (m+1-j))
    (by omega)
   have hi:(∑i∈range (a+1-n),if v<j∧j≤u∧j≤3*i∧j+i≤ m then 1 else 0) =
     min (a+1-n) (m+1-j)-(j+2)/3:=by
    rw[←hu']
    refine sum_congr rfl fun i ih=> ?_
    rw[mem_range] at ih
    split_ifs<;>omega
   rw[hi,first,ite_eq_left h]
   omega
 · rw[first,ite_eq_right h]
   refine sum_eq_zero fun i _=> ?_
   split<;>omega
theorem fx4(hn:n≤w)(ha:2*w≤a)(hm:3*v≤2*m+e)
  (hv:v≤w):
  (∑i∈range (a+1-n), ∑j∈range (w+1),
   if j≤v∧2*i+e<j∧j≤3*i∧j+i≤ m then 1 else 0)=extra v e w:=by
 unfold extra
 have hx:range (w+1)⊆range (a+1-n):=range_mono (by omega)
 rw[←sum_subset hx]
 · refine sum_congr rfl fun i _=>sum_congr rfl fun j _=> ?_
   split_ifs<;>omega
 · intro i _ hi
   rw[mem_range] at hi
   refine sum_eq_zero fun j _=> ?_
   split<;>omega
theorem row(hW:b+2*c+3*d+s=w)(ha:2*w≤a)
  (hm:4*w≤3*m)(ht:3*w≤2*m+k)(hk:d≤k):
  (∑i∈range (a+1-(b+c+d)),asd.fee w k m i b c d) =
  (∑i∈range (a+1-(b+c+d)),asd.fee w w m i b c d) +
  (∑j∈range (w+1),first (cut b c s (k-d)) (raw b c s) m a (b+c+d) j) +
  extra (cut b c s (k-d)) (k-d) w:=by
 have hu:raw b c s≤w:=by unfold raw;omega
 have hv:cut b c s (k-d)≤raw b c s:=by unfold cut raw asd.limit;omega
 have hw:3*cut b c s (k-d)≤2*m+(k-d):=by unfold cut asd.limit;omega
 have hn:b+c+d≤w:=by omega
 have h (i:ℕ):asd.fee w k m i b c d =
   asd.fee w w m i b c d +
   (∑j∈range (w+1),if cut b c s (k-d)<j∧j≤raw b c s∧j≤3*i∧j+i≤m then 1 else 0) +
   (∑j∈range (w+1),if j≤cut b c s (k-d)∧2*i+(k-d)<j∧j≤3*i∧j+i≤m then 1 else 0):=by
  rw[asd.fee,asd.fee,asd.unbounded (show b+2*c+3*d≤w by omega)]
  unfold asd.auT asd.aaK
  simp only[abk.asb.gap,show w-(b+2*c+3*d)=s by omega]
  exact fx1 hu hv (k-d) i m
 simp_rw [h]
 rw[sum_add_distrib,sum_add_distrib,fx4 hn ha hw (hv.trans hu)]
 congr 1
 congr 1
 rw[sum_comm]
 exact sum_congr rfl fun _ _=>fx2 hn ha hm hu _ _
end aaa.Trim
end
section
/-! Parameterize the losses imposed by the upper bound on the last exponent. -/
namespace aaa.Trim
open Finset asd Biv
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
def cells(R:ℕ):=face R 0 3 2 2 1
theorem fu9{R:ℕ}:(r,y,z,u)∈cells R↔3*r+2*y+2*z+u=R:=by
 rw[cells,aqM (by decide) (by decide) (by decide) (by decide)]
 simp[high]
def hit(W e:ℕ):=(aqf W).filter fun x=>x.1+2*x.2.1+x.2.2.1=W ∧
 cut x.1 x.2.1 x.2.2.1 e<x.2.2.2∧x.2.2.2≤raw x.1 x.2.1 x.2.2.1
theorem fvw:(b,c,s,j)∈hit w e↔
  b+2*c+s=w∧cut b c s e<j∧j≤raw b c s:=by
 simp only[hit,mem_filter,aqf,mem_product,mem_range]
 unfold raw
 omega
def pos(R:ℕ):=(cells R).filter fun x=>0<x.2.2.2
def front(W e:ℕ):=(hit W e).filter fun x=>x.2.2.2≤x.2.2.1+x.1
def back(W e:ℕ):=(hit W e).filter fun x=>x.2.2.2>x.2.2.1+x.1
def left(e:ℕ):Cell→ Cell
 | (r,y,z,u)=>
  let n:=e+1+r
  (2*n+y+u,z,n+y,3*n+2*y)
def peel(e:ℕ):Cell→ Cell
 | (b,c,s,j)=>(j-2*s-1-e,3*s-j,c,b+s-j)
def right(e:ℕ):Cell→ Cell
 | (r,y,z,u)=>
  let n:=e+1+r
  (2*(n-u)+y,min n u+z,n+u+y,3*n+2*y+(u-n))
def aha(e:ℕ):Cell→ Cell
 | (b,c,s,j)=>
  let q:=j-s-b
  let n:=max q (3*j-4*s-2*b)
  (n-1-e,b-2*(n-q),c-q,max q (2*s-j))
theorem fx3:(b,c,s,j)∈front w e↔b+2*c+s=w ∧
  j≤s+b∧2*s+e<j∧j≤3*s:=by
 rw[front,mem_filter,fvw]
 unfold raw cut asd.limit
 dsimp only
 omega
theorem fxZ:(b,c,s,j)∈back w e↔b+2*c+s=w∧s+b<j ∧
  j≤s+b+c∧4*j≤6*s+3*b∧(s+b+e<j∨4*s+2*b+e<3*j):=by
 rw[back,mem_filter,fvw]
 unfold raw cut asd.limit
 dsimp only
 omega
theorem fv5(hx:(r,y,z,u)∈cells w)(e:ℕ):
  left e (r,y,z,u)∈front (3*e+w+3) e:=by
 rw[fu9] at hx
 simp only[left,fx3]
 omega
theorem fys(hx:(b,c,s,j)∈front (3*e+w+3) e):
  peel e (b,c,s,j)∈cells w∧left e (peel e (b,c,s,j))=(b,c,s,j):=by
 rw[fx3] at hx
 simp only[left,peel,fu9,Prod.mk.injEq,true_and]
 omega
theorem fyg(hu:e+1+r≤u):
  right e (r,y,z,u)=(y,e+1+r+z,e+1+r+u+y,2*(e+1+r)+2*y+u):=by
 simp only[right,Prod.mk.injEq,true_and];omega
theorem fyh(hu:u≤e+1+r):
  right e (r,y,z,u)=(2*(e+1+r-u)+y,u+z,e+1+r+u+y,3*(e+1+r)+2*y):=by
 simp only[right,Prod.mk.injEq,true_and];omega
theorem fv6(hx:(r,y,z,u)∈pos w)(e:ℕ):
  right e (r,y,z,u)∈back (3*e+w+3) e:=by
 simp only[pos,mem_filter,fu9] at hx
 rcases le_total (e+1+r) u with h|h
 · rw[fyg h,fxZ];omega
 · rw[fyh h,fxZ];omega
theorem fyt(hx:(b,c,s,j)∈back (3*e+w+3) e):
  aha e (b,c,s,j)∈pos w∧right e (aha e (b,c,s,j))=(b,c,s,j):=by
 rw[fxZ] at hx
 by_cases ht:2*j≤3*s+b
 · have hr:aha e (b,c,s,j)=(j-s-b-1-e,b,c-(j-s-b),2*s-j):=by
    simp only[aha,Prod.mk.injEq,true_and]
    rw[max_eq_left (show 3*j-4*s-2*b≤j-s-b by omega)]
    omega
   rw[hr,fyg (by omega)]
   simp only[pos,mem_filter,fu9,Prod.mk.injEq,true_and]
   omega
 · have hr:aha e (b,c,s,j)=(3*j-4*s-2*b-1-e,6*s+3*b-4*j,c-(j-s-b),j-s-b):=by
    simp only[aha,Prod.mk.injEq,true_and]
    rw[max_eq_right (show j-s-b≤3*j-4*s-2*b by omega)]
    omega
   rw[hr,fyh (by omega)]
   simp only[pos,mem_filter,fu9,Prod.mk.injEq]
   omega
theorem retract(e r y z u:ℕ):aha e (right e (r,y,z,u))=(r,y,z,u):=by
 rcases le_total (e+1+r) u with h|h
 · rw[fyg h]
   simp only[aha,Prod.mk.injEq]
   omega
 · rw[fyh h]
   simp only[aha,Prod.mk.injEq]
   omega
theorem fvS(w e:ℕ)(f:Cell→ℤ):
  ∑x∈hit (3*e+w+3) e,f x =
   (∑x∈cells w,f (left e x)) + ∑x∈pos w,f (right e x):=by
 let A:=hit (3*e+w+3) e
 have he:(∑x∈front (3*e+w+3) e,f x) + ∑x∈back (3*e+w+3) e,f x =
   ∑x∈A,f x:=by
  simpa only[front,back,not_le] using
   sum_filter_add_sum_filter_not A (fun x=>x.2.2.2≤x.2.2.1+x.1) f
 rw[←he]
 apply congrArg₂ (· + ·)
 · symm
   refine sum_nbij' (left e) (peel e) ?_ ?_ ?_ ?_ (fun _ _=>rfl)
   · rintro ⟨i,j,h,l⟩ hi
     exact fv5 hi _
   · rintro ⟨i,j,h,l⟩ hi
     exact(fys hi).1
   · rintro ⟨i,j,h,l⟩ _
     simp only[left,peel,Prod.mk.injEq,true_and]
     omega
   · rintro ⟨i,j,h,l⟩ hi
     exact(fys hi).2
 · symm
   refine sum_nbij' (right e) (aha e) ?_ ?_ ?_ ?_ (fun _ _=>rfl)
   · rintro ⟨i,j,h,l⟩ hi
     exact fv6 hi _
   · rintro ⟨i,j,h,l⟩ hi
     exact(fyt hi).1
   · rintro ⟨i,j,h,l⟩ _
     exact retract e i j h l
   · rintro ⟨i,j,h,l⟩ hi
     exact(fyt hi).2
end aaa.Trim
end
section
/-! Split the contribution from the second cutoff into two prisms. -/
namespace aaa.Trim
open Finset Biv
open scoped Classical
variable{b c d e i j k m n r s t u w x y z:ℕ}
abbrev Line:=ℕ×ℕ×ℕ
abbrev fxY:=Line×ℕ×ℕ
abbrev Dot:=Cell×ℕ
def lines(w:ℕ):Finset Line:=
 let a:=range (w+1)
 (a ×ˢ a ×ˢ a).filter fun x=>x.1+2*x.2.1+x.2.2=w
theorem fvF:(b,c,s)∈lines w↔b+2*c+s=w:=by
 simp only[lines,mem_filter,mem_product,mem_range];omega
def fyq(w e:ℕ):Finset fxY:=
 let a:=range (w+1)
 (lines w ×ˢ a ×ˢ a).filter fun t=>
  t.2.2≤cut t.1.1 t.1.2.1 t.1.2.2 e∧2*t.2.1+e<t.2.2∧t.2.2≤3*t.2.1
theorem fyr:((b,c,s),i,j)∈fyq w e↔
  b+2*c+s=w∧j≤cut b c s e∧2*i+e<j∧j≤3*i:=by
 rw[fyq,mem_filter,mem_product,mem_product,mem_range,mem_range,fvF]
 simp only[cut,asd.limit]
 omega
def W(e w:ℕ):=3*e+w+3
def J(e r y:ℕ):=3*e+3+3*r+2*y
def I(e r y:ℕ):=e+1+r+y
def base(e r y:ℕ):=e+(4+3*r)/2+y
def size(e r y:ℕ):=2*e+(3+3*r)/2+y+1
theorem fyo:
  ((b,c,s),I e r y,J e r y)∈fyq (W e w) e↔
  b+2*c+s=W e w∧3*r+2*y+c≤w∧3*r+2*y+2*c≤w+e ∧
   base e r y≤ s∧base e r y+3*r+2*y+2*c≤ s+w:=by
 rw[fyr]
 unfold I J W base cut asd.limit
 omega
theorem fyp(w e:ℕ):
  (∑x∈lines w,extra (cut x.1 x.2.1 x.2.2 e) e w)=(fyq w e).card:=by
 have h:(fyq w e).card= ∑_∈fyq w e,(1:ℕ):=by simp
 rw[h,fyq,sum_filter,sum_product]
 simp only[sum_product,extra]
def fyj(w e:ℕ):=(fyq (W e w) e).filter fun x=>2*x.1.2.1+x.2.2≤W e w
def fyl(w e:ℕ):=(fyq (W e w) e).filter fun x=>W e w<2*x.1.2.1+x.2.2
def fvg(e:ℕ)(x:Cell):=size e x.1 x.2.1+x.2.2.2
def fvh(e:ℕ)(x:Cell):=if x.2.2.2≤e then size e x.1 x.2.1-2*x.2.2.2 else 0
def fx9(a:Finset Cell)(f:Cell→ℕ):Finset Dot:=
 a.biUnion fun x=>({x} ×ˢ range (f x))
theorem fyb{a:Finset Cell}{x:Cell}{f:Cell→ℕ}:
  (x,t)∈fx9 a f↔x∈a∧t<f x:=by
 simp[fx9]
theorem fya(a:Finset Cell)(f:Cell→ℕ):
  (fx9 a f).card= ∑x∈a,f x:=by
 rw[fx9,card_biUnion]
 · simp
 · intro x _ y _ he
   refine disjoint_left.mpr fun t hx hy=> ?_
   simp only[mem_product,mem_singleton] at hx hy
   exact he (hx.1.symm.trans hy.1)
def fx5(e:ℕ):Dot→fxY
 | ((r,y,z,u),t)=>((size e r y+u-1-t,z,base e r y+t),I e r y,J e r y)
def fx7(e:ℕ):Dot→fxY
 | ((r,y,z,u),t)=>((size e r y-2*u-1-t,z+u,base e r y+u+t),I e r y,J e r y)
def fyc(w e:ℕ):fxY→Dot
 | ((_,c,s),i,j)=>
  let r:=j-2*i-e-1
  let y:=3*i-j
  ((r,y,c,W e w-j-2*c),s-base e r y)
def fye(w e:ℕ):fxY→Dot
 | ((_,c,s),i,j)=>
  let r:=j-2*i-e-1
  let y:=3*i-j
  let u:=2*c+j-W e w
  ((r,y,c-u,u),s-base e r y-u)
theorem fyk:
  ((b,c,s),I e r y,J e r y)∈fyj w e↔
   b+2*c+s=W e w∧3*r+2*y+2*c≤w∧base e r y≤s:=by
 simp only[fyj,mem_filter,fyo]
 unfold J W
 omega
theorem fym:
  ((b,c,s),I e r y,J e r y)∈fyl w e↔
   b+2*c+s=W e w∧3*r+2*y+c≤w∧w<3*r+2*y+2*c ∧
   3*r+2*y+2*c≤w+e∧base e r y+3*r+2*y+2*c≤ s+w:=by
 simp only[fyl,mem_filter,fyo]
 unfold J W
 omega
theorem fyn(h:((b,c,s),i,j)∈fyq (W e w) e):
  ∃r y,i=I e r y∧j=J e r y:=by
 rw[fyr] at h
 refine⟨j-2*i-e-1,3*i-j,?_⟩
 unfold I J;omega
end aaa.Trim
end
section
namespace aaa.Trim
open Finset Biv
open scoped Classical
variable{b c d e i j k m n r s t u w x y z:ℕ}
theorem fx6(h:((r,y,z,u),t)∈fx9 (cells w) (fvg e)):
  fx5 e ((r,y,z,u),t)∈fyj w e∧fyc w e (fx5 e ((r,y,z,u),t))=((r,y,z,u),t):=by
 simp only[fyb,fu9,fvg] at h
 rw[fx5]
 constructor
 · rw[fyk]
   unfold W base size at *
   omega
 · simp only[fyc,I,J,Prod.mk.injEq]
   have hr:(3*e+3+3*r+2*y)-2*(e+1+r+y)-e-1=r:=by omega
   have hy:3*(e+1+r+y)-(3*e+3+3*r+2*y)=y:=by omega
   rw[hr,hy]
   unfold W
   simp only[true_and]
   omega
theorem fx8(h:((r,y,z,u),t)∈fx9 (pos w) (fvh e)):
  fx7 e ((r,y,z,u),t)∈fyl w e∧fye w e (fx7 e ((r,y,z,u),t))=((r,y,z,u),t):=by
 simp only[fyb,pos,mem_filter,fu9,fvh] at h
 split at h
 · rw[fx7]
   constructor
   · rw[fym]
     unfold W base size at *
     omega
   · simp only[fye,I,J,Prod.mk.injEq]
     have hr:(3*e+3+3*r+2*y)-2*(e+1+r+y)-e-1=r:=by omega
     have hy:3*(e+1+r+y)-(3*e+3+3*r+2*y)=y:=by omega
     rw[hr,hy]
     unfold W
     simp only[true_and]
     omega
 · omega
theorem fyd(h:((b,c,s),i,j)∈fyj w e):
  fyc w e ((b,c,s),i,j)∈fx9 (cells w) (fvg e) ∧
   fx5 e (fyc w e ((b,c,s),i,j))=((b,c,s),i,j):=by
 obtain⟨r,y,rfl,rfl⟩:=fyn (mem_filter.mp h).1
 rw[fyk] at h
 have hr:J e r y-2*I e r y-e-1=r:=by unfold I J;omega
 have hy:3*I e r y-J e r y=y:=by unfold I J;omega
 simp only[fyc,hr,hy,fyb,fu9,fvg,fx5,Prod.mk.injEq,and_true,true_and]
 unfold W J base size at *
 omega
theorem fyf(h:((b,c,s),i,j)∈fyl w e):
  fye w e ((b,c,s),i,j)∈fx9 (pos w) (fvh e) ∧
   fx7 e (fye w e ((b,c,s),i,j))=((b,c,s),i,j):=by
 obtain⟨r,y,rfl,rfl⟩:=fyn (mem_filter.mp h).1
 rw[fym] at h
 have hr:J e r y-2*I e r y-e-1=r:=by unfold I J;omega
 have hy:3*I e r y-J e r y=y:=by unfold I J;omega
 simp only[fye,hr,hy,fyb,pos,mem_filter,fu9,fvh,fx7,Prod.mk.injEq,and_true]
 unfold W J base size at *
 split<;>omega
theorem fvl(w e:ℕ):
  (∑x∈lines (W e w),extra (cut x.1 x.2.1 x.2.2 e) e (W e w)) =
  (∑x∈cells w,fvg e x) + ∑x∈pos w,fvh e x:=by
 rw[fyp,←fya,←fya]
 have hd:(fyj w e).card+(fyl w e).card=(fyq (W e w) e).card:=by
  simpa only[fyj,fyl,not_le] using
   card_filter_add_card_filter_not (s:=fyq (W e w) e)
    (fun x=>2*x.1.2.1+x.2.2≤W e w)
 rw[←hd]
 symm
 apply congrArg₂ (·+·)
 · refine card_nbij' (fx5 e) (fyc w e) ?_ ?_ ?_ ?_
   · rintro ⟨⟨r,y,z,u⟩,t⟩ hx
     exact(fx6 hx).1
   · rintro ⟨⟨b,c,s⟩,i,j⟩ hx
     exact(fyd hx).1
   · rintro ⟨⟨r,y,z,u⟩,t⟩ hx
     exact(fx6 hx).2
   · rintro ⟨⟨b,c,s⟩,i,j⟩ hx
     exact(fyd hx).2
 · refine card_nbij' (fx7 e) (fye w e) ?_ ?_ ?_ ?_
   · rintro ⟨⟨r,y,z,u⟩,t⟩ hx
     exact(fx8 hx).1
   · rintro ⟨⟨b,c,s⟩,i,j⟩ hx
     exact(fyf hx).1
   · rintro ⟨⟨r,y,z,u⟩,t⟩ hx
     exact(fx8 hx).2
   · rintro ⟨⟨b,c,s⟩,i,j⟩ hx
     exact(fyf hx).2
end aaa.Trim
end
end
end
section
section
/-! First moments on an integer slice, encoded using the inherited coefficient operations. -/
noncomputable section
namespace aaa.Trim
open Finset Biv
open scoped Classical
variable{a b c d e i j k l m n r s t u w x y z:ℕ}
abbrev fww:=ℕ→ℤ
def part(w i:ℕ)(f:fww):=
 ∑u∈range (w+1),(f u:Series)*arl (i*u) 0
theorem fwx(hi:0< i)(w:ℕ)(f:fww):
  Agree w (arA i 0 f) (part w i f):=by
 intro n hn m
 have hp:apX i 0 n m (w+1):=
  Or.inl (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left (w+1) hi))
 simp only[part,Biv.ard hp,zero_mul,map_sum,aq1]
theorem marks(hi:0< i)(hj:0<j)(hk:0<k)(hl:0<l)
  (w a:ℕ)(f g h p:fww):
  pick w 0 (arA i 0 f*arA j 0 g*arA k 0 h*arA l 0 p*arl a 0) =
   ∑x∈face w a i j k l,f x.1*g x.2.1*h x.2.2.1*p x.2.2.2:=by
 have hh:=((((fwx hi w f).mul (fwx hj w g)).mul
  (fwx hk w h)).mul (fwx hl w p)).mul (Agree.self w (arl a 0))
 rw[hh w le_rfl,face,sum_filter]
 have rev (a b c d:Series):a*b*c*d=d*c*b*a:=by ring
 rw[rev (part w i f) (part w j g) (part w k h) (part w l p)]
 simp only[part,sum_mul,mul_sum,map_sum,aqf,sum_product,high]
 refine sum_congr rfl fun b _=>sum_congr rfl fun c _=>sum_congr rfl fun d _=>
  sum_congr rfl fun e _=> ?_
 have dHe (v u t s:ℤ) (A B C D:Series):
   (s*D)*(t*C)*(u*B)*(v*A)*arl a 0=v*(u*(t*(s*(arl a 0*(A*B*C*D))))):=by ring
 rw[dHe,aq1,aq1,aq1,aq1]
 simp only[aro,Nat.zero_add,aq9,and_true,Nat.add_assoc]
 split<;>ring
def fv4:fww:=fun _=>1
def fvH:fww:=fun n=>n
def G(i:ℕ):=geo i 0
def R(i:ℕ):=arl i 0
def M(i:ℕ):=R i*(G i)^2
theorem seq_one(i:ℕ):arA i 0 fv4=G i:=rfl
theorem fvM(hi:0< i):arA i 0 fvH=M i:=by
 have h:=arE (i:=i) (j:=0) (by omega) fvH
 have he:(fun x=>fvH (x+1))=(fun x=>fvH x+fv4 x):=by
  funext x;simp[fvH,fv4]
 rw[he,arC,seq_one,show fvH 0=0 by rfl,Int.cast_zero,zero_add] at h
 have hg:G i*(1-R i)=1:=aqz (by omega)
 change _=(_+_)*R i at h
 have hn:arA i 0 fvH*(1-R i)=G i*R i:=by
  rw[mul_sub,mul_one,sub_eq_iff_eq_add]
  rw[add_mul] at h
  exact h.trans (add_comm _ _)
 rw[M,←mul_one (arA i 0 fvH),←hg,mul_comm (G i),←mul_assoc,hn]
 ring
end aaa.Trim
end
end
noncomputable section
namespace aaa.Trim
section
open Finset Biv
open scoped Classical
section
variable{i j n k:ℕ}
section
theorem fwt(i j:ℕ):R (i+j)=R i*R j:=by
 rw[R,R,R,aro,Nat.zero_add]
theorem fwv(i n:ℕ):R (i*n)=R i^n:=by
 rw[R,R,arp,Nat.zero_mul]
theorem fws(h:0< i):G i*(1-R i)=1:=aqz (by omega)
theorem fwT{F A:Series}(hk:0<k)(h:F=A+F*R k):F=A*G k:=by
 have hf:F*(1-R k)=A:=by rw[mul_sub,mul_one,sub_eq_iff_eq_add];exact h
 calc
  _=F*(G k*(1-R k)):=by rw[fws hk,mul_one]
  _=_:=by rw[←hf];ring
theorem fwR(hi:0< i)(f:fww)(c:ℤ)(hf:∀x,f (x+2)=f x+c):
  arA i 0 f=(f 0+f 1*R i+c*G i*R (i*2))*G (i*2):=by
 apply fwT (by omega)
 have a:=arE (j:=0) (i:=i) (by omega) f
 have b:=arE (j:=0) (i:=i) (by omega) (fun t=>f (t+1))
 have hl:(fun t=>f (t+1+1))=fun t=>f t+c*fv4 t:=by
  funext t
  simp only[fv4,mul_one];exact hf t
 rw[hl,arC,arD,seq_one] at b
 rw[b] at a
 rw[fwv]
 unfold R
 linear_combination a
theorem fwQ(hi:0< i)(f:fww)(c:ℤ)(hf:∀x,f (x+3)=f x+c):
  arA i 0 f=(f 0+f 1*R i+f 2*R (i*2)+c*G i*R (i*3))*G (i*3):=by
 apply fwT (by omega)
 have a:=arE (j:=0) (i:=i) (by omega) f
 have b:=arE (j:=0) (i:=i) (by omega) (fun t=>f (t+1))
 have d:=arE (j:=0) (i:=i) (by omega) (fun t=>f (t+1+1))
 have hl:(fun t=>f (t+1+1+1))=fun t=>f t+c*fv4 t:=by
  funext t
  simp only[fv4,mul_one];exact hf t
 rw[hl,arC,arD,seq_one] at d
 rw[d] at b
 rw[b] at a
 rw[fwv,fwv]
 unfold R
 linear_combination a
def fvD:fww:=fun r=>((1+3*r)/2:ℕ)
def fvv:fww:=fun r=>((5*r)/2:ℕ)
def fv7:fww:=fun y=>((5*y+2)/3:ℕ)
def f0:fww:=fun t=>((t+3)/3:ℕ)
def f1:fww:=fun t=>((t+2)/3:ℕ)
def f2:fww:=fun t=>((t+1)/3:ℕ)
def fwH(u:ℕ):fww:=fun t=>if t%3=u then 1 else 0
theorem weights(y t:ℕ):
  (((2*y+t+3)/3:ℕ):ℤ)-((2*y+2)/3:ℕ) =
   fwH 0 y*f0 t+fwH 1 y*f1 t+fwH 2 y*f2 t:=by
 unfold fwH f0 f1 f2
 split_ifs<;>simp only[one_mul,zero_mul]<;>omega
end
section
theorem fwM:
  arA 3 0 fvD=(2*R 3+3*G 3*R 6)*G 6:=by
 rw[fwR Dp fvD 3 (fun x=>by unfold fvD;omega)]
 norm_num[fvD]
theorem fwL:
  arA 3 0 fvv=(2*R 3+5*G 3*R 6)*G 6:=by
 rw[fwR Dp fvv 5 (fun x=>by unfold fvv;omega)]
 norm_num[fvv]
theorem fwS:
  arA 2 0 fv7=(2*R 2+4*R 4+5*G 2*R 6)*G 6:=by
 rw[fwQ Dp fv7 5 (fun x=>by unfold fv7;omega)]
 norm_num[fv7]
theorem fwI:
  arA 1 0 f0=(1+R 1+R 2+G 1*R 3)*G 3:=by
 rw[fwQ Dp f0 1 (fun x=>by unfold f0;omega)]
 norm_num[f0]
theorem fwJ:
  arA 1 0 f1=(R 1+R 2+G 1*R 3)*G 3:=by
 rw[fwQ Dp f1 1 (fun x=>by unfold f1;omega)]
 norm_num[f1]
theorem fwK:
  arA 1 0 f2=(R 2+G 1*R 3)*G 3:=by
 rw[fwQ Dp f2 1 (fun x=>by unfold f2;omega)]
 norm_num[f2]
theorem fwN:
  arA 2 0 (fwH 0)=(1)*G 6:=by
 rw[fwQ Dp (fwH 0) 0 (fun x=>by unfold fwH;simp)]
 norm_num[fwH]
theorem fwO:
  arA 2 0 (fwH 1)=(R 2)*G 6:=by
 rw[fwQ Dp (fwH 1) 0 (fun x=>by unfold fwH;simp)]
 norm_num[fwH]
theorem fwP:
  arA 2 0 (fwH 2)=(R 4)*G 6:=by
 rw[fwQ Dp (fwH 2) 0 (fun x=>by unfold fwH;simp)]
 norm_num[fwH]
end
end
section
def NX:Series:=G 1*G 2*G 3*G 1
def YX:Series:=
 M 1*G 2*G 3*G 1+G 1*M 2*G 3*G 1+2*(G 1*G 2*M 3*G 1)
def AX:Series:=
 arA 3 0 fvv*G 2*G 2*G 1 +
 G 3*arA 2 0 fv7*G 2*G 1
def BX:Series:=(G 3*G 2*G 2*M 1)
def CX:Series:=
 arA 3 0 fvD*G 2*G 2*G 1+G 3*M 2*G 2*G 1 -
  2*(G 3*G 2*G 2*M 1)
def DX:Series:=
 G 4*G 2*G 2*M 1+G 4*G 2*G 2*G 1 +
 G 4*arA 2 0 (fwH 0)*G 2*arA 1 0 f0 +
 G 4*arA 2 0 (fwH 1)*G 2*arA 1 0 f1 +
 G 4*arA 2 0 (fwH 2)*G 2*arA 1 0 f2
theorem fwC(i:ℕ)(hi:0< i):
  G i*(1-R 1^i)=1:=by
 rw[←fwv,one_mul,fws hi]
theorem generated{i n:ℕ}{q:Series}(hn:0<n)(h:0< i)(he:(1-R 1^i)*q=1-R 1^n):
  G i=q*G n:=by
 rw[←mul_one (G i),←fwC n hn,←he]
 calc
  _=(G i*(1-R 1^i))*(q*G n):=by ring
  _=_:=by rw[fwC i h,one_mul]
theorem fwu(j:ℕ):R j=R 1^j:=by rw[←fwv,one_mul]
theorem fvI:G 1=(1+R 1)*G 2:=generated Dp Dp (by ring)
theorem fwV:G 2=(1+R 1^2+R 1^4)*G 6:=generated Dp Dp (by ring)
theorem fwU:G 3=(1+R 1^3)*G 6:=generated Dp Dp (by ring)
theorem fwW:G 3*G 2*G 2*G 1*(1+R 1)=NX:=by
 unfold NX
 rw[fvI]
 ring
theorem hw:arA 3 0 fvv=(2*R 1^3+3*R 1^6)*G 3*G 6:=by
 rw[fwL,fwu 3,fwu 6]
 linear_combination -2*R 1^3*G 6*fwC 3 Dp
theorem yw:arA 2 0 fv7=(2*R 1^2+2*R 1^4+R 1^6)*G 2*G 6:=by
 rw[fwS,fwu 2,fwu 4,fwu 6]
 linear_combination -(2*R 1^2+4*R 1^4)*G 6*fwC 2 Dp
def fwF:Series:=
  (2*R 1^3+4*R 1^6+2*R 1^2+2*R 1^4)*G 6+R 1*G 2
theorem fwG:AX*(1+R 1)+BX=YX:=by
 calc
  _=NX*fwF:=by
   unfold AX BX NX fwF M
   rw[hw,yw,fvI]
   ring
  _=NX*(R 1*G 1+R 1^2*G 2+2*R 1^3*G 3):=by
   unfold fwF
   rw[fvI,fwV,fwU]
   ring
  _=YX:=by
   unfold NX YX M
   rw[fwu 2,fwu 3]
   ring
theorem lw:arA 3 0 fvD=(2*R 1^3+R 1^6)*G 3*G 6:=by
 rw[fwM,fwu 3,fwu 6]
 linear_combination -2*R 1^3*G 6*fwC 3 Dp
theorem fz:arA 1 0 f0=G 1*G 3:=by
 rw[fwI,fwu 2,fwu 3]
 linear_combination -(1+R 1+R 1^2)*G 3*fwC 1 Dp
theorem fo:arA 1 0 f1=R 1*G 1*G 3:=by
 rw[fwJ,fwu 2,fwu 3]
 linear_combination -(R 1+R 1^2)*G 3*fwC 1 Dp
theorem ft:arA 1 0 f2=R 1^2*G 1*G 3:=by
 rw[fwK,fwu 2,fwu 3]
 linear_combination -R 1^2*G 3*fwC 1 Dp
def fwE:Series:=(2*R 1^3+R 1^6)*G 6+R 1^2*G 2-2*R 1*G 1
theorem fwA:CX=G 3*G 2^2*G 1*fwE:=by
 unfold CX M fwE
 rw[lw,fwu 2]
 ring
theorem fwB:DX=G 4*G 2^2*G 1^2+G 4*G 2*G 6*G 1*G 3*(1+R 1^3+R 1^6):=by
 unfold DX M
 rw[fwN,fwO,fwP,fz,fo,ft,fwu 2,fwu 4]
 linear_combination -G 4*G 2^2*G 1*fwC 1 Dp
theorem fwy:
  fwE*(1-R 1^4)+R 1*((1-R 1^3)*G 1+(1-R 1^2)*G 6*(1+R 1^3+R 1^6))=0:=by
 unfold fwE
 rw[fvI,fwV]
 ring
theorem fwz:CX+DX*R 1=0:=by
 rw[fwA,fwB]
 linear_combination G 3*G 2^2*G 1*G 4*fwy -
  G 3*G 2^2*G 1*fwE*fwC 4 Dp -
  R 1*G 2^2*G 1^2*G 4*fwC 3 Dp -
  R 1*G 3*G 2*G 1*G 4*G 6*(1+R 1^3+R 1^6)*fwC 2 Dp
end
end
section
open Finset Biv
open scoped Classical
def gC(x:Cell):ℤ:=fvD x.1+x.2.1-2*x.2.2.2
def gD(x:Cell):ℤ:=
 (x.2.2.2:ℤ)+1+(((2*x.2.1+x.2.2.2+3)/3:ℕ):ℤ)-((2*x.2.1+2)/3:ℕ)
def weight(x:Cell):ℤ:=fvv x.1+fv7 x.2.1
def bnG(x:Cell):ℤ:=x.2.2.2
def fvi(x:Cell):ℤ:=(x.1:ℤ)+x.2.1+2*x.2.2.1
def count(w:ℕ):ℕ:=(aru w).card
def slope(w:ℕ):ℤ:= ∑x∈aru w,fvi x
theorem atC(w a:ℕ):
  pick w 0 (CX*R a) =
   ∑x∈face w a 3 2 2 1,gC x:=by
 have atC0:=marks (by decide:0<3) (by decide:0<2) (by decide:0<2) (by decide:0<1) w a fvD fv4 fv4 fv4
 have atC1:=marks (by decide:0<3) (by decide:0<2) (by decide:0<2) (by decide:0<1) w a fv4 fvH fv4 fv4
 have atC2:=marks (by decide:0<3) (by decide:0<2) (by decide:0<2) (by decide:0<1) w a fv4 fv4 fv4 fvH
 simp only[seq_one,fvM (by decide:0<1),fvM (by decide:0<2),
  fvM (by decide:0<3),fvH,fv4,one_mul,mul_one] at atC0 atC1 atC2
 unfold CX R
 simp only[add_mul,sub_mul,
  map_add,map_sub,show(2:Series)=1+1 by norm_num,one_mul,atC0,atC1,atC2]
 simp only[←sum_add_distrib,←sum_sub_distrib]
 refine sum_congr rfl fun x _=> ?_
 unfold gC
 ring
theorem atD(w a:ℕ):
  pick w 0 (DX*R a) =
   ∑x∈face w a 4 2 2 1,gD x:=by
 have atD0:=marks (by decide:0<4) (by decide:0<2) (by decide:0<2) (by decide:0<1) w a fv4 fv4 fv4 fvH
 have atD1:=marks (by decide:0<4) (by decide:0<2) (by decide:0<2) (by decide:0<1) w a fv4 fv4 fv4 fv4
 have atD2:=marks (by decide:0<4) (by decide:0<2) (by decide:0<2) (by decide:0<1) w a fv4 (fwH 0) fv4 f0
 have atD3:=marks (by decide:0<4) (by decide:0<2) (by decide:0<2) (by decide:0<1) w a fv4 (fwH 1) fv4 f1
 have atD4:=marks (by decide:0<4) (by decide:0<2) (by decide:0<2) (by decide:0<1) w a fv4 (fwH 2) fv4 f2
 simp only[seq_one,fvM (by decide:0<1),fvM (by decide:0<2),
  fvM (by decide:0<3),fvH,fv4,one_mul,mul_one] at atD0 atD1 atD2 atD3 atD4
 unfold DX R
 simp only[add_mul,sub_mul,
  map_add,map_sub,show(2:Series)=1+1 by norm_num,one_mul,atD0,atD1,atD2,atD3,atD4]
 simp only[←sum_add_distrib,←sum_sub_distrib]
 refine sum_congr rfl fun x _=> ?_
 unfold gD
 have h:=weights x.2.1 x.2.2.2
 linear_combination -h
theorem atA(w a:ℕ):
  pick w 0 (AX*R a) =
   ∑x∈face w a 3 2 2 1,weight x:=by
 have atA0:=marks (by decide:0<3) (by decide:0<2) (by decide:0<2) (by decide:0<1) w a fvv fv4 fv4 fv4
 have atA1:=marks (by decide:0<3) (by decide:0<2) (by decide:0<2) (by decide:0<1) w a fv4 fv7 fv4 fv4
 simp only[seq_one,fvM (by decide:0<1),fvM (by decide:0<2),
  fvM (by decide:0<3),fvH,fv4,one_mul,mul_one] at atA0 atA1
 unfold AX R
 simp only[add_mul,sub_mul,
  map_add,map_sub,show(2:Series)=1+1 by norm_num,one_mul,atA0,atA1]
 simp only[←sum_add_distrib,←sum_sub_distrib]
 refine sum_congr rfl fun x _=> ?_
 unfold weight
 ring
theorem atB(w a:ℕ):
  pick w 0 (BX*R a) =
   ∑x∈face w a 3 2 2 1,bnG x:=by
 have atB0:=marks (by decide:0<3) (by decide:0<2) (by decide:0<2) (by decide:0<1) w a fv4 fv4 fv4 fvH
 simp only[seq_one,fvM (by decide:0<1),fvM (by decide:0<2),
  fvM (by decide:0<3),fvH,fv4,one_mul,mul_one] at atB0
 unfold BX R
 simp only[add_mul,sub_mul,
  map_add,map_sub,show(2:Series)=1+1 by norm_num,one_mul,atB0]
 refine sum_congr rfl fun x _=> ?_
 unfold bnG
 ring
theorem atY(w a:ℕ):
  pick w 0 (YX*R a) =
   ∑x∈face w a 1 2 3 1,fvi x:=by
 have atY0:=marks (by decide:0<1) (by decide:0<2) (by decide:0<3) (by decide:0<1) w a fvH fv4 fv4 fv4
 have atY1:=marks (by decide:0<1) (by decide:0<2) (by decide:0<3) (by decide:0<1) w a fv4 fvH fv4 fv4
 have atY2:=marks (by decide:0<1) (by decide:0<2) (by decide:0<3) (by decide:0<1) w a fv4 fv4 fvH fv4
 simp only[seq_one,fvM (by decide:0<1),fvM (by decide:0<2),
  fvM (by decide:0<3),fvH,fv4,one_mul,mul_one] at atY0 atY1 atY2
 unfold YX R
 simp only[add_mul,sub_mul,
  map_add,map_sub,show(2:Series)=1+1 by norm_num,one_mul,atY0,atY1,atY2]
 simp only[←sum_add_distrib,←sum_sub_distrib]
 refine sum_congr rfl fun x _=> ?_
 unfold fvi
 ring
theorem atN(w a:ℕ):
  pick w 0 (NX*R a) =
   ∑x∈face w a 1 2 3 1,(1:ℤ):=by
 have atN0:=marks (by decide:0<1) (by decide:0<2) (by decide:0<3) (by decide:0<1) w a fv4 fv4 fv4 fv4
 simp only[seq_one,fvM (by decide:0<1),fvM (by decide:0<2),
  fvM (by decide:0<3),fvH,fv4,one_mul,mul_one] at atN0
 unfold NX R
 simp only[add_mul,sub_mul,
  map_add,map_sub,show(2:Series)=1+1 by norm_num,one_mul,atN0]
end
section
open Finset Biv
open scoped Classical
variable{a b c d e i j k l m n r s t u w x y z:ℕ}
def fwD(a b:ℕ):Cell→ Cell
 | (r,y,z,t)=>(r,y,z,t+(a+b*r))
def fvj(a b:ℕ):Cell→ Cell
 | (r,y,z,t)=>(r,y,z,t-(a+b*r))
def adu(w a b:ℕ):=(cells w).filter fun x=>a+b*x.1≤x.2.2.2
theorem fvG(w a b:ℕ)(f:Cell→ℤ):
  ∑x∈face w a (3+b) 2 2 1,f x =
   ∑x∈adu w a b,f (fvj a b x):=by
 have he (r y z t:ℕ):
   (r,y,z,t)∈face w a (3+b) 2 2 1↔a+(3+b)*r+2*y+2*z+t=w:=by
  rw[aqM (by omega) Dp Dp Dp]
  simp only[high,one_mul,Nat.add_assoc]
 refine sum_nbij' (fwD a b) (fvj a b) ?_ ?_ ?_ ?_ ?_
 · rintro ⟨r,y,z,t⟩ h
   rw[he,Nat.add_mul] at h
   simp only[fwD,adu,mem_filter,fu9]
   omega
 · rintro ⟨r,y,z,t⟩ h
   simp only[adu,mem_filter,fu9] at h
   rw[fvj,he,Nat.add_mul]
   omega
 · rintro ⟨r,y,z,t⟩ _
   simp[fvj,fwD]
 · rintro ⟨r,y,z,t⟩ h
   simp only[adu,mem_filter,fu9] at h
   simp[fvj,fwD,h.2]
 · rintro ⟨r,y,z,t⟩ _
   simp[fvj,fwD]
theorem pos_iff(w:ℕ):adu w 1 0=pos w:=by
 ext x
 simp only[adu,pos,mem_filter,zero_mul,add_zero]
 exact and_congr_right fun _=>by omega
theorem count_sum(w:ℕ):
  (∑_∈cells w,(1:ℤ)) + ∑_∈pos w,(1:ℤ)=count w:=by
 have h0:R 0=1:=arq
 have h:=congrArg (pick w 0) fwW
 have hx:pick w 0 NX=(count w:ℤ):=by
  have ha:=atN w 0
  rw[h0,mul_one] at ha
  rw[ha]
  simp[count,aru]
 have hc (a:ℕ):pick w 0 (G 3*G 2*G 2*G 1*R a) =
   ∑_∈face w a 3 2 2 1,(1:ℤ):=by
  simpa only[seq_one,fv4,one_mul,R] using
   marks (by decide:0<3) (by decide:0<2) (by decide:0<2) (by decide:0<1)
    w a fv4 fv4 fv4 fv4
 have ht:=hc 0
 rw[h0,mul_one] at ht
 rw[mul_add,mul_one,map_add,ht,hc,hx] at h
 have hd:=fvG w 1 0 (fun _=>1)
 rw[pos_iff] at hd
 exact(congrArg (fun j=>(∑_∈cells w,(1:ℤ))+j) hd.symm).trans h
theorem fvQ(w:ℕ):
  (∑x∈cells w,weight x)+(∑x∈pos w,weight x) + ∑x∈cells w,bnG x =
   slope w:=by
 have h0:R 0=1:=arq
 have h:=congrArg (pick w 0) fwG
 have hy:=atY w 0
 have ha:=atA w 0
 have hb:=atB w 0
 rw[h0,mul_one] at hy ha hb
 rw[mul_add,mul_one,map_add,map_add,ha,atA,hb,hy] at h
 have hd:=fvG w 1 0 weight
 rw[pos_iff] at hd
 have hx:(fun x=>weight (fvj 1 0 x))=weight:=by
  funext x
  rcases x with ⟨r,y,z,t⟩
  rfl
 change (∑x∈face w 1 3 2 2 1,weight x)=∑x∈pos w,weight (fvj 1 0 x) at hd
 rw[hd,hx] at h
 exact h
theorem fu6(w:ℕ):(∑x∈pos w,bnG x)=∑x∈cells w,bnG x:=by
 apply sum_subset (filter_subset ..)
 intro x hx hn
 simp only[mem_filter,hx,true_and,not_lt] at hn
 unfold bnG
 omega
theorem fu7(w e:ℕ):
  (∑x∈adu w (e+1) 0,gC (fvj (e+1) 0 x)) +
   ∑x∈adu w (e+2) 1,gD (fvj (e+2) 1 x)=0:=by
 rw[←fvG,←fvG,←atC,←atD,←map_add]
 have h:R (e+2)=R 1*R (e+1):=by
  rw[←fwt];congr 1;omega
 rw[h,←mul_assoc,←add_mul,fwz,zero_mul,map_zero]
end
end aaa.Trim
end
end
section
namespace aaa.Trim
section
open Finset Biv
open scoped Classical
variable{a b c d e i j k l m n r s t u w x y z:ℕ}
def fvm(m a d:ℕ)(p:Cell):ℤ:=
 let j:=p.2.2.2
 ((m+1-j-(j+2)/3-(m+(p.1+p.2.1+d)-j-a):ℕ):ℤ)
theorem fvo(ha:2*w≤a)(hm:4*w≤3*m)
  (hn:b+c+d≤w)(hj:j≤w):
  fvm m a d (b,c,s,j) =
   (m:ℤ)+1-j-((j+2)/3:ℕ)-((m+b+c+d-j-a:ℕ):ℤ):=by
 unfold fvm
 dsimp only
 omega
theorem fvn(ha:2*w≤a)(hm:4*w≤3*m)
  (hw:W e z+3*d=w)(h:(b,c,s,j)∈hit (W e z) e):
  fvm m a d (b,c,s,j) =
   (m:ℤ)+1-j-((j+2)/3:ℕ)-((m+b+c+d-j-a:ℕ):ℤ):=by
 rw[fvw] at h
 unfold raw at h
 exact fvo ha hm (by omega) (by omega)
def origin(m e:ℕ):ℤ:=(m:ℤ)-1-2*e
def fvY(x e:ℕ)(p:Cell):ℤ:=
 ((x-(2*e+4*p.1+3*p.2.1+p.2.2.1):ℕ):ℤ)
def fvZ(x e:ℕ)(p:Cell):ℤ:=
 ((x-(2*e+4*p.1+3*p.2.1+p.2.2.1)-2*p.2.2.2:ℕ):ℤ)
def arg(w m a k:ℕ):=w+m-a-2*k-4
def fvV(e:ℕ)(p:Cell):ℤ:=
 if e+1+0*p.1≤p.2.2.2 then gC (fvj (e+1) 0 p) else 0
def fvW(e:ℕ)(p:Cell):ℤ:=
 if e+2+1*p.1≤p.2.2.2 then gD (fvj (e+2) 1 p) else 0
theorem fvy(ha:2*w≤a)(hm:4*w≤3*m)
  (hw:W e n+3*d=w)(hp:(r,y,z,u)∈cells n):
  fvm m a d (left e (r,y,z,u))+fvg e (r,y,z,u) =
   origin m e-weight (r,y,z,u)+bnG (r,y,z,u) -
    fvY (arg w m a (d+e)) e (r,y,z,u):=by
 have hh:=fvn ha hm hw (mem_filter.mp (fv5 hp e)).1
 rw[fu9] at hp
 rw[left,hh]
 simp only[origin,weight,bnG,fvg,size,fvv,fv7,fvY,arg]
 have hr:(3+3*r)/2+(5*r)/2=1+4*r:=by omega
 have hr':(3+3*r)/2=(1+3*r)/2+1:=by omega
 have hy:(5*y+2)/3=y+(2*y+2)/3:=by omega
 have hj (t:ℕ):(3*(e+1+r)+2*y+t+2)/3=e+1+r+(2*y+t+2)/3:=by omega
 have h₀:(3*(e+1+r)+2*y+2)/3=e+1+r+(2*y+2)/3:=by simpa using hj 0
 unfold W at hw
 omega
theorem incomeB'(e m r y u:ℕ):
  (m:ℤ)+1-(3*(e+1+r)+2*y+(u-(e+1+r)):ℕ) -
   ((3*(e+1+r)+2*y+(u-(e+1+r))+2)/3:ℕ) + ↑(fvh e (r,y,z,u)) =
   origin m e-weight (r,y,z,u)-2*bnG (r,y,z,u)-fvV e (r,y,z,u)-fvW e (r,y,z,u):=by
 simp only[origin,weight,bnG,fvh,size,fvv,fv7,fvV,fvW,fvj,gC,gD,fvD,
  Nat.zero_mul,one_mul,add_zero]
 have hr:(3+3*r)/2+(5*r)/2=1+4*r:=by omega
 have hr':(3+3*r)/2=(1+3*r)/2+1:=by omega
 have hy:(5*y+2)/3=y+(2*y+2)/3:=by omega
 have hj (t:ℕ):(3*(e+1+r)+2*y+t+2)/3=e+1+r+(2*y+t+2)/3:=by omega
 rw[hj]
 split_ifs<;>omega
theorem fvz(ha:2*w≤a)(hm:4*w≤3*m)
  (hw:W e n+3*d=w)(hp:(r,y,z,u)∈pos n):
  fvm m a d (right e (r,y,z,u))+fvh e (r,y,z,u) =
   origin m e-weight (r,y,z,u)-2*bnG (r,y,z,u)-fvV e (r,y,z,u)-fvW e (r,y,z,u) -
    fvZ (arg w m a (d+e)) e (r,y,z,u):=by
 have hh:=fvn ha hm hw (mem_filter.mp (fv6 hp e)).1
 simp only[pos,mem_filter,fu9] at hp
 rw[right,hh,sub_add_eq_add_sub,incomeB']
 unfold W at hw
 simp only[fvZ,arg]
 omega
end
section
section
open Finset Biv
open scoped Classical
variable{a b c d e i j k l m n r s t u w x y z:ℕ}
theorem bdM(n e:ℕ):
  (∑x∈pos n,fvV e x)+(∑x∈pos n,fvW e x)=0:=by
 have he (a b:ℕ) (ha:0<a):
   adu n a b=(pos n).filter fun x=>a+b*x.1≤x.2.2.2:=by
  ext x
  simp only[adu,pos,mem_filter]
  constructor
  · rintro ⟨h,g⟩
    exact⟨⟨h,by omega⟩,g⟩
  · exact fun h=>⟨h.1.1,h.2⟩
 have h:=fu7 n e
 rw[he _ _ (by omega),he _ _ (by omega),sum_filter,sum_filter] at h
 exact h
def tails(n e v:ℕ):=
 (∑x∈cells n,fvY v e x) + ∑x∈pos n,fvZ v e x
theorem fvA(ha:2*w≤a)(hm:4*w≤3*m)(hw:W e n+3*d=w):
  (∑x∈hit (W e n) e,fvm m a d x) +
   ↑(∑x∈lines (W e n),extra (cut x.1 x.2.1 x.2.2 e) e (W e n)) =
    origin m e*count n-slope n-tails n e (arg w m a (d+e)):=by
 rw[fvl,W,fvS,Nat.cast_add,Nat.cast_sum,Nat.cast_sum,add_add_add_comm,
  ←sum_add_distrib,←sum_add_distrib]
 have h₁ (p:Cell) (hp:p∈cells n):
   fvm m a d (left e p)+fvg e p =
    origin m e-weight p+bnG p-fvY (arg w m a (d+e)) e p:=by
  rcases p with ⟨r,y,z,u⟩
  exact fvy ha hm hw hp
 have h₂ (p:Cell) (hp:p∈pos n):
   fvm m a d (right e p)+fvh e p =
    origin m e-weight p-2*bnG p-fvV e p-fvW e p -
     fvZ (arg w m a (d+e)) e p:=by
  rcases p with ⟨r,y,z,u⟩
  exact fvz ha hm hw hp
 rw[sum_congr rfl h₁,sum_congr rfl h₂,←count_sum,←fvQ,tails,mul_add]
 simp only[sum_add_distrib,sum_sub_distrib,←mul_sum,fu6]
 simp only[sum_const,nsmul_eq_mul,mul_one]
 linear_combination -bdM n e
def ink(A:Line)(e m a d j:ℕ):=first (cut A.1 A.2.1 A.2.2 e)
 (raw A.1 A.2.1 A.2.2) m a (A.1+A.2.1+d) j
theorem fvx(w m a d e:ℕ):
  ((∑p∈lines w, ∑j∈range (w+1),ink p e m a d j:ℕ):ℤ) =
   ∑p∈hit w e,fvm m a d p:=by
 let S:=((lines w) ×ˢ (range (w+1))).filter fun x=>
  cut x.1.1 x.1.2.1 x.1.2.2 e<x.2∧x.2≤raw x.1.1 x.1.2.1 x.1.2.2
 have h:(∑p∈hit w e,fvm m a d p) =
   ∑x∈S,fvm m a d (x.1.1,x.1.2.1,x.1.2.2,x.2):=by
  refine sum_nbij' (fun x=>((x.1,x.2.1,x.2.2.1),x.2.2.2))
   (fun x=>(x.1.1,x.1.2.1,x.1.2.2,x.2)) ?_ ?_ (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
  · rintro ⟨b,c,s,j⟩ h
    rw[fvw] at h
    simp only[S,mem_filter,mem_product,fvF,mem_range]
    exact⟨⟨h.1,by have hx:=h.2.2;unfold raw at hx;omega⟩,h.2⟩
  · rintro ⟨⟨b,c,s⟩,j⟩ h
    simp only[S,mem_filter,mem_product,fvF,mem_range] at h
    exact fvw.mpr ⟨h.1.1,h.2⟩
 rw[h]
 simp only[S,sum_filter,sum_product,Nat.cast_sum,ink,first,fvm]
 refine sum_congr rfl fun p _=>sum_congr rfl fun j _=> ?_
 split<;>simp
end
section
open Finset Biv adI
open scoped Classical
variable{a b c d e i j k l m n r s t u w x y z:ℕ}
section
/-! Move between the row count in Contact and the cells of a single face. -/
theorem fvE(w:ℕ)(f:ℕ→ℕ→ℕ):
  ∑p∈lines w,f p.1 p.2.1 =
  ∑c∈range (w/2+1), ∑b∈range (w-2*c+1),f b c:=by
 rw[sum_sigma']
 refine sum_nbij' (fun x=>⟨x.2.1,x.1⟩)
  (fun x=>(x.2,x.1,w-2*x.1-x.2)) ?_ ?_ ?_ ?_ (fun _ _=>rfl)
 · rintro ⟨b,c,s⟩ h
   rw[fvF] at h
   simp only[mem_sigma,mem_range]
   omega
 · rintro ⟨c,b⟩ h
   simp only[mem_sigma,mem_range] at h
   simp only[fvF];omega
 · rintro ⟨b,c,s⟩ h
   rw[fvF] at h
   simp only[Prod.mk.injEq,true_and];omega
 · rintro ⟨c,b⟩ _
   rfl
def fvB(a w k m d:ℕ):=
 ∑p∈lines (w-3*d), ∑i∈range (a+1-(p.1+p.2.1+d)),asd.fee w k m i p.1 p.2.1 d
theorem fvX(hk:k≤w/3)(a m:ℕ):
  cost a w k m= ∑d∈range (k+1),fvB a w k m d:=by
 let f:=fun b c d=> ∑i∈range (a+1-(b+c+d)),asd.fee w k m i b c d
 have hf:adI.rows w k f=cost a w k m:=adI.aG2 fun _ _ _ _ _=>rfl
 rw[←hf]
 simp only[adI.rows,loop_eq,←sum_filter]
 have hh:(range (w/3+1)).filter (fun d=>d≤k)=range (k+1):=by
  ext x
  rw[mem_filter,mem_range,mem_range];omega
 rw[hh]
 refine sum_congr rfl fun d _=> ?_
 exact(fvE (w-3*d) (fun b c=>f b c d)).symm
theorem fvs(a w m:ℕ):
  cost a w w m= ∑d∈range (w/3+1),fvB a w w m d:=by
 let f:=fun b c d=> ∑i∈range (a+1-(b+c+d)),asd.fee w w m i b c d
 have hf:adI.rows w w f=cost a w w m:=adI.aG2 fun _ _ _ _ _=>rfl
 rw[←hf]
 simp only[adI.rows,loop_eq]
 refine sum_congr rfl fun d hd=> ?_
 rw[mem_range] at hd
 rw[ite_eq_left (by omega)]
 exact(fvE (w-3*d) (fun b c=>f b c d)).symm
theorem fvC(ha:2*w≤a)(hm:4*w≤3*m)(ht:3*w≤2*m+k)
  (hw:3*k+n+3=w)(hd:d≤k):
  (fvB a w k m d:ℤ)=fvB a w w m d +
   (origin m (k-d)*count n-slope n-tails n (k-d) (arg w m a k)):=by
 have he:W (k-d) n=w-3*d:=by unfold W;omega
 have hp:fvB a w k m d=fvB a w w m d +
   (∑p∈lines (W (k-d) n),∑j∈range (w+1),ink p (k-d) m a d j) +
   (∑p∈lines (W (k-d) n),extra (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) w):=by
  unfold fvB
  rw[he,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨b,c,s⟩ h
  rw[fvF] at h
  exact row (by omega:b+2*c+3*d+s=w) ha hm ht hd
 rw[hp,Nat.cast_add,Nat.cast_add,add_assoc]
 have h:=fvA ha hm (show W (k-d) n+3*d=w by omega)
 rw[Nat.add_sub_of_le hd] at h
 rw[←h,←fvx]
 have hg:W (k-d) n≤w:=by omega
 have eqi (p:Line) (hx:p∈lines (W (k-d) n)):
   (∑j∈range (w+1),ink p (k-d) m a d j) =
   ∑j∈range (W (k-d) n+1),ink p (k-d) m a d j:=by
  rcases p with ⟨b,c,s⟩
  rw[fvF] at hx
  symm
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  rw[mem_range] at hj
  simp only[ink,first,raw]
  exact ite_eq_right (by omega)
 have eqx (p:Line) (hx:p∈lines (W (k-d) n)):
   extra (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) w =
   extra (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) (W (k-d) n):=by
  rcases p with ⟨b,c,s⟩
  rw[fvF] at hx
  have hu:cut b c s (k-d)≤W (k-d) n:=by unfold cut asd.limit;omega
  simp only[extra]
  symm
  refine sum_subset_zero_on_sdiff (range_mono (by omega)) ?_ ?_
  · intro i hi
    have hi':=(mem_sdiff.mp hi).2
    rw[mem_range] at hi'
    refine sum_eq_zero fun j _=> ?_
    split<;>omega
  · intro i _
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    rw[mem_range] at hj
    split<;>omega
 rw[sum_congr rfl eqi,sum_congr rfl eqx]
end
section
theorem fvL(hw:3*k+n+3=w)(ha:k<a)(hd:d≤n/3)(m:ℕ):
  fvB a w w m (k+1+d)=fvB (a-k-1) n n m d:=by
 unfold fvB
 rw[show w-3*(k+1+d)=n-3*d by omega]
 refine sum_congr rfl ?_
 rintro ⟨b,c,s⟩ h
 rw[fvF] at h
 dsimp only
 rw[show a+1-(b+c+(k+1+d))=a-k-1+1-(b+c+d) by omega]
 refine sum_congr rfl fun i _=> ?_
 rw[asd.fee,asd.fee,asd.unbounded (show b+2*c+3*(k+1+d)≤w by omega),
  asd.unbounded (show b+2*c+3*d≤n by omega)]
 unfold abk.asb.gap
 rw[show w-(b+2*c+3*(k+1+d))=n-(b+2*c+3*d) by omega]
theorem fvt(hw:3*k+n+3=w)(ha:k<a)(m:ℕ):
  cost a w w m=(∑d∈range (k+1),fvB a w w m d)+cost (a-k-1) n n m:=by
 rw[fvs,fvs,show w/3+1=(k+1)+(n/3+1) by omega,sum_range_add]
 exact congrArg (_ + ·) (sum_congr rfl fun d h=>fvL hw ha
  (Nat.le_of_lt_succ (mem_range.mp h)) m)
def triangle(n:ℕ):Finset Line:=
 let a:=range (n+1)
 (a ×ˢ a ×ˢ a).filter fun p=>3*p.1+2*p.2.1+2*p.2.2≤n
theorem fv3:(r,y,z)∈triangle n↔3*r+2*y+2*z≤n:=by
 simp only[triangle,mem_filter,mem_product,mem_range]
 omega
theorem fu8(w:ℕ)(f:Cell→ℤ):
  ∑p∈cells w,f p =
  ∑p∈triangle w,f (p.1,p.2.1,p.2.2,w-(3*p.1+2*p.2.1+2*p.2.2)):=by
 refine sum_nbij' (fun x=>(x.1,x.2.1,x.2.2.1))
  (fun x=>(x.1,x.2.1,x.2.2,w-(3*x.1+2*x.2.1+2*x.2.2))) ?_ ?_ ?_ ?_ ?_
 · rintro ⟨r,y,z,u⟩ h
   rw[fu9] at h
   simp only[fv3];omega
 · rintro ⟨r,y,z⟩ h
   rw[fv3] at h
   simp only[fu9];omega
 · rintro ⟨r,y,z,u⟩ h
   rw[fu9] at h
   simp only[Prod.mk.injEq,true_and];omega
 · rintro ⟨r,y,z⟩ _;rfl
 · rintro ⟨r,y,z,u⟩ h
   rw[fu9] at h
   simp only[show w-(3*r+2*y+2*z)=u by omega]
theorem tails_eq(n k x:ℕ):
  ∑e∈range (k+1),tails n e x=(correction n k x:ℤ):=by
 rw[correction,Nat.cast_sum]
 refine sum_congr rfl fun e _=> ?_
 rw[tails,pos,sum_filter,←sum_add_distrib,fu8]
 simp only[triangle,sum_filter,sum_product,Nat.cast_sum]
 refine sum_congr rfl fun r _=>sum_congr rfl fun y _=>sum_congr rfl fun z _=> ?_
 simp only[fvY,fvZ]
 split_ifs<;>omega
theorem fvJ(m k:ℕ):
  (∑e∈range (k+1),origin m e)=(k+1:ℤ)*((m:ℤ)-(k+1)):=by
 induction k with
 | zero=>simp[origin]
 | succ k ih=>
  rw[sum_range_succ,ih,origin]
  push_cast
  ring
theorem fvu(m k n x:ℕ):
  (∑d∈range (k+1),(origin m (k-d)*count n-slope n-tails n (k-d) x)) =
  (k+1:ℤ)*(((m:ℤ)-(k+1))*count n-slope n)-correction n k x:=by
 have hh:=sum_range_reflect (fun e=>origin m e*count n-slope n-tails n e x) (k+1)
 simp only[Nat.add_sub_cancel] at hh
 rw[hh,sum_sub_distrib,sum_sub_distrib,←sum_mul,fvJ,sum_const,nsmul_eq_mul,
   card_range,tails_eq]
 push_cast
 ring
noncomputable def middle(a w k m n:ℕ):ℤ:=
 (cost a w w m:ℤ)-cost (a-k-1) n n m+(k+1:ℤ)*(((m:ℤ)-(k+1))*count n-slope n)
theorem fve(ha:2*w≤a)(hm:4*w≤3*m)(ht:3*w≤2*m+k)
  (hw:3*k+n+3=w):
  (cost a w k m:ℤ)=middle a w k m n-correction n k (arg w m a k):=by
 rw[fvX (by omega:k≤w/3),Nat.cast_sum]
 have hh (d:ℕ) (hd:d∈range (k+1)):=fvC ha hm ht hw
  (Nat.le_of_lt_succ (mem_range.mp hd))
 rw[sum_congr rfl hh,sum_add_distrib,fvu,middle,fvt hw (by omega:k<a),
  Nat.cast_add,Nat.cast_sum]
 ring
end
end
end
end aaa.Trim
namespace aaa.Trim
section
open Finset Biv adI
open scoped Classical
variable{a b c d e i j k l m n r s t u w x y z:ℕ}
theorem count_eq(w:ℕ):count w=asS 0 w:=by
 rw[←asT (by decide)]
 simp[count]
theorem fv2(w:ℕ):
  (∑x∈aru w,(atb x:ℤ))=asS 1 w:=by
 rw[←asT (by decide)]
 simp only[pow_one,Nat.cast_sum]
theorem aei(w:ℕ):
  slope w=(w:ℤ)*count w-asS 1 w:=by
 have hh:(∑x∈aru w,(x.1:ℤ))= ∑x∈aru w,(x.2.2.2:ℤ):=by
  let sw:Cell→ Cell:=fun (b,c,d,s)=>(s,c,d,b)
  have h:∀x∈aru w,sw x∈aru w:=by
   rintro ⟨b,c,d,s⟩ hx
   rw[art] at hx
   rw[show sw (b,c,d,s)=(s,c,d,b) by rfl,art]
   omega
  refine sum_nbij' sw sw h h ?_ ?_ ?_<;>rintro ⟨b,c,d,s⟩ _<;>rfl
 have hm:(w:ℤ)*count w= ∑_∈aru w,(w:ℤ):=by
  rw[sum_const,nsmul_eq_mul,mul_comm];rfl
 rw[eq_sub_iff_add_eq,←fv2,hm,slope]
 have hz:=sub_eq_zero.mpr hh
 rw[←sum_sub_distrib] at hz
 conv_rhs=>rw[←add_zero (∑_∈aru w,(w:ℤ)),←hz]
 rw[←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl ?_
 rintro ⟨b,c,d,s⟩ hx
 rw[art] at hx
 simp only[fvi,atb]
 omega
theorem fvK(w:ℕ):
  (∑x∈cells w,(x.1:ℤ)) + ∑x∈pos w,(x.1:ℤ) =
   slope w-asS 1 w:=by
 have hm:M 3*G 2*G 2*G 1*(1+R 1)=G 1*G 2*M 3*G 1:=by
  rw[fvI];ring
 have h0:R 0=1:=arq
 have hc (a:ℕ):pick w 0 (M 3*G 2*G 2*G 1*R a) =
   ∑x∈face w a 3 2 2 1,(x.1:ℤ):=by
  simpa only[seq_one,fvM (by decide:0<3),fvH,fv4,mul_one,R] using
   marks (by decide:0<3) (by decide:0<2) (by decide:0<2) (by decide:0<1)
    w a fvH fv4 fv4 fv4
 have hd:pick w 0 (G 1*G 2*M 3*G 1*R 0)= ∑x∈aru w,(x.2.2.1:ℤ):=by
  simpa only[seq_one,fvM (by decide:0<3),fvH,fv4,one_mul,mul_one,R,aru] using
   marks (by decide:0<1) (by decide:0<2) (by decide:0<3) (by decide:0<1)
    w 0 fv4 fv4 fvH fv4
 have h:=congrArg (pick w 0) hm
 have ht:=hc 0
 rw[h0,mul_one] at ht hd
 rw[mul_add,mul_one,map_add,ht,hc,hd] at h
 have hx:=fvG w 1 0 (fun x=>(x.1:ℤ))
 rw[pos_iff] at hx
 rw[hx] at h
 refine h.trans ?_
 rw[slope,←fv2,←sum_sub_distrib]
 refine sum_congr rfl fun x _=> ?_
 simp only[atb,fvi]
 omega
end
section
open Finset Biv adI
open scoped Classical
variable{a b c d e i j k l m n r s t u w x y z:ℕ}
section
def fvO(x:Cell):ℤ:=(x.2.2.1:ℤ)-x.2.1
def fvp:Cell→ Cell:=fun (r,y,z,u)=>(r,z,y,u)
theorem fvP{S:Finset Cell}(h:∀x∈S,fvp x∈S):
  ∑x∈S,fvO x=0:=by
 have hh:(∑x∈S,(x.2.2.1:ℤ))= ∑x∈S,(x.2.1:ℤ):=by
  refine sum_nbij' fvp fvp h h ?_ ?_ ?_<;>rintro ⟨r,y,z,u⟩ _<;>rfl
 unfold fvO
 rw[sum_sub_distrib,hh,sub_self]
theorem fvq(n:ℕ):∀x∈cells n,fvp x∈cells n:=by
 rintro ⟨r,y,z,u⟩ hx
 rw[fu9] at hx
 rw[fvp,fu9]
 omega
theorem fvr(n:ℕ):∀x∈pos n,fvp x∈pos n:=by
 rintro ⟨r,y,z,u⟩ hx
 rw[pos,mem_filter] at hx ⊢
 exact⟨fvq n _ hx.1,hx.2⟩
theorem fv0(hh:2*e+2*n≤x):
  tails n e x=((x:ℤ)-2*e-n)*count n-(slope n-asS 1 n):=by
 let L:=(x:ℤ)-2*e-n
 have ha:(∑p∈cells n,fvY x e p) =
   L*(∑_∈cells n,(1:ℤ)) - ∑p∈cells n,(p.1:ℤ) +
   (∑p∈cells n,fvO p) + ∑p∈cells n,bnG p:=by
  rw[mul_sum,←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨r,y,z,u⟩ hp
  rw[fu9] at hp
  simp only[mul_one,L,fvY,fvO,bnG]
  omega
 have hb:(∑p∈pos n,fvZ x e p) =
   L*(∑_∈pos n,(1:ℤ)) - ∑p∈pos n,(p.1:ℤ) +
   (∑p∈pos n,fvO p) - ∑p∈pos n,bnG p:=by
  rw[mul_sum,←sum_sub_distrib,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl ?_
  rintro ⟨r,y,z,u⟩ hp
  rw[pos,mem_filter,fu9] at hp
  simp only[mul_one,L,fvZ,fvO,bnG]
  omega
 rw[tails,ha,hb,fu6,fvP (fvq _),fvP (fvr _),←fvK,←count_sum]
 unfold L
 ring
theorem fvd(hh:2*k+2*n≤x):
  (correction n k x:ℤ) =
   (k+1:ℤ)*(((x:ℤ)-k-n)*count n-(slope n-asS 1 n)):=by
 rw[←tails_eq]
 have he (e:ℕ) (he:e∈range (k+1)):
   tails n e x= origin (x+1) e*count n-((n:ℤ)*count n+slope n-asS 1 n):=by
  rw[fv0 (by rw[mem_range] at he;omega),origin]
  push_cast
  ring
 rw[sum_congr rfl he,sum_sub_distrib,←sum_mul,fvJ,sum_const,card_range,nsmul_eq_mul]
 push_cast
 ring
end
section
noncomputable def fu2(k:ℕ)(p:Shape):Shape:=p+Finsupp.single 3 k
noncomputable def fvT(k:ℕ)(p:Shape):Shape:=p-Finsupp.single 3 k
theorem fvR(p:Shape)(k:ℕ):fu2 k p 3=p 3+k:=by
 simp[fu2]
theorem fu3(p:Shape)(k:ℕ):(fu2 k p).degree=p.degree+k:=by
 simp[fu2,Finsupp.degree_single]
theorem fu4(p:Shape)(k:ℕ):ord (fu2 k p)= ord p+3*k:=by
 rw[ad8,ad8,fvR]
 simp only[fu2,Finsupp.add_apply,Finsupp.single_apply]
 norm_num
 omega
theorem fvU(p:Shape)(k:ℕ):fvT k (fu2 k p)=p:=by
 exact add_tsub_cancel_right _ _
theorem fu5(p:Shape)(h:k≤p 3):fu2 k (fvT k p)=p:=by
 apply tsub_add_cancel_of_le
 intro j
 by_cases hj:j=3
 · subst j
   simpa using h
 · simp[Ne.symm hj]
theorem fvk(hw:3*k+n+3=w)(ha:k<a){M:Type} [AddCommMonoid M]
  (f:Shape→M):
  ∑p∈adI.entries a w w,f p= ∑p∈adI.entries a w k,f p +
   ∑p∈adI.entries (a-k-1) n n,f (fu2 (k+1) p):=by
 have he:(adI.entries a w w).filter (fun p=>p 3≤k)=adI.entries a w k:=by
  ext p
  simp only[mem_filter,entry]
  omega
 rw[←sum_filter_add_sum_filter_not (adI.entries a w w) (fun p=>p 3≤k),he]
 congr 1
 symm
 have hd (p:Shape) (hp:p∈(adI.entries a w w).filter fun p=> ¬ p 3≤k):
   fu2 (k+1) (fvT (k+1) p)=p:=fu5 p (by have:=(mem_filter.mp hp).2;omega)
 refine sum_nbij' (fu2 (k+1)) (fvT (k+1)) ?_ ?_ (fun _ _=>fvU ..) hd ?_
 · intro p hp
   simp only[mem_filter,entry,fvR,fu3,fu4] at hp ⊢
   omega
 · intro p hp
   have h:=hd p hp
   have ho:=fu4 (fvT (k+1) p) (k+1)
   have he:=fu3 (fvT (k+1) p) (k+1)
   rw[h] at ho he
   rw[entry]
   rw[mem_filter,entry] at hp
   have hv:=ad8 (fvT (k+1) p)
   omega
 · intro p _
   rfl
end
section
theorem fvN(ha:w≤a):
  (aHc a w:ℤ)=((a:ℤ)+1)*count w-asS 1 w:=by
 have hh:aHc a w+asS 1 w=(a+1)*count w:=by
  rw[aHd,←asT (by decide)]
  have he:(a+1)*count w= ∑_∈aru w,(a+1):=by
   rw[sum_const,smul_eq_mul,mul_comm];rfl
  rw[he,←sum_add_distrib]
  refine sum_congr rfl fun p hp=> ?_
  have:=(aGT hp).trans ha
  rw[pow_one]
  omega
 rw[eq_sub_iff_add_eq]
 exact_mod_cast hh
theorem fvf(ha:2*w≤a)(hw:3*k+n+3=w)(hm:m=a+2*w):
  (cost a w k m:ℤ)=(cost a w w m:ℤ)-cost (a-k-1) n n m +
   (k+1:ℤ)*aHc (a-k-1) n:=by
 have he:(arg w m a k:ℤ)-k-n=(m:ℤ)-a-1:=by
  unfold arg;omega
 rw[fve ha (by omega) (by omega) hw,middle,
  fvd (by unfold arg;omega),he,fvN (by omega:n≤a-k-1)]
 rw[show((a-k-1:ℕ):ℤ)=(a:ℤ)-k-1 by omega]
 ring
theorem fvc(ha:2*w≤a)(hw:3*k+n+3=w)(hd:d*a≤m):
  (aFJ a w k d m:ℤ)=(aFJ a w w d m:ℤ)-aFJ (a-k-1) n n d m +
   d*(k+1:ℤ)*aHc (a-k-1) n:=by
 have ht:aFJ a w w d m+d*(k+1)*aHc (a-k-1) n =
   aFJ a w k d m+aFJ (a-k-1) n n d m:=by
  have hs:d*(k+1)*aHc (a-k-1) n =
    ∑_∈adI.entries (a-k-1) n n,d*(k+1):=by
   rw[sum_const,smul_eq_mul,mul_comm];rfl
  unfold aFJ
  rw[fvk hw (by omega),hs,add_assoc,←sum_add_distrib]
  congr 1
  refine sum_congr rfl fun p hp=> ?_
  have hb:=(entry.mp hp).1
  have hc:=(Nat.mul_le_mul_left d (show p.degree+(k+1)≤a by omega)).trans hd
  rw[fu3,Nat.mul_add]
  rw[Nat.mul_add] at hc
  omega
 have ht':=congrArg (Nat.cast:ℕ→ℤ) ht
 push_cast at ht'
 omega
theorem balance(ha:2*w≤a)(hw:3*k+n+3=w)(hm:m=a+2*w)
  (hf:aFL a w m=m*aiJ a w-1*aFQ a w)
  (ht:aFL (a-k-1) n m=m*aiJ (a-k-1) n-1*aFQ (a-k-1) n):
  cost a w k m≤aFJ a w k 1 m:=by
 apply Int.ofNat_le.mp
 rw[fvf ha hw hm,fvc ha hw (by omega),
  aFM (by omega:w≤a),aFM (by omega:n≤a-k-1),hf,ht,
  aGl (by omega:w≤a) (by omega),aGl (by omega:n≤a-k-1) (by omega)]
 simp only[Nat.cast_one,one_mul]
 exact le_rfl
end
section
def agx(a w k m:ℕ):ℤ:=
 let K:=k+1
 let n:=w-3*K
 (aFL a w m:ℤ)-aFL (a-K) n m +
  K*(((m:ℤ)-K)*asS 0 n-((n:ℤ)*asS 0 n-asS 1 n))
noncomputable def fuX(a w k m:ℕ):=correction (w-3*(k+1)) k (arg w m a k)
theorem a5c(ha:2*w≤a)(hw:3*(k+1)≤w)(hm:4*w≤3*m)(ht:3*w≤2*m+k):
  (cost a w k m:ℤ)=agx a w k m-fuX a w k m:=by
 rw[fve ha hm ht (n:=w-3*(k+1)) (by omega),middle,agx,fuX,
  aFM (by omega:w≤a),aFM (by omega:w-3*(k+1)≤a-k-1),aei,count_eq]
 simp only[Nat.sub_sub,Nat.cast_add,Nat.cast_one]
def charge(a w k m:ℕ):=error (arg w m a k)
theorem bracket(ha:2*w≤a)(hw:3*(k+1)≤w)(hm:4*w≤3*m)(ht:3*w≤2*m+k):
  agx a w k m-charge a w k m≤(cost a w k m:ℤ) ∧
  (cost a w k m:ℤ)≤agx a w k m:=by
 rw[a5c ha hw hm ht,charge,fuX]
 have:=fuW (w-3*(k+1)) k (arg w m a k)
 omega
def pass(a w k m:ℕ):Bool:=decide (2*w≤a∧3*(k+1)≤w∧4*w≤3*m∧3*w≤2*m+k)
def fv1(a w k b m e δ j:ℕ):Bool:=
 let v:=m-e*j
 let z:=m-(e+1)*j
 pass a w k v && pass (a-b) (w-6) (k-2) z &&
  decide (agx a w k v+charge (a-b) (w-6) (k-2) z ≤
   (δ:ℤ)+agx (a-b) (w-6) (k-2) z)
theorem fvb(h:pass a w k m=true):
  agx a w k m-charge a w k m≤(cost a w k m:ℤ) ∧
  (cost a w k m:ℤ)≤agx a w k m:=by
 rw[pass,decide_eq_true_eq] at h
 exact bracket h.1 h.2.1 h.2.2.1 h.2.2.2
theorem fva{δ:ℕ}(h:fv1 a w k b m e δ j=true):
  cost a w k (m-e*j)≤δ+cost (a-b) (w-6) (k-2) (m-(e+1)*j):=by
 simp only[fv1,Bool.and_eq_true,decide_eq_true_eq] at h
 have:=(fvb h.1.1).2
 have:=(fvb h.1.2).1
 omega
end
end
end aaa.Trim
end
section
/-! Compare two correction terms before taking an upper bound. -/
namespace aaa.Trim
open Finset Biv adI
variable{n k x y r R K a b w v z j d:ℕ}
def aNd(x:ℕ):=if x=0 then 0 else 1
theorem fu0(n k x:ℕ):
  576*aAd 2 k (aAd 4 n (aAd 3 n (aAd 1 n aNd))) x≤(x+10)^4:=by
 have h₀:aNd 0=0:=rfl
 have h₁ (x:ℕ):1*aAd 1 n aNd x≤(x+1)^1:=by
  simpa using fuZ (p:=1) (n:=0) (s:=0) (c:=1) (f:=aNd) h₀
   (fun i=>by simp[aNd];split<;>decide) (fun t=>by simp) n x
 have h₂ (x:ℕ):6*aAd 3 n (aAd 1 n aNd) x≤(x+4)^2:=by
  simpa only[Nat.add_assoc] using fuZ (p:=3) (aI2 h₀ 1 n) h₁
   (fun t=>by ring_nf;omega) n x
 have h₃ (x:ℕ):72*aAd 4 n (aAd 3 n (aAd 1 n aNd)) x≤(x+8)^3:=by
  simpa only[Nat.add_assoc] using fuZ (p:=4) (aI2 (aI2 h₀ 1 n) 3 n) h₂
   (fun t=>by ring_nf;omega) n x
 simpa only[Nat.add_assoc] using fuZ (p:=2)
  (aI2 (aI2 (aI2 h₀ 1 n) 3 n) 4 n) h₃
  (fun t=>by ring_nf;omega) k x
def fuR(R x e p q z:ℕ):=
 let u:=R-(3*p+2*q+2*z)
 let h:=x-(2*e+4*p+3*q+z)
 if 3*p+2*q+2*z≤R then h+(if 0<u then h-2*u else 0) else 0
theorem fuY(hr:r≤R)(hd:y+2*(R-r)≤x+d)(e p q z:ℕ):
  fuR r y e p q z≤fuR R x e p q z +
   2*d*aNd (y-2*e-4*p-3*q-1*z):=by
 by_cases hh:y-2*e-4*p-3*q-1*z=0
 · rw[hh,show aNd 0=0 from rfl]
   simp only[fuR,mul_zero,add_zero]
   split_ifs<;>omega
 rw[show aNd (y-2*e-4*p-3*q-1*z)=1 by simp only[aNd,if_neg hh],mul_one]
 simp only[fuR]
 split_ifs<;>omega
private theorem sum_extend{f g:ℕ→ℕ}(hr:r≤R)
  (h:∀i,f i≤g i): ∑i∈range (r+1),f i≤ ∑i∈range (R+1),g i:=by
 refine(sum_le_sum (s:=range (r+1)) (fun i _=>h i)).trans ?_
 exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros;omega)
theorem fuV(hr:r≤R)(hk:k≤K)(hd:y+2*(R-r)≤x+d):
  correction r k y≤correction R K x+d*(y+10)^4/288:=by
 have h:correction r k y≤correction R K x +
   2*d*aAd 2 (K+1) (aAd 4 (R+1) (aAd 3 (R+1) (aAd 1 (R+1) aNd))) y:=by
  change (∑e∈range (k+1), ∑p∈range (r+1), ∑q∈range (r+1),
   ∑z∈range (r+1),fuR r y e p q z) ≤
   (∑e∈range (K+1), ∑p∈range (R+1), ∑q∈range (R+1),
   ∑z∈range (R+1),fuR R x e p q z)+_
  simp only[aAd,mul_sum,←sum_add_distrib]
  exact sum_extend hk fun e=>sum_extend hr fun p=>
   sum_extend hr fun q=>sum_extend hr fun z=>fuY hr hd e p q z
 apply h.trans
 apply Nat.add_le_add_left
 rw[Nat.le_div_iff_mul_le (by decide)]
 apply le_trans _ (Nat.mul_le_mul_left d (fu0 (R+1) (K+1) y))
 exact le_of_eq (by ring)
def fuS(R r x y:ℕ):=
 if y=0 then 0 else min (error y) ((y+2*(R-r)-x)*(y+10)^4/288)
theorem fuT(hr:r≤R)(hk:k≤K):
  correction r k y≤correction R K x+fuS R r x y:=by
 unfold fuS
 split
 · subst y
   simp[correction]
 have h:=fuV (x:=x) (y:=y) (d:=y+2*(R-r)-x) hr hk (by omega)
 have:=fuW r k y
 omega
def fu1(a w k b u m e δ j:ℕ):Bool:=
 let v:=m-e*j
 let z:=m-(e+1)*j
 pass a w k v && pass (a-b) (w-u) (k-2) z && decide (
  w-u-3*(k-2+1)≤w-3*(k+1) ∧
  agx a w k v+(fuS (w-3*(k+1)) (w-u-3*(k-2+1))
   (arg w v a k) (arg (w-u) z (a-b) (k-2)):ℤ)≤(δ:ℤ)+agx (a-b) (w-u) (k-2) z)
theorem fuU{m e δ u:ℕ}(h:fu1 a w k b u m e δ j=true):
  cost a w k (m-e*j)≤δ+cost (a-b) (w-u) (k-2) (m-(e+1)*j):=by
 simp only[fu1,pass,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hb,hc,hd⟩,⟨hi,hj,hl,hn⟩⟩,hr,hp⟩:=h
 have h₁:=a5c ha hb hc hd
 have h₂:=a5c hi hj hl hn
 have h₃:=fuT (x:=arg w (m-e*j) a k)
  (y:=arg (w-u) (m-(e+1)*j) (a-b) (k-2)) hr (Nat.sub_le k 2)
 unfold fuX at h₁ h₂
 omega
def biR(t a w k b u m e δ j:ℕ):Bool:=
 let v:=m-e*j
 let z:=m-(e+1)*j
 pass a w k v && pass (a-b) (w-u) (k-t) z && decide (
  w-u-3*(k-t+1)≤w-3*(k+1) ∧
  agx a w k v+(fuS (w-3*(k+1)) (w-u-3*(k-t+1))
   (arg w v a k) (arg (w-u) z (a-b) (k-t)):ℤ)≤(δ:ℤ)+agx (a-b) (w-u) (k-t) z)
theorem biC{m e δ u t:ℕ}(h:biR t a w k b u m e δ j=true):
  cost a w k (m-e*j)≤δ+cost (a-b) (w-u) (k-t) (m-(e+1)*j):=by
 simp only[biR,pass,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hb,hc,hd⟩,⟨hi,hj,hl,hn⟩⟩,hr,hp⟩:=h
 have h₁:=a5c ha hb hc hd
 have h₂:=a5c hi hj hl hn
 have h₃:=fuT (x:=arg w (m-e*j) a k)
  (y:=arg (w-u) (m-(e+1)*j) (a-b) (k-t)) hr (Nat.sub_le k t)
 unfold fuX at h₁ h₂
 omega
end aaa.Trim
end
section
section HingeFrame
namespace aaa.bgQ
variable{C R E f B J i j t b:Nat}
def j91(C R E f J i b j:Nat):Prop:=
 let s:=R+2*f-b
 let r:=min E (J/2)
 j≤3*i∧j≤2*i+r∧j≤3*s∧j≤2*s+r ∧
 j≤ s+b+(C-f)∧j≤ s+b+r∧4*j≤6*s+3*b ∧
 3*j≤4*s+2*b+r∧j≤ i+J∧j≤ s+J∧2*j≤2*s+b+J
structure Phase(C R E f J:Nat):Prop where
 bound:R≤E
 kag:E≤C
 set:f≤C
 pos:0<f
 first:f+min E (f-1)≤J
 last:J≤f+min E f
def j93(R f J t:Nat):=min (R+f-t) (2*R+2*f-J-2*t)
theorem advance(h:Phase C R E f J)(hb:b≤R+2*f)
  (hs:j91 C R E f J i b j)(hp:¬ j91 C R E f (J-1) i b j):
  f+J≤j:=by
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
 simp only[j91] at hs hp
 apply Classical.byContradiction
 intro h
 apply hp
 obtain⟨_,_,_,_,_,_,_,_,_,_,_⟩:=hs
 refine⟨by omega,by omega,by omega,by omega,by omega,by omega,
  by omega,by omega,by omega,by omega,by omega⟩
theorem Phase.steps(h:Phase C R E f J):
  0<J∧f≤J∧J≤2*f∧f+min E (f-1)≤J∧f=max ((J+1)/2) (J-E):=by
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
 omega
theorem Phase.lower(h:Phase C R E f J)(hb:b≤R+2*f)
  (hs:j91 C R E f J i b (f+J+t)):
  t≤R∧J+t≤C+R∧f+t≤ i∧b≤j93 R f J t:=by
 have hx:=h.steps
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
 simp only[j91] at hs
 obtain⟨_,_,_,_,_,_,_,_,_,_,_⟩:=hs
 unfold j93
 exact⟨by omega,by omega,by omega,by omega⟩
theorem Phase.accept(h:Phase C R E f J)
  (ht:t≤R)(hz:J+t≤C+R)
  (hi:f+t≤ i)(hu:b≤j93 R f J t):
  j91 C R E f J i b (f+J+t):=by
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
 unfold j93 at hu
 unfold j91
 refine⟨by omega,by omega,by omega,by omega,by omega,by omega,
  by omega,by omega,by omega,by omega,by omega⟩
theorem Phase.previous(h:Phase C R E f J)
  (ht:t≤R)(hz:J+t≤C+R)
  (hi:f+t< i)(hu:b<j93 R f J t):
  j91 C R E f (J-1) i b (f+J+t):=by
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
 unfold j93 at hu
 unfold j91
 refine⟨by omega,by omega,by omega,by omega,by omega,by omega,
  by omega,by omega,by omega,by omega,by omega⟩
theorem edge(h:Phase C R E f J)(hb:b≤R+2*f):
  j91 C R E f J i b j∧ ¬ j91 C R E f (J-1) i b j↔
   ∃t,j=f+J+t∧t≤R∧J+t≤C+R∧f+t≤ i∧b≤j93 R f J t ∧
    (b=j93 R f J t∨i=f+t):=by
 constructor
 · rintro ⟨hs,hp⟩
   have he:=advance h hb hs hp
   obtain⟨t,rfl⟩:∃t,j=f+J+t:=⟨j-(f+J),by omega⟩
   obtain⟨ht,hz,hi,hu⟩:=h.lower hb hs
   refine⟨t,rfl,ht,hz,hi,hu,?_⟩
   apply Classical.byContradiction
   intro hn
   exact hp (h.previous ht hz (by omega) (by omega))
 · rintro ⟨t,rfl,ht,hz,hi,hu,he⟩
   refine⟨h.accept ht hz hi hu,?_⟩
   intro hp
   have hx:=h.steps
   simp only[j91] at hp
   obtain⟨_,_,_,_,_,_,_,_,_,_,_⟩:=hp
   unfold j93 at he
   omega
theorem Phase.width(h:Phase C R E f J)(ht:t≤R):
  j93 R f J t≤R+2*f ∧
  j93 R f J t+2*t+2*J=min (R+f+t+2*J) (2*R+2*f+J):=by
 have hx:=h.steps
 unfold j93
 omega
theorem Phase.count(hC:2≤C)(h:Phase C R E f J)(ht:t≤R)(hz:J+t≤C+R):
  2*(2*f+J+2*t)≤3*(2*C+R) ∧
  j93 R f J t+(C-f)+(f+t)≤2*(2*C+R):=by
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
 unfold j93
 omega
variable{m a d z:Nat}
def active(C R E f J b i:Nat):=
 let s:=R+2*f-b
 let r:=min E (J/2)
 min (min (min (3*i) (2*i+r))
    (min (min (min (3*s) (2*s+r)) (min (s+b+(C-f)) (s+b+r)))
     (min ((6*s+3*b)/4) ((4*s+2*b+r)/3))))
  (min (min (i+J) (s+J)) ((2*s+b+J)/2))
theorem kar:j≤active C R E f J b i↔j91 C R E f J i b j:=by
 unfold active j91
 simp only[Nat.le_min,Nat.le_div_iff_mul_le (by decide:0<2),
  Nat.le_div_iff_mul_le (by decide:0<3),Nat.le_div_iff_mul_le (by decide:0<4)]
 rw[Nat.mul_comm j 4,Nat.mul_comm j 3,Nat.mul_comm j 2]
 simp only[and_assoc]
theorem j91.raise(h:j91 C R E f (J-1) i b j):j91 C R E f J i b j:=by
 simp only[j91] at h ⊢
 obtain⟨_,_,_,_,_,_,_,_,_,_,_⟩:=h
 refine⟨by omega,by omega,by omega,by omega,by omega,by omega,
  by omega,by omega,by omega,by omega,by omega⟩
theorem Phase.j99(h:Phase C R E f J):
  f=(J+1)/2∨R+f≤J:=by
 have:=h.steps
 have:=h.bound
 omega
theorem kaA(ht:t≤R)(hb:J≤2*f)
  (hf:f=(J+1)/2∨R+f≤J):
  let B:=j93 R f J t
  (B=R+f-t∧f=(J+1)/2∧J+2*t≤2*R) ∨
  (B=2*R+2*f-J-2*t∧2*R≤J+2*t):=by
 unfold j93
 omega
theorem kaB(f J t R m B:Nat)(h1:t≤R)(h2:J≤2*f)
  (h3:f=(J+1)/2∨R+f≤J)(h4:2*f+J+2*t≤ m)
  (h5:B=j93 R f J t):
  B+(m-(f+J+t)+1)-(f+t) =
   min (m+1+R-(3*(J+2*t)+1)/2) (m+1+2*R-2*(J+2*t)):=by
 rw[h5]
 rcases kaA h1 h2 h3 with h | h<;>omega
theorem kaC(C d a f J m t B:Nat)(hf:f≤C)
  (hf':B+(C-f)+d+(f+t)≤a)(hm:2*f+J+2*t≤ m):
  B+((min (m-(f+J+t)) (a-B-(C-f)-d)+1)-(f+t)) =
   min (a+1-(C+d)-t) (B+(m-(f+J+t)+1)-(f+t)):=by
 omega
theorem j97(h:Phase C R E f J)
  (ht:t≤R)(hz:J+t≤C+R)(ha:2*(2*C+R+3*d)≤a)
  (hm:3*(2*C+R+3*d)≤2*m)(hC:2≤C):
  j93 R f J t +
    ((min (m-(f+J+t)) (a-j93 R f J t-(C-f)-d)+1)-(f+t)) =
   min (a+1-(C+d)-t)
    (min (m+1+R-(3*(J+2*t)+1)/2) (m+1+2*R-2*(J+2*t))):=by
 have hy:=h.count hC ht hz
 have h₁:2*f+J+2*t≤ m:=by omega
 have h₂:j93 R f J t+(C-f)+d+(f+t)≤a:=by omega
 rw[kaC C d a f J m t _ h.set h₂ h₁,
  kaB f J t R m _ ht h.steps.2.2.1 h.j99 h₁ rfl]
theorem kam(h:R≤E)(h':E≤C)(hj:1≤J)(hj':J≤C+R):
  Phase C R E (max ((J+1)/2) (J-E)) J:=by
 constructor<;>omega
end aaa.bgQ
end HingeFrame
section HingeEdges
namespace aaa.bgQ
open Finset
variable{a m C R E d f B J i j t b:ℕ}
def slice(a m C R E d f J:ℕ):=
 ∑b∈range (R+2*f+1), ∑i∈range (a-b-(C-f)-d+1),(m-i-active C R E f J b i)
abbrev Point:=Σ (_:ℕ),Σ (_:ℕ),ℕ
def kaw(a m C R E d f J:ℕ):Finset Point:=
 (range (R+2*f+1)).sigma fun b=>(range (a-b-(C-f)-d+1)).sigma fun i=>
  Ioc (active C R E f (J-1) b i) (min (active C R E f J b i) (m-i))
theorem kae:
  (⟨b,i,j⟩:Point)∈kaw a m C R E d f J↔
  b≤R+2*f∧i≤a-b-(C-f)-d ∧
   (j91 C R E f J i b j∧ ¬ j91 C R E f (J-1) i b j)∧j≤ m-i:=by
 simp only[kaw,mem_sigma,mem_range,Nat.lt_succ_iff,mem_Ioc,Nat.le_min,kar,
  show active C R E f (J-1) b i<j↔ ¬ j91 C R E f (J-1) i b j from
   lt_iff_not_ge.trans (not_congr kar)]
 tauto
theorem aAm(a m C R E d f J:ℕ):
  slice a m C R E d f (J-1) =
   slice a m C R E d f J+(kaw a m C R E d f J).card:=by
 simp only[slice,kaw,card_sigma,Nat.card_Ioc,←sum_add_distrib]
 apply sum_congr rfl
 intro b _
 apply sum_congr rfl
 intro i _
 have ht:active C R E f (J-1) b i≤active C R E f J b i:=
  kar.mpr (j91.raise (kar.mp le_rfl))
 omega
def kap(a m C R d f J t:ℕ):=
 min (m-(f+J+t)) (a-j93 R f J t-(C-f)-d)
def aS6(B s n:ℕ):Finset (Σ _:ℕ,ℕ):=
 (range (B+1)).sigma fun b=>Icc s (if b=B then n else s)
theorem kav(B s n:ℕ):(aS6 B s n).card=B+(n+1-s):=by
 rw[aS6,card_sigma,sum_range_succ]
 simp only[Nat.card_Icc,ite_true]
 have h:(∑b∈range B,((if b=B then n else s)+1-s))=B:=by
  rw[sum_congr rfl (g:=fun _=>1) (by
   intro b hb
   rw[if_neg (mem_range.mp hb).ne];omega)]
  simp
 rw[h]
def wedge(a m C R d f J:ℕ):Finset Point:=
 ((range (R+1)).filter (fun t=>J+t≤C+R)).sigma fun t=>
  aS6 (j93 R f J t) (f+t) (kap a m C R d f J t)
theorem kaf(h:Phase C R E f J)(hC:2≤C)
  (ha:2*(2*C+R+3*d)≤a)(hm:3*(2*C+R+3*d)≤2*m):
  (⟨t,b,i⟩:Point)∈wedge a m C R d f J↔
   t≤R∧J+t≤C+R∧b≤j93 R f J t∧f+t≤ i ∧
   (b=j93 R f J t∨i=f+t)∧i≤a-b-(C-f)-d∧i+(f+J+t)≤m:=by
 simp only[wedge,aS6,mem_sigma,mem_filter,mem_range,Nat.lt_succ_iff,mem_Icc,kap]
 by_cases ht:t≤R
 · by_cases hz:J+t≤C+R
   · have hx:=h.count hC ht hz
     generalize j93 R f J t=B at *
     split<;>omega
   · simp[hz]
 · simp[ht]
def toPoint(f J:ℕ):Point→ Point
 | ⟨t,b,i⟩=>⟨b,i,f+J+t⟩
def bfN(f J:ℕ):Point→ Point
 | ⟨b,i,j⟩=>⟨j-(f+J),b,i⟩
theorem kax(h:Phase C R E f J)(hC:2≤C)
  (ha:2*(2*C+R+3*d)≤a)(hm:3*(2*C+R+3*d)≤2*m):
  (kaw a m C R E d f J).card=(wedge a m C R d f J).card:=by
 symm
 refine card_nbij' (toPoint f J) (bfN f J) ?_ ?_ ?_ ?_
 · rintro ⟨t,b,i⟩ hx
   obtain⟨ht,hz,hb,hi,he,h₁,h₂⟩:=(kaf h hC ha hm).mp hx
   have hb':=hb.trans (h.width ht).1
   exact kae.mpr ⟨hb',h₁,(edge h hb').mpr ⟨t,rfl,ht,hz,hi,hb,he⟩,by omega⟩
 · rintro ⟨b,i,j⟩ hx
   obtain⟨hb,hi,hx,hj⟩:=kae.mp hx
   obtain⟨t,rfl,ht,hz,hr,hu,he⟩:=(edge h hb).mp hx
   simp only[bfN,Nat.add_sub_cancel_left]
   have hpos:=h.pos
   exact(kaf h hC ha hm).mpr ⟨ht,hz,hu,hr,he,hi,by omega⟩
 · rintro ⟨t,b,i⟩ _
   simp only[bfN,toPoint,Nat.add_sub_cancel_left]
 · rintro ⟨b,i,j⟩ hx
   obtain⟨hb,_,hx,_⟩:=kae.mp hx
   obtain⟨t,rfl,_⟩:=(edge h hb).mp hx
   simp only[bfN,toPoint,Nat.add_sub_cancel_left]
def j9K(a m P R J t:ℕ):=
 min (a+1-P-t) (min (m+1+R-(3*(J+2*t)+1)/2) (m+1+2*R-2*(J+2*t)))
def aln(a m P C R J:ℕ):=
 ∑t∈(range (R+1)).filter (fun t=>J+t≤C+R),j9K a m P R J t
theorem kau(h:Phase C R E f J)(hC:2≤C)
  (ha:2*(2*C+R+3*d)≤a)(hm:3*(2*C+R+3*d)≤2*m):
  slice a m C R E d f (J-1) =
   slice a m C R E d f J+aln a m (C+d) C R J:=by
 rw[aAm,kax h hC ha hm,wedge,card_sigma,aln]
 congr 1
 refine sum_congr rfl fun t ht=> ?_
 obtain⟨hr,hz⟩:=mem_filter.mp ht
 rw[kav]
 exact j97 h (Nat.le_of_lt_succ (mem_range.mp hr)) hz ha hm hC
end aaa.bgQ
end HingeEdges
section HingeLayer
namespace aaa.bgQ
open Finset
variable{a m C R E d f B J i j t b:ℕ}
def budget(E f:ℕ):=f+min E f
theorem j9Y(i b C R E f:ℕ):
  active C R E f (budget E f) b i =
   asd.bhn i b (C-f) (R+2*f-b) E f:=by
 have he:min E (budget E f/2)=min E f:=by
  unfold budget;omega
 unfold active
 dsimp only
 rw[he]
 unfold budget asd.bhn asd.aaK asd.limit
 dsimp only
 simp only[Nat.add_assoc]
theorem j95(hf:f<C):
  slice a m (C-1) (R+2) E d f (budget E f) =
   slice a m C R E d (f+1) (budget E f):=by
 have e:R+2+2*f=R+2*(f+1):=by omega
 have g:C-1-f=C-(f+1):=by omega
 simp only[slice,active,e,g]
def before(a m P C R J:ℕ):=
 ∑j∈range J,aln a m P C R (j+1)
theorem j96(hC:2≤C)(hr:R≤E)(he:E≤C)
  (ha:2*(2*C+R+3*d)≤a)(hm:3*(2*C+R+3*d)≤2*m)
  (hf:f<C):
  slice a m (C-1) (R+2) E d f (budget E f)+before a m (C+d) C R (budget E f) =
  slice a m C R E d (f+1) (budget E (f+1))+before a m (C+d) C R (budget E (f+1)):=by
 rw[j95 hf]
 have hj:∀j,budget E f≤j→j<budget E (f+1) →
   slice a m C R E d (f+1) j =
   slice a m C R E d (f+1) (j+1)+aln a m (C+d) C R (j+1):=by
  intro j hl hu
  have phase:Phase C R E (f+1) (j+1):=by
   unfold budget at hl hu
   exact⟨hr,he,by omega,by omega,by omega,by omega⟩
  have hg:=kau phase hC ha hm
  rw[Nat.add_sub_cancel] at hg
  exact hg
 have hx:=hj _ le_rfl (by unfold budget;omega)
 have hp:∀j,before a m (C+d) C R (j+1) =
   before a m (C+d) C R j+aln a m (C+d) C R (j+1):=fun j=>sum_range_succ _ _
 have h₀:budget E (f+1)=budget E f+1∨budget E (f+1)=budget E f+2:=by
  unfold budget;omega
 rcases h₀ with h | h
 · rw[h,hp,hx];omega
 · have hy:=hj (budget E f+1) (by omega) (by omega)
   rw[h,show budget E f+2=budget E f+1+1 by rfl,hp,hp,hx,hy];omega
def total(a m C R E d:ℕ):=
 ∑f∈range (C+1),slice a m C R E d f (budget E f)
theorem j9R(hC:2≤C)(hr:R≤E)(he:E≤C)
  (ha:2*(2*C+R+3*d)≤a)(hm:3*(2*C+R+3*d)≤2*m):
  total a m C R E d+before a m (C+d) C R (budget E C) =
   total a m (C-1) (R+2) E d+slice a m C R E d 0 0:=by
 let G:=fun j=>before a m (C+d) C R (budget E j)
 let B:=fun j=>slice a m (C-1) (R+2) E d j (budget E j)
 let F:=fun j=>slice a m C R E d j (budget E j)
 have aux:∀n≤C,(∑i∈range n,F (i+1))+G n= ∑i∈range n,B i:=by
  intro n
  induction n with
  | zero=>intro _;simp[G,budget,before]
  | succ n ih=>
   intro hn
   have hi:B n+G n=F (n+1)+G (n+1):=j96 hC hr he ha hm hn
   specialize ih (by omega)
   rw[sum_range_succ,sum_range_succ]
   omega
 have h:=aux C le_rfl
 have h0:budget E 0=0:=by simp[budget]
 unfold total
 rw[sum_range_succ',show C-1+1=C by omega,h0]
 change (∑i∈range C,F (i+1))+_+G C=(∑i∈range C,B i)+_
 omega
theorem j9A(hr:R≤E)(he:E≤C)(a m P:ℕ):
  before a m P C R (budget E C) =
   ∑t∈range (R+1), ∑x∈range (C+R-t),j9K a m P R (x+1) t:=by
 unfold before aln
 simp only[sum_filter]
 rw[sum_comm]
 refine sum_congr rfl ?_
 intro t ht
 rw[←sum_filter]
 have h:(range (budget E C)).filter (fun j=>j+1+t≤C+R)=range (C+R-t):=by
  ext j
  simp only[mem_filter,mem_range,budget]
  omega
 rw[h]
end aaa.bgQ
end HingeLayer
section HingePulse
namespace aaa.bgQ
open Finset
variable{a m P C R d t v w s i j k n:ℕ}
def drop(s i:ℕ):=max ((3*i+1)/2) (2*i-s)
def aNd(s v i:ℕ):ℕ:=(v-i)-(v-drop s i)
def ajE(s v:ℕ):ℕ:= ∑i∈range v,aNd s v (i+1)
theorem kan(s v i:ℕ):aNd s v i+(v-drop s i)=v-i:=by
 unfold aNd drop
 omega
theorem kao(s i:ℕ)(h:w≤v):aNd s w i≤aNd s v i:=by
 unfold aNd drop
 omega
theorem extend(s v n:ℕ)(h:v≤n):
  (∑i∈range n,aNd s v (i+1))=ajE s v:=by
 unfold ajE
 symm
 refine sum_subset (range_mono h) ?_
 intro i _ hi
 simp only[mem_range] at hi
 unfold aNd
 omega
theorem dTA(s:ℕ)(h:w≤v):ajE s w≤ajE s v:=by
 rw[←extend s w v h,ajE]
 exact sum_le_sum fun i _=>kao _ _ h
theorem kah(s v w:ℕ):ajE s v≤ajE s w+v*(v-w):=by
 by_cases hv:v≤w
 · exact(dTA s hv).trans (Nat.le_add_right _ _)
 rw[←extend s w v (by omega),ajE]
 have h:v*(v-w)= ∑_i∈range v,(v-w):=by simp
 rw[h,←sum_add_distrib]
 refine sum_le_sum fun i _=> ?_
 unfold aNd drop
 omega
def triangle(v:ℕ):= ∑i∈range v,(v-i)
theorem j9S(v:ℕ):2*triangle v=v*(v+1):=by
 induction v with
 | zero=>simp[triangle]
 | succ v ih=>
  have h:triangle (v+1)=triangle v+(v+1):=by
   unfold triangle
   rw[sum_range_succ',Nat.add_comm _ (v+1-0),Nat.sub_zero,Nat.add_comm (v+1)]
   simp
  rw[h,Nat.mul_add,ih]
  ring
theorem j94(s v:ℕ):ajE s v≤triangle (v-1):=by
 have h:(∑i∈range v,(v-(i+1)))=triangle (v-1):=by
  cases v with
  | zero=>simp[triangle]
  | succ v=>rw[sum_range_succ];simp[triangle]
 rw[←h,ajE]
 refine sum_le_sum fun i _=> ?_
 exact Nat.sub_le _ _
theorem kai(s v n:ℕ)(hn:v+s≤2*(n+1)):
  ajE s v + ∑i∈range n,(v-drop s (i+1))=triangle (v-1):=by
 have hh:(∑i∈range n,(v-drop s (i+1))) =
   ∑i∈range v,(v-drop s (i+1)):=by
  by_cases h:n≤v
  · refine sum_subset (range_mono h) ?_
    intro i _ hi
    simp only[mem_range] at hi
    unfold drop
    omega
  symm
  refine sum_subset (range_mono (show v≤n by omega)) ?_
  intro i _ hi
  simp only[mem_range] at hi
  unfold drop
  omega
 rw[hh,ajE,←sum_add_distrib]
 simp only[kan]
 cases v with
 | zero=>simp[triangle]
 | succ v=>rw[sum_range_succ];simp[triangle]
def aaL(m R t x:ℕ):=
 min (m+1+R-(3*(x+2*t)+1)/2) (m+1+2*R-2*(x+2*t))
theorem j98(ht:t≤R)(ha:P+t≤a)(x:ℕ):
  j9K a m P R x t+(m+P+R-(a+2*t)-drop (R-t) x) =
   aaL m R t x:=by
 unfold j9K drop aaL
 omega
theorem kaq(ht:t≤R)(ha:P+t≤a)
  (hn:m+P+R-(a+2*t)+(R-t)≤2*(C+R-t+1)):
  (∑i∈range (C+R-t),j9K a m P R (i+1) t)
    + triangle (m+P+R-(a+2*t)-1) =
   (∑i∈range (C+R-t),aaL m R t (i+1))+ajE (R-t) (m+P+R-(a+2*t)):=by
 rw[←kai (R-t) (m+P+R-(a+2*t)) _ hn,Nat.add_comm (ajE _ _),
  ←Nat.add_assoc,←sum_add_distrib]
 simp only[j98 ht ha]
end aaa.bgQ
end HingePulse
section HingeBase
namespace aaa.bgQ
open Finset
variable{a m C R E d f B J i j t b n v P:ℕ}
theorem j9Q(m n:ℕ):
  (∑i∈range n,(m-i))+triangle (m-n)=triangle m:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.add_assoc,←Nat.sub_sub]
  have h (x:ℕ):x+triangle (x-1)=triangle x:=by
   cases x with
   | zero=>simp
   | succ x=>
    unfold triangle
    rw[Nat.succ_sub_one,sum_range_succ' (n:=x)]
    simp[Nat.add_comm]
  rw[h,ih]
theorem kab(hm:2*t≤m)(ht:t≤n):
  (∑i∈range (n+1),(m-i-min i t))+triangle (m-t-(n+1)) =
   triangle (m-t)+triangle t:=by
 have h:(∑i∈range (n+1),(m-i-min i t)) =
   ∑i∈range (n+1),(m-t-i+(t-i)):=by
  exact sum_congr rfl fun i _=>by omega
 have hx:=j9Q t (n+1)
 rw[show t-(n+1)=0 by omega,show triangle 0=0 by simp[triangle],Nat.add_zero] at hx
 rw[h,sum_add_distrib,hx,add_right_comm,j9Q]
theorem kak(hb:b≤R):
  active C R E 0 0 b i=min i (R-b):=by
 simp only[active,Nat.mul_zero,Nat.add_zero,Nat.zero_div,Nat.min_zero,
  Nat.sub_zero]
 omega
def head(a m P R t:ℕ):=
 ∑i∈range (a-(R-t)-P+1),(m-i-min i t)
theorem j9J(a m C R E d:ℕ):
  slice a m C R E d 0 0= ∑t∈range (R+1),head a m (C+d) R t:=by
 simp only[slice,Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
 refine sum_nbij' (fun b=>R-b) (fun t=>R-t) ?_ ?_ ?_ ?_ ?_
 · intro b _
   rw[mem_range];omega
 · intro t _
   rw[mem_range];omega
 · intro b hb
   rw[mem_range] at hb;omega
 · intro t ht
   rw[mem_range] at ht;omega
 · intro b hb
   rw[mem_range] at hb
   unfold head
   rw[show R-(R-b)=b by omega,←Nat.sub_sub]
   refine sum_congr rfl fun i _=> ?_
   rw[kak (by omega:b≤R)]
theorem kaa(ht:t≤R)(ha:R+P≤a)(hm:2*R≤m):
  head a m P R t+triangle (m+P+R-(a+2*t)-1)=triangle (m-t)+triangle t:=by
 have h:m+P+R-(a+2*t)-1=m-t-(a-(R-t)-P+1):=by omega
 rw[h,head]
 exact kab (by omega) (by omega)
def j9B(a m C R d:ℕ):=
 ∑t∈range (R+1), ∑i∈range (C+R-t),j9K a m (C+d) R (i+1) t
def atu(m C R:ℕ):=
 ∑t∈range (R+1), ∑i∈range (C+R-t),aaL m R t (i+1)
def whole(m R:ℕ):= ∑t∈range (R+1),(triangle (m-t)+triangle t)
def kaz(a m P R:ℕ):= ∑t∈range (R+1),ajE (R-t) (m+P+R-(a+2*t))
theorem kaj(hC:2≤C)(hr:R≤E)(he:E≤C)
  (ha:2*(2*C+R+3*d)≤a)(hm:3*(2*C+R+3*d)≤2*m)
  (h₀:m+d≤a+C):
  total a m C R E d+atu m C R+kaz a m (C+d) R =
   total a m (C-1) (R+2) E d+whole m R:=by
 have h:=j9R hC hr he ha hm
 rw[j9A hr he,j9J] at h
 let O:=fun t=>triangle (m+(C+d)+R-(a+2*t)-1)
 have h₁:j9B a m C R d+(∑t∈range (R+1),O t) =
   atu m C R+kaz a m (C+d) R:=by
  unfold j9B atu kaz O
  rw[←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun t ht=> ?_
  rw[mem_range] at ht
  exact kaq (by omega) (by omega) (by omega)
 have h₂:(∑t∈range (R+1),head a m (C+d) R t)+(∑t∈range (R+1),O t) =
   whole m R:=by
  rw[←sum_add_distrib,whole]
  refine sum_congr rfl fun t ht=> ?_
  rw[mem_range] at ht
  exact kaa (by omega) (by omega) (by omega)
 unfold j9B at h₁
 rw[Nat.add_assoc,←h₁,←Nat.add_assoc,h,Nat.add_assoc,h₂]
end aaa.bgQ
end HingeBase
section HingeGross
namespace aaa.bgQ
open Finset
variable{C R m n k t d P:ℕ}
theorem kac(h:3*(2*C+R)≤2*m)(hc:R≤C)(hk:k+t≤R):
  (∑i∈range (2*k),(aaL m R t (i+1):ℤ)) =
   k*(2*(m:ℤ)+2*R-6*t-3*k):=by
 induction k with
 | zero=>simp
 | succ k ih=>
  have h₁:(aaL m R t (2*k+1):ℤ)=(m:ℤ)+1+R-(3*(k:ℤ)+2+3*t):=by
   unfold aaL;omega
  have h₂:(aaL m R t (2*k+1+1):ℤ)=(m:ℤ)+1+R-(3*(k:ℤ)+3+3*t):=by
   unfold aaL;omega
  rw[show 2*(k+1)=2*k+1+1 by omega,sum_range_succ,sum_range_succ,h₁,h₂,ih (by omega)]
  push_cast
  ring
theorem j92(h:3*(2*C+R)≤2*m)(hc:R≤C)(ht:t≤R)(hk:k+R≤C+t):
  (∑i∈range k,(aaL m R t (2*(R-t)+i+1):ℤ)) =
   k*((m:ℤ)-2*R-k):=by
 induction k with
 | zero=>simp
 | succ k ih=>
  have h₁:(aaL m R t (2*(R-t)+k+1):ℤ)=(m:ℤ)+1-2*R-2*(k+1:ℤ):=by
   unfold aaL;omega
  rw[sum_range_succ,h₁,ih (by omega)]
  push_cast
  ring
def aL6(m C R t:ℤ):ℤ:=
 (R-t)*(2*m-R-3*t)+(C-R+t)*(m-C-R-t)
theorem kad(hm:3*(2*C+R)≤2*m)(hc:R≤C)(ht:t≤R):
  (∑i∈range (C+R-t),(aaL m R t (i+1):ℤ))=aL6 m C R t:=by
 rw[show C+R-t=2*(R-t)+(C+t-R) by omega,sum_range_add,
  kac hm hc (by omega),j92 hm hc ht (by omega)]
 rw[Nat.cast_sub ht,Nat.cast_sub (show R≤C+t by omega),Nat.cast_add,aL6]
 ring
def kay(m C R n:ℤ):ℤ:=
 n*(3*(m^2+m-2*(R+C)*m+2*C^2)
  + 6*(C+R)*(n-1)-(n-1)*(2*n-1))
theorem kat(m C R n:ℕ):
  6*(∑i∈range n,(((m:ℤ)-i)*((m:ℤ)-i+1)+(i:ℤ)*(i+1)-2*aL6 m C R i)) =
   2*kay m C R n:=by
 induction n with
 | zero=>simp[kay]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih]
  push_cast
  unfold kay aL6
  ring
theorem kas(hm:3*(2*C+R)≤2*m)(hc:R≤C):
  6*((whole m R:ℤ)-atu m C R)=kay m C R (R+1):=by
 have he:=kat m C R (R+1)
 have ht:2*((whole m R:ℤ)-atu m C R) =
   ∑i∈range (R+1),(((m:ℤ)-i)*((m:ℤ)-i+1)+(i:ℤ)*(i+1)-2*aL6 m C R i):=by
  unfold whole atu
  simp only[Nat.cast_sum,←sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i hi=> ?_
  rw[mem_range] at hi
  have hl:i≤m:=by omega
  have hall (v:ℕ):2*(triangle v:ℤ)=(v:ℤ)*(v+1):=by
   exact_mod_cast j9S v
  rw[kad hm hc (by omega),Nat.cast_add,mul_sub,mul_add,hall,hall,Nat.cast_sub hl]
 rw[←ht,Nat.cast_add,Nat.cast_one] at he
 omega
def bkF(m P R:ℤ):ℤ:=
 (R+1)*(R+2)*(2*R^2-2*R*m+2*R+3*m^2-6*m*P+3*m+6*P^2)
def kal(m P R n:ℤ):ℤ:=
 bkF m P R-bkF m (P-n) (R-n)
end aaa.bgQ
end HingeGross
end
section
namespace aaa.bgQ
open Finset adI
open scoped Classical
variable{a w k p m d c b i s f e j C R P:ℕ}
/-- Outside the removed triangle the additional cap follows from the weight. -/
theorem redundant(hs:s+b≤2*f+1)(h:asd.ajh i b c s e j):
  asd.ajh i b c s (min e f) j∧j≤ i+f+min e f ∧
  j≤ s+f+min e f∧2*j≤2*s+b+f+min e f:=by
 rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
 have hx:j≤3*f+1:=by omega
 have hy:2*j≤2*s+b+2*f:=by omega
 have hz:2*j≤2*s+b+f+e:=by
  by_cases h:b+e≤f
  · omega
  omega
 refine⟨⟨h₁,?_,h₃,?_,h₅,?_,h₇,?_⟩,?_,?_,?_⟩<;>omega
theorem saturation(hs:s+b≤2*f+1)(i c e:ℕ):
  asd.bhn i b c s e f=asd.aaK i b c s e:=by
 obtain⟨⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩,h₉,h₁₀,h₁₁⟩:=
  redundant hs (asd.auq i b c s e)
 apply le_antisymm
 · refine le_trans (min_le_left _ _) ?_
   unfold asd.aaK asd.limit
   gcongr<;>exact min_le_left _ _
 · simp only[asd.bhn,le_min_iff]
   refine⟨?_,⟨h₉,h₁₀⟩,Nat.le_div_iff_mul_le (by decide:0<2) |>.mpr (by omega)⟩
   generalize asd.aaK i b c s e=y at *
   simp only[asd.aaK,asd.limit,le_min_iff]
   exact⟨⟨h₁,h₂⟩,⟨⟨h₃,h₄⟩,⟨h₅,h₆⟩⟩,
    (Nat.le_div_iff_mul_le (by decide:0<4)).mpr (by omega),
    (Nat.le_div_iff_mul_le (by decide:0<3)).mpr (by omega)⟩
def face(a w k p m d:ℕ):=
 ∑c∈range ((w-3*d)/2+1),if c+d≤p then
  ∑b∈range (w-3*d-2*c+1), ∑i∈range (a+1-(b+c+d)),
   asd.bg6.fee w k p m i b c d else 0
def aav(a w k p m:ℕ):= ∑d∈range (k+1),face a w k p m d
theorem unrestricted(hd:3*d≤w)(h:w<2*(p+1)+d)(a k m:ℕ):
  face a w k p m d=Trim.fvB a w k m d:=by
 let g:=fun b c=> ∑i∈range (a+1-(b+c+d)),asd.fee w k m i b c d
 unfold face Trim.fvB
 rw[Trim.fvE (w-3*d) g]
 refine sum_congr rfl fun c hc=> ?_
 rw[mem_range] at hc
 rw[if_pos (show c+d≤p by omega)]
 refine sum_congr rfl fun b hb=>sum_congr rfl fun i _=> ?_
 rw[mem_range] at hb
 change asd.bg6.fee _ _ _ _ _ _ _ _=asd.fee _ _ _ _ _ _ _
 unfold asd.bg6.fee asd.bg6.auT asd.fee asd.auT
 rw[saturation (by omega:w-(b+2*c+3*d)+b≤2*(p-(c+d))+1)]
theorem j9I(hk:3*k≤w)(a m:ℕ):
  aav a w k (w/2) m=cost a w k m:=by
 rw[aav,Trim.fvX (by omega:k≤w/3)]
 refine sum_congr rfl fun d hd=> ?_
 rw[mem_range] at hd
 exact unrestricted (by omega) (by omega) _ _ _
theorem j9C(hw:w=2*C+R+3*d)(ha:w≤a)(k m:ℕ):
  face a w k (C+d) m d=total a m C R (k-d) d:=by
 rw[face,←sum_filter]
 have hf:(range ((w-3*d)/2+1)).filter (fun c=>c+d≤C+d)=range (C+1):=by
  ext c
  rw[mem_filter,mem_range,mem_range];omega
 rw[hf,total]
 refine sum_nbij' (fun c=>C-c) (fun f=>C-f) ?_ ?_ ?_ ?_ ?_
 · intro c _;rw[mem_range];omega
 · intro f _;rw[mem_range];omega
 · intro c hc;rw[mem_range] at hc;omega
 · intro f hf';rw[mem_range] at hf';omega
 · intro c hc
   rw[mem_range] at hc
   rw[slice,show w-3*d-2*c=R+2*(C-c) by omega,show C-(C-c)=c by omega]
   refine sum_congr rfl fun b hb=> ?_
   rw[mem_range] at hb
   rw[show a+1-(b+c+d)=a-b-c-d+1 by omega]
   refine sum_congr rfl fun i _=> ?_
   rw[j9Y,show C-(C-c)=c by omega]
   unfold asd.bg6.fee asd.bg6.auT
   rw[show w-(b+2*c+3*d)=R+2*(C-c)-b by omega,
    show C+d-(c+d)=C-c by omega,Nat.sub_add_eq]
end aaa.bgQ
end
section
section HingeStack
namespace aaa.bgQ
open Finset adI
variable{a w k p m d n R P:ℕ}
def tail(a m P R:ℕ):= ∑d∈range (R+1),kaz a m P (R-d)
theorem kbk(hw:w=2*P+R)(hk:(3*k≤w∧k+2≤P∧2*R≤P∧R+2≤P))(hr:R≤k)
  (ha:2*w≤a)(hm:3*w≤2*m)(hm':m≤a)(hd:d≤R):
  6*((face a w k P m d:ℤ)-face a w k (P-1) m d+kaz a m P (R-d)) =
   kay m (P-d:ℕ) (R-d:ℕ) ((R-d:ℕ)+1:ℤ):=by
 have h:=kaj (C:=P-d) (R:=R-d) (E:=k-d) (a:=a) (m:=m) (d:=d)
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 rw[Nat.sub_add_cancel (by omega:d≤P)] at h
 have hx:=kas (C:=P-d) (R:=R-d) (m:=m) (by omega) (by omega)
 have hf:=j9C (C:=P-d) (R:=R-d) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
 have hg:=j9C (C:=P-d-1) (R:=R-d+2) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
 rw[Nat.sub_add_cancel (by omega:d≤P)] at hf
 rw[show P-d-1+d=P-1 by omega] at hg
 rw[hf,hg,←hx]
 omega
theorem kbu(hp:R≤P)(hn:n≤R+1)(m:ℕ):
  2*(∑d∈range n,kay m (P-d:ℕ) (R-d:ℕ) ((R-d:ℕ)+1:ℤ)) =
  kal m P R n:=by
 induction n with
 | zero=>simp[kal]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih (by omega),Nat.cast_sub (show n≤P by omega),
   Nat.cast_sub (show n≤R by omega),Nat.cast_succ]
  unfold kal bkF kay
  ring
theorem kbt(hp:R≤P)(m:ℕ):
  2*(∑d∈range (R+1),kay m (P-d:ℕ) (R-d:ℕ) ((R-d:ℕ)+1:ℤ)) =
  bkF m P R:=by
 rw[kbu hp le_rfl,kal,Nat.cast_add,Nat.cast_one]
 unfold bkF
 ring
theorem kbl(hw:w=2*P+R)(hk:(3*k≤w∧k+2≤P∧2*R≤P∧R+2≤P))(hr:R≤k)
  (ha:2*w≤a)(hm:3*w≤2*m)(hm':m≤a):
  12*((aav a w k P m:ℤ)-aav a w k (P-1) m+tail a m P R)=bkF m P R:=by
 let g:=fun d=>(face a w k P m d:ℤ)-face a w k (P-1) m d
 have hs:(∑d∈range (R+1),g d)= ∑d∈range (k+1),g d:=by
  refine sum_subset (range_mono (by omega)) ?_
  intro d hd he
  simp only[mem_range] at hd he
  unfold g
  rw[unrestricted (by omega) (by omega),unrestricted (by omega) (by omega),sub_self]
 have hu:(aav a w k P m:ℤ)-aav a w k (P-1) m= ∑d∈range (R+1),g d:=by
  rw[hs,aav,aav,Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
 rw[hu,tail,Nat.cast_sum,←sum_add_distrib,←kbt (by omega:R≤P) m,show(12:ℤ)=2*6 by rfl,
  mul_assoc,mul_sum (range (R+1)) _ (6:ℤ)]
 exact congrArg ((2:ℤ)*·) (sum_congr rfl fun d hd=>kbk hw hk hr ha hm hm'
  (Nat.le_of_lt_succ (mem_range.mp hd)))
def correction(a w p m:ℕ):=
 ∑i∈range (w/2-p),tail a m (p+1+i) (w-2*(p+1+i))
def gXi(w p m:ℕ):=
 ∑i∈range (w/2-p),bkF m (p+1+i:ℕ) (w-2*(p+1+i):ℕ)
structure Scope(a w k p m:ℕ):Prop where
 size:2*w≤a
 lo:3*w≤2*m
 hi:m≤a
 agE:(3*(k+1)≤w∧k+2≤p∧2*w≤5*p+4)
 cut:2*p≤w
 depth:w≤2*p+k
theorem kbh(h:Scope a w k p m)(hn:n≤w/2-p):
  12*((aav a w k (p+n) m:ℤ)-aav a w k p m+
    ∑i∈range n,(tail a m (p+1+i) (w-2*(p+1+i)):ℤ)) =
   ∑i∈range n,bkF m (p+1+i:ℕ) (w-2*(p+1+i):ℕ):=by
 rcases h with ⟨ha,hm,hm',hk,hp,hr⟩
 induction n with
 | zero=>simp
 | succ n ih=>
  specialize ih (by omega)
  have h:=kbl (P:=p+1+n) (R:=w-2*(p+1+n)) (k:=k)
   (by omega:w=_) (by exact⟨by omega,by omega,by omega,by omega⟩) (by omega) ha hm hm'
  rw[show p+1+n-1=p+n by omega] at h
  rw[sum_range_succ,sum_range_succ,show p+n.succ=p+1+n by omega]
  omega
theorem kbg(h:Scope a w k p m):
  12*(aav a w k p m:ℤ)=12*cost a w k m-gXi w p m+12*correction a w p m:=by
 have he:=kbh h (n:=w/2-p) le_rfl
 rcases h with ⟨ha,hm,hm',hk,hp,hr⟩
 rw[show p+(w/2-p)=w/2 by omega,j9I (by omega)] at he
 unfold gXi correction
 rw[Nat.cast_sum]
 omega
end aaa.bgQ
end HingeStack
section HingeFast
namespace aaa.bgQ
open Finset
variable{a w p n m k P R:ℕ}
def atEnd(w p:ℕ)(g:ℤ→ℤ):ℤ:=
 g ((w:ℤ)-2*p-2)-g ((w:ℤ)-2*(w/2:ℕ)-2)
theorem boundary(f:ℕ→ℕ→ℤ)(g:ℤ→ℤ)(s:ℤ)
  (hf:∀P R:ℕ,w=2*P+R→s*f P R=g R-g ((R:ℤ)-2))(hp:2*p≤w):
  s*(∑i∈range (w/2-p),f (p+1+i) (w-2*(p+1+i)))=atEnd w p g:=by
 have h:∀n≤w/2-p,s*(∑i∈range n,f (p+1+i) (w-2*(p+1+i))) =
   g ((w:ℤ)-2*p-2)-g ((w:ℤ)-2*(p+n:ℕ)-2):=by
  intro n
  induction n with
  | zero=>simp
  | succ n ih=>
   intro hn
   rw[sum_range_succ,mul_add,ih (by omega),hf _ _ (by omega),
    show((w-2*(p+1+n):ℕ):ℤ)=(w:ℤ)-2*(p+n:ℕ)-2 by omega,
    show(w:ℤ)-2*(p+n:ℕ)-2-2=(w:ℤ)-2*(p+(n+1):ℕ)-2 by omega]
   omega
 specialize h (w/2-p) le_rfl
 rw[show p+(w/2-p)=w/2 by omega] at h
 exact h
def kbf(w m r:ℤ):ℤ:=
 (r+2)*(r+4)*(40*m^2*r+60*m^2+10*m*r^2-40*m*r*w+60*m*r-60*m*w+60*m+
  28*r^3-30*r^2*w+97*r^2+20*r*w^2-60*r*w+54*r+30*w^2)
/-- The polynomial at the lower endpoint vanishes at -2. At -1 the
remaining term is quadratic. Both cases use a single final subtraction. -/
def kbo(w p m:ℕ):ℤ:=
 if 2*(p+1)≤w then
  let r:=w-2*(p+1)
  let a:=(r+2)*(r+4)
  let u:=w%2
  let positive:=a*(40*m*m*r+60*m*m+10*m*r*r+60*m*r+60*m+28*r*r*r+
   97*r*r+20*r*w*w+54*r+30*w*w)+u*60*m*w
  let negative:=a*(40*m*r*w+60*m*w+30*r*r*w+60*r*w) +
   u*15*(4*m*m+2*m+2*w*w+6*w+3)
  (positive:ℤ)-negative
 else 0
theorem kbp(hp:2*p≤w)(m:ℕ):
  kbo w p m=atEnd w p (kbf w m):=by
 unfold kbo atEnd
 split
 next hk=>
  dsimp only
  rw[show(w:ℤ)-2*(p:ℤ)-2= ↑(w-2*(p+1)) by omega,
   show(w:ℤ)-2*↑(w/2:ℕ)-2=↑(w%2)-2 by omega]
  unfold kbf
  rcases (show w%2=0∨w%2=1 by omega) with h|h<;>rw[h]<;>push_cast<;>ring
 next hk=>
  rw[show p=w/2 by omega,sub_self]
def fui(w p m:ℕ):=kbo w p m/80
theorem kbn(hp:2*p≤w)(m:ℕ):fui w p m=gXi w p m:=by
 have h:80*gXi w p m=atEnd w p (kbf w m):=by
  exact boundary (fun P R=>bkF m P R) _ _ (by
   intro P R he
   rw[he]
   push_cast
   unfold bkF kbf
   ring) hp
 rw[fui,kbp hp,←h]
 omega
def aAq(w p:ℕ):= ∑i∈range (w/2-p),triangle (w-2*(p+1+i)+1)
def kbq(r:ℤ):=(r+2)*(r+4)*(2*r+3)
def kbr(w p:ℕ):ℤ:=
 if 2*(p+1)≤w then
  let r:=w-2*(p+1)
  (↑((r+2)*(r+4)*(2*r+3)):ℤ) - ↑(3*(w%2))
 else 0
theorem kbs(hp:2*p≤w):kbr w p=atEnd w p kbq:=by
 unfold kbr atEnd
 split
 next hk=>
  dsimp only
  rw[show(w:ℤ)-2*(p:ℤ)-2= ↑(w-2*(p+1)) by omega,
   show(w:ℤ)-2*↑(w/2:ℕ)-2=↑(w%2)-2 by omega]
  unfold kbq
  rcases (show w%2=0∨w%2=1 by omega) with h|h<;>rw[h]<;>push_cast<;>ring
 next hk=>
  rw[show p=w/2 by omega,sub_self]
def rows(w p:ℕ):=(kbr w p/24).toNat
def tri(n:ℕ):=n*(n+1)/2
theorem kby(n:ℕ):tri n=triangle n:=by
 unfold tri
 have:=j9S n
 omega
theorem aG2(hp:2*p≤w):rows w p=aAq w p:=by
 have h:24*(aAq w p:ℤ)=atEnd w p kbq:=by
  rw[aAq,Nat.cast_sum]
  refine boundary (fun _ R=>(triangle (R+1):ℤ)) _ _ ?_ hp
  intro P R _
  have hu:2*(triangle (R+1):ℤ)=((R:ℤ)+1)*(R+1+1):=by
   exact_mod_cast j9S (R+1)
  rw[show(24:ℤ)=12*2 by rfl,mul_assoc,hu]
  unfold kbq
  ring
 rw[rows,kbs hp,←h]
 omega
end aaa.bgQ
end HingeFast
section HingeShift
namespace aaa.bgQ
open Finset
variable{a w p n m k P R v r j b t x z:ℕ}
theorem ah2{f g:ℕ→ℕ→ℕ}(C:ℕ)
  (h:∀d t,d≤R→t≤R-d→f d t≤g d t+C):
  (∑d∈range (R+1),∑t∈range (R-d+1),f d t) ≤
   (∑d∈range (R+1),∑t∈range (R-d+1),g d t)+triangle (R+1)*C:=by
 rw[triangle,sum_mul,←sum_add_distrib]
 refine sum_le_sum fun d hd=> ?_
 rw[mem_range] at hd
 have he:(R+1-d)*C=∑_∈range (R-d+1),C:=by
  rw[sum_const,card_range,smul_eq_mul,show R+1-d=R-d+1 by omega]
 rw[he,←sum_add_distrib]
 exact sum_le_sum fun t ht=>h d t (by omega) (Nat.le_of_lt_succ (mem_range.mp ht))
theorem kbv(hv:m+P+R≤a+v):
  tail a m P R≤triangle (R+1)*triangle (v-1):=by
 have h:tail a m P R≤(∑d∈range (R+1), ∑_t∈range (R-d+1),(0:ℕ)) +
   triangle (R+1)*triangle (v-1):=by
  unfold tail kaz
  refine ah2 _ fun d t _ _=> ?_
  rw[zero_add]
  exact(dTA _ (by omega:m+P+(R-d)-(a+2*t)≤v)).trans (j94 ..)
 simpa only[sum_const_zero,zero_add] using h
theorem kbw(hv:m+P+R≤a+v)(hp:3≤P)(hb:b≤a)(hj:j≤m):
  tail a m P R≤tail (a-b) (m-j) (P-3) R+triangle (R+1)*(v*(j+3-b)):=by
 unfold tail kaz
 refine ah2 _ fun d t _ _=> ?_
 refine(kah _ _ _).trans (Nat.add_le_add_left ?_ _)
 exact Nat.mul_le_mul (by omega) (by omega)
def bm1(a w p m:ℕ):=m+w-(a+p+1)
theorem kbx(hp:3≤p)(hw:2*p≤w)(hb:b≤a)(hj:j≤m):
  correction a w p m≤correction (a-b) (w-6) (p-3) (m-j) +
   aAq w p*(bm1 a w p m*(j+3-b)):=by
 rw[correction,correction,aAq,show(w-6)/2-(p-3)=w/2-p by omega,sum_mul,
  ←sum_add_distrib]
 refine sum_le_sum fun i hi=> ?_
 rw[mem_range] at hi
 rw[show w-6-2*(p-3+1+i)=w-2*(p+1+i) by omega,
  show p-3+1+i=p+1+i-3 by omega]
 exact kbw (by unfold bm1;omega) (by omega) hb hj
theorem kbz(hp:2≤p)(hw:2*(p+1)≤w)(hb:b≤a)(hj:j≤m):
  correction a w p m≤correction (a-b) (w-6) (p-2) (m-j) +
   aAq w p*(bm1 a w p m*(j+3-b)) +
   triangle (w-2*(p+1)+1)*triangle (bm1 a w p m-1):=by
 have h:=kbx (p:=p+1) (by omega) hw hb hj
 rw[show p+1-3=p-2 by omega] at h
 have h₁:correction a w p m=correction a w (p+1) m+tail a m (p+1) (w-2*(p+1)):=by
  unfold correction
  rw[show w/2-p=w/2-(p+1)+1 by omega,sum_range_succ']
  simp only[Nat.add_zero,Nat.add_assoc,Nat.add_comm 1,Nat.add_left_comm 1]
 have h₂:aAq w (p+1)≤aAq w p:=by
  unfold aAq
  rw[show w/2-p=w/2-(p+1)+1 by omega,sum_range_succ']
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine sum_le_sum fun i _=> ?_
  rw[show p+1+(i+1)=p+1+1+i by omega]
 rw[h₁]
 refine Nat.add_le_add (h.trans (Nat.add_le_add_left ?_ _)) (kbv (by unfold bm1;omega))
 exact Nat.mul_le_mul h₂ (Nat.mul_le_mul_right _ (by unfold bm1;omega))
end aaa.bgQ
end HingeShift
section HingePay
namespace aaa.bgQ
open Finset adI
variable{a w p n m k e b r j δ:ℕ}
def kbj(a w p m b r j:ℕ):=
 let v:=bm1 a w p m
 rows w p*(v*(j+3-b)) +
  (if r=2 then tri (w-2*(p+1)+1)*tri (v-1) else 0)
theorem both(hp:3≤p)(hw:2*(p+1)≤w)(hb:b≤a)(hj:j≤m)(hr:r=2∨r=3):
  correction a w p m≤correction (a-b) (w-6) (p-r) (m-j)+kbj a w p m b r j:=by
 simp only[kbj,aG2 (by omega:2*p≤w),kby]
 rcases hr with rfl | rfl
 · rw[if_pos rfl,←Nat.add_assoc]
   exact kbz (by omega) hw hb hj
 · rw[if_neg (by decide:¬ (3:ℕ)=2),Nat.add_zero]
   exact kbx hp (by omega) hb hj
def allowed(a w k p m:ℕ):Bool:=
 decide (2*w≤a∧3*w≤2*m∧m≤a∧(3*(k+1)≤w∧k+2≤p∧2*w≤5*p+4)∧2*p≤w∧w≤2*p+k)
theorem kbe(h:allowed a w k p m=true):Scope a w k p m:=by
 simp only[allowed,decide_eq_true_eq] at h
 obtain⟨ha,hm,hu,hk,hp,hr⟩:=h
 exact⟨ha,hm,hu,hk,hp,hr⟩
def value(a w k p m:ℕ):=12*Trim.agx a w k m-fui w p m
theorem kbi(h:Scope a w k p m):
  12*(aav a w k p m:ℤ) =
  value a w k p m+12*correction a w p m-12*Trim.fuX a w k m:=by
 rw[kbg h,value,kbn h.cut]
 rcases h with ⟨ha,hm,hu,hk,hp,hr⟩
 rw[Trim.a5c ha (by omega) (by omega) (by omega)]
 ring
def penalty(a w k m b j:ℕ):=
 Trim.fuS (w-3*(k+1)) (w-6-3*(k-2+1)) (Trim.arg w m a k)
  (Trim.arg (w-6) (m-j) (a-b) (k-2))
theorem kbm(b j:ℕ)(hw:6≤w)(hk:2≤k)(a m:ℕ):
  Trim.fuX (a-b) (w-6) (k-2) (m-j)≤Trim.fuX a w k m+penalty a w k m b j:=by
 unfold Trim.fuX penalty
 exact Trim.fuT (by omega) (by omega)
def biz(a w k p b r m δ j:ℕ):Bool:=
 allowed a w k p m && allowed (a-b) (w-6) (k-2) (p-r) (m-j) &&
  decide (b≤a∧j≤m∧2≤k∧3≤p∧2*(p+1)≤w∧(r=2∨r=3) ∧
   value a w k p m+12*(penalty a w k m b j+kbj a w p m b r j:ℕ) ≤
   12*(δ:ℤ)+value (a-b) (w-6) (k-2) (p-r) (m-j))
theorem biA(h:biz a w k p b r m δ j=true):
  aav a w k p m≤δ+aav (a-b) (w-6) (k-2) (p-r) (m-j):=by
 simp only[biz,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨h₁,h₂⟩,hb,hj,hk,hp,hw,hr,hg⟩:=h
 have x:=kbi (kbe h₁)
 have y:=kbi (kbe h₂)
 have u:=both hp hw hb hj hr
 have v:=kbm b j (by omega:6≤w) hk a m
 omega
def test(a w k p b r m e δ j:ℕ):=biz a w k p b r (m-e*j) δ j
theorem checked{e:ℕ}(h:test a w k p b r m e δ j=true):
  aav a w k p (m-e*j)≤δ+aav (a-b) (w-6) (k-2) (p-r) (m-(e+1)*j):=by
 rw[Nat.add_mul,one_mul,Nat.sub_add_eq]
 exact biA h
end aaa.bgQ
end HingePay
end
section
section HingeCrest
namespace aaa.bgQ
open Finset
variable{a w p m k P R C d t n:ℕ}
def units(a m P b:ℕ):=
 ∑i∈range (a-b-P+1),(m-(i+b+P))
def arf(a m P R:ℕ):=
 ∑b∈range (R+1),units a m P b
theorem j9L(a m P R:ℕ):
  arf a m P R= ∑t∈range (R+1),units a m P (R-t):=by
 unfold arf
 refine sum_nbij' (fun b=>R-b) (fun t=>R-t) ?_ ?_ ?_ ?_ ?_
 · intro b _;rw[mem_range];omega
 · intro t _;rw[mem_range];omega
 · intro b hb;rw[mem_range] at hb;omega
 · intro t ht;rw[mem_range] at ht;omega
 · intro b hb;rw[mem_range] at hb;rw[show R-(R-b)=b by omega]
theorem j9F(hp:R≤P)(ha:P+2*R≤a)(hm:a+2*R≤m)(ht:t≤R):
  head a m P R t=units a m P (R-t) +
   (a-(R-t)-P+1)*(P+R-2*t)+triangle t:=by
 have hz:2*t≤P+R:=by omega
 have h₁:=j9Q t (a-(R-t)-P+1)
 rw[show t-(a-(R-t)-P+1)=0 by omega,show triangle 0=0 by simp[triangle],Nat.add_zero] at h₁
 rw[←h₁]
 have h₂:(a-(R-t)-P+1)*(P+R-2*t) =
   ∑_i∈range (a-(R-t)-P+1),(P+R-2*t):=by simp
 rw[h₂,head,units,←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi;omega
def aNp(a P R d t:ℤ):=
 2*(a+1-P-R+t)*(P+R-2*t)+t*(t+1)-2*(P-d+R-t)*(a+1-P-t)
theorem j9H(hc:R≤C)(ha:2*(2*C+R+3*d)≤a)
  (hm:a+2*(2*C+R+3*d)≤m)(ht:t≤R):
  2*((head a m (C+d) R t:ℤ)-units a m (C+d) (R-t) -
   (∑i∈range (C+R-t),j9K a m (C+d) R (i+1) t:ℕ)) =
   aNp a (C+d:ℕ) R d t:=by
 have hb:(∑i∈range (C+R-t),j9K a m (C+d) R (i+1) t) =
   (C+R-t)*(a+1-(C+d)-t):=by
  have h:=sum_congr (s₁:=range (C+R-t)) (s₂:=range (C+R-t)) rfl
   (f:=fun i=>j9K a m (C+d) R (i+1) t)
   (g:=fun _=>a+1-(C+d)-t) (by
    intro i hi;rw[mem_range] at hi;unfold j9K;omega)
  rw[h,sum_const,card_range,smul_eq_mul]
 have hu:2*(triangle t:ℤ)=(t:ℤ)*(t+1):=by exact_mod_cast j9S t
 rw[hb,j9F (by omega) (by omega) (by omega) ht,aNp]
 push_cast [Nat.cast_sub (show R≥t by omega),Nat.cast_sub (show t≤C+R by omega),
  Nat.cast_sub (show C+d≤a+1 by omega),Nat.cast_sub (show R-t≤a by omega),
  Nat.cast_sub (show C+d≤a-(R-t) by omega),Nat.cast_sub (show 2*t≤C+d+R by omega),
  Nat.cast_sub (show t≤a+1-(C+d) by omega)]
 linear_combination hu
def d4m(a P R d n:ℤ):=
 n*(-6*P*R-6*P*d+9*P*n-9*P-6*R^2+12*R*n-12*R+6*a*d-3*a*n+3*a-3*d*n+9*d-5*n^2+6*n-1)
def aha(a P R d:ℤ):=
 (R+1)*(3*P*R-6*P*d+R^2-3*R*a-3*R*d-4*R+6*a*d+6*d)
theorem j9N(a P R d n:ℕ):
  3*(∑t∈range n,aNp a P R d t)=d4m a P R d n:=by
 induction n with
 | zero=>simp[d4m]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih,Nat.cast_succ]
  unfold aNp d4m;ring
theorem j9D(hc:2≤C)(hr:R≤k)(he:k≤C)
  (ha:2*(2*C+R+3*d)≤a)(hm:a+2*(2*C+R+3*d)≤m):
  6*((total a m C R k d:ℤ)-total a m (C-1) (R+2) k d-arf a m (C+d) R) =
   aha a (C+d:ℕ) R d:=by
 have h:=j9R hc hr he ha (by omega:3*(2*C+R+3*d)≤2*m)
 rw[j9A hr he,j9J] at h
 have hs:=j9N a (C+d) R d (R+1)
 have hs':d4m a (C+d:ℕ) R d (R+1:ℕ)=aha a (C+d:ℕ) R d:=by
  rw[Nat.cast_add (m:=R),Nat.cast_one];unfold d4m aha;ring
 rw[hs'] at hs
 have ht:2*((∑t∈range (R+1),head a m (C+d) R t:ℕ) -
   (arf a m (C+d) R:ℤ)-(j9B a m C R d:ℤ)) =
   ∑t∈range (R+1),aNp a (C+d:ℕ) R d t:=by
  rw[j9L,j9B]
  simp only[Nat.cast_sum,←sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun t th=> ?_
  rw[mem_range] at th
  simpa only[Nat.cast_sum] using j9H (hr.trans he) ha hm (t:=t) (by omega)
 unfold j9B at ht
 omega
end aaa.bgQ
end HingeCrest
section HingePool
namespace aaa.bgQ
open Finset adI abk.Geometry abk.Geometry.anM abk.agR abk.asb
open scoped Classical
variable{a w k p m d c b i R P:ℕ}{x:Shape}
noncomputable def ayn(a w k p:ℕ):=(adI.entries a w k).filter fun x=>x 2+x 3≤p
theorem inside:x∈ayn a w k p↔x.degree≤a∧ord x≤w∧x 3≤k∧x 2+x 3≤p:=by
 rw[ayn,mem_filter,entry];tauto
theorem bjz(a w k:ℕ):ayn a w k (w/2)=adI.entries a w k:=by
 ext x;rw[inside,entry,ad8];omega
noncomputable def charge(w k p m:ℕ)(x:Shape):=
 asd.bg6.fee w k p m (x 0) (x 1) (x 2) (x 3)
theorem biB(hk:3*k≤w)(a p m:ℕ):
  aav a w k p m= ∑x∈ayn a w k p,charge w k p m x:=by
 let g:=fun b c d=>if c+d≤p then
  ∑i∈range (a+1-(b+c+d)),asd.bg6.fee w k p m i b c d else 0
 have h:adI.rows w k g= ∑x∈ayn a w k p,charge w k p m x:=by
  rw[ayn,sum_filter]
  refine adI.aG2 fun b c d _ _=> ?_
  have he:∀i,vec i b c d 2+vec i b c d 3=c+d:=fun _=>rfl
  simp only[g,he]
  by_cases ht:c+d≤p
  · simp only[ht,ite_true];rfl
  · simp only[ht,ite_false,sum_const_zero]
 rw[←h]
 simp only[adI.rows,loop_eq,←sum_filter]
 have hf:(range (w/3+1)).filter (fun d=>d≤k)=range (k+1):=by
  ext d;rw[mem_filter,mem_range,mem_range];omega
 rw[hf,aav]
 refine sum_congr rfl fun d _=>sum_congr rfl fun c _=> ?_
 simp only[g]
 split<;>simp_all only[ite_true,ite_false,sum_const_zero]
noncomputable def band(a P R:ℕ)(f:Shape→ℕ):=
 ∑d∈range (R+1), ∑b∈range (R-d+1), ∑i∈range (a-b-P+1),
  f (vec i b (P-d) d)
theorem fRy(hw:w=2*P+R)(ha:w≤a)(hr:R≤k)(hk:3*k≤w∧k<P)(f:Shape→ℕ):
  (∑x∈ayn a w k P,f x) =
   (∑x∈ayn a w k (P-1),f x)+band a P R f:=by
 let s:=(adI.entries a w k).filter fun x=>x 2+x 3=P
 have hs:ayn a w k P=ayn a w k (P-1) ∪ s:=by
  ext x
  by_cases hx:x∈adI.entries a w k<;>simp only[s,mem_filter,mem_union,ayn,hx,true_and,false_and,or_self]<;>omega
 have hd:Disjoint (ayn a w k (P-1)) s:=by
  rw[disjoint_left]
  intro x hx hy
  have hx':=(inside.mp hx).2.2.2
  have hy':=(mem_filter.mp hy).2
  omega
 rw[hs,sum_union hd]
 congr 1
 let g:=fun b c d=>if c+d=P then ∑i∈range (a+1-(b+c+d)),f (vec i b c d) else 0
 have h:adI.rows w k g= ∑x∈s,f x:=by
  rw[show s=(adI.entries a w k).filter (fun x=>x 2+x 3=P) from rfl,sum_filter]
  refine adI.aG2 fun b c d _ _=> ?_
  have he:∀i,vec i b c d 2+vec i b c d 3=c+d:=fun _=>rfl
  simp only[g,he]
  split<;>simp_all only[ite_true,ite_false,sum_const_zero]
 rw[←h]
 simp only[adI.rows,loop_eq,←sum_filter]
 have hf:(range (w/3+1)).filter (fun d=>d≤k)=range (k+1):=by
  ext d;rw[mem_filter,mem_range,mem_range];omega
 rw[hf,band]
 let F:=fun d=> ∑c∈range ((w-3*d)/2+1),∑b∈range (w-3*d-2*c+1),g b c d
 have hh:(∑d∈range (R+1),F d)= ∑d∈range (k+1),F d:=by
  refine sum_subset (range_mono (by omega)) ?_
  intro d hd' he
  rw[mem_range] at hd'
  simp only[mem_range] at he
  refine sum_eq_zero fun c hc=>sum_eq_zero fun b _=> ?_
  rw[mem_range] at hc
  exact if_neg (by omega:¬ c+d=P)
 rw[←hh]
 refine sum_congr rfl fun d hd'=> ?_
 rw[mem_range] at hd'
 unfold F
 rw[sum_eq_single_of_mem (P-d) (mem_range.mpr (by omega)) (by
  intro c _ hc
  exact sum_eq_zero fun b _=>if_neg (by omega:¬ c+d=P))]
 rw[show w-3*d-2*(P-d)=R-d by omega]
 refine sum_congr rfl fun b hb=> ?_
 rw[mem_range] at hb
 simp only[g,if_pos (by omega:P-d+d=P),show a+1-(b+(P-d)+d)=a-b-P+1 by omega]
noncomputable def space(a w k p e n:ℕ):= ∑x∈ayn a w k p,(n-e*x.degree)
theorem j9M(hw:w=2*P+R)(ha:w≤a)(hr:R≤k)(hk:3*k≤w∧k<P)(m:ℕ):
  space a w k P 1 m=space a w k (P-1) 1 m +
   ∑d∈range (R+1),arf a m P (R-d):=by
 rw[space,space,fRy hw ha hr hk,band]
 refine congrArg (_+·) (sum_congr rfl fun d hd=>
  sum_congr rfl fun b _=>sum_congr rfl fun i _=> ?_)
 rw[mem_range] at hd
 rw[one_mul,adW]
 change m-(i+b+(P-d)+d)=m-(i+b+P)
 omega
end aaa.bgQ
end HingePool
section HingeBalance
namespace aaa.bgQ
open Finset adI
variable{a w p m k P R C d t n:ℕ}
def primitive(a P R n:ℤ):=
 n*(-n+R+1)*(-n+R+2)*(3*P-3*a-n+R-3)
theorem j9O(hn:n≤R+1)(a P:ℕ):
  ∑d∈range n,aha a P (R-d:ℕ) d=primitive a P R n:=by
 induction n with
 | zero=>simp[primitive]
 | succ n ih=>
  rw[sum_range_succ,ih (by omega),Nat.cast_sub (by omega:n≤R),Nat.cast_succ]
  unfold primitive aha;ring
theorem j9P(R a P:ℕ):
  ∑d∈range (R+1),aha a P (R-d:ℕ) d=0:=by
 rw[j9O le_rfl,Nat.cast_add,Nat.cast_one]
 unfold primitive;ring
theorem j9E(hw:w=2*P+R)(ha:2*w≤a)(hm:a+2*w≤m)(hr:R≤k)(hk:(3*k≤w∧k+2≤P∧2*R≤P∧R+2≤P))
  (hd:d≤R):
  6*((face a w k P m d:ℤ)-face a w k (P-1) m d-arf a m P (R-d)) =
   aha a P (R-d:ℕ) d:=by
 have h:=j9D (C:=P-d) (R:=R-d) (k:=k-d) (d:=d) (a:=a) (m:=m)
  (by omega) (by omega) (by omega) (by omega) (by omega)
 have hf:=j9C (C:=P-d) (R:=R-d) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
 have hg:=j9C (C:=P-d-1) (R:=R-d+2) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
 rw[Nat.sub_add_cancel (by omega:d≤P)] at h hf
 rw[show P-d-1+d=P-1 by omega] at hg
 rw[hf,hg,h]
theorem j9G(hw:w=2*P+R)(ha:2*w≤a)(hm:a+2*w≤m)(hr:R≤k)(hk:(3*k≤w∧k+2≤P∧2*R≤P∧R+2≤P)):
  aav a w k P m=aav a w k (P-1) m + ∑d∈range (R+1),arf a m P (R-d):=by
 let g:=fun d=>(face a w k P m d:ℤ)-face a w k (P-1) m d
 have hs:(∑d∈range (R+1),g d)= ∑d∈range (k+1),g d:=by
  refine sum_subset (range_mono (by omega)) ?_
  intro d hd he
  simp only[mem_range] at hd he
  unfold g
  rw[unrestricted (by omega) (by omega),unrestricted (by omega) (by omega),sub_self]
 have hu:(aav a w k P m:ℤ)-aav a w k (P-1) m= ∑d∈range (R+1),g d:=by
  rw[hs,aav,aav,Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
 have hv:6*((aav a w k P m:ℤ)-aav a w k (P-1) m -
   (∑d∈range (R+1),arf a m P (R-d):ℕ))=0:=by
  rw[hu,Nat.cast_sum,←sum_sub_distrib,mul_sum,←j9P R a P]
  exact sum_congr rfl fun d hd=>j9E hw ha hm hr hk (Nat.le_of_lt_succ (mem_range.mp hd))
 omega
theorem balanced(ha:2*w≤a)(hm:a+2*w≤m)(hk:(3*k≤w∧k+2≤p∧2*w≤5*p+4))
  (hp:2*p≤w)(hr:w≤2*p+k)(h:cost a w k m≤aFJ a w k 1 m):
  aav a w k p m≤ space a w k p 1 m:=by
 have aux:∀n,p≤n→2*n≤w →
   (aav a w k n m≤space a w k n 1 m↔aav a w k p m≤space a w k p 1 m):=by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base=>exact fun _=>Iff.rfl
  | succ n hn ih=>
   intro he
   have hw:w=2*(n+1)+(w-2*(n+1)):=by omega
   have h₁:=j9G (k:=k) hw ha hm (by omega) (by exact⟨by omega,by omega,by omega,by omega⟩)
   have h₂:=j9M (a:=a) (k:=k) hw (by omega) (by omega) (by omega) m
   rw[h₁,h₂,Nat.add_le_add_iff_right,Nat.add_sub_cancel]
   exact ih (by omega)
 apply(aux (w/2) (by omega) (by omega)).mp
 rw[j9I (by omega),space,bjz]
 exact h
end aaa.bgQ
end HingeBalance
end
