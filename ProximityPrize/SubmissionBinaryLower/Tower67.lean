import ProximityPrize.SubmissionBinaryLower.Triangular67
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

def Flat (a:F[X]):Prop:=∃p:F[X],a=p^128
def Layer (P:F[X]→Prop) (u b:F[X]):Prop:=∃p q:F[X],P p ∧ P q ∧ b=p+q*u

structure Closed (P:F[X]→Prop):Prop where
 zero:P 0
 add:∀{a b},P a→P b→P (a+b)
 sc:∀{a b},P a→Flat b→P (a*b)

theorem flatClosed:Closed (Flat (F:=F)):=by
 constructor
 ·exact ⟨0,by simp⟩
 ·rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  exact ⟨a+b,(add_pow_char_pow a b 2 7).symm⟩
 rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
 exact ⟨a*b,(mul_pow _ _ _).symm⟩

namespace Closed
variable {P:F[X]→Prop} (h:Closed P) {x u:F[X]}
include h
theorem lift (hx:P x) (u:F[X]):Layer P u x:=⟨x,0,hx,h.zero,by ring⟩
theorem times (hx:P x) (u:F[X]):Layer P u (x*u):=⟨0,x,h.zero,hx,by ring⟩
theorem layer (u:F[X]):Closed (Layer P u):=by
 constructor
 ·exact h.lift h.zero u
 ·rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
  exact ⟨a+c,b+d,h.add ha hc,h.add hb hd,by ring⟩
 rintro _ t ⟨a,b,ha,hb,rfl⟩ ht
 exact ⟨a*t,b*t,h.sc ha ht,h.sc hb ht,by ring⟩
theorem scale [PerfectRing F 2] (hx:P x) (a:F):P (C a*x):=by
 rw[mul_comm]
 apply h.sc hx
 let b:=((frobeniusEquiv F 2).symm^[7]) a
 have hba:b^128=a:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 a 7
 exact ⟨C b,by rw[←map_pow,hba]⟩
end Closed

def Spaced (P:F[X]→Prop) (d:ℕ):Prop:=∀{p},P p → d∣p.natDegree
theorem flatSpaced:Spaced (Flat (F:=F)) 128:=by
 rintro _ ⟨p,rfl⟩
 rw[natDegree_pow]
 exact dvd_mul_right _ _
theorem Spaced.down {P:F[X]→Prop} {d:ℕ} (hd:0<d)
 (h:Spaced P (2*d)) (u:F[X]) (du:u.natDegree=d):Spaced (Layer P u) d:=by
 rintro _ ⟨a,b,ha,hb,rfl⟩
 obtain ⟨x,hx⟩:=h ha
 obtain ⟨y,hy⟩:=h hb
 by_cases z:b=0
 ·rw[z,zero_mul,add_zero,hx]
  exact ⟨2*x,by ring⟩
 have nu:u≠0:=by intro eq;rw[eq,natDegree_zero] at du;omega
 have db:(b*u).natDegree=d*(2*y+1):=by rw[natDegree_mul z nu,du,hy];ring
 have da:a.natDegree=d*(2*x):=by rw[hx];ring
 have ne:a.natDegree≠(b*u).natDegree:=by
  rw[da,db]
  exact fun e=>by have:=Nat.eq_of_mul_eq_mul_left hd e;omega
 rcases lt_or_gt_of_ne ne with lt|gt
 ·rw[natDegree_add_eq_right_of_natDegree_lt lt,db];exact dvd_mul_right _ _
 rw[natDegree_add_eq_left_of_natDegree_lt gt,da];exact dvd_mul_right _ _

variable {l y:F[X]} (s:Basis l y)
abbrev L1 (l:F[X]):F[X]→Prop:=Layer Flat l
abbrev L2 {l y:F[X]} (s:Basis l y):F[X]→Prop:=Layer (L1 l) s.u
abbrev L3 {l y:F[X]} (s:Basis l y):F[X]→Prop:=Layer (L2 s) s.v
theorem close1 (l:F[X]):Closed (L1 l):=flatClosed.layer l
theorem close2:Closed (L2 s):=(close1 l).layer s.u
theorem close3:Closed (L3 s):=(close2 s).layer s.v
theorem spaced2:Spaced (L2 s) 32:=
 Spaced.down (d:=32) (by decide) (Spaced.down (d:=64) (by decide) flatSpaced l s.dl) s.u s.du
theorem spaced3:Spaced (L3 s) 16:=Spaced.down (d:=16) (by decide) (spaced2 s) s.v s.dv

variable [PerfectRing F 2]
theorem firstSquare {a:F[X]} (ha:L1 l a):L2 s (a*l^2):=by
 obtain ⟨c,d,hc,hd,rfl⟩:=ha
 have T:L1 l (c+d*l):=⟨_,_,hc,hd,rfl⟩
 have hh:=close1 l
 have h2:=close2 s
 have L:L2 s ((c+d*l)*l):=by
  have m:=hh.add (flatClosed.times hc l)
    (hh.add (hh.scale (flatClosed.times hd l) s.a)
      (flatClosed.lift (flatClosed.sc hd (show Flat (s.q^128) from ⟨_,rfl⟩)) l))
  convert h2.add (hh.lift m s.u) (hh.times (flatClosed.lift hd l) s.u) using 1
  linear_combination d*s.low
 rw[s.low,mul_add,mul_add,mul_left_comm (c+d*l) (C s.a)]
 exact h2.add (h2.add (hh.times T s.u) (h2.scale L s.a))
  (hh.lift (hh.sc T (show Flat (s.q^128) from ⟨_,rfl⟩)) s.u)

theorem firstL {a:F[X]} (ha:L1 l a):L2 s (a*l):=by
 obtain ⟨c,d,hc,hd,rfl⟩:=ha
 rw[add_mul,mul_assoc,←sq]
 exact (close2 s).add ((close1 l).lift (flatClosed.times hc l) s.u)
   (firstSquare s (flatClosed.lift hd l))

theorem secondU {a:F[X]} (ha:L2 s a):L3 s (a*s.u):=by
 obtain ⟨c,d,hc,hd,rfl⟩:=ha
 have h1:=close1 l
 have h2:=close2 s
 have h3:=close3 s
 rw[add_mul,mul_assoc,←sq,s.mid,mul_add,mul_add,mul_left_comm d (C s.b),mul_left_comm d (C s.c)]
 exact h3.add (h2.lift (h1.times hc s.u) s.v)
  (h3.add (h3.add (h2.times (h1.lift hd s.u) s.v)
   (h2.lift (h2.scale (firstL s hd) s.b) s.v))
    (h2.lift (h2.scale (h1.times hd s.u) s.c) s.v))

theorem secondL {a:F[X]} (ha:L2 s a):L3 s (a*l):=by
 obtain ⟨c,d,hc,hd,rfl⟩:=ha
 rw[add_mul,mul_right_comm d s.u l]
 exact (close3 s).add ((close2 s).lift (firstL s hc) s.v) (secondU s (firstL s hd))

def cube (a b c d x w:F[X]):F[X]:=a*x^3+b*x^2*w+c*x*w^2+d*w^3
theorem cubeLayer {a b c d:F[X]} (ha:Flat a) (hb:Flat b) (hc:Flat c) (hd:Flat d):
 L2 s (cube a b c d l 1):=by
 have m:L1 l (b+a*l):=⟨_,_,hb,ha,rfl⟩
 have n:L1 l (d+c*l):=⟨_,_,hd,hc,rfl⟩
 convert (close2 s).add (firstSquare s m) ((close1 l).lift n s.u) using 1
 unfold cube
 ring

theorem shiftLayer {n t:F[X]} (hn:L2 s n) (ht:L2 s t):
 ∃b:F[X],L3 s b ∧ y*n+t=s.z*n+b:=by
 have h:=close3 s
 refine ⟨_,h.add (h.add (h.add (h.scale (secondL s hn) s.d)
  (h.scale (secondU s hn) s.e)) (h.scale ((close2 s).times hn s.v) s.g))
  ((close2 s).lift ht s.v),?_⟩
 linear_combination n*s.top

theorem jump {n t p e:F[X]} (hn:L2 s n) (ht:L2 s t)
 (nn:n≠0) (en:e≠0) (eq:p*n=e*(y*n+t)):
 ∃i:ℕ, p.natDegree=e.natDegree+8*i ∧ 0 < i:=by
 obtain ⟨b,hb,ee⟩:=shiftLayer s hn ht
 have zn:s.z≠0:=by intro q;have:=s.dz;rw[q,natDegree_zero] at this;omega
 have dz:(s.z*n).natDegree=8+n.natDegree:=by rw[natDegree_mul zn nn,s.dz]
 have dn:32∣n.natDegree:=spaced2 s hn
 have db:16∣b.natDegree:=spaced3 s hb
 have ne:(s.z*n).natDegree≠b.natDegree:=by omega
 have step:8∣(s.z*n+b).natDegree ∧ 8+n.natDegree≤(s.z*n+b).natDegree:=by
  rcases lt_or_gt_of_ne ne with lt|gt
  ·rw[natDegree_add_eq_right_of_natDegree_lt lt];omega
  rw[natDegree_add_eq_left_of_natDegree_lt gt];omega
 have live:s.z*n+b≠0:=by intro q;rw[q,natDegree_zero] at step;omega
 rw[ee] at eq
 have pn:p≠0:=left_ne_zero_of_mul (eq.symm ▸ mul_ne_zero en live)
 have h:=congrArg Polynomial.natDegree eq
 rw[natDegree_mul pn nn,natDegree_mul en live] at h
 exact ⟨(p.natDegree-e.natDegree)/8,by omega,by omega⟩
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
