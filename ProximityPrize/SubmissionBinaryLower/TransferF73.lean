import ProximityPrize.SubmissionBinaryLower.ZGlobal60
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
private lemma cKD {p:F[X]} {n:ℕ} (d:p.natDegree=n) (h:0<n):p≠0:=by
 intro z;rw[z,natDegree_zero] at d;omega
noncomputable def aPy (L T a b c d:F[X]):F[X]:=a+b*T+c*L+d*(L*T)
def al7 (L T x:F[X]):Prop:=
 ∃ a b c d:F[X],Mg a/\Mg b/\Mg c/\Mg d/\x=aPy L T a b c d
private lemma cvF {x y:F[X]}
    (a:x≠0->y≠0->x.natDegree≠y.natDegree):
    (x+y=0->x=0/\y=0) /\
    (x+y≠0->(x≠0/\(x+y).natDegree=x.natDegree) \/
       (y≠0/\(x+y).natDegree=y.natDegree)):=by
  by_cases b:x=0
  ·simp[b]
  by_cases c:y=0
  ·simp[c]
  rcases lt_or_gt_of_ne (a b c) with q|q
  · have t:=(natDegree_add_eq_right_of_natDegree_lt q)
    exact⟨fun h=>by rw[h,natDegree_zero] at t;omega,fun _=>.inr ⟨c,t⟩⟩
  · have t:=(natDegree_add_eq_left_of_natDegree_lt q)
    exact⟨fun h=>by rw[h,natDegree_zero] at t;omega,fun _=>.inl ⟨b,t⟩⟩
private lemma dH3 {a b c d:F[X]}
    (h:a≠0->b≠0->a.natDegree≠b.natDegree)
    (j:a≠0->c≠0->a.natDegree≠c.natDegree)
    (k:a≠0->d≠0->a.natDegree≠d.natDegree)
    (l:b≠0->c≠0->b.natDegree≠c.natDegree)
    (bd:b≠0->d≠0->b.natDegree≠d.natDegree)
    (m:c≠0->d≠0->c.natDegree≠d.natDegree):
    (a+b+c+d=0->a=0/\b=0/\c=0/\d=0) /\
    (a+b+c+d≠0 ->
      (a≠0/\(a+b+c+d).natDegree=a.natDegree)\/(b≠0/\(a+b+c+d).natDegree=b.natDegree) \/
      (c≠0/\(a+b+c+d).natDegree=c.natDegree)\/(d≠0/\(a+b+c+d).natDegree=d.natDegree)):=by
  have x:=cvF h
  have y:=cvF m
  have e:a+b≠0->c+d≠0->(a+b).natDegree≠(c+d).natDegree:=by
    intro u v
    rcases x.2 u with ⟨w,f⟩|⟨w,f⟩<;>rcases y.2 v with ⟨z,g⟩|⟨z,g⟩<;>
      rw[f,g]
    ·exact j w z
    ·exact k w z
    ·exact l w z
    ·exact bd w z
  have z:=cvF e
  rw[add_assoc (a+b) c d]
  constructor
  · intro t
    have u:=x.1 (z.1 t).1
    exact⟨u.1,u.2,y.1 (z.1 t).2⟩
  intro t
  rcases z.2 t with ⟨w,f⟩|⟨w,f⟩
  · rw[f]
    rcases x.2 w with u|u
    ·exact Or.inl u
    ·exact Or.inr (Or.inl u)
  rw[f]
  exact Or.inr (Or.inr (y.2 w))
lemma al7.b4p {L T j:F[X]} (a:al7 L T j)
  (l:L.natDegree=128) (dt:T.natDegree=64) (m:j≠0):j.natDegree%64=0:=by
 obtain⟨p,q,r,s,⟨p₀,hp⟩,⟨q₀,hq⟩,⟨r₀,hr⟩,⟨s₀,hs⟩,hz⟩:=a
 have n:p.natDegree=256*p₀.natDegree:=by rw[hp,natDegree_pow]
 have e:q*T≠0->(q*T).natDegree=256*q₀.natDegree+64:=by
  intro h;rw[natDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),hq,natDegree_pow,dt]
 have f:r*L≠0->(r*L).natDegree=256*r₀.natDegree+128:=by
  intro h;rw[natDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),hr,natDegree_pow,l]
 have g:s*(L*T)≠0->(s*(L*T)).natDegree=256*s₀.natDegree+192:=by
  intro h;rw[natDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),hs,natDegree_pow,
   natDegree_mul (cKD l (by decide)) (cKD dt (by decide)),l,dt]
 rw[hz] at m ⊢
 unfold aPy at m ⊢
 have k:=dH3 (a:=p) (b:=q*T) (c:=r*L) (d:=s*(L*T))
  (fun _ y=>by have:=e y;omega) (fun _ y=>by have:=f y;omega) (fun _ y=>by have:=g y;omega)
  (fun x y=>by have:=e x;have:=f y;omega) (fun x y=>by have:=e x;have:=g y;omega)
  (fun x y=>by have:=f x;have:=g y;omega)
 rcases k.2 m with ⟨_,h⟩|⟨x,h⟩|⟨x,h⟩|⟨x,h⟩
 ·omega
 ·have:=e x;omega
 ·have:=f x;omega
 ·have:=g x;omega
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
private lemma eDz:Mg (0:F[X]):=⟨0,by simp⟩
private lemma bSw (a:F[X]):Mg (a^256):=⟨a,rfl⟩
private lemma bRT {a b:F[X]} (u:Mg a) (v:Mg b):Mg (a+b):=u2Q u v
private lemma bR1 {a b:F[X]} (u:Mg a) (v:Mg b):Mg (a*b):=ajX u v
variable {L T N j k m n x y t:F[X]}
lemma al7.add (u:al7 L T x) (v:al7 L T y):al7 L T (x+y):=by
 obtain⟨a,b,c,d,pa,pb,pc,pd,rfl⟩:=u
 obtain⟨A,B,C,D,pA,pB,pC,pD,rfl⟩:=v
 exact⟨_,_,_,_,bRT pa pA,bRT pb pB,bRT pc pC,bRT pd pD,by unfold aPy;ring⟩
lemma al7.scale (u:al7 L T x) (v:Mg t):al7 L T (x*t):=by
 obtain⟨a,b,c,d,pa,pb,pc,pd,rfl⟩:=u
 exact⟨_,_,_,_,bR1 pa v,bR1 pb v,bR1 pc v,bR1 pd v,by unfold aPy;ring⟩
lemma al7.constant (L T:F[X]) (u:Mg x):al7 L T x:=
 ⟨_,_,_,_,u,eDz,eDz,eDz,by simp[aPy]⟩
private lemma jWP {a b c d:F[X]} (g:L.natDegree=128) (dt:T.natDegree=64)
  (r:Mg a) (s:Mg b) (t:Mg c) (u:Mg d) (q:aPy L T a b c d=0):
  a=0/\b=0/\c=0/\d=0:=by
 obtain⟨a,rfl⟩:=r
 obtain⟨b,rfl⟩:=s
 obtain⟨c,rfl⟩:=t
 obtain⟨d,rfl⟩:=u
 have k:L≠0:=by intro z;rw[z,natDegree_zero] at g;omega
 have l:T≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 let P:Fin 4->F[X]:=![1,T,L,L*T]
 let U:Fin 4->F[X]:=![a,b,c,d]
 have v (i:Fin 4):P i≠0:=by fin_cases i<;>simp[P,k,l]
 have e:Function.Injective (fun i=>(P i).natDegree%256):=by
  have f (i:Fin 4):(P i).natDegree=64*i.val:=by
   fin_cases i<;>simp[P,natDegree_mul k l,g,dt]
  intro i j h
  change (P i).natDegree%256=(P j).natDegree%256 at h
  rw[f,f] at h
  exact Fin.ext (by omega)
 have z:=ML.fyk U P v e (by simpa [P,U,Fin.sum_univ_succ,aPy,add_assoc] using q)
 have m:a=0:=z 0
 have n:b=0:=z 1
 have o:c=0:=z 2
 have p:d=0:=z 3
 simp[m,n,o,p]
lemma az8 (a b c d:F[X]) (n:L.natDegree=128) (dt:T.natDegree=64)
  (f:Mg j) (m:Mg k) (o:L^2=T+j*L+k):
  let q:=a^256+b^256*L+c^256*L^2+d^256*L^3
  al7 L T q/\(q=0->a=0/\b=0/\c=0/\d=0):=by
 intro q
 have h:=bRT (bSw a) (bR1 (bRT (bSw c) (bR1 (bSw d) f)) m)
 have e:=bRT (bSw c) (bR1 (bSw d) f)
 have l:=bRT (bRT (bSw b) (bR1 e f)) (bR1 (bSw d) m)
 have g:q=aPy L T (a^256+(c^256+d^256*j)*k) (c^256+d^256*j)
   (b^256+(c^256+d^256*j)*j+d^256*k) (d^256):=by
  unfold q aPy
  linear_combination (c^256+d^256*(L+j))*o
 refine⟨⟨_,_,_,_,h,e,l,bSw d,g⟩,?_⟩
 intro p
 obtain⟨ha,hc,hb,hd⟩:=jWP n dt h e l (bSw d) (g.symm.trans p)
 rw[hc] at ha hb
 simp only[hd,zero_mul,add_zero] at ha hb
 simp only[hd,zero_mul,add_zero] at hc
 exact⟨eq_zero_of_pow_eq_zero ha,eq_zero_of_pow_eq_zero hb,eq_zero_of_pow_eq_zero hc,eq_zero_of_pow_eq_zero hd⟩
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
private lemma eyo {x y:F[X]} (h:x≠0->y≠0->x.natDegree≠y.natDegree):
  x.natDegree<=(x+y).natDegree/\y.natDegree<=(x+y).natDegree:=by
 by_cases b:x=0
 ·simp[b]
 by_cases c:y=0
 ·simp[c]
 rcases lt_or_gt_of_ne (h b c) with a|a
 ·rw[natDegree_add_eq_right_of_natDegree_lt a];omega
 rw[natDegree_add_eq_left_of_natDegree_lt a];omega
private lemma iNS {a b c d:F[X]}
  (f:a≠0->b≠0->a.natDegree≠b.natDegree)
  (k:a≠0->c≠0->a.natDegree≠c.natDegree)
  (l:a≠0->d≠0->a.natDegree≠d.natDegree)
  (m:b≠0->c≠0->b.natDegree≠c.natDegree)
  (bd:b≠0->d≠0->b.natDegree≠d.natDegree)
  (g:c≠0->d≠0->c.natDegree≠d.natDegree):
  a.natDegree<=(a+b+c+d).natDegree/\b.natDegree<=(a+b+c+d).natDegree /\
  c.natDegree<=(a+b+c+d).natDegree/\d.natDegree<=(a+b+c+d).natDegree:=by
 have x:=cvF f
 have y:=cvF g
 have e:a+b≠0->c+d≠0->(a+b).natDegree≠(c+d).natDegree:=by
  intro u v
  rcases x.2 u with ⟨w,h⟩|⟨w,h⟩<;>rcases y.2 v with ⟨z,j⟩|⟨z,j⟩<;>
   rw[h,j]
  ·exact k w z
  ·exact l w z
  ·exact m w z
  ·exact bd w z
 rw[add_assoc (a+b) c d]
 have u:=eyo f
 have v:=eyo g
 have w:=eyo e
 omega
lemma fJs {p q r s L T:F[X]} (n:Mg p) (o:Mg q) (t:Mg r) (u:Mg s)
    (e:L.natDegree=128) (dt:T.natDegree=64):
    let M:=aPy L T p q r s
    p.natDegree<=M.natDegree/\(q≠0->q.natDegree+64<=M.natDegree) /\
    (r≠0->r.natDegree+128<=M.natDegree)/\(s≠0->s.natDegree+192<=M.natDegree):=by
  obtain⟨p₀,hp⟩:=n
  obtain⟨q₀,hq⟩:=o
  obtain⟨r₀,hr⟩:=t
  obtain⟨s₀,hs⟩:=u
  have v:p.natDegree=256*p₀.natDegree:=by rw[hp,natDegree_pow]
  have f:q*T≠0->(q*T).natDegree=256*q₀.natDegree+64:=by
    intro h;rw[natDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),hq,natDegree_pow,dt]
  have g:r*L≠0->(r*L).natDegree=256*r₀.natDegree+128:=by
    intro h;rw[natDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),hr,natDegree_pow,e]
  have j:s*(L*T)≠0->(s*(L*T)).natDegree=256*s₀.natDegree+192:=by
    intro h;rw[natDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),hs,natDegree_pow,
      natDegree_mul (cKD e (by decide)) (cKD dt (by decide)),e,dt]
  have k:=iNS (a:=p) (b:=q*T) (c:=r*L) (d:=s*(L*T))
    (fun _ y=>by have:=f y;omega) (fun _ y=>by have:=g y;omega) (fun _ y=>by have:=j y;omega)
    (fun x y=>by have:=f x;have:=g y;omega) (fun x y=>by have:=f x;have:=j y;omega)
    (fun x y=>by have:=g x;have:=j y;omega)
  have l:=cKD e (by decide)
  have m:=cKD dt (by decide)
  refine⟨k.1,fun h=>?_,fun h=>?_,fun h=>?_⟩
  ·have p:=k.2.1;rw[natDegree_mul h m,dt] at p;exact p
  ·have p:=k.2.2.1;rw[natDegree_mul h l,e] at p;exact p
  · have p:=k.2.2.2;rw[natDegree_mul h (mul_ne_zero l m),natDegree_mul l m,dt,e] at p
    exact p
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
structure Param120 (L T N j k m n:F[X]):Prop where
 dl:L.natDegree=128
 dt:T.natDegree=64
 dn:N.natDegree<=32
 dj:j.natDegree=0
 dm:m.natDegree=0
 dq:n.natDegree=0
 pj:Mg j
 pk:Mg k
 pm:Mg m
 pn:Mg n
 ll:L^2=T+j*L+k
 tt:T^2=N+m*T+n*L
structure afb (a:F[X]):Prop where
 p:Mg a
 d:a.natDegree=0
variable {L T N j k m n a b d g M x y z t:F[X]}
private lemma bIX {u v:F[X]} {r:ℕ} (du:u.natDegree<=r) (a:v.natDegree<=r):
 (u+v).natDegree<=r:=(natDegree_add_le _ _).trans (max_le du a)
private lemma c0Q {u v:F[X]} {r:ℕ} (du:u.natDegree<=r) (a:v.natDegree<=r):
 (u-v).natDegree<=r:=(natDegree_sub_le _ _).trans (max_le du a)
private lemma aFh {u v:F[X]} {r s:ℕ} (du:u.natDegree<=r) (a:v.natDegree<=s):
 (u*v).natDegree<=r+s:=natDegree_mul_le.trans (Nat.add_le_add du a)
def bdn (M p:F[X]):=p≠0->p.natDegree+64<=M.natDegree
private lemma fOh {u v:F[X]} (du:bdn M u) (a:bdn M v):
  bdn M (u+v):=by
 by_cases p:u=0
 ·simpa [p] using a
 by_cases q:v=0
 ·simpa [q] using du
 intro _
 have:=du p
 have:=a q
 have:=natDegree_add_le u v
 omega
private lemma epw {u v:F[X]} {r:ℕ} (du:u≠0->u.natDegree+r<=M.natDegree)
  (a:v.natDegree<=r-64) (b:64<=r):bdn M (u*v):=by
 intro p
 have:=du (left_ne_zero_of_mul p)
 have:(u*v).natDegree<=u.natDegree+v.natDegree:=natDegree_mul_le
 omega
private lemma dGR {u v:F[X]} {r:ℕ} (du:u≠0->u.natDegree+r<=M.natDegree)
  (a:v.natDegree<=r):(u*v).natDegree<=M.natDegree:=by
 by_cases h:u=0
 ·simp[h]
 exact natDegree_mul_le.trans ((Nat.add_le_add le_rfl a).trans (du h))
private lemma cQP (w:Param120 L T N j k m n) (A:afb a) (B:afb b)
    (u:Mg x) (s:Mg y) (r:Mg z) (o:Mg t):
    let f:=z*k*a+t*n*k*b
    let g:=(z+t*m+t*k)*a+(x+y*m+t*n)*b
    let h:=(x+z*j+t*n)*a+(y*n+t*n*j)*b
    let e:=(y+t*j)*a+(z+t*m)*b
    let c:=aPy L T x y z t
    let l:=aPy L T f g h e
    let p:=t*a+(y+t*L)*b
    Mg f /\ Mg g /\ Mg h /\ Mg e /\ bdn c p/\c*(a*L+b*T)=l+p*N:=by
  intro f g h e c l p
  have q:=fJs u s r o w.dl w.dt
  refine⟨(u2Q (ajX (ajX r w.pk) A.p) (ajX (ajX (ajX o w.pn) w.pk) B.p)),
    (u2Q (ajX (u2Q (u2Q r (ajX o w.pm)) (ajX o w.pk)) A.p) (ajX (u2Q (u2Q u (ajX s w.pm)) (ajX o w.pn)) B.p)),
    (u2Q (ajX (u2Q (u2Q u (ajX r w.pj)) (ajX o w.pn)) A.p) (ajX (u2Q (ajX s w.pn) (ajX (ajX o w.pn) w.pj)) B.p)),
    (u2Q (ajX (u2Q s (ajX o w.pj)) A.p) (ajX (u2Q r (ajX o w.pm)) B.p)),?_,?_⟩
  · unfold p
    rw[add_mul,mul_assoc t L]
    exact fOh (epw q.2.2.2 (by rw[A.d];decide) (by decide))
      (fOh (epw q.2.1 B.d.le (by decide))
        (epw q.2.2.2 (aFh w.dl.le B.d.le) (by decide)))
  unfold c l f g h e p aPy
  linear_combination (a*(z+t*T)+b*t*n)*w.ll+(a*t+b*(y+t*L))*w.tt
lemma cTN (w:Param120 L T N j k m n) (A:afb a) (B:afb b)
  (c:al7 L T M):
  ∃ u p,al7 L T u/\bdn M p/\M*(a*L+b*T)=u+p*N:=by
 obtain⟨x,y,z,t,px,py,pz,pt,rfl⟩:=c
 obtain⟨px',py',pz',pt',q,r⟩:=cQP w A B px py pz pt
 exact⟨_,_,⟨_,_,_,_,px',py',pz',pt',rfl⟩,q,r⟩
lemma bAP {x y:F[X]} (a:al7 L T x) (b:al7 L T y):al7 L T (x-y):=by
 have h:y+y=0:=CharTwo.add_self_eq_zero y
 rw[show x-y=x+y by rw[sub_eq_iff_eq_add,add_assoc,h,add_zero]]
 exact a.add b
lemma iXC (w:Param120 L T N j k m n) (A:afb a) (B:afb b) (D:afb d) (G:afb g)
    (pm:al7 L T M):
    ∃ u p v q o r,al7 L T u/\al7 L T v/\al7 L T o/\bdn M p/\bdn M q /\
    al7 L T r/\r.natDegree<=M.natDegree/\(M=0->r=0)/\M*(a*L+b*T)=u+p*N/\M*(d*L+g*T)=v+q*N /\
    u*(d*L+g*T)-q*N*(a*L+b*T)=o+r*N:=by
  by_cases V:M=0
  · subst M
    have h:al7 L T 0:=al7.constant L T ⟨0,by simp⟩
    exact⟨0,0,0,0,0,0,h,h,h,fun p=>False.elim (p rfl),fun p=>False.elim (p rfl),h,le_rfl,fun _=>rfl,by simp⟩
  obtain⟨x,y,z,t,px,py,pz,pt,rfl⟩:=pm
  obtain⟨px',py',pz',pt',pq,eq⟩:=cQP w A B px py pz pt
  obtain⟨x2,y2,z2,t2,q2,e2⟩:=cQP w D G px py pz pt
  obtain⟨x3,y3,z3,t3,q3,e3⟩:=cQP w D G px' py' pz' pt'
  let r:=x*(b*g)+y*(a*d+b*g*m-T*b*g)+z*(L*b*g+a*g+b*d)+t*(a*d*j+a*g*m+b*d*m+b*g*n+L*b*g*m-L*T*b*g-L*a*d-T*a*g-T*b*d)
  refine⟨_,_,_,_,_,r,⟨_,_,_,_,px',py',pz',pt',rfl⟩,⟨_,_,_,_,x2,y2,z2,t2,rfl⟩,
    ⟨_,_,_,_,x3,y3,z3,t3,rfl⟩,pq,q2,?_,?_,fun t=>False.elim (V t),eq,e2,?_⟩
  · have e:Mg (0:F[X]):=⟨0,by simp⟩
    have s (v:F[X]) (p:Mg v):al7 L T v:=al7.constant L T p
    have P (v:F[X]) (p:Mg v):al7 L T (T*v):=⟨_,_,_,_,e,p,e,e,by simp[aPy,mul_comm]⟩
    have J (v:F[X]) (p:Mg v):al7 L T (L*v):=⟨_,_,_,_,e,e,p,e,by simp[aPy,mul_comm]⟩
    have O (v:F[X]) (p:Mg v):al7 L T (L*T*v):=⟨_,_,_,_,e,e,e,p,by simp[aPy,mul_comm]⟩
    have C:=ajX A.p D.p
    have f:=ajX B.p G.p
    have E:=ajX A.p G.p
    have I:=ajX B.p D.p
    have l:=ajX f w.pm
    have Q:=u2Q (u2Q (u2Q (ajX C w.pj) (ajX E w.pm)) (ajX I w.pm)) (ajX f w.pn)
    have S:=bAP (s _ (u2Q C l)) (P _ f)
    have U:=(J _ f).add (s _ (u2Q E I))
    have R:=bAP (bAP (bAP ((s _ Q).add (J _ l)) (O _ f)) (J _ C)) (P _ (u2Q E I))
    have H:=(((s _ (ajX px f)).add (S.scale py)).add (U.scale pz)).add (R.scale pt)
    convert H using 1
    unfold r;ring
  · have c:=fJs px py pz pt w.dl w.dt
    unfold r
    exact bIX (bIX (bIX
      (dGR (r:=0) (fun _=>c.1) (aFh B.d.le G.d.le))
      (dGR c.2.1 (c0Q ((bIX (aFh A.d.le D.d.le) (aFh (aFh B.d.le G.d.le) w.dm.le)).trans (by decide:0<=64)) (aFh (aFh w.dt.le B.d.le) G.d.le))))
      (dGR c.2.2.1 (bIX (bIX (aFh (aFh w.dl.le B.d.le) G.d.le) ((aFh A.d.le G.d.le).trans (by decide:0<=128))) ((aFh B.d.le D.d.le).trans (by decide:0<=128)))))
      (dGR c.2.2.2 (c0Q (c0Q (c0Q (c0Q ((bIX ((bIX (bIX (bIX (aFh (aFh A.d.le D.d.le) w.dj.le) (aFh (aFh A.d.le G.d.le) w.dm.le)) (aFh (aFh B.d.le D.d.le) w.dm.le)) (aFh (aFh B.d.le G.d.le) w.dq.le)).trans (by decide:0<=128)) (aFh (aFh (aFh w.dl.le B.d.le) G.d.le) w.dm.le)).trans (by decide:128<=192)) (aFh (aFh (aFh w.dl.le w.dt.le) B.d.le) G.d.le)) ((aFh (aFh w.dl.le A.d.le) D.d.le).trans (by decide:128<=192))) ((aFh (aFh w.dt.le A.d.le) G.d.le).trans (by decide:64<=192))) ((aFh (aFh w.dt.le B.d.le) D.d.le).trans (by decide:64<=192))))
  rw[e3]
  unfold r
  linear_combination -t*a*g*N*w.ll
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
variable {L T M V W U P Q R E N J:F[X]} {i j k w:ℕ}
def aCJ (M P:F[X]) (i:ℕ):Prop:=
 (M=0->P=0)/\(M≠0->P≠0/\P.natDegree=M.natDegree+i)
def bs6 (M P:F[X]) (i:ℕ):Prop:=
 P≠0->M≠0/\P.natDegree<M.natDegree+i
lemma cvG (M:F[X]):aCJ M M 0:=⟨id,fun h=>⟨h,rfl⟩⟩
lemma aCJ.nz (h:aCJ M P i) (a:P≠0):M≠0:=fun t=>a (h.1 t)
lemma aCJ.zz (h:aCJ M P i) (b:P=0):M=0:=by
 by_contra a;exact(h.2 a).1 b
lemma aCJ.mul (h:aCJ M P i) (a:Q≠0) (b:Q.natDegree=j):
  aCJ M (P*Q) (i+j):=by
 refine⟨fun t=>by rw[h.1 t,zero_mul],fun m=>?_⟩
 obtain⟨pn,dp⟩:=h.2 m
 exact⟨mul_ne_zero pn a,by rw[natDegree_mul pn a,dp,b,add_assoc]⟩
lemma aCJ.add (h:aCJ M P i) (q:bs6 M Q i):
  aCJ M (P+Q) i:=by
 by_cases a:Q=0
 ·simpa [a] using h
 obtain⟨mn,dq⟩:=q a
 obtain⟨pn,dp⟩:=h.2 mn
 have b:=natDegree_add_eq_left_of_natDegree_lt (p:=P) (q:=Q) (by omega)
 exact⟨fun t=>False.elim (mn t),fun _=>⟨fun t=>by rw[t,natDegree_zero] at b;omega,by omega⟩⟩
lemma aCJ.sub (h:aCJ M P i) (q:bs6 M Q i):
  aCJ M (P-Q) i:=by
 rw[sub_eq_add_neg];apply h.add
 intro a
 simpa using q (fun t=>a (by rw[t,neg_zero]))
lemma bs6.mul (h:bs6 M P i) (b:Q.natDegree<=j):
  bs6 M (P*Q) (i+j):=by
 intro a
 obtain⟨m,d⟩:=h (left_ne_zero_of_mul a)
 have l:(P*Q).natDegree<=P.natDegree+Q.natDegree:=natDegree_mul_le
 exact⟨m,by omega⟩
lemma bs6.inc (h:bs6 M P i) (b:i<=j):bs6 M P j:=by
 intro a
 obtain⟨m,d⟩:=h a
 exact⟨m,by omega⟩
structure b1o (E V W N c:F[X]):Prop where
 en:E≠0
 vn:V≠0
 wn:W≠0
 pc:Mg c
 dc:c.natDegree=0
 pv:E.natDegree<V.natDegree+32
 pw:2*E.natDegree<W.natDegree+32
 high:3*E.natDegree<V.natDegree+W.natDegree+32
 fit:(N*E-c*V).natDegree+2*E.natDegree<V.natDegree+W.natDegree
 xy:(3*E.natDegree)%64≠(V.natDegree+2*E.natDegree)%64
 xz:(3*E.natDegree)%64≠(W.natDegree+E.natDegree)%64
 xm:(3*E.natDegree)%64≠(V.natDegree+W.natDegree)%64
 yz:(V.natDegree+2*E.natDegree)%64≠(W.natDegree+E.natDegree)%64
 ym:(V.natDegree+2*E.natDegree)%64≠(V.natDegree+W.natDegree)%64
 zm:(W.natDegree+E.natDegree)%64≠(V.natDegree+W.natDegree)%64
variable {c D:F[X]}
lemma dDi (h:bdn M P) (b:N.natDegree<=32) (ds:Q.natDegree<=j) (c:j < i + 32):
  bs6 M (P*N*Q) i:=by
 intro a
 have k:=h (left_ne_zero_of_mul (left_ne_zero_of_mul a))
 have l:(P*N*Q).natDegree<=P.natDegree+N.natDegree+Q.natDegree:=
  natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)
 exact⟨fun z=>by rw[z,natDegree_zero] at k;omega,by omega⟩
lemma dHh (h:bdn M P) (c:N.natDegree<=32)
  (f:V≠0) (e:Q.natDegree<V.natDegree+32) (a:F[X]) (d:a≠0) (b:a.natDegree=j):
  aCJ M (M*V*a+P*N*Q*a) (V.natDegree+j):=by
 have l:=((cvG M).mul f (rfl:V.natDegree=_)).mul d b
 rw[zero_add] at l
 exact l.add ((dDi (Q:=Q) h c le_rfl e).mul b.le)
lemma jdn (b:b1o E V W N c) (h:bdn M P) (m:bdn M Q)
  (t:R.natDegree<=M.natDegree) (o:M=0->R=0)
  (a:N.natDegree<=32) (k:bdn (R*c) D):
  aCJ M (M*V*W + P*N*E*W + Q*N*V*E^2-R*(N*E-c*V)*E^2 + D*N*E^3)
    (V.natDegree+W.natDegree):=by
 have l:=((cvG M).mul b.vn (rfl:V.natDegree=_)).mul b.wn (rfl:W.natDegree=_)
 rw[zero_add] at l
 have f:=natDegree_pow E 2
 have g:=natDegree_pow E 3
 have s:bs6 M (R*(N*E-c*V)*E^2) (V.natDegree+W.natDegree):=by
  intro d
  have n:M≠0:=fun z=>d (by rw[o z,zero_mul,zero_mul])
  have u:(R*(N*E-c*V)*E^2).natDegree<=R.natDegree+(N*E-c*V).natDegree+(E^2).natDegree:=
   natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)
  have:=b.fit
  exact⟨n,by omega⟩
 have j:bdn M D:=by
  intro d
  have r:(R*c).natDegree<=R.natDegree+c.natDegree:=natDegree_mul_le
  have:=k d
  have:=b.dc
  omega
 have p:=dDi (Q:=E) h a le_rfl b.pv
 have q:bs6 M (Q*N*V*E^2) (V.natDegree+W.natDegree):=by
  rw[mul_right_comm (Q*N)]
  have e:=(dDi (Q:=E^2) m a f.le b.pw).mul (Q:=V) (le_refl V.natDegree)
  rw[add_comm W.natDegree] at e;exact e
 have last:3*E.natDegree<V.natDegree+W.natDegree+32:=by
  have:=b.pv
  have:=b.pw
  exact b.high
 exact(((l.add (p.mul le_rfl)).add q).sub s).add (dDi j a g.le last)
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
variable {L T N M U V W P Q R S E J K:F[X]} {i j k w:ℕ}
private lemma cuz (e:L.natDegree=128) (dt:T.natDegree=64)
  (k:al7 L T U) (l:al7 L T V) (c:aCJ U P i) (d:aCJ V Q j)
  (h:i%64≠j%64) (f:P≠0) (g:Q≠0):P.natDegree≠Q.natDegree:=by
 have a:=k.b4p e dt (c.nz f)
 have b:=l.b4p e dt (d.nz g)
 rw[(c.2 (c.nz f)).2,(d.2 (d.nz g)).2]
 intro t
 apply h
 have p:=congrArg (fun v:ℕ=>v%64) t
 simpa only[Nat.add_mod _ i 64,Nat.add_mod _ j 64,a,b,zero_add,Nat.mod_mod] using p
lemma jcb {k l a c:F[X]} (d:L.natDegree=128) (dt:T.natDegree=64)
  (b:b1o E k l a c)
  (n:al7 L T U) (o:al7 L T V) (p:al7 L T W) (m:al7 L T M)
  (f:aCJ U P (3*E.natDegree)) (h:aCJ V Q (k.natDegree+2*E.natDegree))
  (j:aCJ W R (l.natDegree+E.natDegree)) (e:aCJ M S (k.natDegree+l.natDegree))
  (q:P+Q+R+S=0):M=0:=by
 have g:=dH3
  (cuz d dt n o f h b.xy)
  (cuz d dt n p f j b.xz)
  (cuz d dt n m f e b.xm)
  (cuz d dt o p h j b.yz)
  (cuz d dt o m h e b.ym)
  (cuz d dt p m j e b.zm)
 exact e.zz (g.1 q).2.2.2
section
variable {L T N j k m n a b d g E V W R S U B C₁ M:F[X]} {coeff:F[X]}
lemma iWG (w:Param120 L T N j k m n)
  (f:afb a) (h:afb b) (l:afb d) (s:afb g)
  (deg:b1o E V W N coeff)
  (C:R=V+(a*L+b*T)*E) (I:S=W+(d*L+g*T)*E^2)
  (A:al7 L T U) (x:al7 L T B) (y:al7 L T C₁) (t:al7 L T M)
  (e:U*E^3+B*R*E^2+C₁*S*E+M*R*S=0):M=0:=by
 obtain⟨u,p,v,q,o,r,pu,pv,po,lp,lq,pr,dr,rz,ma,mb,ob⟩:=iXC w f h l s t
 have pc:=pr.scale deg.pc
 obtain⟨J₀,D₀,pJ,lD,ja⟩:=cTN w f h pc
 obtain⟨Y₀,P₀,pY,lP,ya⟩:=cTN w f h (bAP (x.add pv) pc)
 obtain⟨Z₀,Q₀,pZ,lQ,zb⟩:=cTN w l s (y.add pu)
 have c:=bAP (((A.add pY).add pZ).add pJ) po
 have z:=(cvG (U+Y₀+Z₀+J₀-o)).mul (pow_ne_zero 3 deg.en) (natDegree_pow E 3)
 rw[zero_add] at z
 have D:=dHh lP w.dn deg.vn deg.pv _ (pow_ne_zero 2 deg.en) (natDegree_pow E 2)
 have G:=dHh (Q:=E^2) lQ w.dn deg.wn (by rw[natDegree_pow];exact deg.pw) _ deg.en rfl
 have H:=jdn deg lp lq dr rz w.dn lD
 refine jcb w.dl w.dt deg c (bAP (x.add pv) pc) (y.add pu) t z D G H ?_
 rw[C,I] at e
 linear_combination e-E^3*ya-E^3*zb-E^3*ja-E*W*ma-(V*E^2+(a*L+b*T)*E^3)*mb + E^3*ob
end
section
variable {L T N j k m n a b c d g u H E V W R U B C₁ M:F[X]} {coeff:F[X]}
lemma bjb {x y z:F[X]} (a:afb x) (b:afb y) (c:afb z):afb (x-y*z):=by
  have e:x-y*z=x+y*z:=by
    rw[sub_eq_iff_eq_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  constructor
  ·rw[e];exact u2Q a.p (ajX b.p c.p)
  apply Nat.eq_zero_of_le_zero
  exact(natDegree_sub_le _ _).trans (max_le a.d.le
    (natDegree_mul_le.trans (Nat.add_le_add b.d.le c.d.le)))
lemma esh (w:Param120 L T N j k m n)
  (x:afb a) (y:afb b) (C:afb d) (D:afb g)
  (e:afb H) (h:Mg c) (q:Mg u)
  (deg:b1o E V W N coeff)
  (O:R=V+(a*L+b*T+c)*E) (S:R^2=W+H*(V*E)+(d*L+g*T+u)*E^2)
  (G:al7 L T U) (I:al7 L T B) (J:al7 L T C₁) (f:al7 L T M)
  (t:U*E^3+B*R*E^2+C₁*R^2*E+M*R^3=0):M=0:=by
 let P:=R-c*E
 let Q:=R^2-H*(P*E)-u*E^2
 have z:P=V+(a*L+b*T)*E:=by
  unfold P;rw[O];ring
 have i:Q=W+((d-H*a)*L+(g-H*b)*T)*E^2:=by
  unfold Q;rw[S,z];ring
 have o:=f.scale (ajX e.p h)
 have A:=bAP G (((bAP (f.scale q) o)).scale h)
 have v:=bAP (bAP (I.add (f.scale q)) o) o
 have l:=J.add (f.scale (u2Q e.p h))
 have r:=(A.add (v.scale h)).add (l.scale q)
 have s:=v.add (l.scale e.p)
 apply iWG w x y (bjb C e x) (bjb D e y) deg z i r s l f
 unfold Q P
 linear_combination t
lemma dy1 (w:Param120 L T N j k m n)
    (h:afb a) (l:afb b) (p:afb d) (t:afb g)
    (f:afb H) (o:Mg c) (v:Mg u)
    (deg:b1o E V W N coeff)
    (D:R=V+(a*L+b*T+c)*E) (G:R^2=W+H*(V*E)+(d*L+g*T+u)*E^2)
    (A:al7 L T U) (C:al7 L T B) (I:al7 L T C₁) (J:al7 L T M)
    (e:U*E^3+B*R*E^2+C₁*R^2*E+M*R^3=0):U=0/\B=0/\C₁=0/\M=0:=by
  have en:=deg.en
  have zero:al7 L T 0:=al7.constant L T ⟨0,by simp⟩
  have q:=esh w h l p t f o v deg D G A C I J e
  have r:U*E^2+B*R*E+C₁*R^2=0:=by
    apply(mul_eq_zero.mp (show (U*E^2+B*R*E+C₁*R^2)*E=0 from by
      rw[q] at e;linear_combination e)).resolve_right en
  have z:=esh w h l p t f o v deg D G zero A C I (by
    linear_combination R*r)
  have s:U*E+B*R=0:=by
    apply(mul_eq_zero.mp (show (U*E+B*R)*E=0 from by
      rw[z] at r;linear_combination r)).resolve_right en
  have y:=esh w h l p t f o v deg D G zero zero A C (by
    linear_combination R^2*s)
  have x:U=0:=by simpa [y,en] using s
  exact⟨x,y,z,q⟩
end
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
private lemma ekh (η:BF64 →+* F) {e p B J:F[X]}
  (l:0<e.natDegree) (f:IsCoprime p e)
  (b:B.natDegree=0) (j:J.natDegree=0)
  (V W:F[X]) (v:V=e*linear η afI+p)
  (w:W=e^2*linear η ahb+p^2-C (η afc)*p*e-B*(V*e)-J*e^2):
  e.natDegree<=W.natDegree:=by
 by_contra! a
 obtain⟨U,R,rl,eq⟩:=brf e p l
 have k:e≠0:=by intro z;rw[z,natDegree_zero] at l;omega
 have o:R≠0:=by
  intro z
  have y:e∣p:=⟨U,by rw[<-eq,z,zero_add]⟩
  have g:=f.isUnit_of_dvd' y (dvd_refl e)
  have:=natDegree_eq_zero_of_isUnit g
  omega
 let H:=C (η afc)+B
 let P:=linear η ahb+U^2-C (η afc)*U-B*(linear η afI+U)-J
 have n:W=e^2*P+(R^2-H*R*e):=by
  rw[w,v,<-eq,add_pow_char _ _ 2];unfold H P;ring
 have r:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
 have D:(R^2-H*R*e).natDegree<2*e.natDegree:=by
  have A:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  rw[natDegree_pow]
  omega
 have c:P=0:=by
  by_contra u
  have d:=natDegree_mul (pow_ne_zero 2 k) u
  rw[natDegree_pow] at d
  rw[n,natDegree_add_eq_left_of_natDegree_lt (by omega)] at a
  omega
 have x:H=0:=by
  by_contra m
  have d:=natDegree_mul (mul_ne_zero m o) k
  rw[natDegree_mul m o,r] at d
  have:=natDegree_pow R 2
  rw[n,c,mul_zero,zero_add,natDegree_sub_eq_right_of_natDegree_lt (by omega)] at a
  omega
 have t:B=C (η afc):=by
  rw[eq_neg_of_add_eq_zero_right x,CharTwo.neg_eq]
 have q:linear η ahb+C (η afc)*linear η afI+0*linear η apW+J+U^2=0:=by
  unfold P at c
  rw[t] at c
  simp only[sub_eq_add_neg,CharTwo.neg_eq] at c
  linear_combination c-C (η afc)*U*CharTwo.two_eq_zero (R:=F[X])
 have s:(U^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm U,CharTwo.add_self_eq_zero]
 have h:=congrArg derivative q
 rw[derivative_add,s,add_zero,derivative_add,eq_C_of_natDegree_eq_zero j,
  derivative_C,add_zero,map_zero] at h
 apply fxT η 0 natDegree_zero _ h
 rw[add_zero,<-map_mul,<-map_mul,<-map_sub,<-map_sub]
 exact C_ne_zero.mpr ((map_ne_zero η).mpr (by rw[CharTwo.sub_eq_add];decide +kernel))
private lemma fO4 (η:BF64 →+* F) (xs:List BF64) (h:xs.length<=6)
  (i:ℕ) (d:16 < i) (k:i≠32):(linear η xs).coeff i=0:=by
 by_contra a
 have c:=(le_natDegree_of_ne_zero a).trans (ujC η xs 5 h)
 obtain⟨j,rfl⟩:=usv η xs i a
 have e:4<j:=by
  by_contra! h
  have g:=Nat.pow_le_pow_right (show 0<2 by decide) h
  change 2^j<=16 at g
  omega
 have b:=Nat.pow_le_pow_right (show 0<2 by decide) (show 5<=j by omega)
 change 32<=2^j at b
 change 2^j<=32 at c
 omega
private lemma iEu (η:BF64 →+* F):
    ∃ a:F[X],a.natDegree=0/\(linear η bac-a*linear η afI).natDegree<=16:=by
  let c:=η (Gg bac 5)/η (Gg afI 5)
  refine⟨C c,by rw[natDegree_C],?_⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i b
  rw[coeff_sub,coeff_C_mul]
  by_cases k:i=32
  · rw[show i=2^5 from k,uek,uek]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ ((map_ne_zero η).mpr (by decide +kernel))).symm
  rw[fO4 η bac (by decide) _ b k,fO4 η afI (by decide) _ b k,mul_zero,sub_self]
lemma f2s [IsAlgClosed F] (η:BF64 →+* F) {E p V W N:F[X]}
    (b:E≠0) (e:V≠0) (f:W≠0)
    (j:V.natDegree=E.natDegree+32)
    (h:p.natDegree<=E.natDegree+16)
    (d:V=E*linear η afI+p) (c:N=linear η bac)
    (l:2*E.natDegree<W.natDegree+16)
    (k:W.natDegree<2*E.natDegree+32)
    (m:W.natDegree≠2*E.natDegree):
    ∃ a:F[X],b1o E V W N a:=by
  obtain⟨a,da,low⟩:=iEu η
  have g:(N*E-a*V).natDegree<=E.natDegree+16:=by
    rw[d,c,show linear η bac*E-a*(E*linear η afI+p)=
       (linear η bac-a*linear η afI)*E-a*p by ring]
    apply(natDegree_sub_le _ _).trans
    exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
  exact⟨a,b,e,f,u6g da,da,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,by omega⟩
def cda (e r L:F[X]):Prop:=
 ∀ a b c d f g h i j k m n o q s t:F[X],
  a^256*e^3+b^256*r*e^2+c^256*r^2*e+d^256*r^3+
  f^256*L*e^3+g^256*L*r*e^2+h^256*L*r^2*e+i^256*L*r^3+
  j^256*L^2*e^3+k^256*L^2*r*e^2+m^256*L^2*r^2*e+n^256*L^2*r^3+
  o^256*L^3*e^3+q^256*L^3*r*e^2+s^256*L^3*r^2*e+t^256*L^3*r^3=0 ->
  a=0/\b=0/\c=0/\d=0/\f=0/\g=0/\h=0/\i=0/\j=0/\k=0/\m=0/\n=0/\o=0/\q=0/\s=0/\t=0
private def dL4 {K:Type} [Field K] (h a b c d e:K):=
 (((a^2+h^2*b)^2+h^6*c)^2+h^14*d)^2+h^30*e
private lemma jRF:
 dL4 afc (Gg ahb 0) (Gg ahb 1) (Gg ahb 2)
  (Gg ahb 3) (Gg ahb 4)≠0:=by decide +kernel
private lemma i1F (h c a b d:F):
 dL4 h (h*c) (c^2+h*a) (a^2+h*b) (b^2+h*d) (d^2)=0:=by
 unfold dL4
 have e:(h*c)^2+h^2*(c^2+h*a)=h^3*a:=by
  rw[mul_pow,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have f:(h^3*a)^2+h^6*(a^2+h*b)=h^7*b:=by
  rw[mul_pow,<-pow_mul,show 3*2=6 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have g:(h^7*b)^2+h^14*(b^2+h*d)=h^15*d:=by
  rw[mul_pow,<-pow_mul,show 7*2=14 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 rw[e,f,g,mul_pow,<-pow_mul,show 15*2=30 by decide,CharTwo.add_self_eq_zero]
private lemma iOX (η:BF64 →+* F) (A:F[X]) (d:A.natDegree<=8):
 0 < (linear η ahb+A^2-C (η afc)*A).natDegree:=by
 by_contra! e
 have a (n:ℕ):η (Gg ahb n)=(A^2).coeff (2^n) + η afc*A.coeff (2^n):=by
  have b:=coeff_eq_zero_of_natDegree_lt (e.trans_lt (show 0 < 2^n by positivity))
  rw[coeff_sub,coeff_add,uek,coeff_C_mul] at b
  have t:=eq_sub_of_add_eq (sub_eq_zero.mp b)
  rw[t,sub_eq_add_neg,CharTwo.neg_eq,add_comm]
 have c:=(map_ne_zero η).mpr jRF
 simp only[dL4,map_add,map_mul,map_pow,a,ML.bWC] at c
 apply c
 norm_num[coeff_eq_zero_of_natDegree_lt (d.trans_lt (show 8<16 by decide))]
 exact i1F _ _ _ _ _
private lemma iNj (η:BF64 →+* F) {e p:F[X]} (c:e≠0)
 (g:p.natDegree<=e.natDegree+8):
 2*e.natDegree < (e^2*linear η ahb+p^2-C (η afc)*p*e).natDegree:=by
 obtain⟨A,B,bl,ef⟩ : ∃ A B:F[X],B.natDegree<=e.natDegree/\B+e*A=p:=by
  by_cases l:0<e.natDegree
  ·obtain⟨A,B,b,t⟩:=ML.brf e p l
   exact⟨A,B,b.le,t⟩
  have a:e=C (e.coeff 0):=eq_C_of_natDegree_eq_zero (by omega)
  have m:e.coeff 0≠0:=by intro k;rw[k,map_zero] at a;exact c a
  have d:e*C ((e.coeff 0)⁻¹)=1:=by
   calc
    _=C (e.coeff 0)*C ((e.coeff 0)⁻¹):=congrArg (· * C ((e.coeff 0)⁻¹)) a
    _=1:=by rw[<-map_mul,mul_inv_cancel₀ m,map_one]
  exact⟨C ((e.coeff 0)⁻¹)*p,0,by simp,by rw[zero_add,<-mul_assoc,d,one_mul]⟩
 have f:=ML.cNt A B e p _ c g bl ef
 have o:=iOX η A f
 have n:linear η ahb + A^2-C (η afc)*A≠0:=by
  intro z;rw[z,natDegree_zero] at o;omega
 have h:=natDegree_mul (pow_ne_zero 2 c) n
 rw[natDegree_pow] at h
 have t:(B^2-C (η afc)*B*e).natDegree<=2*e.natDegree:=by
   apply(natDegree_sub_le _ _).trans
   rw[natDegree_pow]
   exact max_le (by omega) (natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega)))
 have j:e^2*linear η ahb+p^2-C (η afc)*p*e =
   e^2*(linear η ahb+A^2-C (η afc)*A)+(B^2-C (η afc)*B*e):=by
  rw[<- ef,add_pow_char _ _ 2];ring
 rw[j,natDegree_add_eq_left_of_natDegree_lt (by omega)]
 omega
lemma iO6 [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (s:e≠0)
    (hi:p.natDegree<e.natDegree+32)
    (y:p.natDegree≠e.natDegree+16):
    cda e (e*linear η FY+p) (linear η Ih):=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,H,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=aWp η
  let L:=linear η Ih
  let R:=e*linear η FY+p
  have l:L.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  have h:Param120 L T N j k m n:=⟨l,dt,dn,by rw[ej,natDegree_C],by rw[em,natDegree_C],
    by rw[en0,natDegree_C],pj,pk,pm,pn,ll,by rw[et,add_zero] at tt;exact tt⟩
  have vn:V₀≠0:=by intro z;rw[z,natDegree_zero] at dv0;omega
  have wn:W₀≠0:=by intro z;rw[z,natDegree_zero] at dw0;omega
  let V:=e*V₀+p
  let W:=e^2*W₀+p^2-H*p*e
  let w:=W.natDegree-2*e.natDegree
  have U:V.natDegree=e.natDegree+32:=by
    have j:=natDegree_mul s vn
    unfold V
    rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have f:W.natDegree=2*e.natDegree+w/\0<w/\w<64/\w≠32:=by
    by_cases o:p.natDegree=e.natDegree+8
    · have A:2*e.natDegree<W.natDegree:=by
       unfold W
       rw[eW,eh]
       exact iNj η s o.le
      have P:W.natDegree<=2*e.natDegree+16:=by
       unfold W
       apply(natDegree_sub_le _ _).trans
       refine max_le ((natDegree_add_le _ _).trans (max_le
         (natDegree_mul_le.trans (by rw[natDegree_pow];omega)) (by rw[natDegree_pow];omega))) ?_
       exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
      unfold w;omega
    have O:W.natDegree=2*e.natDegree+max 16 (2*p.natDegree-2*e.natDegree):=by
      have q:=natDegree_mul (pow_ne_zero 2 s) wn
      rw[natDegree_pow] at q
      have d0:=natDegree_pow p 2
      have A:=(natDegree_mul_le (p:=H*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
      have x:(e^2*W₀+p^2).natDegree=2*e.natDegree+max 16 (2*p.natDegree-2*e.natDegree):=by
        by_cases C:p.natDegree<e.natDegree+8
        ·rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
        rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
      unfold W
      rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];exact x
    unfold w;omega
  obtain⟨O,wp,hs,hn⟩:=f
  have Q:V≠0:=by intro z;rw[z,natDegree_zero] at U;omega
  have S:W≠0:=by intro z;rw[z,natDegree_zero] at O;omega
  have i:R=V+(a*L+b*T+c)*e:=by unfold R V L;rw[rr];ring
  have sw:R^2=W+H*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have v:(N*e-0*V).natDegree<=e.natDegree+32:=by
    rw[zero_mul,sub_zero]
    exact natDegree_mul_le.trans (by omega)
  have r:b1o e V W N 0:=by
    refine⟨s,Q,S,⟨0,by simp⟩,natDegree_zero,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>omega
  intro t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 D E G I J M B
  obtain⟨p0,h0⟩:=az8 t0 t4 t8 G l dt pj pk ll
  obtain⟨p1,h1⟩:=az8 t1 t5 t9 I l dt pj pk ll
  obtain⟨p2,h2⟩:=az8 t2 t6 D J l dt pj pk ll
  obtain⟨p3,h3⟩:=az8 t3 t7 E M l dt pj pk ll
  obtain⟨q0,q1,q2,q3⟩:=dy1 h ⟨pa,da⟩ ⟨pb,db⟩ ⟨pd,dd⟩ ⟨pg,dg⟩ ⟨ph,dh⟩ pc pu
    r i sw p0 p1 p2 p3 (by unfold L R;linear_combination B)
  obtain⟨et0,et4,et8,et12⟩:=h0 q0
  obtain⟨et1,et5,et9,et13⟩:=h1 q1
  obtain⟨et2,et6,et10,et14⟩:=h2 q2
  obtain⟨et3,et7,et11,et15⟩:=h3 q3
  exact⟨et0,et1,et2,et3,et4,et5,et6,et7,et8,et9,et10,et11,et12,et13,et14,et15⟩
lemma i8B [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (r:e≠0)
    (o:IsCoprime p e) (he:0<e.natDegree) (hi:e.natDegree<16)
    (s:p.natDegree=e.natDegree+16):
    cda e (e*linear η FY+p) (linear η Ih):=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,H,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=aWp η
  let L:=linear η Ih
  let R:=e*linear η FY+p
  have l:L.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  have h:Param120 L T N j k m n:=⟨l,dt,dn,by rw[ej,natDegree_C],by rw[em,natDegree_C],
    by rw[en0,natDegree_C],pj,pk,pm,pn,ll,by rw[et,add_zero] at tt;exact tt⟩
  have e2:=natDegree_pow e 2
  let V:=e*V₀+p
  have nz:V₀≠0:=by intro z;rw[z,natDegree_zero] at dv0;omega
  have P:V.natDegree=e.natDegree+32:=by
    have k:=natDegree_mul r nz
    unfold V
    rw[natDegree_add_eq_left_of_natDegree_lt (by omega)]
    omega
  have S:V≠0:=by intro z;rw[z,natDegree_zero] at P;omega
  let f:=e^2*W₀+p^2-H*p*e
  have U:f.natDegree<=2*e.natDegree+32:=by
    unfold f
    have:=natDegree_pow p 2
    apply(natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  have i:=natDegree_mul S r
  obtain⟨B,J,dB,dJ,lw,ne,nu⟩:=bEQ f (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=f-B*(V*e)-J*e^2
  have nw:W.natDegree<=2*e.natDegree+32:=lw.trans U
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have Q:V=e*linear η afI+p:=by rw[<-eV]
  have pw:W=e^2*linear η ahb+p^2-C (η afc)*p*e-B*(V*e)-J*e^2:=by
    rw[<-eW,<-eh]
  have v:=ekh η he o dB dJ V W Q pw
  have wn:W≠0:=by intro wz;rw[wz,natDegree_zero] at v;omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold V L R
    rw[rr]
    ring
  have A:R^2=W+(H+B)*(V*e)+(d*L+g*T+(u+J))*e^2:=by
    unfold W f V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have w:Mg (H+B):=u2Q ph (u6g dB)
  have x:Mg (u+J):=u2Q pu (u6g dJ)
  have q:(H+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  obtain⟨δ,geom⟩:=f2s η r S wn P s.le Q eN (by omega) (by omega) (by omega)
  intro t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 D E G I M O y
  obtain⟨p0,h0⟩:=az8 t0 t4 t8 G l dt pj pk ll
  obtain⟨p1,h1⟩:=az8 t1 t5 t9 I l dt pj pk ll
  obtain⟨p2,h2⟩:=az8 t2 t6 D M l dt pj pk ll
  obtain⟨p3,h3⟩:=az8 t3 t7 E O l dt pj pk ll
  obtain⟨q0,q1,q2,q3⟩:=dy1 h ⟨pa,da⟩ ⟨pb,db⟩ ⟨pd,dd⟩ ⟨pg,dg⟩ ⟨w,q⟩ pc x
    geom rv A p0 p1 p2 p3 (by unfold L R;linear_combination y)
  obtain⟨et0,et4,et8,et12⟩:=h0 q0
  obtain⟨et1,et5,et9,et13⟩:=h1 q1
  obtain⟨et2,et6,et10,et14⟩:=h2 q2
  obtain⟨et3,et7,et11,et15⟩:=h3 q3
  exact⟨et0,et1,et2,et3,et4,et5,et6,et7,et8,et9,et10,et11,et12,et13,et14,et15⟩
lemma iWt [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (G:e≠0)
    (lo:e.natDegree+32<p.natDegree) (hi:p.natDegree<e.natDegree+64):
    cda e (e*linear η FY+p) (linear η Ih):=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,H,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=aWp η
  let L:=linear η Ih
  let R:=e*linear η FY+p
  have h:L.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  have f:Param120 L T N j k m n:=⟨h,dt,dn,by rw[ej,natDegree_C],by rw[em,natDegree_C],
    by rw[en0,natDegree_C],pj,pk,pm,pn,ll,by rw[et,add_zero] at tt;exact tt⟩
  let V:=e*V₀+p
  let W:=e^2*W₀+p^2-H*p*e
  have D:V.natDegree=p.natDegree:=by
    unfold V
    exact natDegree_add_eq_right_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
  have E:W.natDegree=2*p.natDegree:=by
    have x:(e^2*W₀+p^2).natDegree=2*p.natDegree:=by
      rw[natDegree_add_eq_right_of_natDegree_lt,natDegree_pow]
      exact natDegree_mul_le.trans_lt (by rw[natDegree_pow,natDegree_pow];omega)
    unfold W
    rw[natDegree_sub_eq_left_of_natDegree_lt]
    ·exact x
    exact natDegree_mul_le.trans_lt ((Nat.add_le_add natDegree_mul_le le_rfl).trans_lt (by omega))
  have B:V≠0:=by intro z;rw[z,natDegree_zero] at D;omega
  have C:W≠0:=by intro z;rw[z,natDegree_zero] at E;omega
  have I:R=V+(a*L+b*T+c)*e:=by unfold R V L;rw[rr];ring
  have J:R^2=W+H*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have o:(N*e-0*V).natDegree<=e.natDegree+32:=by
    rw[zero_mul,sub_zero]
    exact natDegree_mul_le.trans (by omega)
  have l:b1o e V W N 0:=by
    refine⟨G,B,C,⟨0,by simp⟩,natDegree_zero,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>omega
  intro M O P Q S U i t7 t8 t9 r s v w y A q
  obtain⟨p0,h0⟩:=az8 M S t8 v h dt pj pk ll
  obtain⟨p1,h1⟩:=az8 O U t9 w h dt pj pk ll
  obtain⟨p2,h2⟩:=az8 P i r y h dt pj pk ll
  obtain⟨p3,h3⟩:=az8 Q t7 s A h dt pj pk ll
  obtain⟨q0,q1,q2,q3⟩:=dy1 f ⟨pa,da⟩ ⟨pb,db⟩ ⟨pd,dd⟩ ⟨pg,dg⟩ ⟨ph,dh⟩ pc pu
    l I J p0 p1 p2 p3 (by unfold L R;linear_combination q)
  obtain⟨et0,et4,et8,et12⟩:=h0 q0
  obtain⟨et1,et5,et9,et13⟩:=h1 q1
  obtain⟨et2,et6,et10,et14⟩:=h2 q2
  obtain⟨et3,et7,et11,et15⟩:=h3 q3
  exact⟨et0,et1,et2,et3,et4,et5,et6,et7,et8,et9,et10,et11,et12,et13,et14,et15⟩
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 5400
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial Fq uoI ujy
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
local notation (priority:=high) "X" => Polynomial.X
private lemma uq5 [PerfectRing F 2] (i:ℕ) (p:F[X]):
    ∃ q:F[X],residue 256 i p=Polynomial.X^i * q^256:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain⟨a,ea⟩ := hp
    obtain⟨b,eb⟩ := hq
    exact⟨a + b,by rw[residue_add,ea,eb,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
  | monomial n c =>
    by_cases e:n % 256=i
    · have h:residue 256 i (monomial n c)=monomial n c:=by
        ext j
        by_cases k:n=j
        ·subst j;simp[coeff_residue,e]
        ·simp[coeff_residue,coeff_monomial,k]
      let z:=((frobeniusEquiv F 2).symm^[8]) c
      have d:z^256=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 8
      refine⟨C z * Polynomial.X^(n/256), ?_⟩
      rw[h, <- C_mul_X_pow_eq_monomial,mul_pow, <- map_pow,d, <- pow_mul,mul_left_comm, <- pow_add,
        show i + n/256 * 256=n by omega]
    · refine⟨0, ?_⟩
      rw[zero_pow (by decide:(256:ℕ)≠0),mul_zero]
      ext j
      by_cases k:n=j
      ·subst j;simp[coeff_residue,e]
      ·simp[coeff_residue,coeff_monomial,k]
private def project (i:ℕ) (p:F[X][X]):F[X][X]:=
 AddMonoidAlgebra.ofCoeff (p.coeff.filter (fun n=>n % 256=i))
private lemma eho (i:ℕ) (p:F[X][X]) (n:ℕ):
 (project i p).coeff n=if n % 256=i then p.coeff n else 0:=by
 rw[project,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]
private lemma eiZ (i:ℕ) (p q:F[X][X]):
 project i (p+q)=project i p + project i q:=by
 ext n
 simp only[eho,coeff_add]
 split_ifs<;>simp
private lemma hO7 (i:ℕ) (a:F[X]) (p:F[X][X]):
 project i (C a*p)=C a*project i p:=by
 ext n
 simp only[eho,coeff_C_mul]
 split_ifs<;>simp
private lemma mgL (i:ℕ) (p:F[X][X]):
 project i (X^256*p)=X^256*project i p:=by
 ext n
 simp only[eho,coeff_X_pow_mul']
 split_ifs<;>simp<;>omega
private lemma fxL (i:ℕ) {p:F[X][X]} (a:(X+C X)^256∣p):
 (project i p).eval X=0:=by
 obtain⟨v,rfl⟩ := a
 rw[show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,show (2:ℕ)^8=256 by decide,
  add_mul, <- map_pow,eiZ,mgL,hO7]
 simp[CharTwo.add_self_eq_zero]
private lemma fxK (i:ℕ) (p a:F[X]):
 (project i (C a * OX p)).eval X=a * residue 256 i p:=by
 have b:project i (OX p)=OX (residue 256 i p):=by
  ext n
  simp only[eho,OX,coeff_map,coeff_residue]
  split_ifs<;>simp
 rw[hO7,b,eval_mul,eval_C,OX,eval_map,eval₂_C_X]
private lemma esP (p:F[X]):Bivariate.swap (OX p)=C p:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp only[OX,Polynomial.map_add,map_add] at *;rw[hp,hq]
 | monomial j x =>
  rw[<- C_mul_X_pow_eq_monomial]
  simp only[OX,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
   map_mul,map_pow,Bivariate.swap_C_C,Bivariate.swap_Y]
private lemma esQ (p:F[X]):Bivariate.swap (step p)=step p:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp only[step,OX,Polynomial.map_add,add_comp,map_add] at *;rw[hp,hq]
 | monomial j x =>
  rw[<- C_mul_X_pow_eq_monomial]
  simp only[step,OX,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
   mul_comp,C_comp,pow_comp,X_comp,map_mul,map_pow,map_add,Bivariate.swap_C_C,Bivariate.swap_Y,
   Bivariate.swap_C,add_comm]
private lemma iIq (p:F[X][X]) (i j:ℕ):
 ((Bivariate.swap p).coeff i).coeff j=(p.coeff j).coeff i:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp only[map_add,coeff_add,hp,hq]
 | monomial n p =>
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only[map_add,coeff_add,hp,hq]
  | monomial m c =>
   rw[Bivariate.swap_monomial_monomial]
   by_cases a:m=i<;>by_cases b:n=j<;>simp[coeff_monomial,Finsupp.single_apply, *]
private lemma erN {R:Finset F} (P:F[X][X])
 (a:(Bivariate.swap P).natDegree < R.card)
 (zero: ∀ x∈R,X^256∣P.map (evalRingHom x)):
 (X+C X)^256∣taylorAlgHom X P:=by
 have u:X^256∣P:=by
  apply X_pow_dvd_iff.mpr
  intro j c
  apply bms _ R
  · apply lt_of_le_of_lt _ a
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i b
    rw[<- iIq,coeff_eq_zero_of_natDegree_lt b,coeff_zero]
  · intro x d
    have h:=X_pow_dvd_iff.mp (zero x d) j c
    simpa using h
 simpa using _root_.map_dvd (taylorAlgHom X) u
variable {S:Source F} {p h l:F[X]}
private def loc (w:Fin 4->Fin 4->F[X]) (e p h l:F[X]):F[X][X]:=
 ∑ i, ∑ j,step (w i j) * (C e*OX h + C p)^i.val * C e^(3-i.val) * OX l^j.val
private lemma ada {w:Fin 4->Fin 4->F[X]} {e:F[X]} {k d:ℕ}
 (c: ∀ i j,(w i j).natDegree<=k) (a:e.natDegree<=d) (b:p.natDegree<=d):
 (Bivariate.swap (loc w e p h l)).natDegree<=k+3*d:=by
 simp only[loc,map_sum,map_mul,map_add,map_pow,esQ,esP,Bivariate.swap_C]
 apply natDegree_sum_le_of_forall_le
 intro i _
 apply natDegree_sum_le_of_forall_le
 intro j _
 have m:(OX e * C h + OX p).natDegree<=d:=
  (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans
   (by rw[natDegree_C,add_zero];exact(aev e).trans a)) ((aev p).trans b))
 apply natDegree_mul_le.trans
 rw[natDegree_pow,natDegree_C,mul_zero,add_zero]
 apply natDegree_mul_le.trans
 rw[natDegree_pow]
 apply(Nat.add_le_add natDegree_mul_le (Nat.mul_le_mul_left _ ((aev e).trans a))).trans
 rw[natDegree_pow]
 apply(Nat.add_le_add_right (Nat.add_le_add ((bGx _).trans (c i j)) (Nat.mul_le_mul_left _ m)) _).trans
 rw[add_assoc,<-add_mul,show i.val+(3-i.val)=3 by omega]
private lemma cTy {A:Type} [CommRing A] (σ:F →+* A) (x y:A)
 (w:Fin 4->Fin 4->F[X]) (e p h l:F[X]):
 see σ y x (loc w e p h l) =
 ∑ i,∑ j,(w i j).eval₂ σ (x+y)*(e.eval₂ σ x*h.eval₂ σ y + p.eval₂ σ x)^i.val *
  (e.eval₂ σ x)^(3-i.val) * (l.eval₂ σ y)^j.val:=by
 simp only[loc,map_sum,map_mul,map_add,map_pow,ajZ,bO4,ats,add_comm]
private lemma cRL {w:Fin 4->Fin 4->F[X]} (f:Frame S 256 8192 h l p)
 (g:(∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(3-j.val))=0)
 (x:F) (d:S.J.eval x=0/\S.U.eval x=0/\S.e.eval x≠0):
 X^256∣(loc w S.e p h l).map (evalRingHom x):=by
 let I:=Ideal.span ({(X:F[X])^256}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X] →+* A:=Ideal.Quotient.mk I
 rw[<- Ideal.mem_span_singleton,<-Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with G|o
 ·exact Subsingleton.elim _ _
 letI:Nontrivial A:=o
 let σ:F →+* A:=q.comp C
 let y:=q X
 let a:=σ x
 haveI:CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil:y^(2^8)=0:=by
  unfold y
  rw[<-map_pow]
  exact(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have b (t:F[X]):t.eval₂ σ a=σ (t.eval x):=eval₂_at_apply _ _
 have r:IsUnit (S.e.eval₂ σ a):=by rw[b];exact(isUnit_iff_ne_zero.mpr d.2.2).map σ
 have n:S.e.eval₂ σ a*h.eval₂ σ a=p.eval₂ σ a:=by
  have z:S.J.eval₂ σ a=0:=by rw[b,d.1,map_zero]
  rw[f.ej,eval₂_add,eval₂_mul,mul_comm] at z
  simpa only[CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
 have m:S.e.eval₂ σ a*h.eval₂ σ y+p.eval₂ σ a=S.e.eval₂ σ a*h.eval₂ σ (a+y):=by
  rw[f.high A σ a y,<-n,mul_add,add_comm]
 have u:S.U.eval₂ σ (a+y)=l.eval₂ σ y * (S.e.eval₂ σ a)^256:=by
  have z:S.U.eval₂ σ a=0:=by rw[b,d.2.1,map_zero]
  rw[f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow] at z
  rw[f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.low A σ a y,
    show (256:ℕ)=2^8 by decide,axz σ a y 8 nil,axz σ a y 8 nil]
  linear_combination z
 have c:(q.comp (mapRingHom (evalRingHom x))) =
  (see σ y a):=by
  ext<;>simp[see,σ,a,y]
 change (q.comp (mapRingHom (evalRingHom x))) (loc w S.e p h l)=0
 rw[c]
 rw[cTy,m]
 apply(r.pow 768).mul_right_inj.mp
 rw[mul_zero]
 have k:=congrArg (eval₂RingHom σ (a+y)) g
 simp only[map_zero,map_sum,map_mul,map_pow,coe_eval₂RingHom,u,
   show (256:ℕ)=2^8 by decide,axz σ a y 8 nil] at k
 rw[<- mul_zero ((S.e.eval₂ σ a)^3),<-k]
 simp only[Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 rw[mul_pow,mul_pow]
 have D:=show i.val+(3-i.val)=3 by omega
 have E:=show j.val+(3-j.val)=3 by omega
 generalize (S.e.eval₂ σ a)=v
 have s:v^i.val * v^(3-i.val)=v^3:=by rw[<-pow_add,D]
 have B:(v^(2^8))^j.val * (v^(2^8))^(3-j.val)=v^768:=by rw[<-pow_add,E,<-pow_mul];rfl
 linear_combination (w i j).eval₂ σ (a+y)*(h.eval₂ σ (a+y))^i.val*(l.eval₂ σ y)^j.val *
   (v^768*s-v^3*B)
private lemma fyE (p:F[X]):
 taylorAlgHom X (step p)=OX p:=by
 change taylor X (taylor X (OX p))=_
 rw[taylor_taylor,CharTwo.add_self_eq_zero,taylor_zero]
private lemma aUZ (p:F[X]) (e:agF p):
 taylorAlgHom X (OX p)=C p + OX p:=by
 have a:=e (F[X][X]) (C.comp C) (C X) X
 have b:eval₂RingHom ((C:F[X] →+* F[X][X]).comp C) (C X) =
   C.comp (RingHom.id F[X]):=by ext<;>simp
 have c:eval₂RingHom ((C:F[X] →+* F[X][X]).comp C) X=mapRingHom C:=by ext<;>simp
 have d:eval₂RingHom ((C:F[X] →+* F[X][X]).comp C) (C X+X) =
   (taylorAlgHom X).toRingHom.comp (mapRingHom C):=by
  have f (v:F[X][X]):(taylorAlgHom X) v=taylor X v:=rfl
  ext<;>simp[f,taylor_apply,add_comm]
 exact(DFunLike.congr_fun d p).symm.trans (a.trans
  (congrArg₂ (· + ·) (DFunLike.congr_fun b p) (DFunLike.congr_fun c p)))
private def expand (e r L a b c d f g h i j k m n o q s u:F[X]):F[X][X]:=
 C (e^3)*OX a + C (r*e^2)*OX b + C (r^2*e)*OX c + C (r^3)*OX d +
 C (L*e^3)*OX f + C (L*r*e^2)*OX g + C (L*r^2*e)*OX h + C (L*r^3)*OX i +
 C (L^2*e^3)*OX j + C (L^2*r*e^2)*OX k + C (L^2*r^2*e)*OX m + C (L^2*r^3)*OX n +
 C (L^3*e^3)*OX o + C (L^3*r*e^2)*OX q + C (L^3*r^2*e)*OX s + C (L^3*r^3)*OX u
private lemma kill [PerfectRing F 2] {e r L:F[X]} (x:cda e r L)
 (a b c d f g h i j k m n o q s u:F[X])
 (y:(X+C X)^256∣expand e r L a b c d f g h i j k m n o q s u):
 a=0/\b=0/\c=0/\d=0/\f=0/\g=0/\h=0/\i=0/\j=0/\k=0/\m=0/\n=0/\o=0/\q=0/\s=0/\u=0:=by
 have l (t:ℕ):
   residue 256 t a=0/\residue 256 t b=0/\residue 256 t c=0/\residue 256 t d=0/\residue 256 t f=0/\residue 256 t g=0/\residue 256 t h=0/\residue 256 t i=0/\residue 256 t j=0/\residue 256 t k=0/\residue 256 t m=0/\residue 256 t n=0/\residue 256 t o=0/\residue 256 t q=0/\residue 256 t s=0/\residue 256 t u=0:=by
  have z:=fxL t y
  simp only[expand,eiZ,eval_add,fxK] at z
  obtain⟨a',ha⟩ := uq5 t a
  obtain⟨b',hb⟩ := uq5 t b
  obtain⟨c',hc⟩ := uq5 t c
  obtain⟨d',hd⟩ := uq5 t d
  obtain⟨f',hf⟩ := uq5 t f
  obtain⟨g',hg⟩ := uq5 t g
  obtain⟨h',hh⟩ := uq5 t h
  obtain⟨i',hi⟩ := uq5 t i
  obtain⟨j',hj⟩ := uq5 t j
  obtain⟨k',hk⟩ := uq5 t k
  obtain⟨m',hm⟩ := uq5 t m
  obtain⟨n',hn⟩ := uq5 t n
  obtain⟨o',ho⟩ := uq5 t o
  obtain⟨q',hq⟩ := uq5 t q
  obtain⟨s',hs⟩ := uq5 t s
  obtain⟨u',hu⟩ := uq5 t u
  rw[ha,hb,hc,hd,hf,hg,hh,hi,hj,hk,hm,hn,ho,hq,hs,hu] at z ⊢
  obtain⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := x a' b' c' d' f' g' h' i' j' k' m' n' o' q' s' u' (by
   apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
   linear_combination z)
  simp
 have w (v:F[X]) (z: ∀ t,residue 256 t v=0):v=0:=by
  ext n
  simpa using congrArg (fun p:F[X]=>p.coeff n) (z (n%256))
 exact⟨w a (fun t=>(l t).1),
   w b (fun t=>(l t).2.1),
   w c (fun t=>(l t).2.2.1),
   w d (fun t=>(l t).2.2.2.1),
   w f (fun t=>(l t).2.2.2.2.1),
   w g (fun t=>(l t).2.2.2.2.2.1),
   w h (fun t=>(l t).2.2.2.2.2.2.1),
   w i (fun t=>(l t).2.2.2.2.2.2.2.1),
   w j (fun t=>(l t).2.2.2.2.2.2.2.2.1),
   w k (fun t=>(l t).2.2.2.2.2.2.2.2.2.1),
   w m (fun t=>(l t).2.2.2.2.2.2.2.2.2.2.1),
   w n (fun t=>(l t).2.2.2.2.2.2.2.2.2.2.2.1),
   w o (fun t=>(l t).2.2.2.2.2.2.2.2.2.2.2.2.1),
   w q (fun t=>(l t).2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   w s (fun t=>(l t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   w u (fun t=>(l t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩
private lemma ident {e:F[X]} (w:Fin 4->Fin 4->F[X]) (f:agF h) (g:agF l):
 taylorAlgHom X (loc w e p h l) =
 expand e (e*h+p) l
  (w 0 0+w 0 1*l+w 0 2*l^2+w 0 3*l^3+w 1 0*h+w 1 1*h*l+w 1 2*h*l^2+w 1 3*h*l^3+w 2 0*h^2+w 2 1*h^2*l+w 2 2*h^2*l^2+w 2 3*h^2*l^3+w 3 0*h^3+w 3 1*h^3*l+w 3 2*h^3*l^2+w 3 3*h^3*l^3) (w 1 0+w 1 1*l+w 1 2*l^2+w 1 3*l^3+w 3 0*h^2+w 3 1*h^2*l+w 3 2*h^2*l^2+w 3 3*h^2*l^3) (w 2 0+w 2 1*l+w 2 2*l^2+w 2 3*l^3+w 3 0*h+w 3 1*h*l+w 3 2*h*l^2+w 3 3*h*l^3) (w 3 0+w 3 1*l+w 3 2*l^2+w 3 3*l^3)
  (w 0 1+w 0 3*l^2+w 1 1*h+w 1 3*h*l^2+w 2 1*h^2+w 2 3*h^2*l^2+w 3 1*h^3+w 3 3*h^3*l^2) (w 1 1+w 1 3*l^2+w 3 1*h^2+w 3 3*h^2*l^2) (w 2 1+w 2 3*l^2+w 3 1*h+w 3 3*h*l^2) (w 3 1+w 3 3*l^2)
  (w 0 2+w 0 3*l+w 1 2*h+w 1 3*h*l+w 2 2*h^2+w 2 3*h^2*l+w 3 2*h^3+w 3 3*h^3*l) (w 1 2+w 1 3*l+w 3 2*h^2+w 3 3*h^2*l) (w 2 2+w 2 3*l+w 3 2*h+w 3 3*h*l) (w 3 2+w 3 3*l)
  (w 0 3+w 1 3*h+w 2 3*h^2+w 3 3*h^3) (w 1 3+w 3 3*h^2) (w 2 3+w 3 3*h) (w 3 3):=by
 have d (v:F[X]):taylorAlgHom X (C v)=C v:=taylor_C _ _
 simp only[loc,map_sum,map_mul,map_add,map_pow,d,fyE,aUZ _ f,aUZ _ g,
   Fin.sum_univ_four,show (3:Fin 4).val=3 by rfl,Fin.val_zero,Fin.val_one,Fin.val_two,Nat.sub_zero,
   show (3:ℕ)-1=2 by decide,show (3:ℕ)-2=1 by decide,Nat.sub_self,pow_zero,pow_one,mul_one]
 simp only[expand,OX,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
   show ∀ a b:F[X][X],(a+b)^3=(a^2+b^2)*(a+b) from fun a b=>by rw[pow_succ,add_pow_char _ _ 2],
   add_pow_char _ _ 2]
 have c:(3:F[X][X])=1:=by rw[show (3:F[X][X])=2+1 by norm_num,CharTwo.two_eq_zero,zero_add]
 ring_nf
 simp only[c,CharTwo.two_eq_zero,mul_zero,add_zero,zero_add,mul_one,one_mul]
private lemma ct7 [PerfectRing F 2] {c:ℕ} {R:Finset F} (f:Frame S 256 8192 h l p)
 (o:agz S R) (EV:45*c+3*c < R.card) (g:S.e.natDegree<=c) (k:p.natDegree<=c)
 (a:cda S.e (S.e*h+p) l)
 (w:Fin 4->Fin 4->F[X]) (m: ∀ i j,(w i j).natDegree<=45*c)
 (b:(∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(3-j.val))=0):
 ∀ i j,w i j=0:=by
 have d:=erN (loc w S.e p h l) ((ada m g k).trans_lt EV)
  (fun x n=>cRL f b x (o _ n))
 rw[ident w f.high f.low] at d
 obtain⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15⟩ := kill a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d
 simp only[z15,zero_mul,add_zero] at z14
 simp only[z15,zero_mul,add_zero] at z13
 simp only[z13,z14,z15,zero_mul,add_zero] at z12
 simp only[z15,zero_mul,add_zero] at z11
 simp only[z14,z11,z15,zero_mul,add_zero] at z10
 simp only[z13,z11,z15,zero_mul,add_zero] at z9
 simp only[z12,z9,z13,z10,z14,z11,z15,zero_mul,add_zero] at z8
 simp only[z15,zero_mul,add_zero] at z7
 simp only[z14,z7,z15,zero_mul,add_zero] at z6
 simp only[z13,z7,z15,zero_mul,add_zero] at z5
 simp only[z12,z5,z13,z6,z14,z7,z15,zero_mul,add_zero] at z4
 simp only[z7,z11,z15,zero_mul,add_zero] at z3
 simp only[z6,z10,z14,z3,z7,z11,z15,zero_mul,add_zero] at z2
 simp only[z5,z9,z13,z3,z7,z11,z15,zero_mul,add_zero] at z1
 simp only[z4,z8,z12,z1,z5,z9,z13,z2,z6,z10,z14,z3,z7,z11,z15,zero_mul,add_zero] at z0
 intro s t
 fin_cases s<;>fin_cases t<;>first | exact z0 | exact z1 | exact z2 | exact z3 | exact z4 | exact z5 | exact z6 | exact z7 | exact z8 | exact z9 | exact z10 | exact z11 | exact z12 | exact z13 | exact z14 | exact z15
lemma dDb [PerfectRing F 2] {R:Finset F} (f:Frame S 256 8192 h l p)
 (y:agz S R) (x:h.natDegree=8192)
 (o:cda S.e (S.e*h+p) l):
 15 * R.card<=24576 + 3 * S.U.natDegree + 45*(S.U.natDegree/256):=by
 let c:=S.U.natDegree/256
 have d:256*c<=S.U.natDegree:=by unfold c;omega
 by_cases s:R.card<=48*c
 ·omega
 have top:=f.top
 have k:c=S.U.natDegree/256:=rfl
 have E:S.e.natDegree<=c:=by omega
 have G:p.natDegree<=c:=by omega
 have v:=f.u4e x (by decide) c (by omega)
 obtain⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z:Fin 4×Fin 4×Fin (45*c+1)):F[X]:=
   h^z.1.val * S.U^z.2.1.val * (S.e^256)^(3-z.2.1.val) * X^z.2.2.val
 have J (z):GQ S 3 (3*S.ℓ) (3*c+(45*c)) (B z):=by
  have H:GQ S 3 0 (3*c) (h^z.1.val):=by
   have q:=(v.1.pow (3-z.1.val)).mul (v.2.pow z.1.val)
   have n:z.1.val<=3:=by omega
   rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel n] at q
   exact q
  have I:GQ S 0 (3*S.ℓ) 0 (S.U^z.2.1.val * (S.e^256)^(3-z.2.1.val)):=by
   have q:=(pu.pow z.2.1.val).mul (pv.pow (3-z.2.1.val))
   rw[mul_zero,mul_zero,zero_add,<-add_mul,show z.2.1.val+(3-z.2.1.val)=3 by omega,
     f.len] at q
   rw[f.len]
   exact q
  simpa only[B,add_zero,zero_add,<-mul_assoc] using ((H.mul I).shift z.2.2.val).raise
    (c':=3*c+(45*c)) (by omega)
 have m (z):(B z).natDegree<=24576+3*S.U.natDegree+(45*c):=by
  have A:(h^z.1.val).natDegree<=24576:=by rw[natDegree_pow,x];omega
  have D:(S.U^z.2.1.val * (S.e^256)^(3-z.2.1.val)).natDegree<=3*S.U.natDegree:=by
   apply natDegree_mul_le.trans
   rw[natDegree_pow,natDegree_pow,natDegree_pow]
   apply(Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree<=S.U.natDegree by omega)) _).trans
   rw[<-add_mul,show z.2.1.val+(3-z.2.1.val)=3 by omega]
  unfold B
  rw[mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add A D)) (by rw[natDegree_X_pow];omega))
 have b (w:Fin 4×Fin 4×Fin (45*c+1)->F) (nz:w≠0):
  (∑ z,C (w z)*B z)≠0:=by
  intro n
  let r (i:Fin 4) (j:Fin 4):F[X]:=row (fun t:Fin (45*c+1)=>w (i,j,t))
  have u:(∑ i,∑ j,r i j * h^i.val * S.U^j.val * (S.e^256)^(3-j.val))=0:=by
   rw[<-n,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   rw[Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw[Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have M:=ct7 (c:=c) f y (by omega) E G o r (fun _ _=>arF _) u
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t:Fin (45*c+1)=>w (i,j,t)) (M i j) t
 have g:(3*c+(45*c)+1)*15 < Fintype.card (Fin 4×Fin 4×Fin (45*c+1)):=by
   simp only[Fintype.card_prod,Fintype.card_fin]
   omega
 obtain⟨Q,qn,qd,jS⟩ := atq S B 3 (3*S.ℓ) (3*c+(45*c)) 15 _ J m b
    (by rw[f.len];decide) g
 have a:Pb S ((24576+3*S.U.natDegree+(45*c))/15):=⟨15,by decide,Q,qn,by omega,jS⟩
 have N:=aju a y
 omega
variable (η:BF64 →+* F)
lemma fSC [IsAlgClosed F] {R:Finset F} (f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
 (k:agz S R):
 3840*R.card<=6291456+813*S.U.natDegree \/
 (S.U.natDegree=256*S.e.natDegree+4096/\(S.U.natDegree=4096\/8192<=S.U.natDegree)) \/
 S.U.natDegree=256*S.e.natDegree+8192\/256*S.e.natDegree+16384<=S.U.natDegree:=by
 have t:=f.top
 have h:(linear η FY).natDegree=8192:=Kt η FY 13 unA.1 unA.2
 by_cases top:S.e.natDegree+64<=p.natDegree
 ·right;omega
 by_cases l:p.natDegree=S.e.natDegree+32
 ·right;omega
 by_cases c:p.natDegree=S.e.natDegree+16
 · by_cases d:0<S.e.natDegree/\S.e.natDegree<16
   · have g:IsCoprime p S.e:=by
       obtain⟨a,b,ab⟩:=f.red
       rw[f.ej] at ab
       refine⟨a,a*linear η FY+b,?_⟩
       linear_combination ab
     have q:=dDb f k h (i8B η f.en g d.1 d.2 c)
     left;omega
   right;omega
 left
 by_cases j:p.natDegree<S.e.natDegree+32
 · have q:=dDb f k h (iO6 η f.en j c)
   omega
 have q:=dDb f k h (iWt η f.en (by omega) (by omega))
 omega
end
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
def a9D (e r L:F[X]):Prop:=
 ∀ a b c d f g h i j k m n:F[X],
  a^256*e^2+b^256*r*e+c^256*r^2+
  d^256*L*e^2+f^256*L*r*e+g^256*L*r^2+
  h^256*L^2*e^2+i^256*L^2*r*e+j^256*L^2*r^2+
  k^256*L^3*e^2+m^256*L^3*r*e+n^256*L^3*r^2=0 ->
  a=0/\b=0/\c=0/\d=0/\f=0/\g=0/\h=0/\i=0/\j=0/\k=0/\m=0/\n=0
variable {L T N M U V W P Q R S E J K:F[X]} {i j k w:ℕ}
private lemma erP (e:L.natDegree=128) (dt:T.natDegree=64)
  (k:al7 L T U) (l:al7 L T V) (c:aCJ U P i) (d:aCJ V Q j)
  (h:i%64≠j%64) (f:P≠0) (g:Q≠0):P.natDegree≠Q.natDegree:=by
 have a:=k.b4p e dt (c.nz f)
 have b:=l.b4p e dt (d.nz g)
 rw[(c.2 (c.nz f)).2,(d.2 (d.nz g)).2]
 intro t
 apply h
 have p:=congrArg (fun v:ℕ=>v%64) t
 simpa only[Nat.add_mod _ i 64,Nat.add_mod _ j 64,a,b,zero_add,Nat.mod_mod] using p
private lemma iPa {k b c A B a:F[X]} {α β γ:ℕ}
  (e:L.natDegree=128) (dt:T.natDegree=64)
  (m:al7 L T k) (n:al7 L T b) (o:al7 L T c)
  (l:aCJ k A α) (f:aCJ b B β) (g:aCJ c a γ)
  (p:α%64≠β%64) (r:α%64≠γ%64) (s:β%64≠γ%64)
  (j:A+B+a=0):b=0/\c=0:=by
 have h:=dH3 (d:=(0:F[X]))
  (erP e dt m n l f p)
  (erP e dt m o l g r)
  (fun _ h=>False.elim (h rfl))
  (erP e dt n o f g s)
  (fun _ h=>False.elim (h rfl))
  (fun _ h=>False.elim (h rfl))
 have q:=h.1 (by rw[j,add_zero])
 exact⟨f.zz q.2.1,g.zz q.2.2.1⟩
private lemma a2A {j k m n a b d g H c u r e f:F[X]}
    (w:Param120 L T N j k m n)
    (y:afb a) (z:afb b) (J:afb d) (M:afb g)
    (x:afb H) (I:Mg c) (O:Mg u)
    (v:E≠0) (vn:V≠0) (wn:W≠0)
    (D:E.natDegree<V.natDegree+32)
    (G:2*E.natDegree<W.natDegree+32)
    (xy:(2*E.natDegree)%64≠(V.natDegree+E.natDegree)%64)
    (xz:(2*E.natDegree)%64≠W.natDegree%64)
    (yz:(V.natDegree+E.natDegree)%64≠W.natDegree%64)
    (S:R=V+(a*L+b*T+c)*E) (i:R^2=W+H*(V*E)+(d*L+g*T+u)*E^2)
    (P:al7 L T r) (A:al7 L T e) (s:al7 L T f)
    (o:r*E^2+e*R*E+f*R^2=0):r=0/\e=0/\f=0:=by
  have l:=A.add (s.scale x.p)
  obtain⟨u₁,p₁,h₁,l₁,a₁⟩:=cTN w y z l
  obtain⟨u₂,p₂,h₂,l₂,a₂⟩:=cTN w (bjb J x y) (bjb M x z) s
  have h:=((((P.add (A.scale I)).add (s.scale O)).add h₁).add h₂)
  have B:=(cvG (r+e*c+f*u+u₁+u₂)).mul (pow_ne_zero 2 v) (natDegree_pow E 2)
  rw[zero_add] at B
  have U:=dHh l₁ w.dn vn D _ v rfl
  have C:=dHh (Q:=E^2) l₂ w.dn wn (by rw[natDegree_pow];exact G) 1 one_ne_zero natDegree_one
  rw[mul_one,mul_one,add_zero] at C
  have t:=iPa w.dl w.dt h l s B U C xy xz yz (by
    linear_combination o-e*E*S-f*i-E^2*a₁-E^2*a₂)
  have q:e=0:=by simpa[t.2] using t.1
  exact⟨by simpa[q,t.2,v] using o,q,t.2⟩
lemma i8C [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (r:e≠0)
    (o:IsCoprime p e) (he:0<e.natDegree) (hi:e.natDegree<32)
    (i:p.natDegree=e.natDegree+16):
    a9D e (e*linear η FY+p) (linear η Ih):=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,H,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=aWp η
  let L:=linear η Ih
  let R:=e*linear η FY+p
  have l:L.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  have h:Param120 L T N j k m n:=⟨l,dt,dn,by rw[ej,natDegree_C],by rw[em,natDegree_C],
    by rw[en0,natDegree_C],pj,pk,pm,pn,ll,by rw[et,add_zero] at tt;exact tt⟩
  have e2:=natDegree_pow e 2
  let V:=e*V₀+p
  have nz:V₀≠0:=by intro z;rw[z,natDegree_zero] at dv0;omega
  have S:V.natDegree=e.natDegree+32:=by
    have k:=natDegree_mul r nz
    unfold V
    rw[natDegree_add_eq_left_of_natDegree_lt (by omega)]
    omega
  have E:V≠0:=by intro z;rw[z,natDegree_zero] at S;omega
  let f:=e^2*W₀+p^2-H*p*e
  have O:f.natDegree<=2*e.natDegree+32:=by
    unfold f
    have:=natDegree_pow p 2
    apply(natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  have U:=natDegree_mul E r
  obtain⟨B,J,dB,dJ,lw,ne,nu⟩:=bEQ f (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=f-B*(V*e)-J*e^2
  have nw:W.natDegree<=2*e.natDegree+32:=lw.trans O
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have pv:V=e*linear η afI+p:=by rw[<-eV]
  have pw:W=e^2*linear η ahb+p^2-C (η afc)*p*e-B*(V*e)-J*e^2:=by
    rw[<-eW,<-eh]
  have s:=ekh η he o dB dJ V W pv pw
  have wn:W≠0:=by intro wz;rw[wz,natDegree_zero] at s;omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold V L R
    rw[rr]
    ring
  have y:R^2=W+(H+B)*(V*e)+(d*L+g*T+(u+J))*e^2:=by
    unfold W f V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have v:Mg (H+B):=u2Q ph (u6g dB)
  have w:Mg (u+J):=u2Q pu (u6g dJ)
  have q:(H+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  intro A B C D G H I J K M P Q x
  obtain⟨px,hx⟩:=az8 A D I M l dt pj pk ll
  obtain⟨py,hy⟩:=az8 B G J P l dt pj pk ll
  obtain⟨pz,hz⟩:=az8 C H K Q l dt pj pk ll
  obtain⟨x0,y0,z0⟩:=a2A h ⟨pa,da⟩ ⟨pb,db⟩ ⟨pd,dd⟩ ⟨pg,dg⟩ ⟨v,q⟩ pc w
    r E wn (by omega) (by omega) (by omega) (by omega) (by omega) rv y px py pz
    (by unfold R L;linear_combination x)
  obtain⟨aa,dd,ii,mm⟩:=hx x0
  obtain⟨bb,gg,jj,pp⟩:=hy y0
  obtain⟨cc,hh,kk,qq⟩:=hz z0
  exact⟨aa,bb,cc,dd,gg,hh,ii,jj,kk,mm,pp,qq⟩
private lemma a9s (A B:F[X]) (c:0<B.natDegree):
    ∃ K:F[X],K.natDegree=0/\(A-K*B).natDegree<=A.natDegree/\(A-K*B).natDegree≠B.natDegree /\
       ((A-K*B)=A\/(A-K*B).natDegree<B.natDegree):=by
  by_cases a:A.natDegree=B.natDegree
  · let K:=C (A.leadingCoeff/B.leadingCoeff)
    have b:B≠0:=by intro e;rw[e,natDegree_zero] at c;omega
    have r:(A-K*B).coeff B.natDegree=0:=by
      unfold K
      rw[coeff_sub,coeff_C_mul,<-a,coeff_natDegree,a,coeff_natDegree,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr b),sub_self]
    have l:(A-K*B).natDegree<=A.natDegree:=
      (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le ..).trans a.ge))
    have n:(A-K*B).natDegree≠B.natDegree:=by
      intro h
      rw[<-h,coeff_natDegree,leadingCoeff_eq_zero] at r
      rw[r,natDegree_zero] at h
      omega
    exact⟨K,natDegree_C _,l,n,.inr (by omega)⟩
  exact⟨0,by simp,by simp,by simpa using a,Or.inl (by simp)⟩
private lemma hWA (η:BF64 →+* F) (A:F[X]) (d:A.natDegree=0):
    let P:=(linear η afI)^2-A*linear η apW
    P.natDegree<=32\/64<=P.natDegree:=by
  intro P
  by_cases h:P.natDegree<=32
  ·exact Or.inl h
  right
  have e:P≠0:=by intro c;rw[c,natDegree_zero] at h;omega
  have k:P.coeff P.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr e
  have f:(linear η afI)^2=linear η (Fq.sq afI):=by
    unfold linear;rw[lsq]
  have s:aa5 P:=by
    intro n b a
    unfold P at a
    rw[f,coeff_sub,eq_C_of_natDegree_eq_zero d,coeff_C_mul] at a
    by_cases x:(linear η (Fq.sq afI)).coeff n=0
    ·exact ueW η apW n b (by intro t;rw[x,t,mul_zero,sub_zero] at a;contradiction)
    exact ueW _ _ _ b x
  obtain⟨j,hj⟩:=s _ (by omega) k
  obtain l|l:=le_or_gt j 5
  · have:=Nat.pow_le_pow_right (by decide:0<2) l
    omega
  have:=Nat.pow_le_pow_right (by decide:0<2) (show 6<=j by omega)
  omega
private lemma ekU (η:BF64 →+* F) {e p K A B J:F[X]}
    (h:e≠0) (l:p.natDegree=e.natDegree+32)
    (k:K.natDegree=0) (a:A.natDegree=0) (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η afI+p-K*e)
    (w:W=e^2*linear η ahb+p^2-C (η afc)*p*e-A*(linear η apW*e^2)-B*(V*e)-J*e^2)
    (d:W.natDegree<2*e.natDegree+64) (q:V.natDegree<=e.natDegree):
    W.natDegree<=2*e.natDegree+32:=by
  let P:=(linear η afI)^2-A*linear η apW
  let R:=e^2*linear η ahb+(V+K*e)^2-C (η afc)*p*e-B*(V*e)-J*e^2
  have c:W=P*e^2+R:=by
    unfold P R
    rw[w,v,sub_add_cancel,add_pow_char _ _ 2]
    linear_combination -(linear η afI*e)^2*CharTwo.two_eq_zero (R:=F[X])
  have s:(linear η ahb).natDegree<=16:=ujC η ahb 4 (by decide)
  have r:=natDegree_pow e 2
  have f:(K*e).natDegree<=e.natDegree:=natDegree_mul_le.trans (by omega)
  have n:(V+K*e).natDegree<=e.natDegree:=(natDegree_add_le _ _).trans (max_le q f)
  have g:R.natDegree<=2*e.natDegree+32:=by
    unfold R
    refine(natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (natDegree_mul_le.trans (by omega)) ?_)) ?_)) ?_)) (natDegree_mul_le.trans (by omega)))
    ·rw[natDegree_pow];omega
    ·exact natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
    ·exact natDegree_mul_le.trans ((Nat.add_le_add le_rfl natDegree_mul_le).trans (by omega))
  rcases hWA η A a with x|x
  · change P.natDegree<=32 at x
    rw[c]
    exact(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) g)
  change 64<=P.natDegree at x
  have m:P≠0:=by intro t;rw[t,natDegree_zero] at x;omega
  have o:=natDegree_mul m (pow_ne_zero 2 h)
  rw[c,natDegree_add_eq_left_of_natDegree_lt (by omega)] at d
  omega
lemma f8w [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (v:e≠0)
    (l:IsCoprime p e) (he:0<e.natDegree) (hi:e.natDegree<16)
    (r:p.natDegree=e.natDegree+32):
    a9D e (e*linear η FY+p) (linear η Ih):=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,H,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=aWp η
  let L:=linear η Ih
  let R:=e*linear η FY+p
  have s:L.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  have o:Param120 L T N j k m n:=⟨s,dt,dn,by rw[ej,natDegree_C],by rw[em,natDegree_C],
    by rw[en0,natDegree_C],pj,pk,pm,pn,ll,by rw[et,add_zero] at tt;exact tt⟩
  have wt:=pow_ne_zero 2 v
  have e2:=natDegree_pow e 2
  obtain⟨K,dK,dv,nv,_⟩:=a9s (e*V₀+p) e he
  let V:=e*V₀+p-K*e
  change V.natDegree≠e.natDegree at nv
  have wc:V.natDegree<=e.natDegree+32:=
    dv.trans ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) r.le))
  have vn:V≠0:=by
    intro vz
    have E:e∣p:=⟨K-V₀,by unfold V at vz;linear_combination vz⟩
    have h:=l.isUnit_of_dvd' E (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit h
    omega
  have t0:T≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
  have td:=natDegree_mul t0 wt
  let f:=e^2*W₀+p^2-H*p*e
  have ds:f.natDegree<=2*e.natDegree+64:=by
    unfold f
    have:=natDegree_pow p 2
    apply(natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  obtain⟨A,dA,la,na,_⟩:=a9s f (T*e^2) (by omega)
  have y:(f-A*(T*e^2)).natDegree<2*e.natDegree+64:=by omega
  have wd:=natDegree_mul vn v
  obtain⟨B,J,dB,dJ,lw,ne,nu⟩:=bEQ (f-A*(T*e^2)) (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=f-A*(T*e^2)-B*(V*e)-J*e^2
  have nw:W.natDegree<2*e.natDegree+64:=lw.trans_lt y
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have wn:W≠0:=by
    intro wz
    have E:e∣p^2:=⟨-e*W₀+H*p+A*T*e+B*V+J*e,by unfold W f at wz;linear_combination wz⟩
    have h:=l.pow_left (m:=2)
    have:=natDegree_eq_zero_of_isUnit (h.isUnit_of_dvd' E (dvd_refl e))
    omega
  have pv:V=e*linear η afI+p-K*e:=by rw[<-eV]
  have pw:W=e^2*linear η ahb+p^2-C (η afc)*p*e-A*(linear η apW*e^2)-B*(V*e)-J*e^2:=by
    rw[<-eW,<-eh,<-eT]
  have rv:R=V+(a*L+b*T+(c+K))*e:=by
    unfold V L R
    rw[rr]
    ring
  have wb:R^2=W+(H+B)*(V*e)+(d*L+(g+A)*T+(u+J+H*K))*e^2:=by
    unfold W f V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have U:Mg (H+B):=u2Q ph (u6g dB)
  have S:Mg (g+A):=u2Q pg (u6g dA)
  have O:Mg (c+K):=u2Q pc (u6g dK)
  have i:Mg (u+J+H*K):=u2Q (u2Q pu (u6g dJ)) (ajX ph (u6g dK))
  have x:(H+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  have w:(g+A).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
  have lt:W.natDegree<V.natDegree+e.natDegree+64:=by
    by_cases q:V.natDegree<=e.natDegree
    ·have:=ekU η v r dK dA dB dJ V W pv pw nw q;omega
    omega
  intro A B C D G H I J K M P Q wa
  obtain⟨px,hx⟩:=az8 A D I M s dt pj pk ll
  obtain⟨py,hy⟩:=az8 B G J P s dt pj pk ll
  obtain⟨pz,hz⟩:=az8 C H K Q s dt pj pk ll
  obtain⟨x0,y0,z0⟩:=a2A o ⟨pa,da⟩ ⟨pb,db⟩ ⟨pd,dd⟩ ⟨S,w⟩ ⟨U,x⟩ O i
    v vn wn (by omega) (by omega) (by omega) (by omega) (by omega) rv wb px py pz
    (by unfold R L;linear_combination wa)
  obtain⟨aa,dd,ii,mm⟩:=hx x0
  obtain⟨bb,gg,jj,pp⟩:=hy y0
  obtain⟨cc,hh,kk,qq⟩:=hz z0
  exact⟨aa,bb,cc,dd,gg,hh,ii,jj,kk,mm,pp,qq⟩
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 5400
namespace ProximityPrize.SubmissionBinaryLower.DE.afz.sm
open Polynomial Fq uoI ujy
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
local notation (priority:=high) "X" => Polynomial.X
variable {S:Source F} {p h l:F[X]}
private def loc (w:Fin 3->Fin 4->F[X]) (e p h l:F[X]):F[X][X]:=
 ∑ i, ∑ j,step (w i j) * (C e*OX h + C p)^i.val * C e^(2-i.val) * OX l^j.val
private lemma ada {w:Fin 3->Fin 4->F[X]} {e:F[X]} {k d:ℕ}
 (c: ∀ i j,(w i j).natDegree<=k) (a:e.natDegree<=d) (b:p.natDegree<=d):
 (Bivariate.swap (loc w e p h l)).natDegree<=k+2*d:=by
 simp only[loc,map_sum,map_mul,map_add,map_pow,esQ,esP,Bivariate.swap_C]
 apply natDegree_sum_le_of_forall_le
 intro i _
 apply natDegree_sum_le_of_forall_le
 intro j _
 have m:(OX e * C h + OX p).natDegree<=d:=
  (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans
   (by rw[natDegree_C,add_zero];exact(aev e).trans a)) ((aev p).trans b))
 apply natDegree_mul_le.trans
 rw[natDegree_pow,natDegree_C,mul_zero,add_zero]
 apply natDegree_mul_le.trans
 rw[natDegree_pow]
 apply(Nat.add_le_add natDegree_mul_le (Nat.mul_le_mul_left _ ((aev e).trans a))).trans
 rw[natDegree_pow]
 apply(Nat.add_le_add_right (Nat.add_le_add ((bGx _).trans (c i j)) (Nat.mul_le_mul_left _ m)) _).trans
 rw[add_assoc,<-add_mul,show i.val+(2-i.val)=2 by omega]
private lemma cTy {A:Type} [CommRing A] (σ:F →+* A) (x y:A)
 (w:Fin 3->Fin 4->F[X]) (e p h l:F[X]):
 see σ y x (loc w e p h l) =
 ∑ i,∑ j,(w i j).eval₂ σ (x+y)*(e.eval₂ σ x*h.eval₂ σ y + p.eval₂ σ x)^i.val *
  (e.eval₂ σ x)^(2-i.val) * (l.eval₂ σ y)^j.val:=by
 simp only[loc,map_sum,map_mul,map_add,map_pow,ajZ,bO4,ats,add_comm]
private lemma cRL {w:Fin 3->Fin 4->F[X]} {H P:F[X]} (f:Frame S 256 8192 H l P) (m:S.J=h*S.e+p) (n:agF h)
 (g:(∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(3-j.val))=0)
 (x:F) (d:S.J.eval x=0/\S.U.eval x=0/\S.e.eval x≠0):
 X^256∣(loc w S.e p h l).map (evalRingHom x):=by
 let I:=Ideal.span ({(X:F[X])^256}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X] →+* A:=Ideal.Quotient.mk I
 rw[<- Ideal.mem_span_singleton,<-Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with N|s
 ·exact Subsingleton.elim _ _
 letI:Nontrivial A:=s
 let σ:F →+* A:=q.comp C
 let y:=q X
 let a:=σ x
 haveI:CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil:y^(2^8)=0:=by
  unfold y
  rw[<-map_pow]
  exact(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have b (t:F[X]):t.eval₂ σ a=σ (t.eval x):=eval₂_at_apply _ _
 have B:IsUnit (S.e.eval₂ σ a):=by rw[b];exact(isUnit_iff_ne_zero.mpr d.2.2).map σ
 have r:S.e.eval₂ σ a*h.eval₂ σ a=p.eval₂ σ a:=by
  have z:S.J.eval₂ σ a=0:=by rw[b,d.1,map_zero]
  rw[m,eval₂_add,eval₂_mul,mul_comm] at z
  simpa only[CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
 have o:S.e.eval₂ σ a*h.eval₂ σ y+p.eval₂ σ a=S.e.eval₂ σ a*h.eval₂ σ (a+y):=by
  rw[n A σ a y,<-r,mul_add,add_comm]
 have u:S.U.eval₂ σ (a+y)=l.eval₂ σ y * (S.e.eval₂ σ a)^256:=by
  have z:S.U.eval₂ σ a=0:=by rw[b,d.2.1,map_zero]
  rw[f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow] at z
  rw[f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.low A σ a y,
    show (256:ℕ)=2^8 by decide,axz σ a y 8 nil,axz σ a y 8 nil]
  linear_combination z
 have c:(q.comp (mapRingHom (evalRingHom x))) =
  (see σ y a):=by
  ext<;>simp[see,σ,a,y]
 change (q.comp (mapRingHom (evalRingHom x))) (loc w S.e p h l)=0
 rw[c]
 rw[cTy,o]
 apply(B.pow 768).mul_right_inj.mp
 rw[mul_zero]
 have k:=congrArg (eval₂RingHom σ (a+y)) g
 simp only[map_zero,map_sum,map_mul,map_pow,coe_eval₂RingHom,u,
   show (256:ℕ)=2^8 by decide,axz σ a y 8 nil] at k
 rw[<- mul_zero ((S.e.eval₂ σ a)^2),<-k]
 simp only[Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 rw[mul_pow,mul_pow]
 have G:=show i.val+(2-i.val)=2 by omega
 have M:=show j.val+(3-j.val)=3 by omega
 generalize (S.e.eval₂ σ a)=v
 have D:v^i.val * v^(2-i.val)=v^2:=by rw[<-pow_add,G]
 have E:(v^(2^8))^j.val * (v^(2^8))^(3-j.val)=v^768:=by rw[<-pow_add,M,<-pow_mul];rfl
 linear_combination (w i j).eval₂ σ (a+y)*(h.eval₂ σ (a+y))^i.val*(l.eval₂ σ y)^j.val *
   (v^768*D-v^2*E)
private def expand (e r L a b c d f g h i j k m n:F[X]):F[X][X]:=
 C (e^2)*OX a + C (r*e)*OX b + C (r^2)*OX c +
 C (L*e^2)*OX d + C (L*r*e)*OX f + C (L*r^2)*OX g +
 C (L^2*e^2)*OX h + C (L^2*r*e)*OX i + C (L^2*r^2)*OX j +
 C (L^3*e^2)*OX k + C (L^3*r*e)*OX m + C (L^3*r^2)*OX n
private lemma kill [PerfectRing F 2] {e r L:F[X]} (q:a9D e r L)
 (a b c d f g h i j k m n:F[X])
 (s:(X+C X)^256∣expand e r L a b c d f g h i j k m n):
 a=0/\b=0/\c=0/\d=0/\f=0/\g=0/\h=0/\i=0/\j=0/\k=0/\m=0/\n=0:=by
 have l (t:ℕ):
   residue 256 t a=0/\residue 256 t b=0/\residue 256 t c=0 /\
   residue 256 t d=0/\residue 256 t f=0/\residue 256 t g=0 /\
   residue 256 t h=0/\residue 256 t i=0/\residue 256 t j=0 /\
   residue 256 t k=0/\residue 256 t m=0/\residue 256 t n=0:=by
  have z:=fxL t s
  simp only[expand,eiZ,eval_add,fxK] at z
  obtain⟨a',ha⟩ := uq5 t a
  obtain⟨b',hb⟩ := uq5 t b
  obtain⟨c',hc⟩ := uq5 t c
  obtain⟨d',hd⟩ := uq5 t d
  obtain⟨f',hf⟩ := uq5 t f
  obtain⟨g',hg⟩ := uq5 t g
  obtain⟨h',hh⟩ := uq5 t h
  obtain⟨i',hi⟩ := uq5 t i
  obtain⟨j',hj⟩ := uq5 t j
  obtain⟨k',hk⟩ := uq5 t k
  obtain⟨m',hm⟩ := uq5 t m
  obtain⟨n',hn⟩ := uq5 t n
  rw[ha,hb,hc,hd,hf,hg,hh,hi,hj,hk,hm,hn] at z ⊢
  obtain⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := q a' b' c' d' f' g' h' i' j' k' m' n' (by
   apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
   linear_combination z)
  simp
 have o (v:F[X]) (z: ∀ t,residue 256 t v=0):v=0:=by
  ext n
  simpa using congrArg (fun p:F[X]=>p.coeff n) (z (n%256))
 exact⟨o a (fun t=>(l t).1),
   o b (fun t=>(l t).2.1),
   o c (fun t=>(l t).2.2.1),
   o d (fun t=>(l t).2.2.2.1),
   o f (fun t=>(l t).2.2.2.2.1),
   o g (fun t=>(l t).2.2.2.2.2.1),
   o h (fun t=>(l t).2.2.2.2.2.2.1),
   o i (fun t=>(l t).2.2.2.2.2.2.2.1),
   o j (fun t=>(l t).2.2.2.2.2.2.2.2.1),
   o k (fun t=>(l t).2.2.2.2.2.2.2.2.2.1),
   o m (fun t=>(l t).2.2.2.2.2.2.2.2.2.2.1),
   o n (fun t=>(l t).2.2.2.2.2.2.2.2.2.2.2)⟩
private lemma ident {e:F[X]} (w:Fin 3->Fin 4->F[X]) (d:agF h) (f:agF l):
 taylorAlgHom X (loc w e p h l) =
 expand e (e*h+p) l
  (w 0 0+w 0 1*l+w 0 2*l^2+w 0 3*l^3+w 1 0*h+w 1 1*h*l+w 1 2*h*l^2+w 1 3*h*l^3+w 2 0*h^2+w 2 1*h^2*l+w 2 2*h^2*l^2+w 2 3*h^2*l^3) (w 1 0+w 1 1*l+w 1 2*l^2+w 1 3*l^3) (w 2 0+w 2 1*l+w 2 2*l^2+w 2 3*l^3)
  (w 0 1+w 0 3*l^2+w 1 1*h+w 1 3*h*l^2+w 2 1*h^2+w 2 3*h^2*l^2) (w 1 1+w 1 3*l^2) (w 2 1+w 2 3*l^2)
  (w 0 2+w 0 3*l+w 1 2*h+w 1 3*h*l+w 2 2*h^2+w 2 3*h^2*l) (w 1 2+w 1 3*l) (w 2 2+w 2 3*l)
  (w 0 3+w 1 3*h+w 2 3*h^2) (w 1 3) (w 2 3):=by
 have c (v:F[X]):taylorAlgHom X (C v)=C v:=taylor_C _ _
 simp only[loc,map_sum,map_mul,map_add,map_pow,c,fyE,aUZ _ d,aUZ _ f,
   Fin.sum_univ_three,Fin.sum_univ_four,show (3:Fin 4).val=3 by rfl,Fin.val_zero,Fin.val_one,Fin.val_two,Nat.sub_zero,
   show (2:ℕ)-1=1 by decide,Nat.sub_self,pow_zero,pow_one,mul_one]
 simp only[expand,OX,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
   show ∀ a b:F[X][X],(a+b)^3=(a^2+b^2)*(a+b) from fun a b=>by rw[pow_succ,add_pow_char _ _ 2],
   add_pow_char _ _ 2]
 ring_nf
 simp only[CharTwo.two_eq_zero,mul_zero,add_zero,zero_add]
private lemma ct7 [PerfectRing F 2] {c:ℕ} {R:Finset F} {H P:F[X]} (f:Frame S 256 8192 H l P) (C:S.J=h*S.e+p) (o:agF h)
 (E:agz S R) (EV:22*c+2*c < R.card) (r:S.e.natDegree<=c) (A:p.natDegree<=c)
 (k:a9D S.e (S.e*h+p) l)
 (w:Fin 3->Fin 4->F[X]) (B: ∀ i j,(w i j).natDegree<=22*c)
 (m:(∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(3-j.val))=0):
 ∀ i j,w i j=0:=by
 have n:=erN (loc w S.e p h l) ((ada B r A).trans_lt EV)
  (fun x D=>cRL f C o m x (E _ D))
 rw[ident w o f.low] at n
 obtain⟨a,b,c,d,u,v,g,i,j,q,y,z⟩ := kill k _ _ _ _ _ _ _ _ _ _ _ _ n
 simp only[y,z,zero_mul,add_zero] at u v i j q
 simp only[u,v,i,j,y,z,q,zero_mul,add_zero] at b c d g
 simp only[u,v,i,j,y,z,q,b,c,d,g,zero_mul,add_zero] at a
 intro s t
 fin_cases s<;>fin_cases t<;>first | exact a | exact b | exact c | exact d | exact u | exact v | exact g | exact i | exact j | exact q | exact y | exact z
lemma cxv [PerfectRing F 2] {R:Finset F} (f:Frame S 256 8192 h l p)
 (y:agz S R) (x:h.natDegree=8192)
 (o:a9D S.e (S.e*h+p) l):
 11 * R.card<=16384 + 3 * S.U.natDegree + 22*(S.U.natDegree/256):=by
 let c:=S.U.natDegree/256
 have d:256*c<=S.U.natDegree:=by unfold c;omega
 by_cases s:R.card<=24*c
 ·omega
 have top:=f.top
 have k:c=S.U.natDegree/256:=rfl
 have E:S.e.natDegree<=c:=by omega
 have G:p.natDegree<=c:=by omega
 have v:=f.u4e x (by decide) c (by omega)
 obtain⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z:Fin 3×Fin 4×Fin (22*c+1)):F[X]:=
   h^z.1.val * S.U^z.2.1.val * (S.e^256)^(3-z.2.1.val) * X^z.2.2.val
 have J (z):GQ S 2 (3*S.ℓ) (2*c+(22*c)) (B z):=by
  have H:GQ S 2 0 (2*c) (h^z.1.val):=by
   have q:=(v.1.pow (2-z.1.val)).mul (v.2.pow z.1.val)
   have n:z.1.val<=2:=by omega
   rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel n] at q
   exact q
  have I:GQ S 0 (3*S.ℓ) 0 (S.U^z.2.1.val * (S.e^256)^(3-z.2.1.val)):=by
   have q:=(pu.pow z.2.1.val).mul (pv.pow (3-z.2.1.val))
   rw[mul_zero,mul_zero,zero_add,<-add_mul,show z.2.1.val+(3-z.2.1.val)=3 by omega,
     f.len] at q
   rw[f.len]
   exact q
  simpa only[B,add_zero,zero_add,<-mul_assoc] using ((H.mul I).shift z.2.2.val).raise
    (c':=2*c+(22*c)) (by omega)
 have m (z):(B z).natDegree<=16384+3*S.U.natDegree+(22*c):=by
  have A:(h^z.1.val).natDegree<=16384:=by rw[natDegree_pow,x];omega
  have D:(S.U^z.2.1.val * (S.e^256)^(3-z.2.1.val)).natDegree<=3*S.U.natDegree:=by
   apply natDegree_mul_le.trans
   rw[natDegree_pow,natDegree_pow,natDegree_pow]
   apply(Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree<=S.U.natDegree by omega)) _).trans
   rw[<-add_mul,show z.2.1.val+(3-z.2.1.val)=3 by omega]
  unfold B
  rw[mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add A D)) (by rw[natDegree_X_pow];omega))
 have b (w:Fin 3×Fin 4×Fin (22*c+1)->F) (nz:w≠0):
  (∑ z,C (w z)*B z)≠0:=by
  intro n
  let r (i:Fin 3) (j:Fin 4):F[X]:=row (fun t:Fin (22*c+1)=>w (i,j,t))
  have u:(∑ i,∑ j,r i j * h^i.val * S.U^j.val * (S.e^256)^(3-j.val))=0:=by
   rw[<-n,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   rw[Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw[Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have M:=ct7 (c:=c) f f.ej f.high y (by omega) E G o r (fun _ _=>arF _) u
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t:Fin (22*c+1)=>w (i,j,t)) (M i j) t
 have g:(2*c+(22*c)+1)*11 < Fintype.card (Fin 3×Fin 4×Fin (22*c+1)):=by
   simp only[Fintype.card_prod,Fintype.card_fin]
   omega
 obtain⟨Q,qn,qd,jS⟩ := atq S B 2 (3*S.ℓ) (2*c+(22*c)) 11 _ J m b
    (by rw[f.len];decide) g
 have a:Pb S ((16384+3*S.U.natDegree+(22*c))/11):=⟨11,by decide,Q,qn,by omega,jS⟩
 have N:=aju a y
 omega
lemma iIj [PerfectRing F 2] {R:Finset F} {H P:F[X]}
 (f:Frame S 256 8192 H l P) (N:S.J=h*S.e+p) (O:agF h)
 (T:agz S R) (dh:h.natDegree=8192)
 (u:P.natDegree=S.e.natDegree+32)
 (m:p.natDegree<=S.e.natDegree+29)
 (E:a9D S.e (S.e*h+p) l):
 2816 * R.card + 105984<=4194304 + 790 * S.U.natDegree:=by
 let c:=P.natDegree
 have dc:c=S.e.natDegree+32:=u
 have top:=f.top
 have n:S.U.natDegree=256*c:=by unfold c;omega
 by_cases I:R.card<=24*c
 ·omega
 have e0:GQ S 1 0 S.e.natDegree (1:F[X]):=by
    refine⟨OX S.e,aev S.e,?_⟩
    intro A _ _ σ x y nil v hU he
    rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 have e1:GQ S 1 0 (S.e.natDegree+29) h:=by
    refine⟨OX S.e * C h-OX p, ?_, ?_⟩
    · apply(natDegree_sub_le _ _).trans
      apply max_le _ ((aev p).trans m)
      apply natDegree_mul_le.trans
      rw[natDegree_C,add_zero]
      exact(aev S.e).trans (by omega)
    intro A _ _ σ x y nil v hU he
    rw[N,eval₂_add,eval₂_mul] at v
    simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
    change S.e.eval₂ σ x * (h.eval₂ σ (x + y))=_
    rw[O A σ x y]
    linear_combination v
 obtain⟨_,_,pu,pv⟩ := f.pack le_rfl
 let d:=22*c-414
 let k (i:Fin 3):=d+(2-i.val)*29
 let a:=2*S.e.natDegree+58+d
 have G(i:Fin 3):k i<=22*c:=by unfold k d;omega
 let B (z:Σ i:Fin 3,Fin 4×Fin (k i+1)):F[X]:=
   h^z.1.val * S.U^z.2.1.val * (S.e^256)^(3-z.2.1.val) * X^z.2.2.val
 have pk (z):GQ S 2 (3*S.ℓ) a (B z):=by
  have p1:GQ S 2 0 (2*S.e.natDegree+z.1.val*29) (h^z.1.val):=by
   have q:=(e0.pow (2-z.1.val)).mul (e1.pow z.1.val)
   have D:z.1.val<=2:=by omega
   rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    mul_add,<-add_assoc,<- add_mul,Nat.sub_add_cancel D] at q
   exact q
  have p2:GQ S 0 (3*S.ℓ) 0 (S.U^z.2.1.val * (S.e^256)^(3-z.2.1.val)):=by
   have q:=(pu.pow z.2.1.val).mul (pv.pow (3-z.2.1.val))
   rw[mul_zero,mul_zero,zero_add,<-add_mul,show z.2.1.val+(3-z.2.1.val)=3 by omega,
     f.len] at q
   rw[f.len]
   exact q
  simpa only[B,add_zero,zero_add,<-mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
    (c':=a) (by have t:=z.2.2.isLt;unfold k at t;unfold a;omega)
 have s (z):(B z).natDegree<=16384+3*S.U.natDegree+d:=by
  have W:(h^z.1.val).natDegree=8192*z.1.val:=by rw[natDegree_pow,dh,mul_comm]
  have d2:(S.U^z.2.1.val * (S.e^256)^(3-z.2.1.val)).natDegree<=3*S.U.natDegree:=by
   apply natDegree_mul_le.trans
   rw[natDegree_pow,natDegree_pow,natDegree_pow]
   apply(Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree<=S.U.natDegree by omega)) _).trans
   rw[<-add_mul,show z.2.1.val+(3-z.2.1.val)=3 by omega]
  unfold B
  rw[mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  have t:=z.2.2.isLt
  unfold k at t
  exact(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add W.le d2)) (natDegree_X_pow _).le)).trans (by omega)
 have g (w:(Σ i:Fin 3,Fin 4×Fin (k i+1))->F) (nz:w≠0):
  (∑ z,C (w z)*B z)≠0:=by
  intro D
  let r (i:Fin 3) (j:Fin 4):F[X]:=row (fun t:Fin (k i+1)=>w ⟨i,j,t⟩)
  have M:(∑ i,∑ j,r i j * h^i.val * S.U^j.val * (S.e^256)^(3-j.val))=0:=by
   rw[<-D,Fintype.sum_sigma]
   apply Finset.sum_congr rfl
   intro i _
   rw[Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw[Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have zr:=ct7 (c:=c) f N O T (by omega) (by omega) (by omega) E r (fun i _=>(arF _).trans (G i)) M
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t:Fin (k i+1)=>w ⟨i,j,t⟩) (zr i j) t
 have o:(a+1)*11 < Fintype.card (Σ i:Fin 3,Fin 4×Fin (k i+1)):=by
   simp only[Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Fin.sum_univ_three,k,
     show (0:Fin 3).val=0 by rfl,show (1:Fin 3).val=1 by rfl,show (2:Fin 3).val=2 by rfl]
   unfold a d
   omega
 obtain⟨Q,qn,qd,jS⟩ := atq S B 2 (3*S.ℓ) a 11 _ pk s g
    (by rw[f.len];decide) o
 have b:Pb S ((16384+3*S.U.natDegree+d)/11):=⟨11,by decide,Q,qn,by omega,jS⟩
 have V:=aju b T
 unfold d at V
 omega
variable (η:BF64 →+* F)
lemma iKL [IsAlgClosed F] {R:Finset F} (f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
 (m:agz S R)
 (d:S.U.natDegree=256*S.e.natDegree+4096\/S.U.natDegree=256*S.e.natDegree+8192)
 (k:0<S.e.natDegree) (n:S.U.natDegree<12288):
 2816*R.card<=4194304+790*S.U.natDegree:=by
 have t:=f.top
 have l:(linear η FY).natDegree=8192:=Kt η FY 13 unA.1 unA.2
 have c:IsCoprime p S.e:=by
  obtain⟨a,b,ab⟩:=f.red
  rw[f.ej] at ab
  refine⟨a,a*linear η FY+b,?_⟩
  linear_combination ab
 have g:a9D S.e (S.e*linear η FY+p) (linear η Ih):=by
  rcases d with h|h
  ·exact i8C η f.en c k (by omega) (by omega)
  ·exact f8w η f.en c k (by omega) (by omega)
 have j:=cxv f m l g
 omega
end
end ProximityPrize.SubmissionBinaryLower.DE.afz.sm
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace aAk
abbrev Row:=Fin 7->BF64
abbrev Mat:=Fin 8->Row
abbrev Col:=Fin 8->BF64
def top (i:Fin 8):Row:=
 ![Gg (Fq.sq Ih) (8+i.val),Gg (Fq.sq FY) (8+i.val),Gg FY (8+i.val),0,0,0,0]
def bot (i:Fin 8):Row:=
 ![0,0,0,(Gg (Fq.sq FY) i.val)^256,(Gg (Fq.sq Ih) i.val)^256,
  (Gg FY i.val)^256,(Gg Ih i.val)^256]
def prev:Mat:=Fin.cases (fun _=>0) (fun i j=>(top i.castSucc j + bot i.castSucc j)^2)
def pull (v:Col) (m:Mat):Row:=fun i=>∑ j,v j*m j i
def mix (k:BF64) (a b:Row):Row:=fun i=>k*a i+b i
def zero:Row:=fun _=>0
def goal:Row:=![1,0,0,0,0,0,0]
def evalR (η:BF64 →+* F) (x:Fin 7->F) (r:Row):F:=∑ i,η (r i)*x i
def Van (η:BF64 →+* F) (x:Fin 7->F) (r:Row):Prop:=evalR η x r=0
variable {η:BF64 →+* F} {x:Fin 7->F} {r t:Row}
lemma vn:Van η x zero:=by simp[Van,evalR,zero]
lemma vm (k:BF64) (a:Van η x r) (b:Van η x t):Van η x (mix k r t):=by
 unfold Van evalR at *
 simp only[mix,map_add,map_mul,add_mul,mul_assoc,Finset.sum_add_distrib,<- Finset.mul_sum,a,b,mul_zero,add_zero]
def Law (η:BF64 →+* F) (x:Fin 7->F) (a b:F):Prop:=
 ∀ i:Fin 8,evalR η (fun j=>x j^2) (prev i)=a*evalR η x (top i)+b*evalR η x (bot i)
private lemma erf (η:BF64 →+* F) (x:Fin 7->F) (r:Col) (m:Mat):
 evalR η x (pull r m)=∑ i,η (r i)*evalR η x (m i):=by
 simp only[evalR,pull,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
 exact Finset.sum_comm
private lemma step {a b:F} (e:Law η x a b) (v:Col) (w z r:Row)
 (h:∀ j,pull v top j=w j/\pull v bot j=z j/\pull v prev j=r j^2)
 (g:Van η x w) (k:Van η x z):Van η x r:=by
 have f:(evalR η x r)^2=evalR η (fun j=>x j^2) (pull v prev):=by
  unfold evalR
  rw[sum_pow_char]
  exact Finset.sum_congr rfl fun j _=>by rw[(h j).2.2,map_pow,mul_pow]
 apply(pow_eq_zero_iff (by decide:(2:ℕ)≠0)).mp
 rw[f,erf]
 have c:=g;have d:=k
 unfold Van at c d
 rw[<- show pull v top=w from funext (fun j=>(h j).1),erf] at c
 rw[<- show pull v bot=z from funext (fun j=>(h j).2.1),erf] at d
 simp_rw[e _,mul_add,mul_left_comm (η (v _)) a,mul_left_comm (η (v _)) b]
 rw[Finset.sum_add_distrib,<- Finset.mul_sum,<- Finset.mul_sum,c,d,mul_zero,mul_zero,add_zero]
def r0:Row:=![1,0,0,1,0,0,0]
def r1:Row:=![0,0,0,iU 6719361696195628519,iU 4640647560743651991,iU 10046333881028348734,iU 14434221349228961904]
def r2:Row:=![iU 7776197863422579552,iU 14480558943823372572,0,iU 12876930601730606232,iU 11459897266769313736,iU 10372454364493490346,iU 16878063086887445644]
def r3:Row:=![0,1,0,iU 13966579699688875611,iU 7506195669718952380,iU 16336333877416100037,iU 234580357044431820]
def r4:Row:=![iU 3884642786391955301,iU 3925241565479859556,0,iU 13373629613646327412,iU 17818898398239978046,iU 1451471451424882350,iU 1855118521555295684]
def r5:Row:=![iU 3649571110119911715,iU 12282755852638079628,iU 12274763436230680765,iU 10110741812763487389,iU 17307402761092882300,iU 15615801462046796870,iU 1047521726222288944]
def r6:Row:=![iU 12228614036943267864,iU 1361302843808001250,iU 13761054859032840076,iU 6465835359994121592,iU 8115916673970560366,iU 2885467737578919958,iU 6000510966473964134]
def iLW:Mat:=![![iU 2927571725181025902,iU 15602645750351760181,iU 7143937695300394226,0,0,0,0],
 ![0,iU 10193398186043413672,iU 4990726079222186732,0,0,0,0],
 ![0,iU 11578650651619446560,iU 11060270376076309754,0,0,0,0],
 ![0,iU 11082109901165224450,iU 1950452029663107071,0,0,0,0],
 ![0,iU 644677884509234062,iU 840203972272512263,0,0,0,0],
 ![0,iU 4824954489184847634,1,0,0,0,0],
 ![0,1,0,0,0,0,0],
 ![0,0,0,0,0,0,0]]
def iLV:Mat:=![![0,0,0,0,0,iU 16505615542411941983,iU 14155681268398310042],
 ![0,0,0,iU 6465835359994121592,iU 8115916673970560366,iU 2605943247650469149,iU 4768093570961159398],
 ![0,0,0,iU 3017810787958839846,iU 13000836206234189512,iU 6281003321732852859,iU 15777439607717336542],
 ![0,0,0,iU 12666161745327777090,iU 7831200048784138402,iU 92055202510182831,iU 11588649885549773853],
 ![0,0,0,iU 21287126141302165,iU 17893692436099738556,iU 14619036158785730155,iU 469314416085789630],
 ![0,0,0,iU 7182709371767623448,iU 4674332290050835599,iU 8715049325907750616,iU 2514096946056628260],
 ![0,0,0,iU 13966579699688875611,iU 7506195669718952380,iU 16336333877416100037,iU 234580357044431820],
 ![0,0,0,iU 6719361696195628519,iU 4640647560743651991,iU 10046333881028348734,iU 14434221349228961904]]
def iEt:Mat:=![![0,0,0,0,0,0,0],
 ![iU 7752938063327597967,iU 4451690038215092448,iU 10193398186043413672,0,0,iU 6465835359994121592,iU 8115916673970560366],
 ![0,iU 9456366901015734698,iU 11578650651619446560,iU 16851890254278694235,iU 14358293961445368456,iU 3017810787958839846,iU 13000836206234189512],
 ![0,iU 18254965420506210029,iU 11082109901165224450,iU 7964994287021530980,iU 16349367852615466417,iU 12666161745327777090,iU 7831200048784138402],
 ![0,iU 14757212915094548533,iU 644677884509234062,iU 18104793562557845593,iU 10265668705890026344,iU 21287126141302165,iU 17893692436099738556],
 ![0,iU 6239528568338144328,iU 4824954489184847634,iU 1158801357668843734,iU 329038158298121174,iU 7182709371767623448,iU 4674332290050835599],
 ![0,iU 11631134180490856360,1,iU 15663706472983108935,iU 17677522778796951353,iU 13966579699688875611,iU 7506195669718952380],
 ![0,1,0,iU 8163178342325444975,iU 16037440210277642832,iU 6719361696195628519,iU 4640647560743651991]]
private def f2G (v:Col) (m:Mat):Row:=fun i=>∑ j,Ts.apU (v j) (m j i)
private def gak (k:BF64) (a b:Row):Row:=fun i=>Ts.apU k (a i)+b i
private lemma cRP:pull=f2G:=by
 funext v m i
 simp only[pull,f2G,Ts.aqJ]
private lemma cvK:mix=gak:=by
 funext k a b i
 simp only[mix,gak,Ts.aqJ]
private lemma erc (x:BF64):x^256=Ts.a2i x 8:=(Ts.ctf x 8).symm
private lemma ct:top=iLW:=by funext i j;revert i j;decide +kernel
private lemma cb:bot=iLV:=by
 funext i j
 simp only[bot,erc]
 revert i j
 decide +kernel
private lemma cp:prev=iEt:=by
 unfold prev
 rw[ct,cb]
 simp only[Ts.aAU]
 funext i j
 revert i j
 decide +kernel
lemma kjB:bot 7=r1:=by rw[cb];funext i;revert i;decide +kernel
def v2:Col:=![0,iU 16962635573076432912,iU 10909818300179247183,iU 3035543162175741986,iU 14574056997599152051,iU 17441883585594176955,1,0]
def w2:Row:=zero
def z2:Row:=(mix (iU 15311761643798034483) r1 zero)
private lemma jUW:∀ j,pull v2 top j=w2 j/\pull v2 bot j=z2 j/\pull v2 prev j=r2 j^2:=by
 rw[ct,cb,cp,cRP]
 simp only[w2,z2,cvK,Ts.aAU]
 decide +kernel
def v3:Col:=![0,0,0,0,0,0,0,1]
def w3:Row:=zero
def z3:Row:=(mix (1) r1 zero)
private lemma jUX:∀ j,pull v3 top j=w3 j/\pull v3 bot j=z3 j/\pull v3 prev j=r3 j^2:=by
 rw[ct,cb,cp,cRP]
 simp only[w3,z3,cvK,Ts.aAU]
 decide +kernel
def v4:Col:=![0,iU 15716943471055296569,iU 1026742908958646377,iU 435797688858527778,iU 2732311501597931030,1,0,0]
def w4:Row:=zero
def z4:Row:=(mix (iU 9450521511658441364) r3 (mix (iU 10319565797646064699) r2 (mix (iU 4189427109146626880) r1 (mix (iU 2882462602436024747) r0 zero))))
private lemma jUY:∀ j,pull v4 top j=w4 j/\pull v4 bot j=z4 j/\pull v4 prev j=r4 j^2:=by
 rw[ct,cb,cp,cRP]
 simp only[w4,z4,cvK,Ts.aAU]
 decide +kernel
def v5:Col:=![iU 34441685763334877,iU 12618226571624554976,iU 14036598123987136728,1,0,0,0,0]
def w5:Row:=(mix (iU 4326519970470961671) r4 (mix (iU 9774642398969608923) r3 (mix (iU 4030876845814753577) r2 (mix (iU 17876077472858899324) r1 (mix (iU 11180083526105613505) r0 zero)))))
def z5:Row:=(mix (iU 6495800652952691186) r4 (mix (iU 5203261959549697275) r3 (mix (iU 6413210533170211387) r2 (mix (iU 14440502688474309572) r1 (mix (iU 16865558013011156590) r0 zero)))))
private lemma jUZ:∀ j,pull v5 top j=w5 j/\pull v5 bot j=z5 j/\pull v5 prev j=r5 j^2:=by
 rw[ct,cb,cp,cRP]
 simp only[w5,z5,cvK,Ts.aAU]
 decide +kernel
def v6:Col:=![iU 6287346482280375660,iU 11176945380438996641,1,0,0,0,0,0]
def w6:Row:=(mix (iU 15763897334858546825) r5 (mix (iU 4932487567127750845) r4 (mix (iU 14578651445336496199) r3 (mix (iU 14826905745256671780) r2 (mix (iU 5486748517262670429) r1 (mix (iU 6233129279179250887) r0 zero))))))
def z6:Row:=(mix (iU 1427175477471654276) r4 (mix (iU 17786933692052312661) r3 (mix (iU 15402226087617602162) r2 (mix (iU 9963541029481551991) r1 (mix (iU 10293325616689945882) r0 zero)))))
private lemma jU0:∀ j,pull v6 top j=w6 j/\pull v6 bot j=z6 j/\pull v6 prev j=r6 j^2:=by
 rw[ct,cb,cp,cRP]
 simp only[w6,z6,cvK,Ts.aAU]
 decide +kernel
private lemma last:goal=(mix (iU 9272662394831689876) r6 (mix (iU 12345721153718639335) r5 (mix (iU 17865600908234715745) r4 (mix (iU 8648174043105880034) r3 (mix (iU 2937084805402960357) r2 (mix (iU 16174884314898441753) r1 (mix (iU 10831786027655493075) r0 zero))))))):=by rw[cvK];funext i;revert i;decide +kernel
lemma ban {a b:F} (c:Law η x a b) (h0:Van η x r0) (h1:Van η x (bot 7)):Van η x goal:=by
 rw[kjB] at h1
 have d:=step c v2 w2 z2 r2 jUW vn (vm (iU 15311761643798034483) h1 vn)
 have e:=step c v3 w3 z3 r3 jUX vn (vm (1) h1 vn)
 have f:=step c v4 w4 z4 r4 jUY vn (vm (iU 9450521511658441364) e (vm (iU 10319565797646064699) d (vm (iU 4189427109146626880) h1 (vm (iU 2882462602436024747) h0 vn))))
 have g:=step c v5 w5 z5 r5 jUZ (vm (iU 4326519970470961671) f (vm (iU 9774642398969608923) e (vm (iU 4030876845814753577) d (vm (iU 17876077472858899324) h1 (vm (iU 11180083526105613505) h0 vn))))) (vm (iU 6495800652952691186) f (vm (iU 5203261959549697275) e (vm (iU 6413210533170211387) d (vm (iU 14440502688474309572) h1 (vm (iU 16865558013011156590) h0 vn)))))
 have h:=step c v6 w6 z6 r6 jU0 (vm (iU 15763897334858546825) g (vm (iU 4932487567127750845) f (vm (iU 14578651445336496199) e (vm (iU 14826905745256671780) d (vm (iU 5486748517262670429) h1 (vm (iU 6233129279179250887) h0 vn)))))) (vm (iU 1427175477471654276) f (vm (iU 17786933692052312661) e (vm (iU 15402226087617602162) d (vm (iU 9963541029481551991) h1 (vm (iU 10293325616689945882) h0 vn)))))
 rw[last]
 exact(vm (iU 9272662394831689876) h (vm (iU 12345721153718639335) g (vm (iU 17865600908234715745) f (vm (iU 8648174043105880034) e (vm (iU 2937084805402960357) d (vm (iU 16174884314898441753) h1 (vm (iU 10831786027655493075) h0 vn)))))))
end aAk
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace aAk
noncomputable section
def coV (a b c:F):Fin 7->F:=![1,a⁻¹,b*a⁻¹,1,a^256,b^256,c^256]
def aG3 (η:BF64 →+* F) (a b c:F):F[X]:=
 (linear η FY)^2+C b*linear η FY+C a*(linear η Ih)^2+C c*linear η Ih
def aOd (p:F[X]) (b:F):F[X]:=p^2+C b*p
private lemma cq (η:BF64 →+* F) (a b c:F) (i:ℕ):
 (aG3 η a b c).coeff (2^i)=η (Gg (Fq.sq FY) i)+b*η (Gg FY i)+
 a*η (Gg (Fq.sq Ih) i)+c*η (Gg Ih i):=by
 have d (l:List BF64):(linear η l)^2=linear η (Fq.sq l):=by unfold linear;rw[lsq]
 simp only[aG3,coeff_add,coeff_C_mul,d,uek]
lemma high (η:BF64 →+* F) {a:F} (b c:F) (d:a≠0) (i:Fin 8):
 evalR η (coV a b c) (top i)=a⁻¹*(aG3 η a b c).coeff (2^(8+i.val)):=by
 have z:Gg Ih (8+i.val)=0:=by revert i;decide +kernel
 rw[cq,z,map_zero]
 simp[evalR,Fin.sum_univ_succ,top,coV]
 field_simp
<;>ring
lemma low (η:BF64 →+* F) (a b c:F) (i:Fin 8):
 evalR η (coV a b c) (bot i)=((aG3 η a b c).coeff (2^i.val))^256:=by
 have d (u v:F):(u+v)^256=u^256+v^256:=add_pow_char_pow _ _ 2 8
 rw[cq]
 simp only[d,mul_pow]
 simp[evalR,Fin.sum_univ_succ,bot,coV]
<;>ring
private lemma dHy (p:F[X]) (i:ℕ):
 (p^256).coeff (2^(8+i))=(p.coeff (2^i))^256:=by
 rw[add_comm 8 i,pow_add]
 rw[show (256:ℕ)=2^8 by decide]
 rw[<-map_iterateFrobenius_expand 2,coeff_map,coeff_expand_mul (by positivity),iterateFrobenius_def]
private lemma dDk (p:F[X]) (i:Fin 8):
 (p^256).coeff (2^i.val)=0:=by
 by_contra a
 rw[show (256:ℕ)=2^8 by decide] at a
 obtain⟨u,d,_⟩:=uiL p 8 _ a
 have t:2^i.val<(256:ℕ):=by revert d a;exact fun _ _=>Nat.pow_lt_pow_right (by decide) i.isLt
 have h:0<2^i.val:=by positivity
 omega
lemma Xd (η:BF64 →+* F) (x:Fin 7->F) (i:Fin 7):
 evalR η (fun j=>x j^2) (prev i.succ)=
 (evalR η x (top i.castSucc)+evalR η x (bot i.castSucc))^2:=by
 simp only[evalR,prev,Fin.cases_succ,map_pow,map_add,add_pow_char _ _ 2,
  add_mul,Finset.sum_add_distrib,sum_pow_char,mul_pow]
lemma eBE (η:BF64 →+* F) (p:F[X]) {a b c:F} (m:a≠0)
 (w:p.natDegree<=32)
 (l:aG3 η a b c=aOd p b+C a*(p^256)^2+C c*p^256):False:=by
 have j:(aOd p b).natDegree<=64:=(natDegree_add_le _ _).trans
   (max_le (by rw[natDegree_pow];omega) (natDegree_mul_le.trans (by rw[natDegree_C];omega)))
 let α:=a⁻¹*c
 let β:=b^256
 let x:=coV a b c
 let t:=p^256
 have o (i:Fin 8):evalR η x (top i)=(aOd t α).coeff (2^(8+i.val)):=by
   rw[high η b c m,l,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_eq_zero_of_natDegree_lt]
   · unfold aOd t α
     rw[coeff_add,coeff_C_mul,zero_add,mul_add,<-mul_assoc,inv_mul_cancel₀ m,one_mul,mul_assoc]
   exact j.trans_lt (lt_of_lt_of_le (by decide:64<(2:ℕ)^8) (Nat.pow_le_pow_right (by decide) (by omega)))
 have n (i:Fin 8):(aG3 η a b c).coeff (2^i.val)=(aOd p b).coeff (2^i.val):=by
   rw[l,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,<- show (p^2)^256=(p^256)^2 by rw[<- pow_mul,<- pow_mul,Nat.mul_comm],dDk,dDk]
   simp
 have q (i:Fin 8):evalR η x (bot i)=(aOd t β).coeff (2^(8+i.val)):=by
   have h:(aOd p b)^256=aOd t β:=by
     unfold t β aOd
     rw[show (p^2+C b*p)^256=(p^2)^256+(C b*p)^256 from add_pow_char_pow _ _ 2 8,
       mul_pow,<- map_pow,<- pow_mul,<- pow_mul,Nat.mul_comm]
   rw[low,n,<-h,dHy]
 have s:Van η x (bot 7):=by
   unfold Van
   rw[low,n,coeff_eq_zero_of_natDegree_lt (j.trans_lt (by decide))]
   exact zero_pow (by decide)
 have e (i:Fin 8):(α+β)*β*evalR η x (top i)+(α+β)*α*evalR η x (bot i)
    =((α+β)*((t^2).coeff (2^(8+i.val))))*(α+β):=by
   rw[o,q]
   unfold aOd
   rw[coeff_add,coeff_add,coeff_C_mul,coeff_C_mul]
   linear_combination (α+β)*β*α*(CharTwo.add_self_eq_zero (t.coeff (2^(8+i.val))))
 have g:Law η x ((α+β)*β) ((α+β)*α):=by
   intro i
   rw[e]
   cases i using Fin.cases with
   | zero =>
     have h:(t^2).coeff (2^(8+(0:Fin 8).val))=0:=by
       rw[show t^2=(p^2)^256 by unfold t;rw[<-pow_mul,<-pow_mul,Nat.mul_comm],dHy]
       have k:(p^2).coeff (2^(0:Fin 8).val)=0:=by
         by_contra h
         obtain⟨v,d,_⟩:=uiL p 1 1 h
         omega
       rw[k,zero_pow (by decide)]
     rw[h];simp[evalR,prev]
   | succ i =>
     rw[Xd,o,q]
     have u:(t^2).coeff (2^(8+i.succ.val))=(t.coeff (2^(8+i.castSucc.val)))^2:=by
       rw[show 8+i.succ.val=8+i.castSucc.val+1 by rfl,pow_succ (2:ℕ) (8+i.castSucc.val)]
       rw[<-map_frobenius_expand 2,coeff_map,coeff_expand_mul (by decide),frobenius_def]
     rw[u]
     unfold aOd
     rw[coeff_add,coeff_add,coeff_C_mul,coeff_C_mul]
     have d:=CharTwo.add_self_eq_zero ((t^2).coeff (2^(8+i.castSucc.val)))
     rw[add_add_add_comm,d,zero_add,<-add_mul,mul_pow]
     ring
 have r:Van η x r0:=by
   simp[Van,evalR,Fin.sum_univ_succ,x,coV,r0,CharTwo.add_self_eq_zero]
 have f:=ban g r s
 simp[Van,evalR,Fin.sum_univ_succ,x,coV,goal] at f
end
end aAk
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace aAk
variable {R U:F[X]} {G:Finset F}
lemma dense (p:R.natDegree=8192) (q:U.natDegree=8192)
 (z:∀ x∈G,R.eval x=0/\U.eval x=0) (EV:64<G.card)
 {a b c d:F[X]} (j:a.natDegree=0) (db:b.natDegree=0) (l:c.natDegree=0)
 (m:d.natDegree=0) (f:Mg (d*R^2+b*R+a*U^2+c*U)):
 d*R^2+b*R+a*U^2+c*U=0:=by
 obtain⟨t,eq⟩:=f
 have e:(t^256).natDegree<=16384:=by
   rw[<-eq]
   have n:=natDegree_pow R 2
   have o:=natDegree_pow U 2
   refine(natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans (by omega)))
   refine(natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans (by omega)))
   exact(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega))
     (natDegree_mul_le.trans (by omega)))
 rw[natDegree_pow] at e
 have h:t=0:=by
   apply bms t G (by omega)
   intro x g
   obtain⟨r,u⟩:=z x g
   have k:=congrArg (eval x) eq
   simpa[r,u] using k.symm
 rw[eq,h,zero_pow (by decide)]
lemma eLA (l:R.natDegree=8192) (d:U.natDegree=8192)
 (z:∀ x∈G,R.eval x=0/\U.eval x=0) (EV:64<G.card)
 {a c:F[X]} (g:a.natDegree=0) (j:c.natDegree=0) (f:a≠0)
 (b:Mg (R+a*U^2+c*U)):False:=by
 have e:=dense l d z EV g natDegree_one j natDegree_zero (by simpa using b)
 simp only[zero_mul,one_mul,zero_add] at e
 have m:U≠0:=by intro h;rw[h,natDegree_zero] at d;omega
 have h:=natDegree_mul f (pow_ne_zero 2 m)
 rw[natDegree_pow] at h
 have k:=natDegree_mul_le (p:=c) (q:=U)
 have r:=congrArg natDegree e
 rw[natDegree_add_eq_left_of_natDegree_lt (lt_of_le_of_lt k (by
    rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega)),
    natDegree_add_eq_right_of_natDegree_lt (by omega),natDegree_zero] at r
 omega
lemma eCe (η:BF64 →+* F) (p:F[X]) (n:p.natDegree=32)
 (r:R=linear η FY+p) (u:U=linear η Ih+p^256)
 (o:R.natDegree=8192) (s:U.natDegree=8192)
 (z:∀ x∈G,R.eval x=0/\U.eval x=0) (EV:64<G.card)
 {a b c:F[X]} (g:a.natDegree=0) (db:b.natDegree=0) (l:c.natDegree=0)
 (f:Mg (R^2+b*R+a*U^2+c*U)):False:=by
 have e:=dense o s z EV g db l natDegree_one (by simpa using f)
 rw[one_mul] at e
 have j:a≠0:=by
   intro h
   rw[h,zero_mul,add_zero] at e
   have d:=natDegree_pow R 2
   have m:=natDegree_mul_le (p:=b) (q:=R)
   have k:=natDegree_mul_le (p:=c) (q:=U)
   have t:=congrArg natDegree e
   rw[natDegree_add_eq_left_of_natDegree_lt (lt_of_le_of_lt k (by
      rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega)),
      natDegree_add_eq_left_of_natDegree_lt (by omega),natDegree_zero] at t
   omega
 rw[eq_C_of_natDegree_eq_zero g] at j
 apply eBE η p (a:=a.coeff 0) (b:=b.coeff 0) (c:=c.coeff 0) (fun h=>j (by rw[h,map_zero])) n.le
 rw[r,u,eq_C_of_natDegree_eq_zero g,eq_C_of_natDegree_eq_zero db,eq_C_of_natDegree_eq_zero l,
   add_pow_char _ _ 2,add_pow_char _ _ 2] at e
 unfold aG3 aOd
 apply sub_eq_zero.mp
 rw[CharTwo.sub_eq_add]
 linear_combination e
end aAk
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
variable {L T N M U V W P Q R S E J K:F[X]} {i j k w:ℕ}
private lemma cTI {a d g c j k p:F[X]} (m:afb d) (b:afb g) (n:afb j)
 (l:Mg c) (o:Mg k) (q:L^2=T+j*L+k) (uu:U=L+p^256) (e:a=d*L+g*T+c):
 Mg (a+g*U^2+(d-g*j)*U):=by
 have f:Mg (p^256):=⟨p,rfl⟩
 have h:a+g*U^2+(d-g*j)*U=c+g*k+g*(p^256*p^256)+(d-g*j)*p^256:=by
  rw[uu,add_pow_char _ _ 2,q,e]
  linear_combination CharTwo.add_self_eq_zero (d*L+g*T)
 rw[h]
 exact u2Q (u2Q (u2Q l (ajX b.p o)) (ajX b.p (ajX f f)))
  (ajX (bjb m b n).p f)
lemma iWg [IsAlgClosed F] (η:BF64 →+* F) (p:F[X]) (dp:p.natDegree=32)
 {G:Finset F} (z:∀ x∈G,(linear η FY+p).eval x=0/\(linear η Ih+p^256).eval x=0) (EV:64<G.card):
 a9D 1 (linear η FY+p) (linear η Ih):=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,H,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=aWp η
  let L:=linear η Ih
  let R:=linear η FY+p
  have w:L.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  have l:Param120 L T N j k m n:=⟨w,dt,dn,by rw[ej,natDegree_C],by rw[em,natDegree_C],
    by rw[en0,natDegree_C],pj,pk,pm,pn,ll,by rw[et,add_zero] at tt;exact tt⟩
  let U:=L+p^256
  have hu:U.natDegree=8192:=by
    unfold U
    rw[natDegree_add_eq_right_of_natDegree_lt (by rw[natDegree_pow];omega),natDegree_pow];omega
  have hr:R.natDegree=8192:=by
    have y:=Kt η FY 13 unA.1 unA.2
    unfold R
    rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have v:j.natDegree=0:=by rw[ej,natDegree_C]
  let V:=V₀+p
  have rv:R=V+(a*L+b*T+c)*1:=by unfold R V L;rw[rr];ring
  have vd:0<V.natDegree:=by
    by_contra! q
    have S:V.natDegree=0:=by omega
    apply aAk.eLA hr hu z EV db (bjb ⟨pa,da⟩ ⟨pb,db⟩ ⟨pj,v⟩).d bn
    apply cTI ⟨pa,da⟩ ⟨pb,db⟩ ⟨pj,v⟩ (u2Q (u6g S) pc) pk ll (p:=p) (L:=L) rfl
    linear_combination rv
  have vn:V≠0:=by intro vz;rw[vz,natDegree_zero] at vd;omega
  have dv:V.natDegree<=32:=(natDegree_add_le _ _).trans (by omega)
  let e:=W₀+p^2-H*p
  have dw:e.natDegree<=64:=(natDegree_sub_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (by rw[natDegree_pow];omega))
    (natDegree_mul_le.trans (by omega)))
  obtain⟨A,dA,la,na,_⟩:=a9s e T (by omega)
  obtain⟨B,dB,lb,nb,_⟩:=a9s (e-A*T) V vd
  let W:=e-A*T-B*V
  have wa:W.natDegree<64:=lb.trans_lt (by omega)
  change W.natDegree≠V.natDegree at nb
  have s:R^2=W+(H+B)*(V*1)+(d*L+(g+A)*T+u)*1^2:=by
    unfold R L W e V
    rw[add_pow_char _ _ 2,ss]
    ring
  have h:Mg (H+B):=u2Q ph (u6g dB)
  have r:Mg (g+A):=u2Q pg (u6g dA)
  have f:(H+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  have o:(g+A).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
  have wd:0<W.natDegree:=by
    by_contra! q
    have S:W.natDegree=0:=by omega
    have y:=bjb ⟨pd,dd⟩ ⟨h,f⟩ ⟨pa,da⟩
    have E:=bjb ⟨r,o⟩ ⟨h,f⟩ ⟨pb,db⟩
    apply aAk.eCe η p dp (R:=R) (U:=U) rfl rfl hr hu z EV E.d f (bjb y E ⟨pj,v⟩).d
    have O:Mg (W+u-(H+B)*c):=by
      rw[CharTwo.sub_eq_add]
      exact u2Q (u2Q (u6g S) pu) (ajX h pc)
    apply cTI y E ⟨pj,v⟩ O pk ll (p:=p) (L:=L) rfl
    rw[<-CharTwo.sub_eq_add (R^2)]
    linear_combination s-(H+B)*rv
  have wn:W≠0:=by intro wz;rw[wz,natDegree_zero] at wd;omega
  have en:(1:F[X])≠0:=one_ne_zero
  have e1:(1:F[X]).natDegree=0:=natDegree_one
  intro A B C D G H I J K M P Q i
  obtain⟨px,O⟩:=az8 A D I M w dt pj pk ll
  obtain⟨py,hy⟩:=az8 B G J P w dt pj pk ll
  obtain⟨pz,hz⟩:=az8 C H K Q w dt pj pk ll
  obtain⟨x0,y0,z0⟩:=a2A l ⟨pa,da⟩ ⟨pb,db⟩ ⟨pd,dd⟩ ⟨r,o⟩ ⟨h,f⟩ pc pu
    en vn wn (by omega) (by omega) (by omega) (by omega) (by omega) rv s px py pz
    (by unfold R L;linear_combination i)
  obtain⟨aa,dd,ii,mm⟩:=O x0
  obtain⟨bb,gg,jj,pp⟩:=hy y0
  obtain⟨cc,hh,kk,qq⟩:=hz z0
  exact⟨aa,bb,cc,dd,gg,hh,ii,jj,kk,mm,pp,qq⟩
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {G:Finset F} {p:F[X]}
private lemma fOT {E R L T:F[X]} (b:E≠0) (c:T=E*R)
  (q:a9D 1 R L):a9D E T L:=by
 intro A B C D G H I J K M P Q a
 apply q
 apply mul_left_cancel₀ (pow_ne_zero 2 b)
 rw[mul_zero]
 rw[c] at a
 linear_combination a
lemma iWh [IsAlgClosed F] (η:BF64 →+* F)
    (f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
    (s:agz S G) (t:S.e.natDegree=0) (n:p.natDegree=32):
    2816*G.card<=4194304+790*S.U.natDegree:=by
  by_cases m:G.card<=64
  ·omega
  let k:=S.e.coeff 0
  have o:S.e=C k:=eq_C_of_natDegree_eq_zero t
  have r:k≠0:=by intro h;apply f.en;rw[o,h,map_zero]
  let q:=C k⁻¹*p
  have v:q.natDegree=32:=by
    have w:p≠0:=by intro h;rw[h,natDegree_zero] at n;omega
    unfold q
    rw[natDegree_mul (C_ne_zero.mpr (inv_ne_zero r)) w,natDegree_C,zero_add,n]
  have d:S.e*q=p:=by unfold q;rw[o,<-mul_assoc,<-map_mul,mul_inv_cancel₀ r,map_one,one_mul]
  have j:S.J=S.e*(linear η FY+q):=by rw[f.ej,mul_add,d,mul_comm]
  have u:S.U=S.e^256*(linear η Ih+q^256):=by
    rw[f.eu,f.len,mul_add,<-mul_pow,d,mul_comm]
  have l:∀ x∈G,(linear η FY+q).eval x=0/\(linear η Ih+q^256).eval x=0:=by
    intro x h
    obtain⟨a,b,c⟩:=s x h
    rw[j,eval_mul] at a
    rw[u,eval_mul,eval_pow] at b
    exact⟨(mul_eq_zero.mp a).resolve_left c,(mul_eq_zero.mp b).resolve_left (pow_ne_zero _ c)⟩
  have g:=fOT f.en (show S.e*linear η FY+p=S.e*(linear η FY+q) by rw[mul_add,d])
     (iWg η q v l (by omega))
  have b:=sm.cxv f s (Kt η FY 13 unA.1 unA.2) g
  omega
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace b5i
abbrev Vec:=List BF64
def ev (η:BF64 →+* F) (x:F):Vec->F
 | []=>0
 | a::r=>η a+x*ev η x r
def sqr:Vec->Vec
 | []=>[]
 | a::r=>a^2::0::sqr r
def bln:Vec->Vec->Vec
 | [],_=>[]
 | a::r,b=>plus (scale a b) (0::bln r b)
def bCM (v:Vec):Bool:=v.all (fun a=>decide (a=0))
variable (η:BF64 →+* F) (x:F)
lemma ep (v w:Vec):ev η x (plus v w)=ev η x v+ev η x w:=by
 induction v generalizing w with
 | nil=>simp[plus,ev]
 | cons a r ih=>
  cases w with
  | nil=>simp[plus,ev]
  | cons b t=>simp only[plus,ev,map_add,ih];ring
lemma es (v:Vec):ev η x (sqr v)=(ev η x v)^2:=by
 induction v with
 | nil=>simp[sqr,ev]
 | cons a r ih=>rw[sqr,ev,ev,ev,ih,add_pow_char _ _ 2,map_pow,map_zero];ring
lemma ec (a:BF64) (v:Vec):ev η x (scale a v)=η a*ev η x v:=by
 induction v with
 | nil=>simp[scale,ev]
 | cons b r ih=>
  rw[show scale a (b::r)=a*b::scale a r by simp only[scale,List.map_cons,Ts.aqJ],ev,ev,ih,map_mul]
  ring
lemma em (u v:Vec):ev η x (bln u v)=ev η x u*ev η x v:=by
 induction u with
 | nil=>simp[bln,ev]
 | cons a r ih=>rw[bln,ep,ec,ev,ev,ih,map_zero];ring
lemma ez {v:Vec} (h:bCM v):ev η x v=0:=by
 simp only[bCM,List.all_eq_true,decide_eq_true_eq] at h
 induction v with
 | nil=>rfl
 | cons b r ih=>
  rw[ev,h b (by simp),map_zero,ih (fun i a=>h i (List.mem_cons_of_mem _ a)),mul_zero,add_zero]
def z (i:ℕ):Vec:=[Gg afI i,Gg ahb i+afc*Gg afI i]
def α:BF64:=iU 13314419174675038603
def β:BF64:=iU 17020920402517488704
lemma alpha:α^256=Gg FY 11:=by decide +kernel
lemma beta:β^256=Gg FY 12:=by decide +kernel
def r:Vec:=plus (z 3) (scale α (z 5))
def t:Vec:=plus (z 4) (scale β (z 5))
def fg:Vec:=plus (0::bln (sqr (sqr r)) (sqr (z 5)))
 (bln (sqr (sqr t)) (plus (z 5) (0::sqr (z 4))))
def f:Vec:=[iU 11346868554655849000,iU 3138296750543620982,iU 0,iU 6199149892957755342,iU 12056675261862855150,iU 10024674650759863592,iU 0,iU 16836217981794593351]
lemma i8d:bCM (plus f fg):=by decide +kernel
lemma jbA:bCM (plus (z 0) [iU 8726280712008958303,iU 10252574643084624610]):=by decide +kernel
private lemma red {u v w:Vec} {i:ℕ}
 (a:bCM (plus (plus v (bln u f)) (plus (z i) (0::sqr w)))) (h:ev η x f=0):
 ev η x v=ev η x (z i)+x*(ev η x w)^2:=by
 have d:=ez η x a
 rw[ep,ep,em,h,mul_zero,add_zero,ep,ev,map_zero,zero_add,es] at d
 rw[eq_neg_of_add_eq_zero_left d,CharTwo.neg_eq]
def a0:Vec:=[iU 8726280712008958303,iU 10252574643084624610]
def a1:Vec:=[iU 11029343062314147498,iU 5245314068154115556,iU 0,iU 15499617030186336069]
def u1:Vec:=[]
lemma kjE:bCM (plus (plus a1 (bln u1 f)) (plus (z 1) (0::sqr a0))):=by decide +kernel
def a2:Vec:=[iU 14566194375766837988,iU 14353192328155380157,iU 0,iU 6666150615656624097,iU 5092882929787356589,iU 10041853301581023926]
def u2:Vec:=[iU 15242345409400811803]
lemma kjF:bCM (plus (plus a2 (bln u2 f)) (plus (z 2) (0::sqr a1))):=by decide +kernel
def a3:Vec:=[iU 9465607977862344585,iU 3041061107465868388,iU 13138253229852315967,iU 2550311920538294457,iU 10851470629109189845,iU 9206441380615366845,iU 16531617194723769353]
def u3:Vec:=[iU 10181814080080098728,iU 14873471064124917523,iU 10495536163749133355,iU 0,iU 16655461878616998719]
lemma kjG:bCM (plus (plus a3 (bln u3 f)) (plus (z 3) (0::sqr a2))):=by decide +kernel
def a4:Vec:=[iU 9821817716877884645,iU 4844898860082841174,iU 1951632723550447697,iU 16271670222403117335,iU 665314345238959300,iU 4762286677367334797,iU 8162367960110972270]
def u4:Vec:=[iU 10804809850650643234,iU 2692053051636127729,iU 12649959219024377722,iU 8916286020161046660,iU 2869943060401593278,iU 0,iU 5721355089295167514]
lemma kjH:bCM (plus (plus a4 (bln u4 f)) (plus (z 4) (0::sqr a3))):=by decide +kernel
def a5:Vec:=[iU 16342805661755284630,iU 3272489587242780963,iU 6597942195622639130,iU 12826028654279012923,iU 11063865456894469236,iU 733823289905067836,iU 288850755124705676]
def u5:Vec:=[iU 16817698150025244710,iU 6668318957676842597,iU 13224766893891585911,iU 124500665701634791,iU 7777989542879747096,iU 0,iU 4283517003737967172]
lemma kjI:bCM (plus (plus a5 (bln u5 f)) (plus (z 5) (0::sqr a4))):=by decide +kernel
def m:Vec:=[iU 2290629581739947407,iU 16611862385638159754,iU 4165177334956671166,iU 17076767907143668941,iU 5017847966579859066,iU 13532636612036357040]
def n:Vec:=[iU 5019503129941332491,iU 11838479376263328938,iU 5544316767606347576,iU 4770839473403397068,iU 5408509969798524044,iU 3040347724295155036,iU 9480457945572783086]
lemma inverse:bCM (plus [1] (plus (bln m f) (bln n a5))):=by decide +kernel
lemma impossible {a b c e f:F}
 (o:a=ev η x (z 0))
 (p:b=ev η x (z 1)+x*a^2)
 (q:c=ev η x (z 2)+x*b^2)
 (r:e=ev η x (z 3)+x*c^2)
 (s:f=ev η x (z 4)+x*e^2)
 (t:0=ev η x (z 5)+x*f^2)
 (g:ev η x fg=0):False:=by
 have h:=ez η x i8d
 rw[ep,g,add_zero] at h
 have u:ev η x a0=a:=by
  have d:=ez η x jbA
  rw[ep] at d
  exact(eq_neg_of_add_eq_zero_right d).trans (by rw[CharTwo.neg_eq,o])
 have j:=red η x kjE h
 rw[u,<-p] at j
 have k:=red η x kjF h
 rw[j,<-q] at k
 have l:=red η x kjG h
 rw[k,<-r] at l
 have m:=red η x kjH h
 rw[l,<-s] at m
 have n:=red η x kjI h
 rw[m,<-t] at n
 have d:=ez η x inverse
 rw[ep,ep,em,em,h,n,ev,ev,map_one,mul_zero,mul_zero,mul_zero,add_zero,add_zero,add_zero] at d
 exact one_ne_zero d
end b5i
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace b5i
lemma nonzero (η:BF64 →+* F) (x:F) {f g c b a:F}
 (p:f=ev η x (z 0))
 (q:g=ev η x (z 1)+x*f^2)
 (s:c=ev η x (z 2)+x*g^2)
 (j:b=ev η x (z 3)+x*c^2)
 (l:a=ev η x (z 4)+x*b^2)
 (m:0=ev η x (z 5)+x*a^2):
 (η α*a+η β*b)*a^2+(c^2*a+b^2*b)≠0:=by
 intro h
 have o:ev η x (z 5)=x*a^2:=by rw[eq_neg_of_add_eq_zero_left m.symm,CharTwo.neg_eq]
 have n:ev η x (z 4)=a+x*b^2:=by rw[l,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have u:ev η x (z 3)=b+x*c^2:=by rw[j,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have k:ev η x r*a+ev η x t*b=0:=by
  rw[r,t,ep,ep,ec,ec,u,n,o]
  linear_combination x*h+CharTwo.add_self_eq_zero (b*a)
 have e:ev η x r*a=ev η x t*b:=by rw[eq_neg_of_add_eq_zero_left k,CharTwo.neg_eq]
 apply impossible η x p q s j l m
 rw[fg,ep,ev,map_zero,zero_add,em,em,ep,ev,map_zero,zero_add,es,es,es,es,es,es,o,n,add_pow_char _ _ 2]
 have d:ev η x r^4*a^4+ev η x t^4*b^4=0:=by
  rw[<-mul_pow,<-mul_pow,e,CharTwo.add_self_eq_zero]
 linear_combination x^3*d+(x*ev η x t^4)*CharTwo.add_self_eq_zero (a^2)
end b5i
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace b5i
private lemma csq (p:F[X]) (n:ℕ):
 (p^2).coeff (2^(n+1))=(p.coeff (2^n))^2:=by
 rw[pow_succ (2:ℕ) n,<-map_frobenius_expand 2,coeff_map,coeff_expand_mul (by decide),frobenius_def]
lemma iMd (η:BF64 →+* F) (Q:F[X]) (b d:F)
 (y:Q.natDegree=16)
 (q:linear η ahb+Q^2-C (η afc)*Q-C b*(linear η afI+Q)-C d=0):
 aa5 Q /\
 (η α*Q.coeff 16+η β*Q.coeff 8)*Q.coeff 16^2+
 (Q.coeff 4^2*Q.coeff 16+Q.coeff 8^2*Q.coeff 8)≠0:=by
 have h (i:ℕ) (m:0 < i):
   (η afc+b)*Q.coeff i=(linear η ahb).coeff i+(Q^2).coeff i+b*(linear η afI).coeff i:=by
   have e:=congrArg (fun f:F[X]=>f.coeff i) q
   rw[coeff_sub,coeff_sub,coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul,coeff_add,
      coeff_C,if_neg (by omega),coeff_zero] at e
   linear_combination -e-CharTwo.add_self_eq_zero (b*(linear η afI).coeff i)
 have w:(Q^2).coeff 1=0:=by
   by_contra l
   obtain⟨t,j,_⟩:=uiL Q 1 1 l
   omega
 have o:η afc+b≠0:=by
   intro t
   have r:=h (2^0) (by decide)
   rw[t,zero_mul,uek,uek,show (2:ℕ)^0=1 by decide,w,add_zero] at r
   rw[eq_neg_of_add_eq_zero_right t,CharTwo.neg_eq,<-map_mul,<-map_add] at r
   exact(map_ne_zero η).mpr (by decide +kernel) r.symm
 constructor
 · intro i
   induction i using Nat.strong_induction_on with
   | ind i ih =>
     intro m B
     by_contra l
     have a:(linear η ahb).coeff i=0:=by by_contra j;exact l (ueW η ahb i m j)
     have c:(linear η afI).coeff i=0:=by by_contra j;exact l (ueW η afI i m j)
     have e:=h i m
     rw[a,c,mul_zero,zero_add,add_zero] at e
     obtain⟨t,j,u⟩:=uiL Q 1 i (by rw[<- show (η afc+b)*Q.coeff i=(Q^(2^1)).coeff i from e];exact mul_ne_zero o B)
     obtain⟨n,g⟩:=ih t (by omega) (by omega) u
     exact l ⟨n+1,by rw[j,g,pow_add]⟩
 let x:=(η afc+b)⁻¹
 have e (i:ℕ):Q.coeff (2^i)=ev η x (z i)+x*(Q^2).coeff (2^i):=by
   have p:=h (2^i) (by positivity)
   rw[uek,uek] at p
   have A:(η afc+b)*x=1:=mul_inv_cancel₀ o
   rw[z,ev,ev,ev,map_add,map_mul,mul_zero,add_zero]
   apply mul_left_cancel₀ o
   rw[p,mul_add,mul_add,<-mul_assoc,<-mul_assoc (η afc+b) x,A]
   linear_combination -CharTwo.add_self_eq_zero (η afc*η (Gg afI i))
 have s:=e 0
 rw[show (2:ℕ)^0=1 by decide,w,mul_zero,add_zero] at s
 have k (i:ℕ):Q.coeff (2^(i+1))=ev η x (z (i+1))+x*Q.coeff (2^i)^2:=by rw[e,csq]
 have v:=k 4
 rw[coeff_eq_zero_of_natDegree_lt (by rw[y];decide)] at v
 exact nonzero η x s (k 0) (k 1) (k 2) (k 3) v
end b5i
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace b5i
private lemma a2C {p:F[X]} (a:F) (h:aa5 p):aa5 (C a*p):=by
 intro i c b
 rw[coeff_C_mul] at b
 exact h i c (right_ne_zero_of_mul b)
private lemma i58 {p:F[X]} (sp:aa5 p) (g:p.natDegree<=8192)
 (d:p.coeff 8192=0) (c:p.coeff 4096=0) (e:p.coeff 2048≠0):
 p.natDegree=2048:=by
 have b:=le_natDegree_of_ne_zero e
 have f:p≠0:=by intro z;rw[z,natDegree_zero] at b;omega
 have a:p.coeff p.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr f
 obtain⟨k,hk⟩:=sp p.natDegree (by omega) a
 by_cases h:k<=11
 · have:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) h
   omega
 by_cases t:14<=k
 ·have:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) t;omega
 rcases(show k=12\/k=13 by omega) with rfl|rfl
 ·exact False.elim (a (by rw[hk];exact c))
 exact False.elim (a (by rw[hk];exact d))
private lemma iEv (η:BF64 →+* F) (m n t:F)
 (d:(η α*t+η β*n)*t^2+(m^2*t+n^2*n)≠0):
 let a:=t^256
 let b:=η (Gg FY 12)*a^2+(n^256)^2
 a^3*η (Gg FY 11)+a*(m^256)^2+b*n^256≠0:=by
 intro a b
 have c (u v:F):(u+v)^256=u^256+v^256:=add_pow_char_pow _ _ 2 8
 have h:=pow_ne_zero 256 d
 simp only[c,mul_pow,<-map_pow,alpha,beta] at h
 have e (p:F):(p^2)^256=(p^256)^2:=by rw[<- pow_mul,<- pow_mul,Nat.mul_comm]
 rw[e,e,e] at h
 convert h using 1
 unfold b a
 ring
private lemma c5U (Q:F[X]) (n:ℕ):
 (Q^256).coeff (2^(n+8))=(Q.coeff (2^n))^256:=by
 rw[pow_add,show (256:ℕ)=2^8 by decide,<-map_iterateFrobenius_expand 2,coeff_map,
   coeff_expand_mul (by positivity),iterateFrobenius_def]
private lemma eVq (Q:F[X]) (n:ℕ):
 ((Q^256)^2).coeff (2^(n+8+1))=((Q.coeff (2^n))^256)^2:=by
 rw[pow_succ (2:ℕ) (n+8),<-map_frobenius_expand 2,coeff_map,coeff_expand_mul (by decide),
    frobenius_def,c5U]
lemma iWI (η:BF64 →+* F) (Q:F[X]) (b d:F)
 (f:Q.natDegree=16)
 (e:linear η ahb+Q^2-C (η afc)*Q-C b*(linear η afI+Q)-C d=0):
 ∃ a g u:F,(C a*linear η FY+C g*(Q^256)^2+C u*Q^256).natDegree=2048:=by
 obtain⟨sp,nz⟩:=iMd η Q b d f e
 let a:=(Q.coeff 16)^256
 let l:=η (Gg FY 12)*a^2+((Q.coeff 8)^256)^2
 refine⟨a^3,a,l,?_⟩
 have c:aa5 (Q^256):=by rw[show (256:ℕ)=2^8 by decide];exact sp.ad4 8
 have j:aa5 ((Q^256)^2):=c.ad4 1
 have m:=(Kt η FY 13 unA.1 unA.2)
 have h:(Q^256).natDegree=4096:=by rw[natDegree_pow,f]
 have k:((Q^256)^2).natDegree=8192:=by rw[natDegree_pow,h]
 apply i58 (((a2C (a^3) (ueW η FY)).add (a2C a j)).add (a2C l c))
 · refine(natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans (by rw[natDegree_C];omega)))
   exact(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by rw[natDegree_C];omega))
    (natDegree_mul_le.trans (by rw[natDegree_C];omega)))
 · rw[coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (h.trans_lt (by decide:4096<8192))]
   rw[show (8192:ℕ)=2^13 by decide,uek,show Gg FY 13=1 by decide +kernel,map_one,
      show (13:ℕ)=4+8+1 by decide,eVq]
   rw[mul_zero,add_zero,mul_one]
   change a^3+a*a^2=0
   rw[pow_succ' a 2,CharTwo.add_self_eq_zero]
 · rw[coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,show (4096:ℕ)=2^12 by decide,uek]
   rw[show (12:ℕ)=4+8 by decide,c5U,show (4:ℕ)+8=3+8+1 by decide,eVq]
   change a^3*η (Gg FY 12)+a*((Q.coeff 8)^256)^2+l*a=0
   rw[show a^3*η (Gg FY 12)+a*((Q.coeff 8)^256)^2=l*a by unfold l;ring,
      CharTwo.add_self_eq_zero]
 · rw[coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,show (2048:ℕ)=2^11 by decide,uek]
   rw[show (11:ℕ)=3+8 by decide,c5U,show (3:ℕ)+8=2+8+1 by decide,eVq]
   exact iEv η (Q.coeff 4) (Q.coeff 8) (Q.coeff 16) nz
end b5i
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
def dRg (η:BF64 →+* F) (e p:F[X]):Prop:=
 ∃ Q R:F[X],R.natDegree<e.natDegree/\R+e*Q=p /\
 ∃ a g u:F,(C a*linear η FY+C g*(Q^256)^2+C u*Q^256).natDegree=2048
private lemma iYh (η:BF64 →+* F) {e p B J:F[X]}
  (n:0<e.natDegree) (k:e≠0) (c:p.natDegree=e.natDegree+16)
  (b:B.natDegree=0) (j:J.natDegree=0)
  (V W:F[X]) (v:V=e*linear η afI+p)
  (w:W=e^2*linear η ahb+p^2-C (η afc)*p*e-B*(V*e)-J*e^2)
  (g:W.natDegree<2*e.natDegree):dRg η e p:=by
 obtain⟨U,R,rl,eq⟩:=brf e p n
 have m:U.natDegree=16:=by
  have a:(e*U).natDegree=e.natDegree+16:=by
   have l:=natDegree_add_le R (e*U)
   rw[eq] at l
   have f:R.natDegree<(e*U).natDegree:=by omega
   rw[<-eq,natDegree_add_eq_right_of_natDegree_lt f] at c
   exact c
  have s:U≠0:=by intro t;rw[t,mul_zero,natDegree_zero] at a;omega
  rw[natDegree_mul k s] at a
  omega
 refine⟨U,R,rl,eq,?_⟩
 let H:=C (η afc)+B
 let P:=linear η ahb+U^2-C (η afc)*U-B*(linear η afI+U)-J
 have r:W=e^2*P+(R^2-H*R*e):=by
  rw[w,v,<-eq,add_pow_char _ _ 2];unfold H P;ring
 have u:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
 have y:(R^2-H*R*e).natDegree<2*e.natDegree:=by
  have x:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  rw[natDegree_pow]
  omega
 have h:P=0:=by
  by_contra o
  have d:=natDegree_mul (pow_ne_zero 2 k) o
  rw[natDegree_pow] at d
  rw[r,natDegree_add_eq_left_of_natDegree_lt (by omega)] at g
  omega
 unfold P at h
 rw[eq_C_of_natDegree_eq_zero b,eq_C_of_natDegree_eq_zero j] at h
 exact b5i.iWI η U _ _ m h
lemma i8D [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (r:e≠0)
    (i:0<e.natDegree)
    (o:p.natDegree=e.natDegree+16):
    cda e (e*linear η FY+p) (linear η Ih)\/dRg η e p:=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,H,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=aWp η
  let L:=linear η Ih
  let R:=e*linear η FY+p
  have l:L.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  have h:Param120 L T N j k m n:=⟨l,dt,dn,by rw[ej,natDegree_C],by rw[em,natDegree_C],
    by rw[en0,natDegree_C],pj,pk,pm,pn,ll,by rw[et,add_zero] at tt;exact tt⟩
  have e2:=natDegree_pow e 2
  let V:=e*V₀+p
  have nz:V₀≠0:=by intro z;rw[z,natDegree_zero] at dv0;omega
  have O:V.natDegree=e.natDegree+32:=by
    have k:=natDegree_mul r nz
    unfold V
    rw[natDegree_add_eq_left_of_natDegree_lt (by omega)]
    omega
  have Q:V≠0:=by intro z;rw[z,natDegree_zero] at O;omega
  let f:=e^2*W₀+p^2-H*p*e
  have S:f.natDegree<=2*e.natDegree+32:=by
    unfold f
    have:=natDegree_pow p 2
    apply(natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  have U:=natDegree_mul Q r
  obtain⟨B,J,dB,dJ,lw,ne,nu⟩:=bEQ f (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=f-B*(V*e)-J*e^2
  have nw:W.natDegree<=2*e.natDegree+32:=lw.trans S
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have P:V=e*linear η afI+p:=by rw[<-eV]
  have pw:W=e^2*linear η ahb+p^2-C (η afc)*p*e-B*(V*e)-J*e^2:=by
    rw[<-eW,<-eh]
  by_cases q:W.natDegree<2*e.natDegree
  ·exact .inr (iYh η i r o dB dJ V W P pw q)
  left
  have wn:W≠0:=by intro wz;rw[wz,natDegree_zero] at q;omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold V L R
    rw[rr]
    ring
  have y:R^2=W+(H+B)*(V*e)+(d*L+g*T+(u+J))*e^2:=by
    unfold W f V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have v:Mg (H+B):=u2Q ph (u6g dB)
  have w:Mg (u+J):=u2Q pu (u6g dJ)
  have s:(H+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  obtain⟨δ,geom⟩:=f2s η r Q wn O o.le P eN (by omega) (by omega) (by omega)
  intro t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 A D E G I M x
  obtain⟨p0,h0⟩:=az8 t0 t4 t8 E l dt pj pk ll
  obtain⟨p1,h1⟩:=az8 t1 t5 t9 G l dt pj pk ll
  obtain⟨p2,h2⟩:=az8 t2 t6 A I l dt pj pk ll
  obtain⟨p3,h3⟩:=az8 t3 t7 D M l dt pj pk ll
  obtain⟨q0,q1,q2,q3⟩:=dy1 h ⟨pa,da⟩ ⟨pb,db⟩ ⟨pd,dd⟩ ⟨pg,dg⟩ ⟨v,s⟩ pc w
    geom rv y p0 p1 p2 p3 (by unfold L R;linear_combination x)
  obtain⟨et0,et4,et8,et12⟩:=h0 q0
  obtain⟨et1,et5,et9,et13⟩:=h1 q1
  obtain⟨et2,et6,et10,et14⟩:=h2 q2
  obtain⟨et3,et7,et11,et15⟩:=h3 q3
  exact⟨et0,et1,et2,et3,et4,et5,et6,et7,et8,et9,et10,et11,et12,et13,et14,et15⟩
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {p:F[X]} {G:Finset F}
lemma i4k (η:BF64 →+* F)
 (f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
 (q:p.natDegree=S.e.natDegree+16) (c:dRg η S.e p):
 ∃ T:F[X],T.natDegree=512*S.e.natDegree+2048/\GQ S 1 (2*S.ℓ) p.natDegree T:=by
 obtain⟨Q,R,dr,r,a,g,u,alW⟩:=c
 let h:=linear η FY
 let l:=linear η Ih
 let D:=S.e^256
 let V:=l*D+R^256
 let T:=C a*(h*D^2)+C g*S.U^2+C u*(S.U*D)
 have s:h.natDegree=8192:=Kt η FY 13 unA.1 unA.2
 have B:l.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
 have A:D.natDegree=256*S.e.natDegree:=natDegree_pow _ _
 have y:S.U=V+Q^256*D:=by
   unfold V D l
   rw[f.eu,f.len,<-r,show (R+S.e*Q)^256=R^256+(S.e*Q)^256 from add_pow_char_pow _ _ 2 8,mul_pow]
   ring
 have E:V.natDegree<=256*S.e.natDegree+128:=(natDegree_add_le _ _).trans
   (max_le (natDegree_mul_le.trans (by omega)) (by rw[natDegree_pow];omega))
 refine⟨T,?_,?_⟩
 · let P:=C a*h+C g*(Q^256)^2+C u*Q^256
   have o:T=P*D^2+(C g*V^2+C u*(V*D)):=by
     unfold T P
     rw[y,add_pow_char _ _ 2,mul_pow]
     ring
   have n:D≠0:=pow_ne_zero 256 f.en
   have j:P.natDegree=2048:=alW
   have t:P≠0:=by intro z;rw[z,natDegree_zero] at j;omega
   have k:=(natDegree_pow D 2)
   have m:=natDegree_mul t (pow_ne_zero 2 n)
   have d:(C g*V^2+C u*(V*D)).natDegree<=512*S.e.natDegree+256:=by
     refine(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))
     ·rw[natDegree_C,natDegree_pow];omega
     rw[natDegree_C,zero_add]
     exact natDegree_mul_le.trans (by omega)
   rw[o,natDegree_add_eq_left_of_natDegree_lt (by omega)]
   omega
 obtain⟨_,_,pu,j⟩:=f.pack le_rfl
 obtain⟨one,ph⟩:=f.u4e s (by decide) p.natDegree (by omega)
 have b:GQ S 0 S.ℓ 0 D:=by unfold D;rw[<-f.len];exact j
 have v:GQ S 1 (2*S.ℓ) p.natDegree (h*D^2):=by
   simpa only[mul_zero,add_zero,zero_add] using ph.mul (b.pow 2)
 have w:GQ S 1 (2*S.ℓ) p.natDegree (S.U^2):=by
   simpa only[one_mul,mul_zero,add_zero,zero_add] using one.mul (pu.pow 2)
 have x:GQ S 1 (2*S.ℓ) p.natDegree (S.U*D):=by
   simpa only[one_mul,mul_zero,add_zero,zero_add,two_mul] using one.mul (pu.mul b)
 exact((v.scale a).add (w.scale g)).add (x.scale u)
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
private lemma i9d {ι:Type} [Fintype ι] (P:ι->F[X])
 (o:∀i,P i≠0) (d:Function.Injective (fun i=>(P i).natDegree))
 (w:ι->F) (m:w≠0):(∑ i,C (w i)*P i)≠0:=by
 classical
 intro b
 obtain⟨k,n⟩:∃k,w k≠0:=by by_contra! h;exact m (funext h)
 have a:(Finset.univ.filter (fun i=>w i≠0)).Nonempty:=⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩⟩
 obtain⟨i,hi,top⟩:=Finset.exists_max_image _ (fun i=>(P i).natDegree) a
 have p:=(Finset.mem_filter.mp hi).2
 have e:=congrArg (fun f:F[X]=>f.coeff (P i).natDegree) b
 rw[finsetSum_coeff,coeff_zero,Finset.sum_eq_single i] at e
 ·rw[coeff_C_mul] at e
  exact(mul_ne_zero p (leadingCoeff_ne_zero.mpr (o i))) e
 ·intro j _ c
  rw[coeff_C_mul]
  by_cases g:w j=0
  ·rw[g,zero_mul]
  have l:=lt_of_le_of_ne (top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩)) (fun b=>c (d b))
  rw[coeff_eq_zero_of_natDegree_lt l,mul_zero]
 ·simp
variable {S:Source F} {p h l T:F[X]} {G:Finset F}
private lemma iVi (f:Frame S 256 8192 h l p) (c:h.natDegree=8192)
 (u:p.natDegree=S.e.natDegree+16)
 (dt:T.natDegree=512*S.e.natDegree+2048)
 (w:GQ S 1 (2*S.ℓ) p.natDegree T)
 (i j k m:ℕ) (a:i+k<=3) (b:j+2*k<=3):
 let P:=h^i*T^k*S.U^j*(S.e^S.ℓ)^(3-(j+2*k))*Polynomial.X^m
 GQ S 3 (3*S.ℓ) (3*p.natDegree+m) P/\P≠0 /\
 P.natDegree=768*S.e.natDegree+2048*(4*i+2*j+k)+m:=by
 intro P
 have g:j+2*k+(3-(j+2*k))=3:=by omega
 obtain⟨_,_,pu,pd⟩:=f.pack le_rfl
 obtain⟨one,ph⟩:=f.u4e c (by decide) p.natDegree (by omega)
 have v:GQ S 3 (k*(2*S.ℓ)) (3*p.natDegree) (h^i*T^k):=by
   have q:=(one.pow (3-(i+k))).mul ((ph.pow i).mul (w.pow k))
   rw[one_pow,one_mul,mul_one,mul_one,mul_one,mul_zero,mul_zero,zero_add,zero_add,<-add_mul,<-add_mul,
     Nat.sub_add_cancel a] at q
   exact q
 have x:GQ S 3 (3*S.ℓ) (3*p.natDegree)
     (h^i*T^k*S.U^j*(S.e^S.ℓ)^(3-(j+2*k))):=by
   have q:=(v.mul (pu.pow j)).mul (pd.pow (3-(j+2*k)))
   rw[show k*(2*S.ℓ)+j*S.ℓ+(3-(j+2*k))*S.ℓ=3*S.ℓ by
      calc
        _=(j+2*k+(3-(j+2*k)))*S.ℓ:=by ring
        _=_:=by rw[g]] at q
   simpa only[mul_zero,add_zero] using q
 have d:h≠0:=by intro z;rw[z,natDegree_zero] at c;omega
 have s:T≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have n:=mul_ne_zero (pow_ne_zero i d) (pow_ne_zero k s)
 have o:=mul_ne_zero n (pow_ne_zero j f.un)
 have r:=mul_ne_zero o (pow_ne_zero (3-(j+2*k)) (pow_ne_zero S.ℓ f.en))
 refine⟨x.shift m,mul_ne_zero r (pow_ne_zero m X_ne_zero),?_⟩
 have t:S.U.natDegree=256*S.e.natDegree+4096:=by have:=f.top;omega
 unfold P
 rw[natDegree_mul r (pow_ne_zero m X_ne_zero),natDegree_mul o
    (pow_ne_zero (3-(j+2*k)) (pow_ne_zero S.ℓ f.en)),natDegree_mul n (pow_ne_zero j f.un),
    natDegree_mul (pow_ne_zero i d) (pow_ne_zero k s)]
 simp only[natDegree_X_pow,natDegree_pow,natDegree_X,mul_one,c,dt,t,f.len]
 calc
   _=256*(j+2*k+(3-(j+2*k)))*S.e.natDegree+2048*(4*i+2*j+k)+m:=by ring
   _=_:=by rw[g]
lemma iG9 (η:BF64 →+* F)
 (f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
 (E:agz S G)
 (n:p.natDegree=S.e.natDegree+16) (J:p.natDegree<=113) (o:dRg η S.e p):
 3072*G.card<=4194304+786*S.U.natDegree:=by
 obtain⟨T,dt,pt⟩:=i4k η f n o
 let c:=p.natDegree
 let d:=18*c
 let i (z:Fin 14):=z.val/4
 let j (z:Fin 14):=z.val%2
 let k (z:Fin 14):=z.val/2%2
 let B (z:Fin 14×Fin (d+1)):=(linear η FY)^(i z.1)*T^(k z.1)*S.U^(j z.1)*
   (S.e^S.ℓ)^(3-(j z.1+2*k z.1))*Polynomial.X^z.2.val
 have x:=Kt η FY 13 unA.1 unA.2
 have l (z:Fin 14×Fin (d+1)):=
   iVi f x n dt pt (i z.1) (j z.1) (k z.1) z.2.val
    (by unfold i k;omega) (by unfold j k;omega)
 have A (z):GQ S 3 (3*S.ℓ) (3*c+d) (B z):=(l z).1.raise (by omega)
 have y (z):B z≠0:=(l z).2.1
 have top (z):(B z).natDegree<=16384+3*S.U.natDegree+d:=by
  have q:(B z).natDegree=_:=(l z).2.2
  have:=f.top
  rw[q];unfold i j k;omega
 have t:Function.Injective (fun z=>(B z).natDegree):=by
  rintro⟨a,b⟩ ⟨u,v⟩ eq
  have C:=(l (a,b)).2.2
  have D:=(l (u,v)).2.2
  change (B (a,b)).natDegree=(B (u,v)).natDegree at eq
  rw[C,D] at eq
  have s:∀ g h:Fin 14,4*i g+2*j g+k g=4*i h+2*j h+k h->g=h:=by unfold i j k;decide +kernel
  change 768*S.e.natDegree+2048*(4*i a+2*j a+k a)+b.val=
    768*S.e.natDegree+2048*(4*i u+2*j u+k u)+v.val at eq
  have H:b.val<=18*p.natDegree:=by omega
  have I:v.val<=18*p.natDegree:=by omega
  have e:a=u:=s a u (by omega)
  rw[e] at eq
  have h:b=v:=Fin.ext (by omega)
  exact Prod.ext e h
 have r:(3*c+d+1)*12<Fintype.card (Fin 14×Fin (d+1)):=by
  simp only[Fintype.card_prod,Fintype.card_fin];omega
 obtain⟨Q,qn,qd,w⟩:=atq S B 3 (3*S.ℓ) (3*c+d) 12 _ A top
  (i9d B y t) (by rw[f.len];decide) r
 have m:Pb S ((16384+3*S.U.natDegree+d)/12):=⟨12,by decide,Q,qn,by omega,w⟩
 have card:=aju m E
 have:=f.top
 omega
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {G:Finset F} {p:F[X]}
lemma iKM [IsAlgClosed F] (η:BF64 →+* F)
    (f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
    (g:agz S G):
    3840*G.card<=6291456+813*S.U.natDegree \/
    (S.U.natDegree=256*S.e.natDegree+4096 /\
      (S.U.natDegree=4096\/8192<=S.U.natDegree /\
       (3072*G.card<=4194304+786*S.U.natDegree\/29184<=S.U.natDegree))) \/
    (S.U.natDegree=256*S.e.natDegree+8192 /\
       (2816*G.card<=4194304+790*S.U.natDegree\/12288<=S.U.natDegree)) \/
    256*S.e.natDegree+16384<=S.U.natDegree:=by
  have t:=f.top
  rcases fSC η f g with h|⟨h,d⟩|h|h
  ·exact .inl h
  · rcases d with d|d
    ·exact .inr (.inl ⟨h,.inl d⟩)
    by_cases j:29184<=S.U.natDegree
    ·exact .inr (.inl ⟨h,.inr ⟨d,.inr j⟩⟩)
    have a:p.natDegree=S.e.natDegree+16:=by omega
    rcases i8D η f.en (by omega) a with k|c
    · have b:=dDb f g (Kt η FY 13 unA.1 unA.2) k
      left;omega
    exact .inr (.inl ⟨h,.inr ⟨d,.inl (iG9 η f g a (by omega) c)⟩⟩)
  · refine .inr (.inr (.inl ⟨h,?_⟩))
    by_cases j:S.U.natDegree<12288
    · left
      by_cases l:S.e.natDegree=0
      ·exact iWh η f g l (by omega)
      exact sm.iKL η f g (.inr h) (by omega) j
    omega
  exact .inr (.inr (.inr h))
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace Trunc
abbrev Row:=Fin 5->BF64
abbrev Col:=Fin 4->BF64
def sig:Fin 5->BF64:=![iU 4351768033929145628,iU 13314419174675038603,iU 17020920402517488704,1,0]
lemma iMb:∀ i:Fin 5,(sig i)^256=Gg FY (i.val+10):=by
 simp only[aAk.erc]
 decide +kernel
def eqn (i:Fin 4):Row:=
 ![(sig i.rev.castSucc)^2,Gg apW (i.rev.val+3),sig i.rev.succ,
  Gg afI (i.rev.val+3),Gg ahb (i.rev.val+3)]
def pull (v:Col):Row:=fun i=>∑ j,v j*eqn j i
def ev (η:BF64 →+* F) (x:Fin 5->F) (r:Row):F:=∑ i,η (r i)*x i
lemma carry (η:BF64 →+* F) (x:Fin 5->F) (h:∀ i,ev η x (eqn i)=0) (r:Col):
 ev η x (pull r)=0:=by
 have a:ev η x (pull r)=∑ i,η (r i)*ev η x (eqn i):=by
  simp only[ev,pull,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm
 simp[a,h]
def v0:Col:=![iU 3880150291622437842,iU 9875899998298183201,iU 4991997589252252226,iU 13574351322294550302]
def c0:BF64:=iU 14796995677438345443
private def cPP (v:Col):Row:=fun i=>∑ j,Ts.apU (v j) (eqn j i)
private lemma ert:pull=cPP:=by
 funext v i
 simp only[pull,cPP,Ts.aqJ]
lemma ok0:∀ i,pull v0 i=(![1,0,0,0,c0]:Row) i:=by
 rw[ert]
 simp only[cPP,eqn,Ts.aAU]
 decide +kernel
def v2:Col:=![iU 11346799178251740659,iU 548011726838091223,iU 5853267046582123113,iU 3951054353194726395]
def c2:BF64:=iU 18278837320298079327
lemma ok2:∀ i,pull v2 i=(![0,0,1,0,c2]:Row) i:=by
 rw[ert]
 simp only[cPP,eqn,Ts.aAU]
 decide +kernel
def v3:Col:=![iU 4656469910338810454,iU 3829577362240301621,iU 11561083852180134,iU 15144189377308141742]
def c3:BF64:=iU 559906786281433582
lemma ok3:∀ i,pull v3 i=(![0,0,0,1,c3]:Row) i:=by
 rw[ert]
 simp only[cPP,eqn,Ts.aAU]
 decide +kernel
lemma jR:c2^2≠c0*(afc+c3)^2:=by decide +kernel
lemma impossible (η:BF64 →+* F) (x a b:F)
 (h:∀ i,ev η ![x^2,a,x*(η afc+b),b,1] (eqn i)=0):False:=by
 have c:=carry η _ h v0
 rw[funext ok0] at c
 simp[ev,Fin.sum_univ_succ] at c
 have f:=eq_neg_of_add_eq_zero_left c
 rw[CharTwo.neg_eq] at f
 have d:=carry η _ h v2
 rw[funext ok2] at d
 simp[ev,Fin.sum_univ_succ] at d
 have g:=eq_neg_of_add_eq_zero_left d
 rw[CharTwo.neg_eq] at g
 have e:=carry η _ h v3
 rw[funext ok3] at e
 simp[ev,Fin.sum_univ_succ] at e
 have j:=eq_neg_of_add_eq_zero_left e
 rw[CharTwo.neg_eq] at j
 apply(map_ne_zero η).mpr (sub_ne_zero.mpr jR)
 rw[map_sub,map_pow,map_mul,map_pow,map_add,<-f,<-j,<-g,mul_pow,sub_self]
end Trunc
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace Trunc
def Low (η:BF64 →+* F) (Q:F[X]) (a b d:F):Prop:=
 linear η ahb+Q^2-C (η afc)*Q-C a*linear η apW-C b*(linear η afI+Q)-C d=0
lemma csq (p:F[X]) (n:ℕ):
 (p^2).coeff (n*2)=(p.coeff n)^2:=by
 rw[<-map_frobenius_expand 2,coeff_map,coeff_expand_mul (by decide),frobenius_def]
variable {η:BF64 →+* F} {Q:F[X]} {a b d:F}
lemma coef (c:Low η Q a b d) (i:ℕ) (g:0 < i):
 (η afc+b)*Q.coeff i=(linear η ahb).coeff i+(Q^2).coeff i+
 a*(linear η apW).coeff i+b*(linear η afI).coeff i:=by
 unfold Low at c
 have e:=congrArg (fun f:F[X]=>f.coeff i) c
 rw[coeff_sub,coeff_sub,coeff_sub,coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
   coeff_add,coeff_C,if_neg (by omega),coeff_zero] at e
 linear_combination -e-CharTwo.add_self_eq_zero (b*(linear η afI).coeff i)
  -CharTwo.add_self_eq_zero (a*(linear η apW).coeff i)
lemma sparse (e:Low η Q a b d):aa5 Q:=by
 have z (i:ℕ) (c:0 < i) (ne:¬∃ k,i=2^k):(η afc+b)*Q.coeff i=(Q^2).coeff i:=by
   have u (l:List BF64):(linear η l).coeff i=0:=by by_contra j;exact ne (ueW η l i c j)
   rw[coef e _ c,u,u,u,mul_zero,mul_zero,zero_add,add_zero,add_zero]
 intro i
 induction i using Nat.strong_induction_on with
 | ind i ih =>
   intro c f
   by_contra ne
   by_cases h:η afc+b=0
   · have k:¬∃ j,i*2=2^j:=by
       rintro⟨_|j,hj⟩
       ·rw[pow_zero] at hj;omega
       rw[pow_succ] at hj
       exact ne ⟨j,by omega⟩
     have t:=z (i*2) (by omega) k
     rw[h,zero_mul,csq] at t
     exact pow_ne_zero 2 f t.symm
   obtain⟨t,j,u⟩:=uiL Q 1 i (by rw[<- show (η afc+b)*Q.coeff i=(Q^(2^1)).coeff i from z i c ne];exact mul_ne_zero h f)
   obtain⟨n,g⟩:=ih t (by omega) (by omega) u
   exact ne ⟨n+1,by rw[j,g,pow_add]⟩
lemma anti (e:Low η Q a b d) (x:F)
    (c:∀ k:Fin 5,Q.coeff (2^(k.val+2))=x*η (sig k)):False:=by
 apply impossible η x a b
 intro i
 have h:=coef e (2^(i.rev.val+3)) (by positivity)
 rw[uek,uek,uek,show i.rev.val+3=i.rev.val+2+1 by omega,pow_succ (2:ℕ) (i.rev.val+2),csq,
    <-pow_succ,<-show i.rev.val+3=i.rev.val+2+1 by omega] at h
 have f:=c i.rev.castSucc
 have g:=c i.rev.succ
 rw[Fin.val_castSucc] at f
 rw[Fin.val_succ,show i.rev.val+1+2=i.rev.val+3 by omega] at g
 rw[f,g] at h
 simp at h
 simp[ev,eqn,Fin.sum_univ_succ]
 linear_combination -h + CharTwo.add_self_eq_zero ((η afc+b)*(x*η (sig i.rev.succ)))
end Trunc
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace Trunc
private lemma a2C {p:F[X]} (a:F) (h:aa5 p):aa5 (C a*p):=by
 intro i c b
 rw[coeff_C_mul] at b
 exact h i c (right_ne_zero_of_mul b)
private lemma c5U (Q:F[X]) (n:ℕ):
 (Q^256).coeff (2^(n+8))=(Q.coeff (2^n))^256:=by
 rw[pow_add,show (256:ℕ)=2^8 by decide,<-map_iterateFrobenius_expand 2,coeff_map,
   coeff_expand_mul (by positivity),iterateFrobenius_def]
def Tt (η:BF64 →+* F) (Q:F[X]):Prop:=
 aa5 Q/\(∀ x:F,(∀ k:Fin 5,Q.coeff (2^(k.val+2))=x*η (sig k))->False)
lemma eyl (η:BF64 →+* F) (Q:F[X]) {K:F[X]}
 (b:K.natDegree=0) (q:linear η afI+Q-K=0):Tt η Q:=by
 have h (i:ℕ) (a:0 < i):Q.coeff i=(linear η afI).coeff i:=by
   have t:=congrArg (fun p:F[X]=>p.coeff i) q
   rw[coeff_sub,coeff_add,coeff_eq_zero_of_natDegree_lt (b.trans_lt a),sub_zero,coeff_zero] at t
   rw[eq_neg_of_add_eq_zero_right t,CharTwo.neg_eq]
 constructor
 · intro i a t
   rw[h i a] at t
   exact ueW η afI i a t
 intro x e
 have u:=e 3
 have v:=e 2
 rw[h _ (by decide),uek,show sig 3=1 by decide +kernel,map_one,mul_one] at u
 rw[h _ (by decide),uek,<-u,<-map_mul] at v
 exact(show Gg afI 4≠Gg afI 5*sig 2 by decide +kernel) (η.injective v)
lemma alW (η:BF64 →+* F) (Q:F[X]) (h:Q.natDegree=32) (g:Tt η Q):
 ∃ a:F,let P:=C a*linear η FY+Q^256
       P.natDegree=4096\/1024<=P.natDegree/\P.natDegree<=2048:=by
 let x:=Q.coeff 32
 let P:=C (x^256)*linear η FY+Q^256
 refine⟨x^256,?_⟩
 change P.natDegree=4096\/1024<=P.natDegree/\P.natDegree<=2048
 have n:aa5 P:=(a2C _ (ueW η FY)).add (by rw[show (256:ℕ)=2^8 by decide];exact g.1.ad4 8)
 have o:P.natDegree<=8192:=by
   refine(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ?_)
   ·rw[natDegree_C,zero_add,Kt η FY 13 unA.1 unA.2];decide
   rw[natDegree_pow,h]
 have c (k:Fin 5):P.coeff (2^(k.val+2+8))=(x*η (sig k)+Q.coeff (2^(k.val+2)))^256:=by
   unfold P
   rw[coeff_add,coeff_C_mul,uek,c5U,show k.val+2+8=k.val+10 by omega,<-iMb,map_pow,
     show (x*η (sig k)+Q.coeff (2^(k.val+2)))^256=(x*η (sig k))^256+(Q.coeff (2^(k.val+2)))^256 from
       add_pow_char_pow _ _ 2 8,mul_pow]
 have j:P.coeff 8192=0:=by
   have e:=c 3
   rw[show sig 3=1 by decide +kernel,map_one,mul_one] at e
   change P.coeff 8192=(x+x)^256 at e
   rw[e,CharTwo.add_self_eq_zero,zero_pow (by decide)]
 have l:1024<=P.natDegree:=by
   by_contra! d
   apply g.2 x
   intro k
   have z:=c k
   have b:1024<=2^(k.val+2+8):=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show 10<=k.val+2+8 by omega)
   rw[coeff_eq_zero_of_natDegree_lt (d.trans_le b)] at z
   have a:=eq_zero_of_pow_eq_zero z.symm
   rw[eq_neg_of_add_eq_zero_right a,CharTwo.neg_eq]
 have m:P≠0:=by intro z;rw[z,natDegree_zero] at l;omega
 have f:P.coeff P.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr m
 obtain⟨k,hk⟩:=n P.natDegree (by omega) f
 by_cases e:k<=11
 ·have:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) e;omega
 by_cases t:14<=k
 ·have:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) t;omega
 rcases(show k=12\/k=13 by omega) with rfl|rfl
 ·exact .inl hk
 exact False.elim (f (by rw[hk];exact j))
end Trunc
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace Trunc
def aod (η:BF64 →+* F) (e p:F[X]):Prop:=
 ∃ Q R:F[X],R.natDegree<e.natDegree/\R+e*Q=p/\Tt η Q
lemma pick (η:BF64 →+* F) {e p K A B J:F[X]}
    (n:0<e.natDegree) (m:e≠0)
    (k:K.natDegree=0) (a:A.natDegree=0) (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η afI+p-K*e)
    (w:W=e^2*linear η ahb+p^2-C (η afc)*p*e-A*(linear η apW*e^2)-B*(V*e)-J*e^2)
    (f:V.natDegree<e.natDegree\/W.natDegree<2*e.natDegree):aod η e p:=by
  obtain⟨U,R,rl,eq⟩:=brf e p n
  refine⟨U,R,rl,eq,?_⟩
  rcases f with f|f
  · apply eyl η U k
    by_contra o
    have d:=natDegree_mul m o
    have h:V=e*(linear η afI+U-K)+R:=by rw[v,<-eq];ring
    rw[h,natDegree_add_eq_left_of_natDegree_lt (by omega)] at f
    omega
  let H:=C (η afc)+B
  let P:=linear η ahb+U^2-C (η afc)*U-A*linear η apW-B*(linear η afI+U)-(J-B*K)
  have h:W=e^2*P+(R^2-H*R*e):=by
    rw[w,v,<-eq,add_pow_char _ _ 2];unfold H P;ring
  have s:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
  have u:(R^2-H*R*e).natDegree<2*e.natDegree:=by
    have t:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw[natDegree_pow]
    omega
  have l:P=0:=by
    by_contra r
    have d:=natDegree_mul (pow_ne_zero 2 m) r
    rw[natDegree_pow] at d
    rw[h,natDegree_add_eq_left_of_natDegree_lt (by omega)] at f
    omega
  have c:(J-B*K).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le j.le (natDegree_mul_le.trans (by omega))))
  unfold P at l
  rw[eq_C_of_natDegree_eq_zero c,eq_C_of_natDegree_eq_zero a,eq_C_of_natDegree_eq_zero b] at l
  have g:Low η U (A.coeff 0) (B.coeff 0) ((J-C (B.coeff 0)*K).coeff 0):=l
  exact⟨sparse g,anti g⟩
end Trunc
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
lemma f8x [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (r:e≠0)
    (l:IsCoprime p e) (he:0<e.natDegree)
    (s:p.natDegree=e.natDegree+32):
    a9D e (e*linear η FY+p) (linear η Ih)\/Trunc.aod η e p:=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,H,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=aWp η
  let L:=linear η Ih
  let R:=e*linear η FY+p
  have v:L.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  have o:Param120 L T N j k m n:=⟨v,dt,dn,by rw[ej,natDegree_C],by rw[em,natDegree_C],
    by rw[en0,natDegree_C],pj,pk,pm,pn,ll,by rw[et,add_zero] at tt;exact tt⟩
  have wt:=pow_ne_zero 2 r
  have e2:=natDegree_pow e 2
  obtain⟨K,dK,dv,nv,_⟩:=a9s (e*V₀+p) e he
  let V:=e*V₀+p-K*e
  change V.natDegree≠e.natDegree at nv
  have wd:V.natDegree<=e.natDegree+32:=
    dv.trans ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) s.le))
  have vn:V≠0:=by
    intro vz
    have O:e∣p:=⟨K-V₀,by unfold V at vz;linear_combination vz⟩
    have h:=l.isUnit_of_dvd' O (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit h
    omega
  have t0:T≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
  have td:=natDegree_mul t0 wt
  let f:=e^2*W₀+p^2-H*p*e
  have ds:f.natDegree<=2*e.natDegree+64:=by
    unfold f
    have:=natDegree_pow p 2
    apply(natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  obtain⟨A,dA,la,na,_⟩:=a9s f (T*e^2) (by omega)
  have y:(f-A*(T*e^2)).natDegree<2*e.natDegree+64:=by omega
  have we:=natDegree_mul vn r
  obtain⟨B,J,dB,dJ,lw,ne,nu⟩:=bEQ (f-A*(T*e^2)) (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=f-A*(T*e^2)-B*(V*e)-J*e^2
  have nw:W.natDegree<2*e.natDegree+64:=lw.trans_lt y
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have wn:W≠0:=by
    intro wz
    have O:e∣p^2:=⟨-e*W₀+H*p+A*T*e+B*V+J*e,by unfold W f at wz;linear_combination wz⟩
    have h:=l.pow_left (m:=2)
    have:=natDegree_eq_zero_of_isUnit (h.isUnit_of_dvd' O (dvd_refl e))
    omega
  have pv:V=e*linear η afI+p-K*e:=by rw[<-eV]
  have pw:W=e^2*linear η ahb+p^2-C (η afc)*p*e-A*(linear η apW*e^2)-B*(V*e)-J*e^2:=by
    rw[<-eW,<-eh,<-eT]
  by_cases E:V.natDegree<e.natDegree\/W.natDegree<2*e.natDegree
  ·exact .inr (Trunc.pick η he r dK dA dB dJ V W pv pw E)
  left
  have rv:R=V+(a*L+b*T+(c+K))*e:=by
    unfold V L R
    rw[rr]
    ring
  have wc:R^2=W+(H+B)*(V*e)+(d*L+(g+A)*T+(u+J+H*K))*e^2:=by
    unfold W f V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have i:Mg (H+B):=u2Q ph (u6g dB)
  have U:Mg (g+A):=u2Q pg (u6g dA)
  have S:Mg (c+K):=u2Q pc (u6g dK)
  have wa:Mg (u+J+H*K):=u2Q (u2Q pu (u6g dJ)) (ajX ph (u6g dK))
  have x:(H+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  have w:(g+A).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
  have lt:W.natDegree<V.natDegree+e.natDegree+64:=by
    by_cases q:V.natDegree<=e.natDegree
    ·have:=ekU η r s dK dA dB dJ V W pv pw nw q;omega
    omega
  intro A B C D G H I J K M P Q wb
  obtain⟨px,hx⟩:=az8 A D I M v dt pj pk ll
  obtain⟨py,hy⟩:=az8 B G J P v dt pj pk ll
  obtain⟨pz,hz⟩:=az8 C H K Q v dt pj pk ll
  obtain⟨x0,y0,z0⟩:=a2A o ⟨pa,da⟩ ⟨pb,db⟩ ⟨pd,dd⟩ ⟨U,w⟩ ⟨i,x⟩ S wa
    r vn wn (by omega) (by omega) (by omega) (by omega) (by omega) rv wc px py pz
    (by unfold R L;linear_combination wb)
  obtain⟨aa,dd,ii,mm⟩:=hx x0
  obtain⟨bb,gg,jj,pp⟩:=hy y0
  obtain⟨cc,hh,kk,qq⟩:=hz z0
  exact⟨aa,bb,cc,dd,gg,hh,ii,jj,kk,mm,pp,qq⟩
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {p:F[X]} {G:Finset F}
lemma f8t (η:BF64 →+* F)
 (f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
 (b:p.natDegree=S.e.natDegree+32) (d:Trunc.aod η S.e p):
 ∃ t:ℕ,∃ T:F[X],(t=4096\/1024<=t/\t<=2048) /\
      T.natDegree=256*S.e.natDegree+t/\GQ S 1 S.ℓ p.natDegree T:=by
 obtain⟨U,R,rl,eq,g⟩:=d
 have en:=f.en
 have n:U.natDegree=32:=by
   have a:(S.e*U).natDegree=S.e.natDegree+32:=by
     have l:=natDegree_add_le R (S.e*U)
     rw[eq] at l
     have c:R.natDegree<(S.e*U).natDegree:=by omega
     rw[<-eq,natDegree_add_eq_right_of_natDegree_lt c] at b
     exact b
   have u:U≠0:=by intro t;rw[t,mul_zero,natDegree_zero] at a;omega
   rw[natDegree_mul en u] at a
   omega
 obtain⟨a,alW⟩:=Trunc.alW η U n g
 let h:=linear η FY
 let P:=C a*h+U^256
 let l:=linear η Ih
 let D:=S.e^256
 let V:=l*D+R^256
 let T:=C a*(h*D)+S.U
 change P.natDegree=4096\/1024<=P.natDegree/\P.natDegree<=2048 at alW
 have o:h.natDegree=8192:=Kt η FY 13 unA.1 unA.2
 have x:l.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
 have w:D.natDegree=256*S.e.natDegree:=natDegree_pow _ _
 have v:S.U=V+U^256*D:=by
   unfold V D l
   rw[f.eu,f.len,<-eq,show (R+S.e*U)^256=R^256+(S.e*U)^256 from add_pow_char_pow _ _ 2 8,mul_pow]
   ring
 have y:V.natDegree<=256*S.e.natDegree+128:=(natDegree_add_le _ _).trans
   (max_le (natDegree_mul_le.trans (by omega)) (by rw[natDegree_pow];omega))
 refine⟨_,T,alW,?_,?_⟩
 · have eq:T=P*D+V:=by unfold T P;rw[v];ring
   have k:D≠0:=pow_ne_zero 256 f.en
   have q:P≠0:=by intro z;rw[z,natDegree_zero] at alW;omega
   have m:=natDegree_mul q k
   rw[eq,natDegree_add_eq_left_of_natDegree_lt (by omega)]
   omega
 obtain⟨_,_,pu,pd⟩:=f.pack le_rfl
 obtain⟨one,ph⟩:=f.u4e o (by decide) p.natDegree (by omega)
 have j:GQ S 0 S.ℓ 0 D:=by unfold D;rw[<-f.len];exact pd
 have r:GQ S 1 S.ℓ p.natDegree (h*D):=by simpa using ph.mul j
 have s:GQ S 1 S.ℓ p.natDegree S.U:=by simpa using one.mul pu
 exact(r.scale a).add s
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace Trunc
lemma jcc {ι:Type} [Fintype ι] (P:ι->F[X])
 (o:∀i,P i≠0) (d:Function.Injective (fun i=>(P i).natDegree))
 (w:ι->F) (m:w≠0):(∑ i,C (w i)*P i)≠0:=by
 classical
 intro b
 obtain⟨k,n⟩:∃k,w k≠0:=by by_contra! h;exact m (funext h)
 have a:(Finset.univ.filter (fun i=>w i≠0)).Nonempty:=⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩⟩
 obtain⟨i,hi,top⟩:=Finset.exists_max_image _ (fun i=>(P i).natDegree) a
 have p:=(Finset.mem_filter.mp hi).2
 have e:=congrArg (fun f:F[X]=>f.coeff (P i).natDegree) b
 rw[finsetSum_coeff,coeff_zero,Finset.sum_eq_single i] at e
 ·rw[coeff_C_mul] at e
  exact(mul_ne_zero p (leadingCoeff_ne_zero.mpr (o i))) e
 ·intro j _ c
  rw[coeff_C_mul]
  by_cases g:w j=0
  ·rw[g,zero_mul]
  have l:=lt_of_le_of_ne (top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩)) (fun b=>c (d b))
  rw[coeff_eq_zero_of_natDegree_lt l,mul_zero]
 ·simp
variable {S:Source F} {p h l T:F[X]} {G:Finset F}
lemma iVj (f:Frame S 256 8192 h l p) (c:h.natDegree=8192)
 (s:S.e.natDegree<=p.natDegree) {t u:ℕ} (y:0<t)
 (dt:T.natDegree=256*S.e.natDegree+t)
 (w:GQ S u S.ℓ (u*p.natDegree) T)
 (a b i k m:ℕ) (r:i+u*k<=a) (d:k<=b):
 let P:=h^i*T^k*(S.e^S.ℓ)^(b-k)*Polynomial.X^m
 GQ S a (b*S.ℓ) (a*p.natDegree+m) P/\P≠0 /\
 P.natDegree=256*b*S.e.natDegree+8192*i+t*k+m:=by
 intro P
 obtain⟨_,_,pu,pd⟩:=f.pack le_rfl
 obtain⟨one,ph⟩:=f.u4e c (by decide) p.natDegree (by omega)
 have v:GQ S a (k*S.ℓ) (a*p.natDegree) (h^i*T^k):=by
   have q:=(one.pow (a-(i+u*k))).mul ((ph.pow i).mul (w.pow k))
   rw[one_pow,one_mul,mul_one,mul_one,Nat.mul_comm k u,mul_zero,mul_zero,zero_add,zero_add,
     show k*(u*p.natDegree)=u*k*p.natDegree by ring,<-add_mul,<-add_mul,Nat.sub_add_cancel r] at q
   exact q
 have x:GQ S a (b*S.ℓ) (a*p.natDegree) (h^i*T^k*(S.e^S.ℓ)^(b-k)):=by
   have q:=v.mul (pd.pow (b-k))
   rw[<-add_mul,Nat.add_sub_of_le d] at q
   simpa only[mul_zero,add_zero] using q
 have g:h≠0:=by intro z;rw[z,natDegree_zero] at c;omega
 have o:T≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have j:=mul_ne_zero (pow_ne_zero i g) (pow_ne_zero k o)
 have n:=mul_ne_zero j (pow_ne_zero (b-k) (pow_ne_zero S.ℓ f.en))
 refine⟨x.shift m,mul_ne_zero n (pow_ne_zero m X_ne_zero),?_⟩
 unfold P
 rw[natDegree_mul n (pow_ne_zero m X_ne_zero),natDegree_mul j
    (pow_ne_zero (b-k) (pow_ne_zero S.ℓ f.en)),natDegree_mul (pow_ne_zero i g) (pow_ne_zero k o)]
 simp only[natDegree_X_pow,natDegree_pow,natDegree_X,mul_one,c,dt,f.len]
 calc
   _=256*(k+(b-k))*S.e.natDegree+8192*i+t*k+m:=by ring
   _=_:=by rw[Nat.add_sub_of_le d]
end Trunc
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace Trunc
variable {S:Source F} {p h l T:F[X]} {G:Finset F}
lemma eq4 (f:Frame S 256 8192 h l p) (O:agz S G) (D:h.natDegree=8192)
 (v:S.e.natDegree<=p.natDegree) {t u:ℕ} (E:0<t)
 (dt:T.natDegree=256*S.e.natDegree+t)
 (J:GQ S u S.ℓ (u*p.natDegree) T)
 (a b d r n w:ℕ) (i k:Fin n->ℕ)
 (o:∀ z,i z+u*k z<=a/\k z<=b)
 (top:∀ z,8192*i z+t*k z<=w)
 (C:∀ z y:Fin n,∀ m q:ℕ,m<=d->q<=d ->
    8192*i z+t*k z+m=8192*i y+t*k y+q->z=y)
 (x:0<r) (A:r<=256) (s:(a*p.natDegree+d+1)*r<n*(d+1)):
 r*G.card<=256*b*S.e.natDegree+w+d:=by
 let B (z:Fin n×Fin (d+1)):=h^(i z.1)*T^(k z.1)*(S.e^S.ℓ)^(b-k z.1)*Polynomial.X^z.2.val
 have g (z:Fin n×Fin (d+1)):=iVj f D v E dt J a b (i z.1) (k z.1)
   z.2.val (o _).1 (o _).2
 have I (z):GQ S a (b*S.ℓ) (a*p.natDegree+d) (B z):=(g z).1.raise (by omega)
 have H (z):B z≠0:=(g z).2.1
 have P (z):(B z).natDegree<=256*b*S.e.natDegree+w+d:=by
   have q:(B z).natDegree=_:=(g z).2.2
   have j:=top z.1
   rw[q];omega
 have c:Function.Injective (fun z=>(B z).natDegree):=by
   rintro⟨z,m⟩ ⟨y,q⟩ eq
   have M:=(g (z,m)).2.2
   have N:=(g (y,q)).2.2
   change (B (z,m)).natDegree=(B (y,q)).natDegree at eq
   rw[M,N] at eq
   change 256*b*S.e.natDegree+8192*i z+t*k z+m.val=256*b*S.e.natDegree+8192*i y+t*k y+q.val at eq
   have e:z=y:=C z y m.val q.val (by omega) (by omega) (by omega)
   rw[e] at eq
   have u:m=q:=Fin.ext (by omega)
   exact Prod.ext e u
 obtain⟨Q,qn,qd,hq⟩:=atq S B a (b*S.ℓ) (a*p.natDegree+d) r _ I P
   (jcc B H c) (by rw[f.len];exact A) (by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_fin];exact s)
 have card:=aju (S:=S) (show Pb S ((256*b*S.e.natDegree+w+d)/r) from
     ⟨r,x,Q,qn,by exact qd.trans_lt ((Nat.div_lt_iff_lt_mul x).mp (Nat.lt_succ_self _)),hq⟩) O
 exact(Nat.le_div_iff_mul_le x).mp card |>.trans' (Nat.mul_comm _ _).le
end Trunc
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {p:F[X]} {G:Finset F}
lemma iKN (η:BF64 →+* F)
 (f:Frame S 256 8192 (linear η FY) (linear η Ih) p) (C:agz S G)
 (j:p.natDegree=S.e.natDegree+32) (E:48<=p.natDegree) (D:p.natDegree<=85)
 (b:Trunc.aod η S.e p):2816*G.card<=4194304+790*S.U.natDegree:=by
 obtain⟨t,T,e,dt,pt⟩:=f8t η f j b
 have v:=Kt η FY 13 unA.1 unA.2
 have top:=f.top
 have use:=Trunc.eq4 f C v (by omega) (by omega:0<t) dt (u:=1) (by rw[one_mul];exact pt)
 rcases e with rfl|⟨d,g⟩
 · let i (z:Fin 9):=z.val/2
   let k (z:Fin 9):=z.val%2
   have q:=use 4 1 (32*p.natDegree) 8 9 32768 i k
      (by unfold i k;decide) (by unfold i k;decide)
      (by intro z y m n w x s;unfold i k at s;apply Fin.ext;omega)
      (by decide) (by decide) (by omega)
   omega
 let i (z:Fin 12):=if z.val=11 then 4 else z.val/3
 let k (z:Fin 12):=if z.val=11 then 0 else z.val%3
 have c:∀ z,i z+1*k z<=4/\k z<=2:=by unfold i k;decide
 have a (z):8192*i z+t*k z<=32768:=by
   have l:=c z
   have m:=Nat.mul_le_mul_right (k z) g
   omega
 have o (z y:Fin 12) (m n:ℕ) (w:m<=12*p.natDegree) (x:n<=12*p.natDegree)
   (s:8192*i z+t*k z+m=8192*i y+t*k y+n):z=y:=by
   have l:=Nat.mul_le_mul_left t (c z).2
   have r:=Nat.mul_le_mul_left t (c y).2
   have A:i z=i y:=by omega
   have B:k z=k y:=by
     rcases lt_trichotomy (k z) (k y) with h|h|h
     · have:=Nat.mul_le_mul_left t (show k z+1<=k y by omega)
       rw[mul_add,mul_one] at this;omega
     ·exact h
     have:=Nat.mul_le_mul_left t (show k y+1<=k z by omega)
     rw[mul_add,mul_one] at this;omega
   exact(show ∀ z y,i z=i y->k z=k y->z=y by unfold i k;decide) z y A B
 have q:=use 4 2 (12*p.natDegree) 9 12 32768 i k c a o (by decide) (by decide) (by omega)
 omega
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace awv
abbrev Row:=Fin 7->BF64
abbrev Col:=Fin 6->BF64
def line (i:Fin 6):Row:=![
 (Gg (Fq.sq FY) (8+i.val))^2,(Gg FY (8+i.val))^2,
 Gg (Fq.sq FY) (8+(i.val+1)),Gg FY (8+(i.val+1)),
 (Gg (Fq.sq FY) (i.val+1))^256,(Gg FY (i.val+1))^256,(Gg Ih (i.val+1))^256]
def v:Col:=![iU 3071202358671421425,iU 7069338733008760509,iU 16395196350440825406,iU 16238579490761867092,iU 18084719740311224884,iU 13098921536693164626]
def pull:Row:=fun i=>∑ j,v j*line j i
def ev (η:BF64 →+* F) (x:Fin 7->F) (r:Row):F:=∑ i,η (r i)*x i
private def epX:Row:=fun i=>∑ j,Ts.apU (v j) (line j i)
private lemma iPl:pull=epX:=by
 funext i
 simp only[pull,epX,Ts.aqJ]
lemma ok:∀ i,pull i=(![1,0,0,0,0,0,0]:Row) i:=by
 rw[iPl]
 simp only[epX,line,Ts.aAU,aAk.erc]
 decide +kernel
lemma invalid (η:BF64 →+* F) (b c:F)
 (h:∀ i,ev η ![1,b^2,b^256*c,b^256*c*b,c^2,c^2*b^256,c^2*c^256] (line i)=0):False:=by
 let x:Fin 7->F:=![1,b^2,b^256*c,b^256*c*b,c^2,c^2*b^256,c^2*c^256]
 have a:ev η x pull=∑ i,η (v i)*ev η x (line i):=by
  simp only[ev,pull,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm
 change ∀ i,ev η x (line i)=0 at h
 rw[funext ok] at a
 simp only[h,mul_zero,Finset.sum_const_zero] at a
 simp[ev,x,Fin.sum_univ_succ] at a
end awv
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace awv
open aAk
private lemma dHy (p:F[X]) (i:ℕ):
 (p^256).coeff (2^(8+i))=(p.coeff (2^i))^256:=by
 rw[add_comm 8 i,pow_add]
 rw[show (256:ℕ)=2^8 by decide]
 rw[<-map_iterateFrobenius_expand 2,coeff_map,coeff_expand_mul (by positivity),iterateFrobenius_def]
private lemma dDk (p:F[X]) (i:Fin 8):
 (p^256).coeff (2^i.val)=0:=by
 by_contra a
 rw[show (256:ℕ)=2^8 by decide] at a
 obtain⟨u,d,_⟩:=uiL p 8 _ a
 have t:2^i.val<(256:ℕ):=by revert d a;exact fun _ _=>Nat.pow_lt_pow_right (by decide) i.isLt
 have h:0<2^i.val:=by positivity
 omega
lemma eBE (η:BF64 →+* F) (p:F[X]) {b c:F}
 (o:p.natDegree<=64)
 (k:(linear η FY+p)^2+C b*(linear η FY+p)+C c*(linear η Ih+p^256)=0):False:=by
 have j:aG3 η 0 b c=aOd p b+C c*p^256:=by
  unfold aG3 aOd
  rw[add_pow_char _ _ 2] at k
  rw[map_zero,zero_mul,add_zero]
  apply sub_eq_zero.mp
  rw[CharTwo.sub_eq_add]
  linear_combination k
 have g (i:ℕ):(aG3 η 0 b c).coeff (2^i)=η (Gg (Fq.sq FY) i)+b*η (Gg FY i)+
    c*η (Gg Ih i):=by
  have e (l:List BF64):(linear η l)^2=linear η (Fq.sq l):=by unfold linear;rw[lsq]
  simp only[aG3,map_zero,zero_mul,add_zero,coeff_add,coeff_C_mul,e,uek]
 let t:=p^256
 have n:(aOd p b).natDegree<=128:=(natDegree_add_le _ _).trans
  (max_le (by rw[natDegree_pow];omega) (natDegree_mul_le.trans (by rw[natDegree_C];omega)))
 have a (i:Fin 7):
   η (Gg (Fq.sq FY) (8+i.val))+b*η (Gg FY (8+i.val))=c*t.coeff (2^(8+i.val)):=by
  have z:Gg Ih (8+i.val)=0:=by revert i;decide +kernel
  have h:=g (8+i.val)
  rw[z,map_zero,mul_zero,add_zero,j,coeff_add,coeff_C_mul,coeff_eq_zero_of_natDegree_lt,zero_add] at h
  ·exact h.symm
  exact n.trans_lt (lt_of_lt_of_le (by decide:128<(2:ℕ)^8) (Nat.pow_le_pow_right (by decide) (by omega)))
 have f (i:Fin 8):
  (η (Gg (Fq.sq FY) i.val)+b*η (Gg FY i.val)+c*η (Gg Ih i.val))^256=
  (t^2).coeff (2^(8+i.val))+b^256*t.coeff (2^(8+i.val)):=by
  have h:(aOd p b)^256=aOd t (b^256):=by
    unfold t aOd
    rw[show (p^2+C b*p)^256=(p^2)^256+(C b*p)^256 from add_pow_char_pow _ _ 2 8,
     mul_pow,<-map_pow,<-pow_mul,<-pow_mul,Nat.mul_comm]
  rw[<-g,j,coeff_add,coeff_C_mul,dDk,mul_zero,add_zero,<-dHy,h]
  exact(coeff_add _ _ _).trans (by rw[coeff_C_mul])
 apply invalid η b c
 intro i
 have s:(t^2).coeff (2^(8+(i.val+1)))=(t.coeff (2^(8+i.val)))^2:=by
  rw[<-Nat.add_assoc,pow_succ (2:ℕ) (8+i.val),Trunc.csq]
 have x:=a i.castSucc
 have y:=a i.succ
 have z:=f i.castSucc.succ
 rw[Fin.val_castSucc] at x
 rw[Fin.val_succ] at y
 rw[Fin.val_succ,Fin.val_castSucc,s] at z
 have m:=congrArg (fun v:F=>v^2) x
 have d (u v:F):(u+v)^256=u^256+v^256:=add_pow_char_pow _ _ 2 8
 simp only[add_pow_char _ _ 2,mul_pow] at m
 simp only[d,mul_pow] at z
 simp[ev,Fin.sum_univ_succ,line]
 linear_combination m + (b^256*c)*y + c^2*z
   + CharTwo.add_self_eq_zero (c^2*((t.coeff (2^(8+i.val)))^2+b^256*t.coeff (2^(8+(i.val+1)))))
end awv
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace awv
variable {R U:F[X]} {G:Finset F}
lemma dense (p:R.natDegree=8192) (q:U.natDegree=16384)
 (z:∀ x∈G,R.eval x=0/\U.eval x=0) (EV:128<G.card)
 {a b c d:F[X]} (j:a.natDegree=0) (db:b.natDegree=0) (l:c.natDegree=0)
 (m:d.natDegree=0) (f:Mg (d*R^2+b*R+a*U^2+c*U)):
 d*R^2+b*R+a*U^2+c*U=0:=by
 obtain⟨t,eq⟩:=f
 have e:(t^256).natDegree<=32768:=by
   rw[<-eq]
   have n:=natDegree_pow R 2
   have o:=natDegree_pow U 2
   refine(natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans (by omega)))
   refine(natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans (by omega)))
   exact(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega))
     (natDegree_mul_le.trans (by omega)))
 rw[natDegree_pow] at e
 have h:t=0:=by
   apply bms t G (by omega)
   intro x g
   obtain⟨r,u⟩:=z x g
   have k:=congrArg (eval x) eq
   simpa[r,u] using k.symm
 rw[eq,h,zero_pow (by decide)]
lemma major (o:R.natDegree=8192) (g:U.natDegree=16384)
 (z:∀ x∈G,R.eval x=0/\U.eval x=0) (EV:128<G.card)
 {a b c d:F[X]} (j:a.natDegree=0) (db:b.natDegree=0) (k:c.natDegree=0)
 (n:d.natDegree=0) (f:Mg (d*R^2+b*R+a*U^2+c*U)):
 d*R^2+b*R+c*U=0:=by
 have e:=dense o g z EV j db k n f
 by_cases h:a=0
 ·simpa[h] using e
 have r:U≠0:=by intro y;rw[y,natDegree_zero] at g;omega
 have x:=natDegree_mul h (pow_ne_zero 2 r)
 rw[natDegree_pow] at x
 have l:(d*R^2+b*R).natDegree<=16384:=(natDegree_add_le _ _).trans
   (max_le (natDegree_mul_le.trans (by rw[natDegree_pow];omega)) (natDegree_mul_le.trans (by omega)))
 have m:=natDegree_mul_le (p:=c) (q:=U)
 have q:=congrArg natDegree e
 rw[natDegree_add_eq_left_of_natDegree_lt (lt_of_le_of_lt m (by
    rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega)),
    natDegree_add_eq_right_of_natDegree_lt (by omega),natDegree_zero] at q
 omega
lemma eLA (d:R.natDegree=8192) (f:U.natDegree=16384)
 (z:∀ x∈G,R.eval x=0/\U.eval x=0) (EV:128<G.card)
 {a c:F[X]} (g:a.natDegree=0) (j:c.natDegree=0)
 (b:Mg (R+a*U^2+c*U)):False:=by
 have e:=major d f z EV g natDegree_one j natDegree_zero (by simpa using b)
 simp only[zero_mul,one_mul,zero_add] at e
 by_cases h:c=0
 · simp[h] at e
   rw[e,natDegree_zero] at d;omega
 have k:U≠0:=by intro y;rw[y,natDegree_zero] at f;omega
 have x:=natDegree_mul h k
 have q:=congrArg natDegree e
 rw[natDegree_add_eq_right_of_natDegree_lt (by omega),natDegree_zero] at q
 omega
lemma eCe (η:BF64 →+* F) (p:F[X]) (h:p.natDegree=64)
 (r:R=linear η FY+p) (u:U=linear η Ih+p^256)
 (j:R.natDegree=8192) (k:U.natDegree=16384)
 (z:∀ x∈G,R.eval x=0/\U.eval x=0) (EV:128<G.card)
 {a b c:F[X]} (g:a.natDegree=0) (db:b.natDegree=0) (f:c.natDegree=0)
 (d:Mg (R^2+b*R+a*U^2+c*U)):False:=by
 have e:=major j k z EV g db f natDegree_one (by simpa using d)
 rw[one_mul] at e
 rw[r,u,eq_C_of_natDegree_eq_zero db,eq_C_of_natDegree_eq_zero f] at e
 exact eBE η p h.le e
end awv
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace awv
variable {L T N j k m n R E P V W U a b c:F[X]}
def czL (E R L T:F[X]):Prop:=
 (∀ a b c:F[X],afb a->afb b->Mg c->R=(a*L+b*T+c)*E->False) /\
 (∀ a b c d:F[X],afb a->afb b->Mg c->afb d ->
    R^2=d*(R*E)+(a*L+b*T+c)*E^2->False)
lemma pos (g:E≠0) (j:0<E.natDegree) (e:IsCoprime R E):czL E R L T:=by
 constructor
 · intro a b c _ _ _ h
   have f:E∣R:=⟨_,h.trans (mul_comm _ _)⟩
   have:=natDegree_eq_zero_of_isUnit (e.isUnit_of_dvd' f (dvd_refl E))
   omega
 intro a b c d _ _ _ _ h
 have f:E∣R^2:=⟨d*R+(a*L+b*T+c)*E,by linear_combination h⟩
 have:=natDegree_eq_zero_of_isUnit ((e.pow_left (m:=2)).isUnit_of_dvd' f (dvd_refl E))
 omega
private lemma cTI {a d g c j k p:F[X]} (m:afb d) (b:afb g) (n:afb j)
 (l:Mg c) (o:Mg k) (q:L^2=T+j*L+k) (uu:U=L+p^256) (e:a=d*L+g*T+c):
 Mg (a+g*U^2+(d-g*j)*U):=by
 have f:Mg (p^256):=⟨p,rfl⟩
 have h:a+g*U^2+(d-g*j)*U=c+g*k+g*(p^256*p^256)+(d-g*j)*p^256:=by
  rw[uu,add_pow_char _ _ 2,q,e]
  linear_combination CharTwo.add_self_eq_zero (d*L+g*T)
 rw[h]
 exact u2Q (u2Q (u2Q l (ajX b.p o)) (ajX b.p (ajX f f)))
  (ajX (bjb m b n).p f)
lemma flat (η:BF64 →+* F) (p:F[X]) (r:p.natDegree=64)
 {G:Finset F} (z:∀ x∈G,(linear η FY+p).eval x=0/\(linear η Ih+p^256).eval x=0)
 (EV:128<G.card) (w:Param120 (linear η Ih) T N j k m n):
 czL 1 (linear η FY+p) (linear η Ih) T:=by
 let L:=linear η Ih
 let R:=linear η FY+p
 let U:=L+p^256
 have q:U.natDegree=16384:=by
    unfold U
    have dl:L.natDegree=128:=w.dl
    rw[natDegree_add_eq_right_of_natDegree_lt (by rw[natDegree_pow];omega),natDegree_pow];omega
 have o:R.natDegree=8192:=by
    have t:=Kt η FY 13 unA.1 unA.2
    unfold R
    rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 have g:afb j:=⟨w.pj,w.dj⟩
 constructor
 · intro a b c f e l h
   rw[mul_one] at h
   apply eLA o q z EV e.d (bjb f e g).d
   exact cTI f e g l w.pk w.ll (p:=p) (L:=L) rfl h
 intro a b c d f e l s h
 apply eCe η p r (R:=R) (U:=U) rfl rfl o q z EV e.d s.d (bjb f e g).d
 apply cTI f e g l w.pk w.ll (p:=p) (L:=L) rfl
 rw[<-CharTwo.sub_eq_add (R^2)]
 unfold R L
 linear_combination h
lemma add {x y:F[X]} (a:afb x) (b:afb y):afb (x+y):=
 ⟨u2Q a.p b.p,Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le a.d.le b.d.le))⟩
lemma mul {x y:F[X]} (a:afb x) (b:afb y):afb (x*y):=
 ⟨ajX a.p b.p,Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by rw[a.d,b.d]))⟩
lemma sqr {x:F[X]} (a:afb x):afb (x^2):=by rw[pow_two];exact mul a a
lemma cn [IsAlgClosed F] {x:F[X]} (h:x.natDegree=0):afb x:=⟨u6g h,h⟩
lemma decomp [IsAlgClosed F] (w:Param120 L T N j k m n)
 (e:afb a) (f:afb b) (h:Mg c) (l:R=V+(a*L+b*T+c)*E):
 ∃ d g u:F[X],afb d/\afb g/\Mg u /\
 R^2=(V^2+b^2*N*E^2)+(d*L+g*T+u)*E^2:=by
 refine⟨a^2*j+b^2*n,a^2+b^2*m,a^2*k+c^2,
  add (mul (sqr e) (cn w.dj)) (mul (sqr f) (cn w.dq)),
  add (sqr e) (mul (sqr f) (cn w.dm)),?_,?_⟩
 ·rw[pow_two c];exact u2Q (ajX (sqr e).p w.pk) (ajX h h)
 rw[l,add_pow_char _ _ 2,mul_pow,add_pow_char _ _ 2,add_pow_char _ _ 2,
   mul_pow,mul_pow,w.ll,w.tt]
 ring
end awv
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace awv
variable {L T N j k m n R E P V W a b c:F[X]}
lemma first [IsAlgClosed F] (w:Param120 L T N j k m n) (e:czL E R L T) (q:E≠0)
 (f:E.natDegree=0->E=1)
 (p:afb a) (x:afb b) (y:Mg c)
 (v:R=V+(a*L+b*T+c)*E) (G:V.natDegree<=E.natDegree+64):
 ∃ B Cv Xv:F[X],afb B/\Mg Cv/\R=Xv+(a*L+B*T+Cv)*E /\
 Xv≠0/\Xv.natDegree≠E.natDegree/\Xv.natDegree<E.natDegree+64:=by
 have A:T≠0:=by intro z;have:=w.dt;rw[z,natDegree_zero] at this;omega
 have H:=natDegree_mul A q
 have dt:=w.dt
 obtain⟨D,dd,dl,dn,_⟩:=a9s V (T*E) (by omega)
 have s:∃ K:F[X],K.natDegree=0/\(V-D*(T*E)-K*E).natDegree<=(V-D*(T*E)).natDegree /\
     ((V-D*(T*E)-K*E).natDegree≠E.natDegree\/E=1):=by
   by_cases u:0<E.natDegree
   · obtain⟨K,k,l,n,_⟩:=a9s (V-D*(T*E)) E u
     exact⟨K,k,l,.inl n⟩
   exact⟨0,natDegree_zero,by simp,.inr (f (by omega))⟩
 obtain⟨K,dk,l,h⟩:=s
 let Xv:=V-D*(T*E)-K*E
 have g:=add x (cn dd)
 have o:=u2Q y (u6g dk)
 have r:R=Xv+(a*L+(b+D)*T+(c+K))*E:=by unfold Xv;linear_combination v
 have C:Xv≠0:=by
   intro z
   exact e.1 _ _ _ p g o (by simpa[z] using r)
 refine⟨_,_,Xv,g,o,r,C,?_,l.trans_lt (by omega)⟩
 rcases h with h|h
 ·exact h
 intro t
 have d:Xv.natDegree=0:=by rw[t,h,natDegree_one]
 apply e.1 a (b+D) (Xv+(c+K)) p g (u2Q (u6g d) o)
 rw[h] at r ⊢
 linear_combination r
end awv
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace awv
variable {L T N j k m n R E P V W a b c:F[X]}
lemma iHN (w:Param120 L T N j k m n) (f:E≠0) (x:V≠0) (s:afb b)
 (C:E.natDegree<=3) (Q:V.natDegree≠E.natDegree) (H:V.natDegree<E.natDegree+64)
 (c:E.natDegree=0->E=1):
 ∃ A B J W:F[X],A.natDegree=0/\B.natDegree=0/\J.natDegree=0 /\
 W=V^2+b^2*N*E^2-A*(T*E^2)-B*(V*E)-J*E^2 /\
 (W.natDegree≠2*E.natDegree\/E=1)/\W.natDegree≠V.natDegree+E.natDegree /\
 W.natDegree<V.natDegree+E.natDegree+64 /\
 (W.natDegree<2*E.natDegree+64/\V.natDegree<=E.natDegree+32\/2*E.natDegree+64<W.natDegree/\W.natDegree<2*E.natDegree+128):=by
 let P:=V^2+b^2*N*E^2
 have t:T≠0:=by intro z;have:=w.dt;rw[z,natDegree_zero] at this;omega
 have S:=natDegree_mul t (pow_ne_zero 2 f)
 have dt:=w.dt
 have dn:=w.dn
 have o:=natDegree_pow E 2
 have g:=natDegree_pow V 2
 have v:=natDegree_mul x f
 have e:(b^2*N*E^2).natDegree<=2*E.natDegree+32:=
   natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans
      (by rw[natDegree_pow,s.d];omega))
 have R:P.natDegree<=max (2*V.natDegree) (2*E.natDegree+32):=by
   exact(natDegree_add_le _ _).trans (max_le_max g.le e)
 obtain⟨A,dA,la,na,_⟩:=a9s P (T*E^2) (by omega)
 let a:=P-A*(T*E^2)
 have r:∃ B J:F[X],B.natDegree=0/\J.natDegree=0 /\
    (a-B*(V*E)-J*E^2).natDegree<=a.natDegree /\
    (a-B*(V*E)-J*E^2).natDegree≠(V*E).natDegree /\
    ((a-B*(V*E)-J*E^2).natDegree≠(E^2).natDegree\/E=1):=by
   by_cases G:0<E.natDegree
   · obtain⟨B,J,db,dj,l,h,q⟩:=bEQ a (V*E) (E^2) (by omega) (by omega) (by omega)
     exact⟨B,J,db,dj,l,h,.inl q⟩
   obtain⟨B,db,l,h,_⟩:=a9s a (V*E) (by omega)
   exact⟨B,0,db,natDegree_zero,by simpa using l,by simpa using h,.inr (c (by omega))⟩
 obtain⟨B,J,dB,dJ,lw,nb,nj⟩:=r
 let W:=a-B*(V*E)-J*E^2
 change W.natDegree<=a.natDegree at lw
 change a.natDegree<=P.natDegree at la
 change a.natDegree≠(T*E^2).natDegree at na
 rw[v] at nb
 rw[o] at nj
 refine⟨A,B,J,W,dA,dB,dJ,rfl,nj,nb,by omega,?_⟩
 by_cases u:V.natDegree<=E.natDegree+32
 ·left;omega
 have I:P.natDegree=2*V.natDegree:=by
   unfold P;rw[natDegree_add_eq_left_of_natDegree_lt (by omega),g]
 have y:=(natDegree_mul_le (p:=A) (q:=T*E^2))
 have db:=(natDegree_mul_le (p:=B) (q:=V*E))
 have dj:=(natDegree_mul_le (p:=J) (q:=E^2))
 have O:a.natDegree=P.natDegree:=natDegree_sub_eq_left_of_natDegree_lt (by omega)
 have D:(a-B*(V*E)).natDegree=a.natDegree:=natDegree_sub_eq_left_of_natDegree_lt (by omega)
 have M:W.natDegree=(a-B*(V*E)).natDegree:=natDegree_sub_eq_left_of_natDegree_lt (by omega)
 omega
end awv
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace awv
variable {L T N j k m n R E V W a b c:F[X]}
lemma iKC [IsAlgClosed F] (w:Param120 L T N j k m n) (l:czL E R L T) (S:E≠0)
 (t:E.natDegree=0->E=1) (de:E.natDegree<=3)
 (y:afb a) (s:afb b) (z:Mg c)
 (o:R=V+(a*L+b*T+c)*E) (vn:V≠0)
 (ne:V.natDegree≠E.natDegree) (hi:V.natDegree<E.natDegree+64):
 a9D E R L:=by
 obtain⟨d,g,u,sd,sg,su,rr⟩:=decomp w y s z o
 obtain⟨A,B,J,W,dA,dB,dJ,ww,v,nb,up,lo⟩:=iHN w S vn s de ne hi t
 have f:R^2=W+B*(V*E)+(d*L+(g+A)*T+(u+J))*E^2:=by
  rw[ww,rr];ring
 have q:=add sg (cn dA)
 have e:=cn dB
 have r:=u2Q su (u6g dJ)
 have U:=bjb sd e y
 have i:=bjb q e s
 have hu:Mg (u+J-B*c):=by
  rw[CharTwo.sub_eq_add]
  exact u2Q r (ajX e.p z)
 have wn:W≠0:=by
  intro wz
  rw[wz,zero_add] at f
  apply l.2 _ _ _ _ U i hu e
  linear_combination f-B*E*o
 have O:W.natDegree≠2*E.natDegree:=by
  rcases v with v|h
  ·exact v
  intro eq
  have dz:W.natDegree=0:=by rw[eq,h,natDegree_one]
  apply l.2 _ _ _ _ U i (u2Q (u6g dz) hu) e
  rw[h] at o f ⊢
  linear_combination f-B*o
 have dl:=w.dl
 have dt:=w.dt
 have pj:=w.pj
 have pk:=w.pk
 have ll:=w.ll
 intro A B C D G H I J K M P Q x
 obtain⟨px,hx⟩:=az8 A D I M dl dt pj pk ll
 obtain⟨py,hy⟩:=az8 B G J P dl dt pj pk ll
 obtain⟨pz,hz⟩:=az8 C H K Q dl dt pj pk ll
 obtain⟨x0,y0,z0⟩:=a2A w y s sd q e z r
   S vn wn (by omega) (by omega) (by omega) (by omega) (by omega) o f px py pz (by linear_combination x)
 obtain⟨aa,dd,ii,mm⟩:=hx x0
 obtain⟨bb,gg,jj,pp⟩:=hy y0
 obtain⟨cc,hh,kk,qq⟩:=hz z0
 exact⟨aa,bb,cc,dd,gg,hh,ii,jj,kk,mm,pp,qq⟩
end awv
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace awv
lemma gcn [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (s:e≠0)
 (l:p.natDegree=e.natDegree+64) (x:e.natDegree<=3) (h:e.natDegree=0->e=1)
 (o:∀ T N j k m n,Param120 (linear η Ih) T N j k m n ->
    czL e (e*linear η FY+p) (linear η Ih) T):
 a9D e (e*linear η FY+p) (linear η Ih):=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,H,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=aWp η
  let L:=linear η Ih
  let R:=e*linear η FY+p
  have v:L.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  have f:Param120 L T N j k m n:=⟨v,dt,dn,by rw[ej,natDegree_C],by rw[em,natDegree_C],
    by rw[en0,natDegree_C],pj,pk,pm,pn,ll,by rw[et,add_zero] at tt;exact tt⟩
  have r:czL e R L T:=o _ _ _ _ _ _ f
  let V:=e*V₀+p
  have w:V.natDegree<=e.natDegree+64:=(natDegree_add_le _ _).trans
    (max_le (natDegree_mul_le.trans (by omega)) l.le)
  have y:R=V+(a*L+b*T+c)*e:=by unfold V L R;rw[rr];ring
  obtain⟨B,Cv,Xv,pb',pc',rv',vn,ne,q⟩:=first f r s h ⟨pa,da⟩ ⟨pb,db⟩ pc y w
  exact iKC f r s h x ⟨pa,da⟩ pb' pc' rv' vn ne q
end awv
variable {S:Source F} {G:Finset F} {p:F[X]}
lemma iKO [IsAlgClosed F] (η:BF64 →+* F)
    (f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
    (r:agz S G) (o:p.natDegree=S.e.natDegree+64) (E:S.e.natDegree<=3):
    2816*G.card<=4194304+790*S.U.natDegree:=by
  by_cases y:S.e.natDegree=0
  · have z:p.natDegree=64:=by omega
    by_cases v:G.card<=128
    ·omega
    let k:=S.e.coeff 0
    have B:S.e=C k:=eq_C_of_natDegree_eq_zero y
    have D:k≠0:=by intro h;apply f.en;rw[B,h,map_zero]
    let q:=C k⁻¹*p
    have A:q.natDegree=64:=by
      have H:p≠0:=by intro h;rw[h,natDegree_zero] at z;omega
      unfold q
      rw[natDegree_mul (C_ne_zero.mpr (inv_ne_zero D)) H,natDegree_C,zero_add,z]
    have l:S.e*q=p:=by unfold q;rw[B,<-mul_assoc,<-map_mul,mul_inv_cancel₀ D,map_one,one_mul]
    have j:S.J=S.e*(linear η FY+q):=by rw[f.ej,mul_add,l,mul_comm]
    have u:S.U=S.e^256*(linear η Ih+q^256):=by
      rw[f.eu,f.len,mul_add,<-mul_pow,l,mul_comm]
    have s:∀ x∈G,(linear η FY+q).eval x=0/\(linear η Ih+q^256).eval x=0:=by
      intro x h
      obtain⟨a,b,c⟩:=r x h
      rw[j,eval_mul] at a
      rw[u,eval_mul,eval_pow] at b
      exact⟨(mul_eq_zero.mp a).resolve_left c,(mul_eq_zero.mp b).resolve_left (pow_ne_zero _ c)⟩
    have t:a9D 1 (linear η FY+q) (linear η Ih):=by
      have e:=awv.gcn η (e:=1) (p:=q) one_ne_zero (by rw[natDegree_one];exact A)
        (by rw[natDegree_one];decide) (by simp) (by
           intro T N j k m n w
           rw[one_mul]
           exact awv.flat η q A s (by omega) w)
      rwa[one_mul] at e
    have d:=fOT f.en (show S.e*linear η FY+p=S.e*(linear η FY+q) by rw[mul_add,l]) t
    have b:=sm.cxv f r (Kt η FY 13 unA.1 unA.2) d
    omega
  have g:IsCoprime (S.e*linear η FY+p) S.e:=by
    have q:=f.red
    rw[f.ej] at q
    simpa only[mul_comm S.e] using q
  have d:=awv.gcn η f.en o E (fun h=>False.elim (y h)) (fun _ _ _ _ _ _ _=>awv.pos f.en (by omega) g)
  have b:=sm.cxv f r (Kt η FY 13 unA.1 unA.2) d
  omega
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
lemma iNl [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (w:e≠0)
 (top:e.natDegree+64<p.natDegree) (U:p.natDegree<=67):
 a9D e (e*linear η FY+p) (linear η Ih):=by
  obtain⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,H,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=aWp η
  let L:=linear η Ih
  let R:=e*linear η FY+p
  have h:L.natDegree=128:=Kt η Ih 7 ujt.1 ujt.2
  have f:Param120 L T N j k m n:=⟨h,dt,dn,by rw[ej,natDegree_C],by rw[em,natDegree_C],
    by rw[en0,natDegree_C],pj,pk,pm,pn,ll,by rw[et,add_zero] at tt;exact tt⟩
  let V:=e*V₀+p
  have s:V.natDegree=p.natDegree:=by
    unfold V
    exact natDegree_add_eq_right_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
  have E:V≠0:=by intro z;rw[z,natDegree_zero] at s;omega
  let W:=e^2*W₀+p^2-H*p*e
  have v:W.natDegree=2*p.natDegree:=by
    have l:=(natDegree_mul_le (p:=e^2) (q:=W₀))
    have m:=(natDegree_mul_le (p:=H*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have r:=natDegree_pow p 2
    have S:=natDegree_pow e 2
    unfold W
    rw[natDegree_sub_eq_left_of_natDegree_lt (lt_of_le_of_lt m (by
        rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega)),
      natDegree_add_eq_right_of_natDegree_lt (by omega),r]
  have O:W≠0:=by intro z;rw[z,natDegree_zero] at v;omega
  have x:R=V+(a*L+b*T+c)*e:=by unfold V L R;rw[rr];ring
  have y:R^2=W+H*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold W V L R
    rw[add_pow_char _ _ 2,mul_pow,ss];ring
  intro A B C D G H I J K M P Q o
  obtain⟨px,hx⟩:=az8 A D I M h dt pj pk ll
  obtain⟨py,hy⟩:=az8 B G J P h dt pj pk ll
  obtain⟨pz,hz⟩:=az8 C H K Q h dt pj pk ll
  obtain⟨x0,y0,z0⟩:=a2A f ⟨pa,da⟩ ⟨pb,db⟩ ⟨pd,dd⟩ ⟨pg,dg⟩ ⟨ph,dh⟩ pc pu
    w E O (by omega) (by omega) (by omega) (by omega) (by omega) x y px py pz
    (by unfold R L;linear_combination o)
  obtain⟨aa,dd,ii,mm⟩:=hx x0
  obtain⟨bb,gg,jj,pp⟩:=hy y0
  obtain⟨cc,hh,kk,qq⟩:=hz z0
  exact⟨aa,bb,cc,dd,gg,hh,ii,jj,kk,mm,pp,qq⟩
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML Fq uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {G:Finset F} {p:F[X]}
lemma iKP [IsAlgClosed F] (η:BF64 →+* F)
    (f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
    (j:agz S G):
    3840*G.card<=6291456+813*S.U.natDegree \/
    (S.U.natDegree=256*S.e.natDegree+4096 /\
      (S.U.natDegree=4096\/8192<=S.U.natDegree /\
       (3072*G.card<=4194304+786*S.U.natDegree\/29184<=S.U.natDegree))) \/
    (256*S.e.natDegree+8192<=S.U.natDegree /\
       (2816*G.card<=4194304+790*S.U.natDegree\/(17408<=S.U.natDegree/\(22016<=S.U.natDegree\/256*S.e.natDegree+16384<=S.U.natDegree)))):=by
  have top:=f.top
  have n:=Kt η FY 13 unA.1 unA.2
  rcases iKM η f j with h|h|⟨h,k⟩|h
  ·exact .inl h
  ·exact .inr (.inl h)
  · refine .inr (.inr ⟨h.ge,?_⟩)
    rcases k with k|k
    ·exact .inl k
    by_cases c:22016<=S.U.natDegree
    ·exact .inr ⟨by omega,.inl c⟩
    left
    have l:IsCoprime p S.e:=by
      obtain⟨a,b,ab⟩:=f.red
      rw[f.ej] at ab
      refine⟨a,a*linear η FY+b,?_⟩
      linear_combination ab
    have d:p.natDegree=S.e.natDegree+32:=by omega
    rcases f8x η f.en l (by omega) d with m|g
    ·have b:=sm.cxv f j n m;omega
    exact iKN η f j d (by omega) (by omega) g
  refine .inr (.inr ⟨by omega,?_⟩)
  by_cases c:17408<=S.U.natDegree
  ·exact .inr ⟨c,.inr h⟩
  left
  by_cases o:p.natDegree=S.e.natDegree+64
  ·exact iKO η f j o (by omega)
  have b:=sm.cxv f j n (iNl η f.en (by omega) (by omega))
  omega
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
structure bG4 (L T N D j k m n a b c:F[X]):Prop extends Param120 L T N j k m n where
 ne:N.natDegree=32
 dd:D.natDegree<=16
 pa:afb a
 pb:afb b
 pc:afb c
 nn:N^2=D+(a*L+b*T)+c*N
variable {L T N D j k m n a b c p q r t x y z u v M:F[X]}
def aLT (L T N M:F[X]):Prop:=
 ∃ x y,al7 L T x/\al7 L T y/\M=x+y*N
lemma aLT.add (e:aLT L T N x) (f:aLT L T N y):aLT L T N (x+y):=by
 obtain⟨a,b,ha,hb,rfl⟩:=e
 obtain⟨c,d,hc,hd,rfl⟩:=f
 exact⟨_,_,ha.add hc,hb.add hd,by ring⟩
lemma aLT.scale (d:aLT L T N x) (c:Mg t):aLT L T N (x*t):=by
 obtain⟨a,b,ha,hb,rfl⟩:=d
 exact⟨_,_,ha.scale c,hb.scale c,by ring⟩
lemma aLT.eq0 (w:bG4 L T N D j k m n a b c)
 (l:al7 L T x) (o:al7 L T y):
 (x+y*N=0->x=0/\y=0) /\
 (x+y*N≠0->(x+y*N).natDegree%32=0) /\
 (y≠0->y.natDegree+32<=(x+y*N).natDegree) /\
 (x≠0->x.natDegree<=(x+y*N).natDegree):=by
 have f:N≠0:=by have:=w.ne;intro e;rw[e,natDegree_zero] at this;omega
 have d:x≠0->y*N≠0->x.natDegree≠(y*N).natDegree:=by
  intro xn yn
  have h:=left_ne_zero_of_mul yn
  rw[natDegree_mul h f,w.ne]
  have:=l.b4p w.dl w.dt xn
  have:=o.b4p w.dl w.dt h
  omega
 have t:=cvF d
 refine⟨fun h=>⟨(t.1 h).1,(mul_eq_zero.mp (t.1 h).2).resolve_right f⟩,?_,?_,?_⟩
 · intro h
   rcases t.2 h with ⟨u,e⟩|⟨u,e⟩
   ·have:=l.b4p w.dl w.dt u;omega
   have p:=left_ne_zero_of_mul u
   rw[natDegree_mul p f,w.ne] at e
   have:=o.b4p w.dl w.dt p;omega
 · intro yn
   have g:=natDegree_mul yn f
   rw[w.ne] at g
   by_cases xn:x=0
   ·rw[xn,zero_add,g]
   rcases lt_or_gt_of_ne (d xn (mul_ne_zero yn f)) with h|h
   ·rw[natDegree_add_eq_right_of_natDegree_lt h,g]
   rw[natDegree_add_eq_left_of_natDegree_lt h];omega
 · intro xn
   by_cases yn:y=0
   ·simp[yn]
   rcases lt_or_gt_of_ne (d xn (mul_ne_zero yn f)) with h|h
   ·rw[natDegree_add_eq_right_of_natDegree_lt h];omega
   rw[natDegree_add_eq_left_of_natDegree_lt h]
lemma aLT.bR0 (w:bG4 L T N D j k m n a b c) (d:aLT L T N x)
 (e:x≠0):x.natDegree%32=0:=by
 obtain⟨u,v,hu,hv,rfl⟩:=d
 exact(aLT.eq0 w hu hv).2.1 e
lemma dCZ (w:Param120 L T N j k m n) (f:afb p) (g:afb q)
 (h:al7 L T x): ∃ z u,al7 L T z/\al7 L T u/\bdn x u/\x*(p*L+q*T)=z+u*N:=by
 obtain⟨x,y,z,t,px,py,pz,pt,rfl⟩:=h
 obtain⟨a,b,c,d,l,e⟩:=cQP w f g px py pz pt
 refine⟨_,_,⟨_,_,_,_,a,b,c,d,rfl⟩,?_,l,e⟩
 have o:al7 L T (t*L):=⟨0,0,t,0,⟨0,by simp⟩,⟨0,by simp⟩,pt,⟨0,by simp⟩,by simp[aPy]⟩
 exact(al7.constant L T (ajX pt f.p)).add (((al7.constant L T py).add o).scale g.p)
def eAc (x p:F[X]):Prop:=p≠0->p.natDegree+32<=x.natDegree
lemma gao (w:bG4 L T N D j k m n a b c)
 (C:afb p) (E:afb q) (f:afb r) (I:aLT L T N M):
 ∃ A B,aLT L T N A/\eAc M B/\M*(p*L+q*T+r*N)=A+B*D:=by
 obtain⟨x,y,hx,hy,rfl⟩:=I
 obtain⟨s,u,hs,hu,lu,eu⟩:=dCZ w.toParam120 C E hx
 obtain⟨t,v,ht,hv,lv,ev⟩:=dCZ w.toParam120 C E hy
 have h:=hv.add (hy.scale f.p)
 obtain⟨o,g,ho,hg,lg,eg⟩:=dCZ w.toParam120 w.pa w.pb h
 have l:aLT L T N (s+o+(t+x*r+u+(v+y*r)*c+g)*N):=
  ⟨_,_,hs.add ho,(((ht.add (hx.scale f.p)).add hu).add (h.scale w.pc.p)).add hg,rfl⟩
 refine⟨_,v+y*r,l,?_,?_⟩
 · intro J
   have Q:y≠0:=by
    intro e
    have P:v=0:=by
     by_contra O
     have:=lv O
     rw[e,natDegree_zero] at this;omega
    simp[P,e] at J
   have R:=(aLT.eq0 w hx hy).2.2.1 Q
   have H:v.natDegree<=y.natDegree:=by
    by_cases z:v=0
    ·simp[z]
    have:=lv z;omega
   have G:(y*r).natDegree<=y.natDegree:=natDegree_mul_le.trans (by rw[f.d,add_zero])
   have:=(natDegree_add_le v (y*r)).trans (max_le H G)
   omega
 ·linear_combination eu + N*ev + (v+y*r)*w.nn + eg
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
lemma ey4 {x y z:F[X]} (a:afb x) (b:afb y) (c:afb z):afb (x-y*z):=by
  have e:x-y*z=x+y*z:=by
    rw[sub_eq_iff_eq_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  constructor
  ·rw[e];exact u2Q a.p (ajX b.p c.p)
  apply Nat.eq_zero_of_le_zero
  exact(natDegree_sub_le _ _).trans (max_le a.d.le
    (natDegree_mul_le.trans (Nat.add_le_add b.d.le c.d.le)))
variable {M P N Q V:F[X]} {i j:ℕ}
lemma iWR (h:eAc M P) (b:N.natDegree<=16) (ds:Q.natDegree<=j) (c:j < i + 16):
  bs6 M (P*N*Q) i:=by
 intro a
 have k:=h (left_ne_zero_of_mul (left_ne_zero_of_mul a))
 have l:(P*N*Q).natDegree<=P.natDegree+N.natDegree+Q.natDegree:=
  natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)
 exact⟨fun z=>by rw[z,natDegree_zero] at k;omega,by omega⟩
lemma gaw (h:eAc M P) (c:N.natDegree<=16)
  (f:V≠0) (e:Q.natDegree<V.natDegree+16) (a:F[X]) (d:a≠0) (b:a.natDegree=j):
  aCJ M (M*V*a+P*N*Q*a) (V.natDegree+j):=by
 have l:=((cvG M).mul f (rfl:V.natDegree=_)).mul d b
 rw[zero_add] at l
 exact l.add ((iWR (Q:=Q) h c le_rfl e).mul b.le)
variable {L T N D m₀ n₀ r₀ s₀ f₀ g₀ h₀ M U V W P Q R S E J K:F[X]} {i j k:ℕ}
private lemma erQ (w:bG4 L T N D m₀ n₀ r₀ s₀ f₀ g₀ h₀)
  (h:aLT L T N U) (k:aLT L T N V) (c:aCJ U P i) (d:aCJ V Q j)
  (g:i%32≠j%32) (e:P≠0) (f:Q≠0):P.natDegree≠Q.natDegree:=by
 have a:=h.bR0 w (c.nz e)
 have b:=k.bR0 w (d.nz f)
 rw[(c.2 (c.nz e)).2,(d.2 (d.nz f)).2]
 intro t
 apply g
 have p:=congrArg (fun v:ℕ=>v%32) t
 simpa only[Nat.add_mod _ i 32,Nat.add_mod _ j 32,a,b,zero_add,Nat.mod_mod] using p
private lemma iPb {j b c A B a:F[X]} {α β γ:ℕ}
  (w:bG4 L T N D m₀ n₀ r₀ s₀ f₀ g₀ h₀)
  (l:aLT L T N j) (m:aLT L T N b) (n:aLT L T N c)
  (k:aCJ j A α) (e:aCJ b B β) (f:aCJ c a γ)
  (o:α%32≠β%32) (p:α%32≠γ%32) (r:β%32≠γ%32)
  (g:A+B+a=0):b=0/\c=0:=by
 have h:=dH3 (d:=(0:F[X]))
  (erQ w l m k e o)
  (erQ w l n k f p)
  (fun _ h=>False.elim (h rfl))
  (erQ w m n e f r)
  (fun _ h=>False.elim (h rfl))
  (fun _ h=>False.elim (h rfl))
 have q:=h.1 (by rw[g,add_zero])
 exact⟨e.zz q.2.1,f.zz q.2.2.1⟩
lemma dHR {o r a b d g H c u m e f:F[X]}
    (w:bG4 L T N D m₀ n₀ r₀ s₀ f₀ g₀ h₀)
    (v:afb a) (x:afb b) (J:afb d) (M:afb g)
    (y:afb o) (O:afb r) (n:afb H) (I:Mg c) (P:Mg u)
    (s:E≠0) (vn:V≠0) (wn:W≠0)
    (C:E.natDegree<V.natDegree+16)
    (G:2*E.natDegree<W.natDegree+16)
    (xy:(2*E.natDegree)%32≠(V.natDegree+E.natDegree)%32)
    (xz:(2*E.natDegree)%32≠W.natDegree%32)
    (yz:(V.natDegree+E.natDegree)%32≠W.natDegree%32)
    (U:R=V+(a*L+b*T+o*N+c)*E) (sw:R^2=W+H*(V*E)+(d*L+g*T+r*N+u)*E^2)
    (S:aLT L T N m) (z:aLT L T N e) (q:aLT L T N f)
    (k:m*E^2+e*R*E+f*R^2=0):m=0/\e=0/\f=0:=by
  have j:=z.add (q.scale n.p)
  obtain⟨u₁,p₁,h₁,l₁,a₁⟩:=gao w v x y j
  obtain⟨u₂,p₂,h₂,l₂,a₂⟩:=gao w (ey4 J n v) (ey4 M n x) (ey4 O n y) q
  have h:=((((S.add (z.scale I)).add (q.scale P)).add h₁).add h₂)
  have A:=(cvG (m+e*c+f*u+u₁+u₂)).mul (pow_ne_zero 2 s) (natDegree_pow E 2)
  rw[zero_add] at A
  have i:=gaw l₁ w.dd vn C _ s rfl
  have B:=gaw (Q:=E^2) l₂ w.dd wn (by rw[natDegree_pow];exact G) 1 one_ne_zero natDegree_one
  rw[mul_one,mul_one,add_zero] at B
  have t:=iPb w h j q A i B xy xz yz (by
    linear_combination k-e*E*U-f*sw-E^2*a₁-E^2*a₂)
  have l:e=0:=by simpa[t.2] using t.1
  exact⟨by simpa[l,t.2,s] using k,l,t.2⟩
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
variable {L T N D j k m n a b c p q r t x y z u v M:F[X]}
lemma afb.chf (h:afb x) (g:afb y):afb (x*y):=
 ⟨ajX h.p g.p,Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by rw[h.d,g.d]))⟩
lemma afb.cg7 (h:afb x) (g:afb y):afb (x+y):=
 ⟨u2Q h.p g.p,Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw[h.d,g.d];decide))⟩
lemma i9l (w:bG4 L T N D j k m n a b c)
 (r:al7 L T x) (f:al7 L T y):
 aLT L T N (x+y*L^4)/\(x+y*L^4=0->x=0/\y=0):=by
 have d:afb j:=⟨w.pj,w.dj⟩
 have u:afb n:=⟨w.pn,w.dq⟩
 have s:afb m:=⟨w.pm,w.dm⟩
 obtain⟨o,g,ho,hg,lg,eg⟩:=dCZ w.toParam120 (u.cg7 ((d.chf d).chf d)) (s.cg7 (d.chf d)) f
 have l:=r.add ((f.scale (u2Q (ajX (ajX w.pj w.pj) w.pk) (ajX w.pk w.pk))).add ho)
 have v:L^4=N+((n+j*j*j)*L+(m+j*j)*T)+(j*j*k+k*k):=by
  rw[show 4=2*2 by decide,pow_mul,w.ll,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,w.tt,w.ll]
  ring
 have h:x+y*L^4=x+(y*(j*j*k+k*k)+o)+(g+y)*N:=by
  rw[v];linear_combination eg
 refine⟨⟨_,_,l,hg.add f,h⟩,?_⟩
 intro e
 have z:=((aLT.eq0 w l (hg.add f)).1 (h.symm.trans e)).2
 have q:g=y:=by
  simpa only[add_assoc,CharTwo.add_self_eq_zero,add_zero,zero_add] using congrArg (fun t=>t+y) z
 have p:y=0:=by
  by_contra A
  rw[q] at lg
  have:=lg A;omega
 exact⟨by simpa [p] using e,p⟩
lemma eLB (w:bG4 L T N D j k m n a b c) (f g l o t x y z:F[X]):
 let p:=f^256+g^256*L+l^256*L^2+o^256*L^3+t^256*L^4+x^256*L^5+y^256*L^6+z^256*L^7
 aLT L T N p/\(p=0->f=0/\g=0/\l=0/\o=0/\t=0/\x=0/\y=0/\z=0):=by
 intro p
 have v:=az8 f g l o w.dl w.dt w.pj w.pk w.ll
 have u:=az8 t x y z w.dl w.dt w.pj w.pk w.ll
 have q:=i9l w v.1 u.1
 have e:p=(f^256+g^256*L+l^256*L^2+o^256*L^3)+(t^256+x^256*L+y^256*L^2+z^256*L^3)*L^4:=by unfold p;ring
 rw[e]
 refine⟨q.1,fun h=>?_⟩
 obtain⟨r,s⟩:=q.2 h
 obtain⟨a,b,c,d⟩:=v.2 r
 exact⟨a,b,c,d,u.2 s⟩
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
open Fq uoI
def fyJ:List BF64:=[iU 4396103948807705759,iU 11633079997705467418,iU 10262675492946651589,iU 18007914455893708085,iU 18301474935576762099]
def aYV:List BF64:=[iU 6881470817764151227,iU 4527068180289204206,iU 1580255629201082437,iU 6883092119886456327,iU 15704001240770764507]
def aEL:List BF64:=[iU 726514178781580272,iU 14630101366969938301,iU 557456476906232246,iU 84635929386557498]
def hWY:BF64:=iU 7671868555301768
def hWZ:BF64:=iU 7225884974884711506
def hWU:BF64:=iU 11677124383326883216
def hWV:BF64:=iU 9576953425637492254
def hW2:BF64:=iU 16221130941131767059
def cqe:List BF64:=[iU 9365273550423700524,iU 12196315139988160447,iU 4351768033929145628,iU 13314419174675038603,iU 17020920402517488704,iU 1]
def hWW:BF64:=iU 2050277389904451117
def hWX:BF64:=iU 18073301694001084946
def hW3:BF64:=iU 11036987841905399171
def aYX:BF64:=iU 7569165723121289138
def hW4:List BF64:=[iU 14507540657468855355,iU 9605351795903344506,iU 12650599774402462991,iU 6999958194050891920,iU 11585076597524068211,iU 5720810528518376241,iU 1]
private lemma iYX:sq bac =
 plus (plus fyJ (scale hWY apW)) (scale hWZ bac):=by decide +kernel
private lemma iYZ:FY =
 plus (plus (plus (plus aYV (scale hWU Ih)) (scale hWV apW)) (scale hW2 bac)) (shift 8 cqe):=by decide +kernel
private lemma iY0:sq FY =
 plus (plus (plus (plus (plus aEL (scale aYX aYV)) (scale hWW Ih)) (scale hWX apW)) (scale hW3 bac)) (shift 8 hW4):=by decide +kernel
lemma ey8 [IsAlgClosed F] (η:BF64 →+* F):
 let L:=linear η Ih
 let R:=linear η FY
 ∃ T N D j k m n f g i a b o c d s r h u:F[X],
  bG4 L T N D j k m n f g i/\afb a/\afb b/\afb o/\Mg c /\
  afb d/\afb s/\afb r/\afb h/\Mg u /\
  agF N/\h=C (η aYX)/\R=linear η aYV+(a*L+b*T+o*N+c) /\
  R^2=linear η aEL+h*linear η aYV+(d*L+s*T+r*N+u):=by
 intro L R
 let σ:BF64 →+* F[X]:=C.comp η
 have e (x:BF64):afb (σ x):=by
  obtain⟨q,y⟩:=IsAlgClosed.exists_pow_nat_eq (η x) (n:=256) (by decide)
  exact⟨⟨C q,by rw[<-map_pow,y];rfl⟩,natDegree_C _⟩
 obtain⟨T,V₀,W₀,N,_,_,j,k,m,n,_,_,_,_,_,t,
    dt,_,_,dn,_,_,_,_,_,_,_,_,_,_,pj,pk,pm,pn,_,_,_,_,_,_,
    ll,tt,_,_,eT,_,_,eN,_,_,ej,_,em,en0,_,_,_,_,_,et⟩:=aWp η
 rw[et,add_zero] at tt
 have l:Param120 L T N j k m n:=⟨Kt η Ih 7 ujt.1 ujt.2,dt,dn,by rw[ej,natDegree_C],
   by rw[em,natDegree_C],by rw[en0,natDegree_C],pj,pk,pm,pn,ll,tt⟩
 refine⟨T,N,linear η fyJ,j,k,m,n,0,σ hWY,σ hWZ,
   σ hWU,σ hWV,σ hW2,(linear η cqe)^256,σ hWW,σ hWX,σ hW3,σ aYX,(linear η hW4)^256,
   ⟨l,by rw[eN];exact Kt η bac 5 (by decide) (by decide +kernel),ujC η fyJ 4 (by decide),
    ⟨⟨0,by simp⟩,natDegree_zero⟩,e _,e _,?_⟩,e _,e _,e _,⟨_,rfl⟩,e _,e _,e _,e _,⟨_,rfl⟩,by rw[eN];exact add_linear _ _,rfl,?_,?_⟩
 · rw[eN,eT,zero_mul,zero_add]
   change (Fq.leval σ bac Polynomial.X)^2=_
   rw[<-Fq.lsq,iYX,Fq.afO,Fq.afO,Fq.amJ,Fq.amJ]
   rfl
 · rw[eN,eT]
   change Fq.leval σ FY Polynomial.X=_
   rw[iYZ,Fq.afO,Fq.afO,Fq.afO,Fq.afO,Fq.amJ,Fq.amJ,Fq.amJ,Fq.avk]
   simp only[<-add_assoc]
   rfl
 · rw[eN,eT]
   change (Fq.leval σ FY Polynomial.X)^2=_
   rw[<-Fq.lsq,iY0,Fq.afO,Fq.afO,Fq.afO,Fq.afO,Fq.afO,Fq.amJ,Fq.amJ,Fq.amJ,Fq.amJ,Fq.avk]
   simp only[<-add_assoc]
   rfl
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
open Fq uoI
def cgz (e r L:F[X]):Prop:=
 ∀ v00 v10 v20 v01 v11 v21 v02 v12 v22 v03 v13 v23 v04 v14 v24 v05 v15 v25 v06 v16 v26 v07 v17 v27:F[X],
  v00^256*e^2+
  v10^256*r*e+
  v20^256*r^2+
  v01^256*L*e^2+
  v11^256*L*r*e+
  v21^256*L*r^2+
  v02^256*L^2*e^2+
  v12^256*L^2*r*e+
  v22^256*L^2*r^2+
  v03^256*L^3*e^2+
  v13^256*L^3*r*e+
  v23^256*L^3*r^2+
  v04^256*L^4*e^2+
  v14^256*L^4*r*e+
  v24^256*L^4*r^2+
  v05^256*L^5*e^2+
  v15^256*L^5*r*e+
  v25^256*L^5*r^2+
  v06^256*L^6*e^2+
  v16^256*L^6*r*e+
  v26^256*L^6*r^2+
  v07^256*L^7*e^2+
  v17^256*L^7*r*e+
  v27^256*L^7*r^2=0 ->
  v00=0/\v10=0/\v20=0/\v01=0/\v11=0/\v21=0/\v02=0/\v12=0/\v22=0/\v03=0/\v13=0/\v23=0/\v04=0/\v14=0/\v24=0/\v05=0/\v15=0/\v25=0/\v06=0/\v16=0/\v26=0/\v07=0/\v17=0/\v27=0
lemma dyB {e R L T N D j k m n f g i a b o c d s r h u V W:F[X]}
 (w:bG4 L T N D j k m n f g i) (pa:afb a) (pb:afb b) (po:afb o)
 (pc:Mg c) (pd:afb d) (ps:afb s) (pr:afb r) (ph:afb h) (pu:Mg u)
 (en:e≠0) (vn:V≠0) (wn:W≠0)
 (dv:e.natDegree<V.natDegree+16) (dw:2*e.natDegree<W.natDegree+16)
 (xy:(2*e.natDegree)%32≠(V.natDegree+e.natDegree)%32)
 (xz:(2*e.natDegree)%32≠W.natDegree%32)
 (yz:(V.natDegree+e.natDegree)%32≠W.natDegree%32)
 (rv:R=V+(a*L+b*T+o*N+c)*e) (sw:R^2=W+h*(V*e)+(d*L+s*T+r*N+u)*e^2):
 cgz e R L:=by
 intro l A M p B O q C P t E Q v G S x H U y I wa z J wb hz
 have h0:=eLB w l p q t v x y z
 have h1:=eLB w A B C E G H I J
 have h2:=eLB w M O P Q S U wa wb
 obtain⟨x₀,x₁,x₂⟩:=dHR w pa pb pd ps po pr ph pc pu en vn wn dv dw xy xz yz rv sw h0.1 h1.1 h2.1 (by linear_combination hz)
 obtain⟨zv00,zv01,zv02,zv03,zv04,zv05,zv06,zv07⟩:=h0.2 x₀
 obtain⟨zv10,zv11,zv12,zv13,zv14,zv15,zv16,zv17⟩:=h1.2 x₁
 obtain⟨zv20,zv21,zv22,zv23,zv24,zv25,zv26,zv27⟩:=h2.2 x₂
 exact⟨zv00,zv10,zv20,zv01,zv11,zv21,zv02,zv12,zv22,zv03,zv13,zv23,zv04,zv14,zv24,zv05,zv15,zv25,zv06,zv16,zv26,zv07,zv17,zv27⟩
lemma iO7 [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (y:e≠0)
 (O:p.natDegree<e.natDegree+16)
 (E:p.natDegree≠e.natDegree+4) (M:p.natDegree≠e.natDegree+8):
 cgz e (e*linear η FY+p) (linear η Ih):=by
 obtain⟨T,N,D,j,k,m,n,f,g,i,a,b,o,c,d,s,r,h,u,w,pa,pb,po,pc,pd,ps,pr,ph,pu,_,_,rv,sw⟩:=ey8 η
 let V:=e*linear η aYV+p
 let W:=e^2*linear η aEL+p^2-h*(p*e)
 have H:(linear η aYV).natDegree=16:=Kt η aYV 4 (by decide) (by decide +kernel)
 have J:(linear η aEL).natDegree=8:=Kt η aEL 3 (by decide) (by decide +kernel)
 have l:linear η aYV≠0:=by intro v;rw[v,natDegree_zero] at H;omega
 have x:linear η aEL≠0:=by intro v;rw[v,natDegree_zero] at J;omega
 have A:V.natDegree=e.natDegree+16:=by
  have d:=natDegree_mul y l
  unfold V
  rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 have B:W.natDegree=max (2*e.natDegree+8) (2*p.natDegree):=by
  have q:=natDegree_mul (pow_ne_zero 2 y) x
  rw[natDegree_pow] at q
  have P:=(natDegree_pow p 2)
  have k:(h*(p*e)).natDegree<=p.natDegree+e.natDegree:=by
   exact natDegree_mul_le.trans (by rw[ph.d,zero_add];exact natDegree_mul_le)
  have C:(e^2*linear η aEL+p^2).natDegree=max (2*e.natDegree+8) (2*p.natDegree):=by
   rcases lt_or_gt_of_ne E with t|t
   ·rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
   rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
  unfold W
  rw[natDegree_sub_eq_left_of_natDegree_lt (by omega),C]
 have G:V≠0:=by intro z;rw[z,natDegree_zero] at A;omega
 have I:W≠0:=by intro z;rw[z,natDegree_zero] at B;omega
 apply dyB w pa pb po pc pd ps pr ph pu y G I (by omega) (by omega)
    (by omega) (by omega) (by omega)
 ·unfold V;rw[rv];ring
 ·unfold W V;rw[add_pow_char _ _ 2,mul_pow,sw];ring
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
open Fq uoI
private lemma i9A (η:BF64 →+* F) {e p B J:F[X]}
  (l:0<e.natDegree) (f:IsCoprime p e)
  (b:B.natDegree=0) (j:J.natDegree=0)
  (V W:F[X]) (v:V=e*linear η aYV+p)
  (w:W=e^2*linear η aEL+p^2-C (η aYX)*p*e-B*(V*e)-J*e^2):
  e.natDegree<=W.natDegree:=by
 by_contra! a
 obtain⟨U,R,rl,eq⟩:=brf e p l
 have k:e≠0:=by intro z;rw[z,natDegree_zero] at l;omega
 have o:R≠0:=by
  intro z
  have A:e∣p:=⟨U,by rw[<-eq,z,zero_add]⟩
  have g:=f.isUnit_of_dvd' A (dvd_refl e)
  have:=natDegree_eq_zero_of_isUnit g
  omega
 let H:=C (η aYX)+B
 let P:=linear η aEL+U^2-C (η aYX)*U-B*(linear η aYV+U)-J
 have n:W=e^2*P+(R^2-H*R*e):=by
  rw[w,v,<-eq,add_pow_char _ _ 2];unfold H P;ring
 have r:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
 have G:(R^2-H*R*e).natDegree<2*e.natDegree:=by
  have E:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  rw[natDegree_pow]
  omega
 have c:P=0:=by
  by_contra u
  have d:=natDegree_mul (pow_ne_zero 2 k) u
  rw[natDegree_pow] at d
  rw[n,natDegree_add_eq_left_of_natDegree_lt (by omega)] at a
  omega
 have y:H=0:=by
  by_contra m
  have d:=natDegree_mul (mul_ne_zero m o) k
  rw[natDegree_mul m o,r] at d
  have:=natDegree_pow R 2
  rw[n,c,mul_zero,zero_add,natDegree_sub_eq_right_of_natDegree_lt (by omega)] at a
  omega
 have t:B=C (η aYX):=by
  rw[eq_neg_of_add_eq_zero_right y,CharTwo.neg_eq]
 have q:linear η aEL+C (η aYX)*linear η aYV+0*linear η apW+J+U^2=0:=by
  unfold P at c
  rw[t] at c
  simp only[sub_eq_add_neg,CharTwo.neg_eq] at c
  linear_combination c-C (η aYX)*U*CharTwo.two_eq_zero (R:=F[X])
 have s:(U^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm U,CharTwo.add_self_eq_zero]
 have h:=congrArg derivative q
 rw[derivative_add,s,add_zero,derivative_add,eq_C_of_natDegree_eq_zero j,
  derivative_C,add_zero,map_zero] at h
 have d:=congrArg (fun x:F[X]=>x.coeff 0) h
 have first (xs:List BF64):(linear η xs).coeff 1=η (Gg xs 0):=uek η xs 0
 simp only[zero_mul,add_zero,coeff_derivative,coeff_zero,Nat.cast_zero,zero_add,mul_one,coeff_add,coeff_C_mul,first] at d
 have D:Gg aEL 0+aYX*Gg aYV 0≠0:=by decide +kernel
 exact(map_ne_zero η).mpr D (by rw[map_add,map_mul];simpa using d)
private def dL5 {K:Type} [Field K] (h a b c d e:K):=
 (((a^2+h^2*b)^2+h^6*c)^2+h^14*d)^2+h^30*e
private lemma jRG:
 dL5 aYX (Gg aEL 0) (Gg aEL 1) (Gg aEL 2)
  (Gg aEL 3) (Gg aEL 4)≠0:=by decide +kernel
private lemma i1G (h c a b d:F):
 dL5 h (h*c) (c^2+h*a) (a^2+h*b) (b^2+h*d) (d^2)=0:=by
 unfold dL5
 have e:(h*c)^2+h^2*(c^2+h*a)=h^3*a:=by
  rw[mul_pow,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have f:(h^3*a)^2+h^6*(a^2+h*b)=h^7*b:=by
  rw[mul_pow,<-pow_mul,show 3*2=6 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have g:(h^7*b)^2+h^14*(b^2+h*d)=h^15*d:=by
  rw[mul_pow,<-pow_mul,show 7*2=14 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 rw[e,f,g,mul_pow,<-pow_mul,show 15*2=30 by decide,CharTwo.add_self_eq_zero]
private lemma iOY (η:BF64 →+* F) (A:F[X]) (d:A.natDegree<=8):
 0 < (linear η aEL+A^2-C (η aYX)*A).natDegree:=by
 by_contra! e
 have a (n:ℕ):η (Gg aEL n)=(A^2).coeff (2^n) + η aYX*A.coeff (2^n):=by
  have b:=coeff_eq_zero_of_natDegree_lt (e.trans_lt (show 0 < 2^n by positivity))
  rw[coeff_sub,coeff_add,uek,coeff_C_mul] at b
  have t:=eq_sub_of_add_eq (sub_eq_zero.mp b)
  rw[t,sub_eq_add_neg,CharTwo.neg_eq,add_comm]
 have c:=(map_ne_zero η).mpr jRG
 simp only[dL5,map_add,map_mul,map_pow,a,ML.bWC] at c
 apply c
 norm_num[coeff_eq_zero_of_natDegree_lt (d.trans_lt (show 8<16 by decide))]
 exact i1G _ _ _ _ _
private lemma iNk (η:BF64 →+* F) {e p:F[X]} (c:e≠0)
 (g:p.natDegree<=e.natDegree+8):
 2*e.natDegree < (e^2*linear η aEL+p^2-C (η aYX)*p*e).natDegree:=by
 obtain⟨A,B,bl,ef⟩ : ∃ A B:F[X],B.natDegree<=e.natDegree/\B+e*A=p:=by
  by_cases l:0<e.natDegree
  ·obtain⟨A,B,b,t⟩:=ML.brf e p l
   exact⟨A,B,b.le,t⟩
  have a:e=C (e.coeff 0):=eq_C_of_natDegree_eq_zero (by omega)
  have m:e.coeff 0≠0:=by intro k;rw[k,map_zero] at a;exact c a
  have d:e*C ((e.coeff 0)⁻¹)=1:=by
   calc
    _=C (e.coeff 0)*C ((e.coeff 0)⁻¹):=congrArg (· * C ((e.coeff 0)⁻¹)) a
    _=1:=by rw[<-map_mul,mul_inv_cancel₀ m,map_one]
  exact⟨C ((e.coeff 0)⁻¹)*p,0,by simp,by rw[zero_add,<-mul_assoc,d,one_mul]⟩
 have f:=ML.cNt A B e p _ c g bl ef
 have o:=iOY η A f
 have n:linear η aEL + A^2-C (η aYX)*A≠0:=by
  intro z;rw[z,natDegree_zero] at o;omega
 have h:=natDegree_mul (pow_ne_zero 2 c) n
 rw[natDegree_pow] at h
 have t:(B^2-C (η aYX)*B*e).natDegree<=2*e.natDegree:=by
   apply(natDegree_sub_le _ _).trans
   rw[natDegree_pow]
   exact max_le (by omega) (natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega)))
 have j:e^2*linear η aEL+p^2-C (η aYX)*p*e =
   e^2*(linear η aEL+A^2-C (η aYX)*A)+(B^2-C (η aYX)*B*e):=by
  rw[<- ef,add_pow_char _ _ 2];ring
 rw[j,natDegree_add_eq_left_of_natDegree_lt (by omega)]
 omega
lemma irm [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (x:e≠0)
 (R:p.natDegree<e.natDegree+16)
 (Q:p.natDegree=e.natDegree+8->0<e.natDegree/\e.natDegree<16) (A:IsCoprime p e):
 cgz e (e*linear η FY+p) (linear η Ih):=by
 obtain⟨T,N,D,j,k,m,n,f,g,i,a,b,o,c,d,s,r,h,u,w,pa,pb,po,pc,pd,ps,pr,ph,pu,_,eh,rv,sw⟩:=ey8 η
 let V:=e*linear η aYV+p
 let l:=e^2*linear η aEL+p^2-h*(p*e)
 have vx:(linear η aYV).natDegree=16:=Kt η aYV 4 (by decide) (by decide +kernel)
 have wx:(linear η aEL).natDegree=8:=Kt η aEL 3 (by decide) (by decide +kernel)
 have y:linear η aYV≠0:=by intro v;rw[v,natDegree_zero] at vx;omega
 have M:linear η aEL≠0:=by intro v;rw[v,natDegree_zero] at wx;omega
 have O:V.natDegree=e.natDegree+16:=by
  have d:=natDegree_mul x y
  unfold V
  rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 have H:V≠0:=by intro z;rw[z,natDegree_zero] at O;omega
 by_cases g:p.natDegree=e.natDegree+8
 · obtain⟨he,sm⟩:=Q g
   have P:=natDegree_mul H x
   have de:=natDegree_pow e 2
   obtain⟨B,J,dB,dJ,lw,ne,nu⟩:=bEQ l (V*e) (e^2)
     (by omega) (by omega) (by omega)
   let W:=l-B*(V*e)-J*e^2
   change W.natDegree≠(V*e).natDegree at ne
   change W.natDegree≠(e^2).natDegree at nu
   have S:W=e^2*linear η aEL+p^2-C (η aYX)*p*e-B*(V*e)-J*e^2:=by
     unfold W l;rw[eh,mul_assoc]
   have q:=i9A η he A dB dJ V W rfl S
   have I:W≠0:=by intro z;rw[z,natDegree_zero] at q;omega
   have U:W.natDegree<=2*e.natDegree+16:=by
    apply lw.trans
    unfold l
    apply(natDegree_sub_le _ _).trans
    have:=ph.d
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by rw[natDegree_pow];omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add le_rfl natDegree_mul_le).trans (by omega)))
   have E:afb (h+B):=ph.cg7 ⟨u6g dB,dB⟩
   have G:Mg (u+J):=u2Q pu (u6g dJ)
   apply dyB w pa pb po pc pd ps pr E G x H I (by omega) (by omega)
     (by omega) (by omega) (by omega)
   ·unfold V;rw[rv];ring
   ·unfold W l V;rw[add_pow_char _ _ 2,mul_pow,sw];ring
 by_cases t:p.natDegree=e.natDegree+4
 · have q:2*e.natDegree<l.natDegree:=by
    unfold l
    rw[eh,<-mul_assoc]
    exact iNk η x (by omega)
   have U:l.natDegree<=2*e.natDegree+8:=by
    unfold l
    apply(natDegree_sub_le _ _).trans
    have:=ph.d
    have:=natDegree_pow e 2
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by rw[natDegree_pow];omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add le_rfl natDegree_mul_le).trans (by omega)))
   have I:l≠0:=by intro z;rw[z,natDegree_zero] at q;omega
   apply dyB w pa pb po pc pd ps pr ph pu x H I (by omega) (by omega)
     (by omega) (by omega) (by omega)
   ·unfold V;rw[rv];ring
   ·unfold l V;rw[add_pow_char _ _ 2,mul_pow,sw];ring
 exact iO7 η x R t g
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 15500
namespace ProximityPrize.SubmissionBinaryLower.DE.afz.oct
open Polynomial Fq uoI ujy
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
local notation (priority:=high) "X" => Polynomial.X
variable {S:Source F} {p h l:F[X]}
private def loc (w:Fin 3->Fin 8->F[X]) (e p h l:F[X]):F[X][X]:=
 ∑ i, ∑ j,step (w i j) * (C e*OX h + C p)^i.val * C e^(2-i.val) * OX l^j.val
private lemma ada {w:Fin 3->Fin 8->F[X]} {e:F[X]} {k d:ℕ}
 (c: ∀ i j,(w i j).natDegree<=k) (a:e.natDegree<=d) (b:p.natDegree<=d):
 (Bivariate.swap (loc w e p h l)).natDegree<=k+2*d:=by
 simp only[loc,map_sum,map_mul,map_add,map_pow,esQ,esP,Bivariate.swap_C]
 apply natDegree_sum_le_of_forall_le
 intro i _
 apply natDegree_sum_le_of_forall_le
 intro j _
 have m:(OX e * C h + OX p).natDegree<=d:=
  (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans
   (by rw[natDegree_C,add_zero];exact(aev e).trans a)) ((aev p).trans b))
 apply natDegree_mul_le.trans
 rw[natDegree_pow,natDegree_C,mul_zero,add_zero]
 apply natDegree_mul_le.trans
 rw[natDegree_pow]
 apply(Nat.add_le_add natDegree_mul_le (Nat.mul_le_mul_left _ ((aev e).trans a))).trans
 rw[natDegree_pow]
 apply(Nat.add_le_add_right (Nat.add_le_add ((bGx _).trans (c i j)) (Nat.mul_le_mul_left _ m)) _).trans
 rw[add_assoc,<-add_mul,show i.val+(2-i.val)=2 by omega]
private lemma cTy {A:Type} [CommRing A] (σ:F →+* A) (x y:A)
 (w:Fin 3->Fin 8->F[X]) (e p h l:F[X]):
 see σ y x (loc w e p h l) =
 ∑ i,∑ j,(w i j).eval₂ σ (x+y)*(e.eval₂ σ x*h.eval₂ σ y + p.eval₂ σ x)^i.val *
  (e.eval₂ σ x)^(2-i.val) * (l.eval₂ σ y)^j.val:=by
 simp only[loc,map_sum,map_mul,map_add,map_pow,ajZ,bO4,ats,add_comm]
private lemma cRL {w:Fin 3->Fin 8->F[X]} (f:Frame S 256 8192 h l p)
 (g:(∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(7-j.val))=0)
 (x:F) (d:S.J.eval x=0/\S.U.eval x=0/\S.e.eval x≠0):
 X^256∣(loc w S.e p h l).map (evalRingHom x):=by
 let I:=Ideal.span ({(X:F[X])^256}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X] →+* A:=Ideal.Quotient.mk I
 rw[<- Ideal.mem_span_singleton,<-Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with G|o
 ·exact Subsingleton.elim _ _
 letI:Nontrivial A:=o
 let σ:F →+* A:=q.comp C
 let y:=q X
 let a:=σ x
 haveI:CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil:y^(2^8)=0:=by
  unfold y
  rw[<-map_pow]
  exact(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have b (t:F[X]):t.eval₂ σ a=σ (t.eval x):=eval₂_at_apply _ _
 have r:IsUnit (S.e.eval₂ σ a):=by rw[b];exact(isUnit_iff_ne_zero.mpr d.2.2).map σ
 have n:S.e.eval₂ σ a*h.eval₂ σ a=p.eval₂ σ a:=by
  have z:S.J.eval₂ σ a=0:=by rw[b,d.1,map_zero]
  rw[f.ej,eval₂_add,eval₂_mul,mul_comm] at z
  simpa only[CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
 have m:S.e.eval₂ σ a*h.eval₂ σ y+p.eval₂ σ a=S.e.eval₂ σ a*h.eval₂ σ (a+y):=by
  rw[f.high A σ a y,<-n,mul_add,add_comm]
 have u:S.U.eval₂ σ (a+y)=l.eval₂ σ y * (S.e.eval₂ σ a)^256:=by
  have z:S.U.eval₂ σ a=0:=by rw[b,d.2.1,map_zero]
  rw[f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow] at z
  rw[f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.low A σ a y,
    show (256:ℕ)=2^8 by decide,axz σ a y 8 nil,axz σ a y 8 nil]
  linear_combination z
 have c:(q.comp (mapRingHom (evalRingHom x))) =
  (see σ y a):=by
  ext<;>simp[see,σ,a,y]
 change (q.comp (mapRingHom (evalRingHom x))) (loc w S.e p h l)=0
 rw[c]
 rw[cTy,m]
 apply(r.pow 1792).mul_right_inj.mp
 rw[mul_zero]
 have k:=congrArg (eval₂RingHom σ (a+y)) g
 simp only[map_zero,map_sum,map_mul,map_pow,coe_eval₂RingHom,u,
   show (256:ℕ)=2^8 by decide,axz σ a y 8 nil] at k
 rw[<- mul_zero ((S.e.eval₂ σ a)^2),<-k]
 simp only[Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 rw[mul_pow,mul_pow]
 have D:=show i.val+(2-i.val)=2 by omega
 have E:=show j.val+(7-j.val)=7 by omega
 generalize (S.e.eval₂ σ a)=v
 have s:v^i.val * v^(2-i.val)=v^2:=by rw[<-pow_add,D]
 have B:(v^(2^8))^j.val * (v^(2^8))^(7-j.val)=v^1792:=by rw[<-pow_add,E,<-pow_mul];rfl
 linear_combination (w i j).eval₂ σ (a+y)*(h.eval₂ σ (a+y))^i.val*(l.eval₂ σ y)^j.val *
   (v^1792*s-v^2*B)
private def expand (e r L a k t b l u c m v d n w f o x g p y h q z j s A:F[X]):F[X][X]:=
 C (e^2)*OX a +
 C (r*e)*OX k +
 C (r^2)*OX t +
 C (L*e^2)*OX b +
 C (L*r*e)*OX l +
 C (L*r^2)*OX u +
 C (L^2*e^2)*OX c +
 C (L^2*r*e)*OX m +
 C (L^2*r^2)*OX v +
 C (L^3*e^2)*OX d +
 C (L^3*r*e)*OX n +
 C (L^3*r^2)*OX w +
 C (L^4*e^2)*OX f +
 C (L^4*r*e)*OX o +
 C (L^4*r^2)*OX x +
 C (L^5*e^2)*OX g +
 C (L^5*r*e)*OX p +
 C (L^5*r^2)*OX y +
 C (L^6*e^2)*OX h +
 C (L^6*r*e)*OX q +
 C (L^6*r^2)*OX z +
 C (L^7*e^2)*OX j +
 C (L^7*r*e)*OX s +
 C (L^7*r^2)*OX A
private lemma kill [PerfectRing F 2] {e r L:F[X]} (M:cgz e r L)
 (c m A d o B f q D g s E h u G j w H k x I l y J:F[X])
 (N:(X+C X)^256∣expand e r L c m A d o B f q D g s E h u G j w H k x I l y J):
 c=0/\m=0/\A=0/\d=0/\o=0/\B=0/\f=0/\q=0/\D=0/\g=0/\s=0/\E=0/\h=0/\u=0/\G=0/\j=0/\w=0/\H=0/\k=0/\x=0/\I=0/\l=0/\y=0/\J=0:=by
 have a (t:ℕ):
   residue 256 t c=0/\residue 256 t m=0/\residue 256 t A=0/\residue 256 t d=0/\residue 256 t o=0/\residue 256 t B=0/\residue 256 t f=0/\residue 256 t q=0/\residue 256 t D=0/\residue 256 t g=0/\residue 256 t s=0/\residue 256 t E=0/\residue 256 t h=0/\residue 256 t u=0/\residue 256 t G=0/\residue 256 t j=0/\residue 256 t w=0/\residue 256 t H=0/\residue 256 t k=0/\residue 256 t x=0/\residue 256 t I=0/\residue 256 t l=0/\residue 256 t y=0/\residue 256 t J=0:=by
  have z:=fxL t N
  simp only[expand,eiZ,eval_add,fxK] at z
  obtain⟨v00',hv00⟩ := uq5 t c
  obtain⟨v10',hv10⟩ := uq5 t m
  obtain⟨v20',hv20⟩ := uq5 t A
  obtain⟨v01',hv01⟩ := uq5 t d
  obtain⟨v11',hv11⟩ := uq5 t o
  obtain⟨v21',hv21⟩ := uq5 t B
  obtain⟨v02',hv02⟩ := uq5 t f
  obtain⟨v12',hv12⟩ := uq5 t q
  obtain⟨v22',hv22⟩ := uq5 t D
  obtain⟨v03',hv03⟩ := uq5 t g
  obtain⟨v13',hv13⟩ := uq5 t s
  obtain⟨v23',hv23⟩ := uq5 t E
  obtain⟨v04',hv04⟩ := uq5 t h
  obtain⟨v14',hv14⟩ := uq5 t u
  obtain⟨v24',hv24⟩ := uq5 t G
  obtain⟨v05',hv05⟩ := uq5 t j
  obtain⟨v15',hv15⟩ := uq5 t w
  obtain⟨v25',hv25⟩ := uq5 t H
  obtain⟨v06',hv06⟩ := uq5 t k
  obtain⟨v16',hv16⟩ := uq5 t x
  obtain⟨v26',hv26⟩ := uq5 t I
  obtain⟨v07',hv07⟩ := uq5 t l
  obtain⟨v17',hv17⟩ := uq5 t y
  obtain⟨v27',hv27⟩ := uq5 t J
  rw[hv00,hv10,hv20,hv01,hv11,hv21,hv02,hv12,hv22,hv03,hv13,hv23,hv04,hv14,hv24,hv05,hv15,hv25,hv06,hv16,hv26,hv07,hv17,hv27] at z ⊢
  obtain⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := M v00' v10' v20' v01' v11' v21' v02' v12' v22' v03' v13' v23' v04' v14' v24' v05' v15' v25' v06' v16' v26' v07' v17' v27' (by
   apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
   linear_combination z)
  simp
 have b (v:F[X]) (z: ∀ t,residue 256 t v=0):v=0:=by
  ext n
  simpa using congrArg (fun p:F[X]=>p.coeff n) (z (n%256))
 exact⟨b c (fun t=>(a t).1),
   b m (fun t=>(a t).2.1),
   b A (fun t=>(a t).2.2.1),
   b d (fun t=>(a t).2.2.2.1),
   b o (fun t=>(a t).2.2.2.2.1),
   b B (fun t=>(a t).2.2.2.2.2.1),
   b f (fun t=>(a t).2.2.2.2.2.2.1),
   b q (fun t=>(a t).2.2.2.2.2.2.2.1),
   b D (fun t=>(a t).2.2.2.2.2.2.2.2.1),
   b g (fun t=>(a t).2.2.2.2.2.2.2.2.2.1),
   b s (fun t=>(a t).2.2.2.2.2.2.2.2.2.2.1),
   b E (fun t=>(a t).2.2.2.2.2.2.2.2.2.2.2.1),
   b h (fun t=>(a t).2.2.2.2.2.2.2.2.2.2.2.2.1),
   b u (fun t=>(a t).2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   b G (fun t=>(a t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   b j (fun t=>(a t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   b w (fun t=>(a t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   b H (fun t=>(a t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   b k (fun t=>(a t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   b x (fun t=>(a t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   b I (fun t=>(a t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   b l (fun t=>(a t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   b y (fun t=>(a t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   b J (fun t=>(a t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩
private lemma ident {e:F[X]} (w:Fin 3->Fin 8->F[X]) (d:agF h) (f:agF l):
 taylorAlgHom X (loc w e p h l) =
 expand e (e*h+p) l
  (w 0 0+w 0 1*l+w 0 2*l^2+w 0 3*l^3+w 0 4*l^4+w 0 5*l^5+w 0 6*l^6+w 0 7*l^7+w 1 0*h+w 1 1*h*l+w 1 2*h*l^2+w 1 3*h*l^3+w 1 4*h*l^4+w 1 5*h*l^5+w 1 6*h*l^6+w 1 7*h*l^7+w 2 0*h^2+w 2 1*h^2*l+w 2 2*h^2*l^2+w 2 3*h^2*l^3+w 2 4*h^2*l^4+w 2 5*h^2*l^5+w 2 6*h^2*l^6+w 2 7*h^2*l^7)
  (w 1 0+w 1 1*l+w 1 2*l^2+w 1 3*l^3+w 1 4*l^4+w 1 5*l^5+w 1 6*l^6+w 1 7*l^7)
  (w 2 0+w 2 1*l+w 2 2*l^2+w 2 3*l^3+w 2 4*l^4+w 2 5*l^5+w 2 6*l^6+w 2 7*l^7)
  (w 0 1+w 0 3*l^2+w 0 5*l^4+w 0 7*l^6+w 1 1*h+w 1 3*h*l^2+w 1 5*h*l^4+w 1 7*h*l^6+w 2 1*h^2+w 2 3*h^2*l^2+w 2 5*h^2*l^4+w 2 7*h^2*l^6)
  (w 1 1+w 1 3*l^2+w 1 5*l^4+w 1 7*l^6)
  (w 2 1+w 2 3*l^2+w 2 5*l^4+w 2 7*l^6)
  (w 0 2+w 0 3*l+w 0 6*l^4+w 0 7*l^5+w 1 2*h+w 1 3*h*l+w 1 6*h*l^4+w 1 7*h*l^5+w 2 2*h^2+w 2 3*h^2*l+w 2 6*h^2*l^4+w 2 7*h^2*l^5)
  (w 1 2+w 1 3*l+w 1 6*l^4+w 1 7*l^5)
  (w 2 2+w 2 3*l+w 2 6*l^4+w 2 7*l^5)
  (w 0 3+w 0 7*l^4+w 1 3*h+w 1 7*h*l^4+w 2 3*h^2+w 2 7*h^2*l^4)
  (w 1 3+w 1 7*l^4)
  (w 2 3+w 2 7*l^4)
  (w 0 4+w 0 5*l+w 0 6*l^2+w 0 7*l^3+w 1 4*h+w 1 5*h*l+w 1 6*h*l^2+w 1 7*h*l^3+w 2 4*h^2+w 2 5*h^2*l+w 2 6*h^2*l^2+w 2 7*h^2*l^3)
  (w 1 4+w 1 5*l+w 1 6*l^2+w 1 7*l^3)
  (w 2 4+w 2 5*l+w 2 6*l^2+w 2 7*l^3)
  (w 0 5+w 0 7*l^2+w 1 5*h+w 1 7*h*l^2+w 2 5*h^2+w 2 7*h^2*l^2)
  (w 1 5+w 1 7*l^2)
  (w 2 5+w 2 7*l^2)
  (w 0 6+w 0 7*l+w 1 6*h+w 1 7*h*l+w 2 6*h^2+w 2 7*h^2*l)
  (w 1 6+w 1 7*l)
  (w 2 6+w 2 7*l)
  (w 0 7+w 1 7*h+w 2 7*h^2)
  (w 1 7)
  (w 2 7):=by
 have c (v:F[X]):taylorAlgHom X (C v)=C v:=taylor_C _ _
 simp only[loc,map_sum,map_mul,map_add,map_pow,c,fyE,aUZ _ d,aUZ _ f,
   Fin.sum_univ_three,Fin.sum_univ_eight,show (3:Fin 8).val=3 by rfl,show (4:Fin 8).val=4 by rfl,show (5:Fin 8).val=5 by rfl,show (6:Fin 8).val=6 by rfl,show (7:Fin 8).val=7 by rfl,Fin.val_zero,Fin.val_one,Fin.val_two,Nat.sub_zero,
   show (2:ℕ)-1=1 by decide,Nat.sub_self,pow_zero,pow_one,mul_one]
 simp only[expand,OX,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
   show ∀ a b:F[X][X],(a+b)^7=(a+b)^4*(a+b)^3 from fun a b=>by rw[<-pow_add],
   show ∀ a b:F[X][X],(a+b)^6=(a+b)^4*(a+b)^2 from fun a b=>by rw[<-pow_add],
   show ∀ a b:F[X][X],(a+b)^5=(a+b)^4*(a+b) from fun a b=>by rw[<-pow_succ],
   show ∀ a b:F[X][X],(a+b)^4=a^4+b^4 from fun a b=>add_pow_expChar_pow a b 2 2,
   show ∀ a b:F[X][X],(a+b)^3=(a^2+b^2)*(a+b) from fun a b=>by rw[pow_succ,add_pow_char _ _ 2],
   add_pow_char _ _ 2]
 ring_nf
 simp only[CharTwo.two_eq_zero,mul_zero,add_zero,zero_add]
private lemma ct7 [PerfectRing F 2] {c:ℕ} {R:Finset F} (f:Frame S 256 8192 h l p)
 (o:agz S R) (EV:46*c+2*c < R.card) (g:S.e.natDegree<=c) (k:p.natDegree<=c)
 (a:cgz S.e (S.e*h+p) l)
 (w:Fin 3->Fin 8->F[X]) (m: ∀ i j,(w i j).natDegree<=46*c)
 (b:(∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(7-j.val))=0):
 ∀ i j,w i j=0:=by
 have d:=erN (loc w S.e p h l) ((ada m g k).trans_lt EV)
  (fun x n=>cRL f b x (o _ n))
 rw[ident w f.high f.low] at d
 obtain⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23⟩ := kill a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d
 simp only[z22,z23,zero_mul,add_zero] at z21
 simp only[z23,zero_mul,add_zero] at z20
 simp only[z22,zero_mul,add_zero] at z19
 simp only[z19,z20,z21,z22,z23,zero_mul,add_zero] at z18
 simp only[z23,zero_mul,add_zero] at z17
 simp only[z22,zero_mul,add_zero] at z16
 simp only[z16,z17,z21,z22,z23,zero_mul,add_zero] at z15
 simp only[z17,z20,z23,zero_mul,add_zero] at z14
 simp only[z16,z19,z22,zero_mul,add_zero] at z13
 simp only[z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,zero_mul,add_zero] at z12
 simp only[z23,zero_mul,add_zero] at z11
 simp only[z22,zero_mul,add_zero] at z10
 simp only[z10,z11,z21,z22,z23,zero_mul,add_zero] at z9
 simp only[z11,z20,z23,zero_mul,add_zero] at z8
 simp only[z10,z19,z22,zero_mul,add_zero] at z7
 simp only[z7,z8,z9,z10,z11,z18,z19,z20,z21,z22,z23,zero_mul,add_zero] at z6
 simp only[z11,z17,z23,zero_mul,add_zero] at z5
 simp only[z10,z16,z22,zero_mul,add_zero] at z4
 simp only[z4,z5,z9,z10,z11,z15,z16,z17,z21,z22,z23,zero_mul,add_zero] at z3
 simp only[z5,z8,z11,z14,z17,z20,z23,zero_mul,add_zero] at z2
 simp only[z4,z7,z10,z13,z16,z19,z22,zero_mul,add_zero] at z1
 simp only[z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,zero_mul,add_zero] at z0
 intro s t
 fin_cases s<;>fin_cases t<;>first | exact z0 | exact z1 | exact z2 | exact z3 | exact z4 | exact z5 | exact z6 | exact z7 | exact z8 | exact z9 | exact z10 | exact z11 | exact z12 | exact z13 | exact z14 | exact z15 | exact z16 | exact z17 | exact z18 | exact z19 | exact z20 | exact z21 | exact z22 | exact z23
lemma f9T [PerfectRing F 2] {R:Finset F} (f:Frame S 256 8192 h l p)
 (y:agz S R) (x:h.natDegree=8192)
 (o:cgz S.e (S.e*h+p) l):
 23 * R.card<=16384 + 7 * S.U.natDegree + 46*(S.U.natDegree/256):=by
 let c:=S.U.natDegree/256
 have d:256*c<=S.U.natDegree:=by unfold c;omega
 by_cases s:R.card<=48*c
 ·omega
 have top:=f.top
 have k:c=S.U.natDegree/256:=rfl
 have E:S.e.natDegree<=c:=by omega
 have G:p.natDegree<=c:=by omega
 have v:=f.u4e x (by decide) c (by omega)
 obtain⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z:Fin 3×Fin 8×Fin (46*c+1)):F[X]:=
   h^z.1.val * S.U^z.2.1.val * (S.e^256)^(7-z.2.1.val) * X^z.2.2.val
 have J (z):GQ S 2 (7*S.ℓ) (2*c+(46*c)) (B z):=by
  have H:GQ S 2 0 (2*c) (h^z.1.val):=by
   have q:=(v.1.pow (2-z.1.val)).mul (v.2.pow z.1.val)
   have n:z.1.val<=2:=by omega
   rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <- add_mul,Nat.sub_add_cancel n] at q
   exact q
  have I:GQ S 0 (7*S.ℓ) 0 (S.U^z.2.1.val * (S.e^256)^(7-z.2.1.val)):=by
   have q:=(pu.pow z.2.1.val).mul (pv.pow (7-z.2.1.val))
   rw[mul_zero,mul_zero,zero_add,<-add_mul,show z.2.1.val+(7-z.2.1.val)=7 by omega,
     f.len] at q
   rw[f.len]
   exact q
  simpa only[B,add_zero,zero_add,<-mul_assoc] using ((H.mul I).shift z.2.2.val).raise
    (c':=2*c+(46*c)) (by omega)
 have m (z):(B z).natDegree<=16384+7*S.U.natDegree+(46*c):=by
  have A:(h^z.1.val).natDegree<=16384:=by rw[natDegree_pow,x];omega
  have D:(S.U^z.2.1.val * (S.e^256)^(7-z.2.1.val)).natDegree<=7*S.U.natDegree:=by
   apply natDegree_mul_le.trans
   rw[natDegree_pow,natDegree_pow,natDegree_pow]
   apply(Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree<=S.U.natDegree by omega)) _).trans
   rw[<-add_mul,show z.2.1.val+(7-z.2.1.val)=7 by omega]
  unfold B
  rw[mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add A D)) (by rw[natDegree_X_pow];omega))
 have b (w:Fin 3×Fin 8×Fin (46*c+1)->F) (nz:w≠0):
  (∑ z,C (w z)*B z)≠0:=by
  intro n
  let r (i:Fin 3) (j:Fin 8):F[X]:=row (fun t:Fin (46*c+1)=>w (i,j,t))
  have u:(∑ i,∑ j,r i j * h^i.val * S.U^j.val * (S.e^256)^(7-j.val))=0:=by
   rw[<-n,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   rw[Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw[Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have M:=ct7 (c:=c) f y (by omega) E G o r (fun _ _=>arF _) u
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t:Fin (46*c+1)=>w (i,j,t)) (M i j) t
 have g:(2*c+(46*c)+1)*23 < Fintype.card (Fin 3×Fin 8×Fin (46*c+1)):=by
   simp only[Fintype.card_prod,Fintype.card_fin]
   omega
 obtain⟨Q,qn,qd,jS⟩ := atq S B 2 (7*S.ℓ) (2*c+(46*c)) 23 _ J m b
    (by rw[f.len];decide) g
 have a:Pb S ((16384+7*S.U.natDegree+(46*c))/23):=⟨23,by decide,Q,qn,by omega,jS⟩
 have N:=aju a y
 omega
end
end ProximityPrize.SubmissionBinaryLower.DE.afz.oct
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
open ujy
variable {S:Source F} {p h l:F[X]} {G:Finset F}
lemma jlN (f:Frame S 256 8192 h l p) (c:agz S G) (a:h.natDegree=8192)
 (g:S.e.natDegree=16) (d:p.natDegree=24):G.card<=2790:=by
 have top:=f.top
 obtain⟨_,_,pu,_⟩:=f.pack le_rfl
 let i (z:Fin 20):=z.val/4
 let k (z:Fin 20):=z.val%4
 have use:=Trunc.eq4 f c a (by omega) (t:=2048) (u:=0) (T:=S.U) (by decide)
   (by omega) (by rw[zero_mul];exact pu) 4 3 1824 19 20 38912 i k
   (by unfold i k;decide) (by unfold i k;decide)
   (by intro z y m n j o b;unfold i k at b;apply Fin.ext;omega)
   (by decide) (by decide) (by omega)
 omega
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
open Fq uoI ujy
lemma iBf [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (M:e≠0)
 (S:p.natDegree=e.natDegree+32):
 cgz e (e*linear η FY+p) (linear η Ih) \/
 ∃ H P:F[X],agF H/\H.natDegree=8192/\P.natDegree<=e.natDegree+29 /\
    H*e+P=linear η FY*e+p:=by
 obtain⟨T,N,D,j,k,m,n,f,g,i,a,b,o,c,d,s,r,h,u,w,pa,pb,po,pc,pd,ps,pr,ph,pu,na,_,rv,sw⟩:=ey8 η
 have O:=w.ne
 have nn:N≠0:=by intro t;rw[t,natDegree_zero] at O;omega
 have de:=natDegree_mul nn M
 obtain⟨K,dk,le,ne,_⟩:=a9s p (N*e) (by omega)
 let P:=p-K*(N*e)
 have lt:P.natDegree<e.natDegree+32:=by unfold P;omega
 have C:p=P+K*(N*e):=by unfold P;ring
 by_cases E:P.natDegree<=e.natDegree+29
 · right
   refine⟨linear η FY+K*N,P,?_,?_,E,?_⟩
   · rw[eq_C_of_natDegree_eq_zero dk]
     intro A _ _ σ x y
     simp only[eval₂_add,eval₂_mul,eval₂_C,na A σ x y,add_linear η FY A σ x y]
     ring
   · have l:=(natDegree_mul_le (p:=K) (q:=N))
     have d:(linear η FY).natDegree=8192:=Kt η FY 13 unA.1 unA.2
     rw[natDegree_add_eq_left_of_natDegree_lt (by omega),d]
   ·linear_combination -C
 left
 have G:afb K:=⟨u6g dk,dk⟩
 have v:afb (K^2):=by rw[pow_two];exact G.chf G
 let V:=e*linear η aYV+P
 let W:=e^2*(linear η aEL+K^2*D)+P^2-h*(P*e)
 have vx:(linear η aYV).natDegree=16:=Kt η aYV 4 (by decide) (by decide +kernel)
 have wx:(linear η aEL).natDegree=8:=Kt η aEL 3 (by decide) (by decide +kernel)
 have Q:V.natDegree=P.natDegree:=by
   unfold V
   have h:=(natDegree_mul_le (p:=e) (q:=linear η aYV))
   rw[natDegree_add_eq_right_of_natDegree_lt (by omega)]
 have R:W.natDegree=2*P.natDegree:=by
   have z:(linear η aEL+K^2*D).natDegree<=16:=
     (natDegree_add_le _ _).trans (max_le (by omega)
      (natDegree_mul_le.trans (by rw[v.d,zero_add];exact w.dd)))
   have I:(e^2*(linear η aEL+K^2*D)).natDegree<=2*e.natDegree+16:=
     natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow _ _).le z)
   have J:(h*(P*e)).natDegree<=P.natDegree+e.natDegree:=
     natDegree_mul_le.trans (by rw[ph.d,zero_add];exact natDegree_mul_le)
   have B:=natDegree_pow P 2
   unfold W
   rw[natDegree_sub_eq_left_of_natDegree_lt (by rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega),
     natDegree_add_eq_right_of_natDegree_lt (by omega),B]
 have U:V≠0:=by intro t;rw[t,natDegree_zero] at Q;omega
 have wn:W≠0:=by intro t;rw[t,natDegree_zero] at R;omega
 apply dyB w pa pb (po.cg7 G) pc (pd.cg7 (v.chf w.pa)) (ps.cg7 (v.chf w.pb))
   (pr.cg7 (v.chf w.pc)) ph pu M U wn (by omega) (by omega)
   (by omega) (by omega) (by omega)
 ·unfold V;rw[rv,C];ring
 · unfold W V;rw[C,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,sw,
     mul_pow K,mul_pow N,w.nn];ring
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
open ujy uoI Fq
variable {S:Source F} {G:Finset F} {p:F[X]}
lemma iMS (η:BF64 →+* F)
 (f:Frame S 256 8192 (linear η FY) (linear η Ih) p) (C:agz S G)
 (j:p.natDegree=S.e.natDegree+32) (E:48<=p.natDegree) (D:p.natDegree<=67)
 (b:Trunc.aod η S.e p):2816*G.card+105984<=4194304+790*S.U.natDegree:=by
 obtain⟨t,T,e,dt,pt⟩:=f8t η f j b
 have v:=Kt η FY 13 unA.1 unA.2
 have top:=f.top
 have use:=Trunc.eq4 f C v (by omega) (by omega:0<t) dt (u:=1) (by rw[one_mul];exact pt)
 rcases e with rfl|⟨d,g⟩
 · let i (z:Fin 9):=z.val/2
   let k (z:Fin 9):=z.val%2
   have q:=use 4 1 (32*p.natDegree) 8 9 32768 i k
      (by unfold i k;decide) (by unfold i k;decide)
      (by intro z y m n w x s;unfold i k at s;apply Fin.ext;omega)
      (by decide) (by decide) (by omega)
   omega
 let i (z:Fin 12):=if z.val=11 then 4 else z.val/3
 let k (z:Fin 12):=if z.val=11 then 0 else z.val%3
 have c:∀ z,i z+1*k z<=4/\k z<=2:=by unfold i k;decide
 have a (z):8192*i z+t*k z<=32768:=by
   have l:=c z
   have m:=Nat.mul_le_mul_right (k z) g
   omega
 have o (z y:Fin 12) (m n:ℕ) (w:m<=12*p.natDegree) (x:n<=12*p.natDegree)
   (s:8192*i z+t*k z+m=8192*i y+t*k y+n):z=y:=by
   have l:=Nat.mul_le_mul_left t (c z).2
   have r:=Nat.mul_le_mul_left t (c y).2
   have A:i z=i y:=by omega
   have B:k z=k y:=by
     rcases lt_trichotomy (k z) (k y) with h|h|h
     · have:=Nat.mul_le_mul_left t (show k z+1<=k y by omega)
       rw[mul_add,mul_one] at this;omega
     ·exact h
     have:=Nat.mul_le_mul_left t (show k y+1<=k z by omega)
     rw[mul_add,mul_one] at this;omega
   exact(show ∀ z y,i z=i y->k z=k y->z=y by unfold i k;decide) z y A B
 have q:=use 4 2 (12*p.natDegree) 9 12 32768 i k c a o (by decide) (by decide) (by omega)
 omega
lemma iWF [IsAlgClosed F] (η:BF64 →+* F)
 (f:Frame S 256 8192 (linear η FY) (linear η Ih) p) (j:agz S G)
 (u:S.e.natDegree+17<=p.natDegree):
 5888*G.card<=4194304+1838*S.U.natDegree\/(4352+256*S.e.natDegree<=S.U.natDegree/\(3840*G.card<=6291456+813*S.U.natDegree\/16384+256*S.e.natDegree<=S.U.natDegree \/
   (S.U.natDegree=256*S.e.natDegree+8192/\(S.U.natDegree<=9216\/15872<=S.U.natDegree\/2816*G.card+105984<=4194304+790*S.U.natDegree)))):=by
 have top:=f.top
 have r:=Kt η FY 13 unA.1 unA.2
 by_cases c:p.natDegree=S.e.natDegree+32
 · by_cases s:S.U.natDegree<=9216\/15872<=S.U.natDegree
   ·right;omega
   have g:IsCoprime p S.e:=by
     obtain⟨a,b,ab⟩:=f.red
     rw[f.ej] at ab
     refine⟨a,a*linear η FY+b,?_⟩
     linear_combination ab
   rcases iBf η f.en c with d|⟨H,P,m,n,o,q⟩
   · have v:=oct.f9T f j r d
     left;omega
   have l (d:a9D S.e (S.e*linear η FY+p) (linear η Ih)):
       2816*G.card+105984<=4194304+790*S.U.natDegree:=by
     have ej:S.J=H*S.e+P:=f.ej.trans q.symm
     have t:S.e*H+P=S.e*linear η FY+p:=by rwa[mul_comm S.e,mul_comm S.e]
     exact sm.iIj f ej m j n c o (by rw[t];exact d)
   right
   by_cases sm:S.e.natDegree<16
   · have k:=l (f8w η f.en g (by omega) sm c)
     omega
   rcases f8x η f.en g (by omega) c with d|h
   ·have k:=l d;omega
   have k:=iMS η f j c (by omega) (by omega) h
   omega
 right
 rcases fSC η f j with t|⟨t,_⟩|t|t<;>omega
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.DE.afz
open Polynomial ML
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
open Fq uoI ujy
variable {S:Source F} {p:F[X]} {G:Finset F}
lemma er6 [IsAlgClosed F] (η:BF64 →+* F)
 (f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
 (k:agz S G):
 5888*G.card<=4194304+1838*S.U.natDegree\/S.U.natDegree<=2048 \/
 (S.U.natDegree=256*S.e.natDegree+2048/\(6400<=S.U.natDegree\/(S.U.natDegree=6144/\G.card<=2790)))\/(S.U.natDegree=256*S.e.natDegree+4096/\(S.U.natDegree<=5376\/5632<=S.U.natDegree))\/(4352+256*S.e.natDegree<=S.U.natDegree/\(3840*G.card<=6291456+813*S.U.natDegree\/16384+256*S.e.natDegree<=S.U.natDegree \/
   (S.U.natDegree=256*S.e.natDegree+8192/\(S.U.natDegree<=9216\/15872<=S.U.natDegree\/2816*G.card+105984<=4194304+790*S.U.natDegree)))):=by
 have top:=f.top
 by_cases l:p.natDegree<S.e.natDegree+16
 · by_cases g:p.natDegree=S.e.natDegree+8->0<S.e.natDegree/\S.e.natDegree<16
   · have d:IsCoprime p S.e:=by
      obtain⟨a,b,ab⟩:=f.red
      rw[f.ej] at ab
      refine⟨a,a*linear η FY+b,?_⟩
      linear_combination ab
     have j:=irm η f.en l g d
     have t:=oct.f9T f k (Kt η FY 13 unA.1 unA.2) j
     left;omega
   by_cases c:S.e.natDegree=16/\p.natDegree=24
   · have b:=jlN f k (Kt η FY 13 unA.1 unA.2) c.1 c.2
     right;omega
   right;omega
 by_cases m:p.natDegree=S.e.natDegree+16
 ·right;omega
 rcases iWF η f k (by omega) with h|h
 ·exact .inl h
 exact .inr (.inr (.inr (.inr h)))
end ProximityPrize.SubmissionBinaryLower.DE.afz
end
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial Fq
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
local notation "emb" => (algebraMap BF64 K)
private lemma aQM (xs:List BF64):
 (linear emb xs).map jK=linear ((jK).comp emb) xs:=by
 have e:(mapRingHom jK).comp (C.comp emb)=C.comp ((jK).comp emb):=by ext;simp
 unfold linear
 have h:=bsz (C.comp emb) (mapRingHom jK) xs (Polynomial.X:K[X])
 rw[e] at h
 simpa using h
lemma Frame.itk {S:Source K} {p:K[X]}
 (f:Frame S 256 8192 (linear emb FY) (linear emb Ih) p):
 ∃ M:ℕ,Witness S M/\(3840*M<=6291456+813*S.U.natDegree \/
 (S.U.natDegree=256*S.e.natDegree+4096/\(S.U.natDegree=4096\/8192<=S.U.natDegree/\(3072*M<=4194304+786*S.U.natDegree\/29184<=S.U.natDegree))) \/
 (256*S.e.natDegree+8192<=S.U.natDegree/\(2816*M<=4194304+790*S.U.natDegree\/(17408<=S.U.natDegree/\(22016<=S.U.natDegree\/256*S.e.natDegree+16384<=S.U.natDegree))))):=by
 let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
 have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
 have g:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
 have n:IsCoprime A.U (A.e^A.ℓ):=by
  change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
  rw[<-Polynomial.map_pow]
  exact f.redU.map (mapRingHom jK)
 have l:Frame A 256 8192 (linear ((jK).comp emb) FY) (linear ((jK).comp emb) Ih) (p.map jK):=by
  refine⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
   (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,g,n,add_linear _ _,add_linear _ _,?_,?_,?_,?_⟩
  ·change S.J.map jK=_
   rw[f.ej,Polynomial.map_add,Polynomial.map_mul,aQM]
  ·change S.U.map jK=_
   rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,aQM]
  ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree+8192
   rw[natDegree_map,natDegree_map,f.jd]
  ·change (S.U.map jK).natDegree=max (256*(S.e.map jK).natDegree+256/2) (256*(p.map jK).natDegree)
   rw[natDegree_map,natDegree_map,natDegree_map,f.top]
 let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
 have r:ujy.agz A R:=by
  intro x j
  obtain⟨u,v⟩:=Finset.mem_filter.mp j
  have h:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
  refine⟨v,h,?_⟩
  intro ne
  obtain⟨b,c,eq⟩:=g
  have o:=congrArg (Polynomial.eval x) eq
  simp[eval_add,eval_mul,v,ne] at o
 have q:A.U.natDegree=S.U.natDegree:=natDegree_map jK
 have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
 have d:=afz.iKP _ l r
 rw[q,ne] at d
 refine⟨R.card,?_,d⟩
 let Q:=∏ a∈R,(Polynomial.X-C a)
 have m:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
 have s:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
 refine⟨1,by decide,Q,m,by omega,?_⟩
 intro x j h
 have k:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr h),j⟩
 apply(rootMultiplicity_pos m).mpr
 exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ k)
lemma Frame.iAa {S:Source K} {p:K[X]}
 (f:Frame S 256 8192 (linear emb FY) (linear emb Ih) p):
 ∃ M:ℕ,Witness S M/\(5888*M<=4194304+1838*S.U.natDegree\/S.U.natDegree<=2048 \/
 (S.U.natDegree=256*S.e.natDegree+2048/\(6400<=S.U.natDegree\/(S.U.natDegree=6144/\M<=2790)))\/(S.U.natDegree=256*S.e.natDegree+4096/\(S.U.natDegree<=5376\/5632<=S.U.natDegree))\/(4352+256*S.e.natDegree<=S.U.natDegree/\(3840*M<=6291456+813*S.U.natDegree\/16384+256*S.e.natDegree<=S.U.natDegree \/
   (S.U.natDegree=256*S.e.natDegree+8192/\(S.U.natDegree<=9216\/15872<=S.U.natDegree\/2816*M+105984<=4194304+790*S.U.natDegree))))):=by
 let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
 have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
 have g:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
 have n:IsCoprime A.U (A.e^A.ℓ):=by
  change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
  rw[<-Polynomial.map_pow]
  exact f.redU.map (mapRingHom jK)
 have l:Frame A 256 8192 (linear ((jK).comp emb) FY) (linear ((jK).comp emb) Ih) (p.map jK):=by
  refine⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
   (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,g,n,add_linear _ _,add_linear _ _,?_,?_,?_,?_⟩
  ·change S.J.map jK=_
   rw[f.ej,Polynomial.map_add,Polynomial.map_mul,aQM]
  ·change S.U.map jK=_
   rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,aQM]
  ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree+8192
   rw[natDegree_map,natDegree_map,f.jd]
  ·change (S.U.map jK).natDegree=max (256*(S.e.map jK).natDegree+256/2) (256*(p.map jK).natDegree)
   rw[natDegree_map,natDegree_map,natDegree_map,f.top]
 let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
 have r:ujy.agz A R:=by
  intro x j
  obtain⟨u,v⟩:=Finset.mem_filter.mp j
  have h:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
  refine⟨v,h,?_⟩
  intro ne
  obtain⟨b,c,eq⟩:=g
  have o:=congrArg (Polynomial.eval x) eq
  simp[eval_add,eval_mul,v,ne] at o
 have q:A.U.natDegree=S.U.natDegree:=natDegree_map jK
 have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
 have d:=afz.er6 _ l r
 rw[q,ne] at d
 refine⟨R.card,?_,d⟩
 let Q:=∏ a∈R,(Polynomial.X-C a)
 have m:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
 have s:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
 refine⟨1,by decide,Q,m,by omega,?_⟩
 intro x j h
 have k:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr h),j⟩
 apply(rootMultiplicity_pos m).mpr
 exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ k)
lemma Frame.hTV {S:Source K} {p:K[X]}
 (f:Frame S 256 8192 (linear emb FY) (linear emb Ih) p):
 ∃ M:ℕ,Witness S M/\3*M<=4550+S.U.natDegree /\
 (S.U.natDegree<=9856\/17280<=S.U.natDegree \/
   (5*M<=17054+S.U.natDegree/\1280*M<=4194304+266*S.U.natDegree)) /\
 (S.U.natDegree<=12416\/14976<=S.U.natDegree\/8*M<=17312+2*S.U.natDegree \/
  ((S.U.natDegree=256*S.e.natDegree+2048\/S.U.natDegree=256*S.e.natDegree+4096) /\
    7*M<=25794+S.U.natDegree)\/S.U.natDegree=256*S.e.natDegree+8192):=by
 let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
 have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
 have g:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
 have s:IsCoprime A.U (A.e^A.ℓ):=by
  change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
  rw[<-Polynomial.map_pow]
  exact f.redU.map (mapRingHom jK)
 have d:Frame A 256 8192 (linear ((jK).comp emb) FY) (linear ((jK).comp emb) Ih) (p.map jK):=by
  refine⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
   (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,g,s,add_linear _ _,add_linear _ _,?_,?_,?_,?_⟩
  ·change S.J.map jK=_
   rw[f.ej,Polynomial.map_add,Polynomial.map_mul,aQM]
  ·change S.U.map jK=_
   rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,aQM]
  ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree+8192
   rw[natDegree_map,natDegree_map,f.jd]
  ·change (S.U.map jK).natDegree=max (256*(S.e.map jK).natDegree+256/2) (256*(p.map jK).natDegree)
   rw[natDegree_map,natDegree_map,natDegree_map,f.top]
 let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
 have m:ujy.agz A R:=by
  intro x k
  obtain⟨u,v⟩:=Finset.mem_filter.mp k
  have j:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
  refine⟨v,j,?_⟩
  intro ne
  obtain⟨b,c,eq⟩:=g
  have w:=congrArg (Polynomial.eval x) eq
  simp[eval_add,eval_mul,v,ne] at w
 have n:=ML.ekT _ d m
 have o:A.U.natDegree=S.U.natDegree:=natDegree_map jK
 have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
 rw[o] at n
 refine⟨R.card,?_,n,?_,?_⟩
 rotate_left
 ·
  have t:=f.top
  by_cases h:S.U.natDegree<=9856\/17280<=S.U.natDegree
  ·omega
  have r:=ujy.aju (fll.hOU _ d (by omega) (by omega)) m
  omega
 ·
  by_cases h:S.U.natDegree<=12416\/14976<=S.U.natDegree
  ·omega
  have r:=ML.k3S _ d m (by omega) (by omega)
  rw[o,ne] at r
  exact .inr (.inr r)
 let Q:=∏ a∈R,(Polynomial.X-C a)
 have q:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
 have y:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
 refine⟨1,by decide,Q,q,by omega,?_⟩
 intro x k j
 have l:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr j),k⟩
 apply(rootMultiplicity_pos q).mpr
 exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ l)
lemma Frame.jdB {S:Source K} {p:K[X]}
 (f:Frame S 256 8192 (linear emb FY) (linear emb Ih) p):
 ∃ M:ℕ,Witness S M /\
 (S.U.natDegree<=8192\/9856<S.U.natDegree\/4*M<=8496+S.U.natDegree) /\
 (S.U.natDegree<=8192\/12288<=S.U.natDegree\/4*M<=8656+S.U.natDegree) /\
 (S.U.natDegree<=12287\/14976<S.U.natDegree\/4*M<=8656+S.U.natDegree \/
  ((S.U.natDegree=256*S.e.natDegree+4096\/S.U.natDegree=256*S.e.natDegree+8192) /\
    7*M<=25731+S.U.natDegree) \/
  (14080<S.U.natDegree/\(S.U.natDegree=256*S.e.natDegree+2048\/S.U.natDegree=256*S.e.natDegree+4096) /\
    7*M<=25794+S.U.natDegree) \/
  (14080<S.U.natDegree/\S.U.natDegree=256*S.e.natDegree+8192)):=by
 let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
 have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
 have s:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
 have I:IsCoprime A.U (A.e^A.ℓ):=by
  change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
  rw[<-Polynomial.map_pow]
  exact f.redU.map (mapRingHom jK)
 have d:Frame A 256 8192 (linear ((jK).comp emb) FY) (linear ((jK).comp emb) Ih) (p.map jK):=by
  refine⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
   (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,s,I,add_linear _ _,add_linear _ _,?_,?_,?_,?_⟩
  ·change S.J.map jK=_
   rw[f.ej,Polynomial.map_add,Polynomial.map_mul,aQM]
  ·change S.U.map jK=_
   rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,aQM]
  ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree+8192
   rw[natDegree_map,natDegree_map,f.jd]
  ·change (S.U.map jK).natDegree=max (256*(S.e.map jK).natDegree+256/2) (256*(p.map jK).natDegree)
   rw[natDegree_map,natDegree_map,natDegree_map,f.top]
 let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
 have q:ujy.agz A R:=by
  intro x B
  obtain⟨u,v⟩:=Finset.mem_filter.mp B
  have z:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
  refine⟨v,z,?_⟩
  intro ne
  obtain⟨b,c,eq⟩:=s
  have O:=congrArg (Polynomial.eval x) eq
  simp[eval_add,eval_mul,v,ne] at O
 have T:A.U.natDegree=S.U.natDegree:=natDegree_map jK
 have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
 have V:(p.map jK).natDegree=p.natDegree:=natDegree_map jK
 have o:(linear ((jK).comp emb) FY).natDegree=8192:=Kt ((jK).comp emb) FY 13 unA.1 unA.2
 have g:IsCoprime (p.map jK) A.e:=by
  obtain⟨u,v,eq⟩:=d.red
  rw[d.ej] at eq
  refine⟨u,u*linear ((jK).comp emb) FY+v,?_⟩
  linear_combination eq
 have H:=d.top
 have l (lo:8192<A.U.natDegree) (hi:A.U.natDegree<12288):
   uvA.bhj A.e (A.e*linear ((jK).comp emb) FY+p.map jK) (linear ((jK).comp emb) Ih):=by
  have j:8192 < max (256 * A.e.natDegree + 128) (256 * (p.map jK).natDegree):=by omega
  have k:max A.e.natDegree (p.map jK).natDegree<=55:=by omega
  by_cases n:(p.map jK).natDegree=A.e.natDegree+16
  ·rcases ML.ds8 ((jK).comp emb) d.en g j k n with a|⟨w,_⟩
   ·exact a
   ·omega
  by_cases m:(p.map jK).natDegree=A.e.natDegree+32
  ·rcases ML.dta ((jK).comp emb) d.en g j k m with a|⟨w,_⟩
   ·exact a
   ·omega
  by_cases t:(p.map jK).natDegree=A.e.natDegree+8
  ·exact ML.cN3 ((jK).comp emb) d.en g j k t
  exact ML.dsU ((jK).comp emb) d.en g j (by omega) t n m
 refine⟨R.card,?_,?_,?_,?_⟩
 ·let Q:=∏ a∈R,(Polynomial.X-C a)
  have G:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
  have W:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
  refine⟨1,by decide,Q,G,by omega,?_⟩
  intro x B z
  have D:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr z),B⟩
  apply(rootMultiplicity_pos G).mpr
  exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ D)
 ·by_cases h:S.U.natDegree<=8192\/9856<S.U.natDegree
  ·omega
  have r:=uvA.iIN d q o (by omega) (by omega) (l (by omega) (by omega))
  omega
 ·by_cases h:S.U.natDegree<=8192\/12288<=S.U.natDegree
  ·omega
  have r:=uvA.cx4 d q o (by omega) (by omega) (l (by omega) (by omega))
  omega
 ·by_cases h:S.U.natDegree<=12287\/14976<S.U.natDegree
  ·omega
  have j:8192 < max (256 * A.e.natDegree + 128) (256 * (p.map jK).natDegree):=by omega
  by_cases P:S.U.natDegree<=14080
  ·have k:max A.e.natDegree (p.map jK).natDegree<=55:=by omega
   by_cases n:(p.map jK).natDegree=A.e.natDegree+16
   ·rcases ML.ds8 ((jK).comp emb) d.en g j k n with a|⟨_,a⟩
    ·have r:=uvA.cx4 d q o (by omega) (by omega) a
     omega
    ·have r:=uvA.dIa d q o (by omega) (by omega) a
     right;right;right;left;exact⟨.inl (by omega),by omega⟩
   by_cases m:(p.map jK).natDegree=A.e.natDegree+32
   ·rcases ML.dta ((jK).comp emb) d.en g j k m with a|⟨_,a⟩
    ·have r:=uvA.cx4 d q o (by omega) (by omega) a
     omega
    ·have r:=uvA.dIa d q o (by omega) (by omega) a
     right;right;right;left;exact⟨.inr (by omega),by omega⟩
   by_cases t:(p.map jK).natDegree=A.e.natDegree+8
   ·have r:=uvA.cx4 d q o (by omega) (by omega) (ML.cN3 ((jK).comp emb) d.en g j k t)
    omega
   have r:=uvA.cx4 d q o (by omega) (by omega) (ML.dsU ((jK).comp emb) d.en g j (by omega) t n m)
   omega
  have k:max A.e.natDegree (p.map jK).natDegree<=58:=by omega
  by_cases m:(p.map jK).natDegree=A.e.natDegree+32
  ·right;right;right;right;right;exact⟨by omega,by omega⟩
  by_cases N:(p.map jK).natDegree=A.e.natDegree+8\/(p.map jK).natDegree=A.e.natDegree+16
  ·have E:A.U.natDegree=256*A.e.natDegree+2048\/A.U.natDegree=256*A.e.natDegree+4096:=by omega
   have y:=d.fx7 o 3 58 1218 7 ((25794+A.U.natDegree)/7)
     (by omega) le_rfl E (by decide) (by decide) (by omega) (by decide)
   have r:=ujy.aju y q
   right;right;right;right;left;exact⟨by omega,by omega,by omega⟩
  have r:=uvA.cx4 d q o (by omega) (by omega) (ML.dsU ((jK).comp emb) d.en g j k (by omega) (by omega) m)
  omega
lemma Frame.iIP {S:Source K} {p:K[X]}
 (f:Frame S 256 8192 (linear emb FY) (linear emb Ih) p):
 ∃ M:ℕ,Witness S M /\
 (S.U.natDegree<=8192\/12288<=S.U.natDegree\/128*M<=262144+33*S.U.natDegree) /\
 (S.U.natDegree<=8192\/256*S.e.natDegree+16384<=S.U.natDegree \/
  128*M<=262144+33*S.U.natDegree \/
  (S.U.natDegree<=14080/\(S.U.natDegree=256*S.e.natDegree+4096\/S.U.natDegree=256*S.e.natDegree+8192)/\7*M<=25731+S.U.natDegree) \/
  (14080<S.U.natDegree/\S.U.natDegree<=14976/\(S.U.natDegree=256*S.e.natDegree+2048\/S.U.natDegree=256*S.e.natDegree+4096)/\7*M<=25794+S.U.natDegree) \/
  (14080<S.U.natDegree/\(S.U.natDegree=256*S.e.natDegree+2048\/S.U.natDegree=256*S.e.natDegree+4096\/S.U.natDegree=256*S.e.natDegree+8192))):=by
 let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
 have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
 have s:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
 have P:IsCoprime A.U (A.e^A.ℓ):=by
  change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
  rw[<-Polynomial.map_pow]
  exact f.redU.map (mapRingHom jK)
 have d:Frame A 256 8192 (linear ((jK).comp emb) FY) (linear ((jK).comp emb) Ih) (p.map jK):=by
  refine⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
   (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,s,P,add_linear _ _,add_linear _ _,?_,?_,?_,?_⟩
  ·change S.J.map jK=_
   rw[f.ej,Polynomial.map_add,Polynomial.map_mul,aQM]
  ·change S.U.map jK=_
   rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,aQM]
  ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree+8192
   rw[natDegree_map,natDegree_map,f.jd]
  ·change (S.U.map jK).natDegree=max (256*(S.e.map jK).natDegree+256/2) (256*(p.map jK).natDegree)
   rw[natDegree_map,natDegree_map,natDegree_map,f.top]
 let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
 have o:ujy.agz A R:=by
  intro x E
  obtain⟨u,v⟩:=Finset.mem_filter.mp E
  have D:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
  refine⟨v,D,?_⟩
  intro ne
  obtain⟨b,c,eq⟩:=s
  have V:=congrArg (Polynomial.eval x) eq
  simp[eval_add,eval_mul,v,ne] at V
 have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
 have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
 have np:(p.map jK).natDegree=p.natDegree:=natDegree_map jK
 have n:(linear ((jK).comp emb) FY).natDegree=8192:=Kt ((jK).comp emb) FY 13 unA.1 unA.2
 have g:IsCoprime (p.map jK) A.e:=by
  obtain⟨u,v,eq⟩:=d.red
  rw[d.ej] at eq
  refine⟨u,u*linear ((jK).comp emb) FY+v,?_⟩
  linear_combination eq
 have O:=d.top
 refine⟨R.card,?_,?_,?_⟩
 ·let Q:=∏ a∈R,(Polynomial.X-C a)
  have N:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
  have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
  refine⟨1,by decide,Q,N,by omega,?_⟩
  intro x E D
  have H:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr D),E⟩
  apply(rootMultiplicity_pos N).mpr
  exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ H)
 ·by_cases h:S.U.natDegree<=8192\/12288<=S.U.natDegree
  ·omega
  have j:8192 < max (256 * A.e.natDegree + 128) (256 * (p.map jK).natDegree):=by omega
  have l:max A.e.natDegree (p.map jK).natDegree<=55:=by omega
  have G:uvA.bhj A.e (A.e*linear ((jK).comp emb) FY+p.map jK) (linear ((jK).comp emb) Ih):=by
   by_cases m:(p.map jK).natDegree=A.e.natDegree+16
   ·rcases ML.ds8 ((jK).comp emb) d.en g j l m with a|⟨y,_⟩
    ·exact a
    ·omega
   by_cases k:(p.map jK).natDegree=A.e.natDegree+32
   ·rcases ML.dta ((jK).comp emb) d.en g j l k with a|⟨y,_⟩
    ·exact a
    ·omega
   by_cases t:(p.map jK).natDegree=A.e.natDegree+8
   ·exact ML.cN3 ((jK).comp emb) d.en g j l t
   exact ML.cT0 ((jK).comp emb) d.en g j (by omega) t m k
  have r:=uvA.bF8 d o n G
  omega
 ·by_cases h:S.U.natDegree<=8192\/256*S.e.natDegree+16384<=S.U.natDegree
  ·omega
  have j:8192 < max (256 * A.e.natDegree + 128) (256 * (p.map jK).natDegree):=by omega
  have w:(p.map jK).natDegree < A.e.natDegree + 64:=by omega
  by_cases W:S.U.natDegree<=14080
  ·have l:max A.e.natDegree (p.map jK).natDegree<=55:=by omega
   by_cases m:(p.map jK).natDegree=A.e.natDegree+16
   ·rcases ML.ds8 ((jK).comp emb) d.en g j l m with a|⟨_,a⟩
    ·have r:=uvA.bF8 d o n a
     omega
    ·have r:=uvA.dIa d o n (by omega) (by omega) a
     right;right;right;left;exact⟨by omega,.inl (by omega),by omega⟩
   by_cases k:(p.map jK).natDegree=A.e.natDegree+32
   ·rcases ML.dta ((jK).comp emb) d.en g j l k with a|⟨_,a⟩
    ·have r:=uvA.bF8 d o n a
     omega
    ·have r:=uvA.dIa d o n (by omega) (by omega) a
     right;right;right;left;exact⟨by omega,.inr (by omega),by omega⟩
   by_cases t:(p.map jK).natDegree=A.e.natDegree+8
   ·have r:=uvA.bF8 d o n (ML.cN3 ((jK).comp emb) d.en g j l t)
    omega
   have r:=uvA.bF8 d o n (ML.cT0 ((jK).comp emb) d.en g j w t m k)
   omega
  by_cases k:(p.map jK).natDegree=A.e.natDegree+32
  ·right;right;right;right;right;exact⟨by omega,.inr (.inr (by omega))⟩
  by_cases B:(p.map jK).natDegree=A.e.natDegree+8\/(p.map jK).natDegree=A.e.natDegree+16
  ·by_cases q:S.U.natDegree<=14976
   ·have I:A.U.natDegree=256*A.e.natDegree+2048\/A.U.natDegree=256*A.e.natDegree+4096:=by omega
    have z:=d.fx7 n 3 58 1218 7 ((25794+A.U.natDegree)/7)
      (by omega) le_rfl I (by decide) (by decide) (by omega) (by decide)
    have r:=ujy.aju z o
    right;right;right;right;left;exact⟨by omega,q,by omega,by omega⟩
   right;right;right;right;right
   rcases B with F|T
   ·exact⟨by omega,.inl (by omega)⟩
   ·exact⟨by omega,.inr (.inl (by omega))⟩
  have r:=uvA.bF8 d o n (ML.cT0 ((jK).comp emb) d.en g j w (by omega) (by omega) k)
  omega
lemma Frame.iIQ {S:Source K} {p:K[X]}
 (f:Frame S 256 8192 (linear emb FY) (linear emb Ih) p):
 ∃ M:ℕ,Witness S M /\
 (S.U.natDegree<=8192\/256*S.e.natDegree+16384<=S.U.natDegree \/
  128*M<=262144+33*S.U.natDegree \/
  ((S.U.natDegree=256*S.e.natDegree+4096\/S.U.natDegree=256*S.e.natDegree+8192) /\
   1792*M<=6291456+277*S.U.natDegree) \/
  (16128<S.U.natDegree/\S.U.natDegree=256*S.e.natDegree+8192)):=by
 let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
 have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
 have k:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
 have D:IsCoprime A.U (A.e^A.ℓ):=by
  change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
  rw[<-Polynomial.map_pow]
  exact f.redU.map (mapRingHom jK)
 have d:Frame A 256 8192 (linear ((jK).comp emb) FY) (linear ((jK).comp emb) Ih) (p.map jK):=by
  refine⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
   (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,k,D,add_linear _ _,add_linear _ _,?_,?_,?_,?_⟩
  ·change S.J.map jK=_
   rw[f.ej,Polynomial.map_add,Polynomial.map_mul,aQM]
  ·change S.U.map jK=_
   rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,aQM]
  ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree+8192
   rw[natDegree_map,natDegree_map,f.jd]
  ·change (S.U.map jK).natDegree=max (256*(S.e.map jK).natDegree+256/2) (256*(p.map jK).natDegree)
   rw[natDegree_map,natDegree_map,natDegree_map,f.top]
 let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
 have m:ujy.agz A R:=by
  intro x w
  obtain⟨u,v⟩:=Finset.mem_filter.mp w
  have t:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
  refine⟨v,t,?_⟩
  intro ne
  obtain⟨b,c,eq⟩:=k
  have E:=congrArg (Polynomial.eval x) eq
  simp[eval_add,eval_mul,v,ne] at E
 have G:A.U.natDegree=S.U.natDegree:=natDegree_map jK
 have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
 have H:(p.map jK).natDegree=p.natDegree:=natDegree_map jK
 have top:=f.top
 have l:(linear ((jK).comp emb) FY).natDegree=8192:=Kt _ FY 13 unA.1 unA.2
 have g:IsCoprime (p.map jK) A.e:=by
  obtain⟨u,v,eq⟩:=k
  refine⟨u,v+u*linear ((jK).comp emb) FY,?_⟩
  rw[d.ej] at eq
  linear_combination eq
 refine⟨R.card,?_,?_⟩
 ·let Q:=∏ a∈R,(Polynomial.X-C a)
  have B:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
  have I:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
  refine⟨1,by decide,Q,B,by omega,?_⟩
  intro x w t
  have y:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr t),w⟩
  apply(rootMultiplicity_pos B).mpr
  exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ y)
 ·by_cases h:S.U.natDegree<=8192\/256*S.e.natDegree+16384<=S.U.natDegree
  ·omega
  have j:8192 < max (256 * A.e.natDegree + 128) (256 * (p.map jK).natDegree):=by omega
  have s:(p.map jK).natDegree < A.e.natDegree + 64:=by omega
  by_cases z:(p.map jK).natDegree=A.e.natDegree+8
  ·have r:=uvA.bF8 d m l (ML.gb8 ((jK).comp emb) d.en g j z)
   omega
  by_cases n:(p.map jK).natDegree=A.e.natDegree+16
  ·rcases ML.gcg ((jK).comp emb) d.en g j n with a|⟨_,a⟩
   ·have r:=uvA.bF8 d m l a
    omega
   ·have r:=uvA.dx9 d m l a
    right;right;right;left;exact⟨.inl (by omega),by omega⟩
  by_cases o:(p.map jK).natDegree=A.e.natDegree+32
  ·by_cases q:S.U.natDegree<=16128
   ·rcases ML.gch ((jK).comp emb) d.en g j (by omega) o with a|⟨_,a⟩
    ·have r:=uvA.bF8 d m l a
     omega
    ·have r:=uvA.dx9 d m l a
     right;right;right;left;exact⟨.inr (by omega),by omega⟩
   ·right;right;right;right;exact⟨by omega,by omega⟩
  have r:=uvA.bF8 d m l (ML.cT0 ((jK).comp emb) d.en g j s z n o)
  omega
private lemma aJG {F:Type} [Field F] [CharP F 2] {S:Source F}
    {a b c d A B C D T U:ℕ} (u:abG S a b c d T) (v:abG S A B C D U)
    (m n k r M j q:ℕ) (t:T=2^j * (k + 1)) (G:U=q * (k + 1)) (o:Odd q)
    (p:n < 2^j) (E:0 < r) (z:r<=S.ℓ)
    (h:m * (d + T) + n * (D + U) + k < (M + 1) * r)
    (f:(m * c + n * C + k + 1) * r < (m + 1) * (n + 1) * (k + 1)):Pb S M:=by
  apply FU u v (flat S) m n 0 k r M E z _ (by simpa using h) (by simpa using f)
  rintro⟨i,l,w,x⟩ ⟨i',l',w',x'⟩ eq
  simp only[t,G,mul_zero,add_zero, <- mul_assoc, <- add_mul] at eq
  have s:=congrArg (fun b:ℕ=>b % (k + 1)) eq
  rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt x'.isLt] at s
  rw[s] at eq
  replace eq:=Nat.eq_of_mul_eq_mul_right (show 0 < k + 1 by omega) (Nat.add_right_cancel eq)
  have g:l.val * q ≡ l'.val * q [MOD 2^j]:=by
    have e:=congrArg (fun b:ℕ=>b % (2^j)) eq
    rw[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right] at e
    exact e
  have y:=Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime
    ((Nat.coprime_two_left.mpr o).pow_left j) g) (by omega) (by omega)
  rw[y] at eq
  have H:=Nat.eq_of_mul_eq_mul_right (by positivity:0 < 2^j) (Nat.add_right_cancel eq)
  ext<;>dsimp only<;>omega
private lemma fRs {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p a c:F[X]}
    (f:Frame S 128 16384 h l p) (j:agF a) (d:S.J=S.e * a + c)
    (c' :ℕ) (b:max S.e.natDegree c.natDegree<=c'):
    GQ S 1 0 c' (1:F[X])/\GQ S 1 0 c' a:=by
  have k:GQ S 1 0 c' (1:F[X]):=by
    refine⟨OX S.e,(aev S.e).trans ((le_max_left _ _).trans b), ?_⟩
    intro R _ _ σ x y nil g n o
    rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
  have m:GQ S 1 0 c' a:=by
    refine⟨OX S.e * C a-OX c, ?_, ?_⟩
    · apply(natDegree_sub_le _ _).trans
      apply le_trans _ b
      exact max_le (natDegree_mul_le.trans (by rw[natDegree_C,add_zero];exact(aev S.e).trans (le_max_left _ _)))
        ((aev c).trans (le_max_right _ _))
    · intro R _ _ σ x y nil g n o
      rw[d,eval₂_add,eval₂_mul] at g
      simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
      change S.e.eval₂ σ x * (a.eval₂ σ (x + y))=_
      rw[j R σ x y]
      linear_combination g
  exact⟨k,m⟩
private lemma fDe {F:Type} [Field F] [CharP F 2] (α:F) {q:F[X]} (a:agF q):
  agF (C α * q):=by
 intro R _ _ σ x y
 rw[eval₂_mul,eval₂_mul,eval₂_mul,eval₂_C,eval₂_C,eval₂_C,a R σ x y,mul_add]
private lemma fHY {F:Type} [Field F] [CharP F 2] {a b:F[X]} (c:agF a) (d:agF b):
  agF (a + b):=by
 intro R _ _ σ x y
 rw[eval₂_add,eval₂_add,eval₂_add,c R σ x y,d R σ x y];ring
private lemma aZu {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
    (f:Frame S 128 16384 h l p) (d:h.natDegree=16384)
    (s c:ℕ) (m:p.natDegree=S.e.natDegree + s) (sp:0 < s) (k:p.natDegree<=c):
    abG S 1 0 c 0 16384/\abG S 0 128 0 (128 * S.e.natDegree) (128 * s):=by
  obtain⟨a,b⟩ := f.u4e d (by decide) c (by omega)
  have g:h≠0:=fun j=>by rw[j,natDegree_zero] at d;omega
  have n:=f.top
  obtain⟨_,_,pu,pv⟩ := f.pack le_rfl
  rw[f.len] at pu pv
  exact⟨⟨⟨1,one_ne_zero,natDegree_one,a⟩,⟨h,g,d,b⟩⟩,
    ⟨⟨S.e^128,pow_ne_zero _ f.en,by rw[natDegree_pow],pv⟩,
     ⟨S.U,f.un,by omega,pu⟩⟩⟩
private lemma fEr {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F):
  linear η Kl-(linear η ML.avn)^128 =
   linear η ML.anr + C (η ML.aNL) * linear η Cz + C (η ML.aA8) * linear η ML.ao3:=by
 have a:Kl=plus (plus (plus ML.anr (scale ML.aNL Cz)) (scale ML.aA8 ML.ao3))
   (shift 7 ML.avn):=by decide +kernel
 have b:linear η Kl=linear η ML.anr + C (η ML.aNL) * linear η Cz +
   C (η ML.aA8) * linear η ML.ao3 + (linear η ML.avn)^128:=by
  let σ:BF64 →+* F[X]:=C.comp η
  change Fq.leval σ Kl Polynomial.X=_
  rw[a,Fq.afO,Fq.afO,Fq.afO,Fq.amJ,Fq.amJ,Fq.avk]
  rfl
 rw[b,add_sub_cancel_right]
private lemma iFj {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F):
  (linear η ML.avn).natDegree=128/\(linear η ML.avn).leadingCoeff=1:=by
 have a:(linear η ML.avn).natDegree=128:=Kt η ML.avn 7 (by decide) (by decide +kernel)
 refine⟨a, ?_⟩
 rw[leadingCoeff,a,show (128:ℕ)=2^7 by decide,uek]
 have b:Gg ML.avn 7=1:=by decide +kernel
 rw[b,map_one]
private lemma ibF {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F):
  (linear η ML.avn-Polynomial.X^128).natDegree<=64:=by
 have b:ML.avn=plus (plus (plus ML.aJ0 (scale ML.aW9 Cz)) (scale ML.a5Q ML.ao3))
   (shift 7 [1]):=by decide +kernel
 have c:linear η ML.avn-Polynomial.X^128 =
   linear η ML.aJ0 + C (η ML.aW9) * linear η Cz + C (η ML.a5Q) * linear η ML.ao3:=by
  let σ:BF64 →+* F[X]:=C.comp η
  have d:linear η ML.avn=linear η ML.aJ0 + C (η ML.aW9) * linear η Cz +
    C (η ML.a5Q) * linear η ML.ao3 + Polynomial.X^128:=by
   change Fq.leval σ ML.avn Polynomial.X=_
   rw[b,Fq.afO,Fq.afO,Fq.afO,Fq.amJ,Fq.amJ,Fq.avk]
   simp[linear,Fq.leval,σ]
  rw[d,add_sub_cancel_right]
 rw[c]
 have e:(linear η ML.aJ0).natDegree<=16:=ujC η ML.aJ0 4 (by decide)
 have a:(C (η ML.aW9) * linear η Cz).natDegree<=64:=
  (natDegree_C_mul_le _ _).trans (Kt η Cz 6 unQ.1 unQ.2).le
 have f:(C (η ML.a5Q) * linear η ML.ao3).natDegree<=32:=
  (natDegree_C_mul_le _ _).trans (ujC η ML.ao3 5 (by decide))
 exact(natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) a)) (by omega))
private lemma im1 (η:BF64 →+* L) (A:Source L) (f:L[X])
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) f)
    (R:Finset L) (G:ujy.agz A R)
    (P:(linear η Kl).natDegree=16384) (Q:(linear η Cz).natDegree=64)
    (wf:16384 < A.U.natDegree) (wc:A.U.natDegree < 32768)
    (c:ℕ) (O:c=A.U.natDegree/128) (hc:128<=c/\c<=255)
    (u:f.natDegree=A.e.natDegree + 64) (W:A.U.natDegree=128 * A.e.natDegree + 128 * 64):
    (A.U.natDegree<=21119->1408 * R.card<=10373120 + 183 * A.U.natDegree) /\
    (21120<=A.U.natDegree->100 * R.card<=245000 + 37 * A.U.natDegree):=by
  have a (ind:uvA.bXn A.e (A.e * linear η Kl + f) (linear η Cz)):
      (A.U.natDegree<=21119->1408 * R.card<=10373120 + 183 * A.U.natDegree) /\
      (21120<=A.U.natDegree->100 * R.card<=245000 + 37 * A.U.natDegree):=by
    have r:=uvA.bOu raw G P ind
    exact⟨fun _=>by omega,fun _=>by omega⟩
  obtain⟨L5,hL5⟩ : ∃ q:L[X],q=linear η Cz:=⟨_,rfl⟩
  have g:L5.natDegree=64:=hL5 ▸ Q
  have y:L5≠0:=by intro V;rw[V,natDegree_zero] at g;omega
  obtain⟨α,hα⟩ : ∃ x:L,x=f.leadingCoeff/(L5.leadingCoeff * A.e.leadingCoeff):=⟨_,rfl⟩
  obtain⟨p1,hp1⟩ : ∃ q:L[X],q=f-C α * L5 * A.e:=⟨_,rfl⟩
  have F:f=C α * L5 * A.e + p1:=by rw[hp1];ring
  have D:p1.natDegree < A.e.natDegree + 64:=by
    have o:(C α * L5 * A.e).natDegree<=A.e.natDegree + 64:=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
    have I:p1.natDegree<=A.e.natDegree + 64:=by
      rw[hp1];exact(natDegree_sub_le _ _).trans (max_le (by omega) o)
    apply lt_of_le_of_ne I
    intro s
    have p:p1.coeff (A.e.natDegree + 64)=0:=by
      rw[hp1,coeff_sub,mul_assoc,coeff_C_mul,show A.e.natDegree + 64=f.natDegree by omega,
        coeff_natDegree,show f.natDegree=(L5 * A.e).natDegree by rw[natDegree_mul y raw.en];omega,
        coeff_natDegree,leadingCoeff_mul,hα,
        div_mul_cancel₀ _ (mul_ne_zero (leadingCoeff_ne_zero.mpr y) (leadingCoeff_ne_zero.mpr raw.en)),sub_self]
    rw[<- s,coeff_natDegree,leadingCoeff_eq_zero] at p
    rw[p,natDegree_zero] at s;omega
  by_cases E:p1.natDegree<=A.e.natDegree + 48
  · obtain⟨h',hh'def⟩ : ∃ q:L[X],q=linear η Kl + C α * L5:=⟨_,rfl⟩
    have S:agF h':=by rw[hh'def];exact fHY raw.high (fDe α (hL5 ▸ raw.low))
    have M:A.J=A.e * h' + p1:=by rw[raw.ej,F,hh'def];ring
    have n:h'.natDegree=16384:=by
      have l:(C α * L5).natDegree<=64:=(natDegree_C_mul_le _ _).trans g.le
      rw[hh'def];exact(natDegree_add_eq_left_of_natDegree_lt (by omega)).trans P
    have N:h'≠0:=by intro V;rw[V,natDegree_zero] at n;omega
    set b:=c-16
    obtain⟨a0,b0⟩ := fRs raw S M b (by omega)
    obtain⟨_,v⟩ := aZu raw P 64 c u (by decide) (by omega)
    have B (u':abG A 1 0 b 0 16384):
        (A.U.natDegree<=21119->1408 * R.card<=10373120 + 183 * A.U.natDegree) /\
        (21120<=A.U.natDegree->100 * R.card<=245000 + 37 * A.U.natDegree):=by
      have j (m k:ℕ) (hk:k < 8192):
          Function.Injective (fun z:Fin (m + 1)×Fin 2×Fin 1×Fin (k + 1) =>
            z.1.val * 16384 + z.2.1.val * 8192 + z.2.2.1.val * 0 + z.2.2.2.val):=by
        rintro⟨i,l,w,x⟩ ⟨i',l',w',x'⟩ eq
        dsimp only at eq
        have hi:=i.isLt;have wd:=i'.isLt;have hl:=l.isLt;have we:=l'.isLt
        have hw:=w.isLt;have wg:=w'.isLt;have hx:=x.isLt;have wh:=x'.isLt
        ext<;>dsimp only<;>omega
      by_cases wa:A.U.natDegree<=21119
      · have d:Pb A ((5 * 16384 + A.U.natDegree + 55 * b)/11):=
          FU u' v (flat A) 5 1 0 (55 * b) 11 _ (by decide) (by rw[raw.len];decide)
            (by simpa using j 5 (55 * b) (by omega))
            (by omega) (by omega)
        have rc:=ujy.aju d G
        exact⟨fun _=>by omega,fun _=>by omega⟩
      by_cases wb:A.U.natDegree<=31231
      · have d:Pb A ((4 * 16384 + A.U.natDegree + 36 * b)/9):=
          FU u' v (flat A) 4 1 0 (36 * b) 9 _ (by decide) (by rw[raw.len];decide)
            (by simpa using j 4 (36 * b) (by omega))
            (by omega) (by omega)
        have rc:=ujy.aju d G
        exact⟨fun _=>by omega,fun _=>by omega⟩
      · have d:Pb A ((3 * 16384 + A.U.natDegree + 21 * b)/7):=
          FU u' v (flat A) 3 1 0 (21 * b) 7 _ (by decide) (by rw[raw.len];decide)
            (by simpa using j 3 (21 * b) (by omega))
            (by omega) (by omega)
        have rc:=ujy.aju d G
        exact⟨fun _=>by omega,fun _=>by omega⟩
    exact B ⟨⟨1,one_ne_zero,natDegree_one,a0⟩,⟨h',N,n,b0⟩⟩
  · set H:=p1.natDegree-A.e.natDegree
    have h:p1.natDegree=A.e.natDegree + H/\48 < H/\H < 64 /\ ¬ 16∣H:=by
      refine⟨by omega,by omega,by omega, ?_⟩;rintro⟨t,ht⟩;omega
    have T:f=C α * linear η Cz * A.e + p1:=hL5 ▸ F
    exact a (ML.iug η α raw.en T h.1 (by omega) h.2.2.1 h.2.2.2)
private lemma icv (η:BF64 →+* L) (A:Source L) (y a Q:L[X]) (α:L)
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) y)
    (R:Finset L) (N:ujy.agz A R)
    (p:(linear η Cz).natDegree=64) (w:a.natDegree=128) (b:a=linear η ML.avn)
    (r:0 < A.e.natDegree) (o:A.U.natDegree=128 * A.e.natDegree + 16384)
    (t:y=C α * a * A.e + Q) (H:Q.natDegree<=A.e.natDegree + 8):
    R.card<=A.U.natDegree-15360:=by
  obtain⟨G,hG⟩ : ∃ q:L[X],q=A.U + C (α^128) * A.e^127 * A.J:=⟨_,rfl⟩
  have m:G≠0:=by
    intro n
    have g:A.e∣A.U:=by
      refine⟨C (α^128) * A.e^126 * A.J, ?_⟩
      have D:A.U=-(C (α^128) * A.e^127 * A.J):=eq_neg_of_add_eq_zero_left (hG ▸ n)
      rw[D,CharTwo.neg_eq];ring
    have c:A.e∣A.e^A.ℓ:=dvd_pow_self A.e (by rw[raw.len];decide)
    have I:=raw.redU.isUnit_of_dvd' g c
    have:=natDegree_eq_zero_of_isUnit I;omega
  have f: ∀ x∈R,G.eval x=0:=by
    intro x M;have:=N x M
    rw[hG];simp[eval_add,eval_mul,this.1,this.2.1]
  have l:G.natDegree<=A.U.natDegree-15360:=by
    have u:linear η Kl-a^128 =
        linear η ML.anr + C (η ML.aNL) * linear η Cz + C (η ML.aA8) * linear η ML.ao3:=
      b ▸ fEr η
    obtain⟨B,hB⟩ : ∃ q:L[X],q=linear η Kl-a^128:=⟨_,rfl⟩
    have k:B.natDegree<=64:=by
      rw[hB,u]
      have V:(linear η ML.anr).natDegree<=16:=ujC η ML.anr 4 (by decide)
      have z:(C (η ML.aNL) * linear η Cz).natDegree<=64:=(natDegree_C_mul_le _ _).trans p.le
      have W:(C (η ML.aA8) * linear η ML.ao3).natDegree<=32:=
        (natDegree_C_mul_le _ _).trans (ujC η ML.ao3 5 (by decide))
      exact(natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) z)) (by omega))
    have d:G=(linear η Cz + C (α^128) * B + C (α^128 * α) * a) * A.e^128 +
        Q^128 + C (α^128) * A.e^127 * Q:=by
      rw[hG,raw.eu,raw.len,raw.ej,t]
      have h:(C α * a * A.e + Q)^128=C (α^128) * a^128 * A.e^128 + Q^128:=by
        rw[show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_pow,mul_pow, <- map_pow]
      rw[h,map_mul]
      have j:linear η Kl=B + a^128:=by rw[hB];ring
      rw[j]
      have E:(2:L[X])=0:=CharTwo.two_eq_zero
      linear_combination C (α^128) * a^128 * A.e^128 * E
    rw[d]
    have O:((linear η Cz + C (α^128) * B + C (α^128 * α) * a) * A.e^128).natDegree <=
        128 * A.e.natDegree + 1024:=by
      have T:(linear η Cz + C (α^128) * B + C (α^128 * α) * a).natDegree<=128:=
        (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
          (max_le (by omega) ((natDegree_C_mul_le _ _).trans (by omega))))
          ((natDegree_C_mul_le _ _).trans (by omega)))
      refine natDegree_mul_le.trans ?_;rw[natDegree_pow];omega
    have P:(Q^128).natDegree<=128 * A.e.natDegree + 1024:=by rw[natDegree_pow];omega
    have S:(C (α^128) * A.e^127 * Q).natDegree<=128 * A.e.natDegree + 1024:=
      natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans (by rw[natDegree_pow])) le_rfl).trans (by omega))
    exact((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le O P)) S)).trans (by omega)
  have v:R.card<=G.natDegree:=by
    by_contra! s;exact m (ujy.bms G R s f)
  omega
private lemma dt2 (A:Source L) (R:Finset L) (v:ujy.agz A R)
    (o:A.ℓ=128) (b:A.U.natDegree=128 * A.e.natDegree + 16384)
    (c a:ℕ)
    (m n k r j q:ℕ) (h1:16384=2^j * (k + 1)) (h2:128 * a=q * (k + 1))
    (d:Odd q) (t:n < 2^j) (g:0 < r) (u:r<=128)
    (f:(m * 0 + n * c + k + 1) * r < (m + 1) * (n + 1) * (k + 1))
    (w:abG A 0 128 0 (128 * A.e.natDegree) 16384)
    (x:abG A 1 128 c (128 * A.e.natDegree) (128 * a)):
    R.card<=(m * A.U.natDegree + n * (A.U.natDegree-16384 + 128 * a) + k)/r:=by
  have h:=aJG w x m n k r
    ((m * A.U.natDegree + n * (A.U.natDegree-16384 + 128 * a) + k)/r)
    j q h1 h2 d t g (by omega)
    (by
      have l:128 * A.e.natDegree + 128 * a=A.U.natDegree-16384 + 128 * a:=by omega
      rw[<- b,l]
      have s:=Nat.div_add_mod (m * A.U.natDegree + n * (A.U.natDegree-16384 + 128 * a) + k) r
      have p:=Nat.mod_lt (m * A.U.natDegree + n * (A.U.natDegree-16384 + 128 * a) + k) g
      nlinarith)
    f
  exact ujy.aju h v
section
set_option maxHeartbeats 12000000
private lemma eow (η:BF64 →+* L) (A:Source L) (H:L[X])
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) H)
    (R:Finset L) (rt:ujy.agz A R)
    (hd:(linear η Kl).natDegree=16384) (F:(linear η Cz).natDegree=64)
    (r:16384 < A.U.natDegree) (y:A.U.natDegree < 32768)
    (c:ℕ) (wz:c=A.U.natDegree/128) (hc:128<=c/\c<=255)
    (wc:H.natDegree=A.e.natDegree + 128) (k:A.U.natDegree=128 * A.e.natDegree + 16384):
    64 * R.card<=262144 + 17 * A.U.natDegree \/
    R.card + 15360<=A.U.natDegree \/
    24 * R.card + 2049<=11 * A.U.natDegree \/
    7 * R.card<=49151 + A.U.natDegree:=by
  have m (ind:uvA.bXn A.e (A.e * linear η Kl + H) (linear η Cz)):=
    Or.inl (b:=R.card + 15360<=A.U.natDegree \/
      24 * R.card + 2049<=11 * A.U.natDegree\/7 * R.card<=49151 + A.U.natDegree)
      (uvA.bOu raw rt hd ind)
  have wa:0 < A.e.natDegree:=by omega
  obtain⟨T5,hT5def⟩ : ∃ q:L[X],q=linear η ML.avn:=⟨_,rfl⟩
  have wi:=iFj η
  have w:T5.natDegree=128:=hT5def ▸ wi.1
  have i:T5.leadingCoeff=1:=hT5def ▸ wi.2
  have wj:T5≠0:=by intro hz;rw[hz,natDegree_zero] at w;omega
  obtain⟨α,hα⟩ : ∃ x:L,x=H.leadingCoeff/A.e.leadingCoeff:=⟨_,rfl⟩
  obtain⟨Q,hQdef⟩ : ∃ q:L[X],q=H-C α * T5 * A.e:=⟨_,rfl⟩
  have D:H=C α * T5 * A.e + Q:=by rw[hQdef];ring
  have wt:Q.natDegree < A.e.natDegree + 128:=by
    have wg:(C α * T5 * A.e).natDegree<=A.e.natDegree + 128:=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
    have wu:Q.natDegree<=A.e.natDegree + 128:=by
      rw[hQdef];exact(natDegree_sub_le _ _).trans (max_le (by omega) wg)
    apply lt_of_le_of_ne wu
    intro wl
    have wk:Q.coeff (A.e.natDegree + 128)=0:=by
      rw[hQdef,coeff_sub,mul_assoc,coeff_C_mul,show A.e.natDegree + 128=H.natDegree by omega,
        coeff_natDegree,show H.natDegree=(T5 * A.e).natDegree by rw[natDegree_mul wj raw.en];omega,
        coeff_natDegree,leadingCoeff_mul,i,one_mul,hα,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr raw.en),sub_self]
    rw[<- wl,coeff_natDegree,leadingCoeff_eq_zero] at wk
    rw[wk,natDegree_zero] at wl;omega
  by_cases wx:Q.natDegree<=A.e.natDegree + 8
  · have S:=icv η A H T5 Q α raw R rt F w hT5def wa k D wx
    right;left;clear*-S r;omega
  set a:=Q.natDegree-A.e.natDegree
  have s:9<=a/\a<=127/\Q.natDegree=A.e.natDegree + a:=by omega
  by_cases V:64 < a /\ ¬ 16∣a
  · obtain⟨p1,hp1def⟩ : ∃ q:L[X],q=H-C α * Polynomial.X^128 * A.e:=⟨_,rfl⟩
    have M:p1=C α * (T5-Polynomial.X^128) * A.e + Q:=by rw[hp1def,D];ring
    have wv:p1.natDegree=A.e.natDegree + a:=by
      have wf:(T5-Polynomial.X^128).natDegree<=64:=hT5def ▸ ibF η
      have l:(C α * (T5-Polynomial.X^128) * A.e).natDegree<=A.e.natDegree + 64:=
        natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans wf) le_rfl).trans (by omega))
      rw[M,natDegree_add_eq_right_of_natDegree_lt (by omega),s.2.2]
    have wd:A.e * linear η Kl + H=(A.e * linear η Kl + p1) + C α * Polynomial.X^128 * A.e:=by
      rw[hp1def];ring
    have ind:=ML.fEs α (ML.bYX η raw.en wv (by omega) V.2)
    rw[<- wd] at ind
    exact m ind
  by_cases t:(32 < a/\a < 64 /\ ¬ 16∣a)\/(8 < a/\a < 32 /\ ¬ 4∣a)
  ·exact m (ML.fPg η α raw.en (hT5def ▸ D) s.2.2 t)
  obtain⟨g,hgdef⟩ : ∃ q:L[X],q=C (α^128) * (linear η Kl * A.e^128) + A.U:=⟨_,rfl⟩
  have n:g.natDegree=128 * A.e.natDegree + 128 * a:=by
    have wD:linear η Kl-T5^128 =
        linear η ML.anr + C (η ML.aNL) * linear η Cz + C (η ML.aA8) * linear η ML.ao3:=
      hT5def ▸ fEr η
    obtain⟨B,hB⟩ : ∃ q:L[X],q=linear η Kl-T5^128:=⟨_,rfl⟩
    have W:B.natDegree<=64:=by
      rw[hB,wD]
      have d1:(linear η ML.anr).natDegree<=16:=ujC η ML.anr 4 (by decide)
      have d2:(C (η ML.aNL) * linear η Cz).natDegree<=64:=(natDegree_C_mul_le _ _).trans F.le
      have d3:(C (η ML.aA8) * linear η ML.ao3).natDegree<=32:=
        (natDegree_C_mul_le _ _).trans (ujC η ML.ao3 5 (by decide))
      exact(natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) d2)) (by omega))
    have wn:g=(C (α^128) * B + linear η Cz) * A.e^128 + Q^128:=by
      rw[hgdef,raw.eu,raw.len,D]
      have wo:(C α * T5 * A.e + Q)^128=C (α^128) * T5^128 * A.e^128 + Q^128:=by
        rw[show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_pow,mul_pow, <- map_pow]
      rw[wo]
      have wp:linear η Kl=B + T5^128:=by rw[hB];ring
      rw[wp]
      have T:(2:L[X])=0:=CharTwo.two_eq_zero
      linear_combination C (α^128) * T5^128 * A.e^128 * T
    rw[wn]
    have l1:((C (α^128) * B + linear η Cz) * A.e^128).natDegree<=128 * A.e.natDegree + 64:=by
      have wG:(C (α^128) * B + linear η Cz).natDegree<=64:=
        (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans W) F.le)
      refine natDegree_mul_le.trans ?_;rw[natDegree_pow];omega
    have l2:(Q^128).natDegree=128 * A.e.natDegree + 128 * a:=by rw[natDegree_pow,s.2.2];omega
    rw[natDegree_add_eq_right_of_natDegree_lt (by omega),l2]
  have wA:g≠0:=by intro hz;rw[hz,natDegree_zero] at n;omega
  obtain⟨p1_c,ph_c⟩ := raw.u4e hd (by decide) c (by omega)
  obtain⟨_,_,pu_c,pv_c⟩ := raw.pack le_rfl
  rw[raw.len] at pu_c pv_c
  have wE:GQ A 1 128 c (A.e^128):=by
    simpa only[one_mul,mul_zero,add_zero,zero_add] using p1_c.mul pv_c
  have wF:GQ A 1 128 c g:=by
    rw[hgdef];apply GQ.add
    · apply GQ.scale
      simpa only[mul_zero,add_zero,zero_add] using ph_c.mul pv_c
    ·simpa only[one_mul,mul_zero,add_zero,zero_add] using p1_c.mul pu_c
  obtain⟨vg,_⟩ : ∃ v:abG A 1 128 c (128 * A.e.natDegree) (128 * a),True:=
    ⟨⟨⟨A.e^128,pow_ne_zero _ raw.en,by rw[natDegree_pow],wE⟩,⟨g,wA,n,wF⟩⟩,trivial⟩
  obtain⟨uU,_⟩ : ∃ u:abG A 0 128 0 (128 * A.e.natDegree) 16384,True:=
    ⟨⟨⟨A.e^128,pow_ne_zero _ raw.en,by rw[natDegree_pow],pv_c⟩,⟨A.U,raw.un,by omega,pu_c⟩⟩,trivial⟩
  clear_value a
  by_cases G:a=64
  · obtain⟨uh,_⟩ := aZu raw hd 128 c wc (by decide) (by omega)
    have j:(3 * c + 1 * c + 8191 + 1) * 7 < (3 + 1) * (1 + 1) * (8191 + 1):=by clear*-hc;omega
    have ws:=aJG uh vg 3 1 8191 7 ((49151 + A.U.natDegree)/7) 1 1 rfl (by omega) ⟨0,by omega⟩
      (by omega) (by omega) (by rw[raw.len];omega) (by clear*-r y k G;omega) j
    have N:=ujy.aju ws rt
    right;right;right;clear*-N;omega
  by_cases O:32∣a
  · obtain⟨q32,hq32⟩ := O
    have d:Odd q32:=⟨q32/2,by clear*-hq32 s G;omega⟩
    have f:a<=96:=by clear*-hq32 s;omega
    have j:(4 * 0 + 2 * c + 4095 + 1) * 13 < (4 + 1) * (2 + 1) * (4095 + 1):=by clear*-hc;omega
    have N:=dt2 A R rt raw.len k c a
      4 2 4095 13 2 q32 rfl (by omega) d (by omega) (by omega) (by omega) j uU vg
    right;clear*-N r y f;omega
  by_cases o:16∣a
  · obtain⟨q16,hq16⟩ := o
    have d:Odd q16:=by
      by_contra ho
      have T:q16 % 2=0:=by by_contra h;refine ho ⟨q16/2, ?_⟩;omega
      refine O ⟨q16/2, ?_⟩;clear*-hq16 T;omega
    have f:a<=112:=by clear*-hq16 s;omega
    have j:(9 * 0 + 2 * c + 2047 + 1) * 24 < (9 + 1) * (2 + 1) * (2047 + 1):=by clear*-hc;omega
    have N:=dt2 A R rt raw.len k c a
      9 2 2047 24 3 q16 rfl (by omega) d (by omega) (by omega) (by omega) j uU vg
    right;clear*-N r y f;omega
  by_cases wh:8∣a
  · obtain⟨q8,hq8⟩ := wh
    have we:a < 64:=by by_contra I;refine V ⟨?_,o⟩;omega
    have d:Odd q8:=by
      by_contra ho
      have T:q8 % 2=0:=by by_contra h;refine ho ⟨q8/2, ?_⟩;omega
      refine o ⟨q8/2, ?_⟩;clear*-hq8 T;omega
    have f:a<=56:=by clear*-hq8 we;omega
    have j:(27 * 0 + 3 * c + 1023 + 1) * 64 < (27 + 1) * (3 + 1) * (1023 + 1):=by clear*-hc;omega
    have N:=dt2 A R rt raw.len k c a
      27 3 1023 64 4 q8 rfl (by omega) d (by omega) (by omega) (by omega) j uU vg
    right;clear*-N r y f;omega
  have E:a < 32/\4∣a:=by
    have wb:a < 64:=by by_contra I;refine V ⟨?_,o⟩;omega
    have z:a < 32:=by by_contra I;refine t (.inl ⟨?_,wb,o⟩);omega
    have h4:4∣a:=by by_contra wC;refine t (.inr ⟨?_,z,wC⟩);omega
    exact⟨z,h4⟩
  obtain⟨q4,hq4⟩ := E.2
  have f:a<=28:=by clear*-hq4 E;omega
  have d:Odd q4:=by
    by_contra ho
    have T:q4 % 2=0:=by by_contra h;refine ho ⟨q4/2, ?_⟩;omega
    refine wh ⟨q4/2, ?_⟩;clear*-hq4 T;omega
  obtain⟨h',hh'def⟩ : ∃ q:L[X],q=linear η Kl + C α * T5:=⟨_,rfl⟩
  have wB:agF h':=by rw[hh'def,hT5def];exact fHY raw.high (fDe α (add_linear _ _))
  have ww:A.J=A.e * h' + Q:=by rw[raw.ej,D,hh'def];ring
  set P:=c-96
  have wy:P<=159:=by omega
  obtain⟨p1',ph'⟩ := fRs raw wB ww P (by omega)
  obtain⟨g',hg'def⟩ : ∃ q:L[X],q=C (α^128) * (h' * A.e^128) + A.U:=⟨_,rfl⟩
  have p:g'.natDegree=128 * A.e.natDegree + 128 * a:=by
    have I:g'=g + C (α^128 * α) * T5 * A.e^128:=by
      rw[hg'def,hgdef,hh'def,map_mul];ring
    have l2:(C (α^128 * α) * T5 * A.e^128).natDegree<=128 * A.e.natDegree + 128:=
      natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans w.le) (by rw[natDegree_pow])).trans (by omega))
    rw[I,natDegree_add_eq_left_of_natDegree_lt (by omega),n]
  have wm:g'≠0:=by intro hz;rw[hz,natDegree_zero] at p;omega
  have wq:GQ A 1 128 P (A.e^128):=by
    simpa only[one_mul,mul_zero,add_zero,zero_add] using p1'.mul pv_c
  have wr:GQ A 1 128 P g':=by
    rw[hg'def];apply GQ.add
    ·apply GQ.scale;simpa only[mul_zero,add_zero,zero_add] using ph'.mul pv_c
    ·simpa only[one_mul,mul_zero,add_zero,zero_add] using p1'.mul pu_c
  obtain⟨vg',_⟩ : ∃ v:abG A 1 128 P (128 * A.e.natDegree) (128 * a),True:=
    ⟨⟨⟨A.e^128,pow_ne_zero _ raw.en,by rw[natDegree_pow],wq⟩,⟨g',wm,p,wr⟩⟩,trivial⟩
  have j:(25 * 0 + 5 * P + 511 + 1) * 61 < (25 + 1) * (5 + 1) * (511 + 1):=by clear*-wy;omega
  have N:=dt2 A R rt raw.len k P a
    25 5 511 61 5 q4 rfl (by omega) d (by omega) (by omega) (by omega) j uU vg'
  right;clear*-N r y f;omega
end
private lemma ii6 (η:BF64 →+* L) (A:Source L) (l:L[X])
  (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) l)
  (R:Finset L) (o:ujy.agz A R)
  (n:(linear η Kl).natDegree=16384) (g:(linear η Cz).natDegree=64)
  (k:16384 < A.U.natDegree) (j:A.U.natDegree < 32768)
  (c:ℕ) (d:c=A.U.natDegree/128) (m:128<=c/\c<=255)
  (f:l.natDegree=A.e.natDegree + 128) (b:A.U.natDegree=128 * A.e.natDegree + 16384):
  (A.U.natDegree<=21119/\1408 * R.card<=10373120 + 183 * A.U.natDegree) \/
  (21120<=A.U.natDegree/\100 * R.card<=245000 + 37 * A.U.natDegree) \/
  R.card<=A.U.natDegree-15360:=by
 have a:=eow η A l raw R o n g k j c d m f b
 clear*-a
 rcases a with h | h | h | h<;>omega
private lemma ii5 (η:BF64 →+* L) (A:Source L) (y:L[X])
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) y)
    (R:Finset L) (t:ujy.agz A R)
    (w:(linear η Kl).natDegree=16384) (I:(linear η Cz).natDegree=64)
    (D:IsCoprime y A.e):
    A.U.natDegree<=16384\/32768<=A.U.natDegree\/128 * A.e.natDegree + 32768<=A.U.natDegree \/
    (A.U.natDegree<=21119/\1408 * R.card<=10373120 + 183 * A.U.natDegree) \/
    (21120<=A.U.natDegree/\100 * R.card<=245000 + 37 * A.U.natDegree) \/
    (A.U.natDegree=128 * A.e.natDegree + 16384/\R.card<=A.U.natDegree-15360) \/
    (A.U.natDegree=128 * A.e.natDegree + 1024/\896 * R.card<=6291456 + 149 * A.U.natDegree):=by
  have top:=raw.top
  by_cases J:A.U.natDegree<=16384\/32768<=A.U.natDegree\/128 * A.e.natDegree + 32768<=A.U.natDegree
  · rcases J with h | h | h
    ·exact Or.inl h
    ·exact Or.inr (Or.inl h)
    ·exact Or.inr (Or.inr (Or.inl h))
  push Not at J
  have l:16384 < A.U.natDegree:=by omega
  have k:A.U.natDegree < 32768:=by omega
  have N:A.U.natDegree < 128 * A.e.natDegree + 32768:=by omega
  set c:=A.U.natDegree/128 with m
  have C:128<=c/\c<=255:=by omega
  have b (E:A.U.natDegree<=21119->1408 * R.card<=10373120 + 183 * A.U.natDegree)
      (G:21120<=A.U.natDegree->100 * R.card<=245000 + 37 * A.U.natDegree):
      A.U.natDegree<=16384\/32768<=A.U.natDegree\/128 * A.e.natDegree + 32768<=A.U.natDegree \/
      (A.U.natDegree<=21119/\1408 * R.card<=10373120 + 183 * A.U.natDegree) \/
      (21120<=A.U.natDegree/\100 * R.card<=245000 + 37 * A.U.natDegree) \/
      (A.U.natDegree=128 * A.e.natDegree + 16384/\R.card<=A.U.natDegree-15360) \/
      (A.U.natDegree=128 * A.e.natDegree + 1024/\896 * R.card<=6291456 + 149 * A.U.natDegree):=by
    by_cases H:A.U.natDegree<=21119
    ·right;right;right;left;exact⟨H,E H⟩
    ·right;right;right;right;left;exact⟨by omega,G (by omega)⟩
  have d (ind:uvA.bXn A.e (A.e * linear η Kl + y) (linear η Cz)):=by
    have r:=uvA.bOu raw t w ind
    exact b (fun _=>by omega) (fun _=>by omega)
  by_cases T:y.natDegree<=A.e.natDegree
  ·exact d (ML.bGz η raw.en (by omega) (by omega) (by omega) (by omega))
  set s:=y.natDegree-A.e.natDegree
  have n:1<=s/\s<=255/\y.natDegree=A.e.natDegree + s/\A.U.natDegree=128 * A.e.natDegree + 128 * s:=by
    omega
  by_cases O:s < 32
  · by_cases V:s=4
    ·exact d (ML.cRZ η raw.en (by omega) (by omega))
    by_cases W:s=8
    · rcases ML.iPS η raw.en D (by omega) (by omega) with a | a
      ·exact d a
      · have r:=uvA.fPh raw t w (by omega) a
        right;right;right;right;right;right;constructor<;>omega
    by_cases o:s=16
    · obtain⟨u,v⟩ := aZu raw w s c n.2.2.1 (by omega) (by omega)
      have f:(2 * c + 7 * 0 + 2047 + 1) * 19 < (2 + 1) * (7 + 1) * (2047 + 1):=by clear*-C;omega
      have j:=aJG u v 2 7 2047 19 ((34815 + 7 * A.U.natDegree)/19) 3 1 rfl (by omega) ⟨0,by omega⟩
        (by omega) (by omega) (by rw[raw.len];omega) (by omega) f
      have z:=ujy.aju j t
      exact b (fun _=>by omega) (fun _=>by omega)
    ·exact d (ML.bGz η raw.en (by omega) (by omega) (by omega) (by omega))
  by_cases o: ¬ 16∣s
  ·exact d (ML.bYX η raw.en n.2.2.1 (by omega) o)
  push Not at o
  obtain⟨k0,hk0⟩ := o
  by_cases x:Odd k0
  · obtain⟨u,v⟩ := aZu raw w s c n.2.2.1 (by omega) (by omega)
    have f:(2 * c + 7 * 0 + 2047 + 1) * 19 < (2 + 1) * (7 + 1) * (2047 + 1):=by clear*-C;omega
    have j:=aJG u v 2 7 2047 19 ((34815 + 7 * A.U.natDegree)/19) 3 k0 rfl (by omega) x
      (by omega) (by omega) (by rw[raw.len];omega) (by omega) f
    have z:=ujy.aju j t
    exact b (fun _=>by omega) (fun _=>by omega)
  by_cases S:k0 % 4=2
  · obtain⟨u,v⟩ := aZu raw w s c n.2.2.1 (by omega) (by omega)
    have f:(2 * c + 2 * 0 + 4095 + 1) * 8 < (2 + 1) * (2 + 1) * (4095 + 1):=by clear*-C;omega
    have j:=aJG u v 2 2 4095 8 ((36863 + 2 * A.U.natDegree)/8) 2 (k0/2) rfl (by omega) ⟨k0/4,by omega⟩
      (by omega) (by omega) (by rw[raw.len];omega) (by omega) f
    have z:=ujy.aju j t
    exact b (fun _=>by omega) (fun _=>by omega)
  have q:s=64\/s=128\/s=192:=by
    have:k0 % 2=0:=by by_contra h;exact x ⟨k0/2,by omega⟩
    omega
  rcases q with P | M | g
  · obtain⟨E,G⟩ := im1 η A y raw R t w I l k c m C (by omega) (by omega)
    exact b E G
  · rcases ii6 η A y raw R t w I l k c m C (by omega) (by omega) with E | G | Q
    ·exact Or.inr (Or.inr (Or.inr (Or.inl E)))
    ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl G))))
    ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,Q⟩)))))
  · obtain⟨u,v⟩ := aZu raw w s c n.2.2.1 (by omega) (by omega)
    by_cases p:A.U.natDegree<=29183
    · have B:c<=227:=by omega
      have f:(4 * c + 1 * 0 + 8191 + 1) * 9 < (4 + 1) * (1 + 1) * (8191 + 1):=by clear*-B;omega
      have j:=aJG u v 4 1 8191 9 ((73727 + A.U.natDegree)/9) 1 3 rfl (by omega) ⟨1,by omega⟩
        (by omega) (by omega) (by rw[raw.len];omega) (by clear*-l k n g;omega) f
      have z:=ujy.aju j t
      exact b (fun h=>by clear*-h z l k p n g;omega)
        (fun h=>by clear*-h z l k p n g;omega)
    · have f:(3 * c + 1 * 0 + 8191 + 1) * 7 < (3 + 1) * (1 + 1) * (8191 + 1):=by clear*-C;omega
      have j:=aJG u v 3 1 8191 7 ((57343 + A.U.natDegree)/7) 1 3 rfl (by omega) ⟨1,by omega⟩
        (by omega) (by omega) (by rw[raw.len];omega) (by clear*-l k n g;omega) f
      have z:=ujy.aju j t
      exact b (fun h=>by clear*-h z l k p n g;omega)
        (fun h=>by clear*-h z l k p n g;omega)
lemma Frame.iIO {S:Source K} {p:K[X]}
    (f:Frame S 128 16384 (linear emb Kl) (linear emb Cz) p):
    ∃ M:ℕ,Witness S M /\
      (S.U.natDegree<=16384\/32768<=S.U.natDegree\/128 * S.e.natDegree + 32768<=S.U.natDegree \/
       (S.U.natDegree<=21119/\1408 * M<=10373120 + 183 * S.U.natDegree) \/
       (21120<=S.U.natDegree/\100 * M<=245000 + 37 * S.U.natDegree) \/
       (S.U.natDegree=128 * S.e.natDegree + 16384/\M<=S.U.natDegree-15360) \/
       (S.U.natDegree=128 * S.e.natDegree + 1024/\896 * M<=6291456 + 149 * S.U.natDegree)):=by
  let η:=(jK).comp emb
  let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
  have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
  have d:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
  have r:IsCoprime A.U (A.e^A.ℓ):=by
    change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
    rw[<- Polynomial.map_pow];exact f.redU.map (mapRingHom jK)
  let k:=p.map jK
  have j:Frame A 128 16384 (linear η Kl) (linear η Cz) k:=by
    refine⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
      (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,d,r,add_linear _ _,add_linear _ _,
      ?_, ?_, ?_, ?_⟩
    ·change S.J.map jK=_;rw[f.ej,Polynomial.map_add,Polynomial.map_mul,aQM]
    ·change S.U.map jK=_;rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,aQM]
    ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree + 16384;rw[natDegree_map,natDegree_map,f.jd]
    · change (S.U.map jK).natDegree=max (128 * (S.e.map jK).natDegree + 128/2) (128 * k.natDegree)
      rw[natDegree_map,natDegree_map,natDegree_map,f.top]
  let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
  have y:ujy.agz A R:=by
    intro x n
    obtain⟨u,v⟩ := Finset.mem_filter.mp n
    have m:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
    refine⟨v,m, ?_⟩
    intro ne;obtain⟨b,c,eq⟩ := d
    have t:=congrArg (Polynomial.eval x) eq
    simp[eval_add,eval_mul,v,ne] at t
  have w:A.U.natDegree=S.U.natDegree:=natDegree_map jK
  have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
  have s:(linear η Kl).natDegree=16384:=Kt η Kl 14 (by decide) (by decide +kernel)
  have l:(linear η Cz).natDegree=64:=Kt η Cz 6 unQ.1 unQ.2
  have g:IsCoprime k A.e:=by
    obtain⟨u,v,eq⟩ := d
    refine⟨u,v + u * linear η Kl, ?_⟩
    rw[j.ej] at eq;linear_combination eq
  refine⟨R.card, ?_, ?_⟩
  · let Q:= ∏ a∈R,(Polynomial.X-C a)
    have q:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
    have z:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
    refine⟨1,by decide,Q,q,by omega, ?_⟩
    intro x n m
    have o:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr m),n⟩
    apply(rootMultiplicity_pos q).mpr
    exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ o)
  · have h:=ii5 η A k j R y s l g
    rw[w,ne] at h;exact h
section
set_option maxHeartbeats 12000000
private lemma iqc (η:BF64 →+* L) (A:Source L) (q:L[X])
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) q)
    (R:Finset L) (p:ujy.agz A R)
    (n:(linear η Kl).natDegree=16384) (y:(linear η Cz).natDegree=64)
    (z:IsCoprime q A.e):
    A.U.natDegree<=21119\/29184<=A.U.natDegree\/128 * A.e.natDegree + 32768<=A.U.natDegree \/
    64 * R.card<=262144 + 17 * A.U.natDegree \/
    (A.U.natDegree=128 * A.e.natDegree + 8192/\9 * R.card<=73727 + A.U.natDegree) \/
    (A.U.natDegree=128 * A.e.natDegree + 24576/\9 * R.card<=73727 + A.U.natDegree) \/
    (A.U.natDegree=128 * A.e.natDegree + 16384/\R.card + 15360<=A.U.natDegree) \/
    (A.U.natDegree=128 * A.e.natDegree + 16384/\24 * R.card + 2049<=11 * A.U.natDegree) \/
    (A.U.natDegree=128 * A.e.natDegree + 16384/\7 * R.card<=49151 + A.U.natDegree):=by
  have top:=raw.top
  by_cases w:A.U.natDegree<=21119\/29184<=A.U.natDegree\/128 * A.e.natDegree + 32768<=A.U.natDegree
  · rcases w with h | h | h
    ·exact Or.inl h
    ·exact Or.inr (Or.inl h)
    ·exact Or.inr (Or.inr (Or.inl h))
  push Not at w
  have o:16384 < A.U.natDegree:=by omega
  have t:A.U.natDegree < 32768:=by omega
  have D:A.U.natDegree < 128 * A.e.natDegree + 32768:=by omega
  set c:=A.U.natDegree/128 with m
  have r:128<=c/\c<=227:=by omega
  right;right;right
  have a:=uvA.bOu raw p n
  by_cases I:q.natDegree<=A.e.natDegree
  ·left;exact a (ML.bGz η raw.en (by omega) (by omega) (by omega) (by omega))
  set s:=q.natDegree-A.e.natDegree
  have f:1<=s/\s<=255/\q.natDegree=A.e.natDegree + s/\A.U.natDegree=128 * A.e.natDegree + 128 * s:=by
    omega
  by_cases M:s=8
  · obtain⟨u,v⟩ := aZu raw n s c f.2.2.1 (by omega) (by omega)
    have b:(8 * c + 15 * 0 + 1023 + 1) * 51 < (8 + 1) * (15 + 1) * (1023 + 1):=by clear*-r;omega
    have d:=aJG u v 8 15 1023 51 ((132095 + 15 * A.U.natDegree)/51) 4 1 rfl (by omega) ⟨0,by decide⟩
      (by decide) (by decide) (by rw[raw.len];decide) (by clear*-f;omega) b
    have j:=ujy.aju d p
    left;clear*-j t;omega
  by_cases l: ¬ 16∣s
  · left
    by_cases E:s < 32
    · by_cases J:s=4
      ·exact a (ML.cRZ η raw.en (by omega) (by omega))
      exact a (ML.bGz η raw.en (by omega) (by omega) (by omega) (by omega))
    exact a (ML.bYX η raw.en f.2.2.1 (by omega) l)
  push Not at l
  obtain⟨k0,hk0⟩ := l
  by_cases k:Odd k0
  · obtain⟨u,v⟩ := aZu raw n s c f.2.2.1 (by omega) (by omega)
    have b:(8 * c + 7 * 0 + 2047 + 1) * 38 < (8 + 1) * (7 + 1) * (2047 + 1):=by clear*-r;omega
    have d:=aJG u v 8 7 2047 38 ((133119 + 7 * A.U.natDegree)/38) 3 k0 rfl (by omega) k
      (by decide) (by decide) (by rw[raw.len];decide) (by clear*-f;omega) b
    have j:=ujy.aju d p
    left;clear*-j o;omega
  by_cases H:k0 % 4=2
  · obtain⟨u,v⟩ := aZu raw n s c f.2.2.1 (by omega) (by omega)
    have b:(8 * c + 3 * 0 + 4095 + 1) * 24 < (8 + 1) * (3 + 1) * (4095 + 1):=by clear*-r;omega
    have d:=aJG u v 8 3 4095 24 ((135167 + 3 * A.U.natDegree)/24) 2 (k0/2) rfl (by omega) ⟨k0/4,by omega⟩
      (by decide) (by decide) (by rw[raw.len];decide) (by clear*-f;omega) b
    have j:=ujy.aju d p
    left;clear*-j o;omega
  have g:s=64\/s=128\/s=192:=by
    have:k0 % 2=0:=by by_contra h;exact k ⟨k0/2,by omega⟩
    omega
  rcases g with G | B | C
  · obtain⟨u,v⟩ := aZu raw n s c f.2.2.1 (by omega) (by omega)
    have b:(4 * c + 1 * 0 + 8191 + 1) * 9 < (4 + 1) * (1 + 1) * (8191 + 1):=by clear*-r;omega
    have d:=aJG u v 4 1 8191 9 ((73727 + 1 * A.U.natDegree)/9) 1 1 rfl (by omega) ⟨0,by decide⟩
      (by decide) (by decide) (by rw[raw.len];decide) (by clear*-f;omega) b
    have j:=ujy.aju d p
    right;left;exact⟨by omega,by clear*-j;omega⟩
  · have x:A.U.natDegree=128 * A.e.natDegree + 16384:=by omega
    rcases eow η A q raw R p n y o t c m (by omega) (by omega) x with h|h|h|h
    ·exact Or.inl h
    ·right;right;right;left;exact⟨x,h⟩
    ·right;right;right;right;left;exact⟨x,h⟩
    ·right;right;right;right;right;exact⟨x,h⟩
  · obtain⟨u,v⟩ := aZu raw n s c f.2.2.1 (by omega) (by omega)
    have b:(4 * c + 1 * 0 + 8191 + 1) * 9 < (4 + 1) * (1 + 1) * (8191 + 1):=by clear*-r;omega
    have d:=aJG u v 4 1 8191 9 ((73727 + 1 * A.U.natDegree)/9) 1 3 rfl (by omega) ⟨1,by decide⟩
      (by decide) (by decide) (by rw[raw.len];decide) (by clear*-f;omega) b
    have j:=ujy.aju d p
    right;right;left;exact⟨by omega,by clear*-j;omega⟩
lemma Frame.cTQ {S:Source K} {p:K[X]}
    (f:Frame S 128 16384 (linear emb Kl) (linear emb Cz) p):
    ∃ M:ℕ,Witness S M /\
      (S.U.natDegree<=21119\/29184<=S.U.natDegree\/128 * S.e.natDegree + 32768<=S.U.natDegree \/
    64 * M<=262144 + 17 * S.U.natDegree \/
    (S.U.natDegree=128 * S.e.natDegree + 8192/\9 * M<=73727 + S.U.natDegree) \/
    (S.U.natDegree=128 * S.e.natDegree + 24576/\9 * M<=73727 + S.U.natDegree) \/
    (S.U.natDegree=128 * S.e.natDegree + 16384/\M + 15360<=S.U.natDegree) \/
    (S.U.natDegree=128 * S.e.natDegree + 16384/\24 * M + 2049<=11 * S.U.natDegree) \/
    (S.U.natDegree=128 * S.e.natDegree + 16384/\7 * M<=49151 + S.U.natDegree)):=by
  let η:=(jK).comp emb
  let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
  have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
  have d:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
  have r:IsCoprime A.U (A.e^A.ℓ):=by
    change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
    rw[<- Polynomial.map_pow];exact f.redU.map (mapRingHom jK)
  let k:=p.map jK
  have j:Frame A 128 16384 (linear η Kl) (linear η Cz) k:=by
    refine⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
      (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,d,r,add_linear _ _,add_linear _ _,
      ?_, ?_, ?_, ?_⟩
    ·change S.J.map jK=_;rw[f.ej,Polynomial.map_add,Polynomial.map_mul,aQM]
    ·change S.U.map jK=_;rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,aQM]
    ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree + 16384;rw[natDegree_map,natDegree_map,f.jd]
    · change (S.U.map jK).natDegree=max (128 * (S.e.map jK).natDegree + 128/2) (128 * k.natDegree)
      rw[natDegree_map,natDegree_map,natDegree_map,f.top]
  let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
  have y:ujy.agz A R:=by
    intro x n
    obtain⟨u,v⟩ := Finset.mem_filter.mp n
    have m:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
    refine⟨v,m, ?_⟩
    intro ne;obtain⟨b,c,eq⟩ := d
    have t:=congrArg (Polynomial.eval x) eq
    simp[eval_add,eval_mul,v,ne] at t
  have w:A.U.natDegree=S.U.natDegree:=natDegree_map jK
  have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
  have s:(linear η Kl).natDegree=16384:=Kt η Kl 14 (by decide) (by decide +kernel)
  have l:(linear η Cz).natDegree=64:=Kt η Cz 6 unQ.1 unQ.2
  have g:IsCoprime k A.e:=by
    obtain⟨u,v,eq⟩ := d
    refine⟨u,v + u * linear η Kl, ?_⟩
    rw[j.ej] at eq;linear_combination eq
  refine⟨R.card, ?_, ?_⟩
  · let Q:= ∏ a∈R,(Polynomial.X-C a)
    have q:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
    have z:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
    refine⟨1,by decide,Q,q,by omega, ?_⟩
    intro x n m
    have o:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr m),n⟩
    apply(rootMultiplicity_pos q).mpr
    exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ o)
  · have h:=iqc η A k j R y s l g
    rw[w,ne] at h;exact h
private lemma iqe (η:BF64 →+* L) (A:Source L) (q:L[X])
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) q)
    (R:Finset L) (p:ujy.agz A R)
    (n:(linear η Kl).natDegree=16384) (y:(linear η Cz).natDegree=64)
    (z:IsCoprime q A.e):
    A.U.natDegree<=21119\/31744<=A.U.natDegree\/128 * A.e.natDegree + 32768<=A.U.natDegree \/
    64 * R.card<=262144 + 17 * A.U.natDegree \/
    (A.U.natDegree=128 * A.e.natDegree + 8192/\7 * R.card<=57343 + A.U.natDegree) \/
    (A.U.natDegree=128 * A.e.natDegree + 24576/\7 * R.card<=57343 + A.U.natDegree) \/
    (A.U.natDegree=128 * A.e.natDegree + 16384/\R.card + 15360<=A.U.natDegree) \/
    (A.U.natDegree=128 * A.e.natDegree + 16384/\24 * R.card + 2049<=11 * A.U.natDegree) \/
    (A.U.natDegree=128 * A.e.natDegree + 16384/\7 * R.card<=49151 + A.U.natDegree):=by
  have top:=raw.top
  by_cases w:A.U.natDegree<=21119\/31744<=A.U.natDegree\/128 * A.e.natDegree + 32768<=A.U.natDegree
  · rcases w with h | h | h
    ·exact Or.inl h
    ·exact Or.inr (Or.inl h)
    ·exact Or.inr (Or.inr (Or.inl h))
  push Not at w
  have o:16384 < A.U.natDegree:=by omega
  have t:A.U.natDegree < 32768:=by omega
  have D:A.U.natDegree < 128 * A.e.natDegree + 32768:=by omega
  set c:=A.U.natDegree/128 with m
  have r:128<=c/\c<=247:=by omega
  right;right;right
  have a:=uvA.bOu raw p n
  by_cases I:q.natDegree<=A.e.natDegree
  ·left;exact a (ML.bGz η raw.en (by omega) (by omega) (by omega) (by omega))
  set s:=q.natDegree-A.e.natDegree
  have f:1<=s/\s<=255/\q.natDegree=A.e.natDegree + s/\A.U.natDegree=128 * A.e.natDegree + 128 * s:=by
    omega
  by_cases M:s=8
  · obtain⟨u,v⟩ := aZu raw n s c f.2.2.1 (by omega) (by omega)
    have b:(8 * c + 15 * 0 + 1023 + 1) * 49 < (8 + 1) * (15 + 1) * (1023 + 1):=by clear*-r;omega
    have d:=aJG u v 8 15 1023 49 ((132095 + 15 * A.U.natDegree)/49) 4 1 rfl (by omega) ⟨0,by decide⟩
      (by decide) (by decide) (by rw[raw.len];decide) (by clear*-f;omega) b
    have j:=ujy.aju d p
    left;clear*-j t;omega
  by_cases l: ¬ 16∣s
  · left
    by_cases E:s < 32
    · by_cases J:s=4
      ·exact a (ML.cRZ η raw.en (by omega) (by omega))
      exact a (ML.bGz η raw.en (by omega) (by omega) (by omega) (by omega))
    exact a (ML.bYX η raw.en f.2.2.1 (by omega) l)
  push Not at l
  obtain⟨k0,hk0⟩ := l
  by_cases k:Odd k0
  · obtain⟨u,v⟩ := aZu raw n s c f.2.2.1 (by omega) (by omega)
    have b:(8 * c + 7 * 0 + 2047 + 1) * 36 < (8 + 1) * (7 + 1) * (2047 + 1):=by clear*-r;omega
    have d:=aJG u v 8 7 2047 36 ((133119 + 7 * A.U.natDegree)/36) 3 k0 rfl (by omega) k
      (by decide) (by decide) (by rw[raw.len];decide) (by clear*-f;omega) b
    have j:=ujy.aju d p
    left;clear*-j o;omega
  by_cases H:k0 % 4=2
  · obtain⟨u,v⟩ := aZu raw n s c f.2.2.1 (by omega) (by omega)
    have b:(8 * c + 3 * 0 + 4095 + 1) * 24 < (8 + 1) * (3 + 1) * (4095 + 1):=by clear*-r;omega
    have d:=aJG u v 8 3 4095 24 ((135167 + 3 * A.U.natDegree)/24) 2 (k0/2) rfl (by omega) ⟨k0/4,by omega⟩
      (by decide) (by decide) (by rw[raw.len];decide) (by clear*-f;omega) b
    have j:=ujy.aju d p
    left;clear*-j o;omega
  have g:s=64\/s=128\/s=192:=by
    have:k0 % 2=0:=by by_contra h;exact k ⟨k0/2,by omega⟩
    omega
  rcases g with G | B | C
  · obtain⟨u,v⟩ := aZu raw n s c f.2.2.1 (by omega) (by omega)
    have b:(3 * c + 1 * 0 + 8191 + 1) * 7 < (3 + 1) * (1 + 1) * (8191 + 1):=by clear*-r;omega
    have d:=aJG u v 3 1 8191 7 ((57343 + 1 * A.U.natDegree)/7) 1 1 rfl (by omega) ⟨0,by decide⟩
      (by decide) (by decide) (by rw[raw.len];decide) (by clear*-f;omega) b
    have j:=ujy.aju d p
    right;left;exact⟨by omega,by clear*-j;omega⟩
  · have x:A.U.natDegree=128 * A.e.natDegree + 16384:=by omega
    rcases eow η A q raw R p n y o t c m (by omega) (by omega) x with h|h|h|h
    ·exact Or.inl h
    ·right;right;right;left;exact⟨x,h⟩
    ·right;right;right;right;left;exact⟨x,h⟩
    ·right;right;right;right;right;exact⟨x,h⟩
  · obtain⟨u,v⟩ := aZu raw n s c f.2.2.1 (by omega) (by omega)
    have b:(3 * c + 1 * 0 + 8191 + 1) * 7 < (3 + 1) * (1 + 1) * (8191 + 1):=by clear*-r;omega
    have d:=aJG u v 3 1 8191 7 ((57343 + 1 * A.U.natDegree)/7) 1 3 rfl (by omega) ⟨1,by decide⟩
      (by decide) (by decide) (by rw[raw.len];decide) (by clear*-f;omega) b
    have j:=ujy.aju d p
    right;right;left;exact⟨by omega,by clear*-j;omega⟩
lemma Frame.cTR {S:Source K} {p:K[X]}
    (f:Frame S 128 16384 (linear emb Kl) (linear emb Cz) p):
    ∃ M:ℕ,Witness S M /\
      (S.U.natDegree<=21119\/31744<=S.U.natDegree\/128 * S.e.natDegree + 32768<=S.U.natDegree \/
    64 * M<=262144 + 17 * S.U.natDegree \/
    (S.U.natDegree=128 * S.e.natDegree + 8192/\7 * M<=57343 + S.U.natDegree) \/
    (S.U.natDegree=128 * S.e.natDegree + 24576/\7 * M<=57343 + S.U.natDegree) \/
    (S.U.natDegree=128 * S.e.natDegree + 16384/\M + 15360<=S.U.natDegree) \/
    (S.U.natDegree=128 * S.e.natDegree + 16384/\24 * M + 2049<=11 * S.U.natDegree) \/
    (S.U.natDegree=128 * S.e.natDegree + 16384/\7 * M<=49151 + S.U.natDegree)):=by
  let η:=(jK).comp emb
  let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
  have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
  have d:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
  have r:IsCoprime A.U (A.e^A.ℓ):=by
    change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
    rw[<- Polynomial.map_pow];exact f.redU.map (mapRingHom jK)
  let k:=p.map jK
  have j:Frame A 128 16384 (linear η Kl) (linear η Cz) k:=by
    refine⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
      (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,d,r,add_linear _ _,add_linear _ _,
      ?_, ?_, ?_, ?_⟩
    ·change S.J.map jK=_;rw[f.ej,Polynomial.map_add,Polynomial.map_mul,aQM]
    ·change S.U.map jK=_;rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,aQM]
    ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree + 16384;rw[natDegree_map,natDegree_map,f.jd]
    · change (S.U.map jK).natDegree=max (128 * (S.e.map jK).natDegree + 128/2) (128 * k.natDegree)
      rw[natDegree_map,natDegree_map,natDegree_map,f.top]
  let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
  have y:ujy.agz A R:=by
    intro x n
    obtain⟨u,v⟩ := Finset.mem_filter.mp n
    have m:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
    refine⟨v,m, ?_⟩
    intro ne;obtain⟨b,c,eq⟩ := d
    have t:=congrArg (Polynomial.eval x) eq
    simp[eval_add,eval_mul,v,ne] at t
  have w:A.U.natDegree=S.U.natDegree:=natDegree_map jK
  have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
  have s:(linear η Kl).natDegree=16384:=Kt η Kl 14 (by decide) (by decide +kernel)
  have l:(linear η Cz).natDegree=64:=Kt η Cz 6 unQ.1 unQ.2
  have g:IsCoprime k A.e:=by
    obtain⟨u,v,eq⟩ := d
    refine⟨u,v + u * linear η Kl, ?_⟩
    rw[j.ej] at eq;linear_combination eq
  refine⟨R.card, ?_, ?_⟩
  · let Q:= ∏ a∈R,(Polynomial.X-C a)
    have q:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
    have z:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
    refine⟨1,by decide,Q,q,by omega, ?_⟩
    intro x n m
    have o:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr m),n⟩
    apply(rootMultiplicity_pos q).mpr
    exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ o)
  · have h:=iqe η A k j R y s l g
    rw[w,ne] at h;exact h
private lemma iqd (η:BF64 →+* L) (A:Source L) (m:L[X])
    (raw:Frame A 128 16384 (linear η Kl) (linear η Cz) m)
    (R:Finset L) (p:ujy.agz A R)
    (o:(linear η Kl).natDegree=16384) (z:(linear η Cz).natDegree=64)
    (w:IsCoprime m A.e):
    A.U.natDegree<=21119\/31744<=A.U.natDegree\/128 * A.e.natDegree + 8192<=A.U.natDegree \/
    64 * R.card<=262144 + 17 * A.U.natDegree:=by
  have top:=raw.top
  by_cases l:A.U.natDegree<=21119\/31744<=A.U.natDegree\/128 * A.e.natDegree + 8192<=A.U.natDegree
  · rcases l with h | h | h
    ·exact Or.inl h
    ·exact Or.inr (Or.inl h)
    ·exact Or.inr (Or.inr (Or.inl h))
  push Not at l
  have k:16384 < A.U.natDegree:=by omega
  have t:A.U.natDegree < 32768:=by omega
  have x:A.U.natDegree < 128 * A.e.natDegree + 8192:=by omega
  set c:=A.U.natDegree/128 with r
  have q:128<=c/\c<=247:=by omega
  right;right;right
  have a:=uvA.bOu raw p o
  by_cases C:m.natDegree<=A.e.natDegree
  ·exact a (ML.bGz η raw.en (by omega) (by omega) (by omega) (by omega))
  set s:=m.natDegree-A.e.natDegree
  have j:1<=s/\s<=63/\m.natDegree=A.e.natDegree + s/\A.U.natDegree=128 * A.e.natDegree + 128 * s:=by
    omega
  by_cases E:s=8
  · obtain⟨u,v⟩ := aZu raw o s c j.2.2.1 (by omega) (by omega)
    have b:(8 * c + 15 * 0 + 1023 + 1) * 49 < (8 + 1) * (15 + 1) * (1023 + 1):=by clear*-q;omega
    have d:=aJG u v 8 15 1023 49 ((132095 + 15 * A.U.natDegree)/49) 4 1 rfl (by omega) ⟨0,by decide⟩
      (by decide) (by decide) (by rw[raw.len];decide) (by clear*-j;omega) b
    have n:=ujy.aju d p
    clear*-n t;omega
  by_cases g: ¬ 16∣s
  · by_cases y:s < 32
    · by_cases D:s=4
      ·exact a (ML.cRZ η raw.en (by omega) (by omega))
      exact a (ML.bGz η raw.en (by omega) (by omega) (by omega) (by omega))
    exact a (ML.bYX η raw.en j.2.2.1 (by omega) g)
  push Not at g
  obtain⟨k0,hk0⟩ := g
  by_cases f:Odd k0
  · obtain⟨u,v⟩ := aZu raw o s c j.2.2.1 (by omega) (by omega)
    have b:(8 * c + 7 * 0 + 2047 + 1) * 36 < (8 + 1) * (7 + 1) * (2047 + 1):=by clear*-q;omega
    have d:=aJG u v 8 7 2047 36 ((133119 + 7 * A.U.natDegree)/36) 3 k0 rfl (by omega) f
      (by decide) (by decide) (by rw[raw.len];decide) (by clear*-j;omega) b
    have n:=ujy.aju d p
    clear*-n k;omega
  by_cases B:k0 % 4=2
  · obtain⟨u,v⟩ := aZu raw o s c j.2.2.1 (by omega) (by omega)
    have b:(8 * c + 3 * 0 + 4095 + 1) * 24 < (8 + 1) * (3 + 1) * (4095 + 1):=by clear*-q;omega
    have d:=aJG u v 8 3 4095 24 ((135167 + 3 * A.U.natDegree)/24) 2 (k0/2) rfl (by omega) ⟨k0/4,by omega⟩
      (by decide) (by decide) (by rw[raw.len];decide) (by clear*-j;omega) b
    have n:=ujy.aju d p
    clear*-n k;omega
  have:k0 % 2=0:=by by_contra h;exact f ⟨k0/2,by omega⟩
  omega
lemma Frame.cdQ {S:Source K} {p:K[X]}
    (f:Frame S 128 16384 (linear emb Kl) (linear emb Cz) p):
    ∃ M:ℕ,Witness S M /\
      (S.U.natDegree<=21119\/31744<=S.U.natDegree\/128 * S.e.natDegree + 8192<=S.U.natDegree \/
    64 * M<=262144 + 17 * S.U.natDegree):=by
  let η:=(jK).comp emb
  let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
  have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
  have d:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
  have r:IsCoprime A.U (A.e^A.ℓ):=by
    change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
    rw[<- Polynomial.map_pow];exact f.redU.map (mapRingHom jK)
  let k:=p.map jK
  have j:Frame A 128 16384 (linear η Kl) (linear η Cz) k:=by
    refine⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
      (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,d,r,add_linear _ _,add_linear _ _,
      ?_, ?_, ?_, ?_⟩
    ·change S.J.map jK=_;rw[f.ej,Polynomial.map_add,Polynomial.map_mul,aQM]
    ·change S.U.map jK=_;rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,aQM]
    ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree + 16384;rw[natDegree_map,natDegree_map,f.jd]
    · change (S.U.map jK).natDegree=max (128 * (S.e.map jK).natDegree + 128/2) (128 * k.natDegree)
      rw[natDegree_map,natDegree_map,natDegree_map,f.top]
  let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
  have y:ujy.agz A R:=by
    intro x n
    obtain⟨u,v⟩ := Finset.mem_filter.mp n
    have m:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
    refine⟨v,m, ?_⟩
    intro ne;obtain⟨b,c,eq⟩ := d
    have t:=congrArg (Polynomial.eval x) eq
    simp[eval_add,eval_mul,v,ne] at t
  have w:A.U.natDegree=S.U.natDegree:=natDegree_map jK
  have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
  have s:(linear η Kl).natDegree=16384:=Kt η Kl 14 (by decide) (by decide +kernel)
  have l:(linear η Cz).natDegree=64:=Kt η Cz 6 unQ.1 unQ.2
  have g:IsCoprime k A.e:=by
    obtain⟨u,v,eq⟩ := d
    refine⟨u,v + u * linear η Kl, ?_⟩
    rw[j.ej] at eq;linear_combination eq
  refine⟨R.card, ?_, ?_⟩
  · let Q:= ∏ a∈R,(Polynomial.X-C a)
    have q:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
    have z:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
    refine⟨1,by decide,Q,q,by omega, ?_⟩
    intro x n m
    have o:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr m),n⟩
    apply(rootMultiplicity_pos q).mpr
    exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ o)
  · have h:=iqd η A k j R y s l g
    rw[w,ne] at h;exact h
end
lemma Frame.iIR {S:Source K} {p:K[X]}
    (f:Frame S 256 8192 (linear emb FY) (linear emb Ih) p):
    ∃ M:ℕ,Witness S M /\
    (256 * S.e.natDegree + 16384<=S.U.natDegree \/
      1408 * M<=2097152 + 395 * S.U.natDegree \/
      ((S.U.natDegree=256 * S.e.natDegree + 4096\/S.U.natDegree=256 * S.e.natDegree + 8192) /\
        12288<=S.U.natDegree/\1792 * M<=6291456 + 277 * S.U.natDegree) \/
      (16128 < S.U.natDegree/\S.U.natDegree=256 * S.e.natDegree + 8192)):=by
  let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
  have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
  have n:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
  have P:IsCoprime A.U (A.e^A.ℓ):=by
    change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
    rw[<- Polynomial.map_pow]
    exact f.redU.map (mapRingHom jK)
  have d:Frame A 256 8192 (linear ((jK).comp emb) FY) (linear ((jK).comp emb) Ih) (p.map jK):=by
    refine⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
      (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,n,P,add_linear _ _,add_linear _ _,
      ?_, ?_, ?_, ?_⟩
    ·change S.J.map jK=_;rw[f.ej,Polynomial.map_add,Polynomial.map_mul,aQM]
    ·change S.U.map jK=_;rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,aQM]
    ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree + 8192;rw[natDegree_map,natDegree_map,f.jd]
    · change (S.U.map jK).natDegree=max (256 * (S.e.map jK).natDegree + 256/2) (256 * (p.map jK).natDegree)
      rw[natDegree_map,natDegree_map,natDegree_map,f.top]
  let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
  have j:ujy.agz A R:=by
    intro x z
    obtain⟨u,v⟩ := Finset.mem_filter.mp z
    have I:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
    refine⟨v,I, ?_⟩
    intro ne
    obtain⟨b,c,eq⟩ := n
    have T:=congrArg (Polynomial.eval x) eq
    simp[eval_add,eval_mul,v,ne] at T
  have F:A.U.natDegree=S.U.natDegree:=natDegree_map jK
  have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
  have np:(p.map jK).natDegree=p.natDegree:=natDegree_map jK
  have top:=f.top
  have k:(linear ((jK).comp emb) FY).natDegree=8192:=Kt _ FY 13 unA.1 unA.2
  have l:IsCoprime (p.map jK) A.e:=by
    obtain⟨u,v,eq⟩ := n
    refine⟨u,v + u * linear ((jK).comp emb) FY, ?_⟩
    rw[d.ej] at eq;linear_combination eq
  refine⟨R.card, ?_, ?_⟩
  · let Q:= ∏ a∈R,(Polynomial.X-C a)
    have m:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
    have o:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
    refine⟨1,by decide,Q,m,by omega, ?_⟩
    intro x z I
    have N:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr I),z⟩
    apply(rootMultiplicity_pos m).mpr
    exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ N)
  · by_cases h:256 * S.e.natDegree + 16384<=S.U.natDegree
    ·left;exact h
    have H:(p.map jK).natDegree < A.e.natDegree + 64:=by omega
    have g: ∀ Q:L[X],Q≠0->Q.natDegree<=64 ->
        (∀ x:L,(A.e * linear ((jK).comp emb) FY + p.map jK).eval x=0 ->
          (A.e^256 * linear ((jK).comp emb) Ih + (p.map jK)^256).eval x=0->Q.eval x=0) ->
        R.card<=64:=by
      intro Q m o t
      have y:R⊆Q.roots.toFinset:=by
        intro x z
        have⟨hJ,hU,_⟩ := j x z
        have E:(A.e * linear ((jK).comp emb) FY + p.map jK).eval x=0:=by
          rw[mul_comm, <- d.ej];exact hJ
        have G:(A.e^256 * linear ((jK).comp emb) Ih + (p.map jK)^256).eval x=0:=by
          have V:A.ℓ=256:=d.len
          rw[mul_comm, <- V, <- d.eu];exact hU
        exact Multiset.mem_toFinset.mpr ((mem_roots m).mpr (t x E G))
      exact((Finset.card_le_card y).trans (Multiset.toFinset_card_le _)).trans ((Polynomial.card_roots' Q).trans o)
    by_cases O:(p.map jK).natDegree=A.e.natDegree + 8
    · by_cases w:0 < A.e.natDegree
      · have r:=uvA.ccj d j k (ML.iIM ((jK).comp emb) d.en w O)
        right;left;omega
      · have r:=uvA.ccj d j k (ML.iqE (p:=p.map jK) ((jK).comp emb) d.en (by omega) (by omega))
        right;left;omega
    by_cases q:(p.map jK).natDegree=A.e.natDegree + 16
    · by_cases w:0 < A.e.natDegree
      · rcases ML.iIX ((jK).comp emb) d.en l w q with a | ⟨D,a⟩
        · have r:=uvA.ccj d j k a
          right;left;omega
        · have r:=uvA.dx9 d j k a
          right;right;left;exact⟨.inl (by omega),by omega,by omega⟩
      · rcases ML.iqU (p:=p.map jK) ((jK).comp emb) d.en (by omega) (by omega) with a | ⟨Q,m,o,t⟩
        · have r:=uvA.ccj d j k a
          right;left;omega
        · have W:=g Q m o t
          right;left;omega
    by_cases s:(p.map jK).natDegree=A.e.natDegree + 32
    · by_cases w:0 < A.e.natDegree
      · by_cases B:S.U.natDegree<=16128
        · rcases ML.iIY ((jK).comp emb) d.en l w (by omega) s with a | ⟨D,a⟩
          · have r:=uvA.ccj d j k a
            right;left;omega
          · have r:=uvA.dx9 d j k a
            right;right;left;exact⟨.inr (by omega),by omega,by omega⟩
        ·right;right;right;exact⟨by omega,by omega⟩
      · rcases ML.iqV (p:=p.map jK) ((jK).comp emb) d.en (by omega) (by omega) with a | ⟨Q,m,o,t⟩
        · have r:=uvA.ccj d j k a
          right;left;omega
        · have W:=g Q m o t
          right;left;omega
    have r:=uvA.ccj d j k (ML.iCm ((jK).comp emb) d.en H O q s)
    right;left;omega
lemma Frame.fRv {S:Source K} {p:K[X]}
    (f:Frame S 128 16384 (linear emb Kl) (linear emb Cz) p):
    ∃ M:ℕ,Witness S M /\
    (128 * S.e.natDegree + 4096<=S.U.natDegree \/
      704 * M<=2097152 + 203 * S.U.natDegree \/
      (S.U.natDegree=128 * S.e.natDegree + 1024/\(32768 < S.U.natDegree\/896 * M<=6291456 + 149 * S.U.natDegree)) \/
      S.U.natDegree=128 * S.e.natDegree + 2048 \/
      (S.e.natDegree=0/\(S.U.natDegree=512\/S.U.natDegree=1024))):=by
  let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
  have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
  have g:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
  have D:IsCoprime A.U (A.e^A.ℓ):=by
    change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
    rw[<- Polynomial.map_pow]
    exact f.redU.map (mapRingHom jK)
  have d:Frame A 128 16384 (linear ((jK).comp emb) Kl) (linear ((jK).comp emb) Cz) (p.map jK):=by
    refine⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
      (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,g,D,add_linear _ _,add_linear _ _,
      ?_, ?_, ?_, ?_⟩
    ·change S.J.map jK=_;rw[f.ej,Polynomial.map_add,Polynomial.map_mul,aQM]
    ·change S.U.map jK=_;rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,aQM]
    ·change (S.J.map jK).natDegree=(S.e.map jK).natDegree + 16384;rw[natDegree_map,natDegree_map,f.jd]
    · change (S.U.map jK).natDegree=max (128 * (S.e.map jK).natDegree + 128/2) (128 * (p.map jK).natDegree)
      rw[natDegree_map,natDegree_map,natDegree_map,f.top]
  let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
  have l:ujy.agz A R:=by
    intro x s
    obtain⟨u,v⟩ := Finset.mem_filter.mp s
    have q:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
    refine⟨v,q, ?_⟩
    intro ne
    obtain⟨b,c,eq⟩ := g
    have E:=congrArg (Polynomial.eval x) eq
    simp[eval_add,eval_mul,v,ne] at E
  have G:A.U.natDegree=S.U.natDegree:=natDegree_map jK
  have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
  have H:(p.map jK).natDegree=p.natDegree:=natDegree_map jK
  have top:=f.top
  have k:(linear ((jK).comp emb) Kl).natDegree=16384:=Kt _ Kl 14 uhw.1 uhw.2
  have j:IsCoprime (p.map jK) A.e:=by
    obtain⟨u,v,eq⟩ := g
    refine⟨u,v + u * linear ((jK).comp emb) Kl, ?_⟩
    rw[d.ej] at eq;linear_combination eq
  refine⟨R.card, ?_, ?_⟩
  · let Q:= ∏ a∈R,(Polynomial.X-C a)
    have B:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
    have I:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
    refine⟨1,by decide,Q,B,by omega, ?_⟩
    intro x s q
    have t:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr q),s⟩
    apply(rootMultiplicity_pos B).mpr
    exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ t)
  · by_cases h:128 * S.e.natDegree + 4096<=S.U.natDegree
    ·left;exact h
    have o:(p.map jK).natDegree < A.e.natDegree + 32:=by omega
    by_cases w:(p.map jK).natDegree=A.e.natDegree + 4
    · by_cases n:0 < A.e.natDegree
      · have r:=uvA.bYt d l k (ML.im0 ((jK).comp emb) d.en n w)
        right;left;omega
      ·right;right;right;right;exact⟨by omega, .inl (by omega)⟩
    by_cases y:(p.map jK).natDegree=A.e.natDegree + 8
    · by_cases n:0 < A.e.natDegree
      · rcases ML.im3 ((jK).comp emb) d.en j n y with a | a
        · have r:=uvA.bYt d l k a
          right;left;omega
        · by_cases z:S.U.natDegree<=32768
          · have r:=uvA.fPh d l k (by omega) a
            right;right;left;exact⟨by omega, .inr (by omega)⟩
          ·right;right;left;exact⟨by omega, .inl (by omega)⟩
      ·right;right;right;right;exact⟨by omega, .inr (by omega)⟩
    by_cases m:(p.map jK).natDegree=A.e.natDegree + 16
    ·right;right;right;left;omega
    have r:=uvA.bYt d l k (ML.ii4 ((jK).comp emb) d.en o w y m)
    right;left;omega
