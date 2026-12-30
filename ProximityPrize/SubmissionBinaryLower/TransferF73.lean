import ProximityPrize.SubmissionBinaryLower.ZGlobal60
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OE" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
private theorem LC {p:F[X]} {n:ℕ} (d:p.natDegree=n) (h:0<n):p≠0:=by
  intro z;rw [z,natDegree_zero] at d;omega
noncomputable def B1h (L T a b c d:F[X]):F[X]:=a+b*T+c*L+d*(L*T)
def A1j (L T x:F[X]):Prop:=
  ∃ a b c d:F[X],udn a/\ udn b/\ udn c/\ udn d/\ x=B1h L T a b c d
private theorem L9 {x y:F[X]}
    (EIp:x≠0 ->y≠0 ->x.natDegree≠y.natDegree):
    (x+y=0 ->x=0/\ y=0)/\
    (x+y≠0 ->(x≠0/\ (x+y).natDegree=x.natDegree) \/
       (y≠0/\ (x+y).natDegree=y.natDegree)):=by
  by_cases hx:x=0
  . simp [hx]
  by_cases hy:y=0
  . simp [hy]
  rcases lt_or_gt_of_ne (EIp hx hy) with q|q
  . have t:=(natDegree_add_eq_right_of_natDegree_lt q)
    exact ⟨fun h=>by rw[h,natDegree_zero] at t;omega,fun _=>.inr ⟨hy,t⟩⟩
  . have t:=(natDegree_add_eq_left_of_natDegree_lt q)
    exact ⟨fun h=>by rw[h,natDegree_zero] at t;omega,fun _=>.inl ⟨hx,t⟩⟩
private theorem M9 {a b c d:F[X]}
    (ab:a≠0 ->b≠0 ->a.natDegree≠b.natDegree)
    (ac:a≠0 ->c≠0 ->a.natDegree≠c.natDegree)
    (ad:a≠0 ->d≠0 ->a.natDegree≠d.natDegree)
    (bc:b≠0 ->c≠0 ->b.natDegree≠c.natDegree)
    (bd:b≠0 ->d≠0 ->b.natDegree≠d.natDegree)
    (cd:c≠0 ->d≠0 ->c.natDegree≠d.natDegree):
    (a+b+c+d=0 ->a=0/\ b=0/\ c=0/\ d=0)/\
    (a+b+c+d≠0 ->
      (a≠0/\ (a+b+c+d).natDegree=a.natDegree) \/(b≠0/\ (a+b+c+d).natDegree=b.natDegree) \/
      (c≠0/\ (a+b+c+d).natDegree=c.natDegree) \/(d≠0/\ (a+b+c+d).natDegree=d.natDegree)):=by
  have x:=L9 ab
  have y:=L9 cd
  have e:a+b≠0 ->c+d≠0 ->(a+b).natDegree≠(c+d).natDegree:=by
    intro u v
    rcases x.2 u with ⟨w,eq⟩|⟨w,eq⟩<;>rcases y.2 v with ⟨z,ez⟩|⟨z,ez⟩<;>
      rw[eq,ez]
    . exact ac w z
    . exact ad w z
    . exact bc w z
    . exact bd w z
  have z:=L9 e
  rw [add_assoc (a+b) c d]
  constructor
  . intro t
    have u:=x.1 (z.1 t).1
    exact ⟨u.1,u.2,y.1 (z.1 t).2⟩
  intro t
  rcases z.2 t with ⟨w,eq⟩|⟨w,eq⟩
  . rw[eq]
    rcases x.2 w with u|u
    . exact Or.inl u
    . exact Or.inr (Or.inl u)
  rw[eq]
  exact Or.inr (Or.inr (y.2 w))
theorem A1j.mod64 {L T Zv:F[X]} (a:A1j L T Zv)
    (dl:L.natDegree=128) (dt:T.natDegree=64) (zn:Zv≠0):Zv.natDegree%64=0:=by
  obtain ⟨p,q,r,s,⟨p₀,hp⟩,⟨q₀,hq⟩,⟨AE9,hr⟩,⟨s₀,hs⟩,hz⟩:=a
  have a0:p.natDegree=256*p₀.natDegree:=by rw[hp,natDegree_pow]
  have a1:q*T≠0->(q*T).natDegree=256*q₀.natDegree+64:=by
    intro h;rw[natDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),hq,natDegree_pow,dt]
  have a2:r*L≠0->(r*L).natDegree=256*AE9.natDegree+128:=by
    intro h;rw[natDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),hr,natDegree_pow,dl]
  have a3:s*(L*T)≠0->(s*(L*T)).natDegree=256*s₀.natDegree+192:=by
    intro h;rw[natDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),hs,natDegree_pow,
      natDegree_mul (LC dl (by decide)) (LC dt (by decide)),dl,dt]
  rw[hz] at zn ⊢
  unfold B1h at zn ⊢
  have k:=M9 (a:=p) (b:=q*T) (c:=r*L) (d:=s*(L*T))
    (fun _ y=>by have:=a1 y;omega) (fun _ y=>by have:=a2 y;omega) (fun _ y=>by have:=a3 y;omega)
    (fun x y=>by have:=a1 x;have:=a2 y;omega) (fun x y=>by have:=a1 x;have:=a3 y;omega)
    (fun x y=>by have:=a2 x;have:=a3 y;omega)
  rcases k.2 zn with ⟨_,h⟩|⟨x,h⟩|⟨x,h⟩|⟨x,h⟩
  . omega
  . have:=a1 x;omega
  . have:=a2 x;omega
  . have:=a3 x;omega
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
private theorem Mr:udn (0:F[X]):=⟨0,by simp⟩
private theorem K9 (a:F[X]):udn (a^256):=⟨a,rfl⟩
private theorem K7 {a b:F[X]} (u:udn a) (v:udn b):udn (a+b):=u2Q u v
private theorem K8 {a b:F[X]} (u:udn a) (v:udn b):udn (a*b):=Avy u v
variable {L T N j k m n x y t:F[X]}
theorem A1j.add (u:A1j L T x) (v:A1j L T y):A1j L T (x+y):=by
  obtain ⟨a,b,c,d,pa,pb,pc,pd,rfl⟩:=u
  obtain ⟨A,B,C,D,pA,pB,pC,pD,rfl⟩:=v
  exact ⟨_,_,_,_,K7 pa pA,K7 pb pB,K7 pc pC,K7 pd pD,by unfold B1h;ring⟩
theorem A1j.scale (u:A1j L T x) (v:udn t):A1j L T (x*t):=by
  obtain ⟨a,b,c,d,pa,pb,pc,pd,rfl⟩:=u
  exact ⟨_,_,_,_,K8 pa v,K8 pb v,K8 pc v,K8 pd v,by unfold B1h;ring⟩
theorem A1j.constant (L T:F[X]) (u:udn x):A1j L T x:=
  ⟨_,_,_,_,u,Mr,Mr,Mr,by simp [B1h]⟩
private theorem Rd {a b c d:F[X]} (dl:L.natDegree=128) (dt:T.natDegree=64)
    (pa:udn a) (pb:udn b) (pc:udn c) (pd:udn d) (eq:B1h L T a b c d=0):
    a=0/\ b=0/\ c=0/\ d=0:=by
  obtain ⟨a,rfl⟩:=pa
  obtain ⟨b,rfl⟩:=pb
  obtain ⟨c,rfl⟩:=pc
  obtain ⟨d,rfl⟩:=pd
  have ln:L≠0:=by intro z;rw [z,natDegree_zero] at dl;omega
  have tn:T≠0:=by intro z;rw [z,natDegree_zero] at dt;omega
  let P:Fin 4->F[X]:=![1,T,L,L*T]
  let U:Fin 4->F[X]:=![a,b,c,d]
  have pn (i:Fin 4):P i≠0:=by fin_cases i<;>simp [P,ln,tn]
  have sep:Function.Injective (fun i=>(P i).natDegree%256):=by
    have de (i:Fin 4):(P i).natDegree=64*i.val:=by
      fin_cases i<;>simp [P,natDegree_mul ln tn,dl,dt]
    intro i j hh
    change (P i).natDegree%256=(P j).natDegree%256 at hh
    rw [de,de] at hh
    exact Fin.ext (by omega)
  have z:=umz.SLo U P pn sep (by simpa [P,U,Fin.sum_univ_succ,B1h,add_assoc] using eq)
  have a0:a=0:=z 0
  have b0:b=0:=z 1
  have c0:c=0:=z 2
  have d0:d=0:=z 3
  simp [a0,b0,c0,d0]
theorem BfT (a b c d:F[X]) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (pj:udn j) (pk:udn k) (ll:L^2=T+j*L+k):
    let q:=a^256+b^256*L+c^256*L^2+d^256*L^3
    A1j L T q/\ (q=0 ->a=0/\ b=0/\ c=0/\ d=0):=by
  intro q
  have pa:=K7 (K9 a) (K8 (K7 (K9 c) (K8 (K9 d) pj)) pk)
  have pb:=K7 (K9 c) (K8 (K9 d) pj)
  have pc:=K7 (K7 (K9 b) (K8 pb pj)) (K8 (K9 d) pk)
  have eq:q=B1h L T (a^256+(c^256+d^256*j)*k) (c^256+d^256*j)
      (b^256+(c^256+d^256*j)*j+d^256*k) (d^256):=by
    unfold q B1h
    linear_combination (c^256+d^256*(L+j))*ll
  refine ⟨⟨_,_,_,_,pa,pb,pc,K9 d,eq⟩,?_⟩
  intro q0
  obtain ⟨ha,hc,hb,hd⟩:=Rd dl dt pa pb pc (K9 d) (eq.symm.trans q0)
  rw [hc] at ha hb
  simp only [hd,zero_mul,add_zero] at ha hb
  simp only [hd,zero_mul,add_zero] at hc
  exact ⟨eq_zero_of_pow_eq_zero ha,eq_zero_of_pow_eq_zero hb,eq_zero_of_pow_eq_zero hc,eq_zero_of_pow_eq_zero hd⟩
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
private theorem Mo {x y:F[X]} (h:x≠0->y≠0->x.natDegree≠y.natDegree):
    x.natDegree<=(x+y).natDegree/\ y.natDegree<=(x+y).natDegree:=by
  by_cases hx:x=0
  . simp [hx]
  by_cases hy:y=0
  . simp [hy]
  rcases lt_or_gt_of_ne (h hx hy) with hp|hp
  . rw [natDegree_add_eq_right_of_natDegree_lt hp];omega
  rw [natDegree_add_eq_left_of_natDegree_lt hp];omega
private theorem P5 {a b c d:F[X]}
    (ab:a≠0 ->b≠0 ->a.natDegree≠b.natDegree)
    (ac:a≠0 ->c≠0 ->a.natDegree≠c.natDegree)
    (ad:a≠0 ->d≠0 ->a.natDegree≠d.natDegree)
    (bc:b≠0 ->c≠0 ->b.natDegree≠c.natDegree)
    (bd:b≠0 ->d≠0 ->b.natDegree≠d.natDegree)
    (cd:c≠0 ->d≠0 ->c.natDegree≠d.natDegree):
    a.natDegree<=(a+b+c+d).natDegree/\ b.natDegree<=(a+b+c+d).natDegree/\
    c.natDegree<=(a+b+c+d).natDegree/\ d.natDegree<=(a+b+c+d).natDegree:=by
  have x:=L9 ab
  have y:=L9 cd
  have e:a+b≠0 ->c+d≠0 ->(a+b).natDegree≠(c+d).natDegree:=by
    intro u v
    rcases x.2 u with ⟨w,eq⟩|⟨w,eq⟩<;>rcases y.2 v with ⟨z,ez⟩|⟨z,ez⟩<;>
      rw[eq,ez]
    . exact ac w z
    . exact ad w z
    . exact bc w z
    . exact bd w z
  rw [add_assoc (a+b) c d]
  have u:=Mo ab
  have v:=Mo cd
  have w:=Mo e
  omega
theorem LGx {p q r s L T:F[X]} (pa:udn p) (pb:udn q) (pc:udn r) (pd:udn s)
    (dl:L.natDegree=128) (dt:T.natDegree=64):
    let M:=B1h L T p q r s
    p.natDegree<=M.natDegree/\ (q≠0 ->q.natDegree+64<=M.natDegree)/\
    (r≠0 ->r.natDegree+128<=M.natDegree)/\ (s≠0 ->s.natDegree+192<=M.natDegree):=by
  obtain ⟨p₀,hp⟩:=pa
  obtain ⟨q₀,hq⟩:=pb
  obtain ⟨AE9,hr⟩:=pc
  obtain ⟨s₀,hs⟩:=pd
  have a0:p.natDegree=256*p₀.natDegree:=by rw[hp,natDegree_pow]
  have a1:q*T≠0->(q*T).natDegree=256*q₀.natDegree+64:=by
    intro h;rw[natDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),hq,natDegree_pow,dt]
  have a2:r*L≠0->(r*L).natDegree=256*AE9.natDegree+128:=by
    intro h;rw[natDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),hr,natDegree_pow,dl]
  have a3:s*(L*T)≠0->(s*(L*T)).natDegree=256*s₀.natDegree+192:=by
    intro h;rw[natDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),hs,natDegree_pow,
      natDegree_mul (LC dl (by decide)) (LC dt (by decide)),dl,dt]
  have k:=P5 (a:=p) (b:=q*T) (c:=r*L) (d:=s*(L*T))
    (fun _ y=>by have:=a1 y;omega) (fun _ y=>by have:=a2 y;omega) (fun _ y=>by have:=a3 y;omega)
    (fun x y=>by have:=a1 x;have:=a2 y;omega) (fun x y=>by have:=a1 x;have:=a3 y;omega)
    (fun x y=>by have:=a2 x;have:=a3 y;omega)
  have nl:=LC dl (by decide)
  have nt:=LC dt (by decide)
  refine ⟨k.1,fun h=>?_,fun h=>?_,fun h=>?_⟩
  . have p:=k.2.1;rw[natDegree_mul h nt,dt] at p;exact p
  . have p:=k.2.2.1;rw[natDegree_mul h nl,dl] at p;exact p
  . have p:=k.2.2.2;rw[natDegree_mul h (mul_ne_zero nl nt),natDegree_mul nl nt,dt,dl] at p
    exact p
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
structure B9A (L T N j k m n:F[X]):Prop where
 dl:L.natDegree=128
 dt:T.natDegree=64
 dn:N.natDegree<=32
 dj:j.natDegree=0
 dm:m.natDegree=0
 dq:n.natDegree=0
 pj:udn j
 pk:udn k
 pm:udn m
 pn:udn n
 ll:L^2=T+j*L+k
 tt:T^2=N+m*T+n*L
structure Ac9 (a:F[X]):Prop where
 p:udn a
 d:a.natDegree=0
variable {L T N j k m n a b d g M x y z t:F[X]}
private theorem K5 {u v:F[X]} {r:ℕ} (du:u.natDegree<=r) (dv:v.natDegree<=r):
    (u+v).natDegree<=r:=(natDegree_add_le _ _).trans (max_le du dv)
private theorem Lg {u v:F[X]} {r:ℕ} (du:u.natDegree<=r) (dv:v.natDegree<=r):
    (u-v).natDegree<=r:=(natDegree_sub_le _ _).trans (max_le du dv)
private theorem K2 {u v:F[X]} {r s:ℕ} (du:u.natDegree<=r) (dv:v.natDegree<=s):
    (u*v).natDegree<=r+s:=natDegree_mul_le.trans (Nat.add_le_add du dv)
def DEX (M p:F[X]):=p≠0 ->p.natDegree+64<=M.natDegree
private theorem N1 {u v:F[X]} (du:DEX M u) (dv:DEX M v):
    DEX M (u+v):=by
  by_cases p:u=0
  . simpa [p] using dv
  by_cases q:v=0
  . simpa [q] using du
  intro _
  have:=du p
  have:=dv q
  have:=natDegree_add_le u v
  omega
private theorem MT {u v:F[X]} {r:ℕ} (du:u≠0→u.natDegree+r<=M.natDegree)
    (dv:v.natDegree<=r-64) (hr:64<=r):DEX M (u*v):=by
  intro p
  have:=du (left_ne_zero_of_mul p)
  have:(u*v).natDegree<=u.natDegree+v.natDegree:=natDegree_mul_le
  omega
private theorem M5 {u v:F[X]} {r:ℕ} (du:u≠0→u.natDegree+r<=M.natDegree)
    (dv:v.natDegree<=r):(u*v).natDegree<=M.natDegree:=by
  by_cases h:u=0
  . simp [h]
  exact natDegree_mul_le.trans ((Nat.add_le_add le_rfl dv).trans (du h))
private theorem LI (w:B9A L T N j k m n) (A:Ac9 a) (B:Ac9 b)
    (px:udn x) (py:udn y) (pz:udn z) (pt:udn t):
    let ALm:=z*k*a+t*n*k*b
    let AQK:=(z+t*m+t*k)*a+(x+y*m+t*n)*b
    let AeX:=(x+z*j+t*n)*a+(y*n+t*n*j)*b
    let Ctu:=(y+t*j)*a+(z+t*m)*b
    let ARP:=B1h L T x y z t
    let BNg:=B1h L T ALm AQK AeX Ctu
    let p:=t*a+(y+t*L)*b
    udn ALm/\ udn AQK/\ udn AeX/\ udn Ctu/\ DEX ARP p/\ ARP*(a*L+b*T)=BNg+p*N:=by
  intro ALm AQK AeX Ctu ARP BNg p
  have pts:=LGx px py pz pt w.dl w.dt
  refine ⟨(u2Q (Avy (Avy pz w.pk) A.p) (Avy (Avy (Avy pt w.pn) w.pk) B.p)),
    (u2Q (Avy (u2Q (u2Q pz (Avy pt w.pm)) (Avy pt w.pk)) A.p) (Avy (u2Q (u2Q px (Avy py w.pm)) (Avy pt w.pn)) B.p)),
    (u2Q (Avy (u2Q (u2Q px (Avy pz w.pj)) (Avy pt w.pn)) A.p) (Avy (u2Q (Avy py w.pn) (Avy (Avy pt w.pn) w.pj)) B.p)),
    (u2Q (Avy (u2Q py (Avy pt w.pj)) A.p) (Avy (u2Q pz (Avy pt w.pm)) B.p)),?_,?_⟩
  . unfold p
    rw[add_mul,mul_assoc t L]
    exact N1 (MT pts.2.2.2 (by rw[A.d];decide) (by decide))
      (N1 (MT pts.2.1 B.d.le (by decide))
        (MT pts.2.2.2 (K2 w.dl.le B.d.le) (by decide)))
  unfold ARP BNg ALm AQK AeX Ctu p B1h
  linear_combination (a*(z+t*T)+b*t*n)*w.ll+(a*t+b*(y+t*L))*w.tt
theorem GWt (w:B9A L T N j k m n) (A:Ac9 a) (B:Ac9 b)
    (pm:A1j L T M):
    ∃ u p,A1j L T u/\ DEX M p/\ M*(a*L+b*T)=u+p*N:=by
  obtain ⟨x,y,z,t,px,py,pz,pt,rfl⟩:=pm
  obtain ⟨px',K6,pz',pt',q,r⟩:=LI w A B px py pz pt
  exact ⟨_,_,⟨_,_,_,_,px',K6,pz',pt',rfl⟩,q,r⟩
theorem D18 {x y:F[X]} (hx:A1j L T x) (hy:A1j L T y):A1j L T (x-y):=by
  have h:y+y=0:=CharTwo.add_self_eq_zero y
  rw[show x-y=x+y by rw[sub_eq_iff_eq_add,add_assoc,h,add_zero]]
  exact hx.add hy
theorem OtY (w:B9A L T N j k m n) (A:Ac9 a) (B:Ac9 b) (D:Ac9 d) (G:Ac9 g)
    (pm:A1j L T M):
    ∃ u p v q o r,A1j L T u/\ A1j L T v/\ A1j L T o/\ DEX M p/\ DEX M q/\
    A1j L T r/\ r.natDegree<=M.natDegree/\ (M=0 ->r=0)/\ M*(a*L+b*T)=u+p*N/\ M*(d*L+g*T)=v+q*N/\
    u*(d*L+g*T)-q*N*(a*L+b*T)=o+r*N:=by
  by_cases mz:M=0
  . subst M
    have h:A1j L T 0:=A1j.constant L T ⟨0,by simp⟩
    exact ⟨0,0,0,0,0,0,h,h,h,fun p=>False.elim (p rfl),fun p=>False.elim (p rfl),h,le_rfl,fun _=>rfl,by simp⟩
  obtain ⟨x,y,z,t,px,py,pz,pt,rfl⟩:=pm
  obtain ⟨px',K6,pz',pt',pq,eq⟩:=LI w A B px py pz pt
  obtain ⟨x2,y2,z2,t2,q2,e2⟩:=LI w D G px py pz pt
  obtain ⟨x3,y3,z3,t3,q3,e3⟩:=LI w D G px' K6 pz' pt'
  let r:=x*(b*g)+y*(a*d+b*g*m-T*b*g)+z*(L*b*g+a*g+b*d)+t*(a*d*j+a*g*m+b*d*m+b*g*n+L*b*g*m-L*T*b*g-L*a*d-T*a*g-T*b*d)
  refine ⟨_,_,_,_,_,r,⟨_,_,_,_,px',K6,pz',pt',rfl⟩,⟨_,_,_,_,x2,y2,z2,t2,rfl⟩,
    ⟨_,_,_,_,x3,y3,z3,t3,rfl⟩,pq,q2,?_,?_,fun t=>False.elim (mz t),eq,e2,?_⟩
  . have z0:udn (0:F[X]):=⟨0,by simp⟩
    have c0 (v:F[X]) (p:udn v):A1j L T v:=A1j.constant L T p
    have cT (v:F[X]) (p:udn v):A1j L T (T*v):=⟨_,_,_,_,z0,p,z0,z0,by simp [B1h,mul_comm]⟩
    have cL (v:F[X]) (p:udn v):A1j L T (L*v):=⟨_,_,_,_,z0,z0,p,z0,by simp [B1h,mul_comm]⟩
    have cLT (v:F[X]) (p:udn v):A1j L T (L*T*v):=⟨_,_,_,_,z0,z0,z0,p,by simp [B1h,mul_comm]⟩
    have ad:=Avy A.p D.p
    have bg:=Avy B.p G.p
    have ag:=Avy A.p G.p
    have bd:=Avy B.p D.p
    have N8:=Avy bg w.pm
    have co:=u2Q (u2Q (u2Q (Avy ad w.pj) (Avy ag w.pm)) (Avy bd w.pm)) (Avy bg w.pn)
    have hy:=D18 (c0 _ (u2Q ad N8)) (cT _ bg)
    have hz:=(cL _ bg).add (c0 _ (u2Q ag bd))
    have ht:=D18 (D18 (D18 ((c0 _ co).add (cL _ N8)) (cLT _ bg)) (cL _ ad)) (cT _ (u2Q ag bd))
    have all:=(((c0 _ (Avy px bg)).add (hy.scale py)).add (hz.scale pz)).add (ht.scale pt)
    convert all using 1
    unfold r;ring
  . have pts:=LGx px py pz pt w.dl w.dt
    unfold r
    exact K5 (K5 (K5
      (M5 (r:=0) (fun _=>pts.1) (K2 B.d.le G.d.le))
      (M5 pts.2.1 (Lg ((K5 (K2 A.d.le D.d.le) (K2 (K2 B.d.le G.d.le) w.dm.le)).trans (by decide:0<=64)) (K2 (K2 w.dt.le B.d.le) G.d.le))))
      (M5 pts.2.2.1 (K5 (K5 (K2 (K2 w.dl.le B.d.le) G.d.le) ((K2 A.d.le G.d.le).trans (by decide:0<=128))) ((K2 B.d.le D.d.le).trans (by decide:0<=128)))))
      (M5 pts.2.2.2 (Lg (Lg (Lg (Lg ((K5 ((K5 (K5 (K5 (K2 (K2 A.d.le D.d.le) w.dj.le) (K2 (K2 A.d.le G.d.le) w.dm.le)) (K2 (K2 B.d.le D.d.le) w.dm.le)) (K2 (K2 B.d.le G.d.le) w.dq.le)).trans (by decide:0<=128)) (K2 (K2 (K2 w.dl.le B.d.le) G.d.le) w.dm.le)).trans (by decide:128<=192)) (K2 (K2 (K2 w.dl.le w.dt.le) B.d.le) G.d.le)) ((K2 (K2 w.dl.le A.d.le) D.d.le).trans (by decide:128<=192))) ((K2 (K2 w.dt.le A.d.le) G.d.le).trans (by decide:64<=192))) ((K2 (K2 w.dt.le B.d.le) D.d.le).trans (by decide:64<=192))))
  rw[e3]
  unfold r
  linear_combination -t*a*g*N*w.ll
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
variable {L T M V W U P Q R E N J:F[X]} {i j k w:ℕ}
def BmO (M P:F[X]) (i:ℕ):Prop:=
  (M=0 ->P=0)/\ (M≠0 ->P≠0/\ P.natDegree=M.natDegree+i)
def DnO (M P:F[X]) (i:ℕ):Prop:=
  P≠0 ->M≠0/\ P.natDegree<M.natDegree+i
theorem FnP (M:F[X]):BmO M M 0:=⟨id,fun h=>⟨h,rfl⟩⟩
theorem BmO.nz (h:BmO M P i) (pn:P≠0):M≠0:=fun t=>pn (h.1 t)
theorem BmO.zz (h:BmO M P i) (pz:P=0):M=0:=by
  by_contra mz;exact (h.2 mz).1 pz
theorem BmO.mul (h:BmO M P i) (qn:Q≠0) (dq:Q.natDegree=j):
    BmO M (P*Q) (i+j):=by
  refine ⟨fun t=>by rw[h.1 t,zero_mul],fun m=>?_⟩
  obtain ⟨pn,dp⟩:=h.2 m
  exact ⟨mul_ne_zero pn qn,by rw[natDegree_mul pn qn,dp,dq,add_assoc]⟩
theorem BmO.add (h:BmO M P i) (q:DnO M Q i):
    BmO M (P+Q) i:=by
  by_cases qz:Q=0
  . simpa [qz] using h
  obtain ⟨mn,dq⟩:=q qz
  obtain ⟨pn,dp⟩:=h.2 mn
  have de:=natDegree_add_eq_left_of_natDegree_lt (p:=P) (q:=Q) (by omega)
  exact ⟨fun t=>False.elim (mn t),fun _=>⟨fun t=>by rw[t,natDegree_zero] at de;omega,by omega⟩⟩
theorem BmO.sub (h:BmO M P i) (q:DnO M Q i):
    BmO M (P-Q) i:=by
  rw[sub_eq_add_neg];apply h.add
  intro nn
  simpa using q (fun t=>nn (by rw[t,neg_zero]))
theorem DnO.mul (h:DnO M P i) (dq:Q.natDegree<=j):
    DnO M (P*Q) (i+j):=by
  intro nz
  obtain ⟨m,d⟩:=h (left_ne_zero_of_mul nz)
  have l:(P*Q).natDegree<=P.natDegree+Q.natDegree:=natDegree_mul_le
  exact ⟨m,by omega⟩
theorem DnO.inc (h:DnO M P i) (hi:i<=j):DnO M P j:=by
  intro nz
  obtain ⟨m,d⟩:=h nz
  exact ⟨m,by omega⟩
structure ErK (E V W N c:F[X]):Prop where
 en:E≠0
 vn:V≠0
 wn:W≠0
 pc:udn c
 dc:c.natDegree=0
 pv:E.natDegree<V.natDegree+32
 pw:2*E.natDegree<W.natDegree+32
 high:3*E.natDegree<V.natDegree+W.natDegree+32
 SP:(N*E-c*V).natDegree+2*E.natDegree<V.natDegree+W.natDegree
 xy:(3*E.natDegree)%64≠(V.natDegree+2*E.natDegree)%64
 xz:(3*E.natDegree)%64≠(W.natDegree+E.natDegree)%64
 xm:(3*E.natDegree)%64≠(V.natDegree+W.natDegree)%64
 yz:(V.natDegree+2*E.natDegree)%64≠(W.natDegree+E.natDegree)%64
 ym:(V.natDegree+2*E.natDegree)%64≠(V.natDegree+W.natDegree)%64
 zm:(W.natDegree+E.natDegree)%64≠(V.natDegree+W.natDegree)%64
variable {c D:F[X]}
theorem HXJ (h:DEX M P) (dn:N.natDegree<=32) (ds:Q.natDegree<=j) (lo:j< i+32):
    DnO M (P*N*Q) i:=by
  intro nz
  have k:=h (left_ne_zero_of_mul (left_ne_zero_of_mul nz))
  have l:(P*N*Q).natDegree<=P.natDegree+N.natDegree+Q.natDegree:=
    natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)
  exact ⟨fun z=>by rw[z,natDegree_zero] at k;omega,by omega⟩
theorem HaS (h:DEX M P) (dn:N.natDegree<=32)
    (vn:V≠0) (qs:Q.natDegree<V.natDegree+32) (m':F[X]) (mn:m'≠0) (dm:m'.natDegree=j):
    BmO M (M*V*m'+P*N*Q*m') (V.natDegree+j):=by
  have l:=((FnP M).mul vn (rfl:V.natDegree=_)).mul mn dm
  rw[zero_add] at l
  exact l.add ((HXJ (Q:=Q) h dn le_rfl qs).mul dm.le)
theorem O49 (b:ErK E V W N c) (h:DEX M P) (k':DEX M Q)
    (dr:R.natDegree<=M.natDegree) (rz:M=0->R=0)
    (dn:N.natDegree<=32) (hd:DEX (R*c) D):
    BmO M (M*V*W+P*N*E*W+Q*N*V*E^2 -R*(N*E-c*V)*E^2+D*N*E^3)
        (V.natDegree+W.natDegree):=by
  have l:=((FnP M).mul b.vn (rfl:V.natDegree=_)).mul b.wn (rfl:W.natDegree=_)
  rw[zero_add] at l
  have e2:=natDegree_pow E 2
  have e3:=natDegree_pow E 3
  have tt:DnO M (R*(N*E-c*V)*E^2) (V.natDegree+W.natDegree):=by
    intro nz
    have mn:M≠0:=fun z=>nz (by rw[rz z,zero_mul,zero_mul])
    have h0:(R*(N*E-c*V)*E^2).natDegree<=R.natDegree+(N*E-c*V).natDegree+(E^2).natDegree:=
      natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have:=b.SP
    exact ⟨mn,by omega⟩
  have hD:DEX M D:=by
    intro nz
    have r:(R*c).natDegree<=R.natDegree+c.natDegree:=natDegree_mul_le
    have:=hd nz
    have:=b.dc
    omega
  have p:=HXJ (Q:=E) h dn le_rfl b.pv
  have q:DnO M (Q*N*V*E^2) (V.natDegree+W.natDegree):=by
    rw[mul_right_comm (Q*N)]
    have hp:=(HXJ (Q:=E^2) k' dn e2.le b.pw).mul (Q:=V) (le_refl V.natDegree)
    rw[add_comm W.natDegree] at hp;exact hp
  have last:3*E.natDegree<V.natDegree+W.natDegree+32:=by
    have:=b.pv
    have:=b.pw
    exact b.high
  exact (((l.add (p.mul le_rfl)).add q).sub tt).add (HXJ hD dn e3.le last)
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
variable {L T N M U V W P Q R S E J K:F[X]} {i j k w:ℕ}
private theorem L8 (dl:L.natDegree=128) (dt:T.natDegree=64)
    (px:A1j L T U) (py:A1j L T V) (hx:BmO U P i) (hy:BmO V Q j)
    (ne:i%64≠j%64) (pn:P≠0) (qn:Q≠0):P.natDegree≠Q.natDegree:=by
  have a:=px.mod64 dl dt (hx.nz pn)
  have b:=py.mod64 dl dt (hy.nz qn)
  rw[(hx.2 (hx.nz pn)).2,(hy.2 (hy.nz qn)).2]
  intro t
  apply ne
  have p:=congrArg (fun v:ℕ=>v%64) t
  simpa only [Nat.add_mod _ i 64,Nat.add_mod _ j 64,a,b,zero_add,Nat.mod_mod] using p
theorem O4F {nv nw delta c:F[X]} (dl:L.natDegree=128) (dt:T.natDegree=64)
    (b:ErK E nv nw delta c)
    (px:A1j L T U) (py:A1j L T V) (pz:A1j L T W) (ph:A1j L T M)
    (hx:BmO U P (3*E.natDegree)) (hy:BmO V Q (nv.natDegree+2*E.natDegree))
    (hz:BmO W R (nw.natDegree+E.natDegree)) (hh:BmO M S (nv.natDegree+nw.natDegree))
    (sum:P+Q+R+S=0):M=0:=by
  have g:=M9
    (L8 dl dt px py hx hy b.xy)
    (L8 dl dt px pz hx hz b.xz)
    (L8 dl dt px ph hx hh b.xm)
    (L8 dl dt py pz hy hz b.yz)
    (L8 dl dt py ph hy hh b.ym)
    (L8 dl dt pz ph hz hh b.zm)
  exact hh.zz (g.1 sum).2.2.2
section
variable {L T N j k m n a b d g E V W R S U B BBy M:F[X]} {coeff:F[X]}
theorem Osu (w:B9A L T N j k m n)
    (pa:Ac9 a) (pb:Ac9 b) (pd:Ac9 d) (pg:Ac9 g)
    (deg:ErK E V W N coeff)
    (rv:R=V+(a*L+b*T)*E) (sw:S=W+(d*L+g*T)*E^2)
    (px:A1j L T U) (py:A1j L T B) (pz:A1j L T BBy) (pm:A1j L T M)
    (rel:U*E^3+B*R*E^2+BBy*S*E+M*R*S=0):M=0:=by
  obtain ⟨u,p,v,q,o,r,pu,pv,po,lp,lq,pr,dr,rz,ma,mb,ob⟩:=OtY w pa pb pd pg pm
  have pc:=pr.scale deg.pc
  obtain ⟨AQ5,BSM,pJ,lD,ja⟩:=GWt w pa pb pc
  obtain ⟨Ws,lN,pY,lP,ya⟩:=GWt w pa pb (D18 (py.add pv) pc)
  obtain ⟨ABn,AL8,pZ,lQ,zb⟩:=GWt w pd pg (pz.add pu)
  have c:=D18 (((px.add pY).add pZ).add pJ) po
  have s0:=(FnP (U+Ws+ABn+AQ5-o)).mul (pow_ne_zero 3 deg.en) (natDegree_pow E 3)
  rw[zero_add] at s0
  have s1:=HaS lP w.dn deg.vn deg.pv _ (pow_ne_zero 2 deg.en) (natDegree_pow E 2)
  have s2:=HaS (Q:=E^2) lQ w.dn deg.wn (by rw[natDegree_pow];exact deg.pw) _ deg.en rfl
  have s3:=O49 deg lp lq dr rz w.dn lD
  refine O4F w.dl w.dt deg c (D18 (py.add pv) pc) (pz.add pu) pm s0 s1 s2 s3 ?_
  rw[rv,sw] at rel
  linear_combination rel -E^3*ya -E^3*zb -E^3*ja -E*W*ma -(V*E^2+(a*L+b*T)*E^3)*mb+E^3*ob
end
section
variable {L T N j k m n a b c d g u H E V W R U B BBy M:F[X]} {coeff:F[X]}
theorem DQj {x y z:F[X]} (hx:Ac9 x) (hy:Ac9 y) (hz:Ac9 z):Ac9 (x-y*z):=by
  have e:x-y*z=x+y*z:=by
    rw[sub_eq_iff_eq_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  constructor
  . rw[e];exact u2Q hx.p (Avy hy.p hz.p)
  apply Nat.eq_zero_of_le_zero
  exact (natDegree_sub_le _ _).trans (max_le hx.d.le
    (natDegree_mul_le.trans (Nat.add_le_add hy.d.le hz.d.le)))
theorem Ieq (w:B9A L T N j k m n)
    (pa:Ac9 a) (pb:Ac9 b) (pd:Ac9 d) (pg:Ac9 g)
    (pH:Ac9 H) (pc:udn c) (pu:udn u)
    (deg:ErK E V W N coeff)
    (rv:R=V+(a*L+b*T+c)*E) (sw:R^2=W+H*(V*E)+(d*L+g*T+u)*E^2)
    (px:A1j L T U) (py:A1j L T B) (pz:A1j L T BBy) (pm:A1j L T M)
    (rel:U*E^3+B*R*E^2+BBy*R^2*E+M*R^3=0):M=0:=by
  let P:=R-c*E
  let Q:=R^2-H*(P*E)-u*E^2
  have vp:P=V+(a*L+b*T)*E:=by
    unfold P;rw[rv];ring
  have wq:Q=W+((d-H*a)*L+(g-H*b)*T)*E^2:=by
    unfold Q;rw[sw,vp];ring
  have ph:=pm.scale (Avy pH.p pc)
  have p0:=D18 px (((D18 (pm.scale pu) ph)).scale pc)
  have p1:=D18 (D18 (py.add (pm.scale pu)) ph) ph
  have p2:=pz.add (pm.scale (u2Q pH.p pc))
  have pu':=(p0.add (p1.scale pc)).add (p2.scale pu)
  have Rf:=p1.add (p2.scale pH.p)
  apply Osu w pa pb (DQj pd pH pa) (DQj pg pH pb) deg vp wq pu' Rf p2 pm
  unfold Q P
  linear_combination rel
theorem HTy (w:B9A L T N j k m n)
    (pa:Ac9 a) (pb:Ac9 b) (pd:Ac9 d) (pg:Ac9 g)
    (pH:Ac9 H) (pc:udn c) (pu:udn u)
    (deg:ErK E V W N coeff)
    (rv:R=V+(a*L+b*T+c)*E) (sw:R^2=W+H*(V*E)+(d*L+g*T+u)*E^2)
    (px:A1j L T U) (py:A1j L T B) (pz:A1j L T BBy) (pm:A1j L T M)
    (rel:U*E^3+B*R*E^2+BBy*R^2*E+M*R^3=0):U=0/\ B=0/\ BBy=0/\ M=0:=by
  have en:=deg.en
  have zero:A1j L T 0:=A1j.constant L T ⟨0,by simp⟩
  have q:=Ieq w pa pb pd pg pH pc pu deg rv sw px py pz pm rel
  have r:U*E^2+B*R*E+BBy*R^2=0:=by
    apply (mul_eq_zero.mp (show (U*E^2+B*R*E+BBy*R^2)*E=0 from by
      rw[q] at rel;linear_combination rel)).resolve_right en
  have z:=Ieq w pa pb pd pg pH pc pu deg rv sw zero px py pz (by
    linear_combination R*r)
  have s:U*E+B*R=0:=by
    apply (mul_eq_zero.mp (show (U*E+B*R)*E=0 from by
      rw[z] at r;linear_combination r)).resolve_right en
  have y:=Ieq w pa pb pd pg pH pc pu deg rv sw zero zero px py (by
    linear_combination R^2*s)
  have x:U=0:=by simpa [y,en] using s
  exact ⟨x,y,z,q⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
private theorem Gcs (η:BF64→+*F) {e p B J:F[X]}
    (he:0<e.natDegree) (WU:IsCoprime p e)
    (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η Aen+p)
    (w:W=e^2*linear η Akt+p^2-C (η AdA)*p*e-B*(V*e)-J*e^2):
    e.natDegree<=W.natDegree:=by
  by_contra! low
  obtain ⟨U,R,rl,eq⟩:=Dgq e p he
  have en:e≠0:=by intro z;rw[z,natDegree_zero] at he;omega
  have rn:R≠0:=by
    intro z
    have nd:e∣p:=⟨U,by rw[<-eq,z,zero_add]⟩
    have uni:=WU.isUnit_of_dvd' nd (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit uni
    omega
  let H:=C (η AdA)+B
  let P:=linear η Akt+U^2-C (η AdA)*U-B*(linear η Aen+U)-J
  have id:W=e^2*P+(R^2-H*R*e):=by
    rw[w,v,<-eq,add_pow_char _ _ 2];unfold H P;ring
  have dh:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
  have dv:(R^2-H*R*e).natDegree<2*e.natDegree:=by
    have dn:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [natDegree_pow]
    omega
  have pz:P=0:=by
    by_contra hp
    have d:=natDegree_mul (pow_ne_zero 2 en) hp
    rw[natDegree_pow] at d
    rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at low
    omega
  have hz:H=0:=by
    by_contra hn
    have d:=natDegree_mul (mul_ne_zero hn rn) en
    rw[natDegree_mul hn rn,dh] at d
    have:=natDegree_pow R 2
    rw[id,pz,mul_zero,zero_add,natDegree_sub_eq_right_of_natDegree_lt (by omega)] at low
    omega
  have eb:B=C (η AdA):=by
    rw [eq_neg_of_add_eq_zero_right hz,CharTwo.neg_eq]
  have q:linear η Akt+C (η AdA)*linear η Aen+0*linear η BCk+J+U^2=0:=by
    unfold P at pz
    rw[eb] at pz
    simp only[sub_eq_add_neg,CharTwo.neg_eq] at pz
    linear_combination pz-C (η AdA)*U*CharTwo.two_eq_zero (R:=F[X])
  have ds:(U^2).derivative=0:=by
    rw [pow_two,derivative_mul,mul_comm U,CharTwo.add_self_eq_zero]
  have de:=congrArg derivative q
  rw [derivative_add,ds,add_zero,derivative_add,eq_C_of_natDegree_eq_zero j,
    derivative_C,add_zero,map_zero] at de
  apply JtX η 0 natDegree_zero _ de
  rw [add_zero,<-map_mul,<-map_mul,<-map_sub,<-map_sub]
  exact C_ne_zero.mpr ((map_ne_zero η).mpr (by rw [CharTwo.sub_eq_add];decide+kernel))
private theorem N4 (η:BF64→+*F) (xs:List BF64) (h:xs.length<=6)
    (i:ℕ) (hi:16< i) (k:i≠32):(linear η xs).coeff i=0:=by
  by_contra nz
  have lt:=(le_natDegree_of_ne_zero nz).trans (ujC η xs 5 h)
  obtain ⟨j,rfl⟩:=usv η xs i nz
  have lo:4<j:=by
    by_contra! h
    have g:=Nat.pow_le_pow_right (show 0<2 by decide) h
    change 2^j<=16 at g
    omega
  have ge:=Nat.pow_le_pow_right (show 0<2 by decide) (show 5<=j by omega)
  change 32<=2^j at ge
  change 2^j<=32 at lt
  omega
private theorem Nz (η:BF64→+*F):
    ∃ a:F[X],a.natDegree=0/\ (linear η C7L-a*linear η Aen).natDegree<=16:=by
  let c:=η (pI C7L 5)/η (pI Aen 5)
  refine ⟨C c,by rw[natDegree_C],?_⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw[coeff_sub,coeff_C_mul]
  by_cases k:i=32
  . rw[show i=2^5 from k,uek,uek]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ ((map_ne_zero η).mpr (by decide+kernel))).symm
  rw[N4 η C7L (by decide) _ hi k,N4 η Aen (by decide) _ hi k,mul_zero,sub_self]
theorem LRy [IsAlgClosed F] (η:BF64→+*F) {E p V W N:F[X]}
    (en:E≠0) (vn:V≠0) (wn:W≠0)
    (dv:V.natDegree=E.natDegree+32)
    (dp:p.natDegree<=E.natDegree+16)
    (nv:V=E*linear η Aen+p) (nn:N=linear η C7L)
    (lo:2*E.natDegree<W.natDegree+16)
    (hi:W.natDegree<2*E.natDegree+32)
    (ne:W.natDegree≠2*E.natDegree):
    ∃ a:F[X],ErK E V W N a:=by
  obtain ⟨a,da,low⟩:=Nz η
  have bb:(N*E-a*V).natDegree<=E.natDegree+16:=by
    rw[nv,nn,show linear η C7L*E-a*(E*linear η Aen+p)=
       (linear η C7L-a*linear η Aen)*E-a*p by ring]
    apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
  exact ⟨a,en,vn,wn,u6g da,da,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,by omega⟩
def FGK (e r L:F[X]):Prop:=
  ∀ a b c d f g h i j k m n o q s t:F[X],
    a^256*e^3+b^256*r*e^2+c^256*r^2*e+d^256*r^3+
    f^256*L*e^3+g^256*L*r*e^2+h^256*L*r^2*e+i^256*L*r^3+
    j^256*L^2*e^3+k^256*L^2*r*e^2+m^256*L^2*r^2*e+n^256*L^2*r^3+
    o^256*L^3*e^3+q^256*L^3*r*e^2+s^256*L^3*r^2*e+t^256*L^3*r^3=0 ->
    a=0/\ b=0/\ c=0/\ d=0/\ f=0/\ g=0/\ h=0/\ i=0/\ j=0/\ k=0/\ m=0/\ n=0/\ o=0/\ q=0/\ s=0/\ t=0
private def MM {K:Type} [Field K] (h AQi AzK CFP Cfy Ctw:K):=
 (((AQi^2+h^2*AzK)^2+h^6*CFP)^2+h^14*Cfy)^2+h^30*Ctw
private theorem Q7:
 MM AdA (pI Akt 0) (pI Akt 1) (pI Akt 2)
  (pI Akt 3) (pI Akt 4) ≠ 0:=by decide+kernel
private theorem Pq (h AFb ALm ANG Aye:F):
 MM h (h*AFb) (AFb^2+h*ALm) (ALm^2+h*ANG) (ANG^2+h*Aye) (Aye^2)=0:=by
 unfold MM
 have h1:(h*AFb)^2+h^2*(AFb^2+h*ALm)=h^3*ALm:=by
  rw [mul_pow,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have h2:(h^3*ALm)^2+h^6*(ALm^2+h*ANG)=h^7*ANG:=by
  rw [mul_pow,<-pow_mul,show 3*2=6 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have h3:(h^7*ANG)^2+h^14*(ANG^2+h*Aye)=h^15*Aye:=by
  rw [mul_pow,<-pow_mul,show 7*2=14 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 rw [h1,h2,h3,mul_pow,<-pow_mul,show 15*2=30 by decide,CharTwo.add_self_eq_zero]
private theorem P6 (η:BF64→+*F) (A:F[X]) (da:A.natDegree<=8):
 0<(linear η Akt+A^2-C (η AdA)*A).natDegree:=by
 by_contra! lo
 have step (n:ℕ):η (pI Akt n)=(A^2).coeff (2^n)+η AdA*A.coeff (2^n):=by
  have hi:=coeff_eq_zero_of_natDegree_lt (lo.trans_lt (show 0<2^n by positivity))
  rw [coeff_sub,coeff_add,uek,coeff_C_mul] at hi
  have t:=eq_sub_of_add_eq (sub_eq_zero.mp hi)
  rw [t,sub_eq_add_neg,CharTwo.neg_eq,add_comm]
 have no:=(map_ne_zero η).mpr Q7
 simp only [MM,map_add,map_mul,map_pow,step,umz.EgX] at no
 apply no
 norm_num [coeff_eq_zero_of_natDegree_lt (da.trans_lt (show 8<16 by decide))]
 exact Pq _ _ _ _ _
private theorem O2 (η:BF64→+*F) {e p:F[X]} (en:e≠0)
 (dp:p.natDegree<=e.natDegree+8):
 2*e.natDegree<(e^2*linear η Akt+p^2-C (η AdA)*p*e).natDegree:=by
 obtain ⟨A,B,bl,ef⟩:∃ A B:F[X],B.natDegree<=e.natDegree/\ B+e*A=p:=by
  by_cases he:0<e.natDegree
  .obtain ⟨A,B,b,t⟩:=umz.Dgq e p he
   exact ⟨A,B,b.le,t⟩
  have ec:e=C (e.coeff 0):=eq_C_of_natDegree_eq_zero (by omega)
  have ne:e.coeff 0≠0:=by intro ha;rw[ha,map_zero] at ec;exact en ec
  have mul:e*C ((e.coeff 0)⁻¹)=1:=by
   calc
    _=C (e.coeff 0)*C ((e.coeff 0)⁻¹):=congrArg (·*C ((e.coeff 0)⁻¹)) ec
    _=1:=by rw[<-map_mul,mul_inv_cancel₀ ne,map_one]
  exact ⟨C ((e.coeff 0)⁻¹)*p,0,by simp,by rw[zero_add,<-mul_assoc,mul,one_mul]⟩
 have da:=umz.GBx A B e p _ en dp bl ef
 have o:=P6 η A da
 have nz:linear η Akt+A^2 -C (η AdA)*A ≠0:=by
  intro z;rw [z,natDegree_zero] at o;omega
 have h:=natDegree_mul (pow_ne_zero 2 en) nz
 rw [natDegree_pow] at h
 have t:(B^2-C (η AdA)*B*e).natDegree<=2*e.natDegree:=by
   apply (natDegree_sub_le _ _).trans
   rw [natDegree_pow]
   exact max_le (by omega) (natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega)))
 have eq:e^2*linear η Akt+p^2-C (η AdA)*p*e=
   e^2*(linear η Akt+A^2-C (η AdA)*A)+(B^2-C (η AdA)*B*e):=by
  rw [<-ef,add_pow_char _ _ 2];ring
 rw [eq,natDegree_add_eq_left_of_natDegree_lt (by omega)]
 omega
theorem Oo9 [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e≠0)
    (hi:p.natDegree<e.natDegree+32)
    (Rh:p.natDegree≠e.natDegree+16):
    FGK e (e*linear η AAZ+p) (linear η ABx):=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,H,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=CUO η
  let L:=linear η ABx
  let R:=e*linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  have data:B9A L T N j k m n:=⟨dl,dt,dn,by rw[ej,natDegree_C],by rw[em,natDegree_C],
    by rw[en0,natDegree_C],pj,pk,pm,pn,ll,by rw[et,add_zero] at tt;exact tt⟩
  have vn:ALt≠0:=by intro z;rw [z,natDegree_zero] at dv0;omega
  have wn:W₀≠0:=by intro z;rw [z,natDegree_zero] at dw0;omega
  let V:=e*ALt+p
  let W:=e^2*W₀+p^2-H*p*e
  let w:=W.natDegree-2*e.natDegree
  have dv:V.natDegree=e.natDegree+32:=by
    have j:=natDegree_mul en vn
    unfold V
    rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have facts:W.natDegree=2*e.natDegree+w/\ 0<w/\ w<64/\ w≠32:=by
    by_cases gap8:p.natDegree=e.natDegree+8
    . have low:2*e.natDegree<W.natDegree:=by
       unfold W
       rw[eW,eh]
       exact O2 η en gap8.le
      have high:W.natDegree<=2*e.natDegree+16:=by
       unfold W
       apply (natDegree_sub_le _ _).trans
       refine max_le ((natDegree_add_le _ _).trans (max_le
         (natDegree_mul_le.trans (by rw [natDegree_pow];omega)) (by rw [natDegree_pow];omega))) ?_
       exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
      unfold w;omega
    have dw:W.natDegree=2*e.natDegree+max 16 (2*p.natDegree-2*e.natDegree):=by
      have q:=natDegree_mul (pow_ne_zero 2 en) wn
      rw[natDegree_pow] at q
      have d0:=natDegree_pow p 2
      have low:=(natDegree_mul_le (p:=H*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
      have x:(e^2*W₀+p^2).natDegree=2*e.natDegree+max 16 (2*p.natDegree-2*e.natDegree):=by
        by_cases small:p.natDegree<e.natDegree+8
        . rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
        rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
      unfold W
      rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];exact x
    unfold w;omega
  obtain ⟨dw,wp,hs,hn⟩:=facts
  have Vn:V≠0:=by intro z;rw[z,natDegree_zero] at dv;omega
  have Wn:W≠0:=by intro z;rw[z,natDegree_zero] at dw;omega
  have rv:R=V+(a*L+b*T+c)*e:=by unfold R V L;rw[rr];ring
  have sw:R^2=W+H*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have bound:(N*e-0*V).natDegree<=e.natDegree+32:=by
    rw[zero_mul,sub_zero]
    exact natDegree_mul_le.trans (by omega)
  have Axq:ErK e V W N 0:=by
    refine ⟨en,Vn,Wn,⟨0,by simp⟩,natDegree_zero,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>omega
  intro t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 Sr Yk VG Ry oT XH rel
  obtain ⟨p0,h0⟩:=BfT t0 t4 t8 VG dl dt pj pk ll
  obtain ⟨p1,h1⟩:=BfT t1 t5 t9 Ry dl dt pj pk ll
  obtain ⟨p2,h2⟩:=BfT t2 t6 Sr oT dl dt pj pk ll
  obtain ⟨p3,h3⟩:=BfT t3 t7 Yk XH dl dt pj pk ll
  obtain ⟨q0,q1,q2,q3⟩:=HTy data ⟨pa,da⟩ ⟨pb,db⟩ ⟨pd,dd⟩ ⟨pg,dg⟩ ⟨ph,dh⟩ pc pu
    Axq rv sw p0 p1 p2 p3 (by unfold L R;linear_combination rel)
  obtain ⟨et0,et4,et8,et12⟩:=h0 q0
  obtain ⟨et1,et5,et9,et13⟩:=h1 q1
  obtain ⟨et2,et6,et10,et14⟩:=h2 q2
  obtain ⟨et3,et7,et11,et15⟩:=h3 q3
  exact ⟨et0,et1,et2,et3,et4,et5,et6,et7,et8,et9,et10,et11,et12,et13,et14,et15⟩
theorem O1A [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e≠0)
    (WU:IsCoprime p e) (he:0<e.natDegree) (hi:e.natDegree<16)
    (O1:p.natDegree=e.natDegree+16):
    FGK e (e*linear η AAZ+p) (linear η ABx):=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,H,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=CUO η
  let L:=linear η ABx
  let R:=e*linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  have data:B9A L T N j k m n:=⟨dl,dt,dn,by rw[ej,natDegree_C],by rw[em,natDegree_C],
    by rw[en0,natDegree_C],pj,pk,pm,pn,ll,by rw[et,add_zero] at tt;exact tt⟩
  have e2:=natDegree_pow e 2
  let V:=e*ALt+p
  have nz:ALt≠0:=by intro z;rw [z,natDegree_zero] at dv0;omega
  have dv:V.natDegree=e.natDegree+32:=by
    have k:=natDegree_mul en nz
    unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]
    omega
  have vn:V≠0:=by intro z;rw[z,natDegree_zero] at dv;omega
  let AT4:=e^2*W₀+p^2-H*p*e
  have ds:AT4.natDegree<=2*e.natDegree+32:=by
    unfold AT4
    have:=natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  have dve:=natDegree_mul vn en
  obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=D9G AT4 (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=AT4-B*(V*e)-J*e^2
  have nw:W.natDegree<=2*e.natDegree+32:=lw.trans ds
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have pv:V=e*linear η Aen+p:=by rw[<-eV]
  have pw:W=e^2*linear η Akt+p^2-C (η AdA)*p*e-B*(V*e)-J*e^2:=by
    rw[<-eW,<-eh]
  have low:=Gcs η he WU dB dJ V W pv pw
  have wn:W≠0:=by intro wz;rw[wz,natDegree_zero] at low;omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold V L R
    rw[rr]
    ring
  have rw0:R^2=W+(H+B)*(V*e)+(d*L+g*T+(u+J))*e^2:=by
    unfold W AT4 V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have ph':udn (H+B):=u2Q ph (u6g dB)
  have pu':udn (u+J):=u2Q pu (u6g dJ)
  have dh':(H+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  obtain ⟨δ,Axq⟩:=LRy η en vn wn dv O1.le pv eN (by omega) (by omega) (by omega)
  intro t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 Sr Yk VG Ry oT XH rel
  obtain ⟨p0,h0⟩:=BfT t0 t4 t8 VG dl dt pj pk ll
  obtain ⟨p1,h1⟩:=BfT t1 t5 t9 Ry dl dt pj pk ll
  obtain ⟨p2,h2⟩:=BfT t2 t6 Sr oT dl dt pj pk ll
  obtain ⟨p3,h3⟩:=BfT t3 t7 Yk XH dl dt pj pk ll
  obtain ⟨q0,q1,q2,q3⟩:=HTy data ⟨pa,da⟩ ⟨pb,db⟩ ⟨pd,dd⟩ ⟨pg,dg⟩ ⟨ph',dh'⟩ pc pu'
    Axq rv rw0 p0 p1 p2 p3 (by unfold L R;linear_combination rel)
  obtain ⟨et0,et4,et8,et12⟩:=h0 q0
  obtain ⟨et1,et5,et9,et13⟩:=h1 q1
  obtain ⟨et2,et6,et10,et14⟩:=h2 q2
  obtain ⟨et3,et7,et11,et15⟩:=h3 q3
  exact ⟨et0,et1,et2,et3,et4,et5,et6,et7,et8,et9,et10,et11,et12,et13,et14,et15⟩
theorem Osj [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e≠0)
    (lo:e.natDegree+32<p.natDegree) (hi:p.natDegree<e.natDegree+64):
    FGK e (e*linear η AAZ+p) (linear η ABx):=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,H,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=CUO η
  let L:=linear η ABx
  let R:=e*linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  have data:B9A L T N j k m n:=⟨dl,dt,dn,by rw[ej,natDegree_C],by rw[em,natDegree_C],
    by rw[en0,natDegree_C],pj,pk,pm,pn,ll,by rw[et,add_zero] at tt;exact tt⟩
  let V:=e*ALt+p
  let W:=e^2*W₀+p^2-H*p*e
  have dv:V.natDegree=p.natDegree:=by
    unfold V
    exact natDegree_add_eq_right_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
  have dw:W.natDegree=2*p.natDegree:=by
    have x:(e^2*W₀+p^2).natDegree=2*p.natDegree:=by
      rw[natDegree_add_eq_right_of_natDegree_lt,natDegree_pow]
      exact natDegree_mul_le.trans_lt (by rw[natDegree_pow,natDegree_pow];omega)
    unfold W
    rw[natDegree_sub_eq_left_of_natDegree_lt]
    . exact x
    exact natDegree_mul_le.trans_lt ((Nat.add_le_add natDegree_mul_le le_rfl).trans_lt (by omega))
  have Vn:V≠0:=by intro z;rw[z,natDegree_zero] at dv;omega
  have Wn:W≠0:=by intro z;rw[z,natDegree_zero] at dw;omega
  have rv:R=V+(a*L+b*T+c)*e:=by unfold R V L;rw[rr];ring
  have sw:R^2=W+H*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have bound:(N*e-0*V).natDegree<=e.natDegree+32:=by
    rw[zero_mul,sub_zero]
    exact natDegree_mul_le.trans (by omega)
  have Axq:ErK e V W N 0:=by
    refine ⟨en,Vn,Wn,⟨0,by simp⟩,natDegree_zero,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>omega
  intro t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 Sr Yk VG Ry oT XH rel
  obtain ⟨p0,h0⟩:=BfT t0 t4 t8 VG dl dt pj pk ll
  obtain ⟨p1,h1⟩:=BfT t1 t5 t9 Ry dl dt pj pk ll
  obtain ⟨p2,h2⟩:=BfT t2 t6 Sr oT dl dt pj pk ll
  obtain ⟨p3,h3⟩:=BfT t3 t7 Yk XH dl dt pj pk ll
  obtain ⟨q0,q1,q2,q3⟩:=HTy data ⟨pa,da⟩ ⟨pb,db⟩ ⟨pd,dd⟩ ⟨pg,dg⟩ ⟨ph,dh⟩ pc pu
    Axq rv sw p0 p1 p2 p3 (by unfold L R;linear_combination rel)
  obtain ⟨et0,et4,et8,et12⟩:=h0 q0
  obtain ⟨et1,et5,et9,et13⟩:=h1 q1
  obtain ⟨et2,et6,et10,et14⟩:=h2 q2
  obtain ⟨et3,et7,et11,et15⟩:=h3 q3
  exact ⟨et0,et1,et2,et3,et4,et5,et6,et7,et8,et9,et10,et11,et12,et13,et14,et15⟩
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 5400
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial ucw uoI ujy
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
private theorem uq5 [PerfectRing F 2] (i:ℕ) (p:F[X]):
    ∃ q:F[X],residue 256 i p=Polynomial.X ^ i*q ^ 256:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>
    obtain ⟨a,ea⟩:=hp
    obtain ⟨b,eb⟩:=hq
    exact ⟨a+b,by rw [BGy,ea,eb,show (256:ℕ)=2 ^ 8 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
  | monomial n c=>
    by_cases eq:n % 256=i
    . have h:residue 256 i (monomial n c)=monomial n c:=by
        ext j
        by_cases k:n=j
        . subst j;simp [AVl,eq]
        . simp [AVl,coeff_monomial,k]
      let z:=((frobeniusEquiv F 2).symm^[8]) c
      have d:z ^ 256=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 8
      refine ⟨C z*Polynomial.X ^ (n/256),?_⟩
      rw [h, <-C_mul_X_pow_eq_monomial,mul_pow, <-map_pow,d, <-pow_mul,mul_left_comm, <-pow_add,
        show i+n/256*256=n by omega]
    . refine ⟨0,?_⟩
      rw [zero_pow (by decide:(256:ℕ) ≠ 0),mul_zero]
      ext j
      by_cases k:n=j
      . subst j;simp [AVl,eq]
      . simp [AVl,coeff_monomial,k]
private def project (i:ℕ) (p:F[X][X]):F[X][X]:=
 AddMonoidAlgebra.ofCoeff (p.coeff.filter (fun n=>n % 256=i))
private theorem K3 (i:ℕ) (p:F[X][X]) (n:ℕ):
 (project i p).coeff n=if n % 256=i then p.coeff n else 0:=by
 rw [project,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]
private theorem Kj (i:ℕ) (p q:F[X][X]):
 project i (p+q)=project i p+project i q:=by
 ext n
 simp only [K3,coeff_add]
 split_ifs<;>simp
private theorem L6 (i:ℕ) (a:F[X]) (p:F[X][X]):
 project i (C a*p)=C a*project i p:=by
 ext n
 simp only [K3,coeff_C_mul]
 split_ifs<;>simp
private theorem Ls (i:ℕ) (p:F[X][X]):
 project i (X^256*p)=X^256*project i p:=by
 ext n
 simp only [K3,coeff_X_pow_mul']
 split_ifs<;>simp<;>omega
private theorem Lq (i:ℕ) {p:F[X][X]} (dv:(X+C X)^256∣p):
 (project i p).eval X=0:=by
 obtain ⟨v,rfl⟩:=dv
 rw [show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,show (2:ℕ)^8=256 by decide,
  add_mul, <-map_pow,Kj,Ls,L6]
 simp [CharTwo.add_self_eq_zero]
private theorem Lo (i:ℕ) (p a:F[X]):
 (project i (C a*AFa p)).eval X=a*residue 256 i p:=by
 have eq:project i (AFa p)=AFa (residue 256 i p):=by
  ext n
  simp only [K3,AFa,coeff_map,AVl]
  split_ifs<;>simp
 rw [L6,eq,eval_mul,eval_C,AFa,eval_map,eval₂_C_X]
private theorem FF7 (p:F[X]):Bivariate.swap (AFa p)=C p:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp only [AFa,Polynomial.map_add,map_add] at*;rw [hp,hq]
 | monomial j x=>
   rw [<-C_mul_X_pow_eq_monomial]
   simp only [AFa,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
     map_mul,map_pow,Bivariate.swap_C_C,Bivariate.swap_Y]
private theorem FF8 (p:F[X]):Bivariate.swap (step p)=step p:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp only [step,AFa,Polynomial.map_add,add_comp,map_add] at*;rw [hp,hq]
 | monomial j x=>
   rw [<-C_mul_X_pow_eq_monomial]
   simp only [step,AFa,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
     mul_comp,C_comp,pow_comp,X_comp,map_mul,map_pow,map_add,Bivariate.swap_C_C,Bivariate.swap_Y,
     Bivariate.swap_C,add_comm]
private theorem EWT (p:F[X][X]) (i j:ℕ):
 ((Bivariate.swap p).coeff i).coeff j=(p.coeff j).coeff i:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp only [map_add,coeff_add,hp,hq]
 | monomial n p=>
   induction p using Polynomial.induction_on' with
   | add p q hp hq=>simp only [map_add,coeff_add,hp,hq]
   | monomial m c=>
     rw [Bivariate.swap_monomial_monomial]
     by_cases hi:m=i<;>by_cases hj:n=j<;>simp [coeff_monomial,Finsupp.single_apply, *]
private theorem LL {R:Finset F} (P:F[X][X])
 (small:(Bivariate.swap P).natDegree<R.card)
 (zero:∀ x∈R,X^256∣P.map (evalRingHom x)):
 (X+C X)^256∣taylorAlgHom X P:=by
 have u:X^256∣P:=by
  apply X_pow_dvd_iff.mpr
  intro j hj
  apply Dzu _ R
  . apply lt_of_le_of_lt _ small
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [<-EWT,coeff_eq_zero_of_natDegree_lt hi,coeff_zero]
  . intro x hx
    have h:=X_pow_dvd_iff.mp (zero x hx) j hj
    simpa using h
 simpa using _root_.map_dvd (taylorAlgHom X) u
variable {S:Source F} {p h l:F[X]}
private def loc (w:Fin 4 ->Fin 4 ->F[X]) (e p h l:F[X]):F[X][X]:=
 ∑ i,∑ j,step (w i j)*(C e*AFa h+C p)^i.val*C e^(3-i.val)*AFa l^j.val
private theorem AXZ {w:Fin 4 ->Fin 4 ->F[X]} {e:F[X]} {k d:ℕ}
 (dw:∀ i j,(w i j).natDegree<=k) (de:e.natDegree<=d) (dp:p.natDegree<=d):
 (Bivariate.swap (loc w e p h l)).natDegree<=k+3*d:=by
 simp only [loc,map_sum,map_mul,map_add,map_pow,FF8,FF7,Bivariate.swap_C]
 apply natDegree_sum_le_of_forall_le
 intro i _
 apply natDegree_sum_le_of_forall_le
 intro j _
 have m:(AFa e*C h+AFa p).natDegree<=d:=
  (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans
   (by rw [natDegree_C,add_zero];exact (AiC e).trans de)) ((AiC p).trans dp))
 apply natDegree_mul_le.trans
 rw [natDegree_pow,natDegree_C,mul_zero,add_zero]
 apply natDegree_mul_le.trans
 rw [natDegree_pow]
 apply (Nat.add_le_add natDegree_mul_le (Nat.mul_le_mul_left _ ((AiC e).trans de))).trans
 rw [natDegree_pow]
 apply (Nat.add_le_add_right (Nat.add_le_add ((EqY _).trans (dw i j)) (Nat.mul_le_mul_left _ m)) _).trans
 rw [add_assoc,<-add_mul,show i.val+(3-i.val)=3 by omega]
private theorem Ccm {A:Type} [CommRing A] (σ:F→+*A) (x y:A)
 (w:Fin 4 ->Fin 4 ->F[X]) (e p h l:F[X]):
 see σ y x (loc w e p h l)=
 ∑ i,∑ j,(w i j).eval₂ σ (x+y)*(e.eval₂ σ x*h.eval₂ σ y+p.eval₂ σ x)^i.val*
  (e.eval₂ σ x)^(3-i.val)*(l.eval₂ σ y)^j.val:=by
 simp only [loc,map_sum,map_mul,map_add,map_pow,A5b,FmC,BYq,add_comm]
private theorem LP {w:Fin 4 ->Fin 4 ->F[X]} (f:Frame S 256 8192 h l p)
 (rel:(∑ i,∑ j,w i j*h^i.val*S.U^j.val*(S.e^256)^(3-j.val))=0)
 (x:F) (hx:S.J.eval x=0/\ S.U.eval x=0/\ S.e.eval x ≠0):
 X^256∣(loc w S.e p h l).map (evalRingHom x):=by
 let I:=Ideal.span ({(X:F[X])^256}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X]→+*A:=Ideal.Quotient.mk I
 rw [<-Ideal.mem_span_singleton,<-Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with hs|ht
 .exact Subsingleton.elim _ _
 letI:Nontrivial A:=ht
 let σ:F→+*A:=q.comp C
 let y:=q X
 let a:=σ x
 haveI:CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil:y^(2^8)=0:=by
  unfold y
  rw [<-map_pow]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have ev (t:F[X]):t.eval₂ σ a=σ (t.eval x):=eval₂_at_apply _ _
 have hu:IsUnit (S.e.eval₂ σ a):=by rw [ev];exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
 have hj:S.e.eval₂ σ a*h.eval₂ σ a=p.eval₂ σ a:=by
  have z:S.J.eval₂ σ a=0:=by rw [ev,hx.1,map_zero]
  rw [f.ej,eval₂_add,eval₂_mul,mul_comm] at z
  simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
 have hh:S.e.eval₂ σ a*h.eval₂ σ y+p.eval₂ σ a=S.e.eval₂ σ a*h.eval₂ σ (a+y):=by
  rw [f.high A σ a y,<-hj,mul_add,add_comm]
 have u:S.U.eval₂ σ (a+y)=l.eval₂ σ y*(S.e.eval₂ σ a)^256:=by
  have z:S.U.eval₂ σ a=0:=by rw [ev,hx.2.1,map_zero]
  rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow] at z
  rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.low A σ a y,
    show (256:ℕ)=2^8 by decide,CxH σ a y 8 nil,CxH σ a y 8 nil]
  linear_combination z
 have evQ:(q.comp (mapRingHom (evalRingHom x)))=
  (see σ y a):=by
  ext<;>simp [see,σ,a,y]
 change (q.comp (mapRingHom (evalRingHom x))) (loc w S.e p h l)=0
 rw [evQ]
 rw [Ccm,hh]
 apply (hu.pow 768).mul_right_inj.mp
 rw [mul_zero]
 have vv:=congrArg (eval₂RingHom σ (a+y)) rel
 simp only [map_zero,map_sum,map_mul,map_pow,coe_eval₂RingHom,u,
   show (256:ℕ)=2^8 by decide,CxH σ a y 8 nil] at vv
 rw [<-mul_zero ((S.e.eval₂ σ a)^3),<-vv]
 simp only [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 rw [mul_pow,mul_pow]
 have ri:=show i.val+(3-i.val)=3 by omega
 have rj:=show j.val+(3-j.val)=3 by omega
 generalize (S.e.eval₂ σ a)=v
 have i2:v^i.val*v^(3-i.val)=v^3:=by rw [<-pow_add,ri]
 have j2:(v^(2^8))^j.val*(v^(2^8))^(3-j.val)=v^768:=by rw [<-pow_add,rj,<-pow_mul];rfl
 linear_combination (w i j).eval₂ σ (a+y)*(h.eval₂ σ (a+y))^i.val*(l.eval₂ σ y)^j.val*
   (v^768*i2-v^3*j2)
private theorem DUY (p:F[X]):
 taylorAlgHom X (step p)=AFa p:=by
 change taylor X (taylor X (AFa p))=_
 rw [taylor_taylor,CharTwo.add_self_eq_zero,taylor_zero]
private theorem Bjy (p:F[X]) (add:BBq p):
 taylorAlgHom X (AFa p)=C p+AFa p:=by
 have a:=add (F[X][X]) (C.comp C) (C X) X
 have b:eval₂RingHom ((C:F[X]→+*F[X][X]).comp C) (C X)=
   C.comp (RingHom.id F[X]):=by ext<;>simp
 have c:eval₂RingHom ((C:F[X]→+*F[X][X]).comp C) X=mapRingHom C:=by ext<;>simp
 have d:eval₂RingHom ((C:F[X]→+*F[X][X]).comp C) (C X+X)=
   (taylorAlgHom X).toRingHom.comp (mapRingHom C):=by
  have et (v:F[X][X]):(taylorAlgHom X) v=taylor X v:=rfl
  ext<;>simp [et,taylor_apply,add_comm]
 exact (DFunLike.congr_fun d p).symm.trans (a.trans
  (congrArg₂ (·+·) (DFunLike.congr_fun b p) (DFunLike.congr_fun c p)))
private def expand (e r L a b c d f g h i j k m n o q s u:F[X]):F[X][X]:=
 C (e^3)*AFa a+C (r*e^2)*AFa b+C (r^2*e)*AFa c+C (r^3)*AFa d+
 C (L*e^3)*AFa f+C (L*r*e^2)*AFa g+C (L*r^2*e)*AFa h+C (L*r^3)*AFa i+
 C (L^2*e^3)*AFa j+C (L^2*r*e^2)*AFa k+C (L^2*r^2*e)*AFa m+C (L^2*r^3)*AFa n+
 C (L^3*e^3)*AFa o+C (L^3*r*e^2)*AFa q+C (L^3*r^2*e)*AFa s+C (L^3*r^3)*AFa u
private theorem kill [PerfectRing F 2] {e r L:F[X]} (ind:FGK e r L)
 (a b c d f g h i j k m n o q s u:F[X])
 (van:(X+C X)^256∣expand e r L a b c d f g h i j k m n o q s u):
 a=0/\ b=0/\ c=0/\ d=0/\ f=0/\ g=0/\ h=0/\ i=0/\ j=0/\ k=0/\ m=0/\ n=0/\ o=0/\ q=0/\ s=0/\ u=0:=by
 have pass (t:ℕ):
   residue 256 t a=0/\ residue 256 t b=0/\ residue 256 t c=0/\ residue 256 t d=0/\ residue 256 t f=0/\ residue 256 t g=0/\ residue 256 t h=0/\ residue 256 t i=0/\ residue 256 t j=0/\ residue 256 t k=0/\ residue 256 t m=0/\ residue 256 t n=0/\ residue 256 t o=0/\ residue 256 t q=0/\ residue 256 t s=0/\ residue 256 t u=0:=by
  have z:=Lq t van
  simp only [expand,Kj,eval_add,Lo] at z
  obtain ⟨a',ha⟩:=uq5 t a
  obtain ⟨b',hb⟩:=uq5 t b
  obtain ⟨c',hc⟩:=uq5 t c
  obtain ⟨d',hd⟩:=uq5 t d
  obtain ⟨f',hf⟩:=uq5 t f
  obtain ⟨g',hg⟩:=uq5 t g
  obtain ⟨h',hh⟩:=uq5 t h
  obtain ⟨i',hi⟩:=uq5 t i
  obtain ⟨j',hj⟩:=uq5 t j
  obtain ⟨k',hk⟩:=uq5 t k
  obtain ⟨m',hm⟩:=uq5 t m
  obtain ⟨n',hn⟩:=uq5 t n
  obtain ⟨o',ho⟩:=uq5 t o
  obtain ⟨q',hq⟩:=uq5 t q
  obtain ⟨s',hs⟩:=uq5 t s
  obtain ⟨u',hu⟩:=uq5 t u
  rw [ha,hb,hc,hd,hf,hg,hh,hi,hj,hk,hm,hn,ho,hq,hs,hu] at z ⊢
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=ind a' b' c' d' f' g' h' i' j' k' m' n' o' q' s' u' (by
   apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
   linear_combination z)
  simp
 have eq (v:F[X]) (z:∀ t,residue 256 t v=0):v=0:=by
  ext n
  simpa using congrArg (fun p:F[X]=>p.coeff n) (z (n%256))
 exact ⟨eq a (fun t=>(pass t).1),
   eq b (fun t=>(pass t).2.1),
   eq c (fun t=>(pass t).2.2.1),
   eq d (fun t=>(pass t).2.2.2.1),
   eq f (fun t=>(pass t).2.2.2.2.1),
   eq g (fun t=>(pass t).2.2.2.2.2.1),
   eq h (fun t=>(pass t).2.2.2.2.2.2.1),
   eq i (fun t=>(pass t).2.2.2.2.2.2.2.1),
   eq j (fun t=>(pass t).2.2.2.2.2.2.2.2.1),
   eq k (fun t=>(pass t).2.2.2.2.2.2.2.2.2.1),
   eq m (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.1),
   eq n (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.2.1),
   eq o (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.2.2.1),
   eq q (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   eq s (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   eq u (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩
private theorem ident {e:F[X]} (w:Fin 4 ->Fin 4 ->F[X]) (hh:BBq h) (ll:BBq l):
 taylorAlgHom X (loc w e p h l)=
 expand e (e*h+p) l
  (w 0 0+w 0 1*l+w 0 2*l^2+w 0 3*l^3+w 1 0*h+w 1 1*h*l+w 1 2*h*l^2+w 1 3*h*l^3+w 2 0*h^2+w 2 1*h^2*l+w 2 2*h^2*l^2+w 2 3*h^2*l^3+w 3 0*h^3+w 3 1*h^3*l+w 3 2*h^3*l^2+w 3 3*h^3*l^3) (w 1 0+w 1 1*l+w 1 2*l^2+w 1 3*l^3+w 3 0*h^2+w 3 1*h^2*l+w 3 2*h^2*l^2+w 3 3*h^2*l^3) (w 2 0+w 2 1*l+w 2 2*l^2+w 2 3*l^3+w 3 0*h+w 3 1*h*l+w 3 2*h*l^2+w 3 3*h*l^3) (w 3 0+w 3 1*l+w 3 2*l^2+w 3 3*l^3)
  (w 0 1+w 0 3*l^2+w 1 1*h+w 1 3*h*l^2+w 2 1*h^2+w 2 3*h^2*l^2+w 3 1*h^3+w 3 3*h^3*l^2) (w 1 1+w 1 3*l^2+w 3 1*h^2+w 3 3*h^2*l^2) (w 2 1+w 2 3*l^2+w 3 1*h+w 3 3*h*l^2) (w 3 1+w 3 3*l^2)
  (w 0 2+w 0 3*l+w 1 2*h+w 1 3*h*l+w 2 2*h^2+w 2 3*h^2*l+w 3 2*h^3+w 3 3*h^3*l) (w 1 2+w 1 3*l+w 3 2*h^2+w 3 3*h^2*l) (w 2 2+w 2 3*l+w 3 2*h+w 3 3*h*l) (w 3 2+w 3 3*l)
  (w 0 3+w 1 3*h+w 2 3*h^2+w 3 3*h^3) (w 1 3+w 3 3*h^2) (w 2 3+w 3 3*h) (w 3 3):=by
 have ct (v:F[X]):taylorAlgHom X (C v)=C v:=taylor_C _ _
 simp only [loc,map_sum,map_mul,map_add,map_pow,ct,DUY,Bjy _ hh,Bjy _ ll,
   Fin.sum_univ_four,show (3:Fin 4).val=3 by rfl,Fin.val_zero,Fin.val_one,Fin.val_two,Nat.sub_zero,
   show (3:ℕ)-1=2 by decide,show (3:ℕ)-2=1 by decide,Nat.sub_self,pow_zero,pow_one,mul_one]
 simp only [expand,AFa,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
   show ∀ a b:F[X][X],(a+b)^3=(a^2+b^2)*(a+b) from fun a b=>by rw [pow_succ,add_pow_char _ _ 2],
   add_pow_char _ _ 2]
 have three:(3:F[X][X])=1:=by rw[show (3:F[X][X])=2+1 by norm_num,CharTwo.two_eq_zero,zero_add]
 ring_nf
 simp only [three,CharTwo.two_eq_zero,mul_zero,add_zero,zero_add,mul_one,one_mul]
private theorem L7 [PerfectRing F 2] {c:ℕ} {R:Finset F} (f:Frame S 256 8192 h l p)
 (rt:A0L S R) (Qm:45*c+3*c<R.card) (de:S.e.natDegree<=c) (dp:p.natDegree<=c)
 (ind:FGK S.e (S.e*h+p) l)
 (w:Fin 4 ->Fin 4 ->F[X]) (dw:∀ i j,(w i j).natDegree<=45*c)
 (van:(∑ i,∑ j,w i j*h^i.val*S.U^j.val*(S.e^256)^(3-j.val))=0):
 ∀ i j,w i j=0:=by
 have dv:=LL (loc w S.e p h l) ((AXZ dw de dp).trans_lt Qm)
  (fun x hx=>LP f van x (rt _ hx))
 rw [ident w f.high f.low] at dv
 obtain ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15⟩:=kill ind _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dv
 simp only [z15,zero_mul,add_zero] at z14
 simp only [z15,zero_mul,add_zero] at z13
 simp only [z13,z14,z15,zero_mul,add_zero] at z12
 simp only [z15,zero_mul,add_zero] at z11
 simp only [z14,z11,z15,zero_mul,add_zero] at z10
 simp only [z13,z11,z15,zero_mul,add_zero] at z9
 simp only [z12,z9,z13,z10,z14,z11,z15,zero_mul,add_zero] at z8
 simp only [z15,zero_mul,add_zero] at z7
 simp only [z14,z7,z15,zero_mul,add_zero] at z6
 simp only [z13,z7,z15,zero_mul,add_zero] at z5
 simp only [z12,z5,z13,z6,z14,z7,z15,zero_mul,add_zero] at z4
 simp only [z7,z11,z15,zero_mul,add_zero] at z3
 simp only [z6,z10,z14,z3,z7,z11,z15,zero_mul,add_zero] at z2
 simp only [z5,z9,z13,z3,z7,z11,z15,zero_mul,add_zero] at z1
 simp only [z4,z8,z12,z1,z5,z9,z13,z2,z6,z10,z14,z3,z7,z11,z15,zero_mul,add_zero] at z0
 intro s t
 fin_cases s<;>fin_cases t<;>first | exact z0 | exact z1 | exact z2 | exact z3 | exact z4 | exact z5 | exact z6 | exact z7 | exact z8 | exact z9 | exact z10 | exact z11 | exact z12 | exact z13 | exact z14 | exact z15
theorem HW8 [PerfectRing F 2] {R:Finset F} (f:Frame S 256 8192 h l p)
 (rt:A0L S R) (dh:h.natDegree=8192)
 (ind:FGK S.e (S.e*h+p) l):
 15*R.card<=24576+3*S.U.natDegree+45*(S.U.natDegree/256):=by
 let c:=S.U.natDegree/256
 have Mp:256*c<=S.U.natDegree:=by unfold c;omega
 by_cases small:R.card<=48*c
 . omega
 have top:=f.top
 have N6:c=S.U.natDegree/256:=rfl
 have de:S.e.natDegree<=c:=by omega
 have dp:p.natDegree<=c:=by omega
 have ax:=f.u4e dh (by decide) c (by omega)
 obtain ⟨_,_,pu,pv⟩:=f.pack le_rfl
 let B (z:Fin 4 × Fin 4 × Fin (45*c+1)):F[X]:=
   h ^ z.1.val*S.U ^ z.2.1.val*(S.e^256)^(3-z.2.1.val)*X^z.2.2.val
 have pk (z):ABj S 3 (3*S.ℓ) (3*c+(45*c)) (B z):=by
  have p1:ABj S 3 0 (3*c) (h^z.1.val):=by
   have q:=(ax.1.pow (3-z.1.val)).mul (ax.2.pow z.1.val)
   have hz:z.1.val<=3:=by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <-add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2:ABj S 0 (3*S.ℓ) 0 (S.U ^ z.2.1.val*(S.e^256)^(3-z.2.1.val)):=by
   have q:=(pu.pow z.2.1.val).mul (pv.pow (3-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,<-add_mul,show z.2.1.val+(3-z.2.1.val)=3 by omega,
     f.len] at q
   rw [f.len]
   exact q
  simpa only [B,add_zero,zero_add,<-mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
    (c':=3*c+(45*c)) (by omega)
 have deg (z):(B z).natDegree<=24576+3*S.U.natDegree+(45*c):=by
  have d1:(h^z.1.val).natDegree<=24576:=by rw [natDegree_pow,dh];omega
  have d2:(S.U^z.2.1.val*(S.e^256)^(3-z.2.1.val)).natDegree<=3*S.U.natDegree:=by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree<=S.U.natDegree by omega)) _).trans
   rw [<-add_mul,show z.2.1.val+(3-z.2.1.val)=3 by omega]
  unfold B
  rw [mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow];omega))
 have good (w:Fin 4 × Fin 4 × Fin (45*c+1) ->F) (nz:w≠0):
  (∑ z,C (w z)*B z)≠0:=by
  intro hz
  let r (i:Fin 4) (j:Fin 4):F[X]:=row (fun t:Fin (45*c+1)=>w (i,j,t))
  have van:(∑ i,∑ j,r i j*h^i.val*S.U^j.val*(S.e^256)^(3-j.val))=0:=by
   rw [<-hz,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   rw [Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have zr:=L7 (c:=c) f rt (by omega) de dp ind r (fun _ _=>BYu _) van
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t:Fin (45*c+1)=>w (i,j,t)) (zr i j) t
 have cnt:(3*c+(45*c)+1)*15<Fintype.card (Fin 4 × Fin 4 × Fin (45*c+1)):=by
   simp only [Fintype.card_prod,Fintype.card_fin]
   omega
 obtain ⟨Q,qn,qd,MG⟩:=BhN S B 3 (3*S.ℓ) (3*c+(45*c)) 15 _ pk deg good
    (by rw [f.len];decide) cnt
 have bound:Cut S ((24576+3*S.U.natDegree+(45*c))/15):=⟨15,by decide,Q,qn,by omega,MG⟩
 have cc:=BMD bound rt
 omega
variable (η:BF64→+*F)
theorem LJp [IsAlgClosed F] {R:Finset F} (f:Frame S 256 8192 (linear η AAZ) (linear η ABx) p)
 (rt:A0L S R):
 3840*R.card<=6291456+813*S.U.natDegree \/
 (S.U.natDegree=256*S.e.natDegree+4096/\ (S.U.natDegree=4096 \/8192<=S.U.natDegree)) \/
 S.U.natDegree=256*S.e.natDegree+8192 \/256*S.e.natDegree+16384<=S.U.natDegree:=by
 have t:=f.top
 have hd:(linear η AAZ).natDegree=8192:=udv η AAZ 13 unA.1 unA.2
 by_cases top:S.e.natDegree+64<=p.natDegree
 . right;omega
 by_cases eq:p.natDegree=S.e.natDegree+32
 . right;omega
 by_cases O1:p.natDegree=S.e.natDegree+16
 . by_cases mid:0<S.e.natDegree/\ S.e.natDegree<16
   . have WU:IsCoprime p S.e:=by
       obtain ⟨a,b,ab⟩:=f.red
       rw[f.ej] at ab
       refine ⟨a,a*linear η AAZ+b,?_⟩
       linear_combination ab
     have q:=HW8 f rt hd (O1A η f.en WU mid.1 mid.2 O1)
     left;omega
   right;omega
 left
 by_cases low:p.natDegree<S.e.natDegree+32
 . have q:=HW8 f rt hd (Oo9 η f.en low O1)
   omega
 have q:=HW8 f rt hd (Osj η f.en (by omega) (by omega))
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
def C6y (e r L:F[X]):Prop:=
  ∀ a b c d f g h i j k m n:F[X],
    a^256*e^2+b^256*r*e+c^256*r^2+
    d^256*L*e^2+f^256*L*r*e+g^256*L*r^2+
    h^256*L^2*e^2+i^256*L^2*r*e+j^256*L^2*r^2+
    k^256*L^3*e^2+m^256*L^3*r*e+n^256*L^3*r^2=0 ->
    a=0/\ b=0/\ c=0/\ d=0/\ f=0/\ g=0/\ h=0/\ i=0/\ j=0/\ k=0/\ m=0/\ n=0
variable {L T N M U V W P Q R S E J K:F[X]} {i j k w:ℕ}
private theorem Mc (dl:L.natDegree=128) (dt:T.natDegree=64)
    (px:A1j L T U) (py:A1j L T V) (hx:BmO U P i) (hy:BmO V Q j)
    (ne:i%64≠j%64) (pn:P≠0) (qn:Q≠0):P.natDegree≠Q.natDegree:=by
  have a:=px.mod64 dl dt (hx.nz pn)
  have b:=py.mod64 dl dt (hy.nz qn)
  rw[(hx.2 (hx.nz pn)).2,(hy.2 (hy.nz qn)).2]
  intro t
  apply ne
  have p:=congrArg (fun v:ℕ=>v%64) t
  simpa only [Nat.add_mod _ i 64,Nat.add_mod _ j 64,a,b,zero_add,Nat.mod_mod] using p
private theorem P8 {Xv Yv Zv A B BBy:F[X]} {α β γ:ℕ}
    (dl:L.natDegree=128) (dt:T.natDegree=64)
    (px:A1j L T Xv) (py:A1j L T Yv) (pz:A1j L T Zv)
    (hx:BmO Xv A α) (hy:BmO Yv B β) (hz:BmO Zv BBy γ)
    (xy:α%64≠β%64) (xz:α%64≠γ%64) (yz:β%64≠γ%64)
    (sum:A+B+BBy=0):Yv=0/\ Zv=0:=by
  have h:=M9 (d:=(0:F[X]))
    (Mc dl dt px py hx hy xy)
    (Mc dl dt px pz hx hz xz)
    (fun _ h=>False.elim (h rfl))
    (Mc dl dt py pz hy hz yz)
    (fun _ h=>False.elim (h rfl))
    (fun _ h=>False.elim (h rfl))
  have q:=h.1 (by rw[sum,add_zero])
  exact ⟨hy.zz q.2.1,hz.zz q.2.2.1⟩
private theorem B9N {BPm Bs8 m n a b d g H c u Xv Yv Zv:F[X]}
    (w:B9A L T N BPm Bs8 m n)
    (pa:Ac9 a) (pb:Ac9 b) (pd:Ac9 d) (pg:Ac9 g)
    (pH:Ac9 H) (pc:udn c) (pu:udn u)
    (en:E≠0) (vn:V≠0) (wn:W≠0)
    (dv:E.natDegree<V.natDegree+32)
    (dw:2*E.natDegree<W.natDegree+32)
    (xy:(2*E.natDegree)%64≠(V.natDegree+E.natDegree)%64)
    (xz:(2*E.natDegree)%64≠W.natDegree%64)
    (yz:(V.natDegree+E.natDegree)%64≠W.natDegree%64)
    (rv:R=V+(a*L+b*T+c)*E) (sw:R^2=W+H*(V*E)+(d*L+g*T+u)*E^2)
    (px:A1j L T Xv) (py:A1j L T Yv) (pz:A1j L T Zv)
    (rel:Xv*E^2+Yv*R*E+Zv*R^2=0):Xv=0/\ Yv=0/\ Zv=0:=by
  have K6:=py.add (pz.scale pH.p)
  obtain ⟨Kl,AlY,ACX,l₁,jS⟩:=GWt w pa pb K6
  obtain ⟨DUZ,A9Z,AM1,l₂,jO⟩:=GWt w (DQj pd pH pa) (DQj pg pH pb) pz
  have h:=((((px.add (py.scale pc)).add (pz.scale pu)).add ACX).add AM1)
  have s0:=(FnP (Xv+Yv*c+Zv*u+Kl+DUZ)).mul (pow_ne_zero 2 en) (natDegree_pow E 2)
  rw[zero_add] at s0
  have s1:=HaS l₁ w.dn vn dv _ en rfl
  have s2:=HaS (Q:=E^2) l₂ w.dn wn (by rw[natDegree_pow];exact dw) 1 one_ne_zero natDegree_one
  rw[mul_one,mul_one,add_zero] at s2
  have t:=P8 w.dl w.dt h K6 pz s0 s1 s2 xy xz yz (by
    linear_combination rel -Yv*E*rv -Zv*sw -E^2*jS -E^2*jO)
  have Lw:Yv=0:=by simpa[t.2] using t.1
  exact ⟨by simpa[Lw,t.2,en] using rel,Lw,t.2⟩
theorem O1B [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e≠0)
    (WU:IsCoprime p e) (he:0<e.natDegree) (hi:e.natDegree<32)
    (O1:p.natDegree=e.natDegree+16):
    C6y e (e*linear η AAZ+p) (linear η ABx):=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,H,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=CUO η
  let L:=linear η ABx
  let R:=e*linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  have data:B9A L T N j k m n:=⟨dl,dt,dn,by rw[ej,natDegree_C],by rw[em,natDegree_C],
    by rw[en0,natDegree_C],pj,pk,pm,pn,ll,by rw[et,add_zero] at tt;exact tt⟩
  have e2:=natDegree_pow e 2
  let V:=e*ALt+p
  have nz:ALt≠0:=by intro z;rw [z,natDegree_zero] at dv0;omega
  have dv:V.natDegree=e.natDegree+32:=by
    have k:=natDegree_mul en nz
    unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]
    omega
  have vn:V≠0:=by intro z;rw[z,natDegree_zero] at dv;omega
  let AT4:=e^2*W₀+p^2-H*p*e
  have ds:AT4.natDegree<=2*e.natDegree+32:=by
    unfold AT4
    have:=natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  have dve:=natDegree_mul vn en
  obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=D9G AT4 (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=AT4-B*(V*e)-J*e^2
  have nw:W.natDegree<=2*e.natDegree+32:=lw.trans ds
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have pv:V=e*linear η Aen+p:=by rw[<-eV]
  have pw:W=e^2*linear η Akt+p^2-C (η AdA)*p*e-B*(V*e)-J*e^2:=by
    rw[<-eW,<-eh]
  have low:=Gcs η he WU dB dJ V W pv pw
  have wn:W≠0:=by intro wz;rw[wz,natDegree_zero] at low;omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold V L R
    rw[rr]
    ring
  have rw0:R^2=W+(H+B)*(V*e)+(d*L+g*T+(u+J))*e^2:=by
    unfold W AT4 V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have ph':udn (H+B):=u2Q ph (u6g dB)
  have pu':udn (u+J):=u2Q pu (u6g dJ)
  have dh':(H+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  intro A B C D G H I J K M P Q rel
  obtain ⟨px,hx⟩:=BfT A D I M dl dt pj pk ll
  obtain ⟨py,hy⟩:=BfT B G J P dl dt pj pk ll
  obtain ⟨pz,hz⟩:=BfT C H K Q dl dt pj pk ll
  obtain ⟨x0,y0,z0⟩:=B9N data ⟨pa,da⟩ ⟨pb,db⟩ ⟨pd,dd⟩ ⟨pg,dg⟩ ⟨ph',dh'⟩ pc pu'
    en vn wn (by omega) (by omega) (by omega) (by omega) (by omega) rv rw0 px py pz
    (by unfold R L;linear_combination rel)
  obtain ⟨aa,dd,ii,mm⟩:=hx x0
  obtain ⟨bb,gg,jj,pp⟩:=hy y0
  obtain ⟨cc,hh,kk,qq⟩:=hz z0
  exact ⟨aa,bb,cc,dd,gg,hh,ii,jj,kk,mm,pp,qq⟩
private theorem CWv (A B:F[X]) (hb:0<B.natDegree):
    ∃ K:F[X],K.natDegree=0/\ (A-K*B).natDegree<=A.natDegree/\ (A-K*B).natDegree≠B.natDegree/\
       ((A-K*B)=A \/(A-K*B).natDegree<B.natDegree):=by
  by_cases eq:A.natDegree=B.natDegree
  . let K:=C (A.leadingCoeff/B.leadingCoeff)
    have b:B≠0:=by intro e;rw[e,natDegree_zero] at hb;omega
    have r:(A-K*B).coeff B.natDegree=0:=by
      unfold K
      rw[coeff_sub,coeff_C_mul,<-eq,coeff_natDegree,eq,coeff_natDegree,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr b),sub_self]
    have l:(A-K*B).natDegree<=A.natDegree:=
      (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le ..).trans eq.ge))
    have n:(A-K*B).natDegree≠B.natDegree:=by
      intro h
      rw[<-h,coeff_natDegree,leadingCoeff_eq_zero] at r
      rw [r,natDegree_zero] at h
      omega
    exact ⟨K,natDegree_C _,l,n,.inr (by omega)⟩
  exact ⟨0,by simp,by simp,by simpa using eq,Or.inl (by simp)⟩
private theorem Jt8 (η:BF64→+*F) (A:F[X]) (ha:A.natDegree=0):
    let P:=(linear η Aen)^2-A*linear η BCk
    P.natDegree<=32 \/64<=P.natDegree:=by
  intro P
  by_cases h:P.natDegree<=32
  . exact Or.inl h
  right
  have nz:P≠0:=by intro eq;rw[eq,natDegree_zero] at h;omega
  have k:P.coeff P.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr nz
  have se:(linear η Aen)^2=linear η (ucw.sq Aen):=by
    unfold linear;rw[lsq]
  have s:ATk P:=by
    intro n hn nn
    unfold P at nn
    rw[se,coeff_sub,eq_C_of_natDegree_eq_zero ha,coeff_C_mul] at nn
    by_cases x:(linear η (ucw.sq Aen)).coeff n=0
    . exact ueW η BCk n hn (by intro t;rw[x,t,mul_zero,sub_zero] at nn;contradiction)
    exact ueW _ _ _ hn x
  obtain ⟨j,hj⟩:=s _ (by omega) k
  obtain l|l:=le_or_gt j 5
  . have:=Nat.pow_le_pow_right (by decide:0<2) l
    omega
  have:=Nat.pow_le_pow_right (by decide:0<2) (show 6<=j by omega)
  omega
private theorem GBr (η:BF64→+*F) {e p K A B J:F[X]}
    (en:e≠0) (O1:p.natDegree=e.natDegree+32)
    (k:K.natDegree=0) (a:A.natDegree=0) (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η Aen+p-K*e)
    (w:W=e^2*linear η Akt+p^2-C (η AdA)*p*e-A*(linear η BCk*e^2)-B*(V*e)-J*e^2)
    (d:W.natDegree<2*e.natDegree+64) (q:V.natDegree<=e.natDegree):
    W.natDegree<=2*e.natDegree+32:=by
  let P:=(linear η Aen)^2-A*linear η BCk
  let R:=e^2*linear η Akt+(V+K*e)^2-C (η AdA)*p*e-B*(V*e)-J*e^2
  have id:W=P*e^2+R:=by
    unfold P R
    rw[w,v,sub_add_cancel,add_pow_char _ _ 2]
    linear_combination -(linear η Aen*e)^2*CharTwo.two_eq_zero (R:=F[X])
  have dw:(linear η Akt).natDegree<=16:=ujC η Akt 4 (by decide)
  have de:=natDegree_pow e 2
  have d1:(K*e).natDegree<=e.natDegree:=natDegree_mul_le.trans (by omega)
  have d2:(V+K*e).natDegree<=e.natDegree:=(natDegree_add_le _ _).trans (max_le q d1)
  have dr:R.natDegree<=2*e.natDegree+32:=by
    unfold R
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (natDegree_mul_le.trans (by omega)) ?_)) ?_)) ?_)) (natDegree_mul_le.trans (by omega)))
    . rw[natDegree_pow];omega
    . exact natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
    . exact natDegree_mul_le.trans ((Nat.add_le_add le_rfl natDegree_mul_le).trans (by omega))
  rcases Jt8 η A a with x|x
  . change P.natDegree<=32 at x
    rw[id]
    exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) dr)
  change 64<=P.natDegree at x
  have pn:P≠0:=by intro t;rw[t,natDegree_zero] at x;omega
  have d3:=natDegree_mul pn (pow_ne_zero 2 en)
  rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at d
  omega
theorem LVw [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e≠0)
    (WU:IsCoprime p e) (he:0<e.natDegree) (hi:e.natDegree<16)
    (O1:p.natDegree=e.natDegree+32):
    C6y e (e*linear η AAZ+p) (linear η ABx):=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,H,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=CUO η
  let L:=linear η ABx
  let R:=e*linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  have data:B9A L T N j k m n:=⟨dl,dt,dn,by rw[ej,natDegree_C],by rw[em,natDegree_C],
    by rw[en0,natDegree_C],pj,pk,pm,pn,ll,by rw[et,add_zero] at tt;exact tt⟩
  have wt:=pow_ne_zero 2 en
  have e2:=natDegree_pow e 2
  obtain ⟨K,dK,dv,nv,_⟩:=CWv (e*ALt+p) e he
  let V:=e*ALt+p-K*e
  change V.natDegree≠e.natDegree at nv
  have dv1:V.natDegree<=e.natDegree+32:=
    dv.trans ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) O1.le))
  have vn:V≠0:=by
    intro vz
    have nd:e∣p:=⟨K-ALt,by unfold V at vz;linear_combination vz⟩
    have uni:=WU.isUnit_of_dvd' nd (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit uni
    omega
  have t0:T≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
  have td:=natDegree_mul t0 wt
  let AT4:=e^2*W₀+p^2-H*p*e
  have ds:AT4.natDegree<=2*e.natDegree+64:=by
    unfold AT4
    have:=natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  obtain ⟨A,dA,la,na,_⟩:=CWv AT4 (T*e^2) (by omega)
  have dw1:(AT4-A*(T*e^2)).natDegree<2*e.natDegree+64:=by omega
  have dve:=natDegree_mul vn en
  obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=D9G (AT4-A*(T*e^2)) (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=AT4-A*(T*e^2)-B*(V*e)-J*e^2
  have nw:W.natDegree<2*e.natDegree+64:=lw.trans_lt dw1
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have wn:W≠0:=by
    intro wz
    have nd:e∣p^2:=⟨-e*W₀+H*p+A*T*e+B*V+J*e,by unfold W AT4 at wz;linear_combination wz⟩
    have uni:=WU.pow_left (m:=2)
    have:=natDegree_eq_zero_of_isUnit (uni.isUnit_of_dvd' nd (dvd_refl e))
    omega
  have pv:V=e*linear η Aen+p-K*e:=by rw[<-eV]
  have pw:W=e^2*linear η Akt+p^2-C (η AdA)*p*e-A*(linear η BCk*e^2)-B*(V*e)-J*e^2:=by
    rw[<-eW,<-eh,<-eT]
  have rv:R=V+(a*L+b*T+(c+K))*e:=by
    unfold V L R
    rw[rr]
    ring
  have rw0:R^2=W+(H+B)*(V*e)+(d*L+(g+A)*T+(u+J+H*K))*e^2:=by
    unfold W AT4 V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have ph':udn (H+B):=u2Q ph (u6g dB)
  have pg':udn (g+A):=u2Q pg (u6g dA)
  have pc':udn (c+K):=u2Q pc (u6g dK)
  have pu':udn (u+J+H*K):=u2Q (u2Q pu (u6g dJ)) (Avy ph (u6g dK))
  have dh':(H+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  have dg':(g+A).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
  have lt:W.natDegree<V.natDegree+e.natDegree+64:=by
    by_cases q:V.natDegree<=e.natDegree
    . have:=GBr η en O1 dK dA dB dJ V W pv pw nw q;omega
    omega
  intro A B C D G H I J K M P Q rel
  obtain ⟨px,hx⟩:=BfT A D I M dl dt pj pk ll
  obtain ⟨py,hy⟩:=BfT B G J P dl dt pj pk ll
  obtain ⟨pz,hz⟩:=BfT C H K Q dl dt pj pk ll
  obtain ⟨x0,y0,z0⟩:=B9N data ⟨pa,da⟩ ⟨pb,db⟩ ⟨pd,dd⟩ ⟨pg',dg'⟩ ⟨ph',dh'⟩ pc' pu'
    en vn wn (by omega) (by omega) (by omega) (by omega) (by omega) rv rw0 px py pz
    (by unfold R L;linear_combination rel)
  obtain ⟨aa,dd,ii,mm⟩:=hx x0
  obtain ⟨bb,gg,jj,pp⟩:=hy y0
  obtain ⟨cc,hh,kk,qq⟩:=hz z0
  exact ⟨aa,bb,cc,dd,gg,hh,ii,jj,kk,mm,pp,qq⟩
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 5400
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75.sm
open Polynomial ucw uoI ujy
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
private theorem uq5 [PerfectRing F 2] (i:ℕ) (p:F[X]):
    ∃ q:F[X],residue 256 i p=Polynomial.X ^ i*q ^ 256:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>
    obtain ⟨a,ea⟩:=hp
    obtain ⟨b,eb⟩:=hq
    exact ⟨a+b,by rw [BGy,ea,eb,show (256:ℕ)=2 ^ 8 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
  | monomial n c=>
    by_cases eq:n % 256=i
    . have h:residue 256 i (monomial n c)=monomial n c:=by
        ext j
        by_cases k:n=j
        . subst j;simp [AVl,eq]
        . simp [AVl,coeff_monomial,k]
      let z:=((frobeniusEquiv F 2).symm^[8]) c
      have d:z ^ 256=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 8
      refine ⟨C z*Polynomial.X ^ (n/256),?_⟩
      rw [h, <-C_mul_X_pow_eq_monomial,mul_pow, <-map_pow,d, <-pow_mul,mul_left_comm, <-pow_add,
        show i+n/256*256=n by omega]
    . refine ⟨0,?_⟩
      rw [zero_pow (by decide:(256:ℕ) ≠ 0),mul_zero]
      ext j
      by_cases k:n=j
      . subst j;simp [AVl,eq]
      . simp [AVl,coeff_monomial,k]
private def project (i:ℕ) (p:F[X][X]):F[X][X]:=
 AddMonoidAlgebra.ofCoeff (p.coeff.filter (fun n=>n % 256=i))
private theorem K3 (i:ℕ) (p:F[X][X]) (n:ℕ):
 (project i p).coeff n=if n % 256=i then p.coeff n else 0:=by
 rw [project,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]
private theorem Kj (i:ℕ) (p q:F[X][X]):
 project i (p+q)=project i p+project i q:=by
 ext n
 simp only [K3,coeff_add]
 split_ifs<;>simp
private theorem L6 (i:ℕ) (a:F[X]) (p:F[X][X]):
 project i (C a*p)=C a*project i p:=by
 ext n
 simp only [K3,coeff_C_mul]
 split_ifs<;>simp
private theorem Ls (i:ℕ) (p:F[X][X]):
 project i (X^256*p)=X^256*project i p:=by
 ext n
 simp only [K3,coeff_X_pow_mul']
 split_ifs<;>simp<;>omega
private theorem Lq (i:ℕ) {p:F[X][X]} (dv:(X+C X)^256∣p):
 (project i p).eval X=0:=by
 obtain ⟨v,rfl⟩:=dv
 rw [show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,show (2:ℕ)^8=256 by decide,
  add_mul, <-map_pow,Kj,Ls,L6]
 simp [CharTwo.add_self_eq_zero]
private theorem Lo (i:ℕ) (p a:F[X]):
 (project i (C a*AFa p)).eval X=a*residue 256 i p:=by
 have eq:project i (AFa p)=AFa (residue 256 i p):=by
  ext n
  simp only [K3,AFa,coeff_map,AVl]
  split_ifs<;>simp
 rw [L6,eq,eval_mul,eval_C,AFa,eval_map,eval₂_C_X]
private theorem FF7 (p:F[X]):Bivariate.swap (AFa p)=C p:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp only [AFa,Polynomial.map_add,map_add] at*;rw [hp,hq]
 | monomial j x=>
   rw [<-C_mul_X_pow_eq_monomial]
   simp only [AFa,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
     map_mul,map_pow,Bivariate.swap_C_C,Bivariate.swap_Y]
private theorem FF8 (p:F[X]):Bivariate.swap (step p)=step p:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp only [step,AFa,Polynomial.map_add,add_comp,map_add] at*;rw [hp,hq]
 | monomial j x=>
   rw [<-C_mul_X_pow_eq_monomial]
   simp only [step,AFa,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
     mul_comp,C_comp,pow_comp,X_comp,map_mul,map_pow,map_add,Bivariate.swap_C_C,Bivariate.swap_Y,
     Bivariate.swap_C,add_comm]
private theorem EWT (p:F[X][X]) (i j:ℕ):
 ((Bivariate.swap p).coeff i).coeff j=(p.coeff j).coeff i:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp only [map_add,coeff_add,hp,hq]
 | monomial n p=>
   induction p using Polynomial.induction_on' with
   | add p q hp hq=>simp only [map_add,coeff_add,hp,hq]
   | monomial m c=>
     rw [Bivariate.swap_monomial_monomial]
     by_cases hi:m=i<;>by_cases hj:n=j<;>simp [coeff_monomial,Finsupp.single_apply, *]
private theorem LL {R:Finset F} (P:F[X][X])
 (small:(Bivariate.swap P).natDegree<R.card)
 (zero:∀ x∈R,X^256∣P.map (evalRingHom x)):
 (X+C X)^256∣taylorAlgHom X P:=by
 have u:X^256∣P:=by
  apply X_pow_dvd_iff.mpr
  intro j hj
  apply Dzu _ R
  . apply lt_of_le_of_lt _ small
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [<-EWT,coeff_eq_zero_of_natDegree_lt hi,coeff_zero]
  . intro x hx
    have h:=X_pow_dvd_iff.mp (zero x hx) j hj
    simpa using h
 simpa using _root_.map_dvd (taylorAlgHom X) u
variable {S:Source F} {p h l:F[X]}
private def loc (w:Fin 3 ->Fin 4 ->F[X]) (e p h l:F[X]):F[X][X]:=
 ∑ i,∑ j,step (w i j)*(C e*AFa h+C p)^i.val*C e^(2-i.val)*AFa l^j.val
private theorem AXZ {w:Fin 3 ->Fin 4 ->F[X]} {e:F[X]} {k d:ℕ}
 (dw:∀ i j,(w i j).natDegree<=k) (de:e.natDegree<=d) (dp:p.natDegree<=d):
 (Bivariate.swap (loc w e p h l)).natDegree<=k+2*d:=by
 simp only [loc,map_sum,map_mul,map_add,map_pow,FF8,FF7,Bivariate.swap_C]
 apply natDegree_sum_le_of_forall_le
 intro i _
 apply natDegree_sum_le_of_forall_le
 intro j _
 have m:(AFa e*C h+AFa p).natDegree<=d:=
  (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans
   (by rw [natDegree_C,add_zero];exact (AiC e).trans de)) ((AiC p).trans dp))
 apply natDegree_mul_le.trans
 rw [natDegree_pow,natDegree_C,mul_zero,add_zero]
 apply natDegree_mul_le.trans
 rw [natDegree_pow]
 apply (Nat.add_le_add natDegree_mul_le (Nat.mul_le_mul_left _ ((AiC e).trans de))).trans
 rw [natDegree_pow]
 apply (Nat.add_le_add_right (Nat.add_le_add ((EqY _).trans (dw i j)) (Nat.mul_le_mul_left _ m)) _).trans
 rw [add_assoc,<-add_mul,show i.val+(2-i.val)=2 by omega]
private theorem Ccm {A:Type} [CommRing A] (σ:F→+*A) (x y:A)
 (w:Fin 3 ->Fin 4 ->F[X]) (e p h l:F[X]):
 see σ y x (loc w e p h l)=
 ∑ i,∑ j,(w i j).eval₂ σ (x+y)*(e.eval₂ σ x*h.eval₂ σ y+p.eval₂ σ x)^i.val*
  (e.eval₂ σ x)^(2-i.val)*(l.eval₂ σ y)^j.val:=by
 simp only [loc,map_sum,map_mul,map_add,map_pow,A5b,FmC,BYq,add_comm]
private theorem LP {w:Fin 3 ->Fin 4 ->F[X]} {H P:F[X]} (f:Frame S 256 8192 H l P) (ej:S.J=h*S.e+p) (ha:BBq h)
 (rel:(∑ i,∑ j,w i j*h^i.val*S.U^j.val*(S.e^256)^(3-j.val))=0)
 (x:F) (hx:S.J.eval x=0/\ S.U.eval x=0/\ S.e.eval x ≠0):
 X^256∣(loc w S.e p h l).map (evalRingHom x):=by
 let I:=Ideal.span ({(X:F[X])^256}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X]→+*A:=Ideal.Quotient.mk I
 rw [<-Ideal.mem_span_singleton,<-Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with hs|ht
 .exact Subsingleton.elim _ _
 letI:Nontrivial A:=ht
 let σ:F→+*A:=q.comp C
 let y:=q X
 let a:=σ x
 haveI:CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil:y^(2^8)=0:=by
  unfold y
  rw [<-map_pow]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have ev (t:F[X]):t.eval₂ σ a=σ (t.eval x):=eval₂_at_apply _ _
 have hu:IsUnit (S.e.eval₂ σ a):=by rw [ev];exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
 have hj:S.e.eval₂ σ a*h.eval₂ σ a=p.eval₂ σ a:=by
  have z:S.J.eval₂ σ a=0:=by rw [ev,hx.1,map_zero]
  rw [ej,eval₂_add,eval₂_mul,mul_comm] at z
  simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
 have hh:S.e.eval₂ σ a*h.eval₂ σ y+p.eval₂ σ a=S.e.eval₂ σ a*h.eval₂ σ (a+y):=by
  rw [ha A σ a y,<-hj,mul_add,add_comm]
 have u:S.U.eval₂ σ (a+y)=l.eval₂ σ y*(S.e.eval₂ σ a)^256:=by
  have z:S.U.eval₂ σ a=0:=by rw [ev,hx.2.1,map_zero]
  rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow] at z
  rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.low A σ a y,
    show (256:ℕ)=2^8 by decide,CxH σ a y 8 nil,CxH σ a y 8 nil]
  linear_combination z
 have evQ:(q.comp (mapRingHom (evalRingHom x)))=
  (see σ y a):=by
  ext<;>simp [see,σ,a,y]
 change (q.comp (mapRingHom (evalRingHom x))) (loc w S.e p h l)=0
 rw [evQ]
 rw [Ccm,hh]
 apply (hu.pow 768).mul_right_inj.mp
 rw [mul_zero]
 have vv:=congrArg (eval₂RingHom σ (a+y)) rel
 simp only [map_zero,map_sum,map_mul,map_pow,coe_eval₂RingHom,u,
   show (256:ℕ)=2^8 by decide,CxH σ a y 8 nil] at vv
 rw [<-mul_zero ((S.e.eval₂ σ a)^2),<-vv]
 simp only [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 rw [mul_pow,mul_pow]
 have ri:=show i.val+(2-i.val)=2 by omega
 have rj:=show j.val+(3-j.val)=3 by omega
 generalize (S.e.eval₂ σ a)=v
 have i2:v^i.val*v^(2-i.val)=v^2:=by rw [<-pow_add,ri]
 have j2:(v^(2^8))^j.val*(v^(2^8))^(3-j.val)=v^768:=by rw [<-pow_add,rj,<-pow_mul];rfl
 linear_combination (w i j).eval₂ σ (a+y)*(h.eval₂ σ (a+y))^i.val*(l.eval₂ σ y)^j.val*
   (v^768*i2-v^2*j2)
private theorem DUY (p:F[X]):
 taylorAlgHom X (step p)=AFa p:=by
 change taylor X (taylor X (AFa p))=_
 rw [taylor_taylor,CharTwo.add_self_eq_zero,taylor_zero]
private theorem Bjy (p:F[X]) (add:BBq p):
 taylorAlgHom X (AFa p)=C p+AFa p:=by
 have a:=add (F[X][X]) (C.comp C) (C X) X
 have b:eval₂RingHom ((C:F[X]→+*F[X][X]).comp C) (C X)=
   C.comp (RingHom.id F[X]):=by ext<;>simp
 have c:eval₂RingHom ((C:F[X]→+*F[X][X]).comp C) X=mapRingHom C:=by ext<;>simp
 have d:eval₂RingHom ((C:F[X]→+*F[X][X]).comp C) (C X+X)=
   (taylorAlgHom X).toRingHom.comp (mapRingHom C):=by
  have et (v:F[X][X]):(taylorAlgHom X) v=taylor X v:=rfl
  ext<;>simp [et,taylor_apply,add_comm]
 exact (DFunLike.congr_fun d p).symm.trans (a.trans
  (congrArg₂ (·+·) (DFunLike.congr_fun b p) (DFunLike.congr_fun c p)))
private def expand (e r L a b c d f g h i j k m n:F[X]):F[X][X]:=
 C (e^2)*AFa a+C (r*e)*AFa b+C (r^2)*AFa c+
 C (L*e^2)*AFa d+C (L*r*e)*AFa f+C (L*r^2)*AFa g+
 C (L^2*e^2)*AFa h+C (L^2*r*e)*AFa i+C (L^2*r^2)*AFa j+
 C (L^3*e^2)*AFa k+C (L^3*r*e)*AFa m+C (L^3*r^2)*AFa n
private theorem kill [PerfectRing F 2] {e r L:F[X]} (ind:C6y e r L)
 (a b c d f g h i j k m n:F[X])
 (van:(X+C X)^256∣expand e r L a b c d f g h i j k m n):
 a=0/\ b=0/\ c=0/\ d=0/\ f=0/\ g=0/\ h=0/\ i=0/\ j=0/\ k=0/\ m=0/\ n=0:=by
 have pass (t:ℕ):
   residue 256 t a=0/\ residue 256 t b=0/\ residue 256 t c=0/\
   residue 256 t d=0/\ residue 256 t f=0/\ residue 256 t g=0/\
   residue 256 t h=0/\ residue 256 t i=0/\ residue 256 t j=0/\
   residue 256 t k=0/\ residue 256 t m=0/\ residue 256 t n=0:=by
  have z:=Lq t van
  simp only [expand,Kj,eval_add,Lo] at z
  obtain ⟨a',ha⟩:=uq5 t a
  obtain ⟨b',hb⟩:=uq5 t b
  obtain ⟨c',hc⟩:=uq5 t c
  obtain ⟨d',hd⟩:=uq5 t d
  obtain ⟨f',hf⟩:=uq5 t f
  obtain ⟨g',hg⟩:=uq5 t g
  obtain ⟨h',hh⟩:=uq5 t h
  obtain ⟨i',hi⟩:=uq5 t i
  obtain ⟨j',hj⟩:=uq5 t j
  obtain ⟨k',hk⟩:=uq5 t k
  obtain ⟨m',hm⟩:=uq5 t m
  obtain ⟨n',hn⟩:=uq5 t n
  rw [ha,hb,hc,hd,hf,hg,hh,hi,hj,hk,hm,hn] at z ⊢
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=ind a' b' c' d' f' g' h' i' j' k' m' n' (by
   apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
   linear_combination z)
  simp
 have eq (v:F[X]) (z:∀ t,residue 256 t v=0):v=0:=by
  ext n
  simpa using congrArg (fun p:F[X]=>p.coeff n) (z (n%256))
 exact ⟨eq a (fun t=>(pass t).1),
   eq b (fun t=>(pass t).2.1),
   eq c (fun t=>(pass t).2.2.1),
   eq d (fun t=>(pass t).2.2.2.1),
   eq f (fun t=>(pass t).2.2.2.2.1),
   eq g (fun t=>(pass t).2.2.2.2.2.1),
   eq h (fun t=>(pass t).2.2.2.2.2.2.1),
   eq i (fun t=>(pass t).2.2.2.2.2.2.2.1),
   eq j (fun t=>(pass t).2.2.2.2.2.2.2.2.1),
   eq k (fun t=>(pass t).2.2.2.2.2.2.2.2.2.1),
   eq m (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.1),
   eq n (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.2)⟩
private theorem ident {e:F[X]} (w:Fin 3 ->Fin 4 ->F[X]) (hh:BBq h) (ll:BBq l):
 taylorAlgHom X (loc w e p h l)=
 expand e (e*h+p) l
  (w 0 0+w 0 1*l+w 0 2*l^2+w 0 3*l^3+w 1 0*h+w 1 1*h*l+w 1 2*h*l^2+w 1 3*h*l^3+w 2 0*h^2+w 2 1*h^2*l+w 2 2*h^2*l^2+w 2 3*h^2*l^3) (w 1 0+w 1 1*l+w 1 2*l^2+w 1 3*l^3) (w 2 0+w 2 1*l+w 2 2*l^2+w 2 3*l^3)
  (w 0 1+w 0 3*l^2+w 1 1*h+w 1 3*h*l^2+w 2 1*h^2+w 2 3*h^2*l^2) (w 1 1+w 1 3*l^2) (w 2 1+w 2 3*l^2)
  (w 0 2+w 0 3*l+w 1 2*h+w 1 3*h*l+w 2 2*h^2+w 2 3*h^2*l) (w 1 2+w 1 3*l) (w 2 2+w 2 3*l)
  (w 0 3+w 1 3*h+w 2 3*h^2) (w 1 3) (w 2 3):=by
 have ct (v:F[X]):taylorAlgHom X (C v)=C v:=taylor_C _ _
 simp only [loc,map_sum,map_mul,map_add,map_pow,ct,DUY,Bjy _ hh,Bjy _ ll,
   Fin.sum_univ_three,Fin.sum_univ_four,show (3:Fin 4).val=3 by rfl,Fin.val_zero,Fin.val_one,Fin.val_two,Nat.sub_zero,
   show (2:ℕ)-1=1 by decide,Nat.sub_self,pow_zero,pow_one,mul_one]
 simp only [expand,AFa,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
   show ∀ a b:F[X][X],(a+b)^3=(a^2+b^2)*(a+b) from fun a b=>by rw [pow_succ,add_pow_char _ _ 2],
   add_pow_char _ _ 2]
 ring_nf
 simp only [CharTwo.two_eq_zero,mul_zero,add_zero,zero_add]
private theorem L7 [PerfectRing F 2] {c:ℕ} {R:Finset F} {H P:F[X]} (f:Frame S 256 8192 H l P) (ej:S.J=h*S.e+p) (ha:BBq h)
 (rt:A0L S R) (Qm:22*c+2*c<R.card) (de:S.e.natDegree<=c) (dp:p.natDegree<=c)
 (ind:C6y S.e (S.e*h+p) l)
 (w:Fin 3 ->Fin 4 ->F[X]) (dw:∀ i j,(w i j).natDegree<=22*c)
 (van:(∑ i,∑ j,w i j*h^i.val*S.U^j.val*(S.e^256)^(3-j.val))=0):
 ∀ i j,w i j=0:=by
 have dv:=LL (loc w S.e p h l) ((AXZ dw de dp).trans_lt Qm)
  (fun x hx=>LP f ej ha van x (rt _ hx))
 rw [ident w ha f.low] at dv
 obtain ⟨a,b,c,d,u,v,g,i,j,q,y,z⟩:=kill ind _ _ _ _ _ _ _ _ _ _ _ _ dv
 simp only [y,z,zero_mul,add_zero] at u v i j q
 simp only [u,v,i,j,y,z,q,zero_mul,add_zero] at b c d g
 simp only [u,v,i,j,y,z,q,b,c,d,g,zero_mul,add_zero] at a
 intro s t
 fin_cases s<;>fin_cases t<;>first | exact a | exact b | exact c | exact d | exact u | exact v | exact g | exact i | exact j | exact q | exact y | exact z
theorem Fos [PerfectRing F 2] {R:Finset F} (f:Frame S 256 8192 h l p)
 (rt:A0L S R) (dh:h.natDegree=8192)
 (ind:C6y S.e (S.e*h+p) l):
 11*R.card<=16384+3*S.U.natDegree+22*(S.U.natDegree/256):=by
 let c:=S.U.natDegree/256
 have Mp:256*c<=S.U.natDegree:=by unfold c;omega
 by_cases small:R.card<=24*c
 . omega
 have top:=f.top
 have N6:c=S.U.natDegree/256:=rfl
 have de:S.e.natDegree<=c:=by omega
 have dp:p.natDegree<=c:=by omega
 have ax:=f.u4e dh (by decide) c (by omega)
 obtain ⟨_,_,pu,pv⟩:=f.pack le_rfl
 let B (z:Fin 3 × Fin 4 × Fin (22*c+1)):F[X]:=
   h ^ z.1.val*S.U ^ z.2.1.val*(S.e^256)^(3-z.2.1.val)*X^z.2.2.val
 have pk (z):ABj S 2 (3*S.ℓ) (2*c+(22*c)) (B z):=by
  have p1:ABj S 2 0 (2*c) (h^z.1.val):=by
   have q:=(ax.1.pow (2-z.1.val)).mul (ax.2.pow z.1.val)
   have hz:z.1.val<=2:=by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <-add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2:ABj S 0 (3*S.ℓ) 0 (S.U ^ z.2.1.val*(S.e^256)^(3-z.2.1.val)):=by
   have q:=(pu.pow z.2.1.val).mul (pv.pow (3-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,<-add_mul,show z.2.1.val+(3-z.2.1.val)=3 by omega,
     f.len] at q
   rw [f.len]
   exact q
  simpa only [B,add_zero,zero_add,<-mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
    (c':=2*c+(22*c)) (by omega)
 have deg (z):(B z).natDegree<=16384+3*S.U.natDegree+(22*c):=by
  have d1:(h^z.1.val).natDegree<=16384:=by rw [natDegree_pow,dh];omega
  have d2:(S.U^z.2.1.val*(S.e^256)^(3-z.2.1.val)).natDegree<=3*S.U.natDegree:=by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree<=S.U.natDegree by omega)) _).trans
   rw [<-add_mul,show z.2.1.val+(3-z.2.1.val)=3 by omega]
  unfold B
  rw [mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow];omega))
 have good (w:Fin 3 × Fin 4 × Fin (22*c+1) ->F) (nz:w≠0):
  (∑ z,C (w z)*B z)≠0:=by
  intro hz
  let r (i:Fin 3) (j:Fin 4):F[X]:=row (fun t:Fin (22*c+1)=>w (i,j,t))
  have van:(∑ i,∑ j,r i j*h^i.val*S.U^j.val*(S.e^256)^(3-j.val))=0:=by
   rw [<-hz,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   rw [Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have zr:=L7 (c:=c) f f.ej f.high rt (by omega) de dp ind r (fun _ _=>BYu _) van
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t:Fin (22*c+1)=>w (i,j,t)) (zr i j) t
 have cnt:(2*c+(22*c)+1)*11<Fintype.card (Fin 3 × Fin 4 × Fin (22*c+1)):=by
   simp only [Fintype.card_prod,Fintype.card_fin]
   omega
 obtain ⟨Q,qn,qd,MG⟩:=BhN S B 2 (3*S.ℓ) (2*c+(22*c)) 11 _ pk deg good
    (by rw [f.len];decide) cnt
 have bound:Cut S ((16384+3*S.U.natDegree+(22*c))/11):=⟨11,by decide,Q,qn,by omega,MG⟩
 have cc:=BMD bound rt
 omega
theorem OkF [PerfectRing F 2] {R:Finset F} {H P:F[X]}
 (f:Frame S 256 8192 H l P) (ej:S.J=h*S.e+p) (ha:BBq h)
 (rt:A0L S R) (dh:h.natDegree=8192)
 (O1:P.natDegree=S.e.natDegree+32)
 (JgW:p.natDegree<=S.e.natDegree+29)
 (ind:C6y S.e (S.e*h+p) l):
 2816*R.card+105984<=4194304+790*S.U.natDegree:=by
 let c:=P.natDegree
 have dc:c=S.e.natDegree+32:=O1
 have top:=f.top
 have Mp:S.U.natDegree=256*c:=by unfold c;omega
 by_cases small:R.card<=24*c
 . omega
 have e0:ABj S 1 0 S.e.natDegree (1:F[X]):=by
    refine ⟨AFa S.e,AiC S.e,?_⟩
    intro A _ _ σ x y nil hJ hU he
    rw [map_one,A5b,pow_one,pow_zero,mul_one,one_mul]
 have e1:ABj S 1 0 (S.e.natDegree+29) h:=by
    refine ⟨AFa S.e*C h -AFa p,?_,?_⟩
    . apply (natDegree_sub_le _ _).trans
      apply max_le _ ((AiC p).trans JgW)
      apply natDegree_mul_le.trans
      rw [natDegree_C,add_zero]
      exact (AiC S.e).trans (by omega)
    intro A _ _ σ x y nil hJ hU he
    rw [ej,eval₂_add,eval₂_mul] at hJ
    simp only [pow_one,pow_zero,one_mul,map_sub,map_mul,A5b,BYq]
    change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
    rw [ha A σ x y]
    linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack le_rfl
 let d:=22*c-414
 let k (i:Fin 3):=d+(2-i.val)*29
 let XP:=2*S.e.natDegree+58+d
 have lim(i:Fin 3):k i<=22*c:=by unfold k d;omega
 let B (z:Σ i:Fin 3,Fin 4 × Fin (k i+1)):F[X]:=
   h ^ z.1.val*S.U ^ z.2.1.val*(S.e^256)^(3-z.2.1.val)*X^z.2.2.val
 have pk (z):ABj S 2 (3*S.ℓ) XP (B z):=by
  have p1:ABj S 2 0 (2*S.e.natDegree+z.1.val*29) (h^z.1.val):=by
   have q:=(e0.pow (2-z.1.val)).mul (e1.pow z.1.val)
   have hz:z.1.val<=2:=by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    mul_add,<-add_assoc,<-add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2:ABj S 0 (3*S.ℓ) 0 (S.U ^ z.2.1.val*(S.e^256)^(3-z.2.1.val)):=by
   have q:=(pu.pow z.2.1.val).mul (pv.pow (3-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,<-add_mul,show z.2.1.val+(3-z.2.1.val)=3 by omega,
     f.len] at q
   rw [f.len]
   exact q
  simpa only [B,add_zero,zero_add,<-mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
    (c':=XP) (by have t:=z.2.2.isLt;unfold k at t;unfold XP;omega)
 have deg (z):(B z).natDegree<=16384+3*S.U.natDegree+d:=by
  have d1:(h^z.1.val).natDegree=8192*z.1.val:=by rw [natDegree_pow,dh,mul_comm]
  have d2:(S.U^z.2.1.val*(S.e^256)^(3-z.2.1.val)).natDegree<=3*S.U.natDegree:=by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree<=S.U.natDegree by omega)) _).trans
   rw [<-add_mul,show z.2.1.val+(3-z.2.1.val)=3 by omega]
  unfold B
  rw [mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  have t:=z.2.2.isLt
  unfold k at t
  exact (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1.le d2)) (natDegree_X_pow _).le)).trans (by omega)
 have good (w:(Σ i:Fin 3,Fin 4 × Fin (k i+1)) ->F) (nz:w≠0):
  (∑ z,C (w z)*B z)≠0:=by
  intro hz
  let r (i:Fin 3) (j:Fin 4):F[X]:=row (fun t:Fin (k i+1)=>w ⟨i,j,t⟩)
  have van:(∑ i,∑ j,r i j*h^i.val*S.U^j.val*(S.e^256)^(3-j.val))=0:=by
   rw [<-hz,Fintype.sum_sigma]
   apply Finset.sum_congr rfl
   intro i _
   rw [Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have zr:=L7 (c:=c) f ej ha rt (by omega) (by omega) (by omega) ind r (fun i _=>(BYu _).trans (lim i)) van
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t:Fin (k i+1)=>w ⟨i,j,t⟩) (zr i j) t
 have cnt:(XP+1)*11<Fintype.card (Σ i:Fin 3,Fin 4 × Fin (k i+1)):=by
   simp only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Fin.sum_univ_three,k,
     show (0:Fin 3).val=0 by rfl,show (1:Fin 3).val=1 by rfl,show (2:Fin 3).val=2 by rfl]
   unfold XP d
   omega
 obtain ⟨Q,qn,qd,MG⟩:=BhN S B 2 (3*S.ℓ) XP 11 _ pk deg good
    (by rw [f.len];decide) cnt
 have bound:Cut S ((16384+3*S.U.natDegree+d)/11):=⟨11,by decide,Q,qn,by omega,MG⟩
 have cc:=BMD bound rt
 unfold d at cc
 omega
variable (η:BF64→+*F)
theorem OlK [IsAlgClosed F] {R:Finset F} (f:Frame S 256 8192 (linear η AAZ) (linear η ABx) p)
 (rt:A0L S R)
 (O1:S.U.natDegree=256*S.e.natDegree+4096 \/S.U.natDegree=256*S.e.natDegree+8192)
 (he:0<S.e.natDegree) (hi:S.U.natDegree<12288):
 2816*R.card<=4194304+790*S.U.natDegree:=by
 have t:=f.top
 have hd:(linear η AAZ).natDegree=8192:=udv η AAZ 13 unA.1 unA.2
 have WU:IsCoprime p S.e:=by
   obtain ⟨a,b,ab⟩:=f.red
   rw[f.ej] at ab
   refine ⟨a,a*linear η AAZ+b,?_⟩
   linear_combination ab
 have ind:C6y S.e (S.e*linear η AAZ+p) (linear η ABx):=by
   rcases O1 with h|h
   . exact O1B η f.en WU he (by omega) (by omega)
   . exact LVw η f.en WU he (by omega) (by omega)
 have X7:=Fos f rt hd ind
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.rect75.sm
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace BkD
abbrev Row:=Fin 7 ->BF64
abbrev Mat:=Fin 8 ->Row
abbrev Col:=Fin 8 ->BF64
def top (i:Fin 8):Row:=
 ![pI (ucw.sq ABx) (8+i.val),pI (ucw.sq AAZ) (8+i.val),pI AAZ (8+i.val),0,0,0,0]
def bot (i:Fin 8):Row:=
 ![0,0,0,(pI (ucw.sq AAZ) i.val)^256,(pI (ucw.sq ABx) i.val)^256,
    (pI AAZ i.val)^256,(pI ABx i.val)^256]
def prev:Mat:=Fin.cases (fun _=>0) (fun i j=>(top i.castSucc j+bot i.castSucc j)^2)
def pull (v:Col) (m:Mat):Row:=fun i=>∑ j,v j*m j i
def mix (k:BF64) (a b:Row):Row:=fun i=>k*a i+b i
def zero:Row:=fun _=>0
def goal:Row:=![1,0,0,0,0,0,0]
def ACD (η:BF64→+*F) (x:Fin 7 ->F) (r:Row):F:=∑ i,η (r i)*x i
def Van (η:BF64→+*F) (x:Fin 7 ->F) (r:Row):Prop:=ACD η x r=0
variable {η:BF64→+*F} {x:Fin 7 ->F} {r t:Row}
theorem vn:Van η x zero:=by simp[Van,ACD,zero]
theorem vm (k:BF64) (a:Van η x r) (b:Van η x t):Van η x (mix k r t):=by
 unfold Van ACD at*
 simp only [mix,map_add,map_mul,add_mul,mul_assoc,Finset.sum_add_distrib,<-Finset.mul_sum,a,b,mul_zero,add_zero]
def Law (η:BF64→+*F) (x:Fin 7 ->F) (a b:F):Prop:=
 ∀ i:Fin 8,ACD η (fun j=>x j^2) (prev i)=a*ACD η x (top i)+b*ACD η x (bot i)
private theorem MZ (η:BF64→+*F) (x:Fin 7->F) (r:Col) (m:Mat):
 ACD η x (pull r m)=∑ i,η (r i)*ACD η x (m i):=by
 simp only [ACD,pull,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
 exact Finset.sum_comm
private theorem step {a b:F} (ZI:Law η x a b) (v:Col) (w z r:Row)
 (h:∀ j,pull v top j=w j/\ pull v bot j=z j/\ pull v prev j=r j^2)
 (hw:Van η x w) (hz:Van η x z):Van η x r:=by
 have eq:(ACD η x r)^2=ACD η (fun j=>x j^2) (pull v prev):=by
   unfold ACD
   rw[sum_pow_char]
   exact Finset.sum_congr rfl fun j _=>by rw[(h j).2.2,map_pow,mul_pow]
 apply (pow_eq_zero_iff (by decide:(2:ℕ)≠0)).mp
 rw[eq,MZ]
 have hw':=hw;have hz':=hz
 unfold Van at hw' hz'
 rw[<-show pull v top=w from funext (fun j=>(h j).1),MZ] at hw'
 rw[<-show pull v bot=z from funext (fun j=>(h j).2.1),MZ] at hz'
 simp_rw[ZI _,mul_add,mul_left_comm (η (v _)) a,mul_left_comm (η (v _)) b]
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,hw',hz',mul_zero,mul_zero,add_zero]
def r0:Row:=![1,0,0,1,0,0,0]
def r1:Row:=![0,0,0,HE 6719361696195628519,HE 4640647560743651991,HE 10046333881028348734,HE 14434221349228961904]
def r2:Row:=![HE 7776197863422579552,HE 14480558943823372572,0,HE 12876930601730606232,HE 11459897266769313736,HE 10372454364493490346,HE 16878063086887445644]
def r3:Row:=![0,1,0,HE 13966579699688875611,HE 7506195669718952380,HE 16336333877416100037,HE 234580357044431820]
def r4:Row:=![HE 3884642786391955301,HE 3925241565479859556,0,HE 13373629613646327412,HE 17818898398239978046,HE 1451471451424882350,HE 1855118521555295684]
def r5:Row:=![HE 3649571110119911715,HE 12282755852638079628,HE 12274763436230680765,HE 10110741812763487389,HE 17307402761092882300,HE 15615801462046796870,HE 1047521726222288944]
def r6:Row:=![HE 12228614036943267864,HE 1361302843808001250,HE 13761054859032840076,HE 6465835359994121592,HE 8115916673970560366,HE 2885467737578919958,HE 6000510966473964134]
def Oml:Mat:=![![HE 2927571725181025902,HE 15602645750351760181,HE 7143937695300394226,0,0,0,0],
 ![0,HE 10193398186043413672,HE 4990726079222186732,0,0,0,0],
 ![0,HE 11578650651619446560,HE 11060270376076309754,0,0,0,0],
 ![0,HE 11082109901165224450,HE 1950452029663107071,0,0,0,0],
 ![0,HE 644677884509234062,HE 840203972272512263,0,0,0,0],
 ![0,HE 4824954489184847634,1,0,0,0,0],
 ![0,1,0,0,0,0,0],
 ![0,0,0,0,0,0,0]]
def Omk:Mat:=![![0,0,0,0,0,HE 16505615542411941983,HE 14155681268398310042],
 ![0,0,0,HE 6465835359994121592,HE 8115916673970560366,HE 2605943247650469149,HE 4768093570961159398],
 ![0,0,0,HE 3017810787958839846,HE 13000836206234189512,HE 6281003321732852859,HE 15777439607717336542],
 ![0,0,0,HE 12666161745327777090,HE 7831200048784138402,HE 92055202510182831,HE 11588649885549773853],
 ![0,0,0,HE 21287126141302165,HE 17893692436099738556,HE 14619036158785730155,HE 469314416085789630],
 ![0,0,0,HE 7182709371767623448,HE 4674332290050835599,HE 8715049325907750616,HE 2514096946056628260],
 ![0,0,0,HE 13966579699688875611,HE 7506195669718952380,HE 16336333877416100037,HE 234580357044431820],
 ![0,0,0,HE 6719361696195628519,HE 4640647560743651991,HE 10046333881028348734,HE 14434221349228961904]]
def OhN:Mat:=![![0,0,0,0,0,0,0],
 ![HE 7752938063327597967,HE 4451690038215092448,HE 10193398186043413672,0,0,HE 6465835359994121592,HE 8115916673970560366],
 ![0,HE 9456366901015734698,HE 11578650651619446560,HE 16851890254278694235,HE 14358293961445368456,HE 3017810787958839846,HE 13000836206234189512],
 ![0,HE 18254965420506210029,HE 11082109901165224450,HE 7964994287021530980,HE 16349367852615466417,HE 12666161745327777090,HE 7831200048784138402],
 ![0,HE 14757212915094548533,HE 644677884509234062,HE 18104793562557845593,HE 10265668705890026344,HE 21287126141302165,HE 17893692436099738556],
 ![0,HE 6239528568338144328,HE 4824954489184847634,HE 1158801357668843734,HE 329038158298121174,HE 7182709371767623448,HE 4674332290050835599],
 ![0,HE 11631134180490856360,1,HE 15663706472983108935,HE 17677522778796951353,HE 13966579699688875611,HE 7506195669718952380],
 ![0,1,0,HE 8163178342325444975,HE 16037440210277642832,HE 6719361696195628519,HE 4640647560743651991]]
private theorem ct:top=Oml:=by funext i j;revert i j;decide+kernel
private theorem cb:bot=Omk:=by funext i j;revert i j;decide+kernel
private theorem cp:prev=OhN:=by unfold prev;rw[ct,cb];funext i j;revert i j;decide+kernel
theorem Pii:bot 7=r1:=by rw[cb];funext i;revert i;decide+kernel
def v2:Col:=![0,HE 16962635573076432912,HE 10909818300179247183,HE 3035543162175741986,HE 14574056997599152051,HE 17441883585594176955,1,0]
def w2:Row:=zero
def z2:Row:=(mix (HE 15311761643798034483) r1 zero)
private theorem Q9:∀ j,pull v2 top j=w2 j/\ pull v2 bot j=z2 j/\ pull v2 prev j=r2 j^2:=by
 rw[ct,cb,cp];decide+kernel
def v3:Col:=![0,0,0,0,0,0,0,1]
def w3:Row:=zero
def z3:Row:=(mix (1) r1 zero)
private theorem QL:∀ j,pull v3 top j=w3 j/\ pull v3 bot j=z3 j/\ pull v3 prev j=r3 j^2:=by
 rw[ct,cb,cp];decide+kernel
def v4:Col:=![0,HE 15716943471055296569,HE 1026742908958646377,HE 435797688858527778,HE 2732311501597931030,1,0,0]
def w4:Row:=zero
def z4:Row:=(mix (HE 9450521511658441364) r3 (mix (HE 10319565797646064699) r2 (mix (HE 4189427109146626880) r1 (mix (HE 2882462602436024747) r0 zero))))
private theorem Qn:∀ j,pull v4 top j=w4 j/\ pull v4 bot j=z4 j/\ pull v4 prev j=r4 j^2:=by
 rw[ct,cb,cp];decide+kernel
def v5:Col:=![HE 34441685763334877,HE 12618226571624554976,HE 14036598123987136728,1,0,0,0,0]
def w5:Row:=(mix (HE 4326519970470961671) r4 (mix (HE 9774642398969608923) r3 (mix (HE 4030876845814753577) r2 (mix (HE 17876077472858899324) r1 (mix (HE 11180083526105613505) r0 zero)))))
def z5:Row:=(mix (HE 6495800652952691186) r4 (mix (HE 5203261959549697275) r3 (mix (HE 6413210533170211387) r2 (mix (HE 14440502688474309572) r1 (mix (HE 16865558013011156590) r0 zero)))))
private theorem Qv:∀ j,pull v5 top j=w5 j/\ pull v5 bot j=z5 j/\ pull v5 prev j=r5 j^2:=by
 rw[ct,cb,cp];decide+kernel
def v6:Col:=![HE 6287346482280375660,HE 11176945380438996641,1,0,0,0,0,0]
def w6:Row:=(mix (HE 15763897334858546825) r5 (mix (HE 4932487567127750845) r4 (mix (HE 14578651445336496199) r3 (mix (HE 14826905745256671780) r2 (mix (HE 5486748517262670429) r1 (mix (HE 6233129279179250887) r0 zero))))))
def z6:Row:=(mix (HE 1427175477471654276) r4 (mix (HE 17786933692052312661) r3 (mix (HE 15402226087617602162) r2 (mix (HE 9963541029481551991) r1 (mix (HE 10293325616689945882) r0 zero)))))
private theorem RK:∀ j,pull v6 top j=w6 j/\ pull v6 bot j=z6 j/\ pull v6 prev j=r6 j^2:=by
 rw[ct,cb,cp];decide+kernel
private theorem last:goal=(mix (HE 9272662394831689876) r6 (mix (HE 12345721153718639335) r5 (mix (HE 17865600908234715745) r4 (mix (HE 8648174043105880034) r3 (mix (HE 2937084805402960357) r2 (mix (HE 16174884314898441753) r1 (mix (HE 10831786027655493075) r0 zero))))))):=by funext i;fin_cases i<;>decide+kernel
theorem ban {a b:F} (ZI:Law η x a b) (h0:Van η x r0) (h1:Van η x (bot 7)):Van η x goal:=by
 rw[Pii] at h1
 have h2:=step ZI v2 w2 z2 r2 Q9 vn (vm (HE 15311761643798034483) h1 vn)
 have h3:=step ZI v3 w3 z3 r3 QL vn (vm (1) h1 vn)
 have h4:=step ZI v4 w4 z4 r4 Qn vn (vm (HE 9450521511658441364) h3 (vm (HE 10319565797646064699) h2 (vm (HE 4189427109146626880) h1 (vm (HE 2882462602436024747) h0 vn))))
 have h5:=step ZI v5 w5 z5 r5 Qv (vm (HE 4326519970470961671) h4 (vm (HE 9774642398969608923) h3 (vm (HE 4030876845814753577) h2 (vm (HE 17876077472858899324) h1 (vm (HE 11180083526105613505) h0 vn))))) (vm (HE 6495800652952691186) h4 (vm (HE 5203261959549697275) h3 (vm (HE 6413210533170211387) h2 (vm (HE 14440502688474309572) h1 (vm (HE 16865558013011156590) h0 vn)))))
 have h6:=step ZI v6 w6 z6 r6 RK (vm (HE 15763897334858546825) h5 (vm (HE 4932487567127750845) h4 (vm (HE 14578651445336496199) h3 (vm (HE 14826905745256671780) h2 (vm (HE 5486748517262670429) h1 (vm (HE 6233129279179250887) h0 vn)))))) (vm (HE 1427175477471654276) h4 (vm (HE 17786933692052312661) h3 (vm (HE 15402226087617602162) h2 (vm (HE 9963541029481551991) h1 (vm (HE 10293325616689945882) h0 vn)))))
 rw[last]
 exact (vm (HE 9272662394831689876) h6 (vm (HE 12345721153718639335) h5 (vm (HE 17865600908234715745) h4 (vm (HE 8648174043105880034) h3 (vm (HE 2937084805402960357) h2 (vm (HE 16174884314898441753) h1 (vm (HE 10831786027655493075) h0 vn)))))))
end BkD
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace BkD
noncomputable section
def FV7 (a b c:F):Fin 7->F:=![1,a⁻¹,b*a⁻¹,1,a^256,b^256,c^256]
def Bit (η:BF64→+*F) (a b c:F):F[X]:=
 (linear η AAZ)^2+C b*linear η AAZ+C a*(linear η ABx)^2+C c*linear η ABx
def CDz (p:F[X]) (b:F):F[X]:=p^2+C b*p
private theorem cq (η:BF64→+*F) (a b c:F) (i:ℕ):
 (Bit η a b c).coeff (2^i)=η (pI (ucw.sq AAZ) i)+b*η (pI AAZ i)+
 a*η (pI (ucw.sq ABx) i)+c*η (pI ABx i):=by
 have eq (l:List BF64):(linear η l)^2=linear η (ucw.sq l):=by unfold linear;rw[lsq]
 simp only [Bit,coeff_add,coeff_C_mul,eq,uek]
theorem high (η:BF64→+*F) {a:F} (b c:F) (ha:a≠0) (i:Fin 8):
 ACD η (FV7 a b c) (top i)=a⁻¹*(Bit η a b c).coeff (2^(8+i.val)):=by
 have z:pI ABx (8+i.val)=0:=by revert i;decide+kernel
 rw[cq,z,map_zero]
 simp [ACD,Fin.sum_univ_succ,top,FV7]
 field_simp
 <;>ring
theorem low (η:BF64→+*F) (a b c:F) (i:Fin 8):
 ACD η (FV7 a b c) (bot i)=((Bit η a b c).coeff (2^i.val))^256:=by
 have plus (u v:F):(u+v)^256=u^256+v^256:=add_pow_char_pow _ _ 2 8
 rw[cq]
 simp only [plus,mul_pow]
 simp [ACD,Fin.sum_univ_succ,bot,FV7]
 <;>ring
private theorem M8 (p:F[X]) (i:ℕ):
 (p^256).coeff (2^(8+i))=(p.coeff (2^i))^256:=by
 rw[add_comm 8 i,pow_add]
 rw[show (256:ℕ)=2^8 by decide]
 rw[<-map_iterateFrobenius_expand 2,coeff_map,coeff_expand_mul (by positivity),iterateFrobenius_def]
private theorem Lx (p:F[X]) (i:Fin 8):
 (p^256).coeff (2^i.val)=0:=by
 by_contra ne
 rw[show (256:ℕ)=2^8 by decide] at ne
 obtain ⟨u,d,_⟩:=uiL p 8 _ ne
 have t:2^i.val<(256:ℕ):=by revert d ne;exact fun _ _=>Nat.pow_lt_pow_right (by decide) i.isLt
 have h:0<2^i.val:=by positivity
 omega
theorem AHX (η:BF64→+*F) (x:Fin 7->F) (i:Fin 7):
 ACD η (fun j=>x j^2) (prev i.succ)=
 (ACD η x (top i.castSucc)+ACD η x (bot i.castSucc))^2:=by
 simp only [ACD,prev,Fin.cases_succ,map_pow,map_add,add_pow_char _ _ 2,
   add_mul,Finset.sum_add_distrib,sum_pow_char,mul_pow]
theorem Dns (η:BF64→+*F) (p:F[X]) {a b c:F} (ha:a≠0)
 (dp:p.natDegree<=32)
 (eq:Bit η a b c=CDz p b+C a*(p^256)^2+C c*p^256):False:=by
 have dc:(CDz p b).natDegree<=64:=(natDegree_add_le _ _).trans
   (max_le (by rw[natDegree_pow];omega) (natDegree_mul_le.trans (by rw[natDegree_C];omega)))
 let α:=a⁻¹*c
 let β:=b^256
 let x:=FV7 a b c
 let t:=p^256
 have hw (i:Fin 8):ACD η x (top i)=(CDz t α).coeff (2^(8+i.val)):=by
   rw[high η b c ha,eq,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_eq_zero_of_natDegree_lt]
   . unfold CDz t α
     rw[coeff_add,coeff_C_mul,zero_add,mul_add,<-mul_assoc,inv_mul_cancel₀ ha,one_mul,mul_assoc]
   exact dc.trans_lt (lt_of_lt_of_le (by decide:64<(2:ℕ)^8) (Nat.pow_le_pow_right (by decide) (by omega)))
 have hq (i:Fin 8):(Bit η a b c).coeff (2^i.val)=(CDz p b).coeff (2^i.val):=by
   rw[eq,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,<-show (p^2)^256=(p^256)^2 by rw[<-pow_mul,<-pow_mul,Nat.mul_comm],Lx,Lx]
   simp
 have hz (i:Fin 8):ACD η x (bot i)=(CDz t β).coeff (2^(8+i.val)):=by
   have h:(CDz p b)^256=CDz t β:=by
     unfold t β CDz
     rw[show (p^2+C b*p)^256=(p^2)^256+(C b*p)^256 from add_pow_char_pow _ _ 2 8,
       mul_pow,<-map_pow,<-pow_mul,<-pow_mul,Nat.mul_comm]
   rw[low,hq,<-h,M8]
 have h1:Van η x (bot 7):=by
   unfold Van
   rw[low,hq,coeff_eq_zero_of_natDegree_lt (dc.trans_lt (by decide))]
   exact zero_pow (by decide)
 have pair (i:Fin 8):(α+β)*β*ACD η x (top i)+(α+β)*α*ACD η x (bot i)
    =((α+β)*((t^2).coeff (2^(8+i.val))))*(α+β):=by
   rw[hw,hz]
   unfold CDz
   rw[coeff_add,coeff_add,coeff_C_mul,coeff_C_mul]
   linear_combination (α+β)*β*α*(CharTwo.add_self_eq_zero (t.coeff (2^(8+i.val))))
 have ZI:Law η x ((α+β)*β) ((α+β)*α):=by
   intro i
   rw[pair]
   cases i using Fin.cases with
   | zero=>
     have h:(t^2).coeff (2^(8+(0:Fin 8).val))=0:=by
       rw[show t^2=(p^2)^256 by unfold t;rw[<-pow_mul,<-pow_mul,Nat.mul_comm],M8]
       have k:(p^2).coeff (2^(0:Fin 8).val)=0:=by
         by_contra h
         obtain ⟨v,d,_⟩:=uiL p 1 1 h
         omega
       rw[k,zero_pow (by decide)]
     rw[h];simp[ACD,prev]
   | succ i=>
     rw[AHX,hw,hz]
     have sq:(t^2).coeff (2^(8+i.succ.val))=(t.coeff (2^(8+i.castSucc.val)))^2:=by
       rw[show 8+i.succ.val=8+i.castSucc.val+1 by rfl,pow_succ (2:ℕ) (8+i.castSucc.val)]
       rw[<-map_frobenius_expand 2,coeff_map,coeff_expand_mul (by decide),frobenius_def]
     rw[sq]
     unfold CDz
     rw[coeff_add,coeff_add,coeff_C_mul,coeff_C_mul]
     have d:=CharTwo.add_self_eq_zero ((t^2).coeff (2^(8+i.castSucc.val)))
     rw[add_add_add_comm,d,zero_add,<-add_mul,mul_pow]
     ring
 have h0:Van η x r0:=by
   simp[Van,ACD,Fin.sum_univ_succ,x,FV7,r0,CharTwo.add_self_eq_zero]
 have f:=ban ZI h0 h1
 simp[Van,ACD,Fin.sum_univ_succ,x,FV7,goal] at f
end
end BkD
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace BkD
variable {R U:F[X]} {G:Finset F}
theorem dense (hr:R.natDegree=8192) (hu:U.natDegree=8192)
 (z:∀ x∈G,R.eval x=0/\ U.eval x=0) (Qm:64<G.card)
 {a b c d:F[X]} (da:a.natDegree=0) (db:b.natDegree=0) (dc:c.natDegree=0)
 (dd:d.natDegree=0) (K4:udn (d*R^2+b*R+a*U^2+c*U)):
 d*R^2+b*R+a*U^2+c*U=0:=by
 obtain ⟨t,eq⟩:=K4
 have e:(t^256).natDegree<=16384:=by
   rw[<-eq]
   have er:=natDegree_pow R 2
   have eu:=natDegree_pow U 2
   refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans (by omega)))
   refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans (by omega)))
   exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega))
     (natDegree_mul_le.trans (by omega)))
 rw[natDegree_pow] at e
 have t0:t=0:=by
   apply Dzu t G (by omega)
   intro x hx
   obtain ⟨r,u⟩:=z x hx
   have k:=congrArg (eval x) eq
   simpa[r,u] using k.symm
 rw[eq,t0,zero_pow (by decide)]
theorem IvU (hr:R.natDegree=8192) (hu:U.natDegree=8192)
 (z:∀ x∈G,R.eval x=0/\ U.eval x=0) (Qm:64<G.card)
 {a c:F[X]} (da:a.natDegree=0) (dc:c.natDegree=0) (an:a≠0)
 (K4:udn (R+a*U^2+c*U)):False:=by
 have e:=dense hr hu z Qm da natDegree_one dc natDegree_zero (by simpa using K4)
 simp only[zero_mul,one_mul,zero_add] at e
 have un:U≠0:=by intro h;rw[h,natDegree_zero] at hu;omega
 have h:=natDegree_mul an (pow_ne_zero 2 un)
 rw[natDegree_pow] at h
 have k:=natDegree_mul_le (p:=c) (q:=U)
 have r:=congrArg natDegree e
 rw[natDegree_add_eq_left_of_natDegree_lt (lt_of_le_of_lt k (by
    rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega)),
    natDegree_add_eq_right_of_natDegree_lt (by omega),natDegree_zero] at r
 omega
theorem ImF (η:BF64→+*F) (p:F[X]) (dp:p.natDegree=32)
 (r:R=linear η AAZ+p) (u:U=linear η ABx+p^256)
 (hr:R.natDegree=8192) (hu:U.natDegree=8192)
 (z:∀ x∈G,R.eval x=0/\ U.eval x=0) (Qm:64<G.card)
 {a b c:F[X]} (da:a.natDegree=0) (db:b.natDegree=0) (dc:c.natDegree=0)
 (K4:udn (R^2+b*R+a*U^2+c*U)):False:=by
 have e:=dense hr hu z Qm da db dc natDegree_one (by simpa using K4)
 rw[one_mul] at e
 have an:a≠0:=by
   intro h
   rw[h,zero_mul,add_zero] at e
   have d:=natDegree_pow R 2
   have m:=natDegree_mul_le (p:=b) (q:=R)
   have k:=natDegree_mul_le (p:=c) (q:=U)
   have r0:=congrArg natDegree e
   rw[natDegree_add_eq_left_of_natDegree_lt (lt_of_le_of_lt k (by
      rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega)),
      natDegree_add_eq_left_of_natDegree_lt (by omega),natDegree_zero] at r0
   omega
 rw[eq_C_of_natDegree_eq_zero da] at an
 apply Dns η p (a:=a.coeff 0) (b:=b.coeff 0) (c:=c.coeff 0) (fun h=>an (by rw[h,map_zero])) dp.le
 rw[r,u,eq_C_of_natDegree_eq_zero da,eq_C_of_natDegree_eq_zero db,eq_C_of_natDegree_eq_zero dc,
   add_pow_char _ _ 2,add_pow_char _ _ 2] at e
 unfold Bit CDz
 apply sub_eq_zero.mp
 rw[CharTwo.sub_eq_add]
 linear_combination e
end BkD
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
variable {L T N M U V W P Q R S E J K:F[X]} {i j k w:ℕ}
private theorem LR {Age d g c j k p:F[X]} (hd:Ac9 d) (hg:Ac9 g) (hj:Ac9 j)
 (hc:udn c) (hk:udn k) (ll:L^2=T+j*L+k) (uu:U=L+p^256) (e:Age=d*L+g*T+c):
 udn (Age+g*U^2+(d-g*j)*U):=by
 have hp:udn (p^256):=⟨p,rfl⟩
 have eq:Age+g*U^2+(d-g*j)*U=c+g*k+g*(p^256*p^256)+(d-g*j)*p^256:=by
   rw[uu,add_pow_char _ _ 2,ll,e]
   linear_combination CharTwo.add_self_eq_zero (d*L+g*T)
 rw[eq]
 exact u2Q (u2Q (u2Q hc (Avy hg.p hk)) (Avy hg.p (Avy hp hp)))
   (Avy (DQj hd hg hj).p hp)
theorem OsW [IsAlgClosed F] (η:BF64→+*F) (p:F[X]) (dp:p.natDegree=32)
 {G:Finset F} (z:∀ x∈G,(linear η AAZ+p).eval x=0/\ (linear η ABx+p^256).eval x=0) (Qm:64<G.card):
 C6y 1 (linear η AAZ+p) (linear η ABx):=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,H,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=CUO η
  let L:=linear η ABx
  let R:=linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  have data:B9A L T N j k m n:=⟨dl,dt,dn,by rw[ej,natDegree_C],by rw[em,natDegree_C],
    by rw[en0,natDegree_C],pj,pk,pm,pn,ll,by rw[et,add_zero] at tt;exact tt⟩
  let U:=L+p^256
  have hu:U.natDegree=8192:=by
    unfold U
    rw[natDegree_add_eq_right_of_natDegree_lt (by rw[natDegree_pow];omega),natDegree_pow];omega
  have hr:R.natDegree=8192:=by
    have hd:=udv η AAZ 13 unA.1 unA.2
    unfold R
    rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
  have dj:j.natDegree=0:=by rw[ej,natDegree_C]
  let V:=ALt+p
  have rv:R=V+(a*L+b*T+c)*1:=by unfold R V L;rw[rr];ring
  have vd:0<V.natDegree:=by
    by_contra! q
    have q0:V.natDegree=0:=by omega
    apply BkD.IvU hr hu z Qm db (DQj ⟨pa,da⟩ ⟨pb,db⟩ ⟨pj,dj⟩).d bn
    apply LR ⟨pa,da⟩ ⟨pb,db⟩ ⟨pj,dj⟩ (u2Q (u6g q0) pc) pk ll (p:=p) (L:=L) rfl
    linear_combination rv
  have vn:V≠0:=by intro vz;rw[vz,natDegree_zero] at vd;omega
  have dv:V.natDegree<=32:=(natDegree_add_le _ _).trans (by omega)
  let AT4:=W₀+p^2-H*p
  have dw:AT4.natDegree<=64:=(natDegree_sub_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (by rw[natDegree_pow];omega))
    (natDegree_mul_le.trans (by omega)))
  obtain ⟨A,dA,la,na,_⟩:=CWv AT4 T (by omega)
  obtain ⟨B,dB,lb,nb,_⟩:=CWv (AT4-A*T) V vd
  let W:=AT4-A*T-B*V
  have dw1:W.natDegree<64:=lb.trans_lt (by omega)
  change W.natDegree≠V.natDegree at nb
  have rw0:R^2=W+(H+B)*(V*1)+(d*L+(g+A)*T+u)*1^2:=by
    unfold R L W AT4 V
    rw[add_pow_char _ _ 2,ss]
    ring
  have ph':udn (H+B):=u2Q ph (u6g dB)
  have pg':udn (g+A):=u2Q pg (u6g dA)
  have dh':(H+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  have dg':(g+A).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
  have wd:0<W.natDegree:=by
    by_contra! q
    have q0:W.natDegree=0:=by omega
    have hd:=DQj ⟨pd,dd⟩ ⟨ph',dh'⟩ ⟨pa,da⟩
    have hg:=DQj ⟨pg',dg'⟩ ⟨ph',dh'⟩ ⟨pb,db⟩
    apply BkD.ImF η p dp (R:=R) (U:=U) rfl rfl hr hu z Qm hg.d dh' (DQj hd hg ⟨pj,dj⟩).d
    have hx:udn (W+u-(H+B)*c):=by
      rw[CharTwo.sub_eq_add]
      exact u2Q (u2Q (u6g q0) pu) (Avy ph' pc)
    apply LR hd hg ⟨pj,dj⟩ hx pk ll (p:=p) (L:=L) rfl
    rw[<-CharTwo.sub_eq_add (R^2)]
    linear_combination rw0 -(H+B)*rv
  have wn:W≠0:=by intro wz;rw[wz,natDegree_zero] at wd;omega
  have en:(1:F[X])≠0:=one_ne_zero
  have e1:(1:F[X]).natDegree=0:=natDegree_one
  intro A B C D G H I J K M P Q rel
  obtain ⟨px,hx⟩:=BfT A D I M dl dt pj pk ll
  obtain ⟨py,hy⟩:=BfT B G J P dl dt pj pk ll
  obtain ⟨pz,hz⟩:=BfT C H K Q dl dt pj pk ll
  obtain ⟨x0,y0,z0⟩:=B9N data ⟨pa,da⟩ ⟨pb,db⟩ ⟨pd,dd⟩ ⟨pg',dg'⟩ ⟨ph',dh'⟩ pc pu
    en vn wn (by omega) (by omega) (by omega) (by omega) (by omega) rv rw0 px py pz
    (by unfold R L;linear_combination rel)
  obtain ⟨aa,dd,ii,mm⟩:=hx x0
  obtain ⟨bb,gg,jj,pp⟩:=hy y0
  obtain ⟨cc,hh,kk,qq⟩:=hz z0
  exact ⟨aa,bb,cc,dd,gg,hh,ii,jj,kk,mm,pp,qq⟩
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {G:Finset F} {p:F[X]}
private theorem N2 {E R L T:F[X]} (en:E≠0) (eq:T=E*R)
    (q:C6y 1 R L):C6y E T L:=by
  intro A B C D G H I J K M P Q rel
  apply q
  apply mul_left_cancel₀ (pow_ne_zero 2 en)
  rw[mul_zero]
  rw[eq] at rel
  linear_combination rel
theorem OsX [IsAlgClosed F] (η:BF64→+*F)
    (f:Frame S 256 8192 (linear η AAZ) (linear η ABx) p)
    (rt:A0L S G) (de:S.e.natDegree=0) (dp:p.natDegree=32):
    2816*G.card<=4194304+790*S.U.natDegree:=by
  by_cases small:G.card<=64
  . omega
  let k:=S.e.coeff 0
  have ek:S.e=C k:=eq_C_of_natDegree_eq_zero de
  have kn:k≠0:=by intro h;apply f.en;rw[ek,h,map_zero]
  let q:=C k⁻¹*p
  have dq:q.natDegree=32:=by
    have pn:p≠0:=by intro h;rw[h,natDegree_zero] at dp;omega
    unfold q
    rw[natDegree_mul (C_ne_zero.mpr (inv_ne_zero kn)) pn,natDegree_C,zero_add,dp]
  have eq:S.e*q=p:=by unfold q;rw[ek,<-mul_assoc,<-map_mul,mul_inv_cancel₀ kn,map_one,one_mul]
  have j:S.J=S.e*(linear η AAZ+q):=by rw[f.ej,mul_add,eq,mul_comm]
  have u:S.U=S.e^256*(linear η ABx+q^256):=by
    rw[f.eu,f.len,mul_add,<-mul_pow,eq,mul_comm]
  have N0:∀ x∈G,(linear η AAZ+q).eval x=0/\ (linear η ABx+q^256).eval x=0:=by
    intro x h
    obtain ⟨a,b,c⟩:=rt x h
    rw[j,eval_mul] at a
    rw[u,eval_mul,eval_pow] at b
    exact ⟨(mul_eq_zero.mp a).resolve_left c,(mul_eq_zero.mp b).resolve_left (pow_ne_zero _ c)⟩
  have ind:=N2 f.en (show S.e*linear η AAZ+p=S.e*(linear η AAZ+q) by rw[mul_add,eq])
     (OsW η q dq N0 (by omega))
  have b:=sm.Fos f rt (udv η AAZ 13 unA.1 unA.2) ind
  omega
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace Elim
abbrev Vec:=List BF64
def ev (η:BF64→+*F) (x:F):Vec->F
 | []=>0
 | a::r=>η a+x*ev η x r
def sqr:Vec->Vec
 | []=>[]
 | a::r=>a^2::0::sqr r
def DUL:Vec->Vec->Vec
 | [],_=>[]
 | a::r,b=>plus (scale a b) (0::DUL r b)
def D5H (v:Vec):Bool:=v.all (fun a=>decide (a=0))
variable (η:BF64→+*F) (x:F)
theorem ep (v w:Vec):ev η x (plus v w)=ev η x v+ev η x w:=by
 induction v generalizing w with
 | nil=>simp[plus,ev]
 | cons a r ih=>
   cases w with
   | nil=>simp[plus,ev]
   | cons b t=>simp only[plus,ev,map_add,ih];ring
theorem es (v:Vec):ev η x (sqr v)=(ev η x v)^2:=by
 induction v with
 | nil=>simp[sqr,ev]
 | cons a r ih=>rw[sqr,ev,ev,ev,ih,add_pow_char _ _ 2,map_pow,map_zero];ring
theorem ec (a:BF64) (v:Vec):ev η x (scale a v)=η a*ev η x v:=by
 induction v with
 | nil=>simp[scale,ev]
 | cons b r ih=>
   rw[show scale a (b::r)=a*b::scale a r by simp only[scale,List.map_cons,FastBF64.BR7],ev,ev,ih,map_mul]
   ring
theorem em (u v:Vec):ev η x (DUL u v)=ev η x u*ev η x v:=by
 induction u with
 | nil=>simp[DUL,ev]
 | cons a r ih=>rw[DUL,ep,ec,ev,ev,ih,map_zero];ring
theorem ez {v:Vec} (h:D5H v):ev η x v=0:=by
 simp only[D5H,List.all_eq_true,decide_eq_true_eq] at h
 induction v with
 | nil=>rfl
 | cons b r ih=>
   rw[ev,h b (by simp),map_zero,ih (fun i hi=>h i (List.mem_cons_of_mem _ hi)),mul_zero,add_zero]
def z (i:ℕ):Vec:=[pI Aen i,pI Akt i+AdA*pI Aen i]
def α:BF64:=HE 13314419174675038603
def β:BF64:=HE 17020920402517488704
theorem alpha:α^256=pI AAZ 11:=by decide+kernel
theorem beta:β^256=pI AAZ 12:=by decide+kernel
def r:Vec:=plus (z 3) (scale α (z 5))
def t:Vec:=plus (z 4) (scale β (z 5))
def fg:Vec:=plus (0::DUL (sqr (sqr r)) (sqr (z 5)))
   (DUL (sqr (sqr t)) (plus (z 5) (0::sqr (z 4))))
def f:Vec:=[HE 11346868554655849000,HE 3138296750543620982,HE 0,HE 6199149892957755342,HE 12056675261862855150,HE 10024674650759863592,HE 0,HE 16836217981794593351]
theorem O0q:D5H (plus f fg):=by decide+kernel
theorem O3r:D5H (plus (z 0) [HE 8726280712008958303,HE 10252574643084624610]):=by decide+kernel
private theorem red {u v w:Vec} {i:ℕ}
 (chk:D5H (plus (plus v (DUL u f)) (plus (z i) (0::sqr w)))) (h:ev η x f=0):
 ev η x v=ev η x (z i)+x*(ev η x w)^2:=by
 have d:=ez η x chk
 rw[ep,ep,em,h,mul_zero,add_zero,ep,ev,map_zero,zero_add,es] at d
 rw[eq_neg_of_add_eq_zero_left d,CharTwo.neg_eq]
def a0:Vec:=[HE 8726280712008958303,HE 10252574643084624610]
def a1:Vec:=[HE 11029343062314147498,HE 5245314068154115556,HE 0,HE 15499617030186336069]
def u1:Vec:=[]
theorem Pim:D5H (plus (plus a1 (DUL u1 f)) (plus (z 1) (0::sqr a0))):=by decide+kernel
def a2:Vec:=[HE 14566194375766837988,HE 14353192328155380157,HE 0,HE 6666150615656624097,HE 5092882929787356589,HE 10041853301581023926]
def u2:Vec:=[HE 15242345409400811803]
theorem Pio:D5H (plus (plus a2 (DUL u2 f)) (plus (z 2) (0::sqr a1))):=by decide+kernel
def a3:Vec:=[HE 9465607977862344585,HE 3041061107465868388,HE 13138253229852315967,HE 2550311920538294457,HE 10851470629109189845,HE 9206441380615366845,HE 16531617194723769353]
def u3:Vec:=[HE 10181814080080098728,HE 14873471064124917523,HE 10495536163749133355,HE 0,HE 16655461878616998719]
theorem Pip:D5H (plus (plus a3 (DUL u3 f)) (plus (z 3) (0::sqr a2))):=by decide+kernel
def a4:Vec:=[HE 9821817716877884645,HE 4844898860082841174,HE 1951632723550447697,HE 16271670222403117335,HE 665314345238959300,HE 4762286677367334797,HE 8162367960110972270]
def u4:Vec:=[HE 10804809850650643234,HE 2692053051636127729,HE 12649959219024377722,HE 8916286020161046660,HE 2869943060401593278,HE 0,HE 5721355089295167514]
theorem Piq:D5H (plus (plus a4 (DUL u4 f)) (plus (z 4) (0::sqr a3))):=by decide+kernel
def a5:Vec:=[HE 16342805661755284630,HE 3272489587242780963,HE 6597942195622639130,HE 12826028654279012923,HE 11063865456894469236,HE 733823289905067836,HE 288850755124705676]
def u5:Vec:=[HE 16817698150025244710,HE 6668318957676842597,HE 13224766893891585911,HE 124500665701634791,HE 7777989542879747096,HE 0,HE 4283517003737967172]
theorem Pir:D5H (plus (plus a5 (DUL u5 f)) (plus (z 5) (0::sqr a4))):=by decide+kernel
def m:Vec:=[HE 2290629581739947407,HE 16611862385638159754,HE 4165177334956671166,HE 17076767907143668941,HE 5017847966579859066,HE 13532636612036357040]
def n:Vec:=[HE 5019503129941332491,HE 11838479376263328938,HE 5544316767606347576,HE 4770839473403397068,HE 5408509969798524044,HE 3040347724295155036,HE 9480457945572783086]
theorem inverse:D5H (plus [1] (plus (DUL m f) (DUL n a5))):=by decide+kernel
theorem impossible {q₀ DAU CZ0 q₃ q₄:F}
 (e0:q₀=ev η x (z 0))
 (e1:DAU=ev η x (z 1)+x*q₀^2)
 (e2:CZ0=ev η x (z 2)+x*DAU^2)
 (e3:q₃=ev η x (z 3)+x*CZ0^2)
 (e4:q₄=ev η x (z 4)+x*q₃^2)
 (e5:0=ev η x (z 5)+x*q₄^2)
 (kill:ev η x fg=0):False:=by
 have h:=ez η x O0q
 rw[ep,kill,add_zero] at h
 have p0:ev η x a0=q₀:=by
   have d:=ez η x O3r
   rw[ep] at d
   exact (eq_neg_of_add_eq_zero_right d).trans (by rw[CharTwo.neg_eq,e0])
 have p1:=red η x Pim h
 rw[p0,<-e1] at p1
 have p2:=red η x Pio h
 rw[p1,<-e2] at p2
 have p3:=red η x Pip h
 rw[p2,<-e3] at p3
 have p4:=red η x Piq h
 rw[p3,<-e4] at p4
 have p5:=red η x Pir h
 rw[p4,<-e5] at p5
 have d:=ez η x inverse
 rw[ep,ep,em,em,h,p5,ev,ev,map_one,mul_zero,mul_zero,mul_zero,add_zero,add_zero,add_zero] at d
 exact one_ne_zero d
end Elim
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace Elim
theorem nonzero (η:BF64→+*F) (x:F) {q₀ DAU CZ0 q₃ q₄:F}
 (e0:q₀=ev η x (z 0))
 (e1:DAU=ev η x (z 1)+x*q₀^2)
 (e2:CZ0=ev η x (z 2)+x*DAU^2)
 (e3:q₃=ev η x (z 3)+x*CZ0^2)
 (e4:q₄=ev η x (z 4)+x*q₃^2)
 (e5:0=ev η x (z 5)+x*q₄^2):
 (η α*q₄+η β*q₃)*q₄^2+(CZ0^2*q₄+q₃^2*q₃)≠0:=by
 intro h
 have v5:ev η x (z 5)=x*q₄^2:=by rw[eq_neg_of_add_eq_zero_left e5.symm,CharTwo.neg_eq]
 have v4:ev η x (z 4)=q₄+x*q₃^2:=by rw[e4,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have v3:ev η x (z 3)=q₃+x*CZ0^2:=by rw[e3,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have k:ev η x r*q₄+ev η x t*q₃=0:=by
   rw[r,t,ep,ep,ec,ec,v3,v4,v5]
   linear_combination x*h+CharTwo.add_self_eq_zero (q₃*q₄)
 have e:ev η x r*q₄=ev η x t*q₃:=by rw[eq_neg_of_add_eq_zero_left k,CharTwo.neg_eq]
 apply impossible η x e0 e1 e2 e3 e4 e5
 rw[fg,ep,ev,map_zero,zero_add,em,em,ep,ev,map_zero,zero_add,es,es,es,es,es,es,v5,v4,add_pow_char _ _ 2]
 have d:ev η x r^4*q₄^4+ev η x t^4*q₃^4=0:=by
   rw[<-mul_pow,<-mul_pow,e,CharTwo.add_self_eq_zero]
 linear_combination x^3*d+(x*ev η x t^4)*CharTwo.add_self_eq_zero (q₄^2)
end Elim
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace Elim
private theorem csq (p:F[X]) (n:ℕ):
 (p^2).coeff (2^(n+1))=(p.coeff (2^n))^2:=by
 rw[pow_succ (2:ℕ) n,<-map_frobenius_expand 2,coeff_map,coeff_expand_mul (by decide),frobenius_def]
theorem Omr (η:BF64→+*F) (Q:F[X]) (b d:F)
 (dp:Q.natDegree=16)
 (OJ:linear η Akt+Q^2-C (η AdA)*Q-C b*(linear η Aen+Q)-C d=0):
 ATk Q/\
 (η α*Q.coeff 16+η β*Q.coeff 8)*Q.coeff 16^2+
 (Q.coeff 4^2*Q.coeff 16+Q.coeff 8^2*Q.coeff 8)≠0:=by
 have h (i:ℕ) (hi:0< i):
   (η AdA+b)*Q.coeff i=(linear η Akt).coeff i+(Q^2).coeff i+b*(linear η Aen).coeff i:=by
   have e:=congrArg (fun f:F[X]=>f.coeff i) OJ
   rw[coeff_sub,coeff_sub,coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul,coeff_add,
      coeff_C,if_neg (by omega),coeff_zero] at e
   linear_combination -e -CharTwo.add_self_eq_zero (b*(linear η Aen).coeff i)
 have zz:(Q^2).coeff 1=0:=by
   by_contra ne
   obtain ⟨t,j,_⟩:=uiL Q 1 1 ne
   omega
 have hn:η AdA+b≠0:=by
   intro t
   have r:=h (2^0) (by decide)
   rw[t,zero_mul,uek,uek,show (2:ℕ)^0=1 by decide,zz,add_zero] at r
   rw[eq_neg_of_add_eq_zero_right t,CharTwo.neg_eq,<-map_mul,<-map_add] at r
   exact (map_ne_zero η).mpr (by decide+kernel) r.symm
 constructor
 . intro i
   induction i using Nat.strong_induction_on with
   | ind i ih=>
     intro hi nq
     by_contra ne
     have a:(linear η Akt).coeff i=0:=by by_contra j;exact ne (ueW η Akt i hi j)
     have c:(linear η Aen).coeff i=0:=by by_contra j;exact ne (ueW η Aen i hi j)
     have e:=h i hi
     rw[a,c,mul_zero,zero_add,add_zero] at e
     obtain ⟨t,j,u⟩:=uiL Q 1 i (by rw[<-show (η AdA+b)*Q.coeff i=(Q^(2^1)).coeff i from e];exact mul_ne_zero hn nq)
     obtain ⟨n,g⟩:=ih t (by omega) (by omega) u
     exact ne ⟨n+1,by rw[j,g,pow_add]⟩
 let x:=(η AdA+b)⁻¹
 have e (i:ℕ):Q.coeff (2^i)=ev η x (z i)+x*(Q^2).coeff (2^i):=by
   have p:=h (2^i) (by positivity)
   rw[uek,uek] at p
   have h0:(η AdA+b)*x=1:=mul_inv_cancel₀ hn
   rw[z,ev,ev,ev,map_add,map_mul,mul_zero,add_zero]
   apply mul_left_cancel₀ hn
   rw[p,mul_add,mul_add,<-mul_assoc,<-mul_assoc (η AdA+b) x,h0]
   linear_combination -CharTwo.add_self_eq_zero (η AdA*η (pI Aen i))
 have e0:=e 0
 rw[show (2:ℕ)^0=1 by decide,zz,mul_zero,add_zero] at e0
 have es (i:ℕ):Q.coeff (2^(i+1))=ev η x (z (i+1))+x*Q.coeff (2^i)^2:=by rw[e,csq]
 have e5:=es 4
 rw[coeff_eq_zero_of_natDegree_lt (by rw[dp];decide)] at e5
 exact nonzero η x e0 (es 0) (es 1) (es 2) (es 3) e5
end Elim
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace Elim
private theorem CML {p:F[X]} (a:F) (h:ATk p):ATk (C a*p):=by
 intro i hi nz
 rw[coeff_C_mul] at nz
 exact h i hi (right_ne_zero_of_mul nz)
private theorem Q0 {p:F[X]} (sp:ATk p) (le:p.natDegree<=8192)
 (hi:p.coeff 8192=0) (mid:p.coeff 4096=0) (lo:p.coeff 2048≠0):
 p.natDegree=2048:=by
 have low:=le_natDegree_of_ne_zero lo
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at low;omega
 have hn:p.coeff p.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr pn
 obtain ⟨k,hk⟩:=sp p.natDegree (by omega) hn
 by_cases h:k<=11
 . have:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) h
   omega
 by_cases t:14<=k
 . have:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) t;omega
 rcases (show k=12 \/k=13 by omega) with rfl|rfl
 . exact False.elim (hn (by rw[hk];exact mid))
 exact False.elim (hn (by rw[hk];exact hi))
private theorem O0 (η:BF64→+*F) (m n t:F)
 (nz:(η α*t+η β*n)*t^2+(m^2*t+n^2*n)≠0):
 let a:=t^256
 let b:=η (pI AAZ 12)*a^2+(n^256)^2
 a^3*η (pI AAZ 11)+a*(m^256)^2+b*n^256≠0:=by
 intro a b
 have eq (u v:F):(u+v)^256=u^256+v^256:=add_pow_char_pow _ _ 2 8
 have h:=pow_ne_zero 256 nz
 simp only [eq,mul_pow,<-map_pow,alpha,beta] at h
 have e (p:F):(p^2)^256=(p^256)^2:=by rw[<-pow_mul,<-pow_mul,Nat.mul_comm]
 rw[e,e,e] at h
 convert h using 1
 unfold b a
 ring
private theorem Ln (Q:F[X]) (n:ℕ):
 (Q^256).coeff (2^(n+8))=(Q.coeff (2^n))^256:=by
 rw[pow_add,show (256:ℕ)=2^8 by decide,<-map_iterateFrobenius_expand 2,coeff_map,
   coeff_expand_mul (by positivity),iterateFrobenius_def]
private theorem Mx (Q:F[X]) (n:ℕ):
 ((Q^256)^2).coeff (2^(n+8+1))=((Q.coeff (2^n))^256)^2:=by
 rw[pow_succ (2:ℕ) (n+8),<-map_frobenius_expand 2,coeff_map,coeff_expand_mul (by decide),
    frobenius_def,Ln]
theorem Osx (η:BF64→+*F) (Q:F[X]) (b d:F)
 (dp:Q.natDegree=16)
 (OJ:linear η Akt+Q^2-C (η AdA)*Q-C b*(linear η Aen+Q)-C d=0):
 ∃ a g u:F,(C a*linear η AAZ+C g*(Q^256)^2+C u*Q^256).natDegree=2048:=by
 obtain ⟨sp,nz⟩:=Omr η Q b d dp OJ
 let a:=(Q.coeff 16)^256
 let l:=η (pI AAZ 12)*a^2+((Q.coeff 8)^256)^2
 refine ⟨a^3,a,l,?_⟩
 have N7:ATk (Q^256):=by rw[show (256:ℕ)=2^8 by decide];exact sp.ASe 8
 have s2:ATk ((Q^256)^2):=N7.ASe 1
 have hd:=(udv η AAZ 13 unA.1 unA.2)
 have qd:(Q^256).natDegree=4096:=by rw[natDegree_pow,dp]
 have dd:((Q^256)^2).natDegree=8192:=by rw[natDegree_pow,qd]
 apply Q0 (((CML (a^3) (ueW η AAZ)).add (CML a s2)).add (CML l N7))
 . refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans (by rw[natDegree_C];omega)))
   exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by rw[natDegree_C];omega))
    (natDegree_mul_le.trans (by rw[natDegree_C];omega)))
 . rw[coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (qd.trans_lt (by decide:4096<8192))]
   rw[show (8192:ℕ)=2^13 by decide,uek,show pI AAZ 13=1 by decide+kernel,map_one,
      show (13:ℕ)=4+8+1 by decide,Mx]
   rw[mul_zero,add_zero,mul_one]
   change a^3+a*a^2=0
   rw[pow_succ' a 2,CharTwo.add_self_eq_zero]
 . rw[coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,show (4096:ℕ)=2^12 by decide,uek]
   rw[show (12:ℕ)=4+8 by decide,Ln,show (4:ℕ)+8=3+8+1 by decide,Mx]
   change a^3*η (pI AAZ 12)+a*((Q.coeff 8)^256)^2+l*a=0
   rw[show a^3*η (pI AAZ 12)+a*((Q.coeff 8)^256)^2=l*a by unfold l;ring,
      CharTwo.add_self_eq_zero]
 . rw[coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,show (2048:ℕ)=2^11 by decide,uek]
   rw[show (11:ℕ)=3+8 by decide,Ln,show (3:ℕ)+8=2+8+1 by decide,Mx]
   exact O0 η (Q.coeff 4) (Q.coeff 8) (Q.coeff 16) nz
end Elim
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
def HmD (η:BF64→+*F) (e p:F[X]):Prop:=
 ∃ Q R:F[X],R.natDegree<e.natDegree/\ R+e*Q=p/\
 ∃ a g u:F,(C a*linear η AAZ+C g*(Q^256)^2+C u*Q^256).natDegree=2048
private theorem PR (η:BF64→+*F) {e p B J:F[X]}
    (he:0<e.natDegree) (en:e≠0) (O1:p.natDegree=e.natDegree+16)
    (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η Aen+p)
    (w:W=e^2*linear η Akt+p^2-C (η AdA)*p*e-B*(V*e)-J*e^2)
    (low:W.natDegree<2*e.natDegree):HmD η e p:=by
  obtain ⟨U,R,rl,eq⟩:=Dgq e p he
  have du:U.natDegree=16:=by
    have a:(e*U).natDegree=e.natDegree+16:=by
      have l:=natDegree_add_le R (e*U)
      rw[eq] at l
      have Cfp:R.natDegree<(e*U).natDegree:=by omega
      rw[<-eq,natDegree_add_eq_right_of_natDegree_lt Cfp] at O1
      exact O1
    have un:U≠0:=by intro t;rw[t,mul_zero,natDegree_zero] at a;omega
    rw[natDegree_mul en un] at a
    omega
  refine ⟨U,R,rl,eq,?_⟩
  let H:=C (η AdA)+B
  let P:=linear η Akt+U^2-C (η AdA)*U-B*(linear η Aen+U)-J
  have id:W=e^2*P+(R^2-H*R*e):=by
    rw[w,v,<-eq,add_pow_char _ _ 2];unfold H P;ring
  have dh:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
  have dv:(R^2-H*R*e).natDegree<2*e.natDegree:=by
    have dn:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [natDegree_pow]
    omega
  have pz:P=0:=by
    by_contra hp
    have d:=natDegree_mul (pow_ne_zero 2 en) hp
    rw[natDegree_pow] at d
    rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at low
    omega
  unfold P at pz
  rw[eq_C_of_natDegree_eq_zero b,eq_C_of_natDegree_eq_zero j] at pz
  exact Elim.Osx η U _ _ du pz
theorem O1C [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e≠0)
    (he:0<e.natDegree)
    (O1:p.natDegree=e.natDegree+16):
    FGK e (e*linear η AAZ+p) (linear η ABx) \/HmD η e p:=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,H,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=CUO η
  let L:=linear η ABx
  let R:=e*linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  have data:B9A L T N j k m n:=⟨dl,dt,dn,by rw[ej,natDegree_C],by rw[em,natDegree_C],
    by rw[en0,natDegree_C],pj,pk,pm,pn,ll,by rw[et,add_zero] at tt;exact tt⟩
  have e2:=natDegree_pow e 2
  let V:=e*ALt+p
  have nz:ALt≠0:=by intro z;rw [z,natDegree_zero] at dv0;omega
  have dv:V.natDegree=e.natDegree+32:=by
    have k:=natDegree_mul en nz
    unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]
    omega
  have vn:V≠0:=by intro z;rw[z,natDegree_zero] at dv;omega
  let AT4:=e^2*W₀+p^2-H*p*e
  have ds:AT4.natDegree<=2*e.natDegree+32:=by
    unfold AT4
    have:=natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  have dve:=natDegree_mul vn en
  obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=D9G AT4 (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=AT4-B*(V*e)-J*e^2
  have nw:W.natDegree<=2*e.natDegree+32:=lw.trans ds
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have pv:V=e*linear η Aen+p:=by rw[<-eV]
  have pw:W=e^2*linear η Akt+p^2-C (η AdA)*p*e-B*(V*e)-J*e^2:=by
    rw[<-eW,<-eh]
  by_cases low:W.natDegree<2*e.natDegree
  . exact .inr (PR η he en O1 dB dJ V W pv pw low)
  left
  have wn:W≠0:=by intro wz;rw[wz,natDegree_zero] at low;omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold V L R
    rw[rr]
    ring
  have rw0:R^2=W+(H+B)*(V*e)+(d*L+g*T+(u+J))*e^2:=by
    unfold W AT4 V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have ph':udn (H+B):=u2Q ph (u6g dB)
  have pu':udn (u+J):=u2Q pu (u6g dJ)
  have dh':(H+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  obtain ⟨δ,Axq⟩:=LRy η en vn wn dv O1.le pv eN (by omega) (by omega) (by omega)
  intro t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 Sr Yk VG Ry oT XH rel
  obtain ⟨p0,h0⟩:=BfT t0 t4 t8 VG dl dt pj pk ll
  obtain ⟨p1,h1⟩:=BfT t1 t5 t9 Ry dl dt pj pk ll
  obtain ⟨p2,h2⟩:=BfT t2 t6 Sr oT dl dt pj pk ll
  obtain ⟨p3,h3⟩:=BfT t3 t7 Yk XH dl dt pj pk ll
  obtain ⟨q0,q1,q2,q3⟩:=HTy data ⟨pa,da⟩ ⟨pb,db⟩ ⟨pd,dd⟩ ⟨pg,dg⟩ ⟨ph',dh'⟩ pc pu'
    Axq rv rw0 p0 p1 p2 p3 (by unfold L R;linear_combination rel)
  obtain ⟨et0,et4,et8,et12⟩:=h0 q0
  obtain ⟨et1,et5,et9,et13⟩:=h1 q1
  obtain ⟨et2,et6,et10,et14⟩:=h2 q2
  obtain ⟨et3,et7,et11,et15⟩:=h3 q3
  exact ⟨et0,et1,et2,et3,et4,et5,et6,et7,et8,et9,et10,et11,et12,et13,et14,et15⟩
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {p:F[X]} {G:Finset F}
theorem OyD (η:BF64→+*F)
 (f:Frame S 256 8192 (linear η AAZ) (linear η ABx) p)
 (O1:p.natDegree=S.e.natDegree+16) (B3E:HmD η S.e p):
 ∃ T:F[X],T.natDegree=512*S.e.natDegree+2048/\ ABj S 1 (2*S.ℓ) p.natDegree T:=by
 obtain ⟨Q,R,dr,r,a,g,u,ADK⟩:=B3E
 let h:=linear η AAZ
 let l:=linear η ABx
 let D:=S.e^256
 let V:=l*D+R^256
 let T:=C a*(h*D^2)+C g*S.U^2+C u*(S.U*D)
 have hd:h.natDegree=8192:=udv η AAZ 13 unA.1 unA.2
 have dl:l.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
 have dd:D.natDegree=256*S.e.natDegree:=natDegree_pow _ _
 have uv:S.U=V+Q^256*D:=by
   unfold V D l
   rw[f.eu,f.len,<-r,show (R+S.e*Q)^256=R^256+(S.e*Q)^256 from add_pow_char_pow _ _ 2 8,mul_pow]
   ring
 have dv:V.natDegree<=256*S.e.natDegree+128:=(natDegree_add_le _ _).trans
   (max_le (natDegree_mul_le.trans (by omega)) (by rw[natDegree_pow];omega))
 refine ⟨T,?_,?_⟩
 . let P:=C a*h+C g*(Q^256)^2+C u*Q^256
   have eq:T=P*D^2+(C g*V^2+C u*(V*D)):=by
     unfold T P
     rw[uv,add_pow_char _ _ 2,mul_pow]
     ring
   have dn:D≠0:=pow_ne_zero 256 f.en
   have pd:P.natDegree=2048:=ADK
   have pn:P≠0:=by intro z;rw[z,natDegree_zero] at pd;omega
   have dd2:=(natDegree_pow D 2)
   have m:=natDegree_mul pn (pow_ne_zero 2 dn)
   have bound:(C g*V^2+C u*(V*D)).natDegree<=512*S.e.natDegree+256:=by
     refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))
     . rw[natDegree_C,natDegree_pow];omega
     rw[natDegree_C,zero_add]
     exact natDegree_mul_le.trans (by omega)
   rw[eq,natDegree_add_eq_left_of_natDegree_lt (by omega)]
   omega
 obtain ⟨_,_,pu,pd⟩:=f.pack le_rfl
 obtain ⟨one,ph⟩:=f.u4e hd (by decide) p.natDegree (by omega)
 have pd':ABj S 0 S.ℓ 0 D:=by unfold D;rw[<-f.len];exact pd
 have ta:ABj S 1 (2*S.ℓ) p.natDegree (h*D^2):=by
   simpa only[mul_zero,add_zero,zero_add] using ph.mul (pd'.pow 2)
 have tg:ABj S 1 (2*S.ℓ) p.natDegree (S.U^2):=by
   simpa only[one_mul,mul_zero,add_zero,zero_add] using one.mul (pu.pow 2)
 have tu:ABj S 1 (2*S.ℓ) p.natDegree (S.U*D):=by
   simpa only[one_mul,mul_zero,add_zero,zero_add,two_mul] using one.mul (pu.mul pd')
 exact ((ta.scale a).add (tg.scale g)).add (tu.scale u)
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
private theorem Q3 {ι:Type} [Fintype ι] (P:ι->F[X])
 (nn:∀i,P i≠0) (sep:Function.Injective (fun i=>(P i).natDegree))
 (w:ι->F) (ne:w≠0):(∑ i,C (w i)*P i)≠0:=by
 classical
 intro eq
 obtain ⟨k,n⟩:∃k,w k≠0:=by by_contra! h;exact ne (funext h)
 have AMp:(Finset.univ.filter (fun i=>w i≠0)).Nonempty:=⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩⟩
 obtain ⟨i,hi,top⟩:=Finset.exists_max_image _ (fun i=>(P i).natDegree) AMp
 have wi:=(Finset.mem_filter.mp hi).2
 have e:=congrArg (fun f:F[X]=>f.coeff (P i).natDegree) eq
 rw[finsetSum_coeff,coeff_zero,Finset.sum_eq_single i] at e
 .rw[coeff_C_mul] at e
  exact (mul_ne_zero wi (leadingCoeff_ne_zero.mpr (nn i))) e
 .intro j _ hji
  rw[coeff_C_mul]
  by_cases wj:w j=0
  .rw[wj,zero_mul]
  have lt:=lt_of_le_of_ne (top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,wj⟩)) (fun eq=>hji (sep eq))
  rw[coeff_eq_zero_of_natDegree_lt lt,mul_zero]
 .simp
variable {S:Source F} {p h l T:F[X]} {G:Finset F}
private theorem PL (f:Frame S 256 8192 h l p) (dh:h.natDegree=8192)
 (O1:p.natDegree=S.e.natDegree+16)
 (dt:T.natDegree=512*S.e.natDegree+2048)
 (pt:ABj S 1 (2*S.ℓ) p.natDegree T)
 (i j k m:ℕ) (a:i+k<=3) (b:j+2*k<=3):
 let P:=h^i*T^k*S.U^j*(S.e^S.ℓ)^(3-(j+2*k))*Polynomial.X^m
 ABj S 3 (3*S.ℓ) (3*p.natDegree+m) P/\ P≠0/\
 P.natDegree=768*S.e.natDegree+2048*(4*i+2*j+k)+m:=by
 intro P
 have mb:j+2*k+(3-(j+2*k))=3:=by omega
 obtain ⟨_,_,pu,pd⟩:=f.pack le_rfl
 obtain ⟨one,ph⟩:=f.u4e dh (by decide) p.natDegree (by omega)
 have pa:ABj S 3 (k*(2*S.ℓ)) (3*p.natDegree) (h^i*T^k):=by
   have q:=(one.pow (3-(i+k))).mul ((ph.pow i).mul (pt.pow k))
   rw[one_pow,one_mul,mul_one,mul_one,mul_one,mul_zero,mul_zero,zero_add,zero_add,<-add_mul,<-add_mul,
     Nat.sub_add_cancel a] at q
   exact q
 have pv:ABj S 3 (3*S.ℓ) (3*p.natDegree)
     (h^i*T^k*S.U^j*(S.e^S.ℓ)^(3-(j+2*k))):=by
   have q:=(pa.mul (pu.pow j)).mul (pd.pow (3-(j+2*k)))
   rw[show k*(2*S.ℓ)+j*S.ℓ+(3-(j+2*k))*S.ℓ=3*S.ℓ by
      calc
        _=(j+2*k+(3-(j+2*k)))*S.ℓ:=by ring
        _=_:=by rw[mb]] at q
   simpa only[mul_zero,add_zero] using q
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have tn:T≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have n1:=mul_ne_zero (pow_ne_zero i hn) (pow_ne_zero k tn)
 have n2:=mul_ne_zero n1 (pow_ne_zero j f.un)
 have n3:=mul_ne_zero n2 (pow_ne_zero (3-(j+2*k)) (pow_ne_zero S.ℓ f.en))
 refine ⟨pv.shift m,mul_ne_zero n3 (pow_ne_zero m X_ne_zero),?_⟩
 have du:S.U.natDegree=256*S.e.natDegree+4096:=by have:=f.top;omega
 unfold P
 rw[natDegree_mul n3 (pow_ne_zero m X_ne_zero),natDegree_mul n2
    (pow_ne_zero (3-(j+2*k)) (pow_ne_zero S.ℓ f.en)),natDegree_mul n1 (pow_ne_zero j f.un),
    natDegree_mul (pow_ne_zero i hn) (pow_ne_zero k tn)]
 simp only [natDegree_X_pow,natDegree_pow,natDegree_X,mul_one,dh,dt,du,f.len]
 calc
   _=256*(j+2*k+(3-(j+2*k)))*S.e.natDegree+2048*(4*i+2*j+k)+m:=by ring
   _=_:=by rw[mb]
theorem OjZ (η:BF64→+*F)
 (f:Frame S 256 8192 (linear η AAZ) (linear η ABx) p)
 (rt:A0L S G)
 (O1:p.natDegree=S.e.natDegree+16) (hi:p.natDegree<=113) (B3E:HmD η S.e p):
 3072*G.card<=4194304+786*S.U.natDegree:=by
 obtain ⟨T,dt,pt⟩:=OyD η f O1 B3E
 let c:=p.natDegree
 let d:=18*c
 let i (z:Fin 14):=z.val/4
 let j (z:Fin 14):=z.val%2
 let k (z:Fin 14):=z.val/2%2
 let B (z:Fin 14 × Fin (d+1)):=(linear η AAZ)^(i z.1)*T^(k z.1)*S.U^(j z.1)*
    (S.e^S.ℓ)^(3-(j z.1+2*k z.1))*Polynomial.X^z.2.val
 have dh:=udv η AAZ 13 unA.1 unA.2
 have row (z:Fin 14 × Fin (d+1)):=
    PL f dh O1 dt pt (i z.1) (j z.1) (k z.1) z.2.val
      (by unfold i k;omega) (by unfold j k;omega)
 have pk (z):ABj S 3 (3*S.ℓ) (3*c+d) (B z):=(row z).1.raise (by omega)
 have nz (z):B z≠0:=(row z).2.1
 have top (z):(B z).natDegree<=16384+3*S.U.natDegree+d:=by
   have q:(B z).natDegree=_:=(row z).2.2
   have:=f.top
   rw[q];unfold i j k;omega
 have sep:Function.Injective (fun z=>(B z).natDegree):=by
   rintro ⟨a,b⟩ ⟨u,v⟩ eq
   have q1:=(row (a,b)).2.2
   have q2:=(row (u,v)).2.2
   change (B (a,b)).natDegree=(B (u,v)).natDegree at eq
   rw[q1,q2] at eq
   have inj:∀ g h:Fin 14,4*i g+2*j g+k g=4*i h+2*j h+k h ->g=h:=by unfold i j k;decide+kernel
   change 768*S.e.natDegree+2048*(4*i a+2*j a+k a)+b.val=
      768*S.e.natDegree+2048*(4*i u+2*j u+k u)+v.val at eq
   have db:b.val<=18*p.natDegree:=by omega
   have dv:v.val<=18*p.natDegree:=by omega
   have e:a=u:=inj a u (by omega)
   rw[e] at eq
   have h:b=v:=Fin.ext (by omega)
   exact Prod.ext e h
 have cnt:(3*c+d+1)*12<Fintype.card (Fin 14 × Fin (d+1)):=by
   simp only[Fintype.card_prod,Fintype.card_fin];omega
 obtain ⟨Q,qn,qd,w⟩:=BhN S B 3 (3*S.ℓ) (3*c+d) 12 _ pk top
   (Q3 B nz sep) (by rw[f.len];decide) cnt
 have bound:Cut S ((16384+3*S.U.natDegree+d)/12):=⟨12,by decide,Q,qn,by omega,w⟩
 have card:=BMD bound rt
 have:=f.top
 omega
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {G:Finset F} {p:F[X]}
theorem OlL [IsAlgClosed F] (η:BF64→+*F)
    (f:Frame S 256 8192 (linear η AAZ) (linear η ABx) p)
    (rt:A0L S G):
    3840*G.card<=6291456+813*S.U.natDegree \/
    (S.U.natDegree=256*S.e.natDegree+4096/\
      (S.U.natDegree=4096 \/8192<=S.U.natDegree/\
       (3072*G.card<=4194304+786*S.U.natDegree \/29184<=S.U.natDegree))) \/
    (S.U.natDegree=256*S.e.natDegree+8192/\
       (2816*G.card<=4194304+790*S.U.natDegree \/12288<=S.U.natDegree)) \/
    256*S.e.natDegree+16384<=S.U.natDegree:=by
  have t:=f.top
  rcases LJp η f rt with h|⟨h,d⟩|h|h
  . exact .inl h
  . rcases d with d|d
    . exact .inr (.inl ⟨h,.inl d⟩)
    by_cases hi:29184<=S.U.natDegree
    . exact .inr (.inl ⟨h,.inr ⟨d,.inr hi⟩⟩)
    have O1:p.natDegree=S.e.natDegree+16:=by omega
    rcases O1C η f.en (by omega) O1 with ind|B3E
    . have b:=HW8 f rt (udv η AAZ 13 unA.1 unA.2) ind
      left;omega
    exact .inr (.inl ⟨h,.inr ⟨d,.inl (OjZ η f rt O1 (by omega) B3E)⟩⟩)
  . refine .inr (.inr (.inl ⟨h,?_⟩))
    by_cases hi:S.U.natDegree<12288
    . left
      by_cases de:S.e.natDegree=0
      . exact OsX η f rt de (by omega)
      exact sm.OlK η f rt (.inr h) (by omega) hi
    omega
  exact .inr (.inr (.inr h))
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace Trunc
abbrev Row:=Fin 5 ->BF64
abbrev Col:=Fin 4 ->BF64
def sig:Fin 5 ->BF64:=![HE 4351768033929145628,HE 13314419174675038603,HE 17020920402517488704,1,0]
theorem Omp:∀ i:Fin 5,(sig i)^256=pI AAZ (i.val+10):=by decide+kernel
def eqn (i:Fin 4):Row:=
 ![(sig i.rev.castSucc)^2,pI BCk (i.rev.val+3),sig i.rev.succ,
    pI Aen (i.rev.val+3),pI Akt (i.rev.val+3)]
def pull (v:Col):Row:=fun i=>∑ j,v j*eqn j i
def ev (η:BF64→+*F) (x:Fin 5 ->F) (r:Row):F:=∑ i,η (r i)*x i
theorem carry (η:BF64→+*F) (x:Fin 5 ->F) (h:∀ i,ev η x (eqn i)=0) (r:Col):
 ev η x (pull r)=0:=by
 have id:ev η x (pull r)=∑ i,η (r i)*ev η x (eqn i):=by
   simp only [ev,pull,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
   exact Finset.sum_comm
 simp[id,h]
def v0:Col:=![HE 3880150291622437842,HE 9875899998298183201,HE 4991997589252252226,HE 13574351322294550302]
def c0:BF64:=HE 14796995677438345443
theorem ok0:∀ i,pull v0 i=(![1,0,0,0,c0]:Row) i:=by decide+kernel
def v2:Col:=![HE 11346799178251740659,HE 548011726838091223,HE 5853267046582123113,HE 3951054353194726395]
def c2:BF64:=HE 18278837320298079327
theorem ok2:∀ i,pull v2 i=(![0,0,1,0,c2]:Row) i:=by decide+kernel
def v3:Col:=![HE 4656469910338810454,HE 3829577362240301621,HE 11561083852180134,HE 15144189377308141742]
def c3:BF64:=HE 559906786281433582
theorem ok3:∀ i,pull v3 i=(![0,0,0,1,c3]:Row) i:=by decide+kernel
theorem KG:c2^2≠c0*(AdA+c3)^2:=by decide+kernel
theorem impossible (η:BF64→+*F) (x a b:F)
 (h:∀ i,ev η ![x^2,a,x*(η AdA+b),b,1] (eqn i)=0):False:=by
 have e0:=carry η _ h v0
 rw[funext ok0] at e0
 simp [ev,Fin.sum_univ_succ] at e0
 have d0:=eq_neg_of_add_eq_zero_left e0
 rw[CharTwo.neg_eq] at d0
 have e2:=carry η _ h v2
 rw[funext ok2] at e2
 simp [ev,Fin.sum_univ_succ] at e2
 have d2:=eq_neg_of_add_eq_zero_left e2
 rw[CharTwo.neg_eq] at d2
 have e3:=carry η _ h v3
 rw[funext ok3] at e3
 simp [ev,Fin.sum_univ_succ] at e3
 have d3:=eq_neg_of_add_eq_zero_left e3
 rw[CharTwo.neg_eq] at d3
 apply (map_ne_zero η).mpr (sub_ne_zero.mpr KG)
 rw[map_sub,map_pow,map_mul,map_pow,map_add,<-d0,<-d3,<-d2,mul_pow,sub_self]
end Trunc
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace Trunc
def Low (η:BF64→+*F) (Q:F[X]) (a b d:F):Prop:=
 linear η Akt+Q^2-C (η AdA)*Q-C a*linear η BCk-C b*(linear η Aen+Q)-C d=0
theorem csq (p:F[X]) (n:ℕ):
 (p^2).coeff (n*2)=(p.coeff n)^2:=by
 rw[<-map_frobenius_expand 2,coeff_map,coeff_expand_mul (by decide),frobenius_def]
variable {η:BF64→+*F} {Q:F[X]} {a b d:F}
theorem coef (OJ:Low η Q a b d) (i:ℕ) (hi:0< i):
 (η AdA+b)*Q.coeff i=(linear η Akt).coeff i+(Q^2).coeff i+
 a*(linear η BCk).coeff i+b*(linear η Aen).coeff i:=by
 unfold Low at OJ
 have e:=congrArg (fun f:F[X]=>f.coeff i) OJ
 rw[coeff_sub,coeff_sub,coeff_sub,coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
    coeff_add,coeff_C,if_neg (by omega),coeff_zero] at e
 linear_combination -e -CharTwo.add_self_eq_zero (b*(linear η Aen).coeff i)
   -CharTwo.add_self_eq_zero (a*(linear η BCk).coeff i)
theorem sparse (OJ:Low η Q a b d):ATk Q:=by
 have z (i:ℕ) (hi:0< i) (ne:¬∃ k,i=2^k):(η AdA+b)*Q.coeff i=(Q^2).coeff i:=by
   have u (l:List BF64):(linear η l).coeff i=0:=by by_contra j;exact ne (ueW η l i hi j)
   rw[coef OJ _ hi,u,u,u,mul_zero,mul_zero,zero_add,add_zero,add_zero]
 intro i
 induction i using Nat.strong_induction_on with
 | ind i ih=>
   intro hi nq
   by_contra ne
   by_cases h:η AdA+b=0
   . have k:¬∃ j,i*2=2^j:=by
       rintro ⟨_|j,hj⟩
       . rw[pow_zero] at hj;omega
       rw[pow_succ] at hj
       exact ne ⟨j,by omega⟩
     have t:=z (i*2) (by omega) k
     rw[h,zero_mul,csq] at t
     exact pow_ne_zero 2 nq t.symm
   obtain ⟨t,j,u⟩:=uiL Q 1 i (by rw[<-show (η AdA+b)*Q.coeff i=(Q^(2^1)).coeff i from z i hi ne];exact mul_ne_zero h nq)
   obtain ⟨n,g⟩:=ih t (by omega) (by omega) u
   exact ne ⟨n+1,by rw[j,g,pow_add]⟩
theorem anti (OJ:Low η Q a b d) (x:F)
    (align:∀ k:Fin 5,Q.coeff (2^(k.val+2))=x*η (sig k)):False:=by
 apply impossible η x a b
 intro i
 have h:=coef OJ (2^(i.rev.val+3)) (by positivity)
 rw[uek,uek,uek,show i.rev.val+3=i.rev.val+2+1 by omega,pow_succ (2:ℕ) (i.rev.val+2),csq,
    <-pow_succ,<-show i.rev.val+3=i.rev.val+2+1 by omega] at h
 have x0:=align i.rev.castSucc
 have x1:=align i.rev.succ
 rw[Fin.val_castSucc] at x0
 rw[Fin.val_succ,show i.rev.val+1+2=i.rev.val+3 by omega] at x1
 rw[x0,x1] at h
 simp at h
 simp [ev,eqn,Fin.sum_univ_succ]
 linear_combination -h+CharTwo.add_self_eq_zero ((η AdA+b)*(x*η (sig i.rev.succ)))
end Trunc
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace Trunc
private theorem CML {p:F[X]} (a:F) (h:ATk p):ATk (C a*p):=by
 intro i hi nz
 rw[coeff_C_mul] at nz
 exact h i hi (right_ne_zero_of_mul nz)
private theorem Ln (Q:F[X]) (n:ℕ):
 (Q^256).coeff (2^(n+8))=(Q.coeff (2^n))^256:=by
 rw[pow_add,show (256:ℕ)=2^8 by decide,<-map_iterateFrobenius_expand 2,coeff_map,
   coeff_expand_mul (by positivity),iterateFrobenius_def]
def AJK (η:BF64→+*F) (Q:F[X]):Prop:=
 ATk Q/\ (∀ x:F,(∀ k:Fin 5,Q.coeff (2^(k.val+2))=x*η (sig k)) ->False)
theorem IiH (η:BF64→+*F) (Q:F[X]) {K:F[X]}
 (dk:K.natDegree=0) (q:linear η Aen+Q-K=0):AJK η Q:=by
 have h (i:ℕ) (hi:0< i):Q.coeff i=(linear η Aen).coeff i:=by
   have t:=congrArg (fun p:F[X]=>p.coeff i) q
   rw[coeff_sub,coeff_add,coeff_eq_zero_of_natDegree_lt (dk.trans_lt hi),sub_zero,coeff_zero] at t
   rw[eq_neg_of_add_eq_zero_right t,CharTwo.neg_eq]
 constructor
 . intro i hi t
   rw[h i hi] at t
   exact ueW η Aen i hi t
 intro x e
 have u:=e 3
 have v:=e 2
 rw[h _ (by decide),uek,show sig 3=1 by decide+kernel,map_one,mul_one] at u
 rw[h _ (by decide),uek,<-u,<-map_mul] at v
 exact (show pI Aen 4≠pI Aen 5*sig 2 by decide+kernel) (η.injective v)
theorem ADK (η:BF64→+*F) (Q:F[X]) (dq:Q.natDegree=32) (g:AJK η Q):
 ∃ a:F,let P:=C a*linear η AAZ+Q^256
       P.natDegree=4096 \/1024<=P.natDegree/\ P.natDegree<=2048:=by
 let x:=Q.coeff 32
 let P:=C (x^256)*linear η AAZ+Q^256
 refine ⟨x^256,?_⟩
 change P.natDegree=4096 \/1024<=P.natDegree/\ P.natDegree<=2048
 have sp:ATk P:=(CML _ (ueW η AAZ)).add (by rw[show (256:ℕ)=2^8 by decide];exact g.1.ASe 8)
 have top:P.natDegree<=8192:=by
   refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ?_)
   . rw[natDegree_C,zero_add,udv η AAZ 13 unA.1 unA.2];decide
   rw[natDegree_pow,dq]
 have coef (k:Fin 5):P.coeff (2^(k.val+2+8))=(x*η (sig k)+Q.coeff (2^(k.val+2)))^256:=by
   unfold P
   rw[coeff_add,coeff_C_mul,uek,Ln,show k.val+2+8=k.val+10 by omega,<-Omp,map_pow,
     show (x*η (sig k)+Q.coeff (2^(k.val+2)))^256=(x*η (sig k))^256+(Q.coeff (2^(k.val+2)))^256 from
       add_pow_char_pow _ _ 2 8,mul_pow]
 have hi:P.coeff 8192=0:=by
   have e:=coef 3
   rw[show sig 3=1 by decide+kernel,map_one,mul_one] at e
   change P.coeff 8192=(x+x)^256 at e
   rw[e,CharTwo.add_self_eq_zero,zero_pow (by decide)]
 have lo:1024<=P.natDegree:=by
   by_contra! low
   apply g.2 x
   intro k
   have z:=coef k
   have b:1024<=2^(k.val+2+8):=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show 10<=k.val+2+8 by omega)
   rw[coeff_eq_zero_of_natDegree_lt (low.trans_le b)] at z
   have a:=eq_zero_of_pow_eq_zero z.symm
   rw[eq_neg_of_add_eq_zero_right a,CharTwo.neg_eq]
 have pn:P≠0:=by intro z;rw[z,natDegree_zero] at lo;omega
 have nz:P.coeff P.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr pn
 obtain ⟨k,hk⟩:=sp P.natDegree (by omega) nz
 by_cases e:k<=11
 . have:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) e;omega
 by_cases t:14<=k
 . have:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) t;omega
 rcases (show k=12 \/k=13 by omega) with rfl|rfl
 . exact .inl hk
 exact False.elim (nz (by rw[hk];exact hi))
end Trunc
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace Trunc
def BQv (η:BF64→+*F) (e p:F[X]):Prop:=
 ∃ Q R:F[X],R.natDegree<e.natDegree/\ R+e*Q=p/\ AJK η Q
theorem pick (η:BF64→+*F) {e p K A B J:F[X]}
    (he:0<e.natDegree) (en:e≠0)
    (k:K.natDegree=0) (a:A.natDegree=0) (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η Aen+p-K*e)
    (w:W=e^2*linear η Akt+p^2-C (η AdA)*p*e-A*(linear η BCk*e^2)-B*(V*e)-J*e^2)
    (low:V.natDegree<e.natDegree \/W.natDegree<2*e.natDegree):BQv η e p:=by
  obtain ⟨U,R,rl,eq⟩:=Dgq e p he
  refine ⟨U,R,rl,eq,?_⟩
  rcases low with low|low
  . apply IiH η U k
    by_contra hn
    have d:=natDegree_mul en hn
    have id:V=e*(linear η Aen+U-K)+R:=by rw[v,<-eq];ring
    rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at low
    omega
  let H:=C (η AdA)+B
  let P:=linear η Akt+U^2-C (η AdA)*U-A*linear η BCk-B*(linear η Aen+U)-(J-B*K)
  have id:W=e^2*P+(R^2-H*R*e):=by
    rw[w,v,<-eq,add_pow_char _ _ 2];unfold H P;ring
  have dh:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
  have dv:(R^2-H*R*e).natDegree<2*e.natDegree:=by
    have dn:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [natDegree_pow]
    omega
  have pz:P=0:=by
    by_contra hp
    have d:=natDegree_mul (pow_ne_zero 2 en) hp
    rw[natDegree_pow] at d
    rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at low
    omega
  have c:(J-B*K).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le j.le (natDegree_mul_le.trans (by omega))))
  unfold P at pz
  rw[eq_C_of_natDegree_eq_zero c,eq_C_of_natDegree_eq_zero a,eq_C_of_natDegree_eq_zero b] at pz
  have OJ:Low η U (A.coeff 0) (B.coeff 0) ((J-C (B.coeff 0)*K).coeff 0):=pz
  exact ⟨sparse OJ,anti OJ⟩
end Trunc
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
theorem LVx [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e≠0)
    (WU:IsCoprime p e) (he:0<e.natDegree)
    (O1:p.natDegree=e.natDegree+32):
    C6y e (e*linear η AAZ+p) (linear η ABx) \/Trunc.BQv η e p:=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,H,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=CUO η
  let L:=linear η ABx
  let R:=e*linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  have data:B9A L T N j k m n:=⟨dl,dt,dn,by rw[ej,natDegree_C],by rw[em,natDegree_C],
    by rw[en0,natDegree_C],pj,pk,pm,pn,ll,by rw[et,add_zero] at tt;exact tt⟩
  have wt:=pow_ne_zero 2 en
  have e2:=natDegree_pow e 2
  obtain ⟨K,dK,dv,nv,_⟩:=CWv (e*ALt+p) e he
  let V:=e*ALt+p-K*e
  change V.natDegree≠e.natDegree at nv
  have dv1:V.natDegree<=e.natDegree+32:=
    dv.trans ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) O1.le))
  have vn:V≠0:=by
    intro vz
    have nd:e∣p:=⟨K-ALt,by unfold V at vz;linear_combination vz⟩
    have uni:=WU.isUnit_of_dvd' nd (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit uni
    omega
  have t0:T≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
  have td:=natDegree_mul t0 wt
  let AT4:=e^2*W₀+p^2-H*p*e
  have ds:AT4.natDegree<=2*e.natDegree+64:=by
    unfold AT4
    have:=natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  obtain ⟨A,dA,la,na,_⟩:=CWv AT4 (T*e^2) (by omega)
  have dw1:(AT4-A*(T*e^2)).natDegree<2*e.natDegree+64:=by omega
  have dve:=natDegree_mul vn en
  obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=D9G (AT4-A*(T*e^2)) (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=AT4-A*(T*e^2)-B*(V*e)-J*e^2
  have nw:W.natDegree<2*e.natDegree+64:=lw.trans_lt dw1
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have wn:W≠0:=by
    intro wz
    have nd:e∣p^2:=⟨-e*W₀+H*p+A*T*e+B*V+J*e,by unfold W AT4 at wz;linear_combination wz⟩
    have uni:=WU.pow_left (m:=2)
    have:=natDegree_eq_zero_of_isUnit (uni.isUnit_of_dvd' nd (dvd_refl e))
    omega
  have pv:V=e*linear η Aen+p-K*e:=by rw[<-eV]
  have pw:W=e^2*linear η Akt+p^2-C (η AdA)*p*e-A*(linear η BCk*e^2)-B*(V*e)-J*e^2:=by
    rw[<-eW,<-eh,<-eT]
  by_cases low:V.natDegree<e.natDegree \/W.natDegree<2*e.natDegree
  . exact .inr (Trunc.pick η he en dK dA dB dJ V W pv pw low)
  left
  have rv:R=V+(a*L+b*T+(c+K))*e:=by
    unfold V L R
    rw[rr]
    ring
  have rw0:R^2=W+(H+B)*(V*e)+(d*L+(g+A)*T+(u+J+H*K))*e^2:=by
    unfold W AT4 V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have ph':udn (H+B):=u2Q ph (u6g dB)
  have pg':udn (g+A):=u2Q pg (u6g dA)
  have pc':udn (c+K):=u2Q pc (u6g dK)
  have pu':udn (u+J+H*K):=u2Q (u2Q pu (u6g dJ)) (Avy ph (u6g dK))
  have dh':(H+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  have dg':(g+A).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
  have lt:W.natDegree<V.natDegree+e.natDegree+64:=by
    by_cases q:V.natDegree<=e.natDegree
    . have:=GBr η en O1 dK dA dB dJ V W pv pw nw q;omega
    omega
  intro A B C D G H I J K M P Q rel
  obtain ⟨px,hx⟩:=BfT A D I M dl dt pj pk ll
  obtain ⟨py,hy⟩:=BfT B G J P dl dt pj pk ll
  obtain ⟨pz,hz⟩:=BfT C H K Q dl dt pj pk ll
  obtain ⟨x0,y0,z0⟩:=B9N data ⟨pa,da⟩ ⟨pb,db⟩ ⟨pd,dd⟩ ⟨pg',dg'⟩ ⟨ph',dh'⟩ pc' pu'
    en vn wn (by omega) (by omega) (by omega) (by omega) (by omega) rv rw0 px py pz
    (by unfold R L;linear_combination rel)
  obtain ⟨aa,dd,ii,mm⟩:=hx x0
  obtain ⟨bb,gg,jj,pp⟩:=hy y0
  obtain ⟨cc,hh,kk,qq⟩:=hz z0
  exact ⟨aa,bb,cc,dd,gg,hh,ii,jj,kk,mm,pp,qq⟩
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {p:F[X]} {G:Finset F}
theorem LVs (η:BF64→+*F)
 (f:Frame S 256 8192 (linear η AAZ) (linear η ABx) p)
 (O1:p.natDegree=S.e.natDegree+32) (B3E:Trunc.BQv η S.e p):
 ∃ t:ℕ,∃ T:F[X],(t=4096 \/1024<=t/\ t<=2048)/\
      T.natDegree=256*S.e.natDegree+t/\ ABj S 1 S.ℓ p.natDegree T:=by
 obtain ⟨U,R,rl,eq,g⟩:=B3E
 have en:=f.en
 have du:U.natDegree=32:=by
   have a:(S.e*U).natDegree=S.e.natDegree+32:=by
     have l:=natDegree_add_le R (S.e*U)
     rw[eq] at l
     have Cfp:R.natDegree<(S.e*U).natDegree:=by omega
     rw[<-eq,natDegree_add_eq_right_of_natDegree_lt Cfp] at O1
     exact O1
   have un:U≠0:=by intro t;rw[t,mul_zero,natDegree_zero] at a;omega
   rw[natDegree_mul en un] at a
   omega
 obtain ⟨a,ADK⟩:=Trunc.ADK η U du g
 let h:=linear η AAZ
 let P:=C a*h+U^256
 let l:=linear η ABx
 let D:=S.e^256
 let V:=l*D+R^256
 let T:=C a*(h*D)+S.U
 change P.natDegree=4096 \/1024<=P.natDegree/\ P.natDegree<=2048 at ADK
 have hd:h.natDegree=8192:=udv η AAZ 13 unA.1 unA.2
 have dl:l.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
 have dd:D.natDegree=256*S.e.natDegree:=natDegree_pow _ _
 have uv:S.U=V+U^256*D:=by
   unfold V D l
   rw[f.eu,f.len,<-eq,show (R+S.e*U)^256=R^256+(S.e*U)^256 from add_pow_char_pow _ _ 2 8,mul_pow]
   ring
 have dv:V.natDegree<=256*S.e.natDegree+128:=(natDegree_add_le _ _).trans
   (max_le (natDegree_mul_le.trans (by omega)) (by rw[natDegree_pow];omega))
 refine ⟨_,T,ADK,?_,?_⟩
 . have eq:T=P*D+V:=by unfold T P;rw[uv];ring
   have dn:D≠0:=pow_ne_zero 256 f.en
   have pn:P≠0:=by intro z;rw[z,natDegree_zero] at ADK;omega
   have m:=natDegree_mul pn dn
   rw[eq,natDegree_add_eq_left_of_natDegree_lt (by omega)]
   omega
 obtain ⟨_,_,pu,pd⟩:=f.pack le_rfl
 obtain ⟨one,ph⟩:=f.u4e hd (by decide) p.natDegree (by omega)
 have pd':ABj S 0 S.ℓ 0 D:=by unfold D;rw[<-f.len];exact pd
 have ta:ABj S 1 S.ℓ p.natDegree (h*D):=by simpa using ph.mul pd'
 have tu:ABj S 1 S.ℓ p.natDegree S.U:=by simpa using one.mul pu
 exact (ta.scale a).add tu
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace Trunc
theorem O4G {ι:Type} [Fintype ι] (P:ι->F[X])
 (nn:∀i,P i≠0) (sep:Function.Injective (fun i=>(P i).natDegree))
 (w:ι->F) (ne:w≠0):(∑ i,C (w i)*P i)≠0:=by
 classical
 intro eq
 obtain ⟨k,n⟩:∃k,w k≠0:=by by_contra! h;exact ne (funext h)
 have AMp:(Finset.univ.filter (fun i=>w i≠0)).Nonempty:=⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩⟩
 obtain ⟨i,hi,top⟩:=Finset.exists_max_image _ (fun i=>(P i).natDegree) AMp
 have wi:=(Finset.mem_filter.mp hi).2
 have e:=congrArg (fun f:F[X]=>f.coeff (P i).natDegree) eq
 rw[finsetSum_coeff,coeff_zero,Finset.sum_eq_single i] at e
 .rw[coeff_C_mul] at e
  exact (mul_ne_zero wi (leadingCoeff_ne_zero.mpr (nn i))) e
 .intro j _ hji
  rw[coeff_C_mul]
  by_cases wj:w j=0
  .rw[wj,zero_mul]
  have lt:=lt_of_le_of_ne (top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,wj⟩)) (fun eq=>hji (sep eq))
  rw[coeff_eq_zero_of_natDegree_lt lt,mul_zero]
 .simp
variable {S:Source F} {p h l T:F[X]} {G:Finset F}
theorem Or2 (f:Frame S 256 8192 h l p) (dh:h.natDegree=8192)
 (O1:S.e.natDegree<=p.natDegree) {t u:ℕ} (ht:0<t)
 (dt:T.natDegree=256*S.e.natDegree+t)
 (pt:ABj S u S.ℓ (u*p.natDegree) T)
 (a b i k m:ℕ) (ai:i+u*k<=a) (bk:k<=b):
 let P:=h^i*T^k*(S.e^S.ℓ)^(b-k)*Polynomial.X^m
 ABj S a (b*S.ℓ) (a*p.natDegree+m) P/\ P≠0/\
 P.natDegree=256*b*S.e.natDegree+8192*i+t*k+m:=by
 intro P
 obtain ⟨_,_,pu,pd⟩:=f.pack le_rfl
 obtain ⟨one,ph⟩:=f.u4e dh (by decide) p.natDegree (by omega)
 have pa:ABj S a (k*S.ℓ) (a*p.natDegree) (h^i*T^k):=by
   have q:=(one.pow (a-(i+u*k))).mul ((ph.pow i).mul (pt.pow k))
   rw[one_pow,one_mul,mul_one,mul_one,Nat.mul_comm k u,mul_zero,mul_zero,zero_add,zero_add,
     show k*(u*p.natDegree)=u*k*p.natDegree by ring,<-add_mul,<-add_mul,Nat.sub_add_cancel ai] at q
   exact q
 have pv:ABj S a (b*S.ℓ) (a*p.natDegree) (h^i*T^k*(S.e^S.ℓ)^(b-k)):=by
   have q:=pa.mul (pd.pow (b-k))
   rw[<-add_mul,Nat.add_sub_of_le bk] at q
   simpa only [mul_zero,add_zero] using q
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have tn:T≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have n1:=mul_ne_zero (pow_ne_zero i hn) (pow_ne_zero k tn)
 have n2:=mul_ne_zero n1 (pow_ne_zero (b-k) (pow_ne_zero S.ℓ f.en))
 refine ⟨pv.shift m,mul_ne_zero n2 (pow_ne_zero m X_ne_zero),?_⟩
 unfold P
 rw[natDegree_mul n2 (pow_ne_zero m X_ne_zero),natDegree_mul n1
    (pow_ne_zero (b-k) (pow_ne_zero S.ℓ f.en)),natDegree_mul (pow_ne_zero i hn) (pow_ne_zero k tn)]
 simp only [natDegree_X_pow,natDegree_pow,natDegree_X,mul_one,dh,dt,f.len]
 calc
   _=256*(k+(b-k))*S.e.natDegree+8192*i+t*k+m:=by ring
   _=_:=by rw[Nat.add_sub_of_le bk]
end Trunc
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace Trunc
variable {S:Source F} {p h l T:F[X]} {G:Finset F}
theorem IdY (f:Frame S 256 8192 h l p) (rt:A0L S G) (dh:h.natDegree=8192)
 (O1:S.e.natDegree<=p.natDegree) {t u:ℕ} (ht:0<t)
 (dt:T.natDegree=256*S.e.natDegree+t)
 (pt:ABj S u S.ℓ (u*p.natDegree) T)
 (a b d r n w:ℕ) (i k:Fin n->ℕ)
 (KY:∀ z,i z+u*k z<=a/\ k z<=b)
 (top:∀ z,8192*i z+t*k z<=w)
 (sep:∀ z y:Fin n,∀ m q:ℕ,m<=d ->q<=d ->
    8192*i z+t*k z+m=8192*i y+t*k y+q ->z=y)
 (hr:0<r) (hr':r<=256) (cnt:(a*p.natDegree+d+1)*r<n*(d+1)):
 r*G.card<=256*b*S.e.natDegree+w+d:=by
 let B (z:Fin n × Fin (d+1)):=h^(i z.1)*T^(k z.1)*(S.e^S.ℓ)^(b-k z.1)*Polynomial.X^z.2.val
 have row (z:Fin n × Fin (d+1)):=Or2 f dh O1 ht dt pt a b (i z.1) (k z.1)
   z.2.val (KY _).1 (KY _).2
 have pk (z):ABj S a (b*S.ℓ) (a*p.natDegree+d) (B z):=(row z).1.raise (by omega)
 have nz (z):B z≠0:=(row z).2.1
 have ub (z):(B z).natDegree<=256*b*S.e.natDegree+w+d:=by
   have q:(B z).natDegree=_:=(row z).2.2
   have j:=top z.1
   rw[q];omega
 have distinct:Function.Injective (fun z=>(B z).natDegree):=by
   rintro ⟨z,m⟩ ⟨y,q⟩ eq
   have q1:=(row (z,m)).2.2
   have q2:=(row (y,q)).2.2
   change (B (z,m)).natDegree=(B (y,q)).natDegree at eq
   rw[q1,q2] at eq
   change 256*b*S.e.natDegree+8192*i z+t*k z+m.val=256*b*S.e.natDegree+8192*i y+t*k y+q.val at eq
   have e:z=y:=sep z y m.val q.val (by omega) (by omega) (by omega)
   rw[e] at eq
   have u:m=q:=Fin.ext (by omega)
   exact Prod.ext e u
 obtain ⟨Q,qn,qd,hq⟩:=BhN S B a (b*S.ℓ) (a*p.natDegree+d) r _ pk ub
   (O4G B nz distinct) (by rw[f.len];exact hr') (by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_fin];exact cnt)
 have card:=BMD (S:=S) (show Cut S ((256*b*S.e.natDegree+w+d)/r) from
     ⟨r,hr,Q,qn,by exact qd.trans_lt ((Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)),hq⟩) rt
 exact (Nat.le_div_iff_mul_le hr).mp card |>.trans' (Nat.mul_comm _ _).le
end Trunc
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {p:F[X]} {G:Finset F}
theorem OlM (η:BF64→+*F)
 (f:Frame S 256 8192 (linear η AAZ) (linear η ABx) p) (rt:A0L S G)
 (O1:p.natDegree=S.e.natDegree+32) (lo:48<=p.natDegree) (hi:p.natDegree<=67)
 (B3E:Trunc.BQv η S.e p):2816*G.card<=4194304+790*S.U.natDegree:=by
 obtain ⟨t,T,e,dt,pt⟩:=LVs η f O1 B3E
 have dh:=udv η AAZ 13 unA.1 unA.2
 have top:=f.top
 have use:=Trunc.IdY f rt dh (by omega) (by omega:0<t) dt (u:=1) (by rw[one_mul];exact pt)
 rcases e with rfl|⟨d,dt'⟩
 . let i (z:Fin 9):=z.val/2
   let k (z:Fin 9):=z.val%2
   have q:=use 4 1 (32*p.natDegree) 8 9 32768 i k
      (by unfold i k;decide) (by unfold i k;decide)
      (by intro z y m n hm hn eq;unfold i k at eq;apply Fin.ext;omega)
      (by decide) (by decide) (by omega)
   omega
 let i (z:Fin 12):=if z.val=11 then 4 else z.val/3
 let k (z:Fin 12):=if z.val=11 then 0 else z.val%3
 have c:∀ z,i z+1*k z<=4/\ k z<=2:=by unfold i k;decide
 have high (z):8192*i z+t*k z<=32768:=by
   have l:=c z
   have m:=Nat.mul_le_mul_right (k z) dt'
   omega
 have sep (z y:Fin 12) (m n:ℕ) (hm:m<=12*p.natDegree) (hn:n<=12*p.natDegree)
   (eq:8192*i z+t*k z+m=8192*i y+t*k y+n):z=y:=by
   have l:=Nat.mul_le_mul_left t (c z).2
   have r:=Nat.mul_le_mul_left t (c y).2
   have iz:i z=i y:=by omega
   have kz:k z=k y:=by
     rcases lt_trichotomy (k z) (k y) with h|h|h
     . have:=Nat.mul_le_mul_left t (show k z+1<=k y by omega)
       rw[mul_add,mul_one] at this;omega
     . exact h
     have:=Nat.mul_le_mul_left t (show k y+1<=k z by omega)
     rw[mul_add,mul_one] at this;omega
   exact (show ∀ z y,i z=i y ->k z=k y ->z=y by unfold i k;decide) z y iz kz
 have q:=use 4 2 (12*p.natDegree) 9 12 32768 i k c high sep (by decide) (by decide) (by omega)
 omega
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace BVJ
abbrev Row:=Fin 7->BF64
abbrev Col:=Fin 6->BF64
def line (i:Fin 6):Row:=![
  (pI (ucw.sq AAZ) (8+i.val))^2,(pI AAZ (8+i.val))^2,
  pI (ucw.sq AAZ) (8+(i.val+1)),pI AAZ (8+(i.val+1)),
  (pI (ucw.sq AAZ) (i.val+1))^256,(pI AAZ (i.val+1))^256,(pI ABx (i.val+1))^256]
def v:Col:=![HE 3071202358671421425,HE 7069338733008760509,HE 16395196350440825406,HE 16238579490761867092,HE 18084719740311224884,HE 13098921536693164626]
def pull:Row:=fun i=>∑ j,v j*line j i
def ev (η:BF64→+*F) (x:Fin 7 ->F) (r:Row):F:=∑ i,η (r i)*x i
theorem ok:∀ i,pull i=(![1,0,0,0,0,0,0]:Row) i:=by decide+kernel
theorem invalid (η:BF64→+*F) (b c:F)
 (h:∀ i,ev η ![1,b^2,b^256*c,b^256*c*b,c^2,c^2*b^256,c^2*c^256] (line i)=0):False:=by
 let x:Fin 7->F:=![1,b^2,b^256*c,b^256*c*b,c^2,c^2*b^256,c^2*c^256]
 have id:ev η x pull=∑ i,η (v i)*ev η x (line i):=by
   simp only [ev,pull,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
   exact Finset.sum_comm
 change ∀ i,ev η x (line i)=0 at h
 rw[funext ok] at id
 simp only[h,mul_zero,Finset.sum_const_zero] at id
 simp [ev,x,Fin.sum_univ_succ] at id
end BVJ
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace BVJ
open BkD
private theorem M8 (p:F[X]) (i:ℕ):
 (p^256).coeff (2^(8+i))=(p.coeff (2^i))^256:=by
 rw[add_comm 8 i,pow_add]
 rw[show (256:ℕ)=2^8 by decide]
 rw[<-map_iterateFrobenius_expand 2,coeff_map,coeff_expand_mul (by positivity),iterateFrobenius_def]
private theorem Lx (p:F[X]) (i:Fin 8):
 (p^256).coeff (2^i.val)=0:=by
 by_contra ne
 rw[show (256:ℕ)=2^8 by decide] at ne
 obtain ⟨u,d,_⟩:=uiL p 8 _ ne
 have t:2^i.val<(256:ℕ):=by revert d ne;exact fun _ _=>Nat.pow_lt_pow_right (by decide) i.isLt
 have h:0<2^i.val:=by positivity
 omega
theorem Dns (η:BF64→+*F) (p:F[X]) {b c:F}
 (dp:p.natDegree<=64)
 (eq:(linear η AAZ+p)^2+C b*(linear η AAZ+p)+C c*(linear η ABx+p^256)=0):False:=by
 have dq:Bit η 0 b c=CDz p b+C c*p^256:=by
   unfold Bit CDz
   rw[add_pow_char _ _ 2] at eq
   rw[map_zero,zero_mul,add_zero]
   apply sub_eq_zero.mp
   rw[CharTwo.sub_eq_add]
   linear_combination eq
 have cq (i:ℕ):(Bit η 0 b c).coeff (2^i)=η (pI (ucw.sq AAZ) i)+b*η (pI AAZ i)+
     c*η (pI ABx i):=by
   have e (l:List BF64):(linear η l)^2=linear η (ucw.sq l):=by unfold linear;rw[lsq]
   simp only [Bit,map_zero,zero_mul,add_zero,coeff_add,coeff_C_mul,e,uek]
 let t:=p^256
 have dc:(CDz p b).natDegree<=128:=(natDegree_add_le _ _).trans
   (max_le (by rw[natDegree_pow];omega) (natDegree_mul_le.trans (by rw[natDegree_C];omega)))
 have high (i:Fin 7):
    η (pI (ucw.sq AAZ) (8+i.val))+b*η (pI AAZ (8+i.val))=c*t.coeff (2^(8+i.val)):=by
   have z:pI ABx (8+i.val)=0:=by revert i;decide+kernel
   have h:=cq (8+i.val)
   rw[z,map_zero,mul_zero,add_zero,dq,coeff_add,coeff_C_mul,coeff_eq_zero_of_natDegree_lt,zero_add] at h
   . exact h.symm
   exact dc.trans_lt (lt_of_lt_of_le (by decide:128<(2:ℕ)^8) (Nat.pow_le_pow_right (by decide) (by omega)))
 have low (i:Fin 8):
   (η (pI (ucw.sq AAZ) i.val)+b*η (pI AAZ i.val)+c*η (pI ABx i.val))^256=
   (t^2).coeff (2^(8+i.val))+b^256*t.coeff (2^(8+i.val)):=by
   have h:(CDz p b)^256=CDz t (b^256):=by
     unfold t CDz
     rw[show (p^2+C b*p)^256=(p^2)^256+(C b*p)^256 from add_pow_char_pow _ _ 2 8,
       mul_pow,<-map_pow,<-pow_mul,<-pow_mul,Nat.mul_comm]
   rw[<-cq,dq,coeff_add,coeff_C_mul,Lx,mul_zero,add_zero,<-M8,h]
   exact (coeff_add _ _ _).trans (by rw[coeff_C_mul])
 apply invalid η b c
 intro i
 have s:(t^2).coeff (2^(8+(i.val+1)))=(t.coeff (2^(8+i.val)))^2:=by
   rw[<-Nat.add_assoc,pow_succ (2:ℕ) (8+i.val),Trunc.csq]
 have x:=high i.castSucc
 have y:=high i.succ
 have z:=low i.castSucc.succ
 rw[Fin.val_castSucc] at x
 rw[Fin.val_succ] at y
 rw[Fin.val_succ,Fin.val_castSucc,s] at z
 have m:=congrArg (fun v:F=>v^2) x
 have plus (u v:F):(u+v)^256=u^256+v^256:=add_pow_char_pow _ _ 2 8
 simp only [add_pow_char _ _ 2,mul_pow] at m
 simp only [plus,mul_pow] at z
 simp [ev,Fin.sum_univ_succ,line]
 linear_combination m+(b^256*c)*y+c^2*z
    +CharTwo.add_self_eq_zero (c^2*((t.coeff (2^(8+i.val)))^2+b^256*t.coeff (2^(8+(i.val+1)))))
end BVJ
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace BVJ
variable {R U:F[X]} {G:Finset F}
theorem dense (hr:R.natDegree=8192) (hu:U.natDegree=16384)
 (z:∀ x∈G,R.eval x=0/\ U.eval x=0) (Qm:128<G.card)
 {a b c d:F[X]} (da:a.natDegree=0) (db:b.natDegree=0) (dc:c.natDegree=0)
 (dd:d.natDegree=0) (K4:udn (d*R^2+b*R+a*U^2+c*U)):
 d*R^2+b*R+a*U^2+c*U=0:=by
 obtain ⟨t,eq⟩:=K4
 have e:(t^256).natDegree<=32768:=by
   rw[<-eq]
   have er:=natDegree_pow R 2
   have eu:=natDegree_pow U 2
   refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans (by omega)))
   refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans (by omega)))
   exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega))
     (natDegree_mul_le.trans (by omega)))
 rw[natDegree_pow] at e
 have t0:t=0:=by
   apply Dzu t G (by omega)
   intro x hx
   obtain ⟨r,u⟩:=z x hx
   have k:=congrArg (eval x) eq
   simpa[r,u] using k.symm
 rw[eq,t0,zero_pow (by decide)]
theorem major (hr:R.natDegree=8192) (hu:U.natDegree=16384)
 (z:∀ x∈G,R.eval x=0/\ U.eval x=0) (Qm:128<G.card)
 {a b c d:F[X]} (da:a.natDegree=0) (db:b.natDegree=0) (dc:c.natDegree=0)
 (dd:d.natDegree=0) (K4:udn (d*R^2+b*R+a*U^2+c*U)):
 d*R^2+b*R+c*U=0:=by
 have e:=dense hr hu z Qm da db dc dd K4
 by_cases h:a=0
 . simpa[h] using e
 have un:U≠0:=by intro y;rw[y,natDegree_zero] at hu;omega
 have x:=natDegree_mul h (pow_ne_zero 2 un)
 rw[natDegree_pow] at x
 have l:(d*R^2+b*R).natDegree<=16384:=(natDegree_add_le _ _).trans
   (max_le (natDegree_mul_le.trans (by rw[natDegree_pow];omega)) (natDegree_mul_le.trans (by omega)))
 have m:=natDegree_mul_le (p:=c) (q:=U)
 have q:=congrArg natDegree e
 rw[natDegree_add_eq_left_of_natDegree_lt (lt_of_le_of_lt m (by
    rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega)),
    natDegree_add_eq_right_of_natDegree_lt (by omega),natDegree_zero] at q
 omega
theorem IvU (hr:R.natDegree=8192) (hu:U.natDegree=16384)
 (z:∀ x∈G,R.eval x=0/\ U.eval x=0) (Qm:128<G.card)
 {a c:F[X]} (da:a.natDegree=0) (dc:c.natDegree=0)
 (K4:udn (R+a*U^2+c*U)):False:=by
 have e:=major hr hu z Qm da natDegree_one dc natDegree_zero (by simpa using K4)
 simp only[zero_mul,one_mul,zero_add] at e
 by_cases h:c=0
 . simp[h] at e
   rw[e,natDegree_zero] at hr;omega
 have un:U≠0:=by intro y;rw[y,natDegree_zero] at hu;omega
 have x:=natDegree_mul h un
 have q:=congrArg natDegree e
 rw[natDegree_add_eq_right_of_natDegree_lt (by omega),natDegree_zero] at q
 omega
theorem ImF (η:BF64→+*F) (p:F[X]) (dp:p.natDegree=64)
 (r:R=linear η AAZ+p) (u:U=linear η ABx+p^256)
 (hr:R.natDegree=8192) (hu:U.natDegree=16384)
 (z:∀ x∈G,R.eval x=0/\ U.eval x=0) (Qm:128<G.card)
 {a b c:F[X]} (da:a.natDegree=0) (db:b.natDegree=0) (dc:c.natDegree=0)
 (K4:udn (R^2+b*R+a*U^2+c*U)):False:=by
 have e:=major hr hu z Qm da db dc natDegree_one (by simpa using K4)
 rw[one_mul] at e
 rw[r,u,eq_C_of_natDegree_eq_zero db,eq_C_of_natDegree_eq_zero dc] at e
 exact Dns η p dp.le e
end BVJ
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace BVJ
variable {L T N j k m n R E P V W U a b c:F[X]}
def Frl (E R L T:F[X]):Prop:=
 (∀ a b c:F[X],Ac9 a ->Ac9 b ->udn c ->R=(a*L+b*T+c)*E ->False)/\
 (∀ a b c d:F[X],Ac9 a ->Ac9 b ->udn c ->Ac9 d ->
    R^2=d*(R*E)+(a*L+b*T+c)*E^2 ->False)
theorem pos (en:E≠0) (he:0<E.natDegree) (WU:IsCoprime R E):Frl E R L T:=by
 constructor
 . intro a b c _ _ _ h
   have nd:E∣R:=⟨_,h.trans (mul_comm _ _)⟩
   have:=natDegree_eq_zero_of_isUnit (WU.isUnit_of_dvd' nd (dvd_refl E))
   omega
 intro a b c d _ _ _ _ h
 have nd:E∣R^2:=⟨d*R+(a*L+b*T+c)*E,by linear_combination h⟩
 have:=natDegree_eq_zero_of_isUnit ((WU.pow_left (m:=2)).isUnit_of_dvd' nd (dvd_refl E))
 omega
private theorem LR {Age d g c j k p:F[X]} (hd:Ac9 d) (hg:Ac9 g) (hj:Ac9 j)
 (hc:udn c) (hk:udn k) (ll:L^2=T+j*L+k) (uu:U=L+p^256) (e:Age=d*L+g*T+c):
 udn (Age+g*U^2+(d-g*j)*U):=by
 have hp:udn (p^256):=⟨p,rfl⟩
 have eq:Age+g*U^2+(d-g*j)*U=c+g*k+g*(p^256*p^256)+(d-g*j)*p^256:=by
   rw[uu,add_pow_char _ _ 2,ll,e]
   linear_combination CharTwo.add_self_eq_zero (d*L+g*T)
 rw[eq]
 exact u2Q (u2Q (u2Q hc (Avy hg.p hk)) (Avy hg.p (Avy hp hp)))
   (Avy (DQj hd hg hj).p hp)
theorem flat (η:BF64→+*F) (p:F[X]) (dp:p.natDegree=64)
 {G:Finset F} (z:∀ x∈G,(linear η AAZ+p).eval x=0/\ (linear η ABx+p^256).eval x=0)
 (Qm:128<G.card) (w:B9A (linear η ABx) T N j k m n):
 Frl 1 (linear η AAZ+p) (linear η ABx) T:=by
 let L:=linear η ABx
 let R:=linear η AAZ+p
 let U:=L+p^256
 have hu:U.natDegree=16384:=by
    unfold U
    have dl:L.natDegree=128:=w.dl
    rw[natDegree_add_eq_right_of_natDegree_lt (by rw[natDegree_pow];omega),natDegree_pow];omega
 have hr:R.natDegree=8192:=by
    have hd:=udv η AAZ 13 unA.1 unA.2
    unfold R
    rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 have sj:Ac9 j:=⟨w.pj,w.dj⟩
 constructor
 . intro a b c sa sb sc h
   rw[mul_one] at h
   apply IvU hr hu z Qm sb.d (DQj sa sb sj).d
   exact LR sa sb sj sc w.pk w.ll (p:=p) (L:=L) rfl h
 intro a b c d sa sb sc sd h
 apply ImF η p dp (R:=R) (U:=U) rfl rfl hr hu z Qm sb.d sd.d (DQj sa sb sj).d
 apply LR sa sb sj sc w.pk w.ll (p:=p) (L:=L) rfl
 rw[<-CharTwo.sub_eq_add (R^2)]
 unfold R L
 linear_combination h
theorem add {x y:F[X]} (a:Ac9 x) (b:Ac9 y):Ac9 (x+y):=
 ⟨u2Q a.p b.p,Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le a.d.le b.d.le))⟩
theorem mul {x y:F[X]} (a:Ac9 x) (b:Ac9 y):Ac9 (x*y):=
 ⟨Avy a.p b.p,Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by rw[a.d,b.d]))⟩
theorem sqr {x:F[X]} (a:Ac9 x):Ac9 (x^2):=by rw[pow_two];exact mul a a
theorem cn [IsAlgClosed F] {x:F[X]} (h:x.natDegree=0):Ac9 x:=⟨u6g h,h⟩
theorem decomp [IsAlgClosed F] (w:B9A L T N j k m n)
 (sa:Ac9 a) (sb:Ac9 b) (sc:udn c) (rv:R=V+(a*L+b*T+c)*E):
 ∃ d g u:F[X],Ac9 d/\ Ac9 g/\ udn u/\
 R^2=(V^2+b^2*N*E^2)+(d*L+g*T+u)*E^2:=by
 refine ⟨a^2*j+b^2*n,a^2+b^2*m,a^2*k+c^2,
   add (mul (sqr sa) (cn w.dj)) (mul (sqr sb) (cn w.dq)),
   add (sqr sa) (mul (sqr sb) (cn w.dm)),?_,?_⟩
 . rw[pow_two c];exact u2Q (Avy (sqr sa).p w.pk) (Avy sc sc)
 rw[rv,add_pow_char _ _ 2,mul_pow,add_pow_char _ _ 2,add_pow_char _ _ 2,
    mul_pow,mul_pow,w.ll,w.tt]
 ring
end BVJ
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace BVJ
variable {L T N j k m n R E P V W a b c:F[X]}
theorem first [IsAlgClosed F] (w:B9A L T N j k m n) (rig:Frl E R L T) (en:E≠0)
 (eq0:E.natDegree=0 ->E=1)
 (sa:Ac9 a) (sb:Ac9 b) (sc:udn c)
 (rv:R=V+(a*L+b*T+c)*E) (dv:V.natDegree<=E.natDegree+64):
 ∃ B Cv Xv:F[X],Ac9 B/\ udn Cv/\ R=Xv+(a*L+B*T+Cv)*E/\
 Xv≠0/\ Xv.natDegree≠E.natDegree/\ Xv.natDegree<E.natDegree+64:=by
 have tn:T≠0:=by intro z;have:=w.dt;rw[z,natDegree_zero] at this;omega
 have td:=natDegree_mul tn en
 have dt:=w.dt
 obtain ⟨D,dd,dl,dn,_⟩:=CWv V (T*E) (by omega)
 have ex:∃ K:F[X],K.natDegree=0/\ (V-D*(T*E)-K*E).natDegree<=(V-D*(T*E)).natDegree/\
     ((V-D*(T*E)-K*E).natDegree≠E.natDegree \/E=1):=by
   by_cases hz:0<E.natDegree
   . obtain ⟨K,k,l,n,_⟩:=CWv (V-D*(T*E)) E hz
     exact ⟨K,k,l,.inl n⟩
   exact ⟨0,natDegree_zero,by simp,.inr (eq0 (by omega))⟩
 obtain ⟨K,dk,l,h⟩:=ex
 let Xv:=V-D*(T*E)-K*E
 have pb:=add sb (cn dd)
 have pc:=u2Q sc (u6g dk)
 have r:R=Xv+(a*L+(b+D)*T+(c+K))*E:=by unfold Xv;linear_combination rv
 have vn:Xv≠0:=by
   intro z
   exact rig.1 _ _ _ sa pb pc (by simpa[z] using r)
 refine ⟨_,_,Xv,pb,pc,r,vn,?_,l.trans_lt (by omega)⟩
 rcases h with h|h
 . exact h
 intro t
 have d:Xv.natDegree=0:=by rw[t,h,natDegree_one]
 apply rig.1 a (b+D) (Xv+(c+K)) sa pb (u2Q (u6g d) pc)
 rw[h] at r ⊢
 linear_combination r
end BVJ
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace BVJ
variable {L T N j k m n R E P V W a b c:F[X]}
theorem Oju (w:B9A L T N j k m n) (en:E≠0) (vn:V≠0) (sb:Ac9 b)
 (de:E.natDegree<=3) (ne:V.natDegree≠E.natDegree) (hi:V.natDegree<E.natDegree+64)
 (eq0:E.natDegree=0 ->E=1):
 ∃ A B J W:F[X],A.natDegree=0/\ B.natDegree=0/\ J.natDegree=0/\
 W=V^2+b^2*N*E^2-A*(T*E^2)-B*(V*E)-J*E^2/\
 (W.natDegree≠2*E.natDegree \/E=1)/\ W.natDegree≠V.natDegree+E.natDegree/\
 W.natDegree<V.natDegree+E.natDegree+64/\
 (W.natDegree<2*E.natDegree+64/\ V.natDegree<=E.natDegree+32 \/2*E.natDegree+64<W.natDegree/\ W.natDegree<2*E.natDegree+128):=by
 let P:=V^2+b^2*N*E^2
 have tn:T≠0:=by intro z;have:=w.dt;rw[z,natDegree_zero] at this;omega
 have td:=natDegree_mul tn (pow_ne_zero 2 en)
 have dt:=w.dt
 have dn:=w.dn
 have ee:=natDegree_pow E 2
 have vv:=natDegree_pow V 2
 have ve:=natDegree_mul vn en
 have low:(b^2*N*E^2).natDegree<=2*E.natDegree+32:=
   natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans
      (by rw[natDegree_pow,sb.d];omega))
 have pp:P.natDegree<=max (2*V.natDegree) (2*E.natDegree+32):=by
   exact (natDegree_add_le _ _).trans (max_le_max vv.le low)
 obtain ⟨A,dA,la,na,_⟩:=CWv P (T*E^2) (by omega)
 let Xv:=P-A*(T*E^2)
 have ex:∃ B J:F[X],B.natDegree=0/\ J.natDegree=0/\
    (Xv-B*(V*E)-J*E^2).natDegree<=Xv.natDegree/\
    (Xv-B*(V*E)-J*E^2).natDegree≠(V*E).natDegree/\
    ((Xv-B*(V*E)-J*E^2).natDegree≠(E^2).natDegree \/E=1):=by
   by_cases he:0<E.natDegree
   . obtain ⟨B,J,db,dj,l,h,q⟩:=D9G Xv (V*E) (E^2) (by omega) (by omega) (by omega)
     exact ⟨B,J,db,dj,l,h,.inl q⟩
   obtain ⟨B,db,l,h,_⟩:=CWv Xv (V*E) (by omega)
   exact ⟨B,0,db,natDegree_zero,by simpa using l,by simpa using h,.inr (eq0 (by omega))⟩
 obtain ⟨B,J,dB,dJ,lw,nb,nj⟩:=ex
 let W:=Xv-B*(V*E)-J*E^2
 change W.natDegree<=Xv.natDegree at lw
 change Xv.natDegree<=P.natDegree at la
 change Xv.natDegree≠(T*E^2).natDegree at na
 rw[ve] at nb
 rw[ee] at nj
 refine ⟨A,B,J,W,dA,dB,dJ,rfl,nj,nb,by omega,?_⟩
 by_cases top:V.natDegree<=E.natDegree+32
 . left;omega
 have hp:P.natDegree=2*V.natDegree:=by
   unfold P;rw[natDegree_add_eq_left_of_natDegree_lt (by omega),vv]
 have da:=(natDegree_mul_le (p:=A) (q:=T*E^2))
 have db:=(natDegree_mul_le (p:=B) (q:=V*E))
 have dj:=(natDegree_mul_le (p:=J) (q:=E^2))
 have hx:Xv.natDegree=P.natDegree:=natDegree_sub_eq_left_of_natDegree_lt (by omega)
 have hb:(Xv-B*(V*E)).natDegree=Xv.natDegree:=natDegree_sub_eq_left_of_natDegree_lt (by omega)
 have hw:W.natDegree=(Xv-B*(V*E)).natDegree:=natDegree_sub_eq_left_of_natDegree_lt (by omega)
 omega
end BVJ
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace BVJ
variable {L T N j k m n R E V W a b c:F[X]}
theorem OlD [IsAlgClosed F] (w:B9A L T N j k m n) (rig:Frl E R L T) (en:E≠0)
 (eq0:E.natDegree=0 ->E=1) (de:E.natDegree<=3)
 (sa:Ac9 a) (sb:Ac9 b) (sc:udn c)
 (rv:R=V+(a*L+b*T+c)*E) (vn:V≠0)
 (ne:V.natDegree≠E.natDegree) (hi:V.natDegree<E.natDegree+64):
 C6y E R L:=by
 obtain ⟨d,g,u,sd,sg,su,rr⟩:=decomp w sa sb sc rv
 obtain ⟨A,B,J,W,dA,dB,dJ,ww,nj,nb,up,lo⟩:=Oju w en vn sb de ne hi eq0
 have rw0:R^2=W+B*(V*E)+(d*L+(g+A)*T+(u+J))*E^2:=by
   rw[ww,rr];ring
 have N9:=add sg (cn dA)
 have sb':=cn dB
 have NL:=u2Q su (u6g dJ)
 have hd:=DQj sd sb' sa
 have hg:=DQj N9 sb' sb
 have hu:udn (u+J-B*c):=by
   rw[CharTwo.sub_eq_add]
   exact u2Q NL (Avy sb'.p sc)
 have wn:W≠0:=by
   intro wz
   rw[wz,zero_add] at rw0
   apply rig.2 _ _ _ _ hd hg hu sb'
   linear_combination rw0 -B*E*rv
 have diff:W.natDegree≠2*E.natDegree:=by
   rcases nj with nj|h
   . exact nj
   intro eq
   have dz:W.natDegree=0:=by rw[eq,h,natDegree_one]
   apply rig.2 _ _ _ _ hd hg (u2Q (u6g dz) hu) sb'
   rw[h] at rv rw0 ⊢
   linear_combination rw0 -B*rv
 have dl:=w.dl
 have dt:=w.dt
 have pj:=w.pj
 have pk:=w.pk
 have ll:=w.ll
 intro A B C D G H I J K M P Q rel
 obtain ⟨px,hx⟩:=BfT A D I M dl dt pj pk ll
 obtain ⟨py,hy⟩:=BfT B G J P dl dt pj pk ll
 obtain ⟨pz,hz⟩:=BfT C H K Q dl dt pj pk ll
 obtain ⟨x0,y0,z0⟩:=B9N w sa sb sd N9 sb' sc NL
    en vn wn (by omega) (by omega) (by omega) (by omega) (by omega) rv rw0 px py pz (by linear_combination rel)
 obtain ⟨aa,dd,ii,mm⟩:=hx x0
 obtain ⟨bb,gg,jj,pp⟩:=hy y0
 obtain ⟨cc,hh,kk,qq⟩:=hz z0
 exact ⟨aa,bb,cc,dd,gg,hh,ii,jj,kk,mm,pp,qq⟩
end BVJ
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
namespace BVJ
theorem LY3 [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e≠0)
 (O1:p.natDegree=e.natDegree+64) (hi:e.natDegree<=3) (eq0:e.natDegree=0 ->e=1)
 (rig:∀ T N j k m n,B9A (linear η ABx) T N j k m n ->
    Frl e (e*linear η AAZ+p) (linear η ABx) T):
 C6y e (e*linear η AAZ+p) (linear η ABx):=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,H,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=CUO η
  let L:=linear η ABx
  let R:=e*linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  have data:B9A L T N j k m n:=⟨dl,dt,dn,by rw[ej,natDegree_C],by rw[em,natDegree_C],
    by rw[en0,natDegree_C],pj,pk,pm,pn,ll,by rw[et,add_zero] at tt;exact tt⟩
  have r:Frl e R L T:=rig _ _ _ _ _ _ data
  let V:=e*ALt+p
  have dv:V.natDegree<=e.natDegree+64:=(natDegree_add_le _ _).trans
    (max_le (natDegree_mul_le.trans (by omega)) O1.le)
  have rv:R=V+(a*L+b*T+c)*e:=by unfold V L R;rw[rr];ring
  obtain ⟨B,Cv,Xv,pb',pc',rv',vn,ne,q⟩:=first data r en eq0 ⟨pa,da⟩ ⟨pb,db⟩ pc rv dv
  exact OlD data r en eq0 hi ⟨pa,da⟩ pb' pc' rv' vn ne q
end BVJ
variable {S:Source F} {G:Finset F} {p:F[X]}
theorem OlN [IsAlgClosed F] (η:BF64→+*F)
    (f:Frame S 256 8192 (linear η AAZ) (linear η ABx) p)
    (rt:A0L S G) (O1:p.natDegree=S.e.natDegree+64) (hi:S.e.natDegree<=3):
    2816*G.card<=4194304+790*S.U.natDegree:=by
  by_cases de:S.e.natDegree=0
  . have dp:p.natDegree=64:=by omega
    by_cases small:G.card<=128
    . omega
    let k:=S.e.coeff 0
    have ek:S.e=C k:=eq_C_of_natDegree_eq_zero de
    have kn:k≠0:=by intro h;apply f.en;rw[ek,h,map_zero]
    let q:=C k⁻¹*p
    have dq:q.natDegree=64:=by
      have pn:p≠0:=by intro h;rw[h,natDegree_zero] at dp;omega
      unfold q
      rw[natDegree_mul (C_ne_zero.mpr (inv_ne_zero kn)) pn,natDegree_C,zero_add,dp]
    have eq:S.e*q=p:=by unfold q;rw[ek,<-mul_assoc,<-map_mul,mul_inv_cancel₀ kn,map_one,one_mul]
    have j:S.J=S.e*(linear η AAZ+q):=by rw[f.ej,mul_add,eq,mul_comm]
    have u:S.U=S.e^256*(linear η ABx+q^256):=by
      rw[f.eu,f.len,mul_add,<-mul_pow,eq,mul_comm]
    have N0:∀ x∈G,(linear η AAZ+q).eval x=0/\ (linear η ABx+q^256).eval x=0:=by
      intro x h
      obtain ⟨a,b,c⟩:=rt x h
      rw[j,eval_mul] at a
      rw[u,eval_mul,eval_pow] at b
      exact ⟨(mul_eq_zero.mp a).resolve_left c,(mul_eq_zero.mp b).resolve_left (pow_ne_zero _ c)⟩
    have t:C6y 1 (linear η AAZ+q) (linear η ABx):=by
      have e:=BVJ.LY3 η (e:=1) (p:=q) one_ne_zero (by rw[natDegree_one];exact dq)
        (by rw[natDegree_one];decide) (by simp) (by
           intro T N j k m n w
           rw[one_mul]
           exact BVJ.flat η q dq N0 (by omega) w)
      rwa[one_mul] at e
    have ind:=N2 f.en (show S.e*linear η AAZ+p=S.e*(linear η AAZ+q) by rw[mul_add,eq]) t
    have b:=sm.Fos f rt (udv η AAZ 13 unA.1 unA.2) ind
    omega
  have WU:IsCoprime (S.e*linear η AAZ+p) S.e:=by
    have q:=f.red
    rw[f.ej] at q
    simpa only[mul_comm S.e] using q
  have ind:=BVJ.LY3 η f.en O1 hi (fun h=>False.elim (de h)) (fun _ _ _ _ _ _ _=>BVJ.pos f.en (by omega) WU)
  have b:=sm.Fos f rt (udv η AAZ 13 unA.1 unA.2) ind
  omega
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
theorem Onx [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e≠0)
 (top:e.natDegree+64<p.natDegree) (hi:p.natDegree<=67):
 C6y e (e*linear η AAZ+p) (linear η ABx):=by
  obtain ⟨T,ALt,W₀,N,a,b,j,k,m,n,c,d,g,H,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=CUO η
  let L:=linear η ABx
  let R:=e*linear η AAZ+p
  have dl:L.natDegree=128:=udv η ABx 7 ujt.1 ujt.2
  have data:B9A L T N j k m n:=⟨dl,dt,dn,by rw[ej,natDegree_C],by rw[em,natDegree_C],
    by rw[en0,natDegree_C],pj,pk,pm,pn,ll,by rw[et,add_zero] at tt;exact tt⟩
  let V:=e*ALt+p
  have dv:V.natDegree=p.natDegree:=by
    unfold V
    exact natDegree_add_eq_right_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
  have vn:V≠0:=by intro z;rw[z,natDegree_zero] at dv;omega
  let W:=e^2*W₀+p^2-H*p*e
  have dw:W.natDegree=2*p.natDegree:=by
    have l:=(natDegree_mul_le (p:=e^2) (q:=W₀))
    have m:=(natDegree_mul_le (p:=H*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have dp:=natDegree_pow p 2
    have de:=natDegree_pow e 2
    unfold W
    rw[natDegree_sub_eq_left_of_natDegree_lt (lt_of_le_of_lt m (by
        rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega)),
      natDegree_add_eq_right_of_natDegree_lt (by omega),dp]
  have wn:W≠0:=by intro z;rw[z,natDegree_zero] at dw;omega
  have rv:R=V+(a*L+b*T+c)*e:=by unfold V L R;rw[rr];ring
  have sw:R^2=W+H*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold W V L R
    rw[add_pow_char _ _ 2,mul_pow,ss];ring
  intro A B C D G H I J K M P Q rel
  obtain ⟨px,hx⟩:=BfT A D I M dl dt pj pk ll
  obtain ⟨py,hy⟩:=BfT B G J P dl dt pj pk ll
  obtain ⟨pz,hz⟩:=BfT C H K Q dl dt pj pk ll
  obtain ⟨x0,y0,z0⟩:=B9N data ⟨pa,da⟩ ⟨pb,db⟩ ⟨pd,dd⟩ ⟨pg,dg⟩ ⟨ph,dh⟩ pc pu
    en vn wn (by omega) (by omega) (by omega) (by omega) (by omega) rv sw px py pz
    (by unfold R L;linear_combination rel)
  obtain ⟨aa,dd,ii,mm⟩:=hx x0
  obtain ⟨bb,gg,jj,pp⟩:=hy y0
  obtain ⟨cc,hh,kk,qq⟩:=hz z0
  exact ⟨aa,bb,cc,dd,gg,hh,ii,jj,kk,mm,pp,qq⟩
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz ucw uoI ujy
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {G:Finset F} {p:F[X]}
theorem OlO [IsAlgClosed F] (η:BF64→+*F)
    (f:Frame S 256 8192 (linear η AAZ) (linear η ABx) p)
    (rt:A0L S G):
    3840*G.card<=6291456+813*S.U.natDegree \/
    (S.U.natDegree=256*S.e.natDegree+4096/\
      (S.U.natDegree=4096 \/8192<=S.U.natDegree/\
       (3072*G.card<=4194304+786*S.U.natDegree \/29184<=S.U.natDegree))) \/
    (256*S.e.natDegree+8192<=S.U.natDegree/\
       (2816*G.card<=4194304+790*S.U.natDegree \/17408<=S.U.natDegree)):=by
  have top:=f.top
  have hd:=udv η AAZ 13 unA.1 unA.2
  rcases OlL η f rt with h|h|⟨h,k⟩|h
  . exact .inl h
  . exact .inr (.inl h)
  . refine .inr (.inr ⟨h.ge,?_⟩)
    rcases k with k|k
    . exact .inl k
    by_cases high:17408<=S.U.natDegree
    . exact .inr high
    left
    have WU:IsCoprime p S.e:=by
      obtain ⟨a,b,ab⟩:=f.red
      rw[f.ej] at ab
      refine ⟨a,a*linear η AAZ+b,?_⟩
      linear_combination ab
    have O1:p.natDegree=S.e.natDegree+32:=by omega
    rcases LVx η f.en WU (by omega) O1 with ind|B3E
    . have b:=sm.Fos f rt hd ind;omega
    exact OlM η f rt O1 (by omega) (by omega) B3E
  refine .inr (.inr ⟨by omega,?_⟩)
  by_cases high:17408<=S.U.natDegree
  . exact .inr high
  left
  by_cases eq:p.natDegree=S.e.natDegree+64
  . exact OlN η f rt eq (by omega)
  have b:=sm.Fos f rt hd (Onx η f.en (by omega) (by omega))
  omega
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
structure EHL (L T N D j k m n a b c:F[X]):Prop extends B9A L T N j k m n where
 ne:N.natDegree=32
 dd:D.natDegree<=16
 pa:Ac9 a
 pb:Ac9 b
 pc:Ac9 c
 nn:N^2=D+(a*L+b*T)+c*N
variable {L T N D j k m n a b c p q r t x y z u v M:F[X]}
def B9T (L T N M:F[X]):Prop:=
 ∃ x y,A1j L T x/\ A1j L T y/\ M=x+y*N
theorem B9T.add (px:B9T L T N x) (py:B9T L T N y):B9T L T N (x+y):=by
 obtain ⟨a,b,ha,hb,rfl⟩:=px
 obtain ⟨c,d,hc,hd,rfl⟩:=py
 exact ⟨_,_,ha.add hc,hb.add hd,by ring⟩
theorem B9T.scale (px:B9T L T N x) (pt:udn t):B9T L T N (x*t):=by
 obtain ⟨a,b,ha,hb,rfl⟩:=px
 exact ⟨_,_,ha.scale pt,hb.scale pt,by ring⟩
theorem B9T.eq0 (w:EHL L T N D j k m n a b c)
 (px:A1j L T x) (py:A1j L T y):
 (x+y*N=0->x=0/\ y=0)/\
 (x+y*N≠0->(x+y*N).natDegree%32=0)/\
 (y≠0->y.natDegree+32<=(x+y*N).natDegree)/\
 (x≠0->x.natDegree<=(x+y*N).natDegree):=by
 have nn:N≠0:=by have:=w.ne;intro e;rw[e,natDegree_zero] at this;omega
 have diff:x≠0->y*N≠0->x.natDegree≠(y*N).natDegree:=by
  intro xn yn
  have h:=left_ne_zero_of_mul yn
  rw[natDegree_mul h nn,w.ne]
  have:=px.mod64 w.dl w.dt xn
  have:=py.mod64 w.dl w.dt h
  omega
 have t:=L9 diff
 refine ⟨fun h=>⟨(t.1 h).1,(mul_eq_zero.mp (t.1 h).2).resolve_right nn⟩,?_,?_,?_⟩
 . intro h
   rcases t.2 h with ⟨u,e⟩|⟨u,e⟩
   . have:=px.mod64 w.dl w.dt u;omega
   have u':=left_ne_zero_of_mul u
   rw[natDegree_mul u' nn,w.ne] at e
   have:=py.mod64 w.dl w.dt u';omega
 . intro yn
   have dy:=natDegree_mul yn nn
   rw[w.ne] at dy
   by_cases xn:x=0
   . rw[xn,zero_add,dy]
   rcases lt_or_gt_of_ne (diff xn (mul_ne_zero yn nn)) with h|h
   . rw[natDegree_add_eq_right_of_natDegree_lt h,dy]
   rw[natDegree_add_eq_left_of_natDegree_lt h];omega
 . intro xn
   by_cases yn:y=0
   . simp [yn]
   rcases lt_or_gt_of_ne (diff xn (mul_ne_zero yn nn)) with h|h
   . rw[natDegree_add_eq_right_of_natDegree_lt h];omega
   rw[natDegree_add_eq_left_of_natDegree_lt h]
theorem B9T.mod32 (w:EHL L T N D j k m n a b c) (px:B9T L T N x)
 (xn:x≠0):x.natDegree%32=0:=by
 obtain ⟨u,v,hu,hv,rfl⟩:=px
 exact (B9T.eq0 w hu hv).2.1 xn
theorem HWy (w:B9A L T N j k m n) (hp:Ac9 p) (hq:Ac9 q)
 (hx:A1j L T x):∃ z u,A1j L T z/\ A1j L T u/\ DEX x u/\ x*(p*L+q*T)=z+u*N:=by
 obtain ⟨x,y,z,t,px,py,pz,pt,rfl⟩:=hx
 obtain ⟨a,b,c,d,l,e⟩:=LI w hp hq px py pz pt
 refine ⟨_,_,⟨_,_,_,_,a,b,c,d,rfl⟩,?_,l,e⟩
 have tl:A1j L T (t*L):=⟨0,0,t,0,⟨0,by simp⟩,⟨0,by simp⟩,pt,⟨0,by simp⟩,by simp [B1h]⟩
 exact (A1j.constant L T (Avy pt hp.p)).add (((A1j.constant L T py).add tl).scale hq.p)
def IkP (x p:F[X]):Prop:=p≠0→p.natDegree+32<=x.natDegree
theorem LXk (w:EHL L T N D j k m n a b c)
 (hp:Ac9 p) (hq:Ac9 q) (hr:Ac9 r) (hb:B9T L T N M):
 ∃ A B,B9T L T N A/\ IkP M B/\ M*(p*L+q*T+r*N)=A+B*D:=by
 obtain ⟨x,y,hx,hy,rfl⟩:=hb
 obtain ⟨s,u,hs,hu,lu,eu⟩:=HWy w.toB9A hp hq hx
 obtain ⟨t,v,ht,hv,lv,ev⟩:=HWy w.toB9A hp hq hy
 have h:=hv.add (hy.scale hr.p)
 obtain ⟨o,g,ho,hg,lg,eg⟩:=HWy w.toB9A w.pa w.pb h
 have row:B9T L T N (s+o+(t+x*r+u+(v+y*r)*c+g)*N):=
  ⟨_,_,hs.add ho,(((ht.add (hx.scale hr.p)).add hu).add (h.scale w.pc.p)).add hg,rfl⟩
 refine ⟨_,v+y*r,row,?_,?_⟩
 . intro nz
   have yn:y≠0:=by
    intro e
    have vz:v=0:=by
     by_contra vi
     have:=lv vi
     rw[e,natDegree_zero] at this;omega
    simp [vz,e] at nz
   have dy:=(B9T.eq0 w hx hy).2.2.1 yn
   have dv:v.natDegree<=y.natDegree:=by
    by_cases z:v=0
    . simp [z]
    have:=lv z;omega
   have dr:(y*r).natDegree<=y.natDegree:=natDegree_mul_le.trans (by rw[hr.d,add_zero])
   have:=(natDegree_add_le v (y*r)).trans (max_le dv dr)
   omega
 . linear_combination eu+N*ev+(v+y*r)*w.nn+eg
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
theorem IjC {x y z:F[X]} (hx:Ac9 x) (hy:Ac9 y) (hz:Ac9 z):Ac9 (x-y*z):=by
  have e:x-y*z=x+y*z:=by
    rw[sub_eq_iff_eq_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  constructor
  . rw[e];exact u2Q hx.p (Avy hy.p hz.p)
  apply Nat.eq_zero_of_le_zero
  exact (natDegree_sub_le _ _).trans (max_le hx.d.le
    (natDegree_mul_le.trans (Nat.add_le_add hy.d.le hz.d.le)))
variable {M P N Q V:F[X]} {i j:ℕ}
theorem Os6 (h:IkP M P) (dn:N.natDegree<=16) (ds:Q.natDegree<=j) (lo:j< i+16):
    DnO M (P*N*Q) i:=by
  intro nz
  have k:=h (left_ne_zero_of_mul (left_ne_zero_of_mul nz))
  have l:(P*N*Q).natDegree<=P.natDegree+N.natDegree+Q.natDegree:=
    natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)
  exact ⟨fun z=>by rw[z,natDegree_zero] at k;omega,by omega⟩
theorem LXr (h:IkP M P) (dn:N.natDegree<=16)
    (vn:V≠0) (qs:Q.natDegree<V.natDegree+16) (m':F[X]) (mn:m'≠0) (dm:m'.natDegree=j):
    BmO M (M*V*m'+P*N*Q*m') (V.natDegree+j):=by
  have l:=((FnP M).mul vn (rfl:V.natDegree=_)).mul mn dm
  rw[zero_add] at l
  exact l.add ((Os6 (Q:=Q) h dn le_rfl qs).mul dm.le)
variable {L T N D CE5 n₀ AE9 s₀ BPi BGU h₀ M U V W P Q R S E J K:F[X]} {i j k:ℕ}
private theorem Md (w:EHL L T N D CE5 n₀ AE9 s₀ BPi BGU h₀)
    (px:B9T L T N U) (py:B9T L T N V) (hx:BmO U P i) (hy:BmO V Q j)
    (ne:i%32≠j%32) (pn:P≠0) (qn:Q≠0):P.natDegree≠Q.natDegree:=by
  have a:=px.mod32 w (hx.nz pn)
  have b:=py.mod32 w (hy.nz qn)
  rw[(hx.2 (hx.nz pn)).2,(hy.2 (hy.nz qn)).2]
  intro t
  apply ne
  have p:=congrArg (fun v:ℕ=>v%32) t
  simpa only [Nat.add_mod _ i 32,Nat.add_mod _ j 32,a,b,zero_add,Nat.mod_mod] using p
private theorem P9 {Xv Yv Zv A B BBy:F[X]} {α β γ:ℕ}
    (w:EHL L T N D CE5 n₀ AE9 s₀ BPi BGU h₀)
    (px:B9T L T N Xv) (py:B9T L T N Yv) (pz:B9T L T N Zv)
    (hx:BmO Xv A α) (hy:BmO Yv B β) (hz:BmO Zv BBy γ)
    (xy:α%32≠β%32) (xz:α%32≠γ%32) (yz:β%32≠γ%32)
    (sum:A+B+BBy=0):Yv=0/\ Zv=0:=by
  have h:=M9 (d:=(0:F[X]))
    (Md w px py hx hy xy)
    (Md w px pz hx hz xz)
    (fun _ h=>False.elim (h rfl))
    (Md w py pz hy hz yz)
    (fun _ h=>False.elim (h rfl))
    (fun _ h=>False.elim (h rfl))
  have q:=h.1 (by rw[sum,add_zero])
  exact ⟨hy.zz q.2.1,hz.zz q.2.2.1⟩
theorem GZA {o r a b d g H c u Xv Yv Zv:F[X]}
    (w:EHL L T N D CE5 n₀ AE9 s₀ BPi BGU h₀)
    (pa:Ac9 a) (pb:Ac9 b) (pd:Ac9 d) (pg:Ac9 g)
    (po:Ac9 o) (pr:Ac9 r) (pH:Ac9 H) (pc:udn c) (pu:udn u)
    (en:E≠0) (vn:V≠0) (wn:W≠0)
    (dv:E.natDegree<V.natDegree+16)
    (dw:2*E.natDegree<W.natDegree+16)
    (xy:(2*E.natDegree)%32≠(V.natDegree+E.natDegree)%32)
    (xz:(2*E.natDegree)%32≠W.natDegree%32)
    (yz:(V.natDegree+E.natDegree)%32≠W.natDegree%32)
    (rv:R=V+(a*L+b*T+o*N+c)*E) (sw:R^2=W+H*(V*E)+(d*L+g*T+r*N+u)*E^2)
    (px:B9T L T N Xv) (py:B9T L T N Yv) (pz:B9T L T N Zv)
    (rel:Xv*E^2+Yv*R*E+Zv*R^2=0):Xv=0/\ Yv=0/\ Zv=0:=by
  have K6:=py.add (pz.scale pH.p)
  obtain ⟨Kl,AlY,ACX,l₁,jS⟩:=LXk w pa pb po K6
  obtain ⟨DUZ,A9Z,AM1,l₂,jO⟩:=LXk w (IjC pd pH pa) (IjC pg pH pb) (IjC pr pH po) pz
  have h:=((((px.add (py.scale pc)).add (pz.scale pu)).add ACX).add AM1)
  have s0:=(FnP (Xv+Yv*c+Zv*u+Kl+DUZ)).mul (pow_ne_zero 2 en) (natDegree_pow E 2)
  rw[zero_add] at s0
  have s1:=LXr l₁ w.dd vn dv _ en rfl
  have s2:=LXr (Q:=E^2) l₂ w.dd wn (by rw[natDegree_pow];exact dw) 1 one_ne_zero natDegree_one
  rw[mul_one,mul_one,add_zero] at s2
  have t:=P9 w h K6 pz s0 s1 s2 xy xz yz (by
    linear_combination rel -Yv*E*rv -Zv*sw -E^2*jS -E^2*jO)
  have Lw:Yv=0:=by simpa[t.2] using t.1
  exact ⟨by simpa[Lw,t.2,en] using rel,Lw,t.2⟩
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
variable {L T N D j k m n a b c p q r t x y z u v M:F[X]}
theorem Ac9.mul77 (h:Ac9 x) (g:Ac9 y):Ac9 (x*y):=
 ⟨Avy h.p g.p,Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by rw[h.d,g.d]))⟩
theorem Ac9.EIn (h:Ac9 x) (g:Ac9 y):Ac9 (x+y):=
 ⟨u2Q h.p g.p,Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by rw[h.d,g.d];decide))⟩
theorem O13 (w:EHL L T N D j k m n a b c)
 (hx:A1j L T x) (hy:A1j L T y):
 B9T L T N (x+y*L^4)/\ (x+y*L^4=0->x=0/\y=0):=by
 have sj:Ac9 j:=⟨w.pj,w.dj⟩
 have sn:Ac9 n:=⟨w.pn,w.dq⟩
 have sm:Ac9 m:=⟨w.pm,w.dm⟩
 obtain ⟨o,g,ho,hg,lg,eg⟩:=HWy w.toB9A (sn.EIn ((sj.mul77 sj).mul77 sj)) (sm.EIn (sj.mul77 sj)) hy
 have pp:=hx.add ((hy.scale (u2Q (Avy (Avy w.pj w.pj) w.pk) (Avy w.pk w.pk))).add ho)
 have v:L^4=N+((n+j*j*j)*L+(m+j*j)*T)+(j*j*k+k*k):=by
  rw[show 4=2*2 by decide,pow_mul,w.ll,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,w.tt,w.ll]
  ring
 have eq:x+y*L^4=x+(y*(j*j*k+k*k)+o)+(g+y)*N:=by
  rw[v];linear_combination eg
 refine ⟨⟨_,_,pp,hg.add hy,eq⟩,?_⟩
 intro e
 have z:=((B9T.eq0 w pp (hg.add hy)).1 (eq.symm.trans e)).2
 have gy:g=y:=by
  simpa only [add_assoc,CharTwo.add_self_eq_zero,add_zero,zero_add] using congrArg (fun t=>t+y) z
 have yz:y=0:=by
  by_contra yn
  rw[gy] at lg
  have:=lg yn;omega
 exact ⟨by simpa [yz] using e,yz⟩
theorem IvW (w:EHL L T N D j k m n a b c) (XY jS jO AGk ANq AN6 a₆ a₇:F[X]):
 let p:=XY^256+jS^256*L+jO^256*L^2+AGk^256*L^3+ANq^256*L^4+AN6^256*L^5+a₆^256*L^6+a₇^256*L^7
 B9T L T N p/\ (p=0->XY=0/\jS=0/\jO=0/\AGk=0/\ANq=0/\AN6=0/\a₆=0/\a₇=0):=by
 intro p
 have v:=BfT XY jS jO AGk w.dl w.dt w.pj w.pk w.ll
 have u:=BfT ANq AN6 a₆ a₇ w.dl w.dt w.pj w.pk w.ll
 have q:=O13 w v.1 u.1
 have e:p=(XY^256+jS^256*L+jO^256*L^2+AGk^256*L^3)+(ANq^256+AN6^256*L+a₆^256*L^2+a₇^256*L^3)*L^4:=by unfold p;ring
 rw[e]
 refine ⟨q.1,fun h=>?_⟩
 obtain ⟨r,s⟩:=q.2 h
 obtain ⟨a,b,c,d⟩:=v.2 r
 exact ⟨a,b,c,d,u.2 s⟩
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
open ucw uoI
def JuI:List BF64:=[HE 4396103948807705759,HE 11633079997705467418,HE 10262675492946651589,HE 18007914455893708085,HE 18301474935576762099]
def Cf0:List BF64:=[HE 6881470817764151227,HE 4527068180289204206,HE 1580255629201082437,HE 6883092119886456327,HE 15704001240770764507]
def BqS:List BF64:=[HE 726514178781580272,HE 14630101366969938301,HE 557456476906232246,HE 84635929386557498]
def M9k:BF64:=HE 7671868555301768
def M9l:BF64:=HE 7225884974884711506
def M9g:BF64:=HE 11677124383326883216
def M9h:BF64:=HE 9576953425637492254
def M9m:BF64:=HE 16221130941131767059
def Dtr:List BF64:=[HE 9365273550423700524,HE 12196315139988160447,HE 4351768033929145628,HE 13314419174675038603,HE 17020920402517488704,HE 1]
def M9i:BF64:=HE 2050277389904451117
def M9j:BF64:=HE 18073301694001084946
def M9n:BF64:=HE 11036987841905399171
def Cf2:BF64:=HE 7569165723121289138
def M9o:List BF64:=[HE 14507540657468855355,HE 9605351795903344506,HE 12650599774402462991,HE 6999958194050891920,HE 11585076597524068211,HE 5720810528518376241,HE 1]
private theorem Pe:sq C7L=
 plus (plus JuI (scale M9k BCk)) (scale M9l C7L):=by decide+kernel
private theorem Pn:AAZ=
 plus (plus (plus (plus Cf0 (scale M9g ABx)) (scale M9h BCk)) (scale M9m C7L)) (shift 8 Dtr):=by decide+kernel
private theorem Po:sq AAZ=
 plus (plus (plus (plus (plus BqS (scale Cf2 Cf0)) (scale M9i ABx)) (scale M9j BCk)) (scale M9n C7L)) (shift 8 M9o):=by decide+kernel
theorem IjF [IsAlgClosed F] (η:BF64→+*F):
 let L:=linear η ABx
 let R:=linear η AAZ
 ∃ T N D j k m n f g i a b o c d s r h u:F[X],
  EHL L T N D j k m n f g i/\ Ac9 a/\ Ac9 b/\ Ac9 o/\ udn c/\
  Ac9 d/\ Ac9 s/\ Ac9 r/\ Ac9 h/\ udn u/\
  BBq N/\ h=C (η Cf2)/\ R=linear η Cf0+(a*L+b*T+o*N+c)/\
  R^2=linear η BqS+h*linear η Cf0+(d*L+s*T+r*N+u):=by
 intro L R
 let σ:BF64→+*F[X]:=C.comp η
 have sm (x:BF64):Ac9 (σ x):=by
  obtain ⟨q,y⟩:=IsAlgClosed.exists_pow_nat_eq (η x) (n:=256) (by decide)
  exact ⟨⟨C q,by rw[<-map_pow,y];rfl⟩,natDegree_C _⟩
 obtain ⟨T,ALt,W₀,N,_,_,j,k,m,n,_,_,_,_,_,t,
    dt,_,_,dn,_,_,_,_,_,_,_,_,_,_,pj,pk,pm,pn,_,_,_,_,_,_,
    ll,tt,_,_,eT,_,_,eN,_,_,ej,_,em,en0,_,_,_,_,_,et⟩:=CUO η
 rw[et,add_zero] at tt
 have data:B9A L T N j k m n:=⟨udv η ABx 7 ujt.1 ujt.2,dt,dn,by rw[ej,natDegree_C],
   by rw[em,natDegree_C],by rw[en0,natDegree_C],pj,pk,pm,pn,ll,tt⟩
 refine ⟨T,N,linear η JuI,j,k,m,n,0,σ M9k,σ M9l,
   σ M9g,σ M9h,σ M9m,(linear η Dtr)^256,σ M9i,σ M9j,σ M9n,σ Cf2,(linear η M9o)^256,
   ⟨data,by rw[eN];exact udv η C7L 5 (by decide) (by decide+kernel),ujC η JuI 4 (by decide),
    ⟨⟨0,by simp⟩,natDegree_zero⟩,sm _,sm _,?_⟩,sm _,sm _,sm _,⟨_,rfl⟩,sm _,sm _,sm _,sm _,⟨_,rfl⟩,by rw[eN];exact add_linear _ _,rfl,?_,?_⟩
 . rw[eN,eT,zero_mul,zero_add]
   change (ucw.leval σ C7L Polynomial.X)^2=_
   rw[<-ucw.lsq,Pe,ucw.Agc,ucw.Agc,ucw.A4J,ucw.A4J]
   rfl
 . rw[eN,eT]
   change ucw.leval σ AAZ Polynomial.X=_
   rw[Pn,ucw.Agc,ucw.Agc,ucw.Agc,ucw.Agc,ucw.A4J,ucw.A4J,ucw.A4J,ucw.BXK]
   simp only [<-add_assoc]
   rfl
 . rw[eN,eT]
   change (ucw.leval σ AAZ Polynomial.X)^2=_
   rw[<-ucw.lsq,Po,ucw.Agc,ucw.Agc,ucw.Agc,ucw.Agc,ucw.Agc,ucw.A4J,ucw.A4J,ucw.A4J,ucw.A4J,ucw.BXK]
   simp only [<-add_assoc]
   rfl
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
open ucw uoI
def FJw (e r L:F[X]):Prop:=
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
  v00=0/\ v10=0/\ v20=0/\ v01=0/\ v11=0/\ v21=0/\ v02=0/\ v12=0/\ v22=0/\ v03=0/\ v13=0/\ v23=0/\ v04=0/\ v14=0/\ v24=0/\ v05=0/\ v15=0/\ v25=0/\ v06=0/\ v16=0/\ v26=0/\ v07=0/\ v17=0/\ v27=0
theorem HTX {e R L T N D j k m n f g i a b o c d s r h u V W:F[X]}
 (w:EHL L T N D j k m n f g i) (pa:Ac9 a) (pb:Ac9 b) (po:Ac9 o)
 (pc:udn c) (pd:Ac9 d) (ps:Ac9 s) (pr:Ac9 r) (ph:Ac9 h) (pu:udn u)
 (en:e≠0) (vn:V≠0) (wn:W≠0)
 (dv:e.natDegree<V.natDegree+16) (dw:2*e.natDegree<W.natDegree+16)
 (xy:(2*e.natDegree)%32≠(V.natDegree+e.natDegree)%32)
 (xz:(2*e.natDegree)%32≠W.natDegree%32)
 (yz:(V.natDegree+e.natDegree)%32≠W.natDegree%32)
 (rv:R=V+(a*L+b*T+o*N+c)*e) (sw:R^2=W+h*(V*e)+(d*L+s*T+r*N+u)*e^2):
 FJw e R L:=by
 intro v00 v10 v20 v01 v11 v21 v02 v12 v22 v03 v13 v23 v04 v14 v24 v05 v15 v25 v06 v16 v26 v07 v17 v27 hz
 have h0:=IvW w v00 v01 v02 v03 v04 v05 v06 v07
 have h1:=IvW w v10 v11 v12 v13 v14 v15 v16 v17
 have h2:=IvW w v20 v21 v22 v23 v24 v25 v26 v27
 obtain ⟨AFb,ALm,ANG⟩:=GZA w pa pb pd ps po pr ph pc pu en vn wn dv dw xy xz yz rv sw h0.1 h1.1 h2.1 (by linear_combination hz)
 obtain ⟨zv00,zv01,zv02,zv03,zv04,zv05,zv06,zv07⟩:=h0.2 AFb
 obtain ⟨zv10,zv11,zv12,zv13,zv14,zv15,zv16,zv17⟩:=h1.2 ALm
 obtain ⟨zv20,zv21,zv22,zv23,zv24,zv25,zv26,zv27⟩:=h2.2 ANG
 exact ⟨zv00,zv10,zv20,zv01,zv11,zv21,zv02,zv12,zv22,zv03,zv13,zv23,zv04,zv14,zv24,zv05,zv15,zv25,zv06,zv16,zv26,zv07,zv17,zv27⟩
theorem OpA [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e≠0)
 (hi:p.natDegree<e.natDegree+16)
 (g4:p.natDegree≠e.natDegree+4) (g8:p.natDegree≠e.natDegree+8):
 FJw e (e*linear η AAZ+p) (linear η ABx):=by
 obtain ⟨T,N,D,j,k,m,n,f,g,i,a,b,o,c,d,s,r,h,u,w,pa,pb,po,pc,pd,ps,pr,ph,pu,_,_,rv,sw⟩:=IjF η
 let V:=e*linear η Cf0+p
 let W:=e^2*linear η BqS+p^2-h*(p*e)
 have vx:(linear η Cf0).natDegree=16:=udv η Cf0 4 (by decide) (by decide+kernel)
 have wx:(linear η BqS).natDegree=8:=udv η BqS 3 (by decide) (by decide+kernel)
 have AUl:linear η Cf0≠0:=by intro v;rw[v,natDegree_zero] at vx;omega
 have AQi:linear η BqS≠0:=by intro v;rw[v,natDegree_zero] at wx;omega
 have dv:V.natDegree=e.natDegree+16:=by
  have d:=natDegree_mul en AUl
  unfold V
  rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 have dw:W.natDegree=max (2*e.natDegree+8) (2*p.natDegree):=by
  have q:=natDegree_mul (pow_ne_zero 2 en) AQi
  rw[natDegree_pow] at q
  have q':=(natDegree_pow p 2)
  have k:(h*(p*e)).natDegree<=p.natDegree+e.natDegree:=by
   exact natDegree_mul_le.trans (by rw [ph.d,zero_add];exact natDegree_mul_le)
  have dx:(e^2*linear η BqS+p^2).natDegree=max (2*e.natDegree+8) (2*p.natDegree):=by
   rcases lt_or_gt_of_ne g4 with t|t
   . rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
   rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
  unfold W
  rw[natDegree_sub_eq_left_of_natDegree_lt (by omega),dx]
 have vn:V≠0:=by intro z;rw[z,natDegree_zero] at dv;omega
 have wn:W≠0:=by intro z;rw[z,natDegree_zero] at dw;omega
 apply HTX w pa pb po pc pd ps pr ph pu en vn wn (by omega) (by omega)
    (by omega) (by omega) (by omega)
 . unfold V;rw[rv];ring
 . unfold W V;rw[add_pow_char _ _ 2,mul_pow,sw];ring
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
open ucw uoI
private theorem Q4 (η:BF64→+*F) {e p B J:F[X]}
    (he:0<e.natDegree) (WU:IsCoprime p e)
    (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η Cf0+p)
    (w:W=e^2*linear η BqS+p^2-C (η Cf2)*p*e-B*(V*e)-J*e^2):
    e.natDegree<=W.natDegree:=by
  by_contra! low
  obtain ⟨U,R,rl,eq⟩:=Dgq e p he
  have en:e≠0:=by intro z;rw[z,natDegree_zero] at he;omega
  have rn:R≠0:=by
    intro z
    have nd:e∣p:=⟨U,by rw[<-eq,z,zero_add]⟩
    have uni:=WU.isUnit_of_dvd' nd (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit uni
    omega
  let H:=C (η Cf2)+B
  let P:=linear η BqS+U^2-C (η Cf2)*U-B*(linear η Cf0+U)-J
  have id:W=e^2*P+(R^2-H*R*e):=by
    rw[w,v,<-eq,add_pow_char _ _ 2];unfold H P;ring
  have dh:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
  have dv:(R^2-H*R*e).natDegree<2*e.natDegree:=by
    have dn:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [natDegree_pow]
    omega
  have pz:P=0:=by
    by_contra hp
    have d:=natDegree_mul (pow_ne_zero 2 en) hp
    rw[natDegree_pow] at d
    rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at low
    omega
  have hz:H=0:=by
    by_contra hn
    have d:=natDegree_mul (mul_ne_zero hn rn) en
    rw[natDegree_mul hn rn,dh] at d
    have:=natDegree_pow R 2
    rw[id,pz,mul_zero,zero_add,natDegree_sub_eq_right_of_natDegree_lt (by omega)] at low
    omega
  have eb:B=C (η Cf2):=by
    rw [eq_neg_of_add_eq_zero_right hz,CharTwo.neg_eq]
  have q:linear η BqS+C (η Cf2)*linear η Cf0+0*linear η BCk+J+U^2=0:=by
    unfold P at pz
    rw[eb] at pz
    simp only[sub_eq_add_neg,CharTwo.neg_eq] at pz
    linear_combination pz-C (η Cf2)*U*CharTwo.two_eq_zero (R:=F[X])
  have ds:(U^2).derivative=0:=by
    rw [pow_two,derivative_mul,mul_comm U,CharTwo.add_self_eq_zero]
  have de:=congrArg derivative q
  rw [derivative_add,ds,add_zero,derivative_add,eq_C_of_natDegree_eq_zero j,
    derivative_C,add_zero,map_zero] at de
  have d:=congrArg (fun x:F[X]=>x.coeff 0) de
  have first (xs:List BF64):(linear η xs).coeff 1=η (pI xs 0):=uek η xs 0
  simp only [zero_mul,add_zero,coeff_derivative,coeff_zero,Nat.cast_zero,zero_add,mul_one,coeff_add,coeff_C_mul,first] at d
  have no:pI BqS 0+Cf2*pI Cf0 0≠0:=by decide+kernel
  exact (map_ne_zero η).mpr no (by rw[map_add,map_mul];simpa using d)
private def MN {K:Type} [Field K] (h AQi AzK CFP Cfy Ctw:K):=
 (((AQi^2+h^2*AzK)^2+h^6*CFP)^2+h^14*Cfy)^2+h^30*Ctw
private theorem Q8:
 MN Cf2 (pI BqS 0) (pI BqS 1) (pI BqS 2)
  (pI BqS 3) (pI BqS 4) ≠ 0:=by decide+kernel
private theorem Py (h AFb ALm ANG Aye:F):
 MN h (h*AFb) (AFb^2+h*ALm) (ALm^2+h*ANG) (ANG^2+h*Aye) (Aye^2)=0:=by
 unfold MN
 have h1:(h*AFb)^2+h^2*(AFb^2+h*ALm)=h^3*ALm:=by
  rw [mul_pow,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have h2:(h^3*ALm)^2+h^6*(ALm^2+h*ANG)=h^7*ANG:=by
  rw [mul_pow,<-pow_mul,show 3*2=6 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 have h3:(h^7*ANG)^2+h^14*(ANG^2+h*Aye)=h^15*Aye:=by
  rw [mul_pow,<-pow_mul,show 7*2=14 by decide,mul_add,<-add_assoc,CharTwo.add_self_eq_zero];ring
 rw [h1,h2,h3,mul_pow,<-pow_mul,show 15*2=30 by decide,CharTwo.add_self_eq_zero]
private theorem P7 (η:BF64→+*F) (A:F[X]) (da:A.natDegree<=8):
 0<(linear η BqS+A^2-C (η Cf2)*A).natDegree:=by
 by_contra! lo
 have step (n:ℕ):η (pI BqS n)=(A^2).coeff (2^n)+η Cf2*A.coeff (2^n):=by
  have hi:=coeff_eq_zero_of_natDegree_lt (lo.trans_lt (show 0<2^n by positivity))
  rw [coeff_sub,coeff_add,uek,coeff_C_mul] at hi
  have t:=eq_sub_of_add_eq (sub_eq_zero.mp hi)
  rw [t,sub_eq_add_neg,CharTwo.neg_eq,add_comm]
 have no:=(map_ne_zero η).mpr Q8
 simp only [MN,map_add,map_mul,map_pow,step,umz.EgX] at no
 apply no
 norm_num [coeff_eq_zero_of_natDegree_lt (da.trans_lt (show 8<16 by decide))]
 exact Py _ _ _ _ _
private theorem On (η:BF64→+*F) {e p:F[X]} (en:e≠0)
 (dp:p.natDegree<=e.natDegree+8):
 2*e.natDegree<(e^2*linear η BqS+p^2-C (η Cf2)*p*e).natDegree:=by
 obtain ⟨A,B,bl,ef⟩:∃ A B:F[X],B.natDegree<=e.natDegree/\ B+e*A=p:=by
  by_cases he:0<e.natDegree
  .obtain ⟨A,B,b,t⟩:=umz.Dgq e p he
   exact ⟨A,B,b.le,t⟩
  have ec:e=C (e.coeff 0):=eq_C_of_natDegree_eq_zero (by omega)
  have ne:e.coeff 0≠0:=by intro ha;rw[ha,map_zero] at ec;exact en ec
  have mul:e*C ((e.coeff 0)⁻¹)=1:=by
   calc
    _=C (e.coeff 0)*C ((e.coeff 0)⁻¹):=congrArg (·*C ((e.coeff 0)⁻¹)) ec
    _=1:=by rw[<-map_mul,mul_inv_cancel₀ ne,map_one]
  exact ⟨C ((e.coeff 0)⁻¹)*p,0,by simp,by rw[zero_add,<-mul_assoc,mul,one_mul]⟩
 have da:=umz.GBx A B e p _ en dp bl ef
 have o:=P7 η A da
 have nz:linear η BqS+A^2 -C (η Cf2)*A ≠0:=by
  intro z;rw [z,natDegree_zero] at o;omega
 have h:=natDegree_mul (pow_ne_zero 2 en) nz
 rw [natDegree_pow] at h
 have t:(B^2-C (η Cf2)*B*e).natDegree<=2*e.natDegree:=by
   apply (natDegree_sub_le _ _).trans
   rw [natDegree_pow]
   exact max_le (by omega) (natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega)))
 have eq:e^2*linear η BqS+p^2-C (η Cf2)*p*e=
   e^2*(linear η BqS+A^2-C (η Cf2)*A)+(B^2-C (η Cf2)*B*e):=by
  rw [<-ef,add_pow_char _ _ 2];ring
 rw [eq,natDegree_add_eq_left_of_natDegree_lt (by omega)]
 omega
theorem OVF [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e≠0)
 (hi:p.natDegree<e.natDegree+16)
 (g8:p.natDegree=e.natDegree+8->0<e.natDegree/\e.natDegree<16) (WU:IsCoprime p e):
 FJw e (e*linear η AAZ+p) (linear η ABx):=by
 obtain ⟨T,N,D,j,k,m,n,f,g,i,a,b,o,c,d,s,r,h,u,w,pa,pb,po,pc,pd,ps,pr,ph,pu,_,eh,rv,sw⟩:=IjF η
 let V:=e*linear η Cf0+p
 let AT4:=e^2*linear η BqS+p^2-h*(p*e)
 have vx:(linear η Cf0).natDegree=16:=udv η Cf0 4 (by decide) (by decide+kernel)
 have wx:(linear η BqS).natDegree=8:=udv η BqS 3 (by decide) (by decide+kernel)
 have AUl:linear η Cf0≠0:=by intro v;rw[v,natDegree_zero] at vx;omega
 have AQi:linear η BqS≠0:=by intro v;rw[v,natDegree_zero] at wx;omega
 have dv:V.natDegree=e.natDegree+16:=by
  have d:=natDegree_mul en AUl
  unfold V
  rw[natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 have vn:V≠0:=by intro z;rw[z,natDegree_zero] at dv;omega
 by_cases g:p.natDegree=e.natDegree+8
 . obtain ⟨he,sm⟩:=g8 g
   have dve:=natDegree_mul vn en
   have de:=natDegree_pow e 2
   obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=D9G AT4 (V*e) (e^2)
     (by omega) (by omega) (by omega)
   let W:=AT4-B*(V*e)-J*e^2
   change W.natDegree≠(V*e).natDegree at ne
   change W.natDegree≠(e^2).natDegree at nu
   have pw:W=e^2*linear η BqS+p^2-C (η Cf2)*p*e-B*(V*e)-J*e^2:=by
     unfold W AT4;rw[eh,mul_assoc]
   have low:=Q4 η he WU dB dJ V W rfl pw
   have wn:W≠0:=by intro z;rw[z,natDegree_zero] at low;omega
   have up:W.natDegree<=2*e.natDegree+16:=by
    apply lw.trans
    unfold AT4
    apply (natDegree_sub_le _ _).trans
    have:=ph.d
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by rw[natDegree_pow];omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add le_rfl natDegree_mul_le).trans (by omega)))
   have ph':Ac9 (h+B):=ph.EIn ⟨u6g dB,dB⟩
   have pu':udn (u+J):=u2Q pu (u6g dJ)
   apply HTX w pa pb po pc pd ps pr ph' pu' en vn wn (by omega) (by omega)
     (by omega) (by omega) (by omega)
   . unfold V;rw[rv];ring
   . unfold W AT4 V;rw[add_pow_char _ _ 2,mul_pow,sw];ring
 by_cases t:p.natDegree=e.natDegree+4
 . have low:2*e.natDegree<AT4.natDegree:=by
    unfold AT4
    rw[eh,<-mul_assoc]
    exact On η en (by omega)
   have up:AT4.natDegree<=2*e.natDegree+8:=by
    unfold AT4
    apply (natDegree_sub_le _ _).trans
    have:=ph.d
    have:=natDegree_pow e 2
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by rw[natDegree_pow];omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add le_rfl natDegree_mul_le).trans (by omega)))
   have wn:AT4≠0:=by intro z;rw[z,natDegree_zero] at low;omega
   apply HTX w pa pb po pc pd ps pr ph pu en vn wn (by omega) (by omega)
     (by omega) (by omega) (by omega)
   . unfold V;rw[rv];ring
   . unfold AT4 V;rw[add_pow_char _ _ 2,mul_pow,sw];ring
 exact OpA η en hi t g
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 15500
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75.oct
open Polynomial ucw uoI ujy
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
private theorem uq5 [PerfectRing F 2] (i:ℕ) (p:F[X]):
    ∃ q:F[X],residue 256 i p=Polynomial.X ^ i*q ^ 256:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>
    obtain ⟨a,ea⟩:=hp
    obtain ⟨b,eb⟩:=hq
    exact ⟨a+b,by rw [BGy,ea,eb,show (256:ℕ)=2 ^ 8 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
  | monomial n c=>
    by_cases eq:n % 256=i
    . have h:residue 256 i (monomial n c)=monomial n c:=by
        ext j
        by_cases k:n=j
        . subst j;simp [AVl,eq]
        . simp [AVl,coeff_monomial,k]
      let z:=((frobeniusEquiv F 2).symm^[8]) c
      have d:z ^ 256=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 8
      refine ⟨C z*Polynomial.X ^ (n/256),?_⟩
      rw [h, <-C_mul_X_pow_eq_monomial,mul_pow, <-map_pow,d, <-pow_mul,mul_left_comm, <-pow_add,
        show i+n/256*256=n by omega]
    . refine ⟨0,?_⟩
      rw [zero_pow (by decide:(256:ℕ) ≠ 0),mul_zero]
      ext j
      by_cases k:n=j
      . subst j;simp [AVl,eq]
      . simp [AVl,coeff_monomial,k]
private def project (i:ℕ) (p:F[X][X]):F[X][X]:=
 AddMonoidAlgebra.ofCoeff (p.coeff.filter (fun n=>n % 256=i))
private theorem K3 (i:ℕ) (p:F[X][X]) (n:ℕ):
 (project i p).coeff n=if n % 256=i then p.coeff n else 0:=by
 rw [project,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]
private theorem Kj (i:ℕ) (p q:F[X][X]):
 project i (p+q)=project i p+project i q:=by
 ext n
 simp only [K3,coeff_add]
 split_ifs<;>simp
private theorem L6 (i:ℕ) (a:F[X]) (p:F[X][X]):
 project i (C a*p)=C a*project i p:=by
 ext n
 simp only [K3,coeff_C_mul]
 split_ifs<;>simp
private theorem Ls (i:ℕ) (p:F[X][X]):
 project i (X^256*p)=X^256*project i p:=by
 ext n
 simp only [K3,coeff_X_pow_mul']
 split_ifs<;>simp<;>omega
private theorem Lq (i:ℕ) {p:F[X][X]} (dv:(X+C X)^256∣p):
 (project i p).eval X=0:=by
 obtain ⟨v,rfl⟩:=dv
 rw [show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,show (2:ℕ)^8=256 by decide,
  add_mul, <-map_pow,Kj,Ls,L6]
 simp [CharTwo.add_self_eq_zero]
private theorem Lo (i:ℕ) (p a:F[X]):
 (project i (C a*AFa p)).eval X=a*residue 256 i p:=by
 have eq:project i (AFa p)=AFa (residue 256 i p):=by
  ext n
  simp only [K3,AFa,coeff_map,AVl]
  split_ifs<;>simp
 rw [L6,eq,eval_mul,eval_C,AFa,eval_map,eval₂_C_X]
private theorem FF7 (p:F[X]):Bivariate.swap (AFa p)=C p:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp only [AFa,Polynomial.map_add,map_add] at*;rw [hp,hq]
 | monomial j x=>
   rw [<-C_mul_X_pow_eq_monomial]
   simp only [AFa,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
     map_mul,map_pow,Bivariate.swap_C_C,Bivariate.swap_Y]
private theorem FF8 (p:F[X]):Bivariate.swap (step p)=step p:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp only [step,AFa,Polynomial.map_add,add_comp,map_add] at*;rw [hp,hq]
 | monomial j x=>
   rw [<-C_mul_X_pow_eq_monomial]
   simp only [step,AFa,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
     mul_comp,C_comp,pow_comp,X_comp,map_mul,map_pow,map_add,Bivariate.swap_C_C,Bivariate.swap_Y,
     Bivariate.swap_C,add_comm]
private theorem EWT (p:F[X][X]) (i j:ℕ):
 ((Bivariate.swap p).coeff i).coeff j=(p.coeff j).coeff i:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp only [map_add,coeff_add,hp,hq]
 | monomial n p=>
   induction p using Polynomial.induction_on' with
   | add p q hp hq=>simp only [map_add,coeff_add,hp,hq]
   | monomial m c=>
     rw [Bivariate.swap_monomial_monomial]
     by_cases hi:m=i<;>by_cases hj:n=j<;>simp [coeff_monomial,Finsupp.single_apply, *]
private theorem LL {R:Finset F} (P:F[X][X])
 (small:(Bivariate.swap P).natDegree<R.card)
 (zero:∀ x∈R,X^256∣P.map (evalRingHom x)):
 (X+C X)^256∣taylorAlgHom X P:=by
 have u:X^256∣P:=by
  apply X_pow_dvd_iff.mpr
  intro j hj
  apply Dzu _ R
  . apply lt_of_le_of_lt _ small
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [<-EWT,coeff_eq_zero_of_natDegree_lt hi,coeff_zero]
  . intro x hx
    have h:=X_pow_dvd_iff.mp (zero x hx) j hj
    simpa using h
 simpa using _root_.map_dvd (taylorAlgHom X) u
variable {S:Source F} {p h l:F[X]}
private def loc (w:Fin 3 ->Fin 8 ->F[X]) (e p h l:F[X]):F[X][X]:=
 ∑ i,∑ j,step (w i j)*(C e*AFa h+C p)^i.val*C e^(2-i.val)*AFa l^j.val
private theorem AXZ {w:Fin 3 ->Fin 8 ->F[X]} {e:F[X]} {k d:ℕ}
 (dw:∀ i j,(w i j).natDegree<=k) (de:e.natDegree<=d) (dp:p.natDegree<=d):
 (Bivariate.swap (loc w e p h l)).natDegree<=k+2*d:=by
 simp only [loc,map_sum,map_mul,map_add,map_pow,FF8,FF7,Bivariate.swap_C]
 apply natDegree_sum_le_of_forall_le
 intro i _
 apply natDegree_sum_le_of_forall_le
 intro j _
 have m:(AFa e*C h+AFa p).natDegree<=d:=
  (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans
   (by rw [natDegree_C,add_zero];exact (AiC e).trans de)) ((AiC p).trans dp))
 apply natDegree_mul_le.trans
 rw [natDegree_pow,natDegree_C,mul_zero,add_zero]
 apply natDegree_mul_le.trans
 rw [natDegree_pow]
 apply (Nat.add_le_add natDegree_mul_le (Nat.mul_le_mul_left _ ((AiC e).trans de))).trans
 rw [natDegree_pow]
 apply (Nat.add_le_add_right (Nat.add_le_add ((EqY _).trans (dw i j)) (Nat.mul_le_mul_left _ m)) _).trans
 rw [add_assoc,<-add_mul,show i.val+(2-i.val)=2 by omega]
private theorem Ccm {A:Type} [CommRing A] (σ:F→+*A) (x y:A)
 (w:Fin 3 ->Fin 8 ->F[X]) (e p h l:F[X]):
 see σ y x (loc w e p h l)=
 ∑ i,∑ j,(w i j).eval₂ σ (x+y)*(e.eval₂ σ x*h.eval₂ σ y+p.eval₂ σ x)^i.val*
  (e.eval₂ σ x)^(2-i.val)*(l.eval₂ σ y)^j.val:=by
 simp only [loc,map_sum,map_mul,map_add,map_pow,A5b,FmC,BYq,add_comm]
private theorem LP {w:Fin 3 ->Fin 8 ->F[X]} (f:Frame S 256 8192 h l p)
 (rel:(∑ i,∑ j,w i j*h^i.val*S.U^j.val*(S.e^256)^(7-j.val))=0)
 (x:F) (hx:S.J.eval x=0/\ S.U.eval x=0/\ S.e.eval x ≠0):
 X^256∣(loc w S.e p h l).map (evalRingHom x):=by
 let I:=Ideal.span ({(X:F[X])^256}:Set F[X])
 let A:=F[X] ⧸ I
 let q:F[X]→+*A:=Ideal.Quotient.mk I
 rw [<-Ideal.mem_span_singleton,<-Ideal.Quotient.eq_zero_iff_mem]
 change q _=0
 rcases subsingleton_or_nontrivial A with hs|ht
 .exact Subsingleton.elim _ _
 letI:Nontrivial A:=ht
 let σ:F→+*A:=q.comp C
 let y:=q X
 let a:=σ x
 haveI:CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil:y^(2^8)=0:=by
  unfold y
  rw [<-map_pow]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have ev (t:F[X]):t.eval₂ σ a=σ (t.eval x):=eval₂_at_apply _ _
 have hu:IsUnit (S.e.eval₂ σ a):=by rw [ev];exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
 have hj:S.e.eval₂ σ a*h.eval₂ σ a=p.eval₂ σ a:=by
  have z:S.J.eval₂ σ a=0:=by rw [ev,hx.1,map_zero]
  rw [f.ej,eval₂_add,eval₂_mul,mul_comm] at z
  simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
 have hh:S.e.eval₂ σ a*h.eval₂ σ y+p.eval₂ σ a=S.e.eval₂ σ a*h.eval₂ σ (a+y):=by
  rw [f.high A σ a y,<-hj,mul_add,add_comm]
 have u:S.U.eval₂ σ (a+y)=l.eval₂ σ y*(S.e.eval₂ σ a)^256:=by
  have z:S.U.eval₂ σ a=0:=by rw [ev,hx.2.1,map_zero]
  rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow] at z
  rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.low A σ a y,
    show (256:ℕ)=2^8 by decide,CxH σ a y 8 nil,CxH σ a y 8 nil]
  linear_combination z
 have evQ:(q.comp (mapRingHom (evalRingHom x)))=
  (see σ y a):=by
  ext<;>simp [see,σ,a,y]
 change (q.comp (mapRingHom (evalRingHom x))) (loc w S.e p h l)=0
 rw [evQ]
 rw [Ccm,hh]
 apply (hu.pow 1792).mul_right_inj.mp
 rw [mul_zero]
 have vv:=congrArg (eval₂RingHom σ (a+y)) rel
 simp only [map_zero,map_sum,map_mul,map_pow,coe_eval₂RingHom,u,
   show (256:ℕ)=2^8 by decide,CxH σ a y 8 nil] at vv
 rw [<-mul_zero ((S.e.eval₂ σ a)^2),<-vv]
 simp only [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 rw [mul_pow,mul_pow]
 have ri:=show i.val+(2-i.val)=2 by omega
 have rj:=show j.val+(7-j.val)=7 by omega
 generalize (S.e.eval₂ σ a)=v
 have i2:v^i.val*v^(2-i.val)=v^2:=by rw [<-pow_add,ri]
 have j2:(v^(2^8))^j.val*(v^(2^8))^(7-j.val)=v^1792:=by rw [<-pow_add,rj,<-pow_mul];rfl
 linear_combination (w i j).eval₂ σ (a+y)*(h.eval₂ σ (a+y))^i.val*(l.eval₂ σ y)^j.val*
   (v^1792*i2-v^2*j2)
private theorem DUY (p:F[X]):
 taylorAlgHom X (step p)=AFa p:=by
 change taylor X (taylor X (AFa p))=_
 rw [taylor_taylor,CharTwo.add_self_eq_zero,taylor_zero]
private theorem Bjy (p:F[X]) (add:BBq p):
 taylorAlgHom X (AFa p)=C p+AFa p:=by
 have a:=add (F[X][X]) (C.comp C) (C X) X
 have b:eval₂RingHom ((C:F[X]→+*F[X][X]).comp C) (C X)=
   C.comp (RingHom.id F[X]):=by ext<;>simp
 have c:eval₂RingHom ((C:F[X]→+*F[X][X]).comp C) X=mapRingHom C:=by ext<;>simp
 have d:eval₂RingHom ((C:F[X]→+*F[X][X]).comp C) (C X+X)=
   (taylorAlgHom X).toRingHom.comp (mapRingHom C):=by
  have et (v:F[X][X]):(taylorAlgHom X) v=taylor X v:=rfl
  ext<;>simp [et,taylor_apply,add_comm]
 exact (DFunLike.congr_fun d p).symm.trans (a.trans
  (congrArg₂ (·+·) (DFunLike.congr_fun b p) (DFunLike.congr_fun c p)))
private def expand (e r L v00 v10 v20 v01 v11 v21 v02 v12 v22 v03 v13 v23 v04 v14 v24 v05 v15 v25 v06 v16 v26 v07 v17 v27:F[X]):F[X][X]:=
 C (e^2)*AFa v00+
 C (r*e)*AFa v10+
 C (r^2)*AFa v20+
 C (L*e^2)*AFa v01+
 C (L*r*e)*AFa v11+
 C (L*r^2)*AFa v21+
 C (L^2*e^2)*AFa v02+
 C (L^2*r*e)*AFa v12+
 C (L^2*r^2)*AFa v22+
 C (L^3*e^2)*AFa v03+
 C (L^3*r*e)*AFa v13+
 C (L^3*r^2)*AFa v23+
 C (L^4*e^2)*AFa v04+
 C (L^4*r*e)*AFa v14+
 C (L^4*r^2)*AFa v24+
 C (L^5*e^2)*AFa v05+
 C (L^5*r*e)*AFa v15+
 C (L^5*r^2)*AFa v25+
 C (L^6*e^2)*AFa v06+
 C (L^6*r*e)*AFa v16+
 C (L^6*r^2)*AFa v26+
 C (L^7*e^2)*AFa v07+
 C (L^7*r*e)*AFa v17+
 C (L^7*r^2)*AFa v27
private theorem kill [PerfectRing F 2] {e r L:F[X]} (ind:FJw e r L)
 (v00 v10 v20 v01 v11 v21 v02 v12 v22 v03 v13 v23 v04 v14 v24 v05 v15 v25 v06 v16 v26 v07 v17 v27:F[X])
 (van:(X+C X)^256∣expand e r L v00 v10 v20 v01 v11 v21 v02 v12 v22 v03 v13 v23 v04 v14 v24 v05 v15 v25 v06 v16 v26 v07 v17 v27):
 v00=0/\ v10=0/\ v20=0/\ v01=0/\ v11=0/\ v21=0/\ v02=0/\ v12=0/\ v22=0/\ v03=0/\ v13=0/\ v23=0/\ v04=0/\ v14=0/\ v24=0/\ v05=0/\ v15=0/\ v25=0/\ v06=0/\ v16=0/\ v26=0/\ v07=0/\ v17=0/\ v27=0:=by
 have pass (t:ℕ):
   residue 256 t v00=0/\ residue 256 t v10=0/\ residue 256 t v20=0/\ residue 256 t v01=0/\ residue 256 t v11=0/\ residue 256 t v21=0/\ residue 256 t v02=0/\ residue 256 t v12=0/\ residue 256 t v22=0/\ residue 256 t v03=0/\ residue 256 t v13=0/\ residue 256 t v23=0/\ residue 256 t v04=0/\ residue 256 t v14=0/\ residue 256 t v24=0/\ residue 256 t v05=0/\ residue 256 t v15=0/\ residue 256 t v25=0/\ residue 256 t v06=0/\ residue 256 t v16=0/\ residue 256 t v26=0/\ residue 256 t v07=0/\ residue 256 t v17=0/\ residue 256 t v27=0:=by
  have z:=Lq t van
  simp only [expand,Kj,eval_add,Lo] at z
  obtain ⟨v00',hv00⟩:=uq5 t v00
  obtain ⟨v10',hv10⟩:=uq5 t v10
  obtain ⟨v20',hv20⟩:=uq5 t v20
  obtain ⟨v01',CTn⟩:=uq5 t v01
  obtain ⟨v11',hv11⟩:=uq5 t v11
  obtain ⟨v21',hv21⟩:=uq5 t v21
  obtain ⟨v02',hv02⟩:=uq5 t v02
  obtain ⟨v12',hv12⟩:=uq5 t v12
  obtain ⟨v22',hv22⟩:=uq5 t v22
  obtain ⟨v03',hv03⟩:=uq5 t v03
  obtain ⟨v13',hv13⟩:=uq5 t v13
  obtain ⟨v23',hv23⟩:=uq5 t v23
  obtain ⟨v04',hv04⟩:=uq5 t v04
  obtain ⟨v14',hv14⟩:=uq5 t v14
  obtain ⟨v24',hv24⟩:=uq5 t v24
  obtain ⟨v05',hv05⟩:=uq5 t v05
  obtain ⟨v15',hv15⟩:=uq5 t v15
  obtain ⟨v25',hv25⟩:=uq5 t v25
  obtain ⟨v06',hv06⟩:=uq5 t v06
  obtain ⟨v16',hv16⟩:=uq5 t v16
  obtain ⟨v26',hv26⟩:=uq5 t v26
  obtain ⟨v07',hv07⟩:=uq5 t v07
  obtain ⟨v17',hv17⟩:=uq5 t v17
  obtain ⟨v27',hv27⟩:=uq5 t v27
  rw [hv00,hv10,hv20,CTn,hv11,hv21,hv02,hv12,hv22,hv03,hv13,hv23,hv04,hv14,hv24,hv05,hv15,hv25,hv06,hv16,hv26,hv07,hv17,hv27] at z ⊢
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=ind v00' v10' v20' v01' v11' v21' v02' v12' v22' v03' v13' v23' v04' v14' v24' v05' v15' v25' v06' v16' v26' v07' v17' v27' (by
   apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
   linear_combination z)
  simp
 have eq (v:F[X]) (z:∀ t,residue 256 t v=0):v=0:=by
  ext n
  simpa using congrArg (fun p:F[X]=>p.coeff n) (z (n%256))
 exact ⟨eq v00 (fun t=>(pass t).1),
   eq v10 (fun t=>(pass t).2.1),
   eq v20 (fun t=>(pass t).2.2.1),
   eq v01 (fun t=>(pass t).2.2.2.1),
   eq v11 (fun t=>(pass t).2.2.2.2.1),
   eq v21 (fun t=>(pass t).2.2.2.2.2.1),
   eq v02 (fun t=>(pass t).2.2.2.2.2.2.1),
   eq v12 (fun t=>(pass t).2.2.2.2.2.2.2.1),
   eq v22 (fun t=>(pass t).2.2.2.2.2.2.2.2.1),
   eq v03 (fun t=>(pass t).2.2.2.2.2.2.2.2.2.1),
   eq v13 (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.1),
   eq v23 (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.2.1),
   eq v04 (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.2.2.1),
   eq v14 (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   eq v24 (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   eq v05 (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   eq v15 (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   eq v25 (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   eq v06 (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   eq v16 (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   eq v26 (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   eq v07 (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   eq v17 (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
   eq v27 (fun t=>(pass t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩
private theorem ident {e:F[X]} (w:Fin 3 ->Fin 8 ->F[X]) (hh:BBq h) (ll:BBq l):
 taylorAlgHom X (loc w e p h l)=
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
 have ct (v:F[X]):taylorAlgHom X (C v)=C v:=taylor_C _ _
 simp only [loc,map_sum,map_mul,map_add,map_pow,ct,DUY,Bjy _ hh,Bjy _ ll,
   Fin.sum_univ_three,Fin.sum_univ_eight,show (3:Fin 8).val=3 by rfl,show (4:Fin 8).val=4 by rfl,show (5:Fin 8).val=5 by rfl,show (6:Fin 8).val=6 by rfl,show (7:Fin 8).val=7 by rfl,Fin.val_zero,Fin.val_one,Fin.val_two,Nat.sub_zero,
   show (2:ℕ)-1=1 by decide,Nat.sub_self,pow_zero,pow_one,mul_one]
 simp only [expand,AFa,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
   show ∀ a b:F[X][X],(a+b)^7=(a+b)^4*(a+b)^3 from fun a b=>by rw [<-pow_add],
   show ∀ a b:F[X][X],(a+b)^6=(a+b)^4*(a+b)^2 from fun a b=>by rw [<-pow_add],
   show ∀ a b:F[X][X],(a+b)^5=(a+b)^4*(a+b) from fun a b=>by rw [<-pow_succ],
   show ∀ a b:F[X][X],(a+b)^4=a^4+b^4 from fun a b=>add_pow_expChar_pow a b 2 2,
   show ∀ a b:F[X][X],(a+b)^3=(a^2+b^2)*(a+b) from fun a b=>by rw [pow_succ,add_pow_char _ _ 2],
   add_pow_char _ _ 2]
 ring_nf
 simp only [CharTwo.two_eq_zero,mul_zero,add_zero,zero_add]
private theorem L7 [PerfectRing F 2] {c:ℕ} {R:Finset F} (f:Frame S 256 8192 h l p)
 (rt:A0L S R) (Qm:46*c+2*c<R.card) (de:S.e.natDegree<=c) (dp:p.natDegree<=c)
 (ind:FJw S.e (S.e*h+p) l)
 (w:Fin 3 ->Fin 8 ->F[X]) (dw:∀ i j,(w i j).natDegree<=46*c)
 (van:(∑ i,∑ j,w i j*h^i.val*S.U^j.val*(S.e^256)^(7-j.val))=0):
 ∀ i j,w i j=0:=by
 have dv:=LL (loc w S.e p h l) ((AXZ dw de dp).trans_lt Qm)
  (fun x hx=>LP f van x (rt _ hx))
 rw [ident w f.high f.low] at dv
 obtain ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23⟩:=kill ind _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dv
 simp only [z22,z23,zero_mul,add_zero] at z21
 simp only [z23,zero_mul,add_zero] at z20
 simp only [z22,zero_mul,add_zero] at z19
 simp only [z19,z20,z21,z22,z23,zero_mul,add_zero] at z18
 simp only [z23,zero_mul,add_zero] at z17
 simp only [z22,zero_mul,add_zero] at z16
 simp only [z16,z17,z21,z22,z23,zero_mul,add_zero] at z15
 simp only [z17,z20,z23,zero_mul,add_zero] at z14
 simp only [z16,z19,z22,zero_mul,add_zero] at z13
 simp only [z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,zero_mul,add_zero] at z12
 simp only [z23,zero_mul,add_zero] at z11
 simp only [z22,zero_mul,add_zero] at z10
 simp only [z10,z11,z21,z22,z23,zero_mul,add_zero] at z9
 simp only [z11,z20,z23,zero_mul,add_zero] at z8
 simp only [z10,z19,z22,zero_mul,add_zero] at z7
 simp only [z7,z8,z9,z10,z11,z18,z19,z20,z21,z22,z23,zero_mul,add_zero] at z6
 simp only [z11,z17,z23,zero_mul,add_zero] at z5
 simp only [z10,z16,z22,zero_mul,add_zero] at z4
 simp only [z4,z5,z9,z10,z11,z15,z16,z17,z21,z22,z23,zero_mul,add_zero] at z3
 simp only [z5,z8,z11,z14,z17,z20,z23,zero_mul,add_zero] at z2
 simp only [z4,z7,z10,z13,z16,z19,z22,zero_mul,add_zero] at z1
 simp only [z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,zero_mul,add_zero] at z0
 intro s t
 fin_cases s<;>fin_cases t<;>first | exact z0 | exact z1 | exact z2 | exact z3 | exact z4 | exact z5 | exact z6 | exact z7 | exact z8 | exact z9 | exact z10 | exact z11 | exact z12 | exact z13 | exact z14 | exact z15 | exact z16 | exact z17 | exact z18 | exact z19 | exact z20 | exact z21 | exact z22 | exact z23
theorem LXK [PerfectRing F 2] {R:Finset F} (f:Frame S 256 8192 h l p)
 (rt:A0L S R) (dh:h.natDegree=8192)
 (ind:FJw S.e (S.e*h+p) l):
 23*R.card<=16384+7*S.U.natDegree+46*(S.U.natDegree/256):=by
 let c:=S.U.natDegree/256
 have Mp:256*c<=S.U.natDegree:=by unfold c;omega
 by_cases small:R.card<=48*c
 . omega
 have top:=f.top
 have N6:c=S.U.natDegree/256:=rfl
 have de:S.e.natDegree<=c:=by omega
 have dp:p.natDegree<=c:=by omega
 have ax:=f.u4e dh (by decide) c (by omega)
 obtain ⟨_,_,pu,pv⟩:=f.pack le_rfl
 let B (z:Fin 3 × Fin 8 × Fin (46*c+1)):F[X]:=
   h ^ z.1.val*S.U ^ z.2.1.val*(S.e^256)^(7-z.2.1.val)*X^z.2.2.val
 have pk (z):ABj S 2 (7*S.ℓ) (2*c+(46*c)) (B z):=by
  have p1:ABj S 2 0 (2*c) (h^z.1.val):=by
   have q:=(ax.1.pow (2-z.1.val)).mul (ax.2.pow z.1.val)
   have hz:z.1.val<=2:=by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <-add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2:ABj S 0 (7*S.ℓ) 0 (S.U ^ z.2.1.val*(S.e^256)^(7-z.2.1.val)):=by
   have q:=(pu.pow z.2.1.val).mul (pv.pow (7-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,<-add_mul,show z.2.1.val+(7-z.2.1.val)=7 by omega,
     f.len] at q
   rw [f.len]
   exact q
  simpa only [B,add_zero,zero_add,<-mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
    (c':=2*c+(46*c)) (by omega)
 have deg (z):(B z).natDegree<=16384+7*S.U.natDegree+(46*c):=by
  have d1:(h^z.1.val).natDegree<=16384:=by rw [natDegree_pow,dh];omega
  have d2:(S.U^z.2.1.val*(S.e^256)^(7-z.2.1.val)).natDegree<=7*S.U.natDegree:=by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree<=S.U.natDegree by omega)) _).trans
   rw [<-add_mul,show z.2.1.val+(7-z.2.1.val)=7 by omega]
  unfold B
  rw [mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow];omega))
 have good (w:Fin 3 × Fin 8 × Fin (46*c+1) ->F) (nz:w≠0):
  (∑ z,C (w z)*B z)≠0:=by
  intro hz
  let r (i:Fin 3) (j:Fin 8):F[X]:=row (fun t:Fin (46*c+1)=>w (i,j,t))
  have van:(∑ i,∑ j,r i j*h^i.val*S.U^j.val*(S.e^256)^(7-j.val))=0:=by
   rw [<-hz,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   rw [Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have zr:=L7 (c:=c) f rt (by omega) de dp ind r (fun _ _=>BYu _) van
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t:Fin (46*c+1)=>w (i,j,t)) (zr i j) t
 have cnt:(2*c+(46*c)+1)*23<Fintype.card (Fin 3 × Fin 8 × Fin (46*c+1)):=by
   simp only [Fintype.card_prod,Fintype.card_fin]
   omega
 obtain ⟨Q,qn,qd,MG⟩:=BhN S B 2 (7*S.ℓ) (2*c+(46*c)) 23 _ pk deg good
    (by rw [f.len];decide) cnt
 have bound:Cut S ((16384+7*S.U.natDegree+(46*c))/23):=⟨23,by decide,Q,qn,by omega,MG⟩
 have cc:=BMD bound rt
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.rect75.oct
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
open ujy
variable {S:Source F} {p h l:F[X]} {G:Finset F}
theorem O8f (f:Frame S 256 8192 h l p) (rt:A0L S G) (dh:h.natDegree=8192)
 (he:S.e.natDegree=16) (dp:p.natDegree=24):G.card<=2790:=by
 have top:=f.top
 obtain ⟨_,_,pu,_⟩:=f.pack le_rfl
 let i (z:Fin 20):=z.val/4
 let k (z:Fin 20):=z.val%4
 have use:=Trunc.IdY f rt dh (by omega) (t:=2048) (u:=0) (T:=S.U) (by decide)
   (by omega) (by rw[zero_mul];exact pu) 4 3 1824 19 20 38912 i k
   (by unfold i k;decide) (by unfold i k;decide)
   (by intro z y m n hm hn eq;unfold i k at eq;apply Fin.ext;omega)
   (by decide) (by decide) (by omega)
 omega
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
open ucw uoI ujy
theorem OfT [IsAlgClosed F] (η:BF64→+*F) {e p:F[X]} (en:e≠0)
 (O1:p.natDegree=e.natDegree+32):
 FJw e (e*linear η AAZ+p) (linear η ABx) \/
 ∃ H P:F[X],BBq H/\ H.natDegree=8192/\ P.natDegree<=e.natDegree+29/\
    H*e+P=linear η AAZ*e+p:=by
 obtain ⟨T,N,D,j,k,m,n,f,g,i,a,b,o,c,d,s,r,h,u,w,pa,pb,po,pc,pd,ps,pr,ph,pu,na,_,rv,sw⟩:=IjF η
 have dn:=w.ne
 have nn:N≠0:=by intro t;rw[t,natDegree_zero] at dn;omega
 have de:=natDegree_mul nn en
 obtain ⟨K,dk,le,ne,_⟩:=CWv p (N*e) (by omega)
 let P:=p-K*(N*e)
 have lt:P.natDegree<e.natDegree+32:=by unfold P;omega
 have eq:p=P+K*(N*e):=by unfold P;ring
 by_cases low:P.natDegree<=e.natDegree+29
 . right
   refine ⟨linear η AAZ+K*N,P,?_,?_,low,?_⟩
   . rw [eq_C_of_natDegree_eq_zero dk]
     intro A _ _ σ x y
     simp only [eval₂_add,eval₂_mul,eval₂_C,na A σ x y,add_linear η AAZ A σ x y]
     ring
   . have l:=(natDegree_mul_le (p:=K) (q:=N))
     have d:(linear η AAZ).natDegree=8192:=udv η AAZ 13 unA.1 unA.2
     rw[natDegree_add_eq_left_of_natDegree_lt (by omega),d]
   . linear_combination -eq
 left
 have pk:Ac9 K:=⟨u6g dk,dk⟩
 have MP:Ac9 (K^2):=by rw[pow_two];exact pk.mul77 pk
 let V:=e*linear η Cf0+P
 let W:=e^2*(linear η BqS+K^2*D)+P^2-h*(P*e)
 have vx:(linear η Cf0).natDegree=16:=udv η Cf0 4 (by decide) (by decide+kernel)
 have wx:(linear η BqS).natDegree=8:=udv η BqS 3 (by decide) (by decide+kernel)
 have dv:V.natDegree=P.natDegree:=by
   unfold V
   have h:=(natDegree_mul_le (p:=e) (q:=linear η Cf0))
   rw[natDegree_add_eq_right_of_natDegree_lt (by omega)]
 have dw:W.natDegree=2*P.natDegree:=by
   have APg:(linear η BqS+K^2*D).natDegree<=16:=
     (natDegree_add_le _ _).trans (max_le (by omega)
      (natDegree_mul_le.trans (by rw[MP.d,zero_add];exact w.dd)))
   have AHl:(e^2*(linear η BqS+K^2*D)).natDegree<=2*e.natDegree+16:=
     natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow _ _).le APg)
   have AHT:(h*(P*e)).natDegree<=P.natDegree+e.natDegree:=
     natDegree_mul_le.trans (by rw[ph.d,zero_add];exact natDegree_mul_le)
   have MDV:=natDegree_pow P 2
   unfold W
   rw[natDegree_sub_eq_left_of_natDegree_lt (by rw[natDegree_add_eq_right_of_natDegree_lt (by omega)];omega),
     natDegree_add_eq_right_of_natDegree_lt (by omega),MDV]
 have vn:V≠0:=by intro t;rw[t,natDegree_zero] at dv;omega
 have wn:W≠0:=by intro t;rw[t,natDegree_zero] at dw;omega
 apply HTX w pa pb (po.EIn pk) pc (pd.EIn (MP.mul77 w.pa)) (ps.EIn (MP.mul77 w.pb))
   (pr.EIn (MP.mul77 w.pc)) ph pu en vn wn (by omega) (by omega)
   (by omega) (by omega) (by omega)
 . unfold V;rw[rv,eq];ring
 . unfold W V;rw[eq,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,sw,
     mul_pow K,mul_pow N,w.nn];ring
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
open ujy uoI ucw
variable {S:Source F} {G:Finset F} {p:F[X]}
theorem Onc (η:BF64→+*F)
 (f:Frame S 256 8192 (linear η AAZ) (linear η ABx) p) (rt:A0L S G)
 (O1:p.natDegree=S.e.natDegree+32) (lo:48<=p.natDegree) (hi:p.natDegree<=67)
 (B3E:Trunc.BQv η S.e p):2816*G.card+105984<=4194304+790*S.U.natDegree:=by
 obtain ⟨t,T,e,dt,pt⟩:=LVs η f O1 B3E
 have dh:=udv η AAZ 13 unA.1 unA.2
 have top:=f.top
 have use:=Trunc.IdY f rt dh (by omega) (by omega:0<t) dt (u:=1) (by rw[one_mul];exact pt)
 rcases e with rfl|⟨d,dt'⟩
 . let i (z:Fin 9):=z.val/2
   let k (z:Fin 9):=z.val%2
   have q:=use 4 1 (32*p.natDegree) 8 9 32768 i k
      (by unfold i k;decide) (by unfold i k;decide)
      (by intro z y m n hm hn eq;unfold i k at eq;apply Fin.ext;omega)
      (by decide) (by decide) (by omega)
   omega
 let i (z:Fin 12):=if z.val=11 then 4 else z.val/3
 let k (z:Fin 12):=if z.val=11 then 0 else z.val%3
 have c:∀ z,i z+1*k z<=4/\ k z<=2:=by unfold i k;decide
 have high (z):8192*i z+t*k z<=32768:=by
   have l:=c z
   have m:=Nat.mul_le_mul_right (k z) dt'
   omega
 have sep (z y:Fin 12) (m n:ℕ) (hm:m<=12*p.natDegree) (hn:n<=12*p.natDegree)
   (eq:8192*i z+t*k z+m=8192*i y+t*k y+n):z=y:=by
   have l:=Nat.mul_le_mul_left t (c z).2
   have r:=Nat.mul_le_mul_left t (c y).2
   have iz:i z=i y:=by omega
   have kz:k z=k y:=by
     rcases lt_trichotomy (k z) (k y) with h|h|h
     . have:=Nat.mul_le_mul_left t (show k z+1<=k y by omega)
       rw[mul_add,mul_one] at this;omega
     . exact h
     have:=Nat.mul_le_mul_left t (show k y+1<=k z by omega)
     rw[mul_add,mul_one] at this;omega
   exact (show ∀ z y,i z=i y ->k z=k y ->z=y by unfold i k;decide) z y iz kz
 have q:=use 4 2 (12*p.natDegree) 9 12 32768 i k c high sep (by decide) (by decide) (by omega)
 omega
theorem Ost [IsAlgClosed F] (η:BF64→+*F)
 (f:Frame S 256 8192 (linear η AAZ) (linear η ABx) p) (rt:A0L S G)
 (hi:S.e.natDegree+17<=p.natDegree):
 5888*G.card<=4194304+1838*S.U.natDegree \/(4352+256*S.e.natDegree<=S.U.natDegree/\ (3840*G.card<=6291456+813*S.U.natDegree \/16384+256*S.e.natDegree<=S.U.natDegree \/
   (S.U.natDegree=256*S.e.natDegree+8192/\ (S.U.natDegree<=9216 \/15872<=S.U.natDegree \/2816*G.card+105984<=4194304+790*S.U.natDegree)))):=by
 have top:=f.top
 have hd:=udv η AAZ 13 unA.1 unA.2
 by_cases O1:p.natDegree=S.e.natDegree+32
 . by_cases bd:S.U.natDegree<=9216 \/15872<=S.U.natDegree
   . right;omega
   have WU:IsCoprime p S.e:=by
     obtain ⟨a,b,ab⟩:=f.red
     rw[f.ej] at ab
     refine ⟨a,a*linear η AAZ+b,?_⟩
     linear_combination ab
   rcases OfT η f.en O1 with ind|⟨H,P,ah,dh,dp,eq⟩
   . have v:=oct.LXK f rt hd ind
     left;omega
   have go (ind:C6y S.e (S.e*linear η AAZ+p) (linear η ABx)):
       2816*G.card+105984<=4194304+790*S.U.natDegree:=by
     have ej:S.J=H*S.e+P:=f.ej.trans eq.symm
     have t:S.e*H+P=S.e*linear η AAZ+p:=by rwa[mul_comm S.e,mul_comm S.e]
     exact sm.OkF f ej ah rt dh O1 dp (by rw[t];exact ind)
   right
   by_cases sm:S.e.natDegree<16
   . have k:=go (LVw η f.en WU (by omega) sm O1)
     omega
   rcases LVx η f.en WU (by omega) O1 with ind|B3E
   . have k:=go ind;omega
   have k:=Onc η f rt O1 (by omega) (by omega) B3E
   omega
 right
 rcases LJp η f rt with t|⟨t,_⟩|t|t<;>omega
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9600
namespace ProximityPrize.SubmissionBinaryLower.ucG.rect75
open Polynomial umz
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
open ucw uoI ujy
variable {S:Source F} {p:F[X]} {G:Finset F}
theorem IeP [IsAlgClosed F] (η:BF64→+*F)
 (f:Frame S 256 8192 (linear η AAZ) (linear η ABx) p)
 (rt:A0L S G):
 5888*G.card<=4194304+1838*S.U.natDegree \/S.U.natDegree<=2048 \/
 (S.U.natDegree=256*S.e.natDegree+2048/\ (6400<=S.U.natDegree \/(S.U.natDegree=6144/\ G.card<=2790))) \/(S.U.natDegree=256*S.e.natDegree+4096/\ (S.U.natDegree<=5376 \/5632<=S.U.natDegree)) \/(4352+256*S.e.natDegree<=S.U.natDegree/\ (3840*G.card<=6291456+813*S.U.natDegree \/16384+256*S.e.natDegree<=S.U.natDegree \/
   (S.U.natDegree=256*S.e.natDegree+8192/\ (S.U.natDegree<=9216 \/15872<=S.U.natDegree \/2816*G.card+105984<=4194304+790*S.U.natDegree)))):=by
 have top:=f.top
 by_cases lo:p.natDegree<S.e.natDegree+16
 . by_cases O1:p.natDegree=S.e.natDegree+8->0<S.e.natDegree/\ S.e.natDegree<16
   . have WU:IsCoprime p S.e:=by
      obtain ⟨a,b,ab⟩:=f.red
      rw[f.ej] at ab
      refine ⟨a,a*linear η AAZ+b,?_⟩
      linear_combination ab
     have ind:=OVF η f.en lo O1 WU
     have t:=oct.LXK f rt (udv η AAZ 13 unA.1 unA.2) ind
     left;omega
   by_cases e16:S.e.natDegree=16/\ p.natDegree=24
   . have b:=O8f f rt (udv η AAZ 13 unA.1 unA.2) e16.1 e16.2
     right;omega
   right;omega
 by_cases eq:p.natDegree=S.e.natDegree+16
 . right;omega
 rcases Ost η f rt (by omega) with h|h
 . exact .inl h
 exact .inr (.inr (.inr (.inr h)))
end ProximityPrize.SubmissionBinaryLower.ucG.rect75
end
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
local notation "emb" => (algebraMap BF64 K)
private theorem CFO (xs:List BF64):
 (linear emb xs).map jK=linear ((jK).comp emb) xs:=by
 have e:(mapRingHom jK).comp (C.comp emb)=C.comp ((jK).comp emb):=by ext;simp
 unfold linear
 have h:=Dzp (C.comp emb) (mapRingHom jK) xs (Polynomial.X:K[X])
 rw[e] at h
 simpa using h
theorem Frame.quadBound76 {S:Source K} {p:K[X]}
 (f:Frame S 256 8192 (linear emb AAZ) (linear emb ABx) p):
 ∃ M:ℕ,Witness S M/\ (3840*M<=6291456+813*S.U.natDegree \/
 (S.U.natDegree=256*S.e.natDegree+4096/\ (S.U.natDegree=4096 \/8192<=S.U.natDegree/\ (3072*M<=4194304+786*S.U.natDegree \/29184<=S.U.natDegree))) \/
 (256*S.e.natDegree+8192<=S.U.natDegree/\ (2816*M<=4194304+790*S.U.natDegree \/17408<=S.U.natDegree))):=by
 let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
 have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
 have WU:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
 have cr:IsCoprime A.U (A.e^A.ℓ):=by
  change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
  rw[<-Polynomial.map_pow]
  exact f.AsZ.map (mapRingHom jK)
 have raw:Frame A 256 8192 (linear ((jK).comp emb) AAZ) (linear ((jK).comp emb) ABx) (p.map jK):=by
  refine ⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
   (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,WU,cr,add_linear _ _,add_linear _ _,?_,?_,?_,?_⟩
  .change S.J.map jK=_
   rw[f.ej,Polynomial.map_add,Polynomial.map_mul,CFO]
  .change S.U.map jK=_
   rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,CFO]
  .change (S.J.map jK).natDegree=(S.e.map jK).natDegree+8192
   rw[natDegree_map,natDegree_map,f.jd]
  .change (S.U.map jK).natDegree=max (256*(S.e.map jK).natDegree+256/2) (256*(p.map jK).natDegree)
   rw[natDegree_map,natDegree_map,natDegree_map,f.top]
 let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
 have rt:ujy.A0L A R:=by
  intro x hx
  obtain ⟨u,v⟩:=Finset.mem_filter.mp hx
  have hu:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
  refine ⟨v,hu,?_⟩
  intro ne
  obtain ⟨b,c,eq⟩:=WU
  have hh:=congrArg (Polynomial.eval x) eq
  simp [eval_add,eval_mul,v,ne] at hh
 have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
 have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
 have Dmw:=rect75.OlO _ raw rt
 rw[nd,ne] at Dmw
 refine ⟨R.card,?_,Dmw⟩
 let Q:=∏ a∈R,(Polynomial.X-C a)
 have qn:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
 have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
 refine ⟨1,by decide,Q,qn,by omega,?_⟩
 intro x hx hu
 have mem:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
 apply (rootMultiplicity_pos qn).mpr
 exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ mem)
theorem Frame.octBound77 {S:Source K} {p:K[X]}
 (f:Frame S 256 8192 (linear emb AAZ) (linear emb ABx) p):
 ∃ M:ℕ,Witness S M/\ (5888*M<=4194304+1838*S.U.natDegree \/S.U.natDegree<=2048 \/
 (S.U.natDegree=256*S.e.natDegree+2048/\ (6400<=S.U.natDegree \/(S.U.natDegree=6144/\ M<=2790))) \/(S.U.natDegree=256*S.e.natDegree+4096/\ (S.U.natDegree<=5376 \/5632<=S.U.natDegree)) \/(4352+256*S.e.natDegree<=S.U.natDegree/\ (3840*M<=6291456+813*S.U.natDegree \/16384+256*S.e.natDegree<=S.U.natDegree \/
   (S.U.natDegree=256*S.e.natDegree+8192/\ (S.U.natDegree<=9216 \/15872<=S.U.natDegree \/2816*M+105984<=4194304+790*S.U.natDegree))))):=by
 let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
 have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
 have WU:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
 have cr:IsCoprime A.U (A.e^A.ℓ):=by
  change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
  rw[<-Polynomial.map_pow]
  exact f.AsZ.map (mapRingHom jK)
 have raw:Frame A 256 8192 (linear ((jK).comp emb) AAZ) (linear ((jK).comp emb) ABx) (p.map jK):=by
  refine ⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
   (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,WU,cr,add_linear _ _,add_linear _ _,?_,?_,?_,?_⟩
  .change S.J.map jK=_
   rw[f.ej,Polynomial.map_add,Polynomial.map_mul,CFO]
  .change S.U.map jK=_
   rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,CFO]
  .change (S.J.map jK).natDegree=(S.e.map jK).natDegree+8192
   rw[natDegree_map,natDegree_map,f.jd]
  .change (S.U.map jK).natDegree=max (256*(S.e.map jK).natDegree+256/2) (256*(p.map jK).natDegree)
   rw[natDegree_map,natDegree_map,natDegree_map,f.top]
 let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
 have rt:ujy.A0L A R:=by
  intro x hx
  obtain ⟨u,v⟩:=Finset.mem_filter.mp hx
  have hu:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
  refine ⟨v,hu,?_⟩
  intro ne
  obtain ⟨b,c,eq⟩:=WU
  have hh:=congrArg (Polynomial.eval x) eq
  simp [eval_add,eval_mul,v,ne] at hh
 have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
 have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
 have Dmw:=rect75.IeP _ raw rt
 rw[nd,ne] at Dmw
 refine ⟨R.card,?_,Dmw⟩
 let Q:=∏ a∈R,(Polynomial.X-C a)
 have qn:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
 have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
 refine ⟨1,by decide,Q,qn,by omega,?_⟩
 intro x hx hu
 have mem:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
 apply (rootMultiplicity_pos qn).mpr
 exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ mem)
theorem Frame.uBPV {S:Source K} {p:K[X]}
 (f:Frame S 256 8192 (linear emb AAZ) (linear emb ABx) p):
 ∃ M:ℕ,Witness S M/\ 3*M<=4550+S.U.natDegree/\
 (S.U.natDegree<=9856 \/17280<=S.U.natDegree \/
   (5*M<=17054+S.U.natDegree/\ 1280*M<=4194304+266*S.U.natDegree))/\
 (S.U.natDegree<=12416 \/14976<=S.U.natDegree \/8*M<=17312+2*S.U.natDegree \/
  ((S.U.natDegree=256*S.e.natDegree+2048 \/S.U.natDegree=256*S.e.natDegree+4096)/\
    7*M<=25794+S.U.natDegree) \/S.U.natDegree=256*S.e.natDegree+8192):=by
 let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
 have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
 have WU:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
 have cr:IsCoprime A.U (A.e^A.ℓ):=by
  change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
  rw[<-Polynomial.map_pow]
  exact f.AsZ.map (mapRingHom jK)
 have raw:Frame A 256 8192 (linear ((jK).comp emb) AAZ) (linear ((jK).comp emb) ABx) (p.map jK):=by
  refine ⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
   (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,WU,cr,add_linear _ _,add_linear _ _,?_,?_,?_,?_⟩
  .change S.J.map jK=_
   rw[f.ej,Polynomial.map_add,Polynomial.map_mul,CFO]
  .change S.U.map jK=_
   rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,CFO]
  .change (S.J.map jK).natDegree=(S.e.map jK).natDegree+8192
   rw[natDegree_map,natDegree_map,f.jd]
  .change (S.U.map jK).natDegree=max (256*(S.e.map jK).natDegree+256/2) (256*(p.map jK).natDegree)
   rw[natDegree_map,natDegree_map,natDegree_map,f.top]
 let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
 have rt:ujy.A0L A R:=by
  intro x hx
  obtain ⟨u,v⟩:=Finset.mem_filter.mp hx
  have hu:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
  refine ⟨v,hu,?_⟩
  intro ne
  obtain ⟨b,c,eq⟩:=WU
  have hh:=congrArg (Polynomial.eval x) eq
  simp [eval_add,eval_mul,v,ne] at hh
 have bd:=umz.Jm7 _ raw rt
 have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
 have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
 rw[nd] at bd
 refine ⟨R.card,?_,bd,?_,?_⟩
 rotate_left
 ·
  have t:=f.top
  by_cases h:S.U.natDegree<=9856 \/17280<=S.U.natDegree
  .omega
  have r:=ujy.BMD (uADQ.M2Q _ raw (by omega) (by omega)) rt
  omega
 ·
  by_cases h:S.U.natDegree<=12416 \/14976<=S.U.natDegree
  .omega
  have r:=umz.IEZ _ raw rt (by omega) (by omega)
  rw[nd,ne] at r
  exact .inr (.inr r)
 let Q:=∏ a∈R,(Polynomial.X-C a)
 have qn:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
 have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
 refine ⟨1,by decide,Q,qn,by omega,?_⟩
 intro x hx hu
 have mem:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
 apply (rootMultiplicity_pos qn).mpr
 exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ mem)
theorem Frame.uBPV75 {S:Source K} {p:K[X]}
 (f:Frame S 256 8192 (linear emb AAZ) (linear emb ABx) p):
 ∃ M:ℕ,Witness S M/\
 (S.U.natDegree<=8192 \/9856<S.U.natDegree \/4*M<=8496+S.U.natDegree)/\
 (S.U.natDegree<=8192 \/12288<=S.U.natDegree \/4*M<=8656+S.U.natDegree)/\
 (S.U.natDegree<=12287 \/14976<S.U.natDegree \/4*M<=8656+S.U.natDegree \/
  ((S.U.natDegree=256*S.e.natDegree+4096 \/S.U.natDegree=256*S.e.natDegree+8192)/\
    7*M<=25731+S.U.natDegree) \/
  (14080<S.U.natDegree/\ (S.U.natDegree=256*S.e.natDegree+2048 \/S.U.natDegree=256*S.e.natDegree+4096)/\
    7*M<=25794+S.U.natDegree) \/
  (14080<S.U.natDegree/\ S.U.natDegree=256*S.e.natDegree+8192)):=by
 let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
 have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
 have WU:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
 have cr:IsCoprime A.U (A.e^A.ℓ):=by
  change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
  rw[<-Polynomial.map_pow]
  exact f.AsZ.map (mapRingHom jK)
 have raw:Frame A 256 8192 (linear ((jK).comp emb) AAZ) (linear ((jK).comp emb) ABx) (p.map jK):=by
  refine ⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
   (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,WU,cr,add_linear _ _,add_linear _ _,?_,?_,?_,?_⟩
  .change S.J.map jK=_
   rw[f.ej,Polynomial.map_add,Polynomial.map_mul,CFO]
  .change S.U.map jK=_
   rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,CFO]
  .change (S.J.map jK).natDegree=(S.e.map jK).natDegree+8192
   rw[natDegree_map,natDegree_map,f.jd]
  .change (S.U.map jK).natDegree=max (256*(S.e.map jK).natDegree+256/2) (256*(p.map jK).natDegree)
   rw[natDegree_map,natDegree_map,natDegree_map,f.top]
 let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
 have rt:ujy.A0L A R:=by
  intro x hx
  obtain ⟨u,v⟩:=Finset.mem_filter.mp hx
  have hu:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
  refine ⟨v,hu,?_⟩
  intro ne
  obtain ⟨b,c,eq⟩:=WU
  have hh:=congrArg (Polynomial.eval x) eq
  simp [eval_add,eval_mul,v,ne] at hh
 have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
 have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
 have np:(p.map jK).natDegree=p.natDegree:=natDegree_map jK
 have hd:(linear ((jK).comp emb) AAZ).natDegree=8192:=udv ((jK).comp emb) AAZ 13 unA.1 unA.2
 have BgF:IsCoprime (p.map jK) A.e:=by
  obtain ⟨u,v,eq⟩:=raw.red
  rw[raw.ej] at eq
  refine ⟨u,u*linear ((jK).comp emb) AAZ+v,?_⟩
  linear_combination eq
 have Re:=raw.top
 have ind_low (lo:8192<A.U.natDegree) (hi:A.U.natDegree<12288):
   uvA.Independent A.e (A.e*linear ((jK).comp emb) AAZ+p.map jK) (linear ((jK).comp emb) ABx):=by
  have lo':8192<max (256*A.e.natDegree+128) (256*(p.map jK).natDegree):=by omega
  have hi':max A.e.natDegree (p.map jK).natDegree<=55:=by omega
  by_cases d16:(p.map jK).natDegree=A.e.natDegree+16
  .rcases umz.HDa ((jK).comp emb) raw.en BgF lo' hi' d16 with a|⟨Qm,_⟩
   .exact a
   .omega
  by_cases d32:(p.map jK).natDegree=A.e.natDegree+32
  .rcases umz.HDb ((jK).comp emb) raw.en BgF lo' hi' d32 with a|⟨Qm,_⟩
   .exact a
   .omega
  by_cases d8:(p.map jK).natDegree=A.e.natDegree+8
  .exact umz.GBt ((jK).comp emb) raw.en BgF lo' hi' d8
  exact umz.HDS ((jK).comp emb) raw.en BgF lo' (by omega) d8 d16 d32
 refine ⟨R.card,?_,?_,?_,?_⟩
 .let Q:=∏ a∈R,(Polynomial.X-C a)
  have qn:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
  have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
  refine ⟨1,by decide,Q,qn,by omega,?_⟩
  intro x hx hu
  have mem:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
  apply (rootMultiplicity_pos qn).mpr
  exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ mem)
 .by_cases h:S.U.natDegree<=8192 \/9856<S.U.natDegree
  .omega
  have r:=uvA.Okd raw rt hd (by omega) (by omega) (ind_low (by omega) (by omega))
  omega
 .by_cases h:S.U.natDegree<=8192 \/12288<=S.U.natDegree
  .omega
  have r:=uvA.FpW raw rt hd (by omega) (by omega) (ind_low (by omega) (by omega))
  omega
 .by_cases h:S.U.natDegree<=12287 \/14976<S.U.natDegree
  .omega
  have lo':8192<max (256*A.e.natDegree+128) (256*(p.map jK).natDegree):=by omega
  by_cases mid:S.U.natDegree<=14080
  .have hi':max A.e.natDegree (p.map jK).natDegree<=55:=by omega
   by_cases d16:(p.map jK).natDegree=A.e.natDegree+16
   .rcases umz.HDa ((jK).comp emb) raw.en BgF lo' hi' d16 with a|⟨_,a⟩
    .have r:=uvA.FpW raw rt hd (by omega) (by omega) a
     omega
    .have r:=uvA.GZV raw rt hd (by omega) (by omega) a
     right;right;right;left;exact ⟨.inl (by omega),by omega⟩
   by_cases d32:(p.map jK).natDegree=A.e.natDegree+32
   .rcases umz.HDb ((jK).comp emb) raw.en BgF lo' hi' d32 with a|⟨_,a⟩
    .have r:=uvA.FpW raw rt hd (by omega) (by omega) a
     omega
    .have r:=uvA.GZV raw rt hd (by omega) (by omega) a
     right;right;right;left;exact ⟨.inr (by omega),by omega⟩
   by_cases d8:(p.map jK).natDegree=A.e.natDegree+8
   .have r:=uvA.FpW raw rt hd (by omega) (by omega) (umz.GBt ((jK).comp emb) raw.en BgF lo' hi' d8)
    omega
   have r:=uvA.FpW raw rt hd (by omega) (by omega) (umz.HDS ((jK).comp emb) raw.en BgF lo' (by omega) d8 d16 d32)
   omega
  have hi':max A.e.natDegree (p.map jK).natDegree<=58:=by omega
  by_cases d32:(p.map jK).natDegree=A.e.natDegree+32
  .right;right;right;right;right;exact ⟨by omega,by omega⟩
  by_cases O1:(p.map jK).natDegree=A.e.natDegree+8 \/(p.map jK).natDegree=A.e.natDegree+16
  .have sep:A.U.natDegree=256*A.e.natDegree+2048 \/A.U.natDegree=256*A.e.natDegree+4096:=by omega
   have MG:=raw.uCHt hd 3 58 1218 7 ((25794+A.U.natDegree)/7)
     (by omega) le_rfl sep (by decide) (by decide) (by omega) (by decide)
   have r:=ujy.BMD MG rt
   right;right;right;right;left;exact ⟨by omega,by omega,by omega⟩
  have r:=uvA.FpW raw rt hd (by omega) (by omega) (umz.HDS ((jK).comp emb) raw.en BgF lo' hi' (by omega) (by omega) d32)
  omega
theorem Frame.uBPV75_hi {S:Source K} {p:K[X]}
 (f:Frame S 256 8192 (linear emb AAZ) (linear emb ABx) p):
 ∃ M:ℕ,Witness S M/\
 (S.U.natDegree<=8192 \/12288<=S.U.natDegree \/128*M<=262144+33*S.U.natDegree)/\
 (S.U.natDegree<=8192 \/256*S.e.natDegree+16384<=S.U.natDegree \/
  128*M<=262144+33*S.U.natDegree \/
  (S.U.natDegree<=14080/\ (S.U.natDegree=256*S.e.natDegree+4096 \/S.U.natDegree=256*S.e.natDegree+8192)/\ 7*M<=25731+S.U.natDegree) \/
  (14080<S.U.natDegree/\ S.U.natDegree<=14976/\ (S.U.natDegree=256*S.e.natDegree+2048 \/S.U.natDegree=256*S.e.natDegree+4096)/\ 7*M<=25794+S.U.natDegree) \/
  (14080<S.U.natDegree/\ (S.U.natDegree=256*S.e.natDegree+2048 \/S.U.natDegree=256*S.e.natDegree+4096 \/S.U.natDegree=256*S.e.natDegree+8192))):=by
 let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
 have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
 have WU:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
 have cr:IsCoprime A.U (A.e^A.ℓ):=by
  change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
  rw[<-Polynomial.map_pow]
  exact f.AsZ.map (mapRingHom jK)
 have raw:Frame A 256 8192 (linear ((jK).comp emb) AAZ) (linear ((jK).comp emb) ABx) (p.map jK):=by
  refine ⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
   (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,WU,cr,add_linear _ _,add_linear _ _,?_,?_,?_,?_⟩
  .change S.J.map jK=_
   rw[f.ej,Polynomial.map_add,Polynomial.map_mul,CFO]
  .change S.U.map jK=_
   rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,CFO]
  .change (S.J.map jK).natDegree=(S.e.map jK).natDegree+8192
   rw[natDegree_map,natDegree_map,f.jd]
  .change (S.U.map jK).natDegree=max (256*(S.e.map jK).natDegree+256/2) (256*(p.map jK).natDegree)
   rw[natDegree_map,natDegree_map,natDegree_map,f.top]
 let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
 have rt:ujy.A0L A R:=by
  intro x hx
  obtain ⟨u,v⟩:=Finset.mem_filter.mp hx
  have hu:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
  refine ⟨v,hu,?_⟩
  intro ne
  obtain ⟨b,c,eq⟩:=WU
  have hh:=congrArg (Polynomial.eval x) eq
  simp [eval_add,eval_mul,v,ne] at hh
 have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
 have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
 have np:(p.map jK).natDegree=p.natDegree:=natDegree_map jK
 have hd:(linear ((jK).comp emb) AAZ).natDegree=8192:=udv ((jK).comp emb) AAZ 13 unA.1 unA.2
 have BgF:IsCoprime (p.map jK) A.e:=by
  obtain ⟨u,v,eq⟩:=raw.red
  rw[raw.ej] at eq
  refine ⟨u,u*linear ((jK).comp emb) AAZ+v,?_⟩
  linear_combination eq
 have Re:=raw.top
 refine ⟨R.card,?_,?_,?_⟩
 .let Q:=∏ a∈R,(Polynomial.X-C a)
  have qn:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
  have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
  refine ⟨1,by decide,Q,qn,by omega,?_⟩
  intro x hx hu
  have mem:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
  apply (rootMultiplicity_pos qn).mpr
  exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ mem)
 .by_cases h:S.U.natDegree<=8192 \/12288<=S.U.natDegree
  .omega
  have lo':8192<max (256*A.e.natDegree+128) (256*(p.map jK).natDegree):=by omega
  have hi':max A.e.natDegree (p.map jK).natDegree<=55:=by omega
  have ind:uvA.Independent A.e (A.e*linear ((jK).comp emb) AAZ+p.map jK) (linear ((jK).comp emb) ABx):=by
   by_cases d16:(p.map jK).natDegree=A.e.natDegree+16
   .rcases umz.HDa ((jK).comp emb) raw.en BgF lo' hi' d16 with a|⟨Qm,_⟩
    .exact a
    .omega
   by_cases d32:(p.map jK).natDegree=A.e.natDegree+32
   .rcases umz.HDb ((jK).comp emb) raw.en BgF lo' hi' d32 with a|⟨Qm,_⟩
    .exact a
    .omega
   by_cases d8:(p.map jK).natDegree=A.e.natDegree+8
   .exact umz.GBt ((jK).comp emb) raw.en BgF lo' hi' d8
   exact umz.HXp ((jK).comp emb) raw.en BgF lo' (by omega) d8 d16 d32
  have r:=uvA.EGk raw rt hd ind
  omega
 .by_cases h:S.U.natDegree<=8192 \/256*S.e.natDegree+16384<=S.U.natDegree
  .omega
  have lo':8192<max (256*A.e.natDegree+128) (256*(p.map jK).natDegree):=by omega
  have hlt:(p.map jK).natDegree<A.e.natDegree+64:=by omega
  by_cases mid:S.U.natDegree<=14080
  .have hi':max A.e.natDegree (p.map jK).natDegree<=55:=by omega
   by_cases d16:(p.map jK).natDegree=A.e.natDegree+16
   .rcases umz.HDa ((jK).comp emb) raw.en BgF lo' hi' d16 with a|⟨_,a⟩
    .have r:=uvA.EGk raw rt hd a
     omega
    .have r:=uvA.GZV raw rt hd (by omega) (by omega) a
     right;right;right;left;exact ⟨by omega,.inl (by omega),by omega⟩
   by_cases d32:(p.map jK).natDegree=A.e.natDegree+32
   .rcases umz.HDb ((jK).comp emb) raw.en BgF lo' hi' d32 with a|⟨_,a⟩
    .have r:=uvA.EGk raw rt hd a
     omega
    .have r:=uvA.GZV raw rt hd (by omega) (by omega) a
     right;right;right;left;exact ⟨by omega,.inr (by omega),by omega⟩
   by_cases d8:(p.map jK).natDegree=A.e.natDegree+8
   .have r:=uvA.EGk raw rt hd (umz.GBt ((jK).comp emb) raw.en BgF lo' hi' d8)
    omega
   have r:=uvA.EGk raw rt hd (umz.HXp ((jK).comp emb) raw.en BgF lo' hlt d8 d16 d32)
   omega
  by_cases d32:(p.map jK).natDegree=A.e.natDegree+32
  .right;right;right;right;right;exact ⟨by omega,.inr (.inr (by omega))⟩
  by_cases O1:(p.map jK).natDegree=A.e.natDegree+8 \/(p.map jK).natDegree=A.e.natDegree+16
  .by_cases cap14:S.U.natDegree<=14976
   .have sep:A.U.natDegree=256*A.e.natDegree+2048 \/A.U.natDegree=256*A.e.natDegree+4096:=by omega
    have MG:=raw.uCHt hd 3 58 1218 7 ((25794+A.U.natDegree)/7)
      (by omega) le_rfl sep (by decide) (by decide) (by omega) (by decide)
    have r:=ujy.BMD MG rt
    right;right;right;right;left;exact ⟨by omega,cap14,by omega,by omega⟩
   right;right;right;right;right
   rcases O1 with g8|g16
   .exact ⟨by omega,.inl (by omega)⟩
   .exact ⟨by omega,.inr (.inl (by omega))⟩
  have r:=uvA.EGk raw rt hd (umz.HXp ((jK).comp emb) raw.en BgF lo' hlt (by omega) (by omega) d32)
  omega
theorem Frame.uBPV75_v3 {S:Source K} {p:K[X]}
 (f:Frame S 256 8192 (linear emb AAZ) (linear emb ABx) p):
 ∃ M:ℕ,Witness S M/\
 (S.U.natDegree<=8192 \/256*S.e.natDegree+16384<=S.U.natDegree \/
  128*M<=262144+33*S.U.natDegree \/
  ((S.U.natDegree=256*S.e.natDegree+4096 \/S.U.natDegree=256*S.e.natDegree+8192)/\
   1792*M<=6291456+277*S.U.natDegree) \/
  (16128<S.U.natDegree/\ S.U.natDegree=256*S.e.natDegree+8192)):=by
 let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
 have un:A.U≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
 have WU:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
 have cr:IsCoprime A.U (A.e^A.ℓ):=by
  change IsCoprime (S.U.map jK) ((S.e.map jK)^S.ℓ)
  rw[<-Polynomial.map_pow]
  exact f.AsZ.map (mapRingHom jK)
 have raw:Frame A 256 8192 (linear ((jK).comp emb) AAZ) (linear ((jK).comp emb) ABx) (p.map jK):=by
  refine ⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
   (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,WU,cr,add_linear _ _,add_linear _ _,?_,?_,?_,?_⟩
  .change S.J.map jK=_
   rw[f.ej,Polynomial.map_add,Polynomial.map_mul,CFO]
  .change S.U.map jK=_
   rw[f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,CFO]
  .change (S.J.map jK).natDegree=(S.e.map jK).natDegree+8192
   rw[natDegree_map,natDegree_map,f.jd]
  .change (S.U.map jK).natDegree=max (256*(S.e.map jK).natDegree+256/2) (256*(p.map jK).natDegree)
   rw[natDegree_map,natDegree_map,natDegree_map,f.top]
 let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
 have rt:ujy.A0L A R:=by
  intro x hx
  obtain ⟨u,v⟩:=Finset.mem_filter.mp hx
  have hu:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
  refine ⟨v,hu,?_⟩
  intro ne
  obtain ⟨b,c,eq⟩:=WU
  have hh:=congrArg (Polynomial.eval x) eq
  simp [eval_add,eval_mul,v,ne] at hh
 have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
 have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
 have np:(p.map jK).natDegree=p.natDegree:=natDegree_map jK
 have top:=f.top
 have hd:(linear ((jK).comp emb) AAZ).natDegree=8192:=udv _ AAZ 13 unA.1 unA.2
 have BgF:IsCoprime (p.map jK) A.e:=by
  obtain ⟨u,v,eq⟩:=WU
  refine ⟨u,v+u*linear ((jK).comp emb) AAZ,?_⟩
  rw[raw.ej] at eq
  linear_combination eq
 refine ⟨R.card,?_,?_⟩
 .let Q:=∏ a∈R,(Polynomial.X-C a)
  have qn:Q≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
  have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
  refine ⟨1,by decide,Q,qn,by omega,?_⟩
  intro x hx hu
  have mem:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
  apply (rootMultiplicity_pos qn).mpr
  exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ mem)
 .by_cases h:S.U.natDegree<=8192 \/256*S.e.natDegree+16384<=S.U.natDegree
  .omega
  have lo':8192<max (256*A.e.natDegree+128) (256*(p.map jK).natDegree):=by omega
  have hlt:(p.map jK).natDegree<A.e.natDegree+64:=by omega
  by_cases d8:(p.map jK).natDegree=A.e.natDegree+8
  .have r:=uvA.EGk raw rt hd (umz.O5J ((jK).comp emb) raw.en BgF lo' d8)
   omega
  by_cases d16:(p.map jK).natDegree=A.e.natDegree+16
  .rcases umz.LYv ((jK).comp emb) raw.en BgF lo' d16 with a|⟨_,a⟩
   .have r:=uvA.EGk raw rt hd a
    omega
   .have r:=uvA.HTN raw rt hd a
    right;right;right;left;exact ⟨.inl (by omega),by omega⟩
  by_cases d32:(p.map jK).natDegree=A.e.natDegree+32
  .by_cases cap16:S.U.natDegree<=16128
   .rcases umz.LYw ((jK).comp emb) raw.en BgF lo' (by omega) d32 with a|⟨_,a⟩
    .have r:=uvA.EGk raw rt hd a
     omega
    .have r:=uvA.HTN raw rt hd a
     right;right;right;left;exact ⟨.inr (by omega),by omega⟩
   .right;right;right;right;exact ⟨by omega,by omega⟩
  have r:=uvA.EGk raw rt hd (umz.HXp ((jK).comp emb) raw.en BgF lo' hlt d8 d16 d32)
  omega
private theorem C6Y {F:Type} [Field F] [CharP F 2] {S:Source F}
    {a b c d A B C D T U:ℕ} (u:AXS S a b c d T) (v:AXS S A B C D U)
    (m n k r M j q:ℕ) (t:T=2 ^ j*(k+1)) (t':U=q*(k+1)) (odd:Odd q)
    (small:n<2 ^ j) (rp:0<r) (rl:r<=S.ℓ)
    (high:m*(d+T)+n*(D+U)+k<(M+1)*r)
    (count:(m*c+n*C+k+1)*r<(m+1)*(n+1)*(k+1)):Cut S M:=by
  apply oD u v (flat S) m n 0 k r M rp rl _ (by simpa using high) (by simpa using count)
  rintro ⟨i,l,w,x⟩ ⟨i',l',w',x'⟩ eq
  simp only [t,t',mul_zero,add_zero, <-mul_assoc, <-add_mul] at eq
  have ex:=congrArg (fun b:ℕ=>b % (k+1)) eq
  rw [Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt x'.isLt] at ex
  rw [ex] at eq
  replace eq:=Nat.eq_of_mul_eq_mul_right (show 0<k+1 by omega) (Nat.add_right_cancel eq)
  have code:l.val*q ≡ l'.val*q [MOD 2 ^ j]:=by
    have e:=congrArg (fun b:ℕ=>b % (2 ^ j)) eq
    rw [Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right] at e
    exact e
  have ll:=Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime
    ((Nat.coprime_two_left.mpr odd).pow_left j) code) (by omega) (by omega)
  rw [ll] at eq
  have ii:=Nat.eq_of_mul_eq_mul_right (by positivity:0<2 ^ j) (Nat.add_right_cancel eq)
  ext<;>dsimp only<;>omega
private theorem GTy {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p h' p':F[X]}
    (f:Frame S 128 16384 h l p) (hh':BBq h') (ej':S.J=S.e*h'+p')
    (c':ℕ) (cc':max S.e.natDegree p'.natDegree<=c'):
    ABj S 1 0 c' (1:F[X])/\ ABj S 1 0 c' h':=by
  have e0:ABj S 1 0 c' (1:F[X]):=by
    refine ⟨AFa S.e,(AiC S.e).trans ((le_max_left _ _).trans cc'),?_⟩
    intro R _ _ σ x y nil hJ hU he
    rw [map_one,A5b,pow_one,pow_zero,mul_one,one_mul]
  have e1:ABj S 1 0 c' h':=by
    refine ⟨AFa S.e*C h' -AFa p',?_,?_⟩
    . apply (natDegree_sub_le _ _).trans
      apply le_trans _ cc'
      exact max_le (natDegree_mul_le.trans (by rw [natDegree_C,add_zero];exact (AiC S.e).trans (le_max_left _ _)))
        ((AiC p').trans (le_max_right _ _))
    . intro R _ _ σ x y nil hJ hU he
      rw [ej',eval₂_add,eval₂_mul] at hJ
      simp only [pow_one,pow_zero,one_mul,map_sub,map_mul,A5b,BYq]
      change S.e.eval₂ σ x*(h'.eval₂ σ (x+y))=_
      rw [hh' R σ x y]
      linear_combination hJ
  exact ⟨e0,e1⟩
private theorem GRl {F:Type} [Field F] [CharP F 2] (α:F) {q:F[X]} (hq:BBq q):
    BBq (C α*q):=by
  intro R _ _ σ x y
  rw [eval₂_mul,eval₂_mul,eval₂_mul,eval₂_C,eval₂_C,eval₂_C,hq R σ x y,mul_add]
private theorem GR9 {F:Type} [Field F] [CharP F 2] {a b:F[X]} (ha:BBq a) (hb:BBq b):
    BBq (a+b):=by
  intro R _ _ σ x y
  rw [eval₂_add,eval₂_add,eval₂_add,ha R σ x y,hb R σ x y];ring
private theorem Dmu {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
    (f:Frame S 128 16384 h l p) (hd:h.natDegree=16384)
    (s c:ℕ) (pd:p.natDegree=S.e.natDegree+s) (sp:0<s) (cc:p.natDegree<=c):
    AXS S 1 0 c 0 16384/\ AXS S 0 128 0 (128*S.e.natDegree) (128*s):=by
  obtain ⟨a,b⟩:=f.u4e hd (by decide) c (by omega)
  have hn:h ≠ 0:=fun hz=>by rw [hz,natDegree_zero] at hd;omega
  have tt:=f.top
  obtain ⟨_,_,pu,pv⟩:=f.pack le_rfl
  rw [f.len] at pu pv
  exact ⟨⟨⟨1,one_ne_zero,natDegree_one,a⟩,⟨h,hn,hd,b⟩⟩,
    ⟨⟨S.e ^ 128,pow_ne_zero _ f.en,by rw [natDegree_pow],pv⟩,
     ⟨S.U,f.un,by omega,pu⟩⟩⟩
private theorem GRp {F:Type} [Field F] [CharP F 2] (η:BF64→+*F):
    linear η AHY -(linear η umz.BXP) ^ 128=
      linear η umz.BMK+C (η umz.CMZ)*linear η ZN+C (η umz.Bmg)*linear η umz.BSJ:=by
  have h1:AHY=plus (plus (plus umz.BMK (scale umz.CMZ ZN)) (scale umz.Bmg umz.BSJ))
      (shift 7 umz.BXP):=by decide+kernel
  have h2:linear η AHY=linear η umz.BMK+C (η umz.CMZ)*linear η ZN+
      C (η umz.Bmg)*linear η umz.BSJ+(linear η umz.BXP) ^ 128:=by
    let σ:BF64→+*F[X]:=C.comp η
    change ucw.leval σ AHY Polynomial.X=_
    rw [h1,ucw.Agc,ucw.Agc,ucw.Agc,ucw.A4J,ucw.A4J,ucw.BXK]
    rfl
  rw [h2,add_sub_cancel_right]
private theorem Ic0 {F:Type} [Field F] [CharP F 2] (η:BF64→+*F):
    (linear η umz.BXP).natDegree=128/\ (linear η umz.BXP).leadingCoeff=1:=by
  have hd:(linear η umz.BXP).natDegree=128:=udv η umz.BXP 7 (by decide) (by decide+kernel)
  refine ⟨hd,?_⟩
  rw [leadingCoeff,hd,show (128:ℕ)=2 ^ 7 by decide,uek]
  have h1:pI umz.BXP 7=1:=by decide+kernel
  rw [h1,map_one]
private theorem IZT {F:Type} [Field F] [CharP F 2] (η:BF64→+*F):
    (linear η umz.BXP -Polynomial.X ^ 128).natDegree<=64:=by
  have h1:umz.BXP=plus (plus (plus umz.B5A (scale umz.Ccv ZN)) (scale umz.Cxx umz.BSJ))
      (shift 7 [1]):=by decide+kernel
  have h2:linear η umz.BXP -Polynomial.X ^ 128=
      linear η umz.B5A+C (η umz.Ccv)*linear η ZN+C (η umz.Cxx)*linear η umz.BSJ:=by
    let σ:BF64→+*F[X]:=C.comp η
    have hs:linear η umz.BXP=linear η umz.B5A+C (η umz.Ccv)*linear η ZN+
        C (η umz.Cxx)*linear η umz.BSJ+Polynomial.X ^ 128:=by
      change ucw.leval σ umz.BXP Polynomial.X=_
      rw [h1,ucw.Agc,ucw.Agc,ucw.Agc,ucw.A4J,ucw.A4J,ucw.BXK]
      simp [linear,ucw.leval,σ]
    rw [hs,add_sub_cancel_right]
  rw [h2]
  have d1:(linear η umz.B5A).natDegree<=16:=ujC η umz.B5A 4 (by decide)
  have d2:(C (η umz.Ccv)*linear η ZN).natDegree<=64:=
    (natDegree_C_mul_le _ _).trans (udv η ZN 6 unQ.1 unQ.2).le
  have d3:(C (η umz.Cxx)*linear η umz.BSJ).natDegree<=32:=
    (natDegree_C_mul_le _ _).trans (ujC η umz.BSJ 5 (by decide))
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) d2)) (by omega))
private theorem Nt (η:BF64→+*L) (A:Source L) (pL:L[X])
    (raw:Frame A 128 16384 (linear η AHY) (linear η ZN) pL)
    (R:Finset L) (rt:ujy.A0L A R)
    (hd:(linear η AHY).natDegree=16384) (hdl:(linear η ZN).natDegree=64)
    (hlo:16384<A.U.natDegree) (hhi:A.U.natDegree<32768)
    (c:ℕ) (D2z:c=A.U.natDegree/128) (hc:128<=c/\ c<=255)
    (DIg:pL.natDegree=A.e.natDegree+64) (F1m:A.U.natDegree=128*A.e.natDegree+128*64):
    (A.U.natDegree<=21119 ->1408*R.card<=10373120+183*A.U.natDegree)/\
    (21120<=A.U.natDegree ->100*R.card<=245000+37*A.U.natDegree):=by
  have finish_3x3 (ind:uvA.FC8 A.e (A.e*linear η AHY+pL) (linear η ZN)):
      (A.U.natDegree<=21119 ->1408*R.card<=10373120+183*A.U.natDegree)/\
      (21120<=A.U.natDegree ->100*R.card<=245000+37*A.U.natDegree):=by
    have r:=uvA.EV9 raw rt hd ind
    exact ⟨fun _=>by omega,fun _=>by omega⟩
  obtain ⟨L5,hL5⟩:∃ q:L[X],q=linear η ZN:=⟨_,rfl⟩
  have FRg:L5.natDegree=64:=hL5 ▸ hdl
  have l5n:L5 ≠ 0:=by intro hz;rw [hz,natDegree_zero] at FRg;omega
  obtain ⟨α,hα⟩:∃ x:L,x=pL.leadingCoeff/(L5.leadingCoeff*A.e.leadingCoeff):=⟨_,rfl⟩
  obtain ⟨p1,hp1⟩:∃ q:L[X],q=pL -C α*L5*A.e:=⟨_,rfl⟩
  have hp:pL=C α*L5*A.e+p1:=by rw [hp1];ring
  have LWg:p1.natDegree<A.e.natDegree+64:=by
    have Edu:(C α*L5*A.e).natDegree<=A.e.natDegree+64:=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
    have dle:p1.natDegree<=A.e.natDegree+64:=by
      rw [hp1];exact (natDegree_sub_le _ _).trans (max_le (by omega) Edu)
    apply lt_of_le_of_ne dle
    intro heq
    have hc0:p1.coeff (A.e.natDegree+64)=0:=by
      rw [hp1,coeff_sub,mul_assoc,coeff_C_mul,show A.e.natDegree+64=pL.natDegree by omega,
        coeff_natDegree,show pL.natDegree=(L5*A.e).natDegree by rw [natDegree_mul l5n raw.en];omega,
        coeff_natDegree,leadingCoeff_mul,hα,
        div_mul_cancel₀ _ (mul_ne_zero (leadingCoeff_ne_zero.mpr l5n) (leadingCoeff_ne_zero.mpr raw.en)),sub_self]
    rw [<-heq,coeff_natDegree,leadingCoeff_eq_zero] at hc0
    rw [hc0,natDegree_zero] at heq;omega
  by_cases hp1_lo:p1.natDegree<=A.e.natDegree+48
  . obtain ⟨h',hh'def⟩:∃ q:L[X],q=linear η AHY+C α*L5:=⟨_,rfl⟩
    have hh':BBq h':=by rw [hh'def];exact GR9 raw.high (GRl α (hL5 ▸ raw.low))
    have ej':A.J=A.e*h'+p1:=by rw [raw.ej,hp,hh'def];ring
    have dh':h'.natDegree=16384:=by
      have l:(C α*L5).natDegree<=64:=(natDegree_C_mul_le _ _).trans FRg.le
      rw [hh'def];exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans hd
    have h'n:h' ≠ 0:=by intro hz;rw [hz,natDegree_zero] at dh';omega
    set c':=c -16
    obtain ⟨a0,b0⟩:=GTy raw hh' ej' c' (by omega)
    obtain ⟨_,v⟩:=Dmu raw hd 64 c DIg (by decide) (by omega)
    have step (u':AXS A 1 0 c' 0 16384):
        (A.U.natDegree<=21119 ->1408*R.card<=10373120+183*A.U.natDegree)/\
        (21120<=A.U.natDegree ->100*R.card<=245000+37*A.U.natDegree):=by
      have inj (m k:ℕ) (hk:k<8192):
          Function.Injective (fun z:Fin (m+1) × Fin 2 × Fin 1 × Fin (k+1)=>
            z.1.val*16384+z.2.1.val*8192+z.2.2.1.val*0+z.2.2.2.val):=by
        rintro ⟨i,l,w,x⟩ ⟨i',l',w',x'⟩ eq
        dsimp only at eq
        have hi:=i.isLt;have hi':=i'.isLt;have hl:=l.isLt;have hl':=l'.isLt
        have hw:=w.isLt;have hw':=w'.isLt;have hx:=x.isLt;have hx':=x'.isLt
        ext<;>dsimp only<;>omega
      by_cases Pb:A.U.natDegree<=21119
      . have MG:Cut A ((5*16384+A.U.natDegree+55*c')/11):=
          oD u' v (flat A) 5 1 0 (55*c') 11 _ (by decide) (by rw [raw.len];decide)
            (by simpa using inj 5 (55*c') (by omega))
            (by omega) (by omega)
        have rc:=ujy.BMD MG rt
        exact ⟨fun _=>by omega,fun _=>by omega⟩
      by_cases h31:A.U.natDegree<=31231
      . have MG:Cut A ((4*16384+A.U.natDegree+36*c')/9):=
          oD u' v (flat A) 4 1 0 (36*c') 9 _ (by decide) (by rw [raw.len];decide)
            (by simpa using inj 4 (36*c') (by omega))
            (by omega) (by omega)
        have rc:=ujy.BMD MG rt
        exact ⟨fun _=>by omega,fun _=>by omega⟩
      . have MG:Cut A ((3*16384+A.U.natDegree+21*c')/7):=
          oD u' v (flat A) 3 1 0 (21*c') 7 _ (by decide) (by rw [raw.len];decide)
            (by simpa using inj 3 (21*c') (by omega))
            (by omega) (by omega)
        have rc:=ujy.BMD MG rt
        exact ⟨fun _=>by omega,fun _=>by omega⟩
    exact step ⟨⟨1,one_ne_zero,natDegree_one,a0⟩,⟨h',h'n,dh',b0⟩⟩
  . set s1:=p1.natDegree -A.e.natDegree
    have hs1:p1.natDegree=A.e.natDegree+s1/\ 48<s1/\ s1<64/\ ¬ 16∣s1:=by
      refine ⟨by omega,by omega,by omega,?_⟩;rintro ⟨t,ht⟩;omega
    have hp':pL=C α*linear η ZN*A.e+p1:=hL5 ▸ hp
    exact finish_3x3 (umz.Iba η α raw.en hp' hs1.1 (by omega) hs1.2.2.1 hs1.2.2.2)
private theorem IZZ (η:BF64→+*L) (A:Source L) (pL T5 Q:L[X]) (α:L)
    (raw:Frame A 128 16384 (linear η AHY) (linear η ZN) pL)
    (R:Finset L) (rt:ujy.A0L A R)
    (hdl:(linear η ZN).natDegree=64) (Ed9:T5.natDegree=128) (Cix:T5=linear η umz.BXP)
    (GcJ:0<A.e.natDegree) (CdC:A.U.natDegree=128*A.e.natDegree+16384)
    (hpQ:pL=C α*T5*A.e+Q) (hQ8:Q.natDegree<=A.e.natDegree+8):
    R.card<=A.U.natDegree -15360:=by
  obtain ⟨G,hG⟩:∃ q:L[X],q=A.U+C (α ^ 128)*A.e ^ 127*A.J:=⟨_,rfl⟩
  have hGn:G ≠ 0:=by
    intro hGz
    have AuL:A.e∣A.U:=by
      refine ⟨C (α ^ 128)*A.e ^ 126*A.J,?_⟩
      have h0:A.U= -(C (α ^ 128)*A.e ^ 127*A.J):=eq_neg_of_add_eq_zero_left (hG ▸ hGz)
      rw [h0,CharTwo.neg_eq];ring
    have Doe:A.e∣A.e ^ A.ℓ:=dvd_pow_self A.e (by rw [raw.len];decide)
    have hu:=raw.AsZ.isUnit_of_dvd' AuL Doe
    have:=natDegree_eq_zero_of_isUnit hu;omega
  have I7z:∀ x∈R,G.eval x=0:=by
    intro x hx;have:=rt x hx
    rw [hG];simp [eval_add,eval_mul,this.1,this.2.1]
  have CyX:G.natDegree<=A.U.natDegree -15360:=by
    have hsp:linear η AHY -T5 ^ 128=
        linear η umz.BMK+C (η umz.CMZ)*linear η ZN+C (η umz.Bmg)*linear η umz.BSJ:=
      Cix ▸ GRp η
    obtain ⟨B,hB⟩:∃ q:L[X],q=linear η AHY -T5 ^ 128:=⟨_,rfl⟩
    have Gb3:B.natDegree<=64:=by
      rw [hB,hsp]
      have d1:(linear η umz.BMK).natDegree<=16:=ujC η umz.BMK 4 (by decide)
      have d2:(C (η umz.CMZ)*linear η ZN).natDegree<=64:=(natDegree_C_mul_le _ _).trans hdl.le
      have d3:(C (η umz.Bmg)*linear η umz.BSJ).natDegree<=32:=
        (natDegree_C_mul_le _ _).trans (ujC η umz.BSJ 5 (by decide))
      exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) d2)) (by omega))
    have EzT:G=(linear η ZN+C (α ^ 128)*B+C (α ^ 128*α)*T5)*A.e ^ 128+
        Q ^ 128+C (α ^ 128)*A.e ^ 127*Q:=by
      rw [hG,raw.eu,raw.len,raw.ej,hpQ]
      have BUH:(C α*T5*A.e+Q) ^ 128=C (α ^ 128)*T5 ^ 128*A.e ^ 128+Q ^ 128:=by
        rw [show (128:ℕ)=2 ^ 7 by decide,add_pow_char_pow _ _ 2,mul_pow,mul_pow, <-map_pow]
      rw [BUH,map_mul]
      have AQ2:linear η AHY=B+T5 ^ 128:=by rw [hB];ring
      rw [AQ2]
      have h2:(2:L[X])=0:=CharTwo.two_eq_zero
      linear_combination C (α ^ 128)*T5 ^ 128*A.e ^ 128*h2
    rw [EzT]
    have t1:((linear η ZN+C (α ^ 128)*B+C (α ^ 128*α)*T5)*A.e ^ 128).natDegree<=
        128*A.e.natDegree+1024:=by
      have d0:(linear η ZN+C (α ^ 128)*B+C (α ^ 128*α)*T5).natDegree<=128:=
        (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
          (max_le (by omega) ((natDegree_C_mul_le _ _).trans (by omega))))
          ((natDegree_C_mul_le _ _).trans (by omega)))
      refine natDegree_mul_le.trans ?_;rw [natDegree_pow];omega
    have t2:(Q ^ 128).natDegree<=128*A.e.natDegree+1024:=by rw [natDegree_pow];omega
    have t3:(C (α ^ 128)*A.e ^ 127*Q).natDegree<=128*A.e.natDegree+1024:=
      natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans (by rw [natDegree_pow])) le_rfl).trans (by omega))
    exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le t1 t2)) t3)).trans (by omega)
  have Bdq:R.card<=G.natDegree:=by
    by_contra! hlt;exact hGn (ujy.Dzu G R hlt I7z)
  omega
private theorem EVe (A:Source L) (R:Finset L) (rt:ujy.A0L A R)
    (hlen:A.ℓ=128) (CdC:A.U.natDegree=128*A.e.natDegree+16384)
    (c s':ℕ)
    (m n k r j q:ℕ) (h1:16384=2 ^ j*(k+1)) (h2:128*s'=q*(k+1))
    (CjM:Odd q) (hn:n<2 ^ j) (hrp:0<r) (hrl:r<=128)
    (Bdr:(m*0+n*c+k+1)*r<(m+1)*(n+1)*(k+1))
    (uU:AXS A 0 128 0 (128*A.e.natDegree) 16384)
    (vg:AXS A 1 128 c (128*A.e.natDegree) (128*s')):
    R.card<=(m*A.U.natDegree+n*(A.U.natDegree -16384+128*s')+k)/r:=by
  have MG:=C6Y uU vg m n k r
    ((m*A.U.natDegree+n*(A.U.natDegree -16384+128*s')+k)/r)
    j q h1 h2 CjM hn hrp (by omega)
    (by
      have heq:128*A.e.natDegree+128*s'=A.U.natDegree -16384+128*s':=by omega
      rw [<-CdC,heq]
      have hdm:=Nat.div_add_mod (m*A.U.natDegree+n*(A.U.natDegree -16384+128*s')+k) r
      have Axs:=Nat.mod_lt (m*A.U.natDegree+n*(A.U.natDegree -16384+128*s')+k) hrp
      nlinarith)
    Bdr
  exact ujy.BMD MG rt
private theorem Nr (η:BF64→+*L) (A:Source L) (pL:L[X])
    (raw:Frame A 128 16384 (linear η AHY) (linear η ZN) pL)
    (R:Finset L) (rt:ujy.A0L A R)
    (hd:(linear η AHY).natDegree=16384) (hdl:(linear η ZN).natDegree=64)
    (hlo:16384<A.U.natDegree) (hhi:A.U.natDegree<32768)
    (c:ℕ) (D2z:c=A.U.natDegree/128) (hc:128<=c/\ c<=255)
    (IuX:pL.natDegree=A.e.natDegree+128) (CdC:A.U.natDegree=128*A.e.natDegree+16384):
    (A.U.natDegree<=21119/\ 1408*R.card<=10373120+183*A.U.natDegree) \/
    (21120<=A.U.natDegree/\ 100*R.card<=245000+37*A.U.natDegree) \/
    R.card<=A.U.natDegree -15360:=by
  have finish_env (h1:A.U.natDegree<=21119 ->1408*R.card<=10373120+183*A.U.natDegree)
      (h2:21120<=A.U.natDegree ->100*R.card<=245000+37*A.U.natDegree):
      (A.U.natDegree<=21119/\ 1408*R.card<=10373120+183*A.U.natDegree) \/
      (21120<=A.U.natDegree/\ 100*R.card<=245000+37*A.U.natDegree) \/
      R.card<=A.U.natDegree -15360:=by
    by_cases Pb:A.U.natDegree<=21119
    . exact Or.inl ⟨Pb,h1 Pb⟩
    . exact Or.inr (Or.inl ⟨by omega,h2 (by omega)⟩)
  have finish_3x3 (ind:uvA.FC8 A.e (A.e*linear η AHY+pL) (linear η ZN)):=by
    have r:=uvA.EV9 raw rt hd ind
    exact finish_env (fun _=>by omega) (fun _=>by omega)
  have finish_s128 (hM:R.card<=(10373120+183*A.U.natDegree)/1408 \/
      (21120<=A.U.natDegree/\ R.card<=(245000+37*A.U.natDegree)/100) \/
      R.card<=A.U.natDegree -15360):
      (A.U.natDegree<=21119/\ 1408*R.card<=10373120+183*A.U.natDegree) \/
      (21120<=A.U.natDegree/\ 100*R.card<=245000+37*A.U.natDegree) \/
      R.card<=A.U.natDegree -15360:=by
    rcases hM with h1 | ⟨h2a,h2b⟩ | h3
    . exact finish_env (fun h => by clear * - h h1 hlo hhi; omega) (fun h => by clear * - h h1 hlo hhi; omega)
    . exact Or.inr (Or.inl ⟨h2a,OB h2b⟩)
    . exact Or.inr (Or.inr h3)
  have GcJ:0<A.e.natDegree:=by omega
  obtain ⟨T5,Cix⟩:∃ q:L[X],q=linear η umz.BXP:=⟨_,rfl⟩
  have hT5:=Ic0 η
  have Ed9:T5.natDegree=128:=Cix ▸ hT5.1
  have IuD:T5.leadingCoeff=1:=Cix ▸ hT5.2
  have I75:T5 ≠ 0:=by intro hz;rw [hz,natDegree_zero] at Ed9;omega
  obtain ⟨α,hα⟩:∃ x:L,x=pL.leadingCoeff/A.e.leadingCoeff:=⟨_,rfl⟩
  obtain ⟨Q,hQdef⟩:∃ q:L[X],q=pL -C α*T5*A.e:=⟨_,rfl⟩
  have hpQ:pL=C α*T5*A.e+Q:=by rw [hQdef];ring
  have O8h:Q.natDegree<A.e.natDegree+128:=by
    have Edu:(C α*T5*A.e).natDegree<=A.e.natDegree+128:=
      natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
    have dle:Q.natDegree<=A.e.natDegree+128:=by
      rw [hQdef];exact (natDegree_sub_le _ _).trans (max_le (by omega) Edu)
    apply lt_of_le_of_ne dle
    intro heq
    have hc0:Q.coeff (A.e.natDegree+128)=0:=by
      rw [hQdef,coeff_sub,mul_assoc,coeff_C_mul,show A.e.natDegree+128=pL.natDegree by omega,
        coeff_natDegree,show pL.natDegree=(T5*A.e).natDegree by rw [natDegree_mul I75 raw.en];omega,
        coeff_natDegree,leadingCoeff_mul,IuD,one_mul,hα,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr raw.en),sub_self]
    rw [<-heq,coeff_natDegree,leadingCoeff_eq_zero] at hc0
    rw [hc0,natDegree_zero] at heq;omega
  by_cases hQ8:Q.natDegree<=A.e.natDegree+8
  . exact Or.inr (Or.inr (IZZ η A pL T5 Q α raw R rt hdl Ed9 Cix GcJ CdC hpQ hQ8))
  set s':=Q.natDegree -A.e.natDegree
  have hs':9<=s'/\ s'<=127/\ Q.natDegree=A.e.natDegree+s':=by omega
  by_cases h9b:64<s'/\ ¬ 16∣s'
  . obtain ⟨p1,hp1def⟩:∃ q:L[X],q=pL -C α*Polynomial.X ^ 128*A.e:=⟨_,rfl⟩
    have Ily:p1=C α*(T5 -Polynomial.X ^ 128)*A.e+Q:=by rw [hp1def,hpQ];ring
    have dp1:p1.natDegree=A.e.natDegree+s':=by
      have Iul:(T5 -Polynomial.X ^ 128).natDegree<=64:=Cix ▸ IZT η
      have l:(C α*(T5 -Polynomial.X ^ 128)*A.e).natDegree<=A.e.natDegree+64:=
        natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans Iul) le_rfl).trans (by omega))
      rw [Ily,natDegree_add_eq_right_of_natDegree_lt (by omega),hs'.2.2]
    have DQW:A.e*linear η AHY+pL=(A.e*linear η AHY+p1)+C α*Polynomial.X ^ 128*A.e:=by
      rw [hp1def];ring
    have ind:=umz.LEn α (umz.GSj η raw.en dp1 (by omega) h9b.2)
    rw [<-DQW] at ind
    exact finish_3x3 ind
  by_cases h9ef:(32<s'/\ s'<64/\ ¬ 16∣s') \/(8<s'/\ s'<32/\ ¬ 4∣s')
  . exact finish_3x3 (umz.LH1 η α raw.en (Cix ▸ hpQ) hs'.2.2 h9ef)
  obtain ⟨g,hgdef⟩:∃ q:L[X],q=C (α ^ 128)*(linear η AHY*A.e ^ 128)+A.U:=⟨_,rfl⟩
  have EYT:g.natDegree=128*A.e.natDegree+128*s':=by
    have hsp:linear η AHY -T5 ^ 128=
        linear η umz.BMK+C (η umz.CMZ)*linear η ZN+C (η umz.Bmg)*linear η umz.BSJ:=
      Cix ▸ GRp η
    obtain ⟨B,hB⟩:∃ q:L[X],q=linear η AHY -T5 ^ 128:=⟨_,rfl⟩
    have Gb3:B.natDegree<=64:=by
      rw [hB,hsp]
      have d1:(linear η umz.BMK).natDegree<=16:=ujC η umz.BMK 4 (by decide)
      have d2:(C (η umz.CMZ)*linear η ZN).natDegree<=64:=(natDegree_C_mul_le _ _).trans hdl.le
      have d3:(C (η umz.Bmg)*linear η umz.BSJ).natDegree<=32:=
        (natDegree_C_mul_le _ _).trans (ujC η umz.BSJ 5 (by decide))
      exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by omega) d2)) (by omega))
    have I8K:g=(C (α ^ 128)*B+linear η ZN)*A.e ^ 128+Q ^ 128:=by
      rw [hgdef,raw.eu,raw.len,hpQ]
      have BUH:(C α*T5*A.e+Q) ^ 128=C (α ^ 128)*T5 ^ 128*A.e ^ 128+Q ^ 128:=by
        rw [show (128:ℕ)=2 ^ 7 by decide,add_pow_char_pow _ _ 2,mul_pow,mul_pow, <-map_pow]
      rw [BUH]
      have AQ2:linear η AHY=B+T5 ^ 128:=by rw [hB];ring
      rw [AQ2]
      have h2:(2:L[X])=0:=CharTwo.two_eq_zero
      linear_combination C (α ^ 128)*T5 ^ 128*A.e ^ 128*h2
    rw [I8K]
    have l1:((C (α ^ 128)*B+linear η ZN)*A.e ^ 128).natDegree<=128*A.e.natDegree+64:=by
      have ha0:(C (α ^ 128)*B+linear η ZN).natDegree<=64:=
        (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans Gb3) hdl.le)
      refine natDegree_mul_le.trans ?_;rw [natDegree_pow];omega
    have l2:(Q ^ 128).natDegree=128*A.e.natDegree+128*s':=by rw [natDegree_pow,hs'.2.2];omega
    rw [natDegree_add_eq_right_of_natDegree_lt (by omega),l2]
  have hgn:g ≠ 0:=by intro hz;rw [hz,natDegree_zero] at EYT;omega
  obtain ⟨p1_c,ph_c⟩:=raw.u4e hd (by decide) c (by omega)
  obtain ⟨_,_,pu_c,pv_c⟩:=raw.pack le_rfl
  rw [raw.len] at pu_c pv_c
  have pg0:ABj A 1 128 c (A.e ^ 128):=by
    simpa only [one_mul,mul_zero,add_zero,zero_add] using p1_c.mul pv_c
  have pg1:ABj A 1 128 c g:=by
    rw [hgdef];apply ABj.add
    . apply ABj.scale
      simpa only [mul_zero,add_zero,zero_add] using ph_c.mul pv_c
    . simpa only [one_mul,mul_zero,add_zero,zero_add] using p1_c.mul pu_c
  obtain ⟨vg,_⟩:∃ v:AXS A 1 128 c (128*A.e.natDegree) (128*s'),True:=
    ⟨⟨⟨A.e ^ 128,pow_ne_zero _ raw.en,by rw [natDegree_pow],pg0⟩,⟨g,hgn,EYT,pg1⟩⟩,trivial⟩
  obtain ⟨uU,_⟩:∃ u:AXS A 0 128 0 (128*A.e.natDegree) 16384,True:=
    ⟨⟨⟨A.e ^ 128,pow_ne_zero _ raw.en,by rw [natDegree_pow],pv_c⟩,⟨A.U,raw.un,by omega,pu_c⟩⟩,trivial⟩
  by_cases hs64':s'=64
  . obtain ⟨uh,_⟩:=Dmu raw hd 128 c IuX (by decide) (by omega)
    have Bdr:(3*c+1*c+8191+1)*7<(3+1)*(1+1)*(8191+1):=OB hc
    have MG:=C6Y uh vg 3 1 8191 7 ((49151+A.U.natDegree)/7) 1 1 rfl (by omega) ⟨0,by omega⟩
      (by omega) (by omega) (by rw [raw.len];omega) (OE hlo hhi CdC hs64') Bdr
    have rc:=ujy.BMD MG rt
    exact finish_env (fun _=>by omega) (fun _=>by omega)
  by_cases h32':32∣s'
  . obtain ⟨q32,hq32⟩:=h32'
    have CjM : Odd q32 := ⟨q32 / 2, by clear * - hq32 hs' hs64'; omega⟩
    have CMl:s'<=96:=OC hq32 hs'
    have Bdr:(4*0+2*c+4095+1)*13<(4+1)*(2+1)*(4095+1):=OB hc
    have rc:=EVe A R rt raw.len CdC c s'
      4 2 4095 13 2 q32 rfl (by omega) CjM (by omega) (by omega) (by omega) Bdr uU vg
    apply finish_s128
    by_cases Pb:A.U.natDegree<=21119
    . left; clear * - rc hlo Pb CMl; omega
    . by_cases h28:A.U.natDegree<=28269
      . right;left;exact ⟨by omega,OE rc Pb h28 CMl⟩
      . right; right; clear * - rc h28 hhi CMl; omega
  by_cases h16':16∣s'
  . obtain ⟨q16,hq16⟩:=h16'
    have CjM:Odd q16:=by
      by_contra ho
      have h2:q16 % 2=0:=by by_contra h;refine ho ⟨q16/2,?_⟩;omega
      refine h32' ⟨q16 / 2, ?_⟩; clear * - hq16 h2; omega
    have CMl:s'<=112:=OC hq16 hs'
    have Bdr:(9*0+2*c+2047+1)*24<(9+1)*(2+1)*(2047+1):=OB hc
    have rc:=EVe A R rt raw.len CdC c s'
      9 2 2047 24 3 q16 rfl (by omega) CjM (by omega) (by omega) (by omega) Bdr uU vg
    apply finish_s128
    by_cases Pb:A.U.natDegree<=21119
    . left; clear * - rc hlo Pb CMl; omega
    . by_cases h28:A.U.natDegree<=28269
      . right;left;exact ⟨by omega,OE rc Pb h28 CMl⟩
      . right; right; clear * - rc h28 hhi CMl; omega
  by_cases h8':8∣s'
  . obtain ⟨q8,hq8⟩:=h8'
    have Iuh:s'<64:=by by_contra hge;refine h9b ⟨?_,h16'⟩;omega
    have CjM:Odd q8:=by
      by_contra ho
      have h2:q8 % 2=0:=by by_contra h;refine ho ⟨q8/2,?_⟩;omega
      refine h16' ⟨q8 / 2, ?_⟩; clear * - hq8 h2; omega
    have CMl:s'<=56:=OC hq8 Iuh
    have Bdr:(27*0+3*c+1023+1)*64<(27+1)*(3+1)*(1023+1):=OB hc
    have rc:=EVe A R rt raw.len CdC c s'
      27 3 1023 64 4 q8 rfl (by omega) CjM (by omega) (by omega) (by omega) Bdr uU vg
    apply finish_s128
    by_cases Pb:A.U.natDegree<=21119
    . left; clear * - rc hlo Pb CMl; omega
    . by_cases h28:A.U.natDegree<=28269
      . right;left;exact ⟨by omega,OE rc Pb h28 CMl⟩
      . right; right; clear * - rc h28 hhi CMl; omega
  have Gce:s'<32/\ 4∣s':=by
    have IuP:s'<64:=by by_contra hge;refine h9b ⟨?_,h16'⟩;omega
    have GcS:s'<32:=by by_contra hge;refine h9ef (.inl ⟨?_,IuP,h16'⟩);omega
    have h4:4∣s':=by by_contra hn4;refine h9ef (.inr ⟨?_,GcS,hn4⟩);omega
    exact ⟨GcS,h4⟩
  obtain ⟨q4,hq4⟩:=Gce.2
  have CMl:s'<=28:=OC hq4 Gce
  have CjM:Odd q4:=by
    by_contra ho
    have h2:q4 % 2=0:=by by_contra h;refine ho ⟨q4/2,?_⟩;omega
    refine h8' ⟨q4 / 2, ?_⟩; clear * - hq4 h2; omega
  obtain ⟨h',hh'def⟩:∃ q:L[X],q=linear η AHY+C α*T5:=⟨_,rfl⟩
  have hh':BBq h':=by rw [hh'def,Cix];exact GR9 raw.high (GRl α (add_linear _ _))
  have ej':A.J=A.e*h'+Q:=by rw [raw.ej,hpQ,hh'def];ring
  set c':=c -96
  have hc':c'<=159:=by omega
  obtain ⟨p1',ph'⟩:=GTy raw hh' ej' c' (by omega)
  obtain ⟨g',hg'def⟩:∃ q:L[X],q=C (α ^ 128)*(h'*A.e ^ 128)+A.U:=⟨_,rfl⟩
  have GWd:g'.natDegree=128*A.e.natDegree+128*s':=by
    have hge:g'=g+C (α ^ 128*α)*T5*A.e ^ 128:=by
      rw [hg'def,hgdef,hh'def,map_mul];ring
    have l2:(C (α ^ 128*α)*T5*A.e ^ 128).natDegree<=128*A.e.natDegree+128:=
      natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le _ _).trans Ed9.le) (by rw [natDegree_pow])).trans (by omega))
    rw [hge,natDegree_add_eq_left_of_natDegree_lt (by omega),EYT]
  have I8I:g' ≠ 0:=by intro hz;rw [hz,natDegree_zero] at GWd;omega
  have Jfj:ABj A 1 128 c' (A.e ^ 128):=by
    simpa only [one_mul,mul_zero,add_zero,zero_add] using p1'.mul pv_c
  have Jfk:ABj A 1 128 c' g':=by
    rw [hg'def];apply ABj.add
    . apply ABj.scale;simpa only [mul_zero,add_zero,zero_add] using ph'.mul pv_c
    . simpa only [one_mul,mul_zero,add_zero,zero_add] using p1'.mul pu_c
  obtain ⟨vg',_⟩:∃ v:AXS A 1 128 c' (128*A.e.natDegree) (128*s'),True:=
    ⟨⟨⟨A.e ^ 128,pow_ne_zero _ raw.en,by rw [natDegree_pow],Jfj⟩,⟨g',I8I,GWd,Jfk⟩⟩,trivial⟩
  have Bdr:(25*0+5*c'+511+1)*61<(25+1)*(5+1)*(511+1):=OB hc'
  have rc:=EVe A R rt raw.len CdC c' s'
    25 5 511 61 5 q4 rfl (by omega) CjM (by omega) (by omega) (by omega) Bdr uU vg'
  apply finish_s128
  by_cases Pb:A.U.natDegree<=21119
  . left; clear * - rc hlo Pb CMl; omega
  . by_cases h28:A.U.natDegree<=28269
    . right;left;exact ⟨by omega,OE rc Pb h28 CMl⟩
    . right; right; clear * - rc h28 hhi CMl; omega
private theorem Nn (η:BF64→+*L) (A:Source L) (pL:L[X])
    (raw:Frame A 128 16384 (linear η AHY) (linear η ZN) pL)
    (R:Finset L) (rt:ujy.A0L A R)
    (hd:(linear η AHY).natDegree=16384) (hdl:(linear η ZN).natDegree=64)
    (BgF:IsCoprime pL A.e):
    A.U.natDegree<=16384 \/32768<=A.U.natDegree \/128*A.e.natDegree+32768<=A.U.natDegree \/
    (A.U.natDegree<=21119/\ 1408*R.card<=10373120+183*A.U.natDegree) \/
    (21120<=A.U.natDegree/\ 100*R.card<=245000+37*A.U.natDegree) \/
    (A.U.natDegree=128*A.e.natDegree+16384/\ R.card<=A.U.natDegree -15360) \/
    (A.U.natDegree=128*A.e.natDegree+1024/\ 896*R.card<=6291456+149*A.U.natDegree):=by
  have top:=raw.top
  by_cases out:A.U.natDegree<=16384 \/32768<=A.U.natDegree \/128*A.e.natDegree+32768<=A.U.natDegree
  . rcases out with h | h | h
    . exact Or.inl h
    . exact Or.inr (Or.inl h)
    . exact Or.inr (Or.inr (Or.inl h))
  push Not at out
  have hlo:16384<A.U.natDegree:=by omega
  have hhi:A.U.natDegree<32768:=by omega
  have DIe:A.U.natDegree<128*A.e.natDegree+32768:=by omega
  set c:=A.U.natDegree/128 with D2z
  have hc:128<=c/\ c<=255:=by omega
  have finish_env (h1:A.U.natDegree<=21119 ->1408*R.card<=10373120+183*A.U.natDegree)
      (h2:21120<=A.U.natDegree ->100*R.card<=245000+37*A.U.natDegree):
      A.U.natDegree<=16384 \/32768<=A.U.natDegree \/128*A.e.natDegree+32768<=A.U.natDegree \/
      (A.U.natDegree<=21119/\ 1408*R.card<=10373120+183*A.U.natDegree) \/
      (21120<=A.U.natDegree/\ 100*R.card<=245000+37*A.U.natDegree) \/
      (A.U.natDegree=128*A.e.natDegree+16384/\ R.card<=A.U.natDegree -15360) \/
      (A.U.natDegree=128*A.e.natDegree+1024/\ 896*R.card<=6291456+149*A.U.natDegree):=by
    by_cases Pb:A.U.natDegree<=21119
    . right;right;right;left;exact ⟨Pb,h1 Pb⟩
    . right;right;right;right;left;exact ⟨by omega,h2 (by omega)⟩
  have finish_3x3 (ind:uvA.FC8 A.e (A.e*linear η AHY+pL) (linear η ZN)):=by
    have r:=uvA.EV9 raw rt hd ind
    exact finish_env (fun _=>by omega) (fun _=>by omega)
  by_cases ple:pL.natDegree<=A.e.natDegree
  . exact finish_3x3 (umz.HUy η raw.en (by omega) (by omega) (by omega) (by omega))
  set s:=pL.natDegree -A.e.natDegree
  have hs:1<=s/\ s<=255/\ pL.natDegree=A.e.natDegree+s/\ A.U.natDegree=128*A.e.natDegree+128*s:=by
    omega
  by_cases hs32:s<32
  . by_cases h4:s=4
    . exact finish_3x3 (umz.LLA η raw.en (by omega) (by omega))
    by_cases h8:s=8
    . rcases umz.Opl η raw.en BgF (by omega) (by omega) with a | a
      . exact finish_3x3 a
      . have r:=uvA.LH2 raw rt hd (by omega) a
        right;right;right;right;right;right;constructor<;>omega
    by_cases YF:s=16
    . obtain ⟨u,v⟩:=Dmu raw hd s c hs.2.2.1 (by omega) (by omega)
      have Bdr:(2*c+7*0+2047+1)*19<(2+1)*(7+1)*(2047+1):=OB hc
      have MG:=C6Y u v 2 7 2047 19 ((34815+7*A.U.natDegree)/19) 3 1 rfl (by omega) ⟨0,by omega⟩
        (by omega) (by omega) (by rw [raw.len];omega) (by omega) Bdr
      have rc:=ujy.BMD MG rt
      exact finish_env (fun _=>by omega) (fun _=>by omega)
    . exact finish_3x3 (umz.HUy η raw.en (by omega) (by omega) (by omega) (by omega))
  by_cases YF:¬ 16∣s
  . exact finish_3x3 (umz.GSj η raw.en hs.2.2.1 (by omega) YF)
  push Not at YF
  obtain ⟨k0,hk0⟩:=YF
  by_cases A1z:Odd k0
  . obtain ⟨u,v⟩:=Dmu raw hd s c hs.2.2.1 (by omega) (by omega)
    have Bdr:(2*c+7*0+2047+1)*19<(2+1)*(7+1)*(2047+1):=OB hc
    have MG:=C6Y u v 2 7 2047 19 ((34815+7*A.U.natDegree)/19) 3 k0 rfl (by omega) A1z
      (by omega) (by omega) (by rw [raw.len];omega) (by omega) Bdr
    have rc:=ujy.BMD MG rt
    exact finish_env (fun _=>by omega) (fun _=>by omega)
  by_cases hm4:k0 % 4=2
  . obtain ⟨u,v⟩:=Dmu raw hd s c hs.2.2.1 (by omega) (by omega)
    have Bdr:(2*c+2*0+4095+1)*8<(2+1)*(2+1)*(4095+1):=OB hc
    have MG:=C6Y u v 2 2 4095 8 ((36863+2*A.U.natDegree)/8) 2 (k0/2) rfl (by omega) ⟨k0/4,by omega⟩
      (by omega) (by omega) (by rw [raw.len];omega) (by omega) Bdr
    have rc:=ujy.BMD MG rt
    exact finish_env (fun _=>by omega) (fun _=>by omega)
  have Q1:s=64 \/s=128 \/s=192:=by
    have:k0 % 2=0:=by by_contra h;exact A1z ⟨k0/2,by omega⟩
    omega
  rcases Q1 with hs64 | hs128 | hs192
  . obtain ⟨h1,h2⟩:=Nt η A pL raw R rt hd hdl hlo hhi c D2z hc (by omega) (by omega)
    exact finish_env h1 h2
  . rcases Nr η A pL raw R rt hd hdl hlo hhi c D2z hc (by omega) (by omega) with h1 | h2 | h3
    . exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
    . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,h3⟩)))))
  . obtain ⟨u,v⟩:=Dmu raw hd s c hs.2.2.1 (by omega) (by omega)
    by_cases h29:A.U.natDegree<=29183
    . have Q6:c<=227:=by omega
      have Bdr:(4*c+1*0+8191+1)*9<(4+1)*(1+1)*(8191+1):=OB Q6
      have MG:=C6Y u v 4 1 8191 9 ((73727+A.U.natDegree)/9) 1 3 rfl (by omega) ⟨1,by omega⟩
        (by omega) (by omega) (by rw [raw.len];omega) (OE hlo hhi hs hs192) Bdr
      have rc:=ujy.BMD MG rt
      exact finish_env (fun h => by clear * - h rc hlo hhi h29 hs hs192; omega)
        (fun h => by clear * - h rc hlo hhi h29 hs hs192; omega)
    . have Bdr:(3*c+1*0+8191+1)*7<(3+1)*(1+1)*(8191+1):=OB hc
      have MG:=C6Y u v 3 1 8191 7 ((57343+A.U.natDegree)/7) 1 3 rfl (by omega) ⟨1,by omega⟩
        (by omega) (by omega) (by rw [raw.len];omega) (OE hlo hhi hs hs192) Bdr
      have rc:=ujy.BMD MG rt
      exact finish_env (fun h => by clear * - h rc hlo hhi h29 hs hs192; omega)
        (fun h => by clear * - h rc hlo hhi h29 hs hs192; omega)
theorem Frame.uBPV75_32 {S:Source K} {p:K[X]}
    (f:Frame S 128 16384 (linear emb AHY) (linear emb ZN) p):
    ∃ M:ℕ,Witness S M/\
      (S.U.natDegree<=16384 \/32768<=S.U.natDegree \/128*S.e.natDegree+32768<=S.U.natDegree \/
       (S.U.natDegree<=21119/\ 1408*M<=10373120+183*S.U.natDegree) \/
       (21120<=S.U.natDegree/\ 100*M<=245000+37*S.U.natDegree) \/
       (S.U.natDegree=128*S.e.natDegree+16384/\ M<=S.U.natDegree -15360) \/
       (S.U.natDegree=128*S.e.natDegree+1024/\ 896*M<=6291456+149*S.U.natDegree)):=by
  let η:=(jK).comp emb
  let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
  have un:A.U ≠ 0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
  have WU:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
  have cr:IsCoprime A.U (A.e ^ A.ℓ):=by
    change IsCoprime (S.U.map jK) ((S.e.map jK) ^ S.ℓ)
    rw [<-Polynomial.map_pow];exact f.AsZ.map (mapRingHom jK)
  let pL:=p.map jK
  have raw:Frame A 128 16384 (linear η AHY) (linear η ZN) pL:=by
    refine ⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
      (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,WU,cr,add_linear _ _,add_linear _ _,
      ?_,?_,?_,?_⟩
    . change S.J.map jK=_;rw [f.ej,Polynomial.map_add,Polynomial.map_mul,CFO]
    . change S.U.map jK=_;rw [f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,CFO]
    . change (S.J.map jK).natDegree=(S.e.map jK).natDegree+16384;rw [natDegree_map,natDegree_map,f.jd]
    . change (S.U.map jK).natDegree=max (128*(S.e.map jK).natDegree+128/2) (128*pL.natDegree)
      rw [natDegree_map,natDegree_map,natDegree_map,f.top]
  let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
  have rt:ujy.A0L A R:=by
    intro x hx
    obtain ⟨u,v⟩:=Finset.mem_filter.mp hx
    have hu:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
    refine ⟨v,hu,?_⟩
    intro ne;obtain ⟨b,c,eq⟩:=WU
    have hh:=congrArg (Polynomial.eval x) eq
    simp [eval_add,eval_mul,v,ne] at hh
  have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
  have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
  have hd:(linear η AHY).natDegree=16384:=udv η AHY 14 (by decide) (by decide+kernel)
  have hdl:(linear η ZN).natDegree=64:=udv η ZN 6 unQ.1 unQ.2
  have BgF:IsCoprime pL A.e:=by
    obtain ⟨u,v,eq⟩:=WU
    refine ⟨u,v+u*linear η AHY,?_⟩
    rw [raw.ej] at eq;linear_combination eq
  refine ⟨R.card,?_,?_⟩
  . let Q:=∏ a∈R,(Polynomial.X -C a)
    have qn:Q ≠ 0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
    have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
    refine ⟨1,by decide,Q,qn,by omega,?_⟩
    intro x hx hu
    have mem:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
    apply (rootMultiplicity_pos qn).mpr
    exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ mem)
  . have h:=Nn η A pL raw R rt hd hdl BgF
    rw [nd,ne] at h;exact h
theorem Frame.uBPV76_64 {S:Source K} {p:K[X]}
    (f:Frame S 256 8192 (linear emb AAZ) (linear emb ABx) p):
    ∃ M:ℕ,Witness S M/\
    (256*S.e.natDegree+16384<=S.U.natDegree \/
      1408*M<=2097152+395*S.U.natDegree \/
      ((S.U.natDegree=256*S.e.natDegree+4096 \/S.U.natDegree=256*S.e.natDegree+8192)/\
        12288<=S.U.natDegree/\ 1792*M<=6291456+277*S.U.natDegree) \/
      (16128<S.U.natDegree/\ S.U.natDegree=256*S.e.natDegree+8192)):=by
  let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
  have un:A.U ≠ 0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
  have WU:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
  have cr:IsCoprime A.U (A.e ^ A.ℓ):=by
    change IsCoprime (S.U.map jK) ((S.e.map jK) ^ S.ℓ)
    rw [<-Polynomial.map_pow]
    exact f.AsZ.map (mapRingHom jK)
  have raw:Frame A 256 8192 (linear ((jK).comp emb) AAZ) (linear ((jK).comp emb) ABx) (p.map jK):=by
    refine ⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
      (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,WU,cr,add_linear _ _,add_linear _ _,
      ?_,?_,?_,?_⟩
    . change S.J.map jK=_;rw [f.ej,Polynomial.map_add,Polynomial.map_mul,CFO]
    . change S.U.map jK=_;rw [f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,CFO]
    . change (S.J.map jK).natDegree=(S.e.map jK).natDegree+8192;rw [natDegree_map,natDegree_map,f.jd]
    . change (S.U.map jK).natDegree=max (256*(S.e.map jK).natDegree+256/2) (256*(p.map jK).natDegree)
      rw [natDegree_map,natDegree_map,natDegree_map,f.top]
  let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
  have rt:ujy.A0L A R:=by
    intro x hx
    obtain ⟨u,v⟩:=Finset.mem_filter.mp hx
    have hu:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
    refine ⟨v,hu,?_⟩
    intro ne
    obtain ⟨b,c,eq⟩:=WU
    have hh:=congrArg (Polynomial.eval x) eq
    simp [eval_add,eval_mul,v,ne] at hh
  have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
  have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
  have np:(p.map jK).natDegree=p.natDegree:=natDegree_map jK
  have top:=f.top
  have hd:(linear ((jK).comp emb) AAZ).natDegree=8192:=udv _ AAZ 13 unA.1 unA.2
  have BgF:IsCoprime (p.map jK) A.e:=by
    obtain ⟨u,v,eq⟩:=WU
    refine ⟨u,v+u*linear ((jK).comp emb) AAZ,?_⟩
    rw [raw.ej] at eq;linear_combination eq
  refine ⟨R.card,?_,?_⟩
  . let Q:=∏ a∈R,(Polynomial.X -C a)
    have qn:Q ≠ 0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
    have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
    refine ⟨1,by decide,Q,qn,by omega,?_⟩
    intro x hx hu
    have mem:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
    apply (rootMultiplicity_pos qn).mpr
    exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ mem)
  . by_cases h:256*S.e.natDegree+16384<=S.U.natDegree
    . left;exact h
    have hlt:(p.map jK).natDegree<A.e.natDegree+64:=by omega
    have N5:∀ Q:L[X],Q ≠ 0 ->Q.natDegree<=64 ->
        (∀ x:L,(A.e*linear ((jK).comp emb) AAZ+p.map jK).eval x=0 ->
          (A.e ^ 256*linear ((jK).comp emb) ABx+(p.map jK) ^ 256).eval x=0 ->Q.eval x=0) ->
        R.card<=64:=by
      intro Q qn qd hQ
      have AQ2:R ⊆ Q.roots.toFinset:=by
        intro x hx
        have ⟨hJ,hU,_⟩:=rt x hx
        have hJ':(A.e*linear ((jK).comp emb) AAZ+p.map jK).eval x=0:=by
          rw [mul_comm, <-raw.ej];exact hJ
        have hU':(A.e ^ 256*linear ((jK).comp emb) ABx+(p.map jK) ^ 256).eval x=0:=by
          have hl:A.ℓ=256:=raw.len
          rw [mul_comm, <-hl, <-raw.eu];exact hU
        exact Multiset.mem_toFinset.mpr ((mem_roots qn).mpr (hQ x hJ' hU'))
      exact ((Finset.card_le_card AQ2).trans (Multiset.toFinset_card_le _)).trans ((Polynomial.card_roots' Q).trans qd)
    by_cases d8:(p.map jK).natDegree=A.e.natDegree+8
    . by_cases he:0<A.e.natDegree
      . have r:=uvA.FE0 raw rt hd (umz.Okc ((jK).comp emb) raw.en he d8)
        right;left;omega
      . have r:=uvA.FE0 raw rt hd (umz.OUW (p:=p.map jK) ((jK).comp emb) raw.en (by omega) (by omega))
        right;left;omega
    by_cases d16:(p.map jK).natDegree=A.e.natDegree+16
    . by_cases he:0<A.e.natDegree
      . rcases umz.Okl ((jK).comp emb) raw.en BgF he d16 with a | ⟨UJ,a⟩
        . have r:=uvA.FE0 raw rt hd a
          right;left;omega
        . have r:=uvA.HTN raw rt hd a
          right;right;left;exact ⟨.inl (by omega),by omega,by omega⟩
      . rcases umz.OUY (p:=p.map jK) ((jK).comp emb) raw.en (by omega) (by omega) with a | ⟨Q,qn,qd,hQ⟩
        . have r:=uvA.FE0 raw rt hd a
          right;left;omega
        . have rc:=N5 Q qn qd hQ
          right;left;omega
    by_cases d32:(p.map jK).natDegree=A.e.natDegree+32
    . by_cases he:0<A.e.natDegree
      . by_cases cap16:S.U.natDegree<=16128
        . rcases umz.Okm ((jK).comp emb) raw.en BgF he (by omega) d32 with a | ⟨UJ,a⟩
          . have r:=uvA.FE0 raw rt hd a
            right;left;omega
          . have r:=uvA.HTN raw rt hd a
            right;right;left;exact ⟨.inr (by omega),by omega,by omega⟩
        . right;right;right;exact ⟨by omega,by omega⟩
      . rcases umz.OUZ (p:=p.map jK) ((jK).comp emb) raw.en (by omega) (by omega) with a | ⟨Q,qn,qd,hQ⟩
        . have r:=uvA.FE0 raw rt hd a
          right;left;omega
        . have rc:=N5 Q qn qd hQ
          right;left;omega
    have r:=uvA.FE0 raw rt hd (umz.OgI ((jK).comp emb) raw.en hlt d8 d16 d32)
    right;left;omega
theorem Frame.uBPV76_32 {S:Source K} {p:K[X]}
    (f:Frame S 128 16384 (linear emb AHY) (linear emb ZN) p):
    ∃ M:ℕ,Witness S M/\
    (128*S.e.natDegree+4096<=S.U.natDegree \/
      704*M<=2097152+203*S.U.natDegree \/
      (S.U.natDegree=128*S.e.natDegree+1024/\ (32768<S.U.natDegree \/896*M<=6291456+149*S.U.natDegree)) \/
      S.U.natDegree=128*S.e.natDegree+2048 \/
      (S.e.natDegree=0/\ (S.U.natDegree=512 \/S.U.natDegree=1024))):=by
  let A:Source L:=⟨S.e.map jK,S.J.map jK,S.U.map jK,S.ℓ⟩
  have un:A.U ≠ 0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f.un
  have WU:IsCoprime A.J A.e:=f.red.map (mapRingHom jK)
  have cr:IsCoprime A.U (A.e ^ A.ℓ):=by
    change IsCoprime (S.U.map jK) ((S.e.map jK) ^ S.ℓ)
    rw [<-Polynomial.map_pow]
    exact f.AsZ.map (mapRingHom jK)
  have raw:Frame A 128 16384 (linear ((jK).comp emb) AHY) (linear ((jK).comp emb) ZN) (p.map jK):=by
    refine ⟨f.len,f.pow,(Polynomial.map_ne_zero_iff (jK).injective).mpr f.jn,
      (Polynomial.map_ne_zero_iff (jK).injective).mpr f.en,un,WU,cr,add_linear _ _,add_linear _ _,
      ?_,?_,?_,?_⟩
    . change S.J.map jK=_;rw [f.ej,Polynomial.map_add,Polynomial.map_mul,CFO]
    . change S.U.map jK=_;rw [f.eu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,CFO]
    . change (S.J.map jK).natDegree=(S.e.map jK).natDegree+16384;rw [natDegree_map,natDegree_map,f.jd]
    . change (S.U.map jK).natDegree=max (128*(S.e.map jK).natDegree+128/2) (128*(p.map jK).natDegree)
      rw [natDegree_map,natDegree_map,natDegree_map,f.top]
  let R:=A.U.roots.toFinset.filter (fun x=>A.J.eval x=0)
  have rt:ujy.A0L A R:=by
    intro x hx
    obtain ⟨u,v⟩:=Finset.mem_filter.mp hx
    have hu:A.U.eval x=0:=(mem_roots un).mp (Multiset.mem_toFinset.mp u)
    refine ⟨v,hu,?_⟩
    intro ne
    obtain ⟨b,c,eq⟩:=WU
    have hh:=congrArg (Polynomial.eval x) eq
    simp [eval_add,eval_mul,v,ne] at hh
  have nd:A.U.natDegree=S.U.natDegree:=natDegree_map jK
  have ne:A.e.natDegree=S.e.natDegree:=natDegree_map jK
  have np:(p.map jK).natDegree=p.natDegree:=natDegree_map jK
  have top:=f.top
  have hd:(linear ((jK).comp emb) AHY).natDegree=16384:=udv _ AHY 14 uhw.1 uhw.2
  have BgF:IsCoprime (p.map jK) A.e:=by
    obtain ⟨u,v,eq⟩:=WU
    refine ⟨u,v+u*linear ((jK).comp emb) AHY,?_⟩
    rw [raw.ej] at eq;linear_combination eq
  refine ⟨R.card,?_,?_⟩
  . let Q:=∏ a∈R,(Polynomial.X -C a)
    have qn:Q ≠ 0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero _
    have qd:Q.natDegree=R.card:=natDegree_finsetProd_X_sub_C_eq_card R (fun a=>a)
    refine ⟨1,by decide,Q,qn,by omega,?_⟩
    intro x hx hu
    have mem:x∈R:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots un).mpr hu),hx⟩
    apply (rootMultiplicity_pos qn).mpr
    exact dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ mem)
  . by_cases h:128*S.e.natDegree+4096<=S.U.natDegree
    . left;exact h
    have hlt:(p.map jK).natDegree<A.e.natDegree+32:=by omega
    by_cases d4:(p.map jK).natDegree=A.e.natDegree+4
    . by_cases he:0<A.e.natDegree
      . have r:=uvA.Iaj raw rt hd (umz.OSS ((jK).comp emb) raw.en he d4)
        right;left;omega
      . right;right;right;right;exact ⟨by omega, .inl (by omega)⟩
    by_cases d8:(p.map jK).natDegree=A.e.natDegree+8
    . by_cases he:0<A.e.natDegree
      . rcases umz.OST ((jK).comp emb) raw.en BgF he d8 with a | a
        . have r:=uvA.Iaj raw rt hd a
          right;left;omega
        . by_cases hi32:S.U.natDegree<=32768
          . have r:=uvA.LH2 raw rt hd (by omega) a
            right;right;left;exact ⟨by omega, .inr (by omega)⟩
          . right;right;left;exact ⟨by omega, .inl (by omega)⟩
      . right;right;right;right;exact ⟨by omega, .inr (by omega)⟩
    by_cases d16:(p.map jK).natDegree=A.e.natDegree+16
    . right;right;right;left;omega
    have r:=uvA.Iaj raw rt hd (umz.OOM ((jK).comp emb) raw.en hlt d4 d8 d16)
    right;left;omega
end
end ProximityPrize.SubmissionBinaryLower.ucG
