import ProximityPrize.SubmissionBinaryLower.PackOfFourthTVal47
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 600000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ew.afk
open Polynomial ubi NQ
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
open u3Y
variable [Infinite L]
structure auR (p q:BiPoly L)(x y:L):Prop where
 pc:p.natDegree<=5
 qc:q.natDegree=4
 rn:resultant p q 5 4≠0
 prim:residue (tU x 0 p)≠0\/residue (tU x 0 q)≠0
 he:∀j,j%2=1->(tU x y q).coeff j=0
 fe:∀j,(tU x y p).coeff (2*j+1)=((tU x y q).coeff (2*j)).derivative
namespace auR
variable {p q:BiPoly L}{x y:L}(s:auR p q x y)
def dgQ(p q:BiPoly L)(x y:L)(n B a:ℕ):Prop:=
 ∀g:Nx L,g.f=tU x y p->g.h=tU x y q->Nx.b3l g n B a
include s in
lemma choose:
  ∃g:Nx L,g.f=tU x y p/\g.h=tU x y q/\g.a≠0/\g.asD /\
   resultant g.f g.h 5 4≠0 /\
   (resultant g.f g.h 5 4).rootMultiplicity 0=(resultant p q 5 4).rootMultiplicity x:=by
 obtain⟨g,gf,gh,an⟩:=Nx.iF6 _ _ ((uo8 p x y).le.trans s.pc)
  ((uo8 q x y).trans s.qc) s.he s.fe
 have v:resultant g.f g.h 5 4=taylor x (resultant p q 5 4):=by
  rw[gf,gh,erj p q x y s.pc s.qc]
 have z (u:BiPoly L)(n:residue (tU x 0 u)≠0):residue (tU x y u)≠0:=by
  rw[urd] at n ⊢
  intro w
  have d:u.map (evalRingHom x)=0:=(taylorEquiv y).injective (by simpa using w)
  exact n (by rw[d];simp)
 exact⟨g,gf,gh,an,by rw[Nx.asD,gf,gh];exact s.prim.imp (z p) (z q),
  by rw[v];exact fun a=>s.rn ((taylorEquiv x).injective (by simpa using a)),
  by rw[v];exact u2b s.rn x⟩
lemma dyW(g:Nx L)(d:g.f=tU x y p)(j:g.h=tU x y q)
  {B:ℕ}(P:L[X])(h:q.eval P≠0)(e:p.eval P=q.eval P*P.derivative)
  (b:(q.eval P).rootMultiplicity x<=B):
  ∃t:g.IS B,t.P=taylor x P-C y/\t.r=(q.eval P).rootMultiplicity x:=by
 let R:=taylor x P-C y
 have a:g.h.eval R=taylor x (q.eval P):=by rw[j];exact unu _ _ _ _
 have k:g.h.eval R≠0:=by
  rw[a]
  exact fun z=>h ((taylorEquiv x).injective (by simpa using z))
 have c:g.f.eval R=g.h.eval R*R.derivative:=by
  rw[a,d];unfold R
  rw[unu,e,taylor_mul,taylor_derivative,derivative_sub,derivative_C,sub_zero]
 have r:(g.h.eval R).rootMultiplicity 0=(q.eval P).rootMultiplicity x:=by
  rw[a];exact u2b h x
 exact⟨⟨R,k,c,r.le.trans b⟩,rfl,r⟩
lemma mgI(g:Nx L)(m:g.h=tU x y q)(r:ℕ):
  upW x r (q.coeff 4) (q.coeff 2)=upW 0 r g.a g.b:=by
 have h (j:ℕ):(g.h.comp (X+C (C y))).coeff j=taylor x (q.coeff j):=by
  rw[m,tU,comp_assoc,add_comp,C_comp,X_comp,<-add_assoc,add_right_comm,
   CharTwo.add_self_eq_zero,zero_add,comp_X,coeff_map]
  simp[taylor_apply,add_comm]
 have f:=h 4
 have d:=h 2
 have l:(X+C (C y))^2=X^2+(C (C y))^2:=CharTwo.add_sq _ _
 have n:(X+C (C y))^4=X^4+(C (C y))^4:=add_pow_char_pow _ _ 2 2
 simp only[Nx.h,add_comp,mul_comp,pow_comp,C_comp,X_comp,l,n,
  coeff_add,coeff_C_mul,coeff_X_pow,<-C_pow,coeff_C] at f d
 norm_num at f d
 have k (P:L[X]):(taylor x P).rootMultiplicity 0=P.rootMultiplicity x:=by
  by_cases z:P=0
  ·simp[z]
  exact u2b z x
 have c (P:L[X]):taylor x P=0↔P=0:=
  ⟨fun e=>(taylorEquiv x).injective (by simpa using e),fun e=>by simp[e]⟩
 simp only[upW,f,d,c,k]
include s in
lemma base(B:ℕ){k:ℕ}(j:dgQ p q x y 0 B k):
  ∃d:VU L,5*d.cost+10000^2*k<=10000^2*(4*(resultant p q 5 4).rootMultiplicity x+25) /\
   ∀P:L[X],q.eval P≠0->p.eval P=q.eval P*P.derivative->
    (q.eval P).rootMultiplicity x<=B->
    d.acw (taylor x P)=10000*(q.eval P).rootMultiplicity x /\
    d.count (taylor x P)<=(q.eval P).rootMultiplicity x:=by
 obtain⟨g,gf,gh,an,hp,rn,h⟩:=s.choose
 obtain⟨d,v,f⟩:=jT7 g hp B an rn (j g gf gh)
 obtain⟨a,c,_,_,m⟩:=translate d y
 refine⟨a,by rwa [c,<-h],?_⟩
 intro P l e b
 obtain⟨t,r,u⟩:=dyW g gf gh P l e b
 rw[(m _).1,(m _).2,<-r,<-u]
 exact f t
include s in
lemma k2n(n B:ℕ)(G:n<=5)
  (H:Oi (tU x y p) n)(I:Oi (tU x y q) n)
  (E:¬Oi (tU x y p) (n+1)\/¬Oi (tU x y q) (n+1)){A:ℕ}(o:dgQ p q x y n B A):
  ∃d:VU L,tK d n ((resultant p q 5 4).rootMultiplicity x) (A) /\
   (3<=n->n<=4->[y]∈d.keys/\d.wt [y]=70500) /\
   (n=5->[y]∈d.keys/\d.wt [y]=100000) /\
   (1<=n->n<=2->[y]∈d.keys/\58000<=d.wt [y]) /\
   ∀P:L[X],q.eval P≠0->p.eval P=q.eval P*P.derivative->
    (q.eval P).rootMultiplicity x<=B->
    d.acw (taylor x P)=10000*(q.eval P).rootMultiplicity x+
     (if P.eval x=y then (if n=5 then 50000 else if n=1 then 48000 else 40500) else 0) /\
    d.count (taylor x P)+(if P.eval x=y then 2 else 0)<=
     (q.eval P).rootMultiplicity x+(if n<=2 then 4 else 0):=by
 obtain⟨g,gf,gh,an,hp,rn,h⟩:=s.choose
 have a:g.Core n:=⟨by rw[gf];exact H,by rw[gh];exact I,by rw[gf,gh];exact E,G⟩
 obtain⟨d,v,j,j5,j1,f⟩:=g.k2p n B a hp an rn (o g gf gh)
 obtain⟨a,c,k,w,m⟩:=translate d y
 refine⟨a,by rw[tK,c,<-h];exact v,fun i l=>⟨k (j i l).1,w.trans (j i l).2⟩,
  fun C=>⟨k (j5 C).1,w.trans (j5 C).2⟩,fun i l=>⟨k (j1 i l).1,by rw[w];exact(j1 i l).2⟩,?_⟩
 intro P J e b
 obtain⟨t,r,u⟩:=dyW g gf gh P J e b
 have D:t.P.eval 0=0↔P.eval x=y:=by
  simp[r,taylor_apply,eval_comp,sub_eq_zero]
 have z:=f t
 rw[if_congr D rfl rfl,if_congr D rfl rfl] at z
 rw[(m _).1,(m _).2,<-r,<-u]
 exact z
end auR
end ProximityPrize.SubmissionBinaryLower.Ew.afk
end
end
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ew.afk
open Polynomial ubi NQ
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
open u3Y
variable [Infinite L]
namespace auR
variable {p q:BiPoly L}{x:L}(s:auR p q x 0)
lemma lca(g:Nx L)(n:g.f=tU x 0 p)(o:g.h=tU x 0 q)(r:ℕ):
  uoT x r (q.coeff 4) (q.coeff 2) (p.coeff 2)=uoT 0 r g.a g.b g.v:=by
 have c (h:BiPoly L)(i:ℕ):(tU x 0 h).coeff i=taylor x (h.coeff i):=by
  simp[tU,taylor_apply,add_comm]
 have k:=c q 4
 have j:=c q 2
 have l:=c p 2
 rw[<-o] at k j
 rw[<-n] at l
 simp only[Nx.h,Nx.f,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at k j l
 norm_num at k j l
 have m (P:L[X]):(taylor x P).rootMultiplicity 0=P.rootMultiplicity x:=by
  by_cases z:P=0
  ·simp[z]
  exact u2b z x
 have d (P:L[X]):taylor x P=0↔P=0:=
  ⟨fun e=>(taylorEquiv x).injective (by simpa using e),fun e=>by simp[e]⟩
 simp only[uoT,k,j,l,ne_eq,d,m]
include s in
lemma liD(B:ℕ)(EV:25<=(resultant p q 5 4).rootMultiplicity x):
  ∃d:VU L,d.cost+20000000*uoT x ((resultant p q 5 4).rootMultiplicity x)
   (q.coeff 4) (q.coeff 2) (p.coeff 2)<=10000^2*(resultant p q 5 4).rootMultiplicity x /\
   ∀P:L[X],q.eval P≠0->p.eval P=q.eval P*P.derivative->
    (q.eval P).rootMultiplicity x<=B->
    d.acw (taylor x P)=10000*(q.eval P).rootMultiplicity x /\
    d.count (taylor x P)<=(q.eval P).rootMultiplicity x:=by
 obtain⟨g,gf,gh,an,hp,rn,h⟩:=s.choose
 obtain⟨d,v,f⟩:=jbz g hp B an rn (by rwa [h])
 refine⟨d,by rwa [lca g gf gh,<-h],?_⟩
 intro P a e b
 obtain⟨t,r,u⟩:=dyW g gf gh P a e b
 rw[map_zero,sub_zero] at r
 rw[<-r,<-u]
 exact f t
end auR
end ProximityPrize.SubmissionBinaryLower.Ew.afk
end
end
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ew.afk
open Polynomial ubi NQ
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
structure At (p q:BiPoly L)(k n:ℕ):Prop where
 fp:Oi p n
 fq:Oi q n
 ex:¬Oi p (n+1)\/¬Oi q (n+1)
 shape:n=2*k-1\/n=2*k
 cap:n<=5
lemma at_two{p q:BiPoly L}(a:Oi p 3)(b:Oi q 3)
  (u:¬Oi p 5\/¬Oi q 5):∃n,At p q 2 n:=by
 by_cases z:Oi p 4/\Oi q 4
 ·exact⟨4,z.1,z.2,u,Or.inr rfl,by decide⟩
 exact⟨3,a,b,not_and_or.mp z,Or.inl rfl,by decide⟩
lemma iKI{p q:BiPoly L}(a:Oi q 5)(b:¬Oi q 6)
  (u:Oi (aim p q) 7):At p q 3 5:=by
 refine⟨?_,a,Or.inr b,Or.inl rfl,by decide⟩
 intro i j c
 have t:=u (i+1) j (by omega)
 rw[aim,coeff_add,coeff_C_mul,coeff_add,coeff_X_mul] at t
 cases j with
 | zero=>simpa using t
 | succ j=>rw[coeff_X_mul,a (i+1) j (by omega),add_zero] at t;exact t
def bv9(r k:ℕ):=20000000*(r-(45+21*(if k<=1 then 1 else 0)))
lemma iOz(d:VU L)(r k n:ℕ){e:ℕ}(rate:tK d n r e)(cap:45+21*(if k<=1 then 1 else 0)<=r+e+(if n=3 then 10 else 0))
  (f:k<=3)(c:n=2*k-1\/n=2*k)(t:n<=5):
  d.cost+bv9 (r+e+(if n=3 then 10 else 0)) k+3050000000*(if k=0 then 1 else 0)+1420000000*(if k=1 then 1 else 0)<=
   10000^2*r+3870250000+3229750000*(if 3<=k then 1 else 0):=by
 have a:(n=0)↔k=0:=by omega
 have b:(n=1\/n=2)↔k=1:=by omega
 have v:n=5↔3<=k:=by omega
 have l:n<=2↔k<=1:=by omega
 simp only[tK,a,b,v,l] at rate
 unfold bv9
 set i:=if k=0 then 1 else 0
 set j:=if k=1 then 1 else 0
 set w:=if 3<=k then 1 else 0
 set z:=if k<=1 then 1 else 0
 omega
lemma iMx(r d c k n:ℕ)(g:k<=3)(b:n=2*k-1\/n=2*k)(t:n<=5)
  (v:Prop) [Decidable v](f:k=3->v)
  (e:d=10000*r+(if v then (if n=5 then 50000 else if n=1 then 48000 else 40500) else 0))
  (a:c+(if v then 2 else 0)<=r+(if n<=2 then 4 else 0)):
  10000*r+40500*(if v then 1 else 0)+9500*(if 3<=k then 1 else 0)<=d /\
  c+2*(if v then 1 else 0)<=r+4*((if k=0 then 1 else 0)+(if k=1 then 1 else 0)):=by
 by_cases z:v
 ·simp only[z,ite_true] at *
  split_ifs at *<;>omega
 have h:k≠3:=mt f z
 simp only[z,ite_false] at *
 split_ifs at *<;>omega
lemma auR.avK[Infinite L]{p q:BiPoly L}{x y:L}(s:auR p q x y)(B k n:ℕ)
  (a:At (tU x y p) (tU x y q) k n)(l:k<=3)
  {c:ℕ}(cap:45+21*(if k<=1 then 1 else 0)<=(resultant p q 5 4).rootMultiplicity x+c+(if n=3 then 10 else 0))
  (g:k=3->∀P:L[X],p.eval P=q.eval P*P.derivative->P.eval x=y)(f:auR.dgQ p q x y n B c):
  ∃d:VU L,d.cost+bv9 ((resultant p q 5 4).rootMultiplicity x+c+(if n=3 then 10 else 0)) k+
   3050000000*(if k=0 then 1 else 0)+1420000000*(if k=1 then 1 else 0)<=
   10000^2*(resultant p q 5 4).rootMultiplicity x+3870250000+3229750000*(if 3<=k then 1 else 0) /\
   (k=2->[y]∈d.keys/\d.wt [y]=70500) /\
   (k=3->[y]∈d.keys/\d.wt [y]=100000) /\
   (k=1->[y]∈d.keys/\58000<=d.wt [y]) /\
   ∀P:L[X],q.eval P≠0->p.eval P=q.eval P*P.derivative->
    (q.eval P).rootMultiplicity x<=B->
    10000*(q.eval P).rootMultiplicity x+40500*(if P.eval x=y then 1 else 0)+
     9500*(if 3<=k then 1 else 0)<=d.acw (taylor x P) /\
    d.count (taylor x P)+2*(if P.eval x=y then 1 else 0)<=
     (q.eval P).rootMultiplicity x+4*((if k=0 then 1 else 0)+(if k=1 then 1 else 0)):=by
 obtain⟨d,r,j,j5,j1,h⟩:=s.k2n n B a.cap a.fp a.fq a.ex f
 have m:=a.shape
 have o:=a.cap
 refine⟨d,iOz d _ k n r cap l m o,fun v=>j (by omega) (by omega),
  fun v=>j5 (by omega),fun v=>j1 (by omega) (by omega),?_⟩
 intro P t e b
 obtain⟨z,u⟩:=h P t e b
 exact iMx _ _ _ k n l m a.cap _ (fun h=>g h P e) z u
