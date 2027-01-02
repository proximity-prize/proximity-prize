import ProximityPrize.SubmissionBinaryLower.GroupOfFourthDrop47
set_option Elab.async false
set_option linter.all false
section ProofsFourthMass73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
open Polynomial ubl
open scoped BigOperators Classical
set_option maxHeartbeats 3700000
set_option maxRecDepth 4400
namespace Site
variable {d h e n l u a r A B y s v:ℤ}
def cML(n a e A B:ℤ):Prop:=
 (4*A≠n+4*B->a+e=min (4*A) (n+4*B))/\min (4*A) (n+4*B)<=a+e
lemma cVf(p:Site d h e n l u a r A B y s)
 (j:u3k B u e n a v)
 :
 5*(d+2*u)+2*v<=4*A+4/\(e=0->5*(d+2*u)<=4*A+2*n):=by
 obtain⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,OY,out,odd,ev,op,sn,mk⟩:=p
 by_cases b:0<d
 ·have c:=co b
  specialize OY b
  specialize odd b
  specialize ev b
  have x:0<u->r=0:=fun h=>off h b
  clear co off out
  rcases(show n=0\/n=1 by omega) with rfl|rfl<;>
   rcases(show r=0\/r=1 by omega) with rfl|rfl<;>
   rcases j with g|⟨g,m,o,f,k⟩<;>omega
 ·have q:d=0:=by omega
  by_cases t:u=1
  ·have w:=out t q
   rcases j with g|⟨g,m,o,f,k⟩<;>omega
  rcases j with g|⟨g,m,o,f,k⟩<;>omega
lemma cAh(p:Site d h e n l u a r A B y s)
 :
 d+2*u<=A:=by
 obtain⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,OY,out,odd,ev,op,sn,mk⟩:=p
 by_cases b:0<d
 ·have c:=co b
  specialize OY b
  specialize odd b
  specialize ev b
  have k:0<u->r=0:=fun h=>off h b
  clear co off out
  rcases(show n=0\/n=1 by omega) with rfl|rfl<;>
   rcases(show r=0\/r=1 by omega) with rfl|rfl<;>
   omega
 ·have f:d=0:=by omega
  by_cases g:u=1
  ·have j:=out g f
   omega
  omega
lemma cBK(p:Site d h e n l u a r A B y s)
 (j:u3k B u e n a v)
 :
 5*(d+2*u)+12*v<=4*A+4*e+2*s+2*l:=by
 obtain⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,OY,out,odd,ev,op,sn,mk⟩:=p
 by_cases b:0<d
 ·have c:=co b
  specialize OY b
  specialize odd b
  specialize ev b
  have x:0<u->r=0:=fun h=>off h b
  clear co off out
  rcases(show n=0\/n=1 by omega) with rfl|rfl<;>
   rcases(show r=0\/r=1 by omega) with rfl|rfl<;>
   rcases j with g|⟨g,m,o,f,k⟩<;>omega
 ·have q:d=0:=by omega
  by_cases t:u=1
  ·have w:=out t q
   rcases j with g|⟨g,m,o,f,k⟩<;>omega
  rcases j with g|⟨g,m,o,f,k⟩<;>omega
lemma eKj(p:Site d h e n l u a r A B y s)
 (g:u3k B u e n a v)
 (f:cML n a e A B)(b:(A+B)%2=0)
:
 9*(d+2*u)+16*v<=8*A+4*e+2*s+2*l:=by
 obtain⟨f,pp⟩:=f
 have⟨hp,hq⟩:=p.cVf g
 have t:=p.cAh
 have w:=p.cBK g
 obtain⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,OY,out,odd,ev,op,sn,mk⟩:=p
 have D:2*a<=e+2+3*n:=by omega
 have c:(A+2<=B/\a+e=4*A)\/(A=B/\4*A<=a+e)\/(B+2<=A/\a+e=n+4*B):=by
  clear*-nd f pp b
  omega
 clear f pp co off out odd ev OY df eq hk rp op dis
 have C:0<=d+2*u:=by omega
 have j:(d+2*u)%2=0:=by omega
 clear d0 d2
 rcases c with ⟨c,q⟩|⟨c,q⟩|⟨c,q⟩<;>
  rcases g with m|⟨m,x,z,k,o⟩<;>
   omega
lemma mf6(p:Site d h e n l u a r A B y s)
 (t:u3k B u e n a v)
 (m:cML n a e A B)(c:(A+B)%2=0)
 (L:A=2->B≠0)(extra:v=1->2*a+2*u<=e):
 12*(d+2*u)+26*v<=10*A+8*e+2*l:=by
 obtain⟨m,pp⟩:=m
 have⟨hp,hq⟩:=p.cVf t
 have w:=p.cAh
 have J:=p.cBK t
 have I:=p.eKj t ⟨m,pp⟩ c
 obtain⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,OY,out,odd,ev,op,sn,mk⟩:=p
 have M:2*a<=e+2+3*n:=by omega
 have b:(A+2<=B/\a+e=4*A)\/(A=B/\4*A<=a+e)\/(B+2<=A/\a+e=n+4*B):=by
  clear*-nd m pp c
  omega
 clear m pp co off out odd ev OY df eq hk rp op dis
 have K:0<=d+2*u:=by omega
 have j:(d+2*u)%2=0:=by omega
 clear d0 d2
 rcases t with f|⟨f,E,G,k,C⟩
 ·clear extra
  by_cases D:e=0
  ·specialize hq D
   rcases b with ⟨b,q⟩|⟨b,q⟩|⟨b,q⟩<;>omega
  ·clear*-hp w An l0 f D e0
   omega
 ·specialize extra f
  clear*-b f E G k C extra An u0 hp w j l0 sn
  by_cases z:4<=e
  ·linarith only[hp,f,z,An,l0,sn]
  have g:e=3:=by omega
  have x:a=1:=by omega
  have o:A=1:=by
   clear*-b E k g x
   rcases b with ⟨b,q⟩|⟨b,q⟩|⟨b,q⟩<;>omega
  have H:d+2*u<=0:=by clear*-o w j;omega
  linarith only[H,f,g,o,l0,sn]
lemma gaN(p:Site d h e n l u a r A B y s):
 3*(d+2*u)+2*l+2*a-2<=4*A /\
 (d+2*u<=2*u\/7*(d+2*u)+2*l<=4*A+6+10*u\/5*(d+2*u)+e+3*n<=4*A+a+2*l+4+4*u):=by
 obtain⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,OY,out,odd,ev,op,sn,mk⟩:=p
 refine⟨by omega,?_⟩
 by_cases b:0<d
 ·have c:=co b
  specialize OY b
  have j:0<u->r=0:=fun h=>off h b
  by_cases f:a<2*(d-r)
  ·have g:=OY f
   right;right;omega
  ·right;left;omega
 ·left;omega
lemma iWe{w:ℤ}(p:Site d h e n l u a r A B y s)
 (f:u3k B u e n a v)(c:cML n a e A B)(t:0<=w)(q:A+B-1<=w):
 2*(d+2*u)+5*v<=e+s+l+3*w:=by
 have D:=p.cAh
 have M:=p.cBK f
 have K:=p.node
 have E:=p.d2
 have J:=p.low
 have e0:=p.e0
 have s0:=p.s0
 have C:=p.B0
 have L:=p.off
 have g:=p.ckf
 have H:=p.first w t q
 have b:=(p.cVf f).2
 clear p
 rcases f with k|⟨k,G,I,j,m⟩
 ·by_cases o:e=0
  ·specialize b o;omega
  omega
 ·obtain⟨c,pp⟩:=c
  have z:1<=A:=by by_contra! x;specialize c (by omega);omega
  omega
set_option maxHeartbeats 24000000 in
lemma i97{m:ℤ}(p:Site d h e n l u a r A B y s)
 (z:0<=m)(x:n=1->l=0->a=1->e=0->A=2->d<=4->1<=m)
 (D:u3k B u e n a v)
 (t:cML n a e A B)(b:(A+B)%2=0)
 (extra:v=1->2*a+2*u<=e)
 (ne:A≠B+2*(a+e)+2)(wa:B+2*(a+e)≠A+4)(S:B+2*(a+e)≠A+6)
 (n4:A≠B+2*(a+e)+4)(R:A≠B+2*(a+e)+12):
 20*(d+2*u)+33*v<=16*A+6*e+6*s+m+(h+l):=by
 have E:u=0\/a≠1\/d+2*u<=2:=by
  by_cases M:0<u/\0<d
  ·exact .inr (.inl (p.even M.2 (p.offR M.1 M.2)))
  have:=p.node;have:=p.ckf;have:=p.off;have:=p.low;omega
 obtain⟨t,pp⟩:=t
 have⟨hp,hq⟩:=p.cVf D
 have W:=p.cAh
 have hc:=p.cBK D
 have ha:=p.eKj D ⟨t,pp⟩ b
 obtain⟨hpl1,hpl2⟩:=p.gaN
 obtain⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,OY,out,odd,ev,op,sn,mk⟩:=p
 have ou:2*a<=e+2+3*n:=by omega
 have T:(A+2<=B/\a+e=4*A)\/(A=B/\4*A<=a+e)\/(B+2<=A/\a+e=n+4*B):=by
  clear*-nd t pp b
  omega
 have w:d+2*u=2->n=1->a=0->A=2->e<=1->2<=h:=by
  intro j n1 V A2 e1
  by_cases G:0<d
  ·have r0:r=0:=by have:=co G;have:=odd G;omega
   have:=OY G (by omega)
   omega
  have:=out (by omega) (by omega) V
  omega
 clear t pp co off out odd ev OY df eq rp
 have C:0<=d+2*u:=by omega
 have k:(d+2*u)%2=0:=by omega
 clear d0 d2
 have c:n=0\/1<=l\/a=0\/1<=s:=by
  rcases(show n=0\/n=1 by omega) with P|Q
  ·exact .inl P
  ·rcases(show l=0\/1<=l by omega) with N|O
   ·rcases(show a=0\/1<=a by omega) with H|I
    ·exact .inr (.inr (.inl H))
    ·exact .inr (.inr (.inr (mk Q N I)))
   ·exact .inr (.inl O)
 clear mk
 by_contra! f
 rcases D with g|⟨g,F,U,o,q⟩
 ·have L:1<=e\/5*(d+2*u)<=4*A+2*n:=by
   rcases(show e=0\/1<=e by omega) with J|K
   ·exact .inr (hq J)
   ·exact .inl K
  clear*-g f k hk e0 nd l0 u0 ap Bn op sn c T b ne R hp L w An C x z
  have i:e<=2:=by clear*-g hp sn hk z C f;omega
  grind -ring
 ·specialize extra g
  have hm:1<=l\/1<=s:=by clear*-c o q U;omega
  clear*-g F U o q extra f k hk hm b z n4 S E hpl2 sn l0 W u0 T dis hp C
  have i:e<=6:=by clear*-g hp sn hk z C f;omega
  grind -ring
set_option maxHeartbeats 22000000 in
lemma m1A{w z m:ℤ}(p:Site d h e n l u a r A B y s)
 (L:0<=m)(I:n=1->l=0->a=1->e=0->A=2->d<=4->1<=m)
 (M:u3k B u e n a v)
 (G:cML n a e A B)(b:(A+B)%2=0)
 (extra:v=1->2*a+2*u<=e)
 (wn:0<=w)(c:A+B-2<=w)(w4:(A-B)%4=0->A+B<=w)
 (zn:0<=z)(wb:A<=B+2*(a+e)->3*A<=z)(f:2*A+B+2*(a+e)-4<=z)
 (D:B+2*(a+e)=A+8->3*A+8<=z):
 6*(d+2*u)+18*v<=3*s+m+3*w+z+2*(h+l)+2*e:=by
 have O:u=0\/a≠1\/d+2*u<=2:=by
  by_cases K:0<u/\0<d
  ·exact .inr (.inl (p.even K.2 (p.offR K.1 K.2)))
  have:=p.node;have:=p.ckf;have:=p.off;have:=p.low;omega
 obtain⟨G,pp⟩:=G
 have⟨hp,hq⟩:=p.cVf M
 have J:=p.cAh
 have hc:=p.cBK M
 have ha:=p.eKj M ⟨G,pp⟩ b
 obtain⟨hpl1,hpl2⟩:=p.gaN
 obtain⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,OY,out,odd,ev,op,sn,mk⟩:=p
 have ou:2*a<=e+2+3*n:=by omega
 have N:(A+2<=B/\a+e=4*A)\/(A=B/\4*A<=a+e)\/(B+2<=A/\a+e=n+4*B):=by
  clear*-nd G pp b
  omega
 have H:d+2*u=2->n=1->a=0->A=2->e<=1->2<=h:=by
  intro j n1 a0 A2 e1
  by_cases R:0<d
  ·have r0:r=0:=by have:=co R;have:=odd R;omega
   have:=OY R (by omega)
   omega
  have:=out (by omega) (by omega) a0
  omega
 clear G pp co off out odd ev OY df eq rp
 have n0:0<=d+2*u:=by omega
 have o:(d+2*u)%2=0:=by omega
 clear d0 d2
 have q:n=0\/1<=l\/a=0\/1<=s:=by
  rcases(show n=0\/n=1 by omega) with i|F
  ·exact .inl i
  ·rcases(show l=0\/1<=l by omega) with U|V
   ·rcases(show a=0\/1<=a by omega) with S|T
    ·exact .inr (.inr (.inl S))
    ·exact .inr (.inr (.inr (mk F U T)))
   ·exact .inr (.inl V)
 clear mk
 by_contra! g
 have low:5*A+4*B+2*a+4*e<5*(d+2*u)+18*v+10:=by
  linarith only[g,hk,sn,L,c,f]
 have sm:A+4*B+2*a+4*e<14+16*v:=by linarith only[low,hp]
 rcases M with x|⟨x,he,hn,W,wa⟩
 ·have C:2<=d+2*u:=by clear*-n0 o x g sn L hk wn zn e0;omega
  have P:B=0:=by clear*-N ap e0 nd J C Bn sm x;omega
  have ax:a+e=n:=by clear*-N P J C;omega
  have Q:A=2\/A=4\/A=6\/A=8\/A=10\/A=12:=by
   clear*-sm C J ap e0 P x b;omega
  rcases Q with k|k|k|k|k|k
  ·have t:d+2*u=2:=by omega
   have E:n=1:=by
    by_contra hn
    have:=hq (by clear*-hn nd ap e0 ax;omega)
    omega
   have:=wb (by omega)
   have al:a=0:=by
    by_contra an
    have:=I E (by omega) (by omega) (by omega) k (by omega)
    omega
   have K:=H t E al k (by omega)
   omega
  all_goals clear*-k P ax e0 nd x g hp hk o L sn w4 f c hq ap
  all_goals omega
 ·specialize extra x
  clear*-he hn W wa extra x g hp hk sn L c f hpl2 N O u0 dis l0 n0 o w4 D sm b An J q
  have hB:B=1\/B=2\/B=3:=by omega
  rcases hB with hb|hb|hb<;>grind -ring
end Site
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
open Polynomial ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 3700000
set_option maxRecDepth 4800
namespace ayo
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority:=high) "X" => Polynomial.X
def cB7(t l s v g:ℤ):Prop:=
 s+2*v<=299639 /\
 962698*t+1283490*l+135650*s<=332517884818+1010960*v /\
 932403*t+1200595*l+47809*s<=301932633084+1104227*v /\
 945591*t+1241726*l+71386*s<=310848071840+1098262*v /\
 945881*t+1244463*l+71490*s+23969*g<=310955352844+1125444*v
lemma ey2{t l v D u T e s g:ℤ}
 (cap:a0k t l v D u T e)(a:cB7 t l s v g)(b:0<=s):
 t+e<2097152:=by
 obtain⟨h0,h1,h2,h3,h4⟩:=a
 obtain⟨_,_,_,_,_,_,_,_,_,_⟩:=cap
 linarith
lemma gate{t l v D u T e A s g:ℤ}
 (cap:a0k t l v D u T e)
 (top:2*T<=t+l)
 (c:4*A+3*T<=2*D+4*(l+u)+4*t)
 (a:cB7 t l s v g)(m:0<=s)
 (k:0<=g)(h:524288<=A)
 (d:D+2*u<=A)
 (j:5*(D+2*u)+12*v<=4*A+4*e+2*s+2*l):
 2*e+2*s+2*l+3*(t+e)<4*(D+2*u)+10*v /\
 10*A+8*e+2*l<12*(D+2*u)+26*v /\
 (∀b:ℤ,2*b+T<=2*t+2*l->16*A+6*e+6*s+g+b<20*(D+2*u)+33*v) /\
 (t+e<2097152 /\
  ∀w z b:ℤ,4*w+2097152<=4*A+t+e->4*z+2097152<=8*A+9*(t+e) ->
  2*b+T<=2*t+2*l ->
  3*s+g+3*w+z+2*b+2*e<6*(D+2*u)+18*v):=by
 obtain⟨h0,h1,h2,h3,h4⟩:=a
 obtain⟨_,_,_,_,_,_,_,_,_,_⟩:=cap
 refine⟨?_,?_,?_,?_⟩
 ·linarith
 ·linarith
 ·intro b f;linarith
 ·refine⟨by linarith,?_⟩
  intro w z b n o f
  linarith
end ayo
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end ProofsFourthMass73
section ProofsFourthDivided73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
open Polynomial ubl
open scoped BigOperators Classical
set_option maxHeartbeats 3700000
set_option maxRecDepth 4800
namespace ayo
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority:=high) "X" => Polynomial.X
omit [CharP F 2] in
lemma bM2(p q:F[X]):
 hasseDeriv 2 (p*q)=hasseDeriv 0 p*hasseDeriv 2 q+hasseDeriv 1 p*hasseDeriv 1 q+hasseDeriv 2 p*hasseDeriv 0 q:=by
 rw[hasseDeriv_mul,show Finset.antidiagonal 2={(0,2),(1,1),(2,0)} by decide]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton]
<;>ring
omit [CharP F 2] in
lemma k2r(p q:F[X]):
 hasseDeriv 3 (p*q)=hasseDeriv 0 p*hasseDeriv 3 q+hasseDeriv 1 p*hasseDeriv 2 q+hasseDeriv 2 p*hasseDeriv 1 q+hasseDeriv 3 p*hasseDeriv 0 q:=by
 rw[hasseDeriv_mul,show Finset.antidiagonal 3={(0,3),(1,2),(2,1),(3,0)} by decide]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton]
<;>ring
omit [CharP F 2] in
lemma dgh(p q:F[X]):
 hasseDeriv 4 (p*q)=hasseDeriv 0 p*hasseDeriv 4 q+hasseDeriv 1 p*hasseDeriv 3 q+hasseDeriv 2 p*hasseDeriv 2 q+hasseDeriv 3 p*hasseDeriv 1 q+hasseDeriv 4 p*hasseDeriv 0 q:=by
 rw[hasseDeriv_mul,show Finset.antidiagonal 4={(0,4),(1,3),(2,2),(3,1),(4,0)} by decide]
 simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton]
<;>ring
noncomputable def at3 (k A G:F[X]):F[X]:=
 A*Ny 4 A G+(hasseDeriv 2 A+k*A)*Ny 2 A G
lemma sq(p:F[X]):(p^2).derivative=0:=by
 rw[pow_two,derivative_mul,mul_comm (derivative p) p]
 exact CharTwo.add_self_eq_zero _
omit [CharP F 2] in
lemma bbd(x:F)(n:ℕ)(p:F[X]):
 hasseDeriv (n+1) ((X-C x)*p)=(X-C x)*hasseDeriv (n+1) p+hasseDeriv n p:=by
 rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>hasseDeriv a (X-C x)*hasseDeriv b p) (n+1)]
 rw[Finset.sum_range_succ',Finset.sum_range_succ']
 have z:(∑ j∈Finset.range n,hasseDeriv (j+1+1) (X-C x)*hasseDeriv (n+1-(j+1+1)) p)=0:=by
  apply Finset.sum_eq_zero
  intro i _
  rw[hasseDeriv_eq_zero_of_lt_natDegree _ _ (by rw[natDegree_X_sub_C];omega),zero_mul]
 rw[z,zero_add,hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one,derivative_X_sub_C,one_mul,Nat.add_sub_cancel,Nat.sub_zero,add_comm]
lemma h3{A G:F[X]}(a:(A*G).derivative=0):
 A*Ny 3 A G+A.derivative*Ny 2 A G=0:=by
 have h:hasseDeriv 3 (A*G)=0:=by
  have p:=DFunLike.congr_fun (hasseDeriv_comp (R:=F) 2 1) (A*G)
  change hasseDeriv 2 (hasseDeriv 1 (A*G))=3 • hasseDeriv 3 (A*G) at p
  rw[hasseDeriv_one,a,map_zero,show (3:ℕ)=2+1 by rfl,add_smul,one_smul,two_smul,CharTwo.add_self_eq_zero,zero_add] at p
  exact p.symm
 rw[k2r,hasseDeriv_zero,LinearMap.id_apply,LinearMap.id_apply,hasseDeriv_one] at h
 rw[derivative_mul] at a
 unfold Ny
 linear_combination A*h-hasseDeriv 2 A*a +
  (G*hasseDeriv 2 A*A.derivative)*CharTwo.two_eq_zero (R:=F[X])
lemma scale(x:F)(k A G:F[X])(a:(A*G).derivative=0):
 at3 k ((X-C x)*A) ((X-C x)*G)=(X-C x)^3*at3 k A G:=by
 have s:=h3 a
 have q (n:ℕ):Ny (n+1) ((X-C x)*A) ((X-C x)*G)=
   (X-C x)^2*Ny (n+1) A G+(X-C x)*Ny n A G:=by
  unfold Ny
  rw[bbd,bbd];ring
 have h:Ny 1 A G=0:=by
  rw[Ny,hasseDeriv_one,mul_comm G,<- derivative_mul,a]
 unfold at3
 rw[q 3,q 1,h,mul_zero,add_zero,bbd,hasseDeriv_one]
 linear_combination (X-C x)^2*s
end ayo
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
open Polynomial ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 3700000
set_option maxRecDepth 4800
namespace ayo
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority:=high) "X" => Polynomial.X
lemma eaQ{M A B P:F[X]}
 (a:∀n,M.coeff n≠0 -> ∃r:ℕ,n=2^r)
 (b:M.coeff 1≠0)
 (d:P=A^4+M*B^4)(l:B≠0):
 4*B.natDegree<=P.natDegree /\
 (∀j:ℕ,2*(Ny j A B).natDegree<=P.natDegree) /\
 (∀j:ℕ,4*(Ny j A B).natDegree<=4*B.natDegree+P.natDegree) /\
 ∃ c:F,hasseDeriv 2 P=C c*P.derivative:=by
 have f (u:F[X]):hasseDeriv 1 (u^4)=0:=
  unl 2 1 (by decide) u
 have k (u:F[X]):hasseDeriv 2 (u^4)=0:=
  unl 2 2 (by decide) u
 have g:P.derivative=C (M.coeff 1)*B^4:=by
  rw[d,map_add,derivative_mul,<- hasseDeriv_one,f,f,
   u7Q M a 1 (by decide),mul_zero,add_zero,zero_add]
 have m:=Polynomial.natDegree_derivative_le P
 rw[g,natDegree_mul (C_ne_zero.mpr b) (pow_ne_zero 4 l),natDegree_C,natDegree_pow,zero_add] at m
 refine⟨by omega,?_,?_,M.coeff 2/M.coeff 1,?_⟩
 ·intro j
  have e:A^4=M*B^4+P:=by
   rw[d,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  have h:=eiJ M A B P 0 j a e
  norm_num at h;omega
 ·intro j
  have e:A^4=M*B^4+P:=by
   rw[d,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  have h:=eiJ M A B P 0 j a e
  norm_num at h;omega
 ·have o:hasseDeriv 2 P=C (M.coeff 2)*B^4:=by
   rw[d,map_add,bM2,k,f,k,hasseDeriv_zero,LinearMap.id_apply,
    u7Q M a 2 (by decide),LinearMap.id_apply]
   ring
  rw[o,g,<- mul_assoc,<- map_mul,div_mul_cancel₀ _ b]
lemma lNE(c:F)(A B P:F[X])(a:hasseDeriv 2 P=C c*P.derivative):
 at3 (C c^2) A (B*P^2)=
 A*Ny 4 A B*P^2+hasseDeriv 2 A*Ny 2 A B*P^2 +
 A*Ny 2 A B*P.derivative^2+(C c^2)*A*Ny 2 A B*P^2:=by
 have b:hasseDeriv 2 (P^2)=P.derivative^2:=by
  simpa only[hasseDeriv_one] using uw0 1 P
 have d:hasseDeriv 4 (P^2)=C c^2*P.derivative^2:=by
  rw[show 4=2*2 by decide,uw0,a,mul_pow]
 unfold at3 Ny
 rw[dgh B (P^2),bM2 B (P^2),d,b,
  diF 1 P,diF 0 P,hasseDeriv_zero]
 simp only[LinearMap.id_apply]
 linear_combination (A^2*B*C c^2*P.derivative^2)*CharTwo.two_eq_zero (R:=F[X])
lemma luZ(c:F)(A B P:F[X])(a:hasseDeriv 2 P=C c*P.derivative)
 (ds:∀j:ℕ,4*(Ny j A B).natDegree<=4*B.natDegree+P.natDegree):
 4*(at3 (C c^2) A (B*P^2)).natDegree<=4*A.natDegree+4*B.natDegree+9*P.natDegree:=by
 rw[lNE c A B P a]
 have m (p q:F[X])(j:ℕ)(u:p.natDegree<=A.natDegree)(v:q.natDegree<=P.natDegree):
   4*(p*Ny j A B*q^2).natDegree<=4*A.natDegree+4*B.natDegree+9*P.natDegree:=by
  have h:=natDegree_mul_le (p:=p*Ny j A B) (q:=q^2)
  rw[natDegree_pow] at h
  have:=natDegree_mul_le (p:=p) (q:=Ny j A B)
  specialize ds j;omega
 have w (p q:F[X])(u:4*p.natDegree<=4*A.natDegree+4*B.natDegree+9*P.natDegree)
  (v:4*q.natDegree<=4*A.natDegree+4*B.natDegree+9*P.natDegree):
  4*(p+q).natDegree<=4*A.natDegree+4*B.natDegree+9*P.natDegree:=by
  have:=natDegree_add_le p q;omega
 refine w _ _ (w _ _ (w _ _ (m A P 4 le_rfl le_rfl)
  (m _ P 2 (natDegree_hasseDeriv_le _ _) le_rfl))
  (m A _ 2 le_rfl ((Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _)))) (m _ P 2 ?_ le_rfl)
 refine natDegree_mul_le.trans ?_
 rw[natDegree_pow,natDegree_C];omega
end ayo
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
open Polynomial ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 3700000
set_option maxRecDepth 4800
namespace ayo
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority:=high) "X" => Polynomial.X
omit [CharP F 2] in
lemma cex(x:F){A:F[X]}(n:ℕ)(h:(n:ℤ)<=mult x A):
 (X-C x)^n∣A:=by
 exact(pow_dvd_pow _ (show n<=A.rootMultiplicity x by unfold mult at h;omega)).trans
  (pow_rootMultiplicity_dvd _ _)
omit [CharP F 2] in
lemma bAJ(x:F){A:F[X]}(a:A≠0)(n:ℕ)(h:(X-C x)^n∣A):
 (n:ℤ)<=mult x A:=by
 obtain⟨u,rfl⟩:=h
 have b:=right_ne_zero_of_mul a
 rw[aS0 _ (pow_ne_zero n (X_sub_C_ne_zero _)) b]
 simp only[mult,rootMultiplicity_X_sub_C_pow];omega
omit [CharP F 2] in
lemma hdiv(x:F)(A:F[X])(n k:ℕ)(h:(n:ℤ)+k<=mult x A):
 (X-C x)^n∣hasseDeriv k A:=by
 obtain⟨p,hp⟩:=cex x (A:=A) (n+k) (by omega)
 rw[hp]
 simpa using u0x x p (n+k) k
lemma pair(x:F){A B:F[X]}(a:A≠0)(b:B≠0)(h:Ny 1 A B=0):
 (mult x A+mult x B)%2=0:=by
 have f:(A*B).derivative=0:=by
  rw[derivative_mul,mul_comm A.derivative];simpa only[Ny,hasseDeriv_one] using h
 have d:Ny 1 (A*B) 1=0:=by simp[Ny,hasseDeriv_one,f]
 have c:=u7w x (A*B) 1 (mul_ne_zero a b) (by simp) 0 (by simp) d
 rw[<-aS0 x a b];unfold mult;norm_num at c;omega
lemma iHX(x:F)(k A G:F[X])(r:ℕ)(a:(A*G).derivative=0):
 at3 k ((X-C x)^r*A) ((X-C x)^r*G)=(X-C x)^(3*r)*at3 k A G:=by
 induction r with
 | zero=>simp
 | succ r ih=>
  have b:(((X-C x)^r*A)*((X-C x)^r*G)).derivative=0:=by
   rw[show (X-C x)^r*A*((X-C x)^r*G)=((X-C x)^r)^2*(A*G) by ring,derivative_mul,sq,a]
   ring
  rw[pow_succ',mul_assoc,mul_assoc,scale x k _ _ b,ih,<- mul_assoc,<- pow_add]
  ring_nf
lemma shrink(x:F){A G:F[X]}(h:(A*G).derivative=0)(k:F[X]){r:ℕ}
 (b:(r:ℤ)<=mult x A)(dg:(r:ℤ)<=mult x G):
 ∃a g:F[X],A=(X-C x)^r*a/\G=(X-C x)^r*g /\
  at3 k A G=(X-C x)^(3*r)*at3 k a g:=by
 obtain⟨a,h1⟩:=cex x r b
 obtain⟨g,h2⟩:=cex x r dg
 refine⟨a,g,h1,h2,?_⟩
 rw[h1,h2]
 apply iHX
 rw[show A*G=((X-C x)^r)^2*(a*g) by rw[h1,h2];ring,derivative_mul,sq,zero_mul,zero_add] at h
 exact(mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 (pow_ne_zero r (X_sub_C_ne_zero x)))
private lemma nzj(x:F)(a g k:F[X]):
 at3 k ((X-C x)^8*a) g=(X-C x)^16*at3 k a g:=by
 have b:hasseDeriv 1 ((X-C x)^8)=0:=unl 3 1 (by decide) _
 have c:hasseDeriv 2 ((X-C x)^8)=0:=unl 3 2 (by decide) _
 have d:hasseDeriv 3 ((X-C x)^8)=0:=unl 3 3 (by decide) _
 have e:hasseDeriv 4 ((X-C x)^8)=0:=unl 3 4 (by decide) _
 unfold at3 Ny
 rw[dgh,bM2,b,c,d,e,hasseDeriv_zero,LinearMap.id_apply,LinearMap.id_apply]
 ring
private lemma nzi(x:F)(a g k:F[X]):
 at3 k ((X-C x)^4*a) g=(X-C x)^4*((X-C x)^4*at3 k a g+a^2*g):=by
 have c:hasseDeriv 1 ((X-C x)^4)=0:=unl 2 1 (by decide) _
 have d:hasseDeriv 2 ((X-C x)^4)=0:=unl 2 2 (by decide) _
 have e:hasseDeriv 3 ((X-C x)^4)=0:=unl 2 3 (by decide) _
 have f:hasseDeriv 4 ((X-C x)^4)=1:=by
  have b:=uyv 2 1 (X-C x)
  change hasseDeriv 4 ((X-C x)^4)=(hasseDeriv 1 (X-C x))^4 at b
  rw[b,hasseDeriv_one,derivative_X_sub_C,one_pow]
 unfold at3 Ny
 rw[dgh,bM2,c,d,e,f,hasseDeriv_zero,LinearMap.id_apply,LinearMap.id_apply]
 ring
lemma gae(x:F){A G:F[X]}(t:A≠0)(v:G≠0)(h:(A*G).derivative=0)
 (k:F[X])(f:mult x A=mult x G+4\/mult x A=mult x G+12):at3 k A G≠0:=by
 obtain⟨a,g,ha,hg,he⟩:=shrink x h k (r:=G.rootMultiplicity x)
  (by change mult x G<=_;omega) le_rfl
 have m:a≠0:=by intro z;simp[ha,z] at t
 have p:g≠0:=by intro z;apply v;rw[hg,z,mul_zero]
 have o:=pow_ne_zero (G.rootMultiplicity x) (X_sub_C_ne_zero x)
 have q:=congrArg (mult x) ha
 have s:=congrArg (mult x) hg
 rw[aS0 _ o m] at q
 rw[aS0 _ o p] at s
 have u:g.eval x≠0:=by
  intro z
  obtain⟨l,hl⟩:=dvd_iff_isRoot.mpr (show IsRoot g x from z)
  have w:=bAJ x p 1 (by rw[pow_one];exact⟨l,hl⟩)
  simp only[mult,rootMultiplicity_X_sub_C_pow] at s w;omega
 have e:a.rootMultiplicity x=4\/a.rootMultiplicity x=12:=by
  simp only[mult,rootMultiplicity_X_sub_C_pow] at q f;omega
 obtain⟨b,hb⟩:=pow_rootMultiplicity_dvd a x
 have n:b≠0:=by intro z;apply m;rw[hb,z,mul_zero]
 have y:b.eval x≠0:=by
  intro z
  have w:=bAJ x n 1 (by rw[pow_one];exact dvd_iff_isRoot.mpr z)
  have j:=congrArg (mult x) hb
  rw[aS0 _ (pow_ne_zero _ (X_sub_C_ne_zero _)) n] at j
  simp only[mult,rootMultiplicity_X_sub_C_pow] at j w;omega
 have c:at3 k ((X-C x)^4*b) g≠0:=by
  rw[nzi]
  apply mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
  intro zero
  have:=congrArg (eval x) zero
  simp[y,u] at this
 rw[he]
 apply mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
 rcases e with d|d
 ·rw[d] at hb
  rwa[hb]
 ·rw[d,show (12:ℕ)=8+4 by decide,pow_add,mul_assoc] at hb
  rw[hb,nzj]
  exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) c
lemma iWC(x:F){A G:F[X]}(s:A≠0)(t:G≠0)(h:(A*G).derivative=0)
 (k:F[X])(e:mult x A=mult x G+2):at3 k A G≠0:=by
 obtain⟨a,g,ha,hg,he⟩:=shrink x h k (r:=G.rootMultiplicity x)
  (by change mult x G<=_;omega) le_rfl
 have j:a≠0:=by intro z;simp[ha,z] at s
 have o:g≠0:=by intro z;apply t;rw[hg,z,mul_zero]
 have n:=pow_ne_zero (G.rootMultiplicity x) (X_sub_C_ne_zero x)
 have p:=congrArg (mult x) ha
 have q:=congrArg (mult x) hg
 rw[aS0 _ n j] at p
 rw[aS0 _ n o] at q
 have u:g.eval x≠0:=by
  intro z
  obtain⟨l,hl⟩:=dvd_iff_isRoot.mpr (show IsRoot g x from z)
  have w:=bAJ x o 1 (by rw[pow_one];exact⟨l,hl⟩)
  simp only[mult,rootMultiplicity_X_sub_C_pow] at q w;omega
 have c:a.rootMultiplicity x=2:=by
  simp only[mult,rootMultiplicity_X_sub_C_pow] at p e;omega
 obtain⟨b,hb⟩:=pow_rootMultiplicity_dvd a x
 rw[c] at hb
 have m:b≠0:=by intro z;simp[hb,z] at j
 have v:b.eval x≠0:=by
  intro z
  have w:=bAJ x m 1 (by rw[pow_one];exact dvd_iff_isRoot.mpr z)
  have f:=congrArg (mult x) hb
  rw[aS0 _ (pow_ne_zero 2 (X_sub_C_ne_zero x)) m] at f
  simp only[mult,rootMultiplicity_X_sub_C_pow] at f w;omega
 have z:a.eval x=0:=by simp[hb]
 have y:(hasseDeriv 2 a).eval x=b.eval x:=by
  rw[hb,bM2,show hasseDeriv 2 ((X-C x)^2)=(1:F[X]) by
   have u:=uw0 1 (X-C x);rw[mul_one,hasseDeriv_one,derivative_X_sub_C,one_pow] at u;exact u]
  simp[hasseDeriv_zero,hasseDeriv_one,sq]
 rw[he]
 apply mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
 intro d
 have:=congrArg (eval x) d
 simp[at3,Ny,z,y,v,u] at this
private lemma ntV(x:F)(a g k:F[X]):
 at3 k a ((X-C x)^8*g)=(X-C x)^8*at3 k a g:=by
 have b:hasseDeriv 1 ((X-C x)^8)=0:=unl 3 1 (by decide) _
 have c:hasseDeriv 2 ((X-C x)^8)=0:=unl 3 2 (by decide) _
 have d:hasseDeriv 3 ((X-C x)^8)=0:=unl 3 3 (by decide) _
 have e:hasseDeriv 4 ((X-C x)^8)=0:=unl 3 4 (by decide) _
 unfold at3 Ny
 rw[dgh,bM2,b,c,d,e,hasseDeriv_zero,LinearMap.id_apply,LinearMap.id_apply]
 ring
lemma isO(x:F){A G:F[X]}(f:G≠0)(h:(A*G).derivative=0)
 (k:F[X])(j:at3 k A G≠0)(c:mult x G=mult x A+8):
 3*mult x A+8<=mult x (at3 k A G):=by
 let n:=A.rootMultiplicity x
 obtain⟨a,g,ha,hg,he⟩:=shrink x h k (r:=n) le_rfl (by change mult x A<=_;omega)
 have l:g≠0:=by intro z;apply f;rw[hg,z,mul_zero]
 have e:=congrArg (mult x) hg
 rw[aS0 _ (pow_ne_zero n (X_sub_C_ne_zero _)) l] at e
 have v:8<=g.rootMultiplicity x:=by
  simp only[mult,rootMultiplicity_X_sub_C_pow] at e c
  unfold n at e;omega
 obtain⟨b,hb⟩:=cex x (A:=g) 8 (by unfold mult;omega)
 rw[hb,ntV,<-mul_assoc,<-pow_add] at he
 have d:=bAJ x j (3*n+8) ⟨_,he⟩
 simpa only[mult,n,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using d
lemma fOb(x:F){A G:F[X]}(o:A≠0)(y:G≠0)(h:(A*G).derivative=0)
 (k:F[X])(f:at3 k A G≠0):
 3*mult x A<=mult x (at3 k A G)\/mult x G<mult x A /\
 2*mult x A+mult x G-4<=mult x (at3 k A G):=by
 by_cases s:mult x A<=mult x G
 ·left
  obtain⟨a,g,_,_,he⟩:=shrink x h k (r:=A.rootMultiplicity x) le_rfl s
  have r:=bAJ x f (3*A.rootMultiplicity x) ⟨_,he⟩
  simpa only[Nat.cast_mul,Nat.cast_ofNat,mult] using r
 right;refine⟨by omega,?_⟩
 let n:=G.rootMultiplicity x
 obtain⟨a,g,ha,hg,he⟩:=shrink x h k (r:=n)
  (by change mult x G<=_;omega) le_rfl
 have u:a≠0:=by intro z;simp[ha,z] at o
 have e:=congrArg (mult x) ha
 rw[aS0 _ (pow_ne_zero n (X_sub_C_ne_zero _)) u] at e
 have j:at3 k a g≠0:=by intro q;apply f;rw[he,q,mul_zero]
 rw[he,aS0 _ (pow_ne_zero _ (X_sub_C_ne_zero _)) j]
 let r:=a.rootMultiplicity x
 let p:=X-C x
 have b:p^r∣a:=pow_rootMultiplicity_dvd _ _
 have c:p^(r-2)∣hasseDeriv 2 a:=by
  obtain⟨t,ht⟩:=b
  rw[ht];exact u0x x t r 2
 have d:p^(r-4)∣hasseDeriv 4 a:=by
  obtain⟨t,ht⟩:=b
  rw[ht];exact u0x x t r 4
 have m:p^(r-2)∣a:=(pow_dvd_pow _ (by omega:r-2<=r)).trans b
 have v:p^(r-4)∣a:=(pow_dvd_pow _ (by omega:r-4<=r)).trans b
 have w:p^(2*r-4)∣at3 k a g:=by
  unfold at3 Ny
  apply dvd_add
  ·refine(pow_dvd_pow _ (show 2*r-4<=r+(r-4) by omega)).trans ?_
   rw[pow_add];exact mul_dvd_mul b (dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_left v _))
  ·refine(pow_dvd_pow _ (show 2*r-4<=r-2+(r-2) by omega)).trans ?_
   rw[pow_add];exact mul_dvd_mul (dvd_add c (dvd_mul_of_dvd_right m _))
    (dvd_add (dvd_mul_of_dvd_right c _) (dvd_mul_of_dvd_left m _))
 have l:=bAJ x j (2*r-4) w
 simp only[mult,rootMultiplicity_X_sub_C_pow,Nat.cast_mul,Nat.cast_ofNat] at e l ⊢
 unfold n at e ⊢;unfold r at l;omega
lemma iNi(x:F){A G:F[X]}(o:A≠0)(f:G≠0)(h:(A*G).derivative=0)
 (k:F[X])(j:at3 k A G≠0):
 2*mult x A+mult x G-4<=mult x (at3 k A G):=by
 by_cases D:mult x A<=mult x G
 case neg =>
  rcases fOb x o f h k j with B | ⟨_,u⟩
  ·omega
  ·exact u
 let n:=A.rootMultiplicity x
 obtain⟨a,g,ha,hg,he⟩:=shrink x h k (r:=n) le_rfl (by change mult x A<=_;omega)
 have w:g≠0:=by intro z;apply f;rw[hg,z,mul_zero]
 have e:=congrArg (mult x) hg
 rw[aS0 _ (pow_ne_zero n (X_sub_C_ne_zero _)) w] at e
 have l:at3 k a g≠0:=by intro v;apply j;rw[he,v,mul_zero]
 rw[he,aS0 _ (pow_ne_zero _ (X_sub_C_ne_zero _)) l]
 let r:=g.rootMultiplicity x
 let p:=X-C x
 have b:p^r∣g:=pow_rootMultiplicity_dvd _ _
 have c:p^(r-2)∣hasseDeriv 2 g:=by
  obtain⟨t,ht⟩:=b;rw[ht];exact u0x x t r 2
 have d:p^(r-4)∣hasseDeriv 4 g:=by
  obtain⟨t,ht⟩:=b;rw[ht];exact u0x x t r 4
 have q:p^(r-2)∣g:=(pow_dvd_pow _ (by omega:r-2<=r)).trans b
 have s:p^(r-4)∣g:=(pow_dvd_pow _ (by omega:r-4<=r)).trans b
 have y:p^(r-4)∣at3 k a g:=by
  unfold at3 Ny
  apply dvd_add
  ·exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left s _) (dvd_mul_of_dvd_right d _)) _
  ·exact(pow_dvd_pow _ (by omega:r-4<=r-2)).trans
    (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left q _) (dvd_mul_of_dvd_right c _)) _)
 have m:=bAJ x l (r-4) y
 simp only[mult,rootMultiplicity_X_sub_C_pow,Nat.cast_mul,Nat.cast_ofNat] at e m ⊢
 unfold n at e ⊢;unfold r at m;omega
private lemma nTY(x:F)(a b k:F[X]):
 at3 k a ((X-C x)^4*b)=(X-C x)^4*at3 k a b+a^2*b:=by
 have e:hasseDeriv 1 ((X-C x)^4)=0:=unl 2 1 (by decide) _
 have f:hasseDeriv 2 ((X-C x)^4)=0:=unl 2 2 (by decide) _
 have c:hasseDeriv 3 ((X-C x)^4)=0:=unl 2 3 (by decide) _
 have g:hasseDeriv 4 ((X-C x)^4)=1:=by
  have d:=uyv 2 1 (X-C x)
  change hasseDeriv 4 ((X-C x)^4)=(hasseDeriv 1 (X-C x))^4 at d
  rw[d,hasseDeriv_one,derivative_X_sub_C,one_pow]
 unfold at3 Ny
 rw[dgh,bM2,e,f,c,g,hasseDeriv_zero,LinearMap.id_apply,LinearMap.id_apply]
 ring
lemma hzk(x:F){A G:F[X]}(o:A≠0)(p:G≠0)(h:(A*G).derivative=0)
 (k:F[X])(q:mult x G=mult x A+4\/mult x G=mult x A+6):at3 k A G≠0:=by
 obtain⟨a,g,ha,hg,he⟩:=shrink x h k (r:=A.rootMultiplicity x)
  le_rfl (by change mult x A<=_;omega)
 have c:a≠0:=by intro z;apply o;rw[ha,z,mul_zero]
 have m:g≠0:=by intro z;apply p;rw[hg,z,mul_zero]
 have l:=pow_ne_zero (A.rootMultiplicity x) (X_sub_C_ne_zero x)
 have t:=congrArg (mult x) ha
 have v:=congrArg (mult x) hg
 rw[aS0 _ l c] at t
 rw[aS0 _ l m] at v
 have j:mult x ((X-C x)^A.rootMultiplicity x)=mult x A:=by
  simp only[mult,rootMultiplicity_X_sub_C_pow]
 have n:mult x a=0:=by omega
 have w:4<=mult x g/\mult x g<=6:=by omega
 obtain⟨b,hb⟩:=cex x (A:=g) 4 (by omega)
 have f:b≠0:=by intro z;apply m;rw[hb,z,mul_zero]
 have u:=congrArg (mult x) hb
 rw[aS0 _ (pow_ne_zero 4 (X_sub_C_ne_zero x)) f] at u
 have y:mult x ((X-C x)^4)=4:=by simp only[mult,rootMultiplicity_X_sub_C_pow,Nat.cast_ofNat]
 rw[he,hb,nTY]
 apply mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero x))
 intro d
 have e:(X-C x)^4∣a^2*b:=by
  exact⟨-at3 k a b,by rw[mul_neg];exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans d)⟩
 have s:=bAJ x (mul_ne_zero (pow_ne_zero 2 c) f) 4 e
 rw[aS0 _ (pow_ne_zero 2 c) f,bO0 _ c,n,mul_zero,zero_add] at s
 omega
end ayo
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
open Polynomial ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 3700000
set_option maxRecDepth 4800
namespace ayo
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority:=high) "X" => Polynomial.X
lemma iF0{A B:F[X]}(P:F[X])(h:Ny 1 A B=0):
 (A*(B*P^2)).derivative=0:=by
 rw[<-mul_assoc,derivative_mul,sq,derivative_mul,mul_comm A.derivative]
 rw[Ny,hasseDeriv_one] at h
 rw[h];ring
lemma f4m(x:F)(A B:F[X])(n:ℕ)(e:Ny n A B≠0):
 mult x A+mult x B-(n:ℤ)<=mult x (Ny n A B):=by
 let a:=A.rootMultiplicity x
 let b:=B.rootMultiplicity x
 let p:=X-C x
 have c (RR TT:F[X]):
  p^(TT.rootMultiplicity x+(RR.rootMultiplicity x-n))∣TT*hasseDeriv n RR:=by
  rw[pow_add]
  refine mul_dvd_mul (pow_rootMultiplicity_dvd _ _) ?_
  obtain⟨u,h⟩:=pow_rootMultiplicity_dvd RR x
  have d:=congrArg (hasseDeriv n) h
  rw[d]
  exact u0x x u (RR.rootMultiplicity x) n
 have k:p^(a+b-n)∣Ny n A B:=by
  unfold Ny
  apply dvd_add
  ·exact(pow_dvd_pow _ (by unfold a b;omega)).trans (c A B)
  ·exact(pow_dvd_pow _ (by unfold a b;omega)).trans (c B A)
 have:=bAJ x e (a+b-n) k
 unfold a b at this;unfold mult at *;omega
private lemma nTl(p a b:F[X])(f:p≠0)(c:Ny 1 (p*a) (p*b)=0):
 Ny 2 (p*a) (p*b)=p^2*Ny 2 a b:=by
 have d:((p*a)*(p*b)).derivative=0:=by
  rw[derivative_mul,mul_comm (derivative (p*a))]
  simpa only[Ny,hasseDeriv_one] using c
 rw[show p*a*(p*b)=p^2*(a*b) by ring,derivative_mul,sq,zero_mul,zero_add] at d
 have e:=(mul_eq_zero.mp d).resolve_left (pow_ne_zero 2 f)
 rw[derivative_mul] at e
 unfold Ny
 rw[bM2,bM2,hasseDeriv_zero,LinearMap.id_apply,LinearMap.id_apply,LinearMap.id_apply,hasseDeriv_one]
 linear_combination (p*p.derivative)*e+(p*a*b*hasseDeriv 2 p)*CharTwo.two_eq_zero (R:=F[X])
private lemma m6X(x:F){A B:F[X]}(c:Ny 1 A B=0)(f:Ny 2 A B≠0)
 (k:mult x A<=mult x B)(l:(mult x A-mult x B)%4=0):
 mult x A+mult x B<=mult x (Ny 2 A B):=by
 let n:=A.rootMultiplicity x
 let r:=(B.rootMultiplicity x-n)/4
 have h:mult x B=(n:ℤ)+4*r:=by unfold mult at *;unfold r n;omega
 obtain⟨a,ha⟩:=cex x (A:=A) n le_rfl
 obtain⟨b,hb⟩:=cex x (A:=B) (n+r*4) (by omega)
 rw[pow_add,pow_mul,mul_assoc] at hb
 have e:(X-C x)^(2*n+r*4)∣Ny 2 A B:=by
  rw[ha,hb] at c ⊢
  rw[nTl _ _ _ (pow_ne_zero _ (X_sub_C_ne_zero x)) c,pow_add,
   show 2*n=n*2 by omega,pow_mul,pow_mul]
  apply mul_dvd_mul (dvd_refl _)
  let u:=(X-C x)^r
  have g:hasseDeriv 1 (u^4)=0:=unl 2 1 (by decide) u
  have j:hasseDeriv 2 (u^4)=0:=unl 2 2 (by decide) u
  change u^4∣Ny 2 a (u^4*b)
  unfold Ny
  rw[bM2,g,j,zero_mul,zero_mul,add_zero,add_zero,hasseDeriv_zero,LinearMap.id_apply]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
 have d:=bAJ x f (2*n+r*4) e
 change (n:ℤ)+mult x B<=_
 omega
lemma jeg(x:F){A B:F[X]}(_an:A≠0)(_bn:B≠0)
 (a:Ny 1 A B=0)(b:Ny 2 A B≠0)
 (e:(mult x A-mult x B)%4=0):
 mult x A+mult x B<=mult x (Ny 2 A B):=by
 obtain c|c:=le_total (mult x A) (mult x B)
 ·exact m6X x a b c e
 have d (n:ℕ):Ny n A B=Ny n B A:=by unfold Ny;rw[add_comm]
 rw[d] at a b ⊢
 rw[add_comm]
 exact m6X x a b c (by omega)
lemma jeh(x:F){A B:F[X]}(a:A≠0)(b:B≠0)
 (h:Ny 2 A B=0)(e:mult x A=2)(f:mult x B=0):False:=by
 have c:B.eval x≠0:=by
  intro d
  exact b (rootMultiplicity_eq_zero_iff.mp (show B.rootMultiplicity x=0 by unfold mult at f;omega) d)
 have u:A.rootMultiplicity x=2:=by unfold mult at e;omega
 have j:=u7w x A B a c 1 (by rw[u];decide) h
 rw[u] at j;contradiction
end ayo
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
open Polynomial ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 3700000
set_option maxRecDepth 4800
namespace ayo
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] jF
omit [CharP F 2] in
lemma iW9(i:BinaryIRSProfile.Field →+* F)(R:BinaryIRSProfile.Field[X])
 (h:aSD R/\R.coeff 1≠0):
 (∀n,(R.map i).coeff n≠0 -> ∃r:ℕ,n=2^r)/\(R.map i).coeff 1≠0:=by
 constructor
 ·intro n a
  exact h.1 n (by intro z;apply a;rw[coeff_map,z,map_zero])
 ·rw[coeff_map];exact(map_ne_zero_iff i i.injective).mpr h.2
