import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.ue5
section ProofsCompanionQa71
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem ab {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}
 (av:0<=i)
 (I:0<= -i+e)
 (f:0<=H)
 (d6:0<=a)
 (h2:0<=a-z)
 (c6:0<=z)
 (h0:0<=m)
 (f0:x6B o g m)
 (r:0<=k+2*i-m)
 (d3:0<= -2*d+o)
 (a0:0<=1+2*d-o)
 (h:x9r a d o i)
 (M:0<=g)
 (q:0<=yy)
 (u:0<= -l+2*s-o)
 (F:0<=k+3*i+T)
 (a9:bZm l i m)
 (K:bZG s yy R T g)
 (b6:bZq k a R H xr)
 (a4:bZj k a R H xr)
 (b9:bZl l a o R g yr)
 (j:bZh l a o R g yr)
 (D:0<=a-o-yy+R-g+zz)
 (b1:bZ9 xr yr)
 (a7:x8R xr yr)
 (f8:x7Q xr yr)
 (e1:J7n l o T g yy R)
 (x:0<=1+w)
 (d1:xfl k s a d o z i b)
 (h1:0<=rA)
 (c2:0<=1-rA)
 (a2:0<=1-rC)
 (E:xvy w yr rC zz rA)
 (P:J4m yy g rA)
 (A:x8v d)
 (B:xc1 k)
 (aw:bZH d)
 (ao:0<=4*k-3*l-a+13*i-2*R+4*H+2*w)
 (al:0<=2*k+d+z+7*i-2*b+2*T)
 (ubW:xvs o d)
 (aA:0<=1-i)
 (ubn:0<=1-b)
 (ubd:bZs b i)
 (ubg:xcX rA)
 (am:J8f b a k i m)
 (plusintA:xcX a)
 (ak:0<=(0)-((R-T)-3*(g-yy-rA))\/0<=((R-T)-3*(g-yy-rA))-(2))
 (aq:0<=(2)-((R-T)-3*(g-yy-rA))\/0<=((R-T)-3*(g-yy-rA))-(4))
 (ap:0<=(4)-((R-T)-3*(g-yy-rA))\/0<=((R-T)-3*(g-yy-rA))-(6))
 (plusqrr:0<=g+a+R+d-o\/0<=4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:x7Q g yy)
 (aj:0<=v-g+yy+rA):
 0<=8*k-4*l-3*s+5*d-1*o+45*i-18*b+4*yy-3*R+9*H+1*T+2*v+3*w:=by
 by_contra! bad62;obtain f8|f8:=f8;rcases P with P|P;rcases E with E|E;obtain ubd|ubd:=ubd;rcases A with A|A;linarith only[A,E,P,a0,a2,a9,b6,bad62,c2,d1,d6,f,f0,f8,h,h2,j,ao,ubd,aj,q,al];obtain ubW|ubW:=ubW;obtain ak|ak:=ak;linarith only[P,b6,bad62,d1,d6,f,f8,h,h2,ao,ubW,ubd,ak,aj,q,al,av,x];obtain a7|a7:=a7;linarith only[E,F,P,a2,a7,b6,bad62,c2,c6,d1,d6,f,j,ao,ubW,ubd,ak,aj,q,av,x];linarith only[E,F,P,a2,a7,b6,bad62,c2,c6,d1,d6,f,f8,j,ao,ubW,ubd,ak,aj,q,av];obtain ak|ak:=ak;rcases plusintA with plusintA|plusintA;rcases K with K|K|K;obtain b1|b1:=b1;linarith only[A,E,K,M,a2,a4,b1,b9,bad62,c6,d1,h1,ubW,ubd,plusintA,ak,aj,q,u,av,x];linarith only[A,K,P,a4,b1,bad62,d6,f,h0,h2,ubW,ubd,aj,q,r,al,u,av,x];linarith only[A,K,P,b6,bad62,f,f8,h0,h2,ubW,ubd,plusintA,aj,q,r,al,u,av,x];linarith only[A,K,M,b6,bad62,f,f8,h1,h2,ubW,ubd,plusintA,ak,aj,q,al,u,av,x];linarith only[A,F,P,a0,b6,bad62,d1,f,f8,ao,ubd,plusintA,ak,aj,q,al,av,x];rcases B with B|B;linarith only[B,E,F,P,a0,a2,bad62,c2,d1,d6,f,h2,j,ubd,ak,aj,q,al,u,av]
 obtain ubg|ubg:=ubg;linarith only[A,B,E,a0,a2,b6,bad62,d1,d6,f,f8,h2,j,ubd,ubg,ak,aj,q,al,u,av];rcases K with K|K|K;linarith only[A,B,E,K,P,a2,bad62,c2,d6,f,h2,j,ubW,ubd,aj,q,al,u,av,x];linarith only[A,E,F,K,P,a2,b6,bad62,c2,f,f8,j,ubW,ubd,ak,aj,q,u,av,x];linarith only[A,E,F,K,P,a0,a2,b6,bad62,d1,f,f8,h2,j,ubd,ubg,aj,q,al,u,av];rcases K with K|K|K;linarith only[E,K,P,a0,a2,bad62,c2,d6,f,h,h0,h2,j,ao,ubn,ubd,aj,q,r,al,x];obtain am|am|am|am:=am;linarith only[ubn,am];linarith only[K,P,a0,b6,bad62,d1,d6,f,f8,h,h2,ao,ubd,am,aj,q,al,x];linarith only[K,P,a0,b6,bad62,d1,f,f8,h,h2,ao,ubn,ubd,am,aj,q,al,x];linarith only[K,P,a0,a9,bad62,d6,f,h,h0,h2,ubn,ubd,am,aj,q,al,x];linarith only[E,K,M,P,a0,a2,a9,b6,bad62,d1,f,f0,f8,h2,j,ao,ubn,ubd,aj,q,al,u];obtain ubd|ubd:=ubd;rcases A with A|A;linarith only[A,D,E,P,a0,a9,bad62,c2,d1,d6,f,f0,h,h2,j,ao,ubd,aj,q,al];obtain ubW|ubW:=ubW;obtain a7|a7:=a7;linarith only[A,D,E,P,a7,b6,bad62,c2,d1,d6,f,h2,j,ao,ubW,ubd,aj,q,al,av]
 linarith only[A,D,E,P,a7,b6,bad62,c2,d1,d6,f,f8,h2,j,ao,ubW,ubd,aj,q,al,av];rcases B with B|B;rcases plusintA with plusintA|plusintA;linarith only[A,D,E,P,bad62,c2,d1,f,h0,h2,j,ubW,ubd,plusintA,aj,q,r,al,u,av];linarith only[A,B,D,E,F,P,a0,bad62,c2,d1,f,j,ao,ubd,plusintA,aj,q,al,av];linarith only[A,B,D,E,F,P,bad62,c2,d1,f,j,ao,ubW,ubd,aj,q,al,u,av];rcases A with A|A;obtain am|am|am|am:=am;linarith only[ubn,am];linarith only[D,E,P,a0,a9,bad62,c2,d1,d6,f,f0,h,h2,j,ao,ubd,am,aj,q,al];linarith only[A,a0,h,aA,am];linarith only[D,E,P,a0,a9,bad62,c2,d1,d6,f,h,h0,h2,j,ubn,ubd,am,aj,q,al];linarith only[A,D,E,P,a0,bad62,c2,d1,f,h0,h2,j,ao,ubn,ubd,aj,q,r,al,u];rcases plusred with plusred|plusred;rcases A with A|A;linarith only[A,a0,f0,h0,plusred];rcases E with E|E;obtain ubd|ubd:=ubd;obtain e1|e1:=e1;rcases B with B|B;obtain ubW|ubW:=ubW;linarith only[B,M,P,bad62,c2,c6,d1,d6,e1,f,f0,h0,ao,ubW,ubd,aj,av];obtain ap|ap:=ap;linarith only[A,M,P,a0,bad62,c2,c6,d1,d6,f,h0,ao,ubd,ap,aj,r,u,av,x]
 rcases K with K|K|K;obtain b1|b1:=b1;linarith only[A,B,E,K,M,P,a2,a4,b1,b9,bad62,c2,d1,ubW,ubd,aj,al,u,av,x];linarith only[A,K,M,a4,b1,bad62,c2,d6,f,h0,h2,ubW,ubd,ap,aj,r,al,u,av,x];linarith only[A,F,K,M,b6,bad62,c2,f,f8,h0,ao,ubW,ubd,ap,aj,r,u,av,x];obtain b1|b1:=b1;linarith only[A,B,E,F,K,M,P,a2,a4,b1,b9,bad62,c2,d1,ubW,ubd,aj,al,u,av,x];linarith only[A,B,F,K,M,a4,b1,bad62,c2,f,h2,ubW,ubd,ap,aj,al,u,av,x];linarith only[A,B,E,P,a0,a2,b6,bad62,c2,c6,d1,d6,e1,f,f8,j,ubd,aj,u,av];linarith only[A,M,P,a0,bad62,c2,c6,d1,d6,e1,f,h0,ao,ubd,aj,r,u,av,x];linarith only[A,E,M,P,a2,b6,bad62,c2,d1,d6,f,f8,h2,j,ao,ubn,ubd,aj,al,u,x];obtain ubd|ubd:=ubd;linarith only[A,D,E,F,M,P,bad62,c2,d1,f,h0,h2,j,ao,ubd,aj,r,al,u,av];linarith only[A,D,E,F,M,P,bad62,c2,d1,f,h0,h2,j,ao,ubn,ubd,aj,r,al,u];linarith only[M,P,c2,plusred];rcases P with P|P;obtain ubd|ubd:=ubd;obtain b1|b1:=b1;obtain e1|e1:=e1;obtain ubW|ubW:=ubW;obtain ak|ak:=ak;linarith only[b9,bad62,c6,d1,d6,e1,f,f8,h,ao,ubW,ubd,ak,aj,q,al,av,x]
 rcases K with K|K|K;linarith only[K,P,a4,b1,b9,bad62,d1,d6,e1,f,h,h2,ao,ubW,ubd,aj,q,al,av];linarith only[K,P,c2,e1,ak,u];obtain ubg|ubg:=ubg;rcases E with E|E;linarith only[E,a2,a9,bad62,c6,d1,d6,e1,f,f0,j,ao,ubW,ubd,ubg,aj,q,u,av,x];linarith only[D,E,M,a9,bad62,c6,d1,d6,e1,f,f0,j,ao,ubW,ubd,ubg,aj,q,al,av];obtain aq|aq:=aq;linarith only[K,b9,bad62,d6,f,f8,h,h2,ao,ubW,ubd,ubg,aq,aj,q,al,av];obtain aw|aw:=aw;rcases plusred with plusred|plusred;linarith only[P,ubg,plusred,q];obtain a7|a7:=a7;linarith only[K,P,aw,a7,b6,bad62,d6,e1,f,h2,j,ao,ubW,ubd,ubg,aj,q,al,av];linarith only[K,aw,a7,a9,bad62,c2,c6,d1,d6,e1,f,f0,j,ao,ubW,ubd,aq,plusred,aj];obtain ap|ap:=ap;linarith only[F,K,aw,b9,bad62,d3,f,f8,ao,ubd,ubg,ap,aj,q,u,av,x];rcases plusred with plusred|plusred;linarith only[P,ubg,plusred,q];rcases E with E|E;rcases plusqrr with plusqrr|plusqrr;linarith only[E,F,aw,a2,bad62,c2,c6,d1,d3,e1,f,j,ubd,ap,plusqrr,plusred,aj,u,av];linarith only[E,I,a2,a9,bad62,c2,c6,d1,d6,e1,f,j,ubW,ubd,ap,plusqrr,plusred,aj,u,av,x]
 linarith only[D,E,F,K,P,aw,a9,bad62,d3,f,j,ubd,ubg,aj,q,r,u,av];rcases A with A|A;rcases E with E|E;linarith only[A,E,a0,a2,a9,bad62,c2,c6,d1,d6,e1,f,f0,h,j,ao,ubd,aj,q,x];linarith only[A,D,E,P,a0,a9,bad62,c2,d1,d6,f,f0,h,h2,j,ao,ubd,aj,q,al];rcases B with B|B;linarith only[A,B,M,P,a0,a4,b1,b9,bad62,d1,d6,h2,ao,ubd,aj,q,al,u,av];rcases K with K|K|K;linarith only[A,B,K,P,a0,a4,b1,b9,bad62,d6,e1,f,ao,ubd,aj,q,u,av];linarith only[A,B,K,P,a0,a9,b9,bad62,d1,e1,f,f0,f8,ao,ubd,aj,q,al,u,av];rcases E with E|E;obtain ak|ak:=ak;linarith only[A,F,K,b9,bad62,f,f8,h1,ao,ubW,ubd,ak,aj,q,u,av,x];rcases plusred with plusred|plusred;rcases plusqrr with plusqrr|plusqrr;linarith only[A,B,E,P,a2,bad62,c6,d1,e1,f,j,ubW,ubd,ak,plusqrr,plusred,aj,q,u,av];linarith only[B,E,I,P,a2,a9,bad62,c6,d1,d6,e1,f,j,ubW,ubd,plusqrr,plusred,aj,q,u,av];obtain ubg|ubg:=ubg;rcases plusqrr with plusqrr|plusqrr;linarith only[A,E,a2,bad62,c6,d1,d6,e1,f,j,ubW,ubd,ubg,ak,plusqrr,plusred,aj,u,av];linarith only[E,I,a0,a2,a9,bad62,c6,d1,d6,e1,f,j,ubd,ubg,ak,plusqrr,plusred,aj,u,av,x]
 obtain aq|aq:=aq;linarith only[A,F,K,b9,bad62,f,f8,ao,ubW,ubd,ubg,aq,aj,q,u,av,x];rcases plusqrr with plusqrr|plusqrr;obtain a7|a7:=a7;linarith only[E,F,K,P,a0,a2,a7,b6,bad62,c2,d6,f,j,ubd,aq,plusqrr,aj,q,u,av];linarith only[E,F,K,a2,a7,bad62,c2,e1,f,j,ao,ubW,ubd,aq,plusqrr,plusred,aj,av];obtain a7|a7:=a7;linarith only[E,F,K,P,a0,a2,a7,b6,bad62,d6,f,j,ubd,aq,aj,q,u,av,x];obtain aw|aw:=aw;linarith only[I,K,aw,a0,a7,a9,bad62,c2,c6,d1,d6,e1,f,j,ao,ubd,aq,plusqrr,plusred,aj];obtain ap|ap:=ap;linarith only[E,F,I,K,aw,a2,a9,bad62,f,j,ubW,ubd,ubg,ap,plusqrr,aj,q,u,av,x];linarith only[E,F,I,K,a0,a2,a7,a9,bad62,c2,d6,f,j,ubd,ap,plusqrr,plusred,aj,u,av];linarith only[A,D,E,F,K,P,a9,bad62,d1,f,j,ao,ubW,ubd,aj,q,r,al,u,av];rcases A with A|A;linarith only[A,P,a0,b9,bad62,c2,c6,d1,d6,e1,f,f8,h,ao,ubd,aj,q,al,x];rcases K with K|K|K;linarith only[A,K,M,P,a4,b1,b9,bad62,c6,d1,d6,e1,f,f8,ao,ubd,aj,q,u,av];linarith only[A,F,K,M,P,a4,b1,b9,bad62,d1,e1,f,f8,ao,ubd,aj,q,al,u,av];linarith only[A,F,K,M,P,a4,b1,b9,bad62,d1,e1,f,f8,ao,ubd,aj,q,al,u,av]
 obtain ubW|ubW:=ubW;obtain ak|ak:=ak;linarith only[b9,bad62,c6,d1,d6,f,f8,h,h1,ao,ubW,ubd,ak,aj,q,al,av,x];rcases B with B|B;linarith only[B,P,a4,b1,bad62,d1,d6,h,h2,ao,ubW,ubd,ak,aj,q,al,u,x];obtain e1|e1:=e1;obtain ubg|ubg:=ubg;rcases E with E|E;linarith only[E,a2,a9,bad62,c6,d1,d6,e1,f,f0,j,ao,ubW,ubd,ubg,aj,q,u,av,x];linarith only[D,E,F,P,a4,a9,b1,bad62,c6,d1,e1,f,f0,j,ubW,ubd,ubg,ak,aj,q,u,av];rcases K with K|K|K;linarith only[B,K,P,a4,b1,bad62,c2,d6,e1,f,h,ubW,ubd,ak,aj,u,av,x];linarith only[K,P,c2,e1,ak,u];obtain aq|aq:=aq;linarith only[K,b9,bad62,d6,f,f8,h,h2,ao,ubW,ubd,ubg,aq,aj,q,al,av];obtain a7|a7:=a7;linarith only[F,K,P,a7,b1,b6,bad62,d6,f,j,ubW,ubd,aq,aj,q,u,av,x];rcases plusred with plusred|plusred;linarith only[P,ubg,plusred,q];rcases plusqrr with plusqrr|plusqrr;linarith only[F,K,a7,bad62,c2,d3,e1,f,j,ao,ubd,aq,plusqrr,plusred,aj,av,x];obtain aw|aw:=aw;linarith only[K,aw,a7,a9,bad62,c2,c6,d1,d6,e1,f,f0,j,ao,ubW,ubd,aq,plusred,aj]
 obtain ap|ap:=ap;linarith only[F,K,aw,b9,bad62,d3,f,f8,ao,ubd,ubg,ap,aj,q,u,av,x];linarith only[I,a7,a9,bad62,c2,c6,d1,d6,e1,f,j,ubW,ubd,ap,plusqrr,plusred,aj,u,av,x];linarith only[P,c2,e1,ak];rcases B with B|B;rcases A with A|A;linarith only[A,B,P,a0,a4,b1,bad62,d1,d6,f,h,h2,ao,ubd,aj,q,al,x];linarith only[A,B,M,P,a4,b1,b9,bad62,d1,f8,ao,ubW,ubd,aj,q,al,u,av,x];rcases K with K|K|K;linarith only[B,K,P,a0,a4,b1,bad62,d6,f,h,h2,ubd,aj,q,al,u,av,x];linarith only[B,F,K,P,a0,a9,b9,bad62,f,f0,f8,h,ao,ubd,aj,q,u,av,x];obtain a7|a7:=a7;linarith only[B,F,K,P,a0,a7,b1,b6,bad62,d6,f,j,ubd,aj,q,u,av,x];rcases A with A|A;linarith only[A,K,a0,a7,a9,bad62,c2,d6,f,f0,h,h2,j,ao,ubd,aj,q,al,x];obtain ak|ak:=ak;linarith only[A,F,K,b9,bad62,f,f8,h1,ao,ubW,ubd,ak,aj,q,u,av,x];obtain e1|e1:=e1;rcases plusred with plusred|plusred;rcases plusqrr with plusqrr|plusqrr;linarith only[F,K,P,a7,bad62,e1,f,j,ao,ubW,ubd,ak,plusqrr,plusred,aj,q,av,x];linarith only[B,I,P,a7,a9,bad62,c6,d1,d6,e1,f,j,ubW,ubd,plusqrr,plusred,aj,q,u,av,x]
 obtain aw|aw:=aw;obtain ubg|ubg:=ubg;linarith only[aw,a0,a7,a9,bad62,c6,d1,d6,e1,f,f0,j,ubd,ubg,ak,plusred,aj,u,x];obtain aq|aq:=aq;linarith only[A,F,K,b9,bad62,f,f8,ao,ubW,ubd,ubg,aq,aj,q,u,av,x];rcases plusqrr with plusqrr|plusqrr;linarith only[aw,a7,c2,e1,j,aq,plusqrr,plusred];linarith only[I,K,aw,a0,a7,a9,bad62,c2,c6,d1,d6,e1,f,j,ao,ubd,aq,plusqrr,plusred,aj];obtain ubg|ubg:=ubg;linarith only[F,aw,a7,bad62,c6,d1,e1,f,j,ubW,ubd,ubg,aj,q,u,av,x];obtain ap|ap:=ap;linarith only[F,K,aw,b9,bad62,f,f8,ao,ubW,ubd,ubg,ap,aj,q,u,av,x];rcases plusqrr with plusqrr|plusqrr;linarith only[F,K,a7,bad62,c2,e1,f,j,ao,ubW,ubd,ap,plusqrr,plusred,aj,av,x];linarith only[F,I,K,a0,a7,a9,bad62,c2,d6,f,j,ubd,ap,plusqrr,plusred,aj,u,av,x];linarith only[P,c2,e1,ak];rcases plusqrr with plusqrr|plusqrr;rcases A with A|A;rcases E with E|E;obtain am|am|am|am:=am;linarith only[ubn,am];linarith only[E,a0,a2,a9,bad62,c2,d1,d6,f,f0,h2,j,ao,ubd,am,plusqrr,aj,q,al,x]
 linarith only[A,a0,h,aA,am];linarith only[A,E,a0,a2,a9,bad62,c2,d1,d6,f,h2,j,ubn,ubd,am,plusqrr,aj,q,al,x];obtain am|am|am|am:=am;linarith only[ubn,am];linarith only[D,E,P,a0,a9,bad62,c2,d1,d6,f,f0,h,h2,j,ao,ubd,am,aj,q,al];linarith only[A,a0,h,aA,am];linarith only[D,E,P,a0,a9,bad62,c2,d1,d6,f,h,h0,h2,j,ubn,ubd,am,aj,q,al];obtain ak|ak:=ak;linarith only[A,a0,b9,bad62,d1,d6,f,f8,h2,ao,ubn,ubd,ak,plusqrr,aj,q,al,x];rcases E with E|E;obtain ubg|ubg:=ubg;linarith only[A,E,F,a2,a9,bad62,d1,f,f0,h2,j,ao,ubn,ubd,ubg,ak,plusqrr,aj,al,u];rcases K with K|K|K;linarith only[A,E,K,P,a2,bad62,c2,d6,f,h0,h2,j,ubn,ubd,ak,aj,q,r,al,u];linarith only[A,F,K,P,b9,bad62,f,f8,h,h2,ubn,ubd,ubg,ak,aj,q,al,u,x];obtain a7|a7:=a7;linarith only[A,E,F,K,P,a0,a2,a7,b6,bad62,f,h2,j,ubn,ubd,ubg,aj,q,al,u,x];linarith only[A,E,F,K,a2,a7,bad62,c2,d1,f,h2,j,ao,ubn,ubd,plusqrr,aj,q,al];linarith only[A,D,E,P,a0,bad62,c2,d1,f,h0,h2,j,ao,ubn,ubd,aj,q,r,al,u]
 obtain a7|a7:=a7;rcases A with A|A;obtain b1|b1:=b1;obtain ubg|ubg:=ubg;rcases E with E|E;linarith only[A,E,a0,a2,a7,b6,bad62,d1,d6,f,f0,h0,h2,j,ao,ubn,ubd,ubg,aj,q,al,x];linarith only[A,D,E,a0,a4,a9,b1,bad62,d1,d6,f,f0,h2,j,ao,ubn,ubd,ubg,aj,q,al];rcases K with K|K|K;linarith only[K,P,a0,a4,b1,b9,bad62,d6,h,h0,h2,ao,ubn,ubd,ubg,aj,q,r,al,u];linarith only[K,P,a0,a4,b1,b9,bad62,d6,f8,h,h0,h2,ao,ubn,ubd,ubg,aj,q,r,al,u];rcases E with E|E;linarith only[A,E,K,P,a0,a2,a7,b6,bad62,f,h,h2,j,ubn,ubd,ubg,aj,q,al,u,x];linarith only[A,D,E,K,P,a0,a7,b6,bad62,f,h,h2,j,ubn,ubd,ubg,aj,q,al,u];obtain am|am|am|am:=am;linarith only[ubn,am];linarith only[P,a0,a7,b1,b6,bad62,c2,d1,d6,f,h,h2,j,ao,ubd,am,aj,q,al,x];linarith only[A,a0,h,aA,am];linarith only[A,P,a0,a7,a9,b1,b6,bad62,c2,d1,d6,f,h2,j,ubn,ubd,am,aj,q,al,x];obtain ak|ak:=ak;linarith only[A,a0,b9,bad62,c6,d1,d6,f,f8,h1,ao,ubn,ubd,ak,aj,q,al,x];rcases E with E|E;rcases K with K|K|K
 linarith only[A,E,K,P,a2,bad62,c2,d6,f,h0,h2,j,ubn,ubd,ak,aj,q,r,al,u];linarith only[A,F,K,P,a7,b6,bad62,f,f8,h,h2,ubn,ubd,ak,aj,q,al,u,x];linarith only[E,F,I,K,P,a0,a2,a7,a9,b6,bad62,f,h2,j,ubn,ubd,ak,plusqrr,aj,q,al,u,x];linarith only[A,D,E,P,a0,bad62,c2,d1,f,h0,h2,j,ao,ubn,ubd,aj,q,r,al,u];obtain ubg|ubg:=ubg;linarith only[I,a0,a7,a9,bad62,d1,d6,f,f0,h2,j,ao,ubn,ubd,ubg,plusqrr,aj,q,al,x];rcases K with K|K|K;linarith only[K,P,a0,a7,bad62,c2,d6,f,h,h0,h2,j,ao,ubn,ubd,aj,q,r,al,x];linarith only[K,P,a0,b9,bad62,d6,f,f8,h,h0,h2,ao,ubn,ubd,ubg,aj,q,r,al,u];obtain aq|aq:=aq;linarith only[K,a0,b9,bad62,f,f8,h,h2,ao,ubn,ubd,ubg,aq,aj,q,al,u,x];rcases plusintA with plusintA|plusintA;linarith only[I,K,a7,a9,bad62,c2,d3,f,h2,j,ubn,ubd,plusintA,plusqrr,aj,q,al,u,x];obtain e1|e1:=e1;obtain aw|aw:=aw;rcases plusred with plusred|plusred;linarith only[I,P,aw,a0,a7,a9,e1,j,aA,plusintA,aq,plusqrr,plusred];linarith only[I,aw,a0,a7,a9,c2,e1,j,aA,plusintA,aq,plusqrr,plusred]
 linarith only[F,I,K,aw,a7,a9,bad62,c2,f,j,ao,ubn,ubd,plusintA,plusqrr,aj,q,u,x];linarith only[P,c2,e1,aq];obtain ubd|ubd:=ubd;obtain e1|e1:=e1;rcases plusred with plusred|plusred;rcases A with A|A;linarith only[A,a0,f0,h0,plusred];rcases E with E|E;obtain ubW|ubW:=ubW;linarith only[E,M,P,a2,a9,bad62,c2,c6,d1,d6,e1,f,f0,j,ao,ubW,ubd,aj,u,av,x];rcases B with B|B;obtain b1|b1:=b1;linarith only[A,B,E,M,P,a2,a4,b1,b9,bad62,c2,d1,ao,ubW,ubd,aj,al,u,av,x];linarith only[A,B,M,P,a4,b1,b9,bad62,c2,d1,f8,ao,ubW,ubd,aj,al,u,av,x];rcases plusqrr with plusqrr|plusqrr;linarith only[A,B,E,M,P,a0,a2,bad62,c2,c6,d1,e1,f,j,ao,ubd,plusqrr,aj,u,av];linarith only[B,E,I,P,a2,a9,bad62,c2,c6,d1,d6,e1,f,j,ubW,ubd,plusqrr,plusred,aj,u,av];linarith only[A,D,E,F,M,P,bad62,c2,d1,f,h0,h2,j,ao,ubd,aj,r,al,u,av];linarith only[M,P,c2,plusred];obtain ap|ap:=ap;linarith only[M,P,a0,b9,bad62,c2,c6,d1,d6,f,f0,f8,h0,ao,ubd,ap,aj,r,av,x];linarith only[M,a0,b9,bad62,c2,c6,d1,d6,e1,f,f0,f8,h0,ao,ubd,ap,aj,r,av,x];rcases plusred with plusred|plusred;rcases A with A|A;linarith only[A,a0,f0,h0,plusred]
 rcases E with E|E;linarith only[A,E,M,P,a2,a9,bad62,c2,d1,d6,f,f0,h2,j,ao,ubn,ubd,aj,al,u,x];linarith only[A,D,E,F,M,P,bad62,c2,d1,f,h0,h2,j,ao,ubn,ubd,aj,r,al,u];linarith only[M,P,c2,plusred]
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem z3o (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .qa k l s a d o i b yy P R H T v):
 0<=8*k-4*l-3*s+5*d-1*o+45*i-18*b+4*yy-3*R+9*H+1*T+2*v+3*w:=by
 have aj:=row_c r pr
 simp only[grade] at aj
 have ak:=kEt r pr
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have al:=r.data.second_source
 have ap:=r.data.denominator
 have r18:=r.data.second_factor
 have aq:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have ao:=r.par
 have r31:=r.s0
 have am:=r.ke
 have r33:=r.boost
 have aw:=r.h0
 have r35:=r.hc
 have aA:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,av,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 subst zd
 refine ab (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - aw;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * -;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - al r18;omega
 ·clear * - al r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - ap;omega
 ·clear * - av;omega
 ·clear * - aA;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - la;omega
 ·clear * - nb;omega
 ·clear * - previous;omega
 ·clear * -;omega
 ·clear * -;omega
 ·clear * -;omega
 ·clear * - nd;omega
 ·clear * -;omega
 ·clear * -;omega
 ·clear * - am;omega
 ·clear * -;omega
 ·clear * - aj;omega
 ·clear * - ak;omega
 ·clear * -;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - am ao r18 na;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * -;omega
 ·clear * - op;omega
 ·clear * - op;omega
 ·clear * - op;omega
 ·clear * - r41 aq r43 r8;omega
 ·clear * - red;omega
 ·clear * - op;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionQa71
section ProofsCompanionQb71
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem ai {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (b0:0<=i)
 (b1:0<= -i+e)
 (d4:0<=1-e)
 (y:0<=H)
 (t:0<=1-i-H)
 (P:0<=a)
 (a8:0<=a-z)
 (E:0<=z)
 (e1:0<=1-z)
 (b8:0<=m)
 (b2:x6B o g m)
 (d6:0<=k+2*i-m)
 (Q:0<= -2*d+o)
 (b9:0<=1+2*d-o)
 (u:x9r a d o i)
 (a3:0<=g)
 (a5:0<=yy)
 (j:0<= -l+2*s-o)
 (A:0<=k+3*i+T)
 (d8:x6X T π₀)
 (c2:J7u a i π₀ e m d o)
 (r:bZm l i m)
 (e5:x7r a i R m)
 (n:bZd b m k i)
 (V:bZq k a R H xr)
 (K:bZj k a R H xr)
 (G:bZl l a o R g yr)
 (D:bZh l a o R g yr)
 (d5:x74 a o R T g uu)
 (d0:x7X a o R T g uu)
 (d9:0<=a-o-yy+R-g+zz)
 (h:x7y a o yy R g zz)
 (w:x8R xr yr)
 (b3:bZ2 yr uu zz)
 (d2:0<=1+yy+v-g)
 (F:x8Y yy v g zz)
 (I:x8T yy v g xr yr zz)
 (J:0<=k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (W:xbx R T)
 (a6:bZH s)
 (c6:x8v d)
 (c7:bZH yr)
 (ak:0<=2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (ao:0<=1+o)
 (ucp:J4t e o d g)
 (am:0<=1-i)
 (ubn:0<=1-b)
 (ubd:bZs b i)
 (ucd:bZZ s)
 (uei:xcg R T)
 (ufF:0<=(0)-(R-1*T+xr+uu)\/0<=(R-1*T+xr+uu)-(2))
 (udP:0<=(-2)-(k-1*xr-1*uu)\/0<=(k-1*xr-1*uu)-(0))
 (plusde:JdW s l o)
 (aj:xcX d)
 (al:bZO b a k R)
 (uds:0<= -k\/0<=k-2):
 0<=3*k-1*l-4*s+2*d+3*o-2*z+23*i-15*b+8*yy-2*R+2*H+4*v:=by
 by_contra! bad62;rcases plusde with plusde|plusde;obtain ubd|ubd:=ubd;obtain c6|c6:=c6;linarith only[G,I,J,K,P,a8,b2,b8,b9,bad62,c6,d6,h,ak,ubd,plusde,u,y];linarith only[G,I,J,K,a3,a8,b0,b8,bad62,c6,d6,h,j,ak,ubd,plusde,u,y];obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];linarith only[G,I,K,P,a8,b2,b8,bad62,d6,e5,h,j,ucp,ubn,ubd,plusde,t,u];obtain ufF|ufF:=ufF;linarith only[G,I,K,P,a8,b8,b9,bad62,d5,d6,h,j,ao,ucp,ubn,ubd,ufF,plusde,t];linarith only[G,I,K,P,a8,b9,bad62,d0,d6,e5,h,j,ao,ucp,ubn,ubd,ufF,plusde,t];obtain ubd|ubd:=ubd;obtain a6|a6:=a6;obtain c6|c6:=c6;linarith only[J,P,a8,b9,bad62,c6,ak,ubd,plusde,u,y];linarith only[G,I,J,K,a3,a6,a8,b0,b8,bad62,c6,d6,h,j,ak,ubd,u,y];obtain c6|c6:=c6;linarith only[J,P,a8,b9,bad62,c6,ak,ubd,plusde,u,y];obtain uds|uds:=uds;linarith only[G,I,J,K,a3,a6,a8,b0,bad62,d6,e1,h,ak,ubd,plusde,uds,r];rcases w with w|w;obtain b3|b3:=b3;linarith only[A,D,F,J,V,a8,b0,b3,bad62,d5,h,ubd,plusde,uds,w,y];linarith only[D,V,a5,b0,b3,bad62,c6,d2,d9,e1,ubd,plusde,uds,w,y];obtain b3|b3:=b3
 linarith only[A,D,J,b0,b3,bad62,d5,ubd,u,w,y];linarith only[D,J,a5,b0,b3,b9,bad62,d2,d6,d9,e1,ubd,plusde,uds,r,u,w,y];rcases w with w|w;obtain ufF|ufF:=ufF;rcases W with W|W;obtain udP|udP:=udP;obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];obtain a6|a6:=a6;linarith only[G,I,K,P,a6,a8,b2,b8,bad62,d5,d6,h,j,ucp,ubn,ubd,ufF,t,u];obtain b3|b3:=b3;obtain aj|aj:=aj;obtain al|al|al|al|al|al|al:=al;linarith only[ubn,al];linarith only[A,D,J,K,b3,bad62,d5,d6,ubd,udP,al,r,u,y];linarith only[ucp,am,aj,al,u];linarith only[D,V,W,a3,a6,b2,b3,b8,d5,d6,am,ufF,plusde,al,y];linarith only[D,V,a3,a6,b3,d5,ucp,am,ufF,udP,plusde,aj,al,u,y];linarith only[b8,d6,am,al];linarith only[D,W,a3,a6,b3,d5,plusde,al];linarith only[A,D,I,K,Q,a3,b3,bad62,d5,e1,h,ubn,ubd,ufF,udP,plusde,aj,t];obtain aj|aj:=aj;obtain al|al|al|al|al|al|al:=al;linarith only[ubn,al];linarith only[J,bad62,e1,ak,ubd,plusde,al,y]
 linarith only[ucp,am,aj,al,u];linarith only[D,V,a5,a6,b2,b3,d5,d6,d9,e5,am,ufF,plusde,al,y];linarith only[D,V,a5,a6,b3,d5,d9,ucp,am,ufF,plusde,aj,al,u,w,y];linarith only[b8,d6,am,al];linarith only[D,a5,a6,b3,d9,plusde,al];rcases n with n|n|n;linarith only[J,bad62,e1,n,ak,ubd,plusde,y];linarith only[I,K,Q,a3,a5,b3,bad62,d5,d6,e1,n,ubn,ubd,ufF,plusde,aj,r,t];linarith only[D,Q,a3,a5,b3,bad62,d2,d9,e1,n,ubn,ubd,plusde,aj,r,y];obtain b3|b3:=b3;linarith only[D,I,W,a8,b3,b8,b9,bad62,d5,d6,e1,h,ucp,ubn,ubd,ufF,plusde,u,y];obtain c6|c6:=c6;linarith only[D,I,a5,a8,b3,b8,b9,bad62,c6,d5,d6,d9,ucp,ubn,ubd,ufF,plusde,u,y];linarith only[D,I,K,a5,b3,b9,bad62,c6,d5,d6,d9,e1,ucp,ubn,ubd,ufF,plusde,r,t,u];obtain a6|a6:=a6;obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];linarith only[G,I,K,P,W,a6,a8,b2,b8,bad62,d5,d6,h,j,ucp,ubn,ubd,udP,t,u];linarith only[G,I,K,W,a6,a8,b9,bad62,d5,h,j,ak,ao,ucp,ubn,ubd,udP,t];obtain c6|c6:=c6;linarith only[D,V,a6,a8,b9,bad62,c6,d5,ak,ubn,ubd,ufF,plusde,u,w,y]
 obtain b3|b3:=b3;obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];linarith only[D,F,I,V,W,a3,a6,b3,bad62,d5,e1,h,ucp,ubn,ubd,udP,plusde,u,y];linarith only[D,I,W,b3,b9,bad62,c6,d5,e1,h,ucp,ubn,ubd,ufF,udP,plusde,u,y];obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];linarith only[D,F,I,V,W,a3,a5,a6,b3,bad62,d5,d9,e1,ucp,ubn,ubd,udP,plusde,u,y];linarith only[D,I,W,a5,b3,b9,bad62,c6,d5,d9,e1,ucp,ubn,ubd,ufF,udP,plusde,u,y];obtain a6|a6:=a6;obtain c2|c2|c2:=c2;linarith only[G,I,K,P,W,a6,a8,b2,b8,b9,bad62,c2,d8,h,ak,ubn,ubd,t];linarith only[A,G,I,K,P,W,a6,a8,b1,b2,b9,bad62,c2,d8,h,j,ao,ubn,ubd,t];linarith only[G,I,K,P,W,a6,a8,b2,b9,bad62,c2,d6,d8,h,j,ak,ao,ubn,ubd,t];obtain c6|c6:=c6;linarith only[D,V,a6,a8,b9,bad62,c6,d5,ak,ubn,ubd,ufF,plusde,u,w,y];obtain ucr|ucr|ucr:=ucr;linarith only[b1,ucr,ubd];obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];obtain aj|aj:=aj;linarith only[A,D,V,W,a6,a8,bad62,ak,ucr,ucp,am,ubn,plusde,aj,w,y]
 obtain uei|uei:=uei;obtain b3|b3:=b3;obtain c2|c2|c2:=c2;linarith only[A,D,I,K,Q,W,a3,a8,b3,bad62,c2,d5,d8,e1,h,ubn,ubd,plusde,aj,t];rcases n with n|n|n;linarith only[J,bad62,e1,n,ak,ubd,plusde,y];linarith only[A,D,I,K,P,Q,W,a3,a8,b1,b3,bad62,c2,d5,d8,h,n,ubn,ubd,plusde,aj,t];linarith only[D,Q,V,a3,a5,b1,b3,bad62,c2,d2,d5,d8,e1,n,ubn,ubd,uei,plusde,aj,w,y];linarith only[D,F,Q,V,W,a3,a5,b3,bad62,c2,d2,d5,d6,d8,e1,h,ubn,ubd,plusde,aj,w,y];linarith only[A,D,Q,V,W,a3,a5,b3,bad62,d2,d9,e1,ubn,ubd,plusde,aj,w,y];obtain c2|c2|c2:=c2;obtain b3|b3:=b3;linarith only[A,D,I,K,Q,a3,a8,b3,bad62,c2,d5,d8,e1,h,ubn,ubd,uei,plusde,aj,t];linarith only[A,D,F,I,K,a3,a5,a6,b3,bad62,c2,d8,d9,e1,ubn,ubd,uei,plusde,aj,u];rcases n with n|n|n;linarith only[J,bad62,e1,n,ak,ubd,plusde,y];obtain b3|b3:=b3;linarith only[A,D,I,K,P,Q,a3,a8,b1,b3,bad62,c2,d5,d8,h,n,ubn,ubd,uei,plusde,aj,t];linarith only[A,D,I,K,P,Q,a5,a6,a8,b1,b2,b3,bad62,c2,d8,d9,n,ubn,uei,plusde,aj,t];obtain ucd|ucd:=ucd;linarith only[F,G,I,K,P,Q,a3,a8,b1,bad62,c2,d8,h,j,n,ubn,ubd,ucd,uei,aj,t]
 obtain uds|uds:=uds;obtain ubc|ubc|ubc|ubc:=ubc;obtain b3|b3:=b3;linarith only[D,F,V,a3,a8,b3,bad62,c2,d4,d5,d8,h,n,ubc,ucp,ubn,ubd,uei,plusde,uds,w,y];linarith only[D,F,I,K,Q,a5,b2,b3,bad62,c2,d4,d8,d9,e1,n,ubc,ubn,ucd,uei,plusde,aj,uds];obtain b3|b3:=b3;linarith only[D,a3,b1,b3,c2,d5,d8,ubc,am,ucd,plusde];linarith only[D,a5,b1,b3,c2,d8,d9,ubc,am,ucd,uei,plusde];obtain b3|b3:=b3;linarith only[D,F,V,a3,a8,b3,bad62,c2,d4,d5,d8,h,n,ubc,ucp,ubn,ubd,uei,plusde,uds,w,y];linarith only[D,F,I,K,Q,a5,a8,b2,b3,bad62,c2,d8,d9,e1,n,ubc,ubn,uei,plusde,aj,uds,y];linarith only[E,b1,n,ubc];obtain b3|b3:=b3;linarith only[D,F,V,a3,a5,a8,b1,b3,bad62,c2,d2,d5,d8,h,n,ucp,ubn,ubd,plusde,uds,w,y];linarith only[D,F,V,a5,b1,b3,bad62,c2,d2,d5,d8,d9,e1,n,ucp,ubn,ubd,ucd,uei,ufF,plusde,w,y];obtain b3|b3:=b3;linarith only[D,F,Q,V,a3,a8,b3,bad62,c2,d5,d6,d8,e1,h,ubn,ubd,uei,plusde,aj,w,y];linarith only[D,F,Q,a5,b2,b3,bad62,c2,d6,d8,d9,e1,ucr,ubn,ubd,uei,plusde,aj,y];linarith only[ucr,ucp]
 obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];linarith only[ucr,ucp];obtain ucd|ucd:=ucd;linarith only[A,G,I,K,P,W,a8,bad62,c6,d5,h,j,ucr,ucp,ubn,ubd,ucd,ufF,t];obtain b3|b3:=b3;obtain uei|uei:=uei;linarith only[A,D,V,a5,b3,bad62,c6,d2,d5,e1,ucr,ucp,ubn,ubd,uei,plusde,w,y];obtain c2|c2|c2:=c2;linarith only[A,D,F,I,K,b3,b9,bad62,c2,d5,d8,e1,h,ak,ucp,ubn,ubd,ucd,uei,plusde];rcases n with n|n|n;linarith only[J,bad62,e1,n,ak,ubd,plusde,y];linarith only[D,b1,b3,c2,d5,d8,n,ucp,am,ucd,plusde];linarith only[D,F,V,a5,a8,b1,b3,b9,bad62,c2,d2,d5,d8,h,n,ucp,ubn,ubd,ucd,plusde,w,y];linarith only[D,F,V,b3,bad62,c2,c6,d5,d6,d8,e1,h,ucr,ucp,ubn,ubd,ucd,uei,plusde,w,y];linarith only[A,D,F,V,W,a5,b3,bad62,c6,d5,d9,e1,ucp,ubn,ubd,ucd,ufF,plusde,w,y];obtain uei|uei:=uei;obtain udP|udP:=udP;obtain b3|b3:=b3;obtain c7|c7:=c7;linarith only[A,K,P,b3,c7,am,ufF,udP,t,w];rcases W with W|W;rcases n with n|n|n;linarith only[A,D,J,b3,bad62,c7,d5,n,ubd,u,y];linarith only[D,I,J,K,W,a5,a8,b3,b9,bad62,d2,d5,e1,e5,h,n,ubn,ubd,ufF,plusde,t]
 linarith only[D,K,W,a5,a8,b3,b9,bad62,c7,d2,d5,e1,e5,n,ubn,ubd,ufF,plusde,y];linarith only[A,D,P,V,W,a5,a8,b3,b9,bad62,c7,d2,d5,ubn,ubd,plusde,w,y];obtain c7|c7:=c7;linarith only[D,K,a5,a8,b3,b9,bad62,c7,d0,d2,d9,e1,ubn,ubd,ufF,plusde,t,u,w];obtain a6|a6:=a6;rcases n with n|n|n;linarith only[G,I,J,K,a6,a8,b9,bad62,d0,d6,e1,h,n,ak,ubd,ufF,r,u,y];linarith only[G,I,K,P,a6,a8,b9,bad62,d0,e5,h,j,n,ao,ubn,ubd,ufF,t];linarith only[D,I,K,a5,a6,a8,b8,b9,bad62,c7,d2,e5,h,n,ubn,ubd,plusde,u];obtain c6|c6:=c6;linarith only[D,V,a5,a6,a8,b3,b9,bad62,c6,d2,d6,d9,e5,am,ubn,plusde,u,w,y];obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];obtain ucr|ucr|ucr:=ucr;linarith only[b1,ucr,ubd];rcases n with n|n|n;linarith only[D,J,K,Q,a5,bad62,c7,d0,d2,d6,e1,n,ucr,ubd,ufF,plusde,r,u,y];linarith only[D,J,K,a5,b3,bad62,d0,d2,d9,e1,e5,n,ucr,ubn,ubd,ufF,plusde,t];linarith only[D,J,K,a5,b3,bad62,c7,d0,d2,d9,e1,e5,n,ucr,ubn,ubd,ufF,plusde,y];linarith only[ucr,ucp];obtain ucr|ucr|ucr:=ucr;linarith only[b1,ucr,ubd];linarith only[ucr,ucp]
 obtain ucd|ucd:=ucd;linarith only[G,I,J,K,a5,b3,b8,bad62,c6,d6,e1,h,j,ucr,ucp,ubn,ubd,ucd,t];rcases n with n|n|n;linarith only[J,bad62,e1,n,ak,ubd,plusde,y];linarith only[D,a5,b3,b9,bad62,d2,d6,d9,e1,n,ucp,ubn,ubd,ucd,plusde,r,y];linarith only[D,a5,b3,bad62,c6,d2,d9,e1,n,ucr,ucp,ubn,ubd,plusde,r,y];obtain b3|b3:=b3;linarith only[D,V,a5,a8,b3,b9,bad62,d2,d5,e1,ubn,ubd,uei,ufF,udP,plusde,w,y];linarith only[D,V,a5,a8,b3,b9,bad62,d2,d9,e1,ubn,ubd,uei,ufF,udP,plusde,u,w,y];obtain b3|b3:=b3;linarith only[A,D,P,V,a5,a8,b3,b9,bad62,d2,d5,ubn,ubd,uei,ufF,plusde,w,y];linarith only[A,D,V,a5,a8,b3,b9,bad62,d0,d2,d9,ao,ubn,ubd,uei,ufF,plusde,u,w,y];rcases W with W|W;obtain udP|udP:=udP;obtain c6|c6:=c6;obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];linarith only[P,c6,ucp,am,u];obtain ufF|ufF:=ufF;linarith only[D,I,V,a8,b8,b9,bad62,c6,d5,d6,h,ucp,ubn,ubd,ufF,plusde,u,w,y];obtain a6|a6:=a6;linarith only[G,I,K,P,a6,a8,b9,bad62,d0,d6,e5,h,j,ucp,ubn,ubd,ufF,t,u];obtain b3|b3:=b3
 linarith only[D,W,a6,b2,b3,b9,c6,d5,e5,am,plusde,u];rcases n with n|n|n;linarith only[J,bad62,e1,n,ak,ubd,plusde,y];linarith only[a6,b9,c6,n,am,plusde,r];linarith only[D,a5,a6,a8,b3,b9,bad62,c6,d2,d9,e5,n,ucp,ubn,ubd,plusde,u,y];obtain a6|a6:=a6;linarith only[G,I,K,P,Q,a6,a8,b2,b8,bad62,c6,d6,e5,h,j,ubn,ubd,t];obtain b3|b3:=b3;obtain al|al|al|al|al|al|al:=al;linarith only[ubn,al];linarith only[A,D,J,K,b3,bad62,d5,d6,ubd,udP,al,r,u,y];obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];obtain aj|aj:=aj;linarith only[ucp,am,aj,al,u];linarith only[A,D,Q,W,a3,a5,b3,bad62,d2,d5,d6,e1,e5,ubn,ubd,plusde,aj,u,y];linarith only[A,D,I,K,W,a5,b3,bad62,c6,d2,d5,d6,e1,e5,h,ucp,ubn,ubd,plusde,u];linarith only[D,J,Q,W,a3,a6,b2,b3,bad62,d5,d6,e5,ubn,ubd,plusde,al,y];obtain ufF|ufF:=ufF;linarith only[D,F,V,a3,b3,b9,bad62,c6,d5,e1,h,ubn,ubd,ufF,udP,plusde,al,u,y];rcases n with n|n|n;linarith only[A,D,J,K,b3,bad62,d5,d6,n,ubd,udP,r,u,y];linarith only[D,J,K,W,a5,b3,bad62,c6,d2,d5,e1,e5,n,ubn,ubd,ufF,plusde,al,t]
 obtain c7|c7:=c7;linarith only[K,b3,c7,e5,n,udP,t];linarith only[D,J,K,W,a5,b3,bad62,c6,c7,d2,d5,e1,e5,n,ubn,ubd,ufF,plusde,y];linarith only[b8,d6,am,al];linarith only[D,W,a3,a6,b3,d5,plusde,al];obtain ufF|ufF:=ufF;obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];obtain aj|aj:=aj;obtain al|al|al|al|al|al|al:=al;linarith only[ubn,al];linarith only[J,bad62,e1,ak,ubd,plusde,al,y];linarith only[ucp,am,aj,al,u];linarith only[D,V,a5,a6,b2,b3,d5,d6,d9,e5,am,ufF,plusde,al,y];linarith only[D,V,a3,a6,d5,ucp,am,ufF,plusde,aj,al,u,w,y];linarith only[b8,d6,am,al];linarith only[D,a5,a6,b3,d9,plusde,al];rcases n with n|n|n;linarith only[J,bad62,e1,n,ak,ubd,plusde,y];linarith only[I,K,Q,a3,a5,b3,bad62,d5,d6,e1,n,ubn,ubd,ufF,plusde,aj,r,t];linarith only[D,Q,a3,a5,b3,bad62,d2,d9,e1,n,ubn,ubd,plusde,aj,r,y];linarith only[D,I,K,a5,b3,bad62,c6,d5,d6,d9,e1,ucp,ubn,ubd,ufF,plusde,r,u,w];obtain c7|c7:=c7;obtain ucp|ucp|ucp:=ucp
 linarith only[b1,ucp,ubd];linarith only[D,K,a3,a5,b2,b3,bad62,c7,d0,d2,d9,e1,e5,ucp,ubn,ubd,ufF,plusde,t,u];linarith only[D,K,a5,b3,b9,bad62,c6,c7,d0,d2,d9,e1,ucp,ubn,ubd,ufF,plusde,t,u];obtain ucr|ucr|ucr:=ucr;linarith only[b1,ucr,ubd];rcases n with n|n|n;linarith only[D,J,K,Q,a5,bad62,c7,d0,d2,d6,e1,n,ucr,ubd,ufF,plusde,r,u,y];linarith only[D,J,K,a5,b3,bad62,d0,d2,d9,e1,e5,n,ucr,ubn,ubd,ufF,plusde,t];linarith only[D,J,K,a5,b3,bad62,c7,d0,d2,d9,e1,e5,n,ucr,ubn,ubd,ufF,plusde,y];obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];linarith only[ucr,ucp];obtain ucd|ucd:=ucd;linarith only[G,I,J,K,a5,b3,b8,bad62,c6,d6,e1,h,j,ucr,ucp,ubn,ubd,ucd,t];rcases n with n|n|n;linarith only[J,bad62,e1,n,ak,ubd,plusde,y];linarith only[D,a5,b3,b9,bad62,d2,d6,d9,e1,n,ucp,ubn,ubd,ucd,plusde,r,y];linarith only[D,a5,b3,bad62,c6,d2,d9,e1,n,ucr,ucp,ubn,ubd,plusde,r,y];linarith only[D,F,I,V,W,a3,a8,b2,b8,b9,bad62,d5,e1,h,ubn,ubd,udP,plusde,w,y];obtain a6|a6:=a6;linarith only[A,F,I,K,P,W,a6,a8,b9,bad62,h,j,ao,ubn,ubd,w,y]
 obtain ufF|ufF:=ufF;linarith only[A,D,J,V,W,a3,a5,a6,a8,bad62,d2,d5,e1,ubn,ubd,ufF,plusde,w,y];obtain uei|uei:=uei;obtain c6|c6:=c6;obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];linarith only[P,c6,ucp,am,u];obtain udP|udP:=udP;obtain c7|c7:=c7;rcases n with n|n|n;linarith only[J,bad62,e1,n,ak,ubd,plusde,y];linarith only[a6,b9,c6,n,am,plusde,r];obtain b3|b3:=b3;linarith only[K,b3,c7,e5,n,udP,t];linarith only[G,K,W,a5,b3,b9,c7,d0,d9,e5,n,ao,udP,r,t,u];obtain ubc|ubc|ubc|ubc:=ubc;linarith only[a6,b9,c6,d4,ubc,am,plusde,r,u];linarith only[a6,b9,c6,ubc,am,plusde,r];linarith only[D,a5,a8,b9,bad62,c6,c7,d2,d4,e5,ubc,ubn,ubd,plusde,r,u,y];rcases n with n|n|n;linarith only[J,b1,bad62,d6,n,ak,ubc,ubd,plusde,y];linarith only[A,E,I,K,P,W,a6,b1,b9,bad62,c6,c7,h,n,ubc,ubn,plusde,r,t];linarith only[E,b1,n,ubc];linarith only[D,V,a5,a6,a8,b9,bad62,c6,d2,d5,ucp,ubn,ubd,uei,udP,plusde,u,w,y];obtain ucd|ucd:=ucd;obtain c7|c7:=c7;linarith only[G,K,P,Q,a5,a8,bad62,c6,c7,d0,d2,j,ubn,ubd,ucd,ufF,t]
 linarith only[A,D,P,Q,W,a5,a8,b2,bad62,c6,c7,d2,e5,ubn,ubd,ucd,plusde,y];rcases n with n|n|n;linarith only[J,bad62,e1,n,ak,ubd,plusde,y];linarith only[A,D,J,K,P,W,a5,a8,b9,bad62,d0,d2,n,ubn,ubd,ucd,ufF,plusde,r,w];obtain udP|udP:=udP;obtain b3|b3:=b3;obtain c7|c7:=c7;linarith only[K,b3,c7,e5,n,udP,t];obtain c2|c2|c2:=c2;linarith only[D,J,K,P,Q,W,b3,b8,bad62,c2,d5,d8,n,ubn,ubd,ucd,udP,plusde,t];linarith only[D,J,a5,a8,b1,b3,bad62,c2,c6,c7,d2,d5,d8,e1,e5,n,ubn,ubd,plusde,y];linarith only[D,K,W,a5,a8,b2,b3,bad62,c2,c6,c7,d2,d5,d8,e1,n,ubn,ubd,udP,plusde,u];linarith only[A,D,K,W,a5,b3,bad62,c6,d0,d2,d9,e1,e5,n,ubn,ubd,ucd,udP,plusde,t,u];obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];obtain aj|aj:=aj;obtain c2|c2|c2:=c2;linarith only[D,V,W,a5,a8,bad62,c2,d2,d5,d8,e1,ucp,ubn,ubd,ucd,udP,plusde,aj,w,y];linarith only[D,V,a5,b1,b2,bad62,c2,d2,d5,d8,e1,ucp,ubn,ubd,ucd,uei,udP,plusde,aj,u,w,y];linarith only[D,V,W,a5,a8,b2,bad62,c2,d2,d5,d8,e1,n,ucp,ubn,ubd,udP,plusde,u,w,y];linarith only[A,D,J,Q,V,a3,a5,bad62,d2,d5,e1,ubn,ubd,uei,udP,plusde,aj,w,y]
 linarith only[A,D,V,a5,bad62,c6,d2,d5,e1,ucp,ubn,ubd,ucd,uei,udP,plusde,u,w,y];obtain c6|c6:=c6;obtain ucp|ucp|ucp:=ucp;linarith only[b1,ucp,ubd];linarith only[P,c6,ucp,am,u];obtain ucd|ucd:=ucd;linarith only[A,D,P,a5,a8,b9,bad62,d2,ao,ucp,ubn,ubd,ucd,uei,plusde,w,y];obtain c2|c2|c2:=c2;linarith only[D,I,K,P,a5,a8,b9,bad62,c2,c6,d2,d6,d8,h,ubn,ubd,uei,plusde,r,t,w];obtain uds|uds:=uds;linarith only[A,D,P,a5,a8,b9,bad62,c6,d2,ak,ubn,ubd,uei,plusde,uds,w,y];rcases n with n|n|n;linarith only[J,bad62,e1,n,ak,ubd,plusde,y];linarith only[D,I,K,P,a5,a8,b1,b9,bad62,c2,c6,d2,d8,h,n,ubn,ucd,uei,plusde,uds,r,w];obtain ubc|ubc|ubc|ubc:=ubc;linarith only[D,a5,b9,bad62,c2,c6,d2,d4,d8,e1,ubc,ubn,ubd,uei,plusde,uds,r,u,w,y];linarith only[D,I,K,P,a5,a8,b1,b9,bad62,c2,c6,d2,d8,h,ubc,ubn,ucd,uei,plusde,uds,r,w];obtain udP|udP:=udP;obtain b3|b3:=b3;linarith only[D,K,a5,a8,b3,b9,bad62,c2,c6,d2,d4,d5,d8,e5,ubc,ubn,ubd,udP,plusde,t,u];linarith only[D,K,a5,a8,b2,b3,b9,bad62,c2,c6,d0,d2,d8,d9,e5,n,ubc,ubn,ubd,uei,udP,plusde,u]
 linarith only[D,V,a5,a8,b2,b9,bad62,c2,c6,d2,d4,d5,d8,ubc,ubn,ubd,udP,plusde,u,w,y];linarith only[E,b1,n,ubc];obtain b3|b3:=b3;linarith only[D,a5,a8,b2,b3,b9,bad62,c2,d2,d5,d6,d8,e1,ubn,ubd,uei,plusde,u,w,y];linarith only[D,a5,b2,b3,b9,bad62,c2,c6,d2,d6,d8,d9,e1,ubn,ubd,ucd,uei,plusde,u,y];obtain ucr|ucr|ucr:=ucr;linarith only[b1,ucr,ubd];rcases n with n|n|n;linarith only[A,D,J,Q,a5,b2,bad62,d2,d6,e1,n,ucr,ubd,uei,plusde,r,w,y];linarith only[A,D,J,P,a3,a5,a8,bad62,c6,d2,n,ubn,ubd,uei,plusde,r,w,y];linarith only[A,D,J,Q,a5,b2,bad62,d2,e1,n,ucr,ubn,ubd,uei,plusde,r,w,y];obtain uds|uds:=uds;linarith only[A,D,P,a5,a8,b9,bad62,d2,d6,ubn,uei,plusde,uds,r,w,y];obtain b3|b3:=b3;obtain c2|c2|c2:=c2;linarith only[D,K,P,a5,a8,b3,b9,bad62,c2,d2,d5,d8,ubn,ubd,uei,ufF,plusde,uds,t];rcases n with n|n|n;linarith only[J,bad62,e1,n,ak,ubd,plusde,y];linarith only[D,K,P,a5,a8,b1,b3,b9,bad62,c2,d2,d5,d8,n,ubn,ubd,uei,ufF,plusde,uds,w];obtain udP|udP:=udP;obtain c7|c7:=c7;linarith only[K,b3,c7,e5,n,udP,t];linarith only[D,J,a5,b1,b3,bad62,c2,c6,c7,d2,d5,d8,e1,e5,n,ucr,ubn,ubd,plusde,y]
 linarith only[D,J,V,a5,b1,b2,bad62,c2,c6,d2,d5,d8,e1,n,ucr,ubn,ubd,udP,plusde,w,y];linarith only[D,a5,b2,b3,bad62,c2,c6,d2,d5,d6,d8,e1,ucr,ubn,ubd,uei,plusde,u,w,y];linarith only[A,D,a3,a5,b2,b3,bad62,c6,d2,d9,e1,ucr,ubn,ubd,uei,plusde,r,y]
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem Kcu (r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .qb k l s a d o i b yy P R H T v):
 0<=3*k-1*l-4*s+2*d+3*o-2*(a%2)+23*i-15*b+8*yy-2*R+2*H+4*v:=by
 have ak:=row_d r pr
 simp only[grade] at ak
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have am:=r.data.second_source
 have ao:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have al:=r.par
 have r31:=r.s0
 have aj:=r.ke
 have r33:=r.boost
 have aq:=r.h0
 have r35:=r.hc
 have av:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,ap,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 subst zd
 refine ai (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - aq;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * -;omega
 ·clear * -;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - am r18;omega
 ·clear * - am r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - ao;omega
 ·clear * - ap;omega
 ·clear * - av;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r7;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - nc;omega
 ·clear * - nd;omega
 ·clear * - pa;omega
 ·clear * - ex ey je op we;omega
 ·clear * -;omega
 ·clear * -;omega
 ·clear * -;omega
 ·clear * - ak;omega
 ·clear * - r26 aj r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - aj al r18 na nb;omega
 ·clear * - aj al r18 na nb;omega
 ·clear * - aj al r18 na nb;omega
 ·clear * - aj al r18 na nb;omega
 ·clear * - r47;omega
 ·clear * -;omega
 ·clear * - r40;omega
 ·clear * - aj;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionQb71
