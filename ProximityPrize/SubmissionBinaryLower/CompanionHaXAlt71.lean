import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CompanionHaX67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.Mask71
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
section ProofsCompanionHaXAlt71
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private theorem _c1_92a9 (c1 c2 x : ℤ) (h : c1 + 1 = c2) : 0 ≤ c1 - x ∨ 0 ≤ x - c2 := by omega

set_option maxHeartbeats 140000000 in
private theorem uDwX {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0≤ i)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:bZAT o g m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:bZDN a d o i)
 (E:0≤ g)
 (t:0≤ yy)
 (b2:bZAC g yy)
 (q:0≤ -l+2*s-o)
 (h1:0≤ -d+o-z+i)
 (L:0≤ k+3*i+T)
 (e5:bZm l i m)
 (f6:bZAK a i R m)
 (A:bZAI o g m a i R)
 (Xh:bZG s yy R T g)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (h:bZh l a o R g yr)
 (Q:bZAs a o R T g uu)
 (a5:bZBJ a o R T g uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (y:bZ2 yr uu zz)
 (J:0≤ 2+yy+v-g)
 (b9:0≤ 2+2*w)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (j2:bZHU k s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (s2:0≤ rA)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (h9:0≤ 2-rB)
 (c6:0≤ 2*w+rB)
 (j3:0≤ rE)
 (a3:0≤ 2-rE)
 (r:bZJc w yr rE zz rA)
 (y4:0≤ 4-R+T∨0≤ -8+R-T)
 (c3:bZAi rA)
 (e3:bZGY k z)
 (n:bZHV yy g rA)
 (P:bZH i)
 (w8:bZM2 l a o g)
 (B8:bZF7 yy g xr rA rE)
 (r0:bZPP l a o g)
 (j5:bZEo yy g rA)
 (C8:bZJ2 k z)
 (x9:bZHG R T)
 (p2:0≤ -R+T+xr-rE∨0≤ -4+R-T-xr+rE)
 (n9:bZJY yy g rA)
 (l0:bZEG yy g xr rA rE)
 (C3:bZMK yy R T g uu rA rB rE)
 (D4:bZHu yy R T g zz rA)
 (x7:0≤ 4-R+T+xr-rE∨0≤ -8+R-T-xr+rE)
 (old62:bZGR k l s a d o z i yy R H T v w)
 (score61:bZGB k l s a d o z i yy R H v w)
 (score62:0≤ 12*k-17*s+6*a-d+7*o-11*z+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w)
 (ubc:bZC a e i m k z)
 (ud9:0≤ 1+o)
 (ub3:0≤ 1-i)
 (ubn:0≤ 1-b)
 (ubd:bZs b i)
 (uh5:bZEu rE)
 (plusboost63:bZo b m k i)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plusintD:bZEt d)
 (udJ:bZFG k s a d o z i b yy H v)
 (plusumn:0≤ -uu-4∨0≤ uu):
 0≤9*k-3*l-9*s+4*a+6*d-3*z+38*i-8*b+8*yy-3*R+9*H+4*v+6*w:=by
 by_contra! bad62;obtain e3|e3:=e3;linarith only[C,d0,e3,e4,ub3];rcases r with r|r;obtain w8|w8:=w8;rcases n with n|n;obtain p2|p2:=p2;rcases y with y|y;obtain b2|b2:=b2;rcases W with W|W;linarith only[B,M,Q,W,a6,b2,bad62,d5,e3,e5,f6,g5,g7,h,p2,ubn,udJ,q,r,w8,y];obtain ubd|ubd:=ubd;obtain uh5|uh5:=uh5;linarith only[B,C,W,b2,b5,bad62,d0,f6,g0,g5,h,j2,ubd,uh5,udJ,r,score61,w8,x];linarith only[I,M,Q,W,a6,b2,b9,bad62,d3,d5,f6,g5,h,j2,p2,ubd,uh5,r,score61,score62,x,y];linarith only[B,C,I,J,M,Q,S,W,a6,b2,bad62,d5,e3,f6,g5,h,n,p2,ubn,ubd,r,x,y];linarith only[E,S,b2,n];linarith only[B,E,F,I,J,S,a6,b5,b9,bad62,d5,e3,e4,f6,h,n,ubn,udJ,w8,y];obtain b2|b2:=b2;rcases plusumn with plusumn|plusumn;obtain ubd|ubd:=ubd;linarith only[B,I,L,Q,a3,a6,b2,b5,bad62,c0,d3,d5,e5,g0,g5,h,p2,ubd,plusumn,q,r];linarith only[B,I,L,Q,a3,a6,b2,b5,bad62,c0,d5,e5,g5,h,j2,p2,ubn,ubd,plusumn,r,score61];rcases y with y|y;rcases Xh with Xh|Xh|Xh;linarith only[B,I,Xh,a3,a5,b2,b5,c0,e3,h,p2,plusumn,q,w8,y];linarith only[B,I,S,Xh,a3,a5,c0,e3,n,p2,plusumn,q,w8];rcases P with P|P;rcases W with W|W;linarith only[B,L,P,W,a3,a5,b2,b5,c0,g5,h,p2,plusumn,w8,y];linarith only[B,P,W,a3,a5,b2,b5,bad62,c0,d0,e5,g0,g5,g7,h,p2,plusumn,q,r,w8,x,y]
 rcases W with W|W;linarith only[B,I,W,a3,a5,b2,c0,e3,g5,h,p2,plusumn,w8,y];obtain plusboost63|plusboost63|plusboost63|plusboost63:=plusboost63;linarith only[ubn,plusboost63];linarith only[B,I,P,Xh,a3,a5,b2,b5,b9,bad62,c0,e3,g7,j2,p,p2,plusboost63,plusumn,score61];linarith only[B,I,J,P,S,W,Xh,a3,a5,b2,b5,b9,bad62,c0,e3,e5,n,p2,ubn,plusboost63,plusumn,w8,x];obtain ubc|ubc|ubc|ubc:=ubc;linarith only[B,I,P,W,Xh,a3,a5,b1,b2,bad62,c0,e3,e5,h,p2,ubc,ubn,plusumn,r,score61,w8,y];linarith only[B,I,J,P,S,W,Xh,a3,a5,b2,b5,b9,bad62,c0,e3,e5,n,p2,ubc,ubn,plusumn,w8,x];obtain x7|x7:=x7;obtain uh5|uh5:=uh5;linarith only[B,I,J,L,P,S,a5,a6,b2,b5,bad62,c0,g0,h,n,p2,ubn,uh5,plusumn,r,score61,w8];linarith only[B,I,J,M,P,S,W,Xh,a5,b1,b2,b9,bad62,e5,g5,j2,n,ubc,ubn,uh5,plusumn,w8,x7];linarith only[B,I,J,P,S,W,a3,a5,b2,b5,bad62,c0,e5,g0,g5,h,n,ubn,plusumn,r,score61,w8,x,x7];linarith only[d0,ubc,plusboost63,x];linarith only[B,F,I,S,a3,a5,c0,e3,h,n,p2,plusumn,w8,y];linarith only[E,S,b2,n];obtain B8|B8:=B8;obtain p2|p2:=p2;obtain j5|j5:=j5;rcases y with y|y;linarith only[B,B8,I,Q,V,a2,a6,b5,b9,bad62,d5,e3,e4,f6,h,j5,p2,ubn,udJ,t,w8,y];linarith only[B,B8,F,I,V,a2,a3,a6,bad62,c0,d5,e3,e4,h,j5,p,ub3,udJ,r,t,w8,y]
 rcases Xh with Xh|Xh|Xh;linarith only[Xh,b5,j5,ud9,q,s2,t,w8];linarith only[B,C,I,V,Xh,b5,b9,bad62,f6,j5,p,ud9,ubn,udJ,q,s2,t,w8];linarith only[B,B8,I,L,Xh,a3,b5,b9,bad62,c0,c4,h,j5,p,p2,ubn,plush1,udJ,q,r,s2,t];rcases plusumn with plusumn|plusumn;obtain d4|d4:=d4;rcases P with P|P;linarith only[B,L,P,Q,a2,a3,b5,bad62,c0,d0,d4,g5,g7,h,udJ,plusumn,q,r,score61,w8];obtain y4|y4:=y4;linarith only[B,I,L,P,Q,a2,a3,a6,bad62,c0,d4,e3,g7,h,old62,ubn,udJ,plusumn,r,y4];linarith only[B,I,J,L,a3,b5,bad62,c0,d4,g0,g7,h,p,ubn,q,r,t,w8,y4];linarith only[B,B8,I,L,Q,a3,a6,b5,bad62,c0,c4,d4,g5,g7,h,j2,ubn,plush1,udJ,plusumn,r,s2,t];rcases y with y|y;obtain j5|j5:=j5;linarith only[B,B8,I,a3,c0,e3,h,j5,plusumn,w8,y];rcases Xh with Xh|Xh|Xh;linarith only[Xh,b5,j5,ud9,q,s2,t,w8];linarith only[B,I,L,Q,V,Xh,a2,a3,b5,b9,bad62,c0,h,j5,p2,ud9,ubn,udJ,s2,t,w8,y];obtain x9|x9:=x9;obtain ubd|ubd:=ubd;linarith only[B,B8,I,L,V,Xh,a3,b0,bad62,c0,h,j5,p,p2,ubd,plusumn,r,s2,t,x9,y];rcases A with A|A;linarith only[A,B,I,L,V,Xh,a2,b5,b9,bad62,e5,j5,p,ubn,ubd,q,s2,t,x9];obtain plusboost63|plusboost63|plusboost63|plusboost63:=plusboost63;linarith only[ubn,plusboost63];linarith only[B,B8,I,L,V,Xh,a3,b5,bad62,c0,c4,h,p,p2,ubd,plusboost63,plush1,plusumn,q,r,s2,t,y]
 linarith only[A,Xh,h,j5,ud9,ub3,plusboost63,plusumn,q,s2,t,w8,x9,y];linarith only[A,B,B8,I,V,Xh,a3,a5,bad62,c0,h,j5,p,p2,ubn,ubd,plusboost63,plusumn,r,s2,t,x9,y];obtain x7|x7:=x7;obtain ubd|ubd:=ubd;linarith only[B,B8,I,L,M,V,Xh,b5,b9,bad62,c4,d3,h,p,ubd,plush1,q,r,s2,t,x7,x9];linarith only[B,B8,I,L,M,V,Xh,b5,b9,bad62,c4,h,p,ubn,ubd,plush1,q,r,s2,t,x7,x9];obtain ubd|ubd:=ubd;linarith only[B,B8,I,L,V,Xh,a3,b5,bad62,c0,c4,d3,h,p,ubd,plush1,plusumn,q,r,s2,t,x7,y];linarith only[B,B8,I,L,V,Xh,a3,b5,bad62,c0,c4,h,p,ubn,ubd,plush1,plusumn,q,r,s2,t,x7,y];linarith only[B,F,I,L,a3,a5,b5,c0,e3,h,p2,ud9,ub3,plusumn,t,w8,y];obtain uh5|uh5:=uh5;obtain ubd|ubd:=ubd;rcases y with y|y;rcases A with A|A;linarith only[A,B,I,L,Q,a6,b5,b9,bad62,c0,c4,d3,e5,f6,h,old62,ubd,uh5,plush1,udJ,r,y];linarith only[A,B,C,I,L,Q,a6,b5,bad62,c0,c4,g0,g5,h,j2,ubd,uh5,plush1,udJ,r,score61,y];linarith only[B,C,F,I,a2,b5,bad62,c0,f6,g5,g7,h,ubd,uh5,plush1,udJ,r,score61,t,w8,y];rcases y with y|y;rcases plusintD with plusintD|plusintD;linarith only[B,I,L,Q,b5,bad62,c0,c4,e3,g7,h,p,ubn,ubd,uh5,plush1,plusintD,udJ,r,y]
 obtain plusboost63|plusboost63|plusboost63|plusboost63:=plusboost63;linarith only[ubn,plusboost63];linarith only[B,I,L,Q,b5,b9,bad62,c0,c4,g0,g7,h,j2,p,ubd,uh5,plusboost63,plush1,r,score61,y];linarith only[B,I,a2,a6,bad62,e3,e5,f6,g7,h,ubn,ubd,uh5,plusboost63,plusintD,r,score61,w8];obtain p2|p2:=p2;rcases A with A|A;linarith only[A,B,I,L,M,Q,a6,b9,bad62,c4,f6,h,j3,old62,p,p2,ubn,ubd,plusboost63,plush1,r,y];linarith only[A,B,I,Q,a6,b5,bad62,c0,c4,e5,g0,h,p2,ubn,ubd,uh5,plusboost63,plush1,udJ,r,score61,y];linarith only[B,I,J,L,Q,b5,b9,bad62,c0,c4,h,j2,old62,p,p2,ubn,ubd,uh5,plush1,r,t,y];linarith only[B,C,F,I,bad62,c0,e3,f6,g7,h,ubn,ubd,uh5,plush1,udJ,q,r,score61,t,w8,y];obtain ubd|ubd:=ubd;rcases Xh with Xh|Xh|Xh;linarith only[B8,C,I,M,Xh,a2,b5,b9,bad62,d3,f6,g7,n,ubd,uh5,udJ,q,score61];linarith only[B8,C,M,Xh,a2,b9,bad62,d3,d5,f6,g7,h1,n,ubd,uh5,udJ,q,score61,t,w8];rcases plusintD with plusintD|plusintD;linarith only[B,I,L,Xh,a2,a3,b5,b9,bad62,c0,c4,g7,h,j2,p,ubd,plush1,plusintD,r,score61];obtain r0|r0:=r0;rcases P with P|P;rcases A with A|A;linarith only[A,P,b5,e5,r0];obtain p2|p2:=p2;obtain C3|C3:=C3;obtain j5|j5:=j5
 linarith only[A,C3,P,Q,b5,d5,e5,h9,j5,uh5,r0];linarith only[B,B8,C3,I,Q,Xh,b5,b9,bad62,c0,c4,d3,g7,h9,j5,p,p2,ubd,uh5,plush1,q,s2,t];obtain j5|j5:=j5;obtain b2|b2:=b2;rcases W with W|W;linarith only[A,P,W,b2,b5,d5,e5,g5,r0];linarith only[A,P,W,b2,b5,e5,g5,r0,x];rcases W with W|W;obtain l0|l0:=l0;obtain c3|c3:=c3;linarith only[A,C3,I,M,W,Xh,a5,a6,b2,b5,bad62,c3,c6,d5,e5,g5,g7,j5,p2,ubd,uh5,q,r0];linarith only[A,B,C,M,Xh,a2,b5,b9,bad62,c3,c4,d3,h1,j5,l0,p2,ubd,uh5,plush1,plusintD,q,t];linarith only[A,B,M,S,W,Xh,a3,b2,bad62,c4,d3,e5,g5,g7,h,h1,l0,n,p2,ubd,plush1,q,r];obtain c3|c3:=c3;linarith only[A,C3,I,M,W,Xh,a5,a6,b2,b5,bad62,c3,c6,d5,e5,g0,g5,j5,p2,ubd,uh5,q,r0,x];obtain l0|l0:=l0;linarith only[A,B,C,M,Xh,a2,b5,b9,bad62,c3,c4,d3,h1,j5,l0,p2,ubd,uh5,plush1,plusintD,q,t];linarith only[A,I,M,S,W,Xh,b2,b5,b9,bad62,c4,d3,g5,g7,h,l0,n,p2,ubd,uh5,plush1,q,r,x];linarith only[B,C3,I,Xh,a3,a5,b5,b9,bad62,c0,c4,c6,d3,g0,g7,h,j5,p,p2,ubd,plush1,q,r];obtain y4|y4:=y4;linarith only[A,B,L,P,Xh,a3,b5,c0,e5,p2,q,r0,y4];obtain d4|d4:=d4;linarith only[A,B,L,P,Xh,b5,c0,d4,e5,h,q,r0,y4];rcases W with W|W;obtain j5|j5:=j5;obtain l0|l0:=l0;linarith only[B,L,P,a3,b5,c0,d4,h,j5,l0,p2,r0];linarith only[B,I,L,W,Xh,a3,b5,b9,bad62,c0,c4,d3,d4,h,l0,n,p,ubd,plush1,q]
 linarith only[B,B8,I,L,W,Xh,a3,b5,b9,bad62,c0,c4,d3,d4,h,j5,p,ubd,plush1,q];obtain j5|j5:=j5;obtain l0|l0:=l0;linarith only[B,L,P,a3,b5,c0,d4,h,j5,l0,p2,r0];obtain b2|b2:=b2;linarith only[A,L,M,W,a6,b2,b5,bad62,d3,d4,g5,h,l0,n,p2,ubd,uh5,udJ,r,r0,score62,x];linarith only[A,I,L,M,S,W,a6,b2,b5,bad62,d3,d4,g5,h,j5,l0,old62,p2,ubd,uh5,r,score62,x];rcases plusumn with plusumn|plusumn;linarith only[A,B,B8,I,L,Q,W,a3,a6,b5,b9,bad62,c0,c4,d4,g5,h,j2,j5,ubd,plush1,udJ,plusumn,x];obtain b2|b2:=b2;linarith only[b2,j5,s2,t];obtain c3|c3:=c3;linarith only[A,B8,I,L,M,V,W,Xh,a5,b2,b5,bad62,c3,c4,d3,d4,g5,h,j5,ubd,uh5,plush1,plusumn,r,x];obtain C8|C8:=C8;linarith only[B,C8,L,V,Xh,a3,b5,bad62,c0,c3,c4,d3,h,j5,p,ubd,plush1,q,r,t];obtain l0|l0:=l0;obtain D4|D4:=D4;linarith only[B,D4,I,L,V,Xh,a3,b5,b9,bad62,c0,c3,c4,d3,d4,h,l0,p,ubd,plush1,q,t];obtain n9|n9:=n9;obtain ubc|ubc|ubc|ubc:=ubc;linarith only[B,C8,W,Xh,a5,b0,b1,b9,bad62,d4,e5,g5,h,h1,ubc,ubd,udJ,plusumn,r0,score62];linarith only[B,B8,C8,I,M,W,Xh,b0,b9,bad62,e5,g5,h,j5,ubc,ubd,udJ,r,r0,score62,x,y4];linarith only[A,B,I,L,V,Xh,a3,a5,b1,b9,bad62,c0,c3,c4,d3,d4,h,j5,l0,p,ubc,ubd,plush1,plusumn,t]
 linarith only[A,B,C,C8,D4,F,J,L,S,Xh,a3,b9,bad62,c0,d3,d4,h,l0,n9,p,ubc,ubd,t,x];linarith only[B,B8,D4,F,I,L,Xh,a3,a5,b5,b9,bad62,c0,c3,d3,d4,h,n9,p,ubd,plush1,plusumn,t];linarith only[A,I,J,M,S,W,Xh,a5,b2,b5,bad62,c4,d3,d4,g0,g5,h,j5,l0,ubd,uh5,plush1,plusumn,r,x];linarith only[B,I,L,P,Xh,a3,b5,b9,bad62,c0,c4,g0,g7,h,j2,p,ubd,plush1,r,score61];rcases plusumn with plusumn|plusumn;linarith only[B,B8,G,L,M,Q,Xh,a2,a3,a6,bad62,d3,h,n,old62,ubd,udJ,plusumn,r,r0,score62];obtain C3|C3:=C3;obtain j5|j5:=j5;linarith only[B8,C3,M,Q,a6,bad62,d3,d5,e5,f6,g7,h,h1,h9,j5,ubd,uh5,plusintD,udJ,q,r,w8];linarith only[B,B8,C3,M,Q,b0,b9,bad62,c4,d3,g0,h,h9,j2,j5,ubd,uh5,plush1,udJ,r,r0,s2,t];obtain p2|p2:=p2;rcases W with W|W;linarith only[B,C,C3,L,M,W,Xh,a3,a5,b9,bad62,c4,c6,d3,f6,h1,n,p2,ubd,plush1,udJ,q,r0];linarith only[C,C3,L,M,W,Xh,a5,b9,bad62,c4,c6,d3,f6,h1,n,p2,ubd,uh5,plush1,udJ,q,r0,score62,x];obtain c3|c3:=c3;rcases P with P|P;obtain y4|y4:=y4;obtain b2|b2:=b2;linarith only[B,I,P,Xh,a3,a5,b2,b5,bad62,c0,g0,g5,h,p2,ubd,plusumn,q,r,w8,y4];linarith only[B,B8,I,P,Xh,a3,a5,b2,b5,bad62,c0,c3,g0,g5,h,p2,ubd,plusumn,q,r,w8,y4];linarith only[B,B8,I,M,V,a3,a5,b0,b9,bad62,c3,d3,g0,h,ubd,udJ,plusumn,q,r,r0,score62,y4]
 linarith only[B,B8,C3,I,M,P,V,Xh,a5,b0,b9,bad62,c3,c6,g7,h,n,p,ubd,plusumn,r,r0,score61];obtain y4|y4:=y4;linarith only[B,I,L,V,Xh,a3,b9,bad62,c0,c3,d3,h,n,p2,ubd,plusintD,q,r,r0,t,y4];obtain x7|x7:=x7;rcases A with A|A;linarith only[A,B,L,M,Xh,b9,bad62,c3,d0,d3,e5,n,old62,ubd,uh5,udJ,r0,score62,t,x7,y4];obtain ubc|ubc|ubc|ubc:=ubc;linarith only[A,I,L,M,a5,a6,b1,b5,bad62,c4,e5,h,ubc,ubd,uh5,plush1,udJ,plusumn,r,score62,w8,x7,y4];linarith only[A,I,L,M,a5,a6,b5,bad62,c4,e5,h,old62,ubc,ubd,uh5,plush1,udJ,plusumn,r,r0,x7,y4];linarith only[A,B,L,Xh,a3,a5,b1,bad62,c0,c3,d3,h,n,p2,ubc,ubd,udJ,plusumn,q,r,r0,score62,t,y4];linarith only[A,B,C,L,M,Xh,a6,b9,bad62,c3,d3,n,old62,ubc,ubd,uh5,udJ,r0,t,x,x7,y4];linarith only[B,I,L,Xh,a3,a5,a6,b5,b9,bad62,c0,c3,d3,n,old62,ubd,udJ,plusumn,r0,t,x7];obtain C3|C3:=C3;obtain j5|j5:=j5;linarith only[B8,C3,M,Q,a2,a6,b0,bad62,d5,e5,f6,g7,h,h9,j5,p,ubn,ubd,uh5,r,score61,w8];linarith only[B,B8,C3,I,Q,b5,b9,bad62,c0,c4,g7,h,h9,j5,p,ubn,ubd,uh5,plush1,q,r,s2,t];rcases Xh with Xh|Xh|Xh;linarith only[B,B8,C,C3,I,M,V,Xh,a2,a5,b9,bad62,c6,e3,f6,n,ubn,ubd,udJ,q,t,w8];linarith only[B,B8,C,C3,I,M,Xh,a2,a5,b9,bad62,c6,f6,n,p,ubn,ubd,uh5,q,score61,t,w8]
 obtain plusboost63|plusboost63|plusboost63|plusboost63:=plusboost63;linarith only[ubn,plusboost63];linarith only[B,I,L,Xh,a3,b5,b9,bad62,c0,c4,g0,g7,h,j2,p,ubd,plusboost63,plush1,r,score61];linarith only[B8,C3,I,J,L,M,Xh,a5,a6,b5,bad62,c6,e3,e5,f6,n,p,ub3,ubn,uh5,plusboost63,t,w8];obtain ubc|ubc|ubc|ubc:=ubc;linarith only[B,B8,C3,G,M,Xh,a2,a5,a6,b1,bad62,c6,e5,f6,n,ubc,ubn,ubd,uh5,plusboost63,udJ,score62,w8];linarith only[B8,C3,I,J,L,M,Xh,a5,a6,b5,bad62,c6,e3,e5,f6,n,p,ubc,ub3,ubn,uh5,t,w8];rcases A with A|A;obtain r0|r0:=r0;linarith only[A,b5,e5,ub3,r0];rcases plusintD with plusintD|plusintD;linarith only[B,B8,C3,I,L,Xh,a2,a3,a5,b1,b9,bad62,c0,c4,c6,e5,n,p,ubc,ubn,ubd,plush1,plusintD,r0];rcases plusumn with plusumn|plusumn;linarith only[A,B,B8,I,J,L,M,Q,S,Xh,a3,a6,bad62,e5,h,n,old62,ubn,ubd,udJ,plusumn,r,r0];obtain c3|c3:=c3;rcases W with W|W;linarith only[A,B,B8,C3,I,L,M,V,W,Xh,a5,b9,bad62,c3,c6,e5,h,n,p,ubn,ubd,plusumn,r,r0];obtain b2|b2:=b2;linarith only[B8,I,M,V,W,Xh,a5,b2,b5,b9,bad62,c3,e5,g0,g5,j2,n,ubn,ubd,uh5,plusumn,r0,x];linarith only[B,B8,I,M,V,W,Xh,a5,b2,b5,b9,bad62,c3,e5,g0,g5,j2,ubn,ubd,uh5,plusumn,r0,x]
 obtain y4|y4:=y4;linarith only[A,B,I,L,V,Xh,b9,bad62,c3,e5,n,ubn,ubd,plusintD,q,r0,t,y4];linarith only[A,B,I,L,Xh,a5,a6,b9,bad62,c3,e5,n,old62,p,ubn,ubd,plusumn,r0,t,y4];obtain d4|d4:=d4;linarith only[A,B,B8,C3,I,V,Xh,a5,a6,b1,b5,bad62,c0,c6,d4,h,n,ubc,ubn,ubd,uh5,udJ,score62,t,w8];rcases plusumn with plusumn|plusumn;linarith only[B,E,I,L,Q,a3,b5,bad62,c0,c4,d4,g0,h,j2,old62,p,ubn,ubd,plush1,plusumn,r];rcases W with W|W;linarith only[A,B,C3,I,W,Xh,a3,a5,b1,b9,bad62,c0,c4,c6,d4,h,n,old62,p,ubc,ubn,ubd,plusboost63,plush1,plusumn];linarith only[A,B,C3,I,W,Xh,a3,a5,b1,b9,bad62,c0,c4,c6,h,n,old62,p,ubc,ubn,ubd,plusboost63,plush1,plusumn,r];linarith only[d0,ubc,plusboost63,x];obtain B8|B8:=B8;obtain p2|p2:=p2;obtain ubd|ubd:=ubd;rcases plusintD with plusintD|plusintD;linarith only[B,C,I,J,a2,a3,b5,b9,bad62,e3,e5,g7,h,p,ubd,plusintD,r,t,w8];obtain j5|j5:=j5;rcases y with y|y;linarith only[B,B8,C,E,Q,V,a2,a6,b9,bad62,e3,e4,f6,g5,h,j5,p2,ubd,udJ,score62,t,y];obtain C3|C3:=C3;linarith only[B,B8,C,C3,F,Q,V,a3,bad62,c0,d3,e4,g7,h,h1,h9,j5,ubd,plusintD,udJ,r,t,w8,y];linarith only[B,B8,C,C3,F,I,J,S,a3,a5,a6,bad62,c0,c6,e3,e4,g5,h,h1,j5,ubd,udJ,t,y]
 rcases y with y|y;linarith only[B,L,M,Q,V,b9,bad62,c4,d3,g5,g7,h,h1,j5,p2,ubd,plush1,udJ,r,s2,t,w8,y];linarith only[B,F,I,V,a2,b5,b9,bad62,d3,g7,h,j5,ubd,plusintD,q,t,y];rcases y with y|y;linarith only[B,B8,C,I,L,M,Q,V,a2,b0,b9,bad62,f6,g7,h,p2,ubn,ubd,udJ,r,t,w8,y];rcases plusintD with plusintD|plusintD;linarith only[B,F,I,J,a2,b9,bad62,e3,g7,h,p,ubn,ubd,plusintD,udJ,t,w8,y];obtain j5|j5:=j5;rcases Xh with Xh|Xh|Xh;linarith only[B,B8,C,F,I,V,Xh,a2,a3,b9,bad62,c0,e3,e4,h,ubn,ubd,plusintD,q,t,y];linarith only[B,B8,C,V,Xh,a2,a3,b0,b9,bad62,c0,e4,e5,j5,ubn,ubd,plusintD,q,t];linarith only[B,B8,C,E,V,Xh,a2,b0,b9,bad62,e4,f6,j5,p,p2,ubn,ubd,udJ,q,t];linarith only[B,C,F,I,V,a2,b9,bad62,e3,f6,g7,h,j5,ubn,ubd,plusintD,q,t,y];rcases plusumn with plusumn|plusumn;rcases y with y|y;linarith only[B,B8,J,L,Q,V,a2,a3,a6,bad62,c0,e3,g5,h,ubn,udJ,plusumn,r,score62,t,w8,y];linarith only[B,B8,E,F,L,Q,V,a2,a3,a6,bad62,c0,e3,g5,h,ubn,udJ,plusumn,r,score62,t,w8,y];rcases y with y|y;obtain j5|j5:=j5;obtain x7|x7:=x7;rcases Xh with Xh|Xh|Xh;linarith only[B,B8,C,Q,V,Xh,a2,a3,b9,bad62,c0,e3,e4,g5,h,j5,udJ,r,t,w8,x7,y];linarith only[B,B8,C,L,Q,V,Xh,a2,a3,bad62,c0,e4,g5,h,j5,ubn,udJ,r,t,x7,y]
 linarith only[B,B8,C,E,L,V,Xh,a3,bad62,c0,e4,g5,h,j5,ubn,udJ,plusumn,q,r,t,x7,y];rcases Xh with Xh|Xh|Xh;linarith only[B,C,I,J,L,Q,Xh,a3,bad62,c0,e3,e4,g5,h,udJ,plusumn,r,t,x7,y];linarith only[B,C,I,J,L,Q,Xh,a3,bad62,c0,e3,e4,g5,h,h1,ubn,udJ,plusumn,r,t,x7,y];linarith only[B,B8,I,L,V,Xh,a3,b5,bad62,c0,g0,h,j5,ubn,udJ,plusumn,q,r,s2,t,x7,y];linarith only[B,J,L,Q,V,a3,b5,b9,bad62,d0,g5,g7,h,j5,ubn,udJ,r,t,w8,y];obtain j5|j5:=j5;obtain c3|c3:=c3;rcases Xh with Xh|Xh|Xh;linarith only[B,B8,C,F,V,Xh,a3,a5,bad62,c0,c3,e3,e4,g5,h,j5,p2,udJ,plusumn,r,t,w8,y];linarith only[B,B8,C,L,V,Xh,a3,a5,bad62,c0,c3,e4,g5,h,j5,p2,ubn,udJ,plusumn,q,r,t];linarith only[B,B8,C,F,L,V,Xh,a3,a5,b9,bad62,c0,c3,e4,g5,h,j5,ubn,udJ,plusumn,r,t,y];rcases plusintD with plusintD|plusintD;linarith only[B,F,I,J,S,a2,a6,b9,bad62,e3,h,j5,p,ub3,plusintD,udJ,t,w8,y];obtain C3|C3:=C3;linarith only[B,B8,C,C3,F,I,Q,V,a2,a6,bad62,c0,c3,e3,e4,h,h9,j5,ubn,plusintD,udJ,r,t,y];rcases Xh with Xh|Xh|Xh;linarith only[B,B8,C,C3,F,J,S,Xh,a3,a5,bad62,c0,c6,e3,e4,g5,h,h1,j5,udJ,t,y];linarith only[B,B8,C,C3,J,L,S,Xh,a2,a3,a5,bad62,c0,c6,e4,g5,j5,p2,ubn,udJ,q,t];linarith only[B,B8,C,C3,F,I,J,L,V,Xh,a3,a5,bad62,c0,c6,e3,e4,g5,h,ubn,udJ,plusumn,q,t,y]
 linarith only[B,F,I,L,V,a2,a3,b9,bad62,c0,e3,g7,h,h1,j5,p2,ubn,udJ,q,t,y];rcases n with n|n;rcases y with y|y;obtain p2|p2:=p2;obtain ubd|ubd:=ubd;linarith only[B,C,J,M,Q,S,b9,bad62,d3,f6,g0,g7,h,j2,n,p2,ubd,udJ,r,score61,score62,w8,y];linarith only[B,C,I,J,M,Q,S,a6,b0,b9,bad62,f6,h,j2,n,old62,p2,ubn,ubd,udJ,r,w8,y];rcases plusumn with plusumn|plusumn;linarith only[B,C,J,L,Q,S,a2,a3,a6,bad62,e3,e4,g5,h,n,ubn,udJ,plusumn,q,r,w8,y];obtain ubd|ubd:=ubd;rcases Xh with Xh|Xh|Xh;linarith only[B,C,E,I,J,L,S,Xh,a3,b9,bad62,c0,d3,e4,h,n,p2,ubd,udJ,q,r,w8];linarith only[B,C,E,J,L,S,Xh,a3,a5,b9,bad62,c0,e4,g5,n,p2,ubd,udJ,plusumn,q];linarith only[B,E,I,J,L,S,Xh,a3,b9,bad62,c0,d3,h,n,p2,ubd,udJ,q,r,score62,w8];obtain x7|x7:=x7;linarith only[B,C,E,J,L,M,Q,S,a3,b0,b9,bad62,e4,h,j2,n,p,ubn,ubd,r,w8,x7,y];linarith only[B,E,I,J,L,S,a3,a5,b9,bad62,c0,e3,g0,h,n,p,ubn,ubd,plusumn,r,w8,x7];linarith only[B,C,E,F,J,S,a2,a6,b9,bad62,e3,e4,f6,g5,h,n,ubn,udJ,w8,y];obtain ubd|ubd:=ubd;rcases plusintD with plusintD|plusintD;linarith only[B,B8,I,J,M,S,a2,b5,b9,bad62,e3,g7,h,p,ubd,plusintD,udJ,r,w8];obtain c3|c3:=c3;linarith only[B,B8,C,G,I,M,V,b9,bad62,c3,d3,f6,g0,g5,h,h1,n,ubd,udJ,r,w8]
 obtain C3|C3:=C3;linarith only[B,B8,C3,M,Q,a2,b9,bad62,c3,c4,d3,g7,h,h1,h9,j3,ubd,plush1,udJ,q,r,t,w8];rcases Xh with Xh|Xh|Xh;linarith only[B8,C,C3,J,M,S,Xh,a2,a5,b5,bad62,c6,d3,f6,g5,g7,h1,n,ubd,udJ,q];linarith only[B,B8,C,C3,J,M,S,Xh,a5,bad62,c6,d3,f6,h1,n,ubd,plusintD,udJ,q,score61,t];linarith only[B,C3,L,V,Xh,a3,a5,b9,bad62,c0,c3,c4,c6,d3,h,n,ubd,plush1,udJ,q,r,score62,t,w8];rcases y with y|y;linarith only[B,B8,J,L,M,Q,S,a6,b0,b9,bad62,c4,h,n,ubn,ubd,plush1,udJ,r,score62,t,w8,y];obtain c3|c3:=c3;linarith only[B,B8,C,I,M,V,b0,b9,bad62,c3,e4,g0,h,j2,n,ubn,ubd,udJ,r,t,w8];rcases plusintD with plusintD|plusintD;linarith only[B,B8,F,I,J,M,S,a2,b9,bad62,e3,g7,h,j3,p,ub3,plusintD,udJ,r,w8,y];obtain C3|C3:=C3;linarith only[B,B8,C,C3,F,M,Q,a2,b0,b9,bad62,c3,f6,g7,h,h9,j3,ubn,ubd,plush1,plusintD,r,t,y];linarith only[B,B8,C,C3,F,I,J,M,S,a5,a6,b0,b9,bad62,c6,f6,h,n,ubn,ubd,plusintD,t,w8,y];rcases n with n|n;linarith only[B,C,F,S,a2,a6,bad62,d5,e3,e4,g5,g7,h,n,ubn,udJ,q,r];obtain c3|c3:=c3;linarith only[B,F,I,a2,a6,bad62,c3,e3,g5,g7,h,h1,ubn,udJ,q,r,t];obtain B8|B8:=B8;obtain C3|C3:=C3;rcases y with y|y;obtain ubd|ubd:=ubd;linarith only[B,F,I,L,Q,V,a2,a6,b5,bad62,e3,h,n,p,ubd,udJ,r,t,y]
 rcases Xh with Xh|Xh|Xh;linarith only[B,C,F,I,L,Q,V,Xh,a2,bad62,e3,e4,h,n,p,ubn,ubd,r,t,y];linarith only[B,B8,C,C3,I,L,Q,V,Xh,a2,b9,bad62,c0,c3,e3,e4,h,h9,p,ubn,ubd,udJ,t,y];linarith only[B,F,I,L,Xh,a2,a6,b5,bad62,c3,h,n,old62,ubn,ubd,udJ,r,t];obtain j5|j5:=j5;rcases Xh with Xh|Xh|Xh;linarith only[B,B8,C,C3,F,J,Q,V,Xh,a2,bad62,c0,e3,e4,h,h1,h9,j5,udJ,r,t,y];linarith only[B,B8,C,C3,F,Q,V,Xh,a2,bad62,c0,c3,d3,e4,g7,h,h9,j5,p,ubn,udJ,q,r,t];linarith only[B,B8,C3,F,I,L,Q,V,Xh,a2,bad62,c0,c3,e3,h,h9,n,p,ubn,udJ,q,r,t,y];linarith only[B,F,I,J,a2,b5,b9,bad62,e3,g5,g7,h,j5,ubn,udJ,q,r,t,y];obtain x7|x7:=x7;rcases y with y|y;linarith only[B,B8,C3,F,I,L,Q,V,a2,a3,a6,b5,bad62,c0,c6,g5,h,ubn,udJ,r,t,x7,y];obtain j5|j5:=j5;rcases Xh with Xh|Xh|Xh;linarith only[B,B8,C,C3,F,J,S,Xh,a3,a5,bad62,c0,c6,e3,e4,g5,h,h1,j5,udJ,t,y];linarith only[B,B8,C,C3,J,S,Xh,a2,a3,a5,bad62,c0,c6,d3,e4,g5,g7,j5,ubn,udJ,q,t];linarith only[B,B8,C3,I,L,V,Xh,a2,a3,a5,b5,bad62,c0,c3,c6,e3,j5,ubn,udJ,q,t,x7];linarith only[B,C,C3,F,I,J,S,a3,a5,b5,bad62,c6,f6,g5,g7,h,j5,ubn,udJ,q,r,t,y];rcases y with y|y;obtain ubd|ubd:=ubd;linarith only[B,C3,F,I,J,L,Q,a2,a3,a6,b5,bad62,c6,h,n,old62,p,ubd,udJ,r,t,y]
 rcases Xh with Xh|Xh|Xh;linarith only[B,C3,I,J,L,Q,Xh,a2,a3,bad62,c6,e3,h,n,old62,ubn,ubd,udJ,q,t,y];linarith only[B,C3,I,J,L,Q,V,Xh,a2,a3,bad62,c0,c6,e3,h,n,ubn,ubd,udJ,q,t,x7,y];linarith only[B,F,I,L,Xh,a2,a6,b5,bad62,c3,h,n,old62,ubn,ubd,udJ,r,t];linarith only[B,C,C3,F,I,L,S,a3,a5,bad62,c0,c6,e3,e4,g5,g7,h,h1,n,ubn,udJ,score62,t,x7,y];obtain C3|C3:=C3;rcases A with A|A;linarith only[A,B8,C3,F,I,M,Q,a2,b5,bad62,c3,e5,g7,h,h9,j3,n,p,ubn,plush1,udJ,q,r,t];linarith only[A,B,B8,C3,F,I,M,Q,a2,b5,bad62,c3,e5,g7,h,h9,j3,p,ubn,plush1,udJ,q,r,t];obtain uh5|uh5:=uh5;obtain w8|w8:=w8;rcases Xh with Xh|Xh|Xh;linarith only[B,C3,I,V,Xh,a2,a5,b5,bad62,c3,c6,e3,n,uh5,udJ,q,score61,t,w8];linarith only[B,C,C3,I,Xh,a2,a5,bad62,c0,c4,c6,e3,f6,n,ub3,ubn,uh5,plush1,udJ,q,score61,t,w8];linarith only[B,B8,F,I,L,Xh,a2,a6,b5,bad62,c0,c3,h,n,old62,ubn,uh5,plush1,udJ,q,r,t];obtain b2|b2:=b2;linarith only[b2,c3,n,t];obtain ubd|ubd:=ubd;rcases y with y|y;linarith only[B,C3,F,L,Q,S,b5,bad62,c6,d0,g5,h,j2,n,ubd,uh5,udJ,r,score62,t,w8,y];linarith only[B,C,C3,F,I,J,S,a5,b2,b5,bad62,c6,e3,f6,g0,g5,h,n,ubd,uh5,udJ,score61,y]
 linarith only[B,C3,F,I,S,a5,b2,bad62,c6,e3,g0,g5,h,j2,n,ubn,ubd,uh5,r,score61,w8];obtain w8|w8:=w8;rcases Xh with Xh|Xh|Xh;linarith only[B8,C,C3,I,M,V,Xh,a2,a3,a5,b5,bad62,c3,c6,e3,f6,n,udJ,q,score61,t,w8];linarith only[B,B8,C,C3,I,M,V,Xh,a2,a5,b5,bad62,c3,c6,f6,h,n,p,ubn,plush1,q,r,t,w8];obtain d4|d4:=d4;linarith only[B,C3,I,L,V,Xh,a2,a3,a5,b5,bad62,c0,c3,c6,d4,h,n,p,ubn,q,t,w8];linarith only[B,B8,F,I,L,Xh,a2,a3,b5,bad62,c0,c3,d4,h,n,old62,ubn,plush1,udJ,q,r,t];obtain ubd|ubd:=ubd;rcases Xh with Xh|Xh|Xh;linarith only[B8,C,F,I,M,S,Xh,a2,a6,b9,bad62,d3,f6,h,n,ubd,uh5,udJ,q,r,score61,w8];linarith only[B,B8,C,M,Xh,a2,b9,bad62,d3,f6,g7,h1,n,ubd,uh5,udJ,q,score61,t];linarith only[B,B8,C3,F,L,M,V,Xh,a2,a5,b9,bad62,c3,c6,d3,h,h1,n,ubd,udJ,q,r,t,w8];linarith only[B,B8,C,F,M,S,a2,a6,b0,bad62,f6,h,j2,n,p,ubn,ubd,uh5,r,score61,t,w8]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uD2p (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:umA .ha false (k+4*H) o l a g yy R T v fee):
 0≤9*k-3*l-9*s+4*a+6*d-3*(a%2)+38*i-8*b+8*yy-3*R+9*H+4*v+6*w:=by
 have old62:=row_i r pr
 simp only[grade] at old62
 have score61:=uAHr r pr
 have score62:=row62i r pr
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
 have r15:=r.data.second_source
 have r17:=r.data.denominator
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
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 have prev67:=r67haX r pr det0
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 have _m0 : (R+3*T) % 4 = 0 := by clear * - ex ey je na nb nc nd ne nf op we; omega
 refine uDwX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf nl;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - pd;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nl;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf nh;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - _m0;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - _m0;omega
 ·clear * - old62;omega
 ·simp only[ue7] at score61;linarith only[score61]
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - ;omega
 ·clear * - prev67;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionHaXAlt71

section ProofsCompanionHaX71
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
private abbrev jD:=ubO.jD
private abbrev WD:=Proof.step
private abbrev WS:=Proof.sum
private abbrev JA:=(jD 1480589 0xc1873ff96ae6fcfebdde9acb812001f0140f17bf00c1821ac0523c5cb782)
private abbrev JB:=(jD 399237 0x1673f0ce60f08)
private abbrev JC:=(jD 1573773 0x577848eaee3e7877831e9be41bc06753f35de19049e4b57f286364fc89e8)
private abbrev JD:=(jD 1749906 0x2618327ac61bbc3194c354ee4ca4077cc31ac600fcd894c334c2b06797c5c98d508209dc930f4a8ba)
private abbrev JE:=(jD 1745806 0x20cf1d5da7059e419821ecc785be778187d1c2e700be4198833c9e2e93f557bcb9eb2a7a)
private abbrev JF:=(jD 1472399 0x816da6fdf907a69bfad7c20dbd41cb80c2144ce146ac153005e028660f081a7b82)
private abbrev JG:=(jD 1880975 0xb41c73f2476243ad07093cc3818766e181d8b4192d06d6839f3a506c41ba42b3b41e98e7a)
private abbrev JH:=(wVD 0x19f1abe981175dc42fbe087c191b586041f780579626c6e8b7391cc919624d4984326fd632)
private abbrev JI:=(jD 1074064 0x1d6393acc2ff4c1f782011dd20c07fe632807f4c1d66b18d98549075752)
private abbrev JJ:=(wQd 0x3cc26f47c0e7a3c3afc4fd05de492a04dc8f289ec4d538ca9275ce36cfb00fcbb53fa)
private abbrev JK:=(WD 50 (WD 44 (jD 1745808 0x18b833fa741e3b16655fdb4fc2bf01c0a7b16267807731554f125bc193e244fa563bc5c94f2) JJ) JD)
private abbrev JL:=(waB 0x165c72f3d64b858e3ac3ef2c9f530e0839e5f803f45e5f31c8758b2e50b9c8e4cbdec0c3a7c933a)
private abbrev JM:=(jD 1471375 0x4a6243b6b80bf28e0f7e3031e81e5ba1b5936b464a290f7945f335b6bd3c7a)
private abbrev JN:=(jD 2008977 0x1bdf80c2fc5360f9848ef7f829c9f57c33bc08c2fd4e17f86ebc08c2fc360a022380215384154f085b831fff82)
private abbrev JO:=(jD 1880978 0x107c232980fe505c32f282e033da6b0adc68814f282e682aa25058eb414682a3790234e929b1cb3453e8fffa)
private abbrev JP:=(wES 0x408a249256)
private abbrev JQ:=(jD 1885067 0x1bbf99cf6221b5c79c0bbb18a0b1804f93f2f63ea2dc40dd15fd9bb7a)
private abbrev JR:=(WD 332 JQ (jD 1881364 0xbd5df97d7ab84efe2b660cf90bf90b710ff0c6083b0c9ebaf4b820fc9ebcc208a4f5c6833c73d4fc5618fb2c9c8387c54c8e5216e4))
private abbrev JS:=(jD 2286481 0x5809c33fddf41ebac04e17f9b8e03118ac04f4c47028f19b8c0264b013b2c04ed311e56027136db1045ee9b7750a7fa)
private abbrev JT:=(jD 2020242 0x10af022e495078f0af18578047d6f70adc516057d45dce80d197a01c5642b926449f2be00fc580a47633a5094defa)
private abbrev JU:=(jD 2098325 0x50d7d510b2510b0c5e506e0bfe89fc24f84abc34c580dd4822f00cf204e912bf3001c14a1af0513f128b9350d73a0df05e81032bd434c54a1255)
private abbrev JV:=(jD 1181326 0x1a3bf4622ffd1fa23bc9209fc10088d11f2a276c370834517760c7c0)
private abbrev JW:=(jD 1180815 0x68c17fe8ef4619bf4615bc460bfc9227f100a345f2a9db3708d1577631f0)
private abbrev JX:=(wBm 0x6deb5b1f3cf53f0d7f93f0bbf070b3c8243eb9920a1a9f80a7c27219b78e1fc00e03e8a421f38450e2)
private abbrev JY:=(jD 1885841 0x3a520ca7c34fff866e2db8be15fd23305f86b938c044383fc30394e05f842b9270aa8c0a1df216ff8570fc2)
private abbrev JZ:=(jD 1746572 0x1ad065fcd6f6e78f6b6fff4975e3081b1c5d7614c704a98036fc935bc2)
private abbrev Ja:=(jD 2008212 0x40730bde2aaabfcf9570c9ff7c48e56a2a36083d19fc9572054d813519a39589561233f5ac9b13dc3277e33151b4665b2a3732)
private abbrev Jb:=(jD 1311891 0x3a91d3f25f3be217eb353a41ef82a485a852083d0b4095d0b13bc4853ea46ab47b4c29485ca412)
private abbrev Jc:=(jD 1480333 0x8976747fd17888ca600817b810a89458534808c82d1818c876082)
private abbrev Jd:=(WD 332 JQ (jD 1741971 0x1b9d9f9fb5a33e055e797885f89bd641f07be8f133c09bd9e42c84ee34cbc59e11e5c4ce24d6d132fbcf8a8af2))
private abbrev Je:=(WD 204 (jD 1311891 0xe6425782a20be39039f31ebfe217ed754f41ef832493826f49dc4b449c4ff124cf9914be015493ca652) Jd)
private abbrev Jf:=(jD 2155665 0x81ff191e4b980dfd3e7c29f305cf1fdd0861b041f4f99e96f08a3a653e4b64f8503fe1fd68020d2604a453e79118a2)
private abbrev Jg:=(wES 0x408a4ad38e)
private abbrev Jh:=(WD 199 Jg (wBG 0x232548e))
private abbrev Ji:=(jD 1882003 0x19ba6910f24f8c288b8c505f8473bfd0c7022bfe16378013f1fe36047c7c10090192e0014c0caff8371a1d6bc10de385)
private abbrev Jj:=(jD 1614993 0x563893f4c3849f18d13b8b2901ff563bb6204c39cc21984bc0b1f8b8b1a510413b8a61e55172)
private abbrev Jk:=(jD 1606546 0xb3c41fcf019e8df675f03bd31e0f7ab9237c17f23fb46fb237aa128abc7f17d1871187a69fa9efa)
private abbrev Jl:=(wa2 0x35383e3010e44feb53063efbc087e4af07bc9b93ef02bea2cdd79bef189e27dc92e945878623cbc5685e3a9c176fa)
private abbrev Jm:=(wNZ 0xb9e3afaff0b1d64dbc067ef82ff0f2df567e0978b803fdf36f2590b9e5eb95fe6dd03c6bc9bfa3f2)
private abbrev Jn:=(jD 1610774 0xc681a7969c19f90def1abb2f8c7fb6f8b3f03951609fe48f10fb4227458e1a191b43a92c9c854299098dc70a7958dd60)
private abbrev Jo:=(jD 1881110 0x527c1e7945f5371e097cd1fdfd35ee3f10fe36c0fff71f8b3f04e572e0b3e074e014ae5c7a3c345c05fcd1b8a7b38850aff09f4f196e7c164)
private abbrev Jp:=(jD 1610643 0x25dc34fd37971831fa7839741925dc1374bbc1c997dcb8c52eec9777ebe5a0ea09ee9e8cf734f0ddfa)
private abbrev Jq:=(jD 1070097 0x9b311ff04af7b81df5fdfc42ff461efca0bbeb2ada5fb4d9bbe656e53d3f8a9cea0)
private abbrev Jr:=(jD 1881110 0xa4f834f371ee517c15f9a3fbfa6bdc7e21fc6d879f8272b97053fdc7ea074e014ae5c7a3c345c05fcd1b8a7b38850aff09f4f196e7c164)
private abbrev Js:=(jD 1880976 0x87bc157225f625842fd1fe0f797f008e0dc09b80f1f7e22bd225a239569e698448cfe225e0ea7a)
private abbrev Jt:=(wVj 0x6c7854f9f8087cfd4bdf025c110c3e0f967e011e6302bf9faaca19f8ce63337869c3a3120fd046061a846053fa)
private abbrev Ju:=(jD 799883 0xea2e2c37c3f7930d1e7c17f927527161e6)
private abbrev Jv:=(WD 332 JQ (jD 131972 0x6d9dfeb))
private abbrev Jw:=(wN8 0x388daf2dd1d01fea6193ff414c31f80829f53133c291293711291851215090792a725313d0)
private abbrev Jx:=(wC6 0xea6377f25502c07f9982f7db9947863f094788107a8f140f4b7c4643463bc62c4c69d8d494c41e22a3e5622)
private abbrev Jy:=(jD 1885205 0xdd5d2effbb8c4794da1257833f498e7f7e12eb031f2950adff770d9f027057f40f01bf9316b478e07cb75e16ec6ad71cf6ec306bc4fbced1e4)
private abbrev Jz:=(wBm 0x81ee5cfb572ee7c3cfdb7c21fc7c245f04dfbb0ae7cb0e00b848be12b05742ad0953c85de020b3f784ffe2)
private abbrev J0:=(jD 1614871 0xeb188f8bc0c3fcf037fd2d717afbfe5efc0f2a2e09ff5b8fcff6118c3f1a2e36942ada4eb19629eed21585330a2fc5333cae4)
private abbrev J1:=(jD 1614739 0x782189d066d4b013fac813fd67879f1eb087c432d640a7eb3e16a22896b2cae87823b8a262d8d200fd8fe62d0)
private abbrev J2:=(jD 1745942 0x1fb81879ccf661b82bf29feff75f23e5efc0f2a2e0a7fccf9806102521f8d171d3e1c3405fce3f90ac2af84fdf1223de571dce0)
set_option maxRecDepth 19000
private def bKA:=tree85 WD (fun i=>[JA,JB,JC,JD,JE,JF,JG,JH,JI,JK,JL,JM,JN,JO,JP,JR,JS,JT,JU,JV,JW,JX,JY,JZ,Ja,Jb,Jc,Jd,Je,Jf,Jh,JJ,Ji,JQ,Jj,Jk,Jl,Jm,Jn,Jo,Jp,Jg,Jq,Jr,Js,Jt,Ju,Jv,Jw,Jx,Jy,Jz,J0,J1,J2].getD i JA) (fun i=>[((fun t=>jD (t%268435456) (t >>> 28))),(wBG),(wGm),(wQq),(wES),(wOb),(wHf),(wOR),(wOW),(wXx),(wVH),(waZ),(wXf),(wSJ),(wEJ),(wMk),(wXl),(wYA),(wIh),(wTZ),(wa2),(wFH),(wMm),(wVj),(wU8),(wSk),(wHe),(wVM),(wR8),(wLF),(wKu),(wPq),(wHg),(wFn),(wAO),(wJq),(wKQ),(wC6),(wIp),(wDz),(wNZ),(waz),(wBM),(wR5),(wOm)].getD i ((fun t=>jD (t%268435456) (t >>> 28)))) ((fun t=>jD (t%268435456) (t >>> 28))) 9 6 6
set_option maxHeartbeats 140000000 in
private theorem uDwW {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (F0:0≤ i-b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (d8:0≤ -H+e)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (d5:bZAT o g m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:bZDN a d o i)
 (t:0≤ yy)
 (b2:bZAC g yy)
 (q:0≤ -l+2*s-o)
 (h1:0≤ -d+o-z+i)
 (L:0≤ k+3*i+T)
 (e5:bZm l i m)
 (Xh:bZG s yy R T g)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (h:bZh l a o R g yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (J:0≤ 2+yy+v-g)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (g3:bZHq k l s a d o z i b yy v)
 (G:bZEK k l s a d z i b yy v)
 (j2:bZHU k s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (s2:0≤ rA)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (j3:0≤ rE)
 (a3:0≤ 2-rE)
 (c8:bZDd yy g)
 (b6:bZAB d)
 (d7:bZH d)
 (c3:bZAi rA)
 (e3:bZGY k z)
 (P:bZH i)
 (B8:bZF7 yy g xr rA rE)
 (j5:bZEo yy g rA)
 (C8:bZJ2 k z)
 (k1:bZAi rE)
 (x9:bZHG R T)
 (w6:bZGc yy g xr rA rE)
 (n9:bZJY yy g rA)
 (l0:bZEG yy g xr rA rE)
 (q1:bZK1 yy g rA)
 (r6:bZJJ yy g xr rA rE)
 (x3:0≤ 40-k-2*z∨0≤ -44+k+2*z)
 (z9:0≤ 52-k+2*a∨0≤ -56+k-2*a)
 (A0:bZPI k z)
 (D0:0≤ 12+yy-g+rA∨0≤ -16-yy+g-rA)
 (E7:bZH5 yy R T g zz rA)
 (E8:0≤ -36+l-2*a-o-2*g∨0≤ 32-l+2*a+o+2*g)
 (x7:0≤ 4-R+T+xr-rE∨0≤ -8+R-T-xr+rE)
 (z7:0≤ -4+4*yy-R+T-4*g+2*zz+4*rA∨0≤ -4*yy+R-T+4*g-2*zz-4*rA)
 (C6:bZKm k z)
 (z8:0≤ -32+l-2*a-o-2*g∨0≤ 28-l+2*a+o+2*g)
 (w9:0≤ 4+3*yy-R+T-3*g+2*zz+3*rA∨0≤ -8-3*yy+R-T+3*g-2*zz-3*rA)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (ud9:0≤ 1+o)
 (ubW:bZBY o d)
 (ub3:0≤ 1-i)
 (ubn:0≤ 1-b)
 (plusboost63:bZo b m k i)
 (udT:bZMq R)
 (ubp:bZLX d R)
 (uhI:0≤ (-2)-(v-1*g)∨0≤ (v-1*g)-(-1))
 (ufy:0≤ (3)-(d-1*g)∨0≤ (d-1*g)-(4))
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (pluspolar62:bZM o g m i a R)
 (udJ:0≤ 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v):
 0≤59*k-42*l-15*s+20*a+34*d-17*o-5*z+244*i-42*b+52*yy+26*v:=by
 by_contra! bad62
 exact IntSum67.M71.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf w) (.branch 16 (.leaf g) (.leaf e))) (.branch 19 (.branch 18 (.leaf m) (.leaf π₀)) (.branch 20 (.leaf xr) (.leaf yr)))) (.branch 25 (.branch 23 (.branch 22 (.leaf uu) (.leaf zz)) (.branch 24 (.leaf rA) (.leaf rB))) (.branch 27 (.branch 26 (.leaf rD) (.leaf rE)) (.branch 28 (.leaf rF) (.leaf fee))))))
  jFAu
  (WD 23 (jD 1201291 0xaec217f567025f4dc5ac53c9df02915f156d64f2) (WD 47 (jD 1475723 0x15dc2d7a7a15bc2cec13f99f8a9b0dfc90ac7947dee3b28) (WD 76 (wBG 0x212d198) (WD 58 (WD 24 (WD 56 (WD 53 (WD 82 (bKA 0x360b81e0ac1225c7af1c1fab9541f80781ffd2ae09dc43f087f078557158e047fabf391c1ab8c9501d7c373249e009c5eb842a8dcc4e4d52e19090563111f9d9008fdb1c6630cafd61ca63041c097002c1d1021c09fe06700dc2bb02678201067921240e5a5a2b831fb943023f68afe057913f7843e5e5e4a96e04fd7e7c168afeaa138bf2792a5b917e79ee5e93b74bc5d6f16a6d13aaf1848f1bf3f39909f404e07283e81c24248561892e29251912e210d4b83c20874b2e19be60c21fecbba0ef810c70b9e31d104c083d65844f95f7840d98b2894f909f819f8b3c80b2860992cb8a71885d178cabbe137c4a84b7d77e15dc173c9fa10eb041f5dcf9fc230ccaecbbfc2aef826d6be0c23c44aef9381100d5a488b20715160602398e232548e01c1e9760d3ebdc4bff96ae6fdf4d65c09000f80a078bdf8060c10d60291e2e5bc100b4bc688607e61ebd1fb3672f0050bee1cc33647d85f38462bf4047c063f82a33f011dc1c47811cc304bec04b3f80dce029b3c3a370601cb7931a00e803463a4c00509d2e11190345a1a70d3e3f876efc0778f043e3ca1813720e4ffe4a0a4078c3382b29cdc7483c0473869ffa1243e4f0b8b6f08fc9bf820e4dfc8ef70ebedb36bc5b305be2f814fb6c027b22cb6a9f7f317bc426c26836642dbd1937403947242f01c9c093043fa23ed8383813a610ffd00642e78427d21842e8cbae3f025dcd2165cbea6fe163810c14f72465b29d809e6a5eb4537ae5f9e45eb403087242b01c152e0122bb39381dc37ab368ac8f7abdef8f294560222be0cfa80a247808ae0e4540913dc215b78011d702969e009f8c55f678201eb7921a00e3f) (bKA 0x310d82e0482b07897108321e131c1c54ed53e04fb6ac42f833843e09f503fa77b041db2e027839d40fc9b549b2df84ccda6012e08dc1ded6cbd43cd00d01ca0d0075510ee383cb6a8ffc01aea3c27fd8c0a7df7c21f82c4fb026f4f8b7fcc265787100849e35af1f0927e89f8bc621608e317111ff9038fb3abadcd6fc0c56745c4107ecfe6ce9d387a3c2aa0cc87d60868a266d3880290a222801e7ce10bcb4bde8cf233e68fc49f84e5abd7b9821f91373b4be60eac6f1d5e31a3e720807f8f4f37cc64f9d7730f867241eb159007290546d03a0ce047f067e06fd067c2cfc19d989be15bc59e88868107c19cecc301294e833115dc4887126c42de11c07420ef170a44f2d100f6a498d80722f4717f0ebfc5e9747fe8be26393f178772c00c21d170499848bf807a8179402d60a19020f82ff41219c2018a6931740e122b7365ce8ebbf1e27956df867c0917d30bb81ae0d6c0218122f83ba0420609c1c217780520e46e09ffc100b3bc98b6078a781bfc7843fe3fc0af92febcde0f798e460f826f3f8b8fe01fe4e460fb4fcb8d12fc336784ff980589ff5a7fa01aa3931880e4e25c1e0482b26cd081e117e31f9fbf19ffee077f21710ff2e0a7fee19df948a6fbe3767c8796e8336675e0ac59477cad7e3293000b3a8a0c607514d19091a0840f056660f45c327fc7976e67c1075d204fd3d6703fe417f19fc4bb72ba4307b6f1040fd907ee13799f5ee31a95b00fe3c27b482fd8cfae03fab53ec33cf6dccfd8fe64497d5ba7c057022b3162340e321de8797bc26103ca9f154c097ebbf217e833887f13ca81f84df365c09f8e6540fcd5df3d95717a4250bc26e8d87bd2b65ea879a00d520a0dc0745722c92560284e225ef87e12df861f28de087f12e057f2ffe19fe18af04cb8643fcb094087e097a70bf711ec928cfc40396b202c01d245c4b84c07311fa3a091f4b1e2ffef1d73aef7530e30fe42d146de10c219d103bfa9871d572e2f92ebbce530ceba3c66abd747457061f0516987a8072d454770389d7c445f2422ff7e68c5e8bd861dc2343c022fc06024768bc1e9bc2245c16a7c0729780eef00cc101c5f02a8704c5f0500d5c098d0074b8577311f3a241f2bbdca4ef6b782bf967c43fdda22eb083f2938d85ef101955de71499498b35f4f10ec8aa411759549e565d90061d4546c0399f885e428e20bfed7cacb7c38f02c72891f0b4e098e0d3060a0c06fc0f0fc06a84daf8200a3c0809e074b83c1584bc613bf3fd9d1fc69fffb81bff51843fc278bfdcb9ba09bf012383317fb86d1f8dfd9f3fc32721cbc6728e0cdd15fdf2fb11006ad4506d03a28ca08ac97078323307a497095e4c267c3809fcb06ce2e031e5c10f839678137e73e7008f9e2ca2e6725cf48f389da93849939f57642b8fcb616313dc78137a665875fc3e27c97025bf0b9e2050554e0cac07fc96fc4699f84b7c897813b2c4979c6066c3d880829d5448d2dfd407ad25072038c9eee223fd08277ce871e7f0ec2e7e1d82139eb98aea81dfc3b0cef2cff441d2ed70e1bf0efa0d021f422a467b86200d52898c607aec283d76bb570adc63008f338107aec6bb1833b5ec43d6574ae320ed0c305efa5045252577a49ba018a39315c0e43)) (bKA 0x97078410eb638e1e77c0b776e173a7f051d87843ef24fe0afac01fa7f276ee272d8d8d7e135ec7f2a9c00a29c88a207196d50c3e57470786db00a097d1d881ba2ba299c76a83b5014289b4584ac6b2016048e1100e07)) (bKA 0x1e138123046aad9d9dbf96b67e1e7f21f043f881c25b3814fd6cfc4a590c0ca12d9c16df8f1e3e4e9986af10659a2ab1b8650e000f6ac90ce074d1a0920905df021cb9e06795bc05fb9f879edbf087c7e48bf04deee573fb0f017922fcd6c5764d9254fd20b840b77c9ffe85a278b05225ce2cc36c2d834fe6978447e4cabc968db821f934b5dce3fef47ff90bfb3d0f10ff201e2997cf09bf2e26e59a5e287f50d22f9265f3c6d1ffc771357932ae510b64ae26f2b405720127a8a91c07122ce7f5922f7f17ef6f841b7a839701842899c28d582a6048660f081a7b82016778e1140ed22d25c1268e37bc4ba71f9a7b4bc3cfd9e10fc0f245c137996497881a203aa2e26988ca7a38b868cbc32e51390a2576561090ac6654c087d63e10f9534fee037e17b029d2bf087c13940f029f58fe122503c8549903106a121c9489b0b554e75ac806ace506503ae8482e7819e56f017ee7e177ddc06fb6fc21f1f922fc14fb9fd8780bc917e6b62bb26c92a7e177c105c205bbe4fff42d13d6424525a1bc4073e92f873f6a7ebd1e087e52e2607027f4430d25f4c4709258981c3a9e1b2d2cd38a19c2877e2cb793d4f201cc4931980e5a21)) (WD 78 (WD 66 (WD 49 (WD 151 (WD 50 Jf JD) (jD 1573781 0x78b954e8be043b4785ce0be0a7b4792672caec5de45fb347756e55dc93380312012c43ca00ad1f0a221444377a)) (WD 30 (bKA 0x25c32120ac32448b5a6e438c4674bb093c20c04714f04bc0e597d959f64ba4976ea89683504ec53e33dac8f403007202701c9e66298296cfe7d18587d1824f1780cc01fa27825e53319ab445a25b926632d1fb7e0c334ef5df2016939113c0f0a8d2e1f3af25823e5d5623397cf849e41a0c8a065e0252f9c6f9d6531cf5a188015a4f1c6f2399b53a6403d87202d01c582486c817d239e512b085e5b354978a53c0a7970d193fc7049fa8167970cc6c6e308ca3cb21abaa53d1e14a780f4c806152485603ff846b3039e6bf842faf8117f01fa29f849f038bfe04deff10ffe2053ffc34f0f3d054784ebea6c399cfe51f100d4a498c0071267039e58f866f2c7c0676c9e127e3e063d03f961d0d939364e9f551c5e517f8d1c2996d93e9eafa01ca3901600e5a19) (WD 52 (bKA 0x12e158a4090701709218105c973f43dcc7d3ff1d3f1705c5f73e21ff07e1e7f80f0a55c5a57043ff0d83ee7c300604048d2ae0d4f8161a7c9f812d61586f1505f1806ad85875038c8f77cc47a33f081e837c19fa26adfbf887f48fe05fff7c03fef0d69f1dda538b7f04f2c0f833fcfbf79f13f878f47ceba63d5118c7ae7c79c4d8747c8039882c3f81c40b988f158097a4f83bfab80cfead62b0bbf43af8e343f39bf16fe170cbc73f067f9f8daa3719e05cd8cceaed40f10facae3678805a505c6f0391cf262f1d1f1fc811e18b09fe25d0cf8ac7c23eac9c2ff813240e0cfd0388c5132678bc5408ca370c6065cb278ac7068e42f19e6706cc47d19213be997173f289dd41735ad9d6b62ffe04b8a7fc2215087f29fb42767a0b9cb5a71078d3fe71f08d192701f843da5abda8068145473039cca8483055e2dc0438dbed5ad0fc2efbf008f43f0adcfcafc0b3fb8afa5f8ed8af93c9307e153ce0b0bfc8abc22fd0aa5f23542b26e10f97f819eafed83e49b856ecc95fc17f28702c95fc9112bf54caa2f0d999690ee6185e7a01673951640e520c1231a02821d) (WD 46 (bKA 0x90a49ded976c063c3d4d7e0ffafcc8603fedfe16789c0afa07c03f40abb4ea647cf8db055991421e043f197358ba1589e970c2e1f1fbef0a4bac24ff75c5e1727e77dbaa7fe96757247c7b0e08c2f827dc24a3057e7c422be0c75045fc073b08975c0bffe100e5b4a0dc074bcf62a646054c8c61f27a483931f9353e6cc927bd13be56805fc3a41105532206b46409448b847e560323f4086a680227f00f93e00a69c0d569b82024f7941f80e07) (WD 56 (WD 43 JO (bKA 0x909e1608e6392e29060662982f1a69f96f311fbc6640e107f1fca64f392c5bfcb7cd478c7f81389e3083f51f95be364a328eb0423e8632a6b0c613c65a3e52c6401605161c00f0a3a994d1fc40cf162063f04648c0ced96e2547c604a951c62de0419025183bc40b1207a10254850c401e20a8f0a0280f2a3081cfa817fcdd8c7f8b8107b1f917583705bf8fa7ce7a2b0b7e15048c0a3fcec47f10d85e6377b16ff16db6ec90c6379845e578eb18fcce08b9c166163cc1f784023f40d3cc1d64ae7067aa90ea9ad00829c787e07662981d8d9b4fefc11f969f041cb4f875eb4c18f88f242eb18c083ceb008e26cd0b9a75227669598d35f3eed5198463224ee9203a1914f0b29b0f5d43b069f7d823fcaa045d2e7195435b89d05723bec09befb009e92cb7d9b7d5cf5ce7f7a54a5c9209a403567243001e952ee7e8c7f392820f8979164c2e783cd9c2686af957d863f02d808c4147abef1abe657d3b268bc5c6f5ec297129793d845c26064f201a04951b80e361253aa08fc5557e5c04ba5c805750f618fb97f0e5c4541e6c5349826fd1e4973f1de926936e8eb6cdceebb6c3a3258b97f0f5e403987283581c5aa115dc307958eab1e187cc86291f033e8330b1e09f281f826f56d9563d85a2503f32b6ae8fc4aeee04d048f956dc523e149b201a04941a80e6cbc23f2b1f041cac7c9093864f3ec043d63061e3bc96781371067013dfa92cf3832a9d7e6723c43b617213ec8833ccfb03ee7403d67283701d2ead23afe08868f217236ed37857f01a45ad506820f48e42fe5c1992338ba292c49c8a25508a0834a47903d21593ecc531f66d3dc11fe408fe41fbb3857e1008dd50c107b8067b9ac94e6596ba50e929a5342125e1504bb49868f58c8eb1bf6887ae18c0a61934c30901a0530c0d3081106708a77c0151701593c0b137067940104b82261e14072de4c68039243025c520d835316623f4cbd0fb34a3eebdc43ff00d750e9af318ff803445382d841ffebcc30cead0f1cbc9629c748a1a650c06860147bce500b030a8d60719317311f78e42382dfe4671ac15fc675a4e27fecccd1f2922307e03c54f083f47c667d733391e73ac6a7ad7b184eb8fc6679805014586a038b4411d0e623e358117d14308bf40dd63585ffcb516b916d70bbf87e9a83e0ffe957bc9f175f1c81b192ae7695c70887af864ba72af8cd704d7f20e08f66298345a69fd98c47da2e50206ff537ebef89dfb4feecd136f5a578bbf85a2b2083f2071c87e4fbc7027a6fbcec1591503ca67641910f0a46319463a4bbff28e57ede44e12bd18a330591f7750c6fbc229fc2dc1dd8294d3c079ec749c0eb0c0fec069bc1d141f3e031d0300a440a8ce074439f3fc3f8f2fc43844fc3f8e4c16f76d1ef02e217e93e0b7fbe5aeb8bbf918bfe09bf3bf69a7affc35a31f7965b67834ddfc310e81acfe62a84bbfcc6cb38d884496e07ccfb7be806c61762b6c0205d882ca601269a2cefc4ccf62653049640275018242c03130263101d6f3095fbefc3cbf3eb038fcf5cb8cf939b7f9715961ab091faefd191f871fc0be2d5fc137e1a7167afe757f0ce2a1834c7b79868a91c60e3877cb1a782ee72007b545c8603e28707cfaa39818f97610bd0b821f75e163c0449fd54c0d203ff3e29ff29fcd3c78a1531a1b50905e893fa8ac7721cb1d1e11c486c16feb8b243af65830f853006d3e23020fd961463d4799121f36ca362ec78da08f86138989b20662178de523640928b0971489bf988fd2f4b0b836fff3f10bfbbe08375d10f9fd33d23f16ff16e0a7ffa62acf0d889f10f9df48e4dc3f17d74bc5457d2fa796cf880356a2a3901c446c4294d533c94c90a602cc44ef0b908f3a9f6c5680393016ded323ce0a64f0aef40db7b071e416a1f11dfc11b6816bf0201ab7931980e71709bd4de073d17c3af67a8fc16f93cbd604dcaee4cffaf20552f59d7568ae682f87e87fb52ff403127242b01c47e26fe0b6a0018521413038b0473c8c0803463a4c00509c644b8a4374b840f80bc7ecf80ffda3fefb4f085ff1dc1fab937f30de5dfa75b0c7f827c554bf09bf637758254d54bf1e8fc3c6eaedd2e30f9978dde379770df9c401ed5162080e421a525017848fd33e03ff4d2fde91f085fd2be0d60e4c24e1ab07fa561960b785dfc0ef17ab704dfa2bdd204a8606397d5b8734b8715eaea02f7c57bc6ac1f0c3ce2010728b10c074b8445aa1e109e27610b970ea4bca53c0a72e1c64f858f523813739170d8d8e9cc6a3d34357a94f8f14a781e9a01853941600e0a725f)) (bKA 0x92090a4ad18fc08731fb20781bf495c7f83fe8b07de2f28b814fc7fa69885d22e50337c92a1c047738a6c0a3e2fe40303ffa16d6f622d25c520495b53e1e3a7d23e16bde907df1bd1df812face507d0f481e1e3d17107c5a38f6f089e5d7c4031491e2601d84248b7d8bbf81be20e762dfc21f3b6041c605c2c706e56bc0a7c5bfe0ee56bcaef9b1126169cbc47d909f06a6041ce3859883fa01eb3951ac0eba11)))))) (WD 49 (bKA 0x1e0ac120c897148cc5304f3f7e5f3cfc207817813fe8ff1b3eeb6173e13e5b075edb820fa4c732df1b57f30956d838da3f9c98807fc0ff384758f9876dcb263d68bc8039882a3c01e148a2a584afe210dd2c04b88809f4de1b3a182e709240e09ba8f702c0476b19b1a33bc65079a766a54c43c4a8fab121687e35104300b7f095da3c457118087b1808ffd83678f82e709952c09ba8f95d8bc3808f4b17e8d1cef1ca499a77353531878ca8fe8bee72318ca306e1f178c257f108de2203ffac1b3c782e7092b7026ea3ca58c0b011edc5d468cef194b669d9a95310f12a3eac48561f910393b12ef138d2c9180ad7381af58366dc17316b381364fd33eb07011e72d4cf003f13a97dc8e9975d803e9fd761f7aec0bcdf1d8a6e4bbe2c36fd34073e2c13f9dc053f3f807e80e17381c0a7a039678067628c04f162891cf8b0c54dd89ce03ca9b8a78eac0646be2a554de5f636e67c74e13a30aacbb7012b9980d6d88a9f0f1d01a980e14064203fb02a7b037b0800a44090ac07f1f1e30b1e704adf1e1710bef37c3c42273389eae5f50b19e7bb94d1e22bfa9ba27bb9e4ae593bc291fdc027121767dddc0a078c3dd027760f3cc09588181f027a610a6c01b183eef0a0300f283481e912bbf3d4c47a91075e04416fd171b3e5e45cf819537a137d9b98e53a02047cde9a8b3336f41ccdb9ecd33736c4df378a913886611c0058105c73039c9695bff82c851fcc428f3a8c48160be67e9eb43f57c23fd57082ccaf24701c4bc162c3029fd5c4fb0e0792b82c17e012367880106c090dc0721d405b1fba1dc1f006a7b86e0ac08006190a0940f838e1e51816e7058fb366c07f32c2e71919e0abd0e023a7e46aeb951cc2e487b3071ea9e4c702631c8db84ae7df133ff2027cd60b1d1201fd627bf05ce17226f826e85f6eb7011ce0e46a242f6f3f27732c8f39753b849ca17f4635b90869d06eb44979851cfe13fee3cedcccff81734c173e098e4472f80aade03ff5cd3051cbc2035108153c53a0df051cf825cd21f41b86b9ffe0af8f0086fbd3734e281382ca90e073995c13fb4e039fff5c0bc2b725c02392be083ffe286793cbdace2c3a2562ff925a4b8f913d389157d0fff48bfa1657e970c8c912ea2d) (WD 52 (bKA 0x25c1e0d8520c8120b8383314c23f7bf2fe8c7c005e4c9cd9e8ff2d33c5c57843fe55ecedcc2fff09f0bbce2e07c11ff90f0a12a3761c1b47f0d6e43817971f3038be156e78733e07f1c200e630b9040785ac1e56bfbc9318804784c6b8cd2d70b4c69339e33e8ebf09e0540fd4c8f84f7f80e5a80dd181ec2703434c1cb782cc780753815d1f0398e01f3e0401ab8171f40f487c2078179dd9f81ffd1fe27fcb7c0afdd6ceaa1c5ff84f9779d6903c26f84ab779c6d1fcea8403fdd9f9cdb8e90fb8f98711cb543d577c8039882a3c01e60c1c79a3ee05813f985f7d9af46710fe3381ffe8ce2cfc132b9609fe4c380ff074ee58f0b0cc202fe6398a1a71142b684ecf18f4f859006a90587503c08a09912493201af7221e03f9d4f017e6d80bf30fe1a7a7319cbe1778472e9ea07cb24813f06a6affc61f12724b5c0ea7b753e612a931003e539c8b43a1a5de265f017d3bf817e893c25fbba0fbc4f9207f04fdbf8a3f621e6b0fc112706fceee8265f37bc641f826e0453e6ff0243eb7f9b03f434bbc92090a417105e123d77c0ffd3f89ff1f817faec684e2ffc1e5abaf7e097e030825b571a9f9c2403fd77cdde382f715867e584f54b9005a505468038ac320fc2587311fa46940f4c47b795c097ec2bae91975ff887f9cf033f9c72ee3f167f09e2a07e19ffbfc3c2a18e31e6a71f094cc783a9c571e1a91e168fc80356a2e3f01de5e623fd7c970eb7530337a508c5ebe2f31710fff8e772f4332b8b3fc130b03827fe3397433c30440866248cf0f3526318533c29afe0e8e1006a985c7803a2b916492b014274515a5456c4a41588e7918bc75f823c31613fc4ba19f158e043c8f8b270bfe04c90382af8ff081c46289933c5e2a04651b863032e593c56383472184ce8a2e27bc74777f0b7c9a7bf017eef151f0bfc1e59f553f0df1538157cf9d1c89a13de501cbbf9f7a93ce8fe80b49ca0b407f278d4e78087bc468f0b9cae3047ccff0b3c1bf5781472ffe8d3f0f62b8c3cde4557259fa1d089fd0dfa01a639216c0e32822d) (WD 30 JU (WD 73 (bKA 0x1592e2902417070ad239e4641b862f1bfe08e25180ff31613fc4ba19f158fc47c31f813240e09bd93e207118a264cf178a811946e18c0cb964f158e0d1c861338cc215e38fccb22edc07fcf609febb92970ddeea1c08870c5e0d8ad7026f55fe5ae14f43578e15e3ac8576ef118eafe3778125e432c1d643081f247792381ffd1f8a9f2459bb4c13f8d445ef813d4fee137cfef60097019a9fdcda3e63fb01ff2477b21a956cd2eeafef37698b23d006810587803bb780b78be019d4ff09fcfba4e91cba029fb7f0bbc0f809f153e04dd4f806f61fc53f129e7dbce67f0eb544f888d26be397415f90d0ff9d3929b516d3780df9d4e59d4e025cf1b3eba25824f5a5b44cf701df94f3e15b84e7815fff1f12f63fa0eb66b69be3c6cc19d4cd54d40b69bc14d99b1659c5aaa744b85a5b998d67a02703972400e15) (bKA 0x241592e2905c1c2b49e1b06466298279fbf2f9e7ec5be073e05e7767e07ff47f8cbf75b0c7f09f2d83af6dc107d263d84ab6c1c6d1fce4c403fe35f9c23ac7cc3b6e5931eb45e401cc4151e00f0a410dc3f0e43e178e578be25880887ca31fd6cb1ec612056e4ca3c65b80ba80d181de30296c0dd303520a6201e20547c1588100a43ca8be0720193e31fcbbfbc4c9bf533e03fc89c32fcb831f8b8bdc09bcc7f3dc3121c71e4f8a738fbf8997abb8d8fc9f7c8589fd2e12ba9e277c2e03fa2e177a51a6b5c18f832cec4c07fafe033e718a37ce97287985cc35260bbabfe8a5378e612bf8845735181010eccc07f68e193d2806831f09240e09ba8f01df4468cef19d11a766a54c43c4a8fab121647eb99caa75fc979036162ff0423503bf58c3bc58354ef8e0e94d4ee32e2f07a740f01b034eb81cc0c0eaf01af20725403118169de14031502a3801c5fbe5275ff30b86f1712da61eb3bcf58e2ad7c0355b103b2953bc759d01a760730f818720330381abe0a4ac02238153be1406ade506a038cf612bfc4267d7474ec07fcf82e7a5a23c18fc24481c137a8fc40e29e1a31de3154e34ec6a4a620f1151f2b110b52f55259c63f43810777f01fef60cfdde0c3c1e5175bd902c077a0780cf1715e8c0ce59cf84667cc3d49e17b281f523216dce2c104360c8463183310c370f0391105ef311f36e123aae706bf21eb36123f28e3d7e2c5ce09bfce1ae7ae70e186cc7bde3486367e324e776599f1b705f78f9803149c7e6629884e9a7e54623e5b832f11035fd1f68e30fe125b75b0820fdb8c44047ce476e368e6b67953ae8c656621f12adf38f0a83401484171a00f0a305bf84af68f119e23758c302e03fff60cbefb063f098b2604dea3e273552c2fd0d1c778e292634ee353298c1e3151fa8bcaf191e569ef205923be3777a16ce01cf84c0a173b83fdeb7038151bd3557c651bc1eae0764703aa81eae030581c4e07abf0a01698151a40f8b82305184d3317bc612ba9c3f7b7815ee30e2e74323b01fd4e3278815f3380ce53068e325330b243b20f33ec24c7d98bd13c977feade554ffc90c242e55d305c982f7d0ade0367f2153678781507c35dc7e83e3283e06d20320f07ab70346b1b83f032ef0601688161c00f09caefca8c47cb706de22d48608ff47da38c3f8496dc137edc622023e723b71b4735b3ca9d746327486691dd6f8b07368e8029082e3501c5778dffd6780ec78ef7db8277d1d2f12de3c2dfc3c23cf04df35761e7856c1d50ebbc290e17cf090f953c36af129f885f8bab20467047cfbe13be1c13e02de77e18b82c076250704dca0ea1e015fc61f71a09919d91c4ce64efa8a750715f80b6b71bba6f817160e1e4c3c79f05fe49d49c58798030d22c2903d184b64bbe3a189fc73f2ce91529c13be8ebff30c5f0109ec09bef6164948dc0a609e87d219e82420b28fee0a5b0298296c030c3d51d737ea8fc26c3c878e85efa9f89dfd1e5d9e1bbf81c2cbc137f4989028f9783a783248f7b83318b898793815470e3e1005a58546903dca79c737df6079f7d8e56f1bec6e7c07017fb740ffccf197df602ad7d394e93cbcc7548d61234a5f7b9b3e258b900d52098c207118e623f1ad106e563f0f897cc3d091ff4b2357871fe098581c147fd2cac0e34d5029370d9b0e6b8718c6c660f47063180018a6141a40eab6fe35788c04bbc380fffb067f1f061e132a5af8c083a8f95d8057a58bf468e778e524cd3b9a9a98c3c6547eac642db9f66cc47d26f26ccdd1c09ff8b71addc5cfe8e7ba158d9f8222d98c26fd1b0cc324072d2867234bbacb49b9c411e3716eb1006294506903d08e17731fc2ad1676ab0d29f8c17e26b07089a40c2125053850050408074079d29b514d0fcc07c037b01f2603e025c8a87d7276b116fc337a0c7e15b8e3f02fe24bc615fae03f08a860603ccf7e8301f4559e68ef4684f9410b03e664c5ac0a13fa024f3972180f6251)))))) (bKA 0x97078120ac311482d118c60e02e0d43251834241bf8f01bf4bf1d5ffc578d12c1303b672186e1e8722009e1d92efeff988f9318cff491b573873819fff973c61fe2c5ce0a7f569e70df977fc692c6b9c6ad736e17de336e001475151840e50109cc47e4c217f7d38d8ed4b3964c247f55f4f717dc2fff0e0affc4f66c83761e138666c367e7a7029c29df0d38153e200a3b0b0ce07164623e273049ffb34e66133b83ff9897d2b107f5fb84a7e3d7e0a299dc29fe557333bbd64b2ff8c41e71d2d8c1fb0d8c001885141a40e3e11cc723e0bff3c7311ef1814788eb61c0cfd64f6f1ad29e2efd570bff09cb6f829faebc07fa5e3b7c7648cab3cf1cfc5013f31c3e396af1f8e168fa00c520b8f207a553c7311ea76051e23eb177033f4fef6a76143e94e04bf40e17fe13e5b7f053f4bf00ff4bf1dbf8e7f46a067a78e6820dc09d663e1f1f2a81f3f1f0b47f401cc4172080f6311e347c17fe1ec615fe9e77ef75dc34fd3c2efa19aceb195375efaaf99cc01ca8242281d1e623ca60abcb60f7df7653bc98b1ffd8c9f01859ffd80ff33b9f6d1e629931ba8cc9f2a71539c8c0048104c5803b317a2e4bbff45e554ff915820fc579e01dde226e1f8b05a1ad66da20e05cf33e780d141745c0d09819b8147c12a3c2e7c0c029102a3301c6dc7cfc7ee788127bad60b057f958ab5ca560bfe0b02cf5d94861578cea14a95f25bb8c4634271db82de1db80595798a311e4a88b02bfcb5c41b9118d5fc10ddf01299827fcb80bf99952d38a3531911a918494a5e679a325f753200b420a8c00714795df416623deb834fb7588813fdafba35d032f7e125b7053fb3603fd2c76e35af682ccdd33a5551a47d68e6aa001484151900e29e075e4a3c16fb647ba7ae3038bff8c0e2efe860b3f181cc3abbf0d66c8ec9479c81b921bee50fcd52f8f0cedb0a87f31aae003928283681c53ecc47e6c8e1782bfa1b398b1d7f5d38c1fa48a860a7f10f8f9cf433d2a63c238eed65791866c522dbd38e32b180062144c6403ccd18350c8360b83410433108370f0391243e14ac647edcf113d4dbd47865fc7831fc240a7f1e0a07651828e1d2b0ff83aac29a29880a6c48fc4d1c24200ad571f8f9c977895189e714d9da0f3950707cc4f9815f68e17fd38869f0120b3c18b9032a0e068c07ca3193bb268849da8ac107ce868c867afe294ac647edd411294dbd47854fa6a11e0c7f09029fc78281d9460a3874ac3fe0eab39880a6c48fc4d1c24200ad57c137f8c8fa7016f68e10628354b701fe460c3dfa0cfc16057e6e019d2204146ff365199740741d817c60e7f7201693941780ed8b92ef3b86279b1730e1f6427f86b1814f0a7e197c560b6fe18bc0e053e2b1179f7678909f853c2151918f3167e53b415c26c5c29e1526e038d3cf9fcc47d63c0fbe6521c3f56df36c0e31fe2fe8d23820fdb038d52fb617c310f0eb6f9f60479870ee3f9c17c358f1d5cc1a4716da7963f79007314547803dce4d136323c93018e0d594e301fd3b70cbe369d1305fe1348528147e8a015c528ced151274839fba38fd95c6a61413ff4a27a665d00d59ca8da0710e7311fcb422fc17fd5c0bfe1af7cb0d3fabf8b3f1f82afd5c2abfd47ad0d62ab4c39cd4a7266f95785bfe267f72b8657e642f001894161bc0e2e2958c8f6e037c44d4d80fea3c33f8f061e12053e3c50380cf4628e74acff8eab29aa620a6d23f4d1c9080a9471a0821123988fe86414bf923d95dc581c097edcbaf430d3fc0fe2cfe2782bfd03fc9b9612ec98d9c6639a7cf258f0544f0dde3f2e0b47e3f3c01b91f9226ee623d3682df837f23813fadded36187f071c1c2ffc4e0afe81f32b80af96ecd0679bb99d8ce1de03fd8e1537a907ce6e168f9efc0031282c3981cb51c70f271e05bbfd70cbfbbac5070bbca18023028fddca518b83594667facbbb381ae6531808e401cb8c74741d30ef29bc06453a292efd5a6623fce4333c22fdf96397e5e297fc60fc3414fe5e1dfa35658b8e4d31925c74232922c225b7af868a0925c622b000c428a8d807867e577cc69cc47a58bc117f85ff8917b7d617ff69c31fc7f829fda71969fc91f00ff448b35a6731a73d3235a7f516e9467f7169f1338f351bf345ff001eb4162000e7158e6f8ed11d820fcace077c8ef327e77831f921e26d84174c769674a3ba638f72a9dcdb3a91e803548202b01cc5b311ea91854a841fd0281dfbcfd84ec51fa55471f86ac2ef80dd50afabcfb62defcd5d26766dd39339afdc00681044600395d8c8f5d82ff5d870ecf858e13830e4581ef2bb6bb2a0c27dba66d3b8d933c00a01c788c072938b191e2c0bff783676305ce0e01a051d8c6e475500d5dc4c4dc59cf192642d41c3eca6490fa1328ea29a321259))) (bKA 0x148970783413812061b3aa9a49048186ce686044b9087be112842ffa3ffa5f8806d300e07df022b898bc2b4e0c1d024678c44b80753840354d1e2701c5871691683009366a424cd65090e9e0c3c797b17dc21fbcbe21fd0d28fb837f863c58f83973c14fde5fd052e7942fb7a7013f2cfce3c36252fbdc287326fc006a10506a03ae93812061a3aa9a300601268c88499ab212061a39b1a32bf888fc6061ebc72fc796bad9820fa72aff2fc20cf5ce4cb74a6d26c31b8e11b34cb2b8e8024e8282801c242bc09fd7f07fde41f79792bfa9bc107af2aff19c2ecd5fb5728b29df35c4d466c66ca8cabfa12e8e2d45c02bce62a6f85ae5a583fedd783dec3945e04dd17222fe14be3a7122fcc5e6459169692c78d7fb5dcd773cefd0b6bf32382e7f0c2915fcd430ff489d70928295f178ee1450c0c3380c4114c8fc201cc68c1100e39)))))
  ⟨⟨⟨⟨⟨⟨d3,j⟩,⟨F0,⟨x,b1⟩⟩⟩,⟨⟨B,N⟩,⟨d8,⟨b5,I⟩⟩⟩⟩,⟨⟨⟨d0,b0⟩,⟨d5,⟨C,g5⟩⟩⟩,⟨⟨p,⟨a2,t⟩⟩,⟨b2,⟨q,h1⟩⟩⟩⟩⟩,⟨⟨⟨⟨L,e5⟩,⟨Xh,⟨W,c0⟩⟩⟩,⟨⟨M,h⟩,⟨F,⟨c4,d4⟩⟩⟩⟩,⟨⟨⟨J,g7⟩,⟨g0,⟨g3,G⟩⟩⟩,⟨⟨j2,⟨a6,s2⟩⟩,⟨S,⟨V,j3⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨a3,c8⟩,⟨b6,⟨d7,c3⟩⟩⟩,⟨⟨e3,P⟩,⟨B8,⟨j5,C8⟩⟩⟩⟩,⟨⟨⟨k1,x9⟩,⟨w6,⟨n9,l0⟩⟩⟩,⟨⟨q1,⟨r6,x3⟩⟩,⟨z9,⟨A0,D0⟩⟩⟩⟩⟩,⟨⟨⟨⟨E7,E8⟩,⟨x7,⟨z7,C6⟩⟩⟩,⟨⟨z8,⟨w9,ubc⟩⟩,⟨ucr,⟨ud9,ubW⟩⟩⟩⟩,⟨⟨⟨ub3,ubn⟩,⟨plusboost63,⟨udT,ubp⟩⟩⟩,⟨⟨uhI,⟨ufy,plush1⟩⟩,⟨pluspolar62,⟨udJ,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r71haX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:umA .ha false (k+4*H) o l a g yy R T v fee):
 0≤59*k-42*l-15*s+20*a+34*d-17*o-5*(a%2)+244*i-42*b+52*yy+26*v:=by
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
 have r15:=r.data.second_source
 have r17:=r.data.denominator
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
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 have prev67:=r67haX r pr det0
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 have _m0 : (2*a+2*g+l+3*o) % 4 = 0 := by clear * - eu ex ey ez je na nb nc nd ne nf op we; omega
 have _m1 : (R+3*T+2*zz) % 4 = 0 := by clear * - ex ey je na nb nc nd ne nf op we; omega
 refine uDwW (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pb;omega
 ·clear * - pc;omega
 ·clear * - pd;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex nc;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * -;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - _m0;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - _m1;omega
 ·clear * - ex nc;omega
 ·clear * - _m0;omega
 ·clear * - _m1;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·exact _c1_92a9 _ _ _ rfl
 ·exact _c1_92a9 _ _ _ rfl
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r20 r8;omega
 ·clear * - prev67;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionHaX71
