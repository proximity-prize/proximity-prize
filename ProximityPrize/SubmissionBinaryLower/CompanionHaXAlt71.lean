import ProximityPrize.SubmissionBinaryLower.TableDigits75
import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CompanionHaX67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.Mask71
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower (n75)
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
section ProofsCompanionHaXAlt71
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem a7 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0<=i)
 (x:0<= -i+e)
 (b1:0<=1-e)
 (B:0<=H)
 (b5:0<=a)
 (I:0<=a-z)
 (d0:0<=z)
 (b0:0<=1-z)
 (e4:0<=m)
 (d5:x6B o g m)
 (C:0<=k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<=1+2*d-o)
 (a2:x9r a d o i)
 (E:0<=g)
 (t:0<=yy)
 (b2:x7Q g yy)
 (q:0<= -l+2*s-o)
 (h1:0<= -d+o-z+i)
 (L:0<=k+3*i+T)
 (e5:bZm l i m)
 (f6:x7r a i R m)
 (A:xKv o g m a i R)
 (Xh:bZG s yy R T g)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (h:bZh l a o R g yr)
 (Q:x74 a o R T g uu)
 (a5:x7X a o R T g uu)
 (F:0<=a-o-yy+R-g+zz)
 (c4:x7y a o yy R g zz)
 (d4:x8R xr yr)
 (y:bZ2 yr uu zz)
 (J:0<=2+yy+v-g)
 (b9:0<=2+2*w)
 (g7:xfl k s a d o z i b)
 (g0:J4z k l s a d o z i b yy H v)
 (G:J4H k l s a d z i b yy v)
 (j2:J7p k s a d z i b yy v)
 (a6:J4F k s a d z i b yy v)
 (s2:0<=rA)
 (S:0<=2-rA)
 (V:0<=yy+v-g+rA)
 (h9:0<=2-rB)
 (c6:0<=2*w+rB)
 (j3:0<=rE)
 (a3:0<=2-rE)
 (r:J8r w yr rE zz rA)
 (y4:0<=4-R+T\/0<= -8+R-T)
 (c3:xc1 rA)
 (e3:J6q k z)
 (n:J74 yy g rA)
 (P:bZH i)
 (w8:Jc0 l a o g)
 (B8:J8x yy g xr rA rE)
 (r0:JdZ l a o g)
 (j5:J5f yy g rA)
 (C8:J9B k z)
 (x9:J7D R T)
 (p2:0<= -R+T+xr-rE\/0<= -4+R-T-xr+rE)
 (n9:J9a yy g rA)
 (l0:J6S yy g xr rA rE)
 (C3:JdC yy R T g uu rA rB rE)
 (D4:J9x yy R T g zz rA)
 (x7:0<=4-R+T+xr-rE\/0<= -8+R-T-xr+rE)
 (al:J8P k l s a d o z i yy R H T v w)
 (ai:J8O k l s a d o z i yy R H v w)
 (aj:0<=12*k-17*s+6*a-d+7*o-11*z+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w)
 (ubc:bZC a e i m k z)
 (ao:0<=1+o)
 (am:0<=1-i)
 (ubn:0<=1-b)
 (ubd:bZs b i)
 (ak:J4h rE)
 (a9:bZo b m k i)
 (ab:0<=v-g+yy+zz-xr+rE)
 (plusintD:J4f d)
 (udJ:J62 k s a d o z i b yy H v)
 (plusumn:0<= -uu-4\/0<=uu):
 0<=9*k-3*l-9*s+4*a+6*d-3*z+38*i-8*b+8*yy-3*R+9*H+4*v+6*w:=by
 by_contra! bad62;obtain e3|e3:=e3;linarith only[C,d0,e3,e4,am];rcases r with r|r;obtain w8|w8:=w8;rcases n with n|n;obtain p2|p2:=p2;rcases y with y|y;obtain b2|b2:=b2;rcases W with W|W;linarith only[B,M,Q,W,a6,b2,bad62,d5,e3,e5,f6,g5,g7,h,p2,ubn,udJ,q,r,w8,y];obtain ubd|ubd:=ubd;obtain ak|ak:=ak;linarith only[B,C,W,b2,b5,bad62,d0,f6,g0,g5,h,j2,ubd,ak,udJ,r,ai,w8,x];linarith only[I,M,Q,W,a6,b2,b9,bad62,d3,d5,f6,g5,h,j2,p2,ubd,ak,r,ai,aj,x,y];linarith only[B,C,I,J,M,Q,S,W,a6,b2,bad62,d5,e3,f6,g5,h,n,p2,ubn,ubd,r,x,y];linarith only[E,S,b2,n];linarith only[B,E,F,I,J,S,a6,b5,b9,bad62,d5,e3,e4,f6,h,n,ubn,udJ,w8,y];obtain b2|b2:=b2;rcases plusumn with plusumn|plusumn;obtain ubd|ubd:=ubd;linarith only[B,I,L,Q,a3,a6,b2,b5,bad62,c0,d3,d5,e5,g0,g5,h,p2,ubd,plusumn,q,r];linarith only[B,I,L,Q,a3,a6,b2,b5,bad62,c0,d5,e5,g5,h,j2,p2,ubn,ubd,plusumn,r,ai];rcases y with y|y;rcases Xh with Xh|Xh|Xh;linarith only[B,I,Xh,a3,a5,b2,b5,c0,e3,h,p2,plusumn,q,w8,y];linarith only[B,I,S,Xh,a3,a5,c0,e3,n,p2,plusumn,q,w8];rcases P with P|P;rcases W with W|W;linarith only[B,L,P,W,a3,a5,b2,b5,c0,g5,h,p2,plusumn,w8,y];linarith only[B,P,W,a3,a5,b2,b5,bad62,c0,d0,e5,g0,g5,g7,h,p2,plusumn,q,r,w8,x,y]
 rcases W with W|W;linarith only[B,I,W,a3,a5,b2,c0,e3,g5,h,p2,plusumn,w8,y];obtain a9|a9|a9|a9:=a9;linarith only[ubn,a9];linarith only[B,I,P,Xh,a3,a5,b2,b5,b9,bad62,c0,e3,g7,j2,p,p2,a9,plusumn,ai];linarith only[B,I,J,P,S,W,Xh,a3,a5,b2,b5,b9,bad62,c0,e3,e5,n,p2,ubn,a9,plusumn,w8,x];obtain ubc|ubc|ubc|ubc:=ubc;linarith only[B,I,P,W,Xh,a3,a5,b1,b2,bad62,c0,e3,e5,h,p2,ubc,ubn,plusumn,r,ai,w8,y];linarith only[B,I,J,P,S,W,Xh,a3,a5,b2,b5,b9,bad62,c0,e3,e5,n,p2,ubc,ubn,plusumn,w8,x];obtain x7|x7:=x7;obtain ak|ak:=ak;linarith only[B,I,J,L,P,S,a5,a6,b2,b5,bad62,c0,g0,h,n,p2,ubn,ak,plusumn,r,ai,w8];linarith only[B,I,J,M,P,S,W,Xh,a5,b1,b2,b9,bad62,e5,g5,j2,n,ubc,ubn,ak,plusumn,w8,x7];linarith only[B,I,J,P,S,W,a3,a5,b2,b5,bad62,c0,e5,g0,g5,h,n,ubn,plusumn,r,ai,w8,x,x7];linarith only[d0,ubc,a9,x];linarith only[B,F,I,S,a3,a5,c0,e3,h,n,p2,plusumn,w8,y];linarith only[E,S,b2,n];obtain B8|B8:=B8;obtain p2|p2:=p2;obtain j5|j5:=j5;rcases y with y|y;linarith only[B,B8,I,Q,V,a2,a6,b5,b9,bad62,d5,e3,e4,f6,h,j5,p2,ubn,udJ,t,w8,y];linarith only[B,B8,F,I,V,a2,a3,a6,bad62,c0,d5,e3,e4,h,j5,p,am,udJ,r,t,w8,y]
 rcases Xh with Xh|Xh|Xh;linarith only[Xh,b5,j5,ao,q,s2,t,w8];linarith only[B,C,I,V,Xh,b5,b9,bad62,f6,j5,p,ao,ubn,udJ,q,s2,t,w8];linarith only[B,B8,I,L,Xh,a3,b5,b9,bad62,c0,c4,h,j5,p,p2,ubn,ab,udJ,q,r,s2,t];rcases plusumn with plusumn|plusumn;obtain d4|d4:=d4;rcases P with P|P;linarith only[B,L,P,Q,a2,a3,b5,bad62,c0,d0,d4,g5,g7,h,udJ,plusumn,q,r,ai,w8];obtain y4|y4:=y4;linarith only[B,I,L,P,Q,a2,a3,a6,bad62,c0,d4,e3,g7,h,al,ubn,udJ,plusumn,r,y4];linarith only[B,I,J,L,a3,b5,bad62,c0,d4,g0,g7,h,p,ubn,q,r,t,w8,y4];linarith only[B,B8,I,L,Q,a3,a6,b5,bad62,c0,c4,d4,g5,g7,h,j2,ubn,ab,udJ,plusumn,r,s2,t];rcases y with y|y;obtain j5|j5:=j5;linarith only[B,B8,I,a3,c0,e3,h,j5,plusumn,w8,y];rcases Xh with Xh|Xh|Xh;linarith only[Xh,b5,j5,ao,q,s2,t,w8];linarith only[B,I,L,Q,V,Xh,a2,a3,b5,b9,bad62,c0,h,j5,p2,ao,ubn,udJ,s2,t,w8,y];obtain x9|x9:=x9;obtain ubd|ubd:=ubd;linarith only[B,B8,I,L,V,Xh,a3,b0,bad62,c0,h,j5,p,p2,ubd,plusumn,r,s2,t,x9,y];rcases A with A|A;linarith only[A,B,I,L,V,Xh,a2,b5,b9,bad62,e5,j5,p,ubn,ubd,q,s2,t,x9];obtain a9|a9|a9|a9:=a9;linarith only[ubn,a9];linarith only[B,B8,I,L,V,Xh,a3,b5,bad62,c0,c4,h,p,p2,ubd,a9,ab,plusumn,q,r,s2,t,y]
 linarith only[A,Xh,h,j5,ao,am,a9,plusumn,q,s2,t,w8,x9,y];linarith only[A,B,B8,I,V,Xh,a3,a5,bad62,c0,h,j5,p,p2,ubn,ubd,a9,plusumn,r,s2,t,x9,y];obtain x7|x7:=x7;obtain ubd|ubd:=ubd;linarith only[B,B8,I,L,M,V,Xh,b5,b9,bad62,c4,d3,h,p,ubd,ab,q,r,s2,t,x7,x9];linarith only[B,B8,I,L,M,V,Xh,b5,b9,bad62,c4,h,p,ubn,ubd,ab,q,r,s2,t,x7,x9];obtain ubd|ubd:=ubd;linarith only[B,B8,I,L,V,Xh,a3,b5,bad62,c0,c4,d3,h,p,ubd,ab,plusumn,q,r,s2,t,x7,y];linarith only[B,B8,I,L,V,Xh,a3,b5,bad62,c0,c4,h,p,ubn,ubd,ab,plusumn,q,r,s2,t,x7,y];linarith only[B,F,I,L,a3,a5,b5,c0,e3,h,p2,ao,am,plusumn,t,w8,y];obtain ak|ak:=ak;obtain ubd|ubd:=ubd;rcases y with y|y;rcases A with A|A;linarith only[A,B,I,L,Q,a6,b5,b9,bad62,c0,c4,d3,e5,f6,h,al,ubd,ak,ab,udJ,r,y];linarith only[A,B,C,I,L,Q,a6,b5,bad62,c0,c4,g0,g5,h,j2,ubd,ak,ab,udJ,r,ai,y];linarith only[B,C,F,I,a2,b5,bad62,c0,f6,g5,g7,h,ubd,ak,ab,udJ,r,ai,t,w8,y];rcases y with y|y;rcases plusintD with plusintD|plusintD;linarith only[B,I,L,Q,b5,bad62,c0,c4,e3,g7,h,p,ubn,ubd,ak,ab,plusintD,udJ,r,y]
 obtain a9|a9|a9|a9:=a9;linarith only[ubn,a9];linarith only[B,I,L,Q,b5,b9,bad62,c0,c4,g0,g7,h,j2,p,ubd,ak,a9,ab,r,ai,y];linarith only[B,I,a2,a6,bad62,e3,e5,f6,g7,h,ubn,ubd,ak,a9,plusintD,r,ai,w8];obtain p2|p2:=p2;rcases A with A|A;linarith only[A,B,I,L,M,Q,a6,b9,bad62,c4,f6,h,j3,al,p,p2,ubn,ubd,a9,ab,r,y];linarith only[A,B,I,Q,a6,b5,bad62,c0,c4,e5,g0,h,p2,ubn,ubd,ak,a9,ab,udJ,r,ai,y];linarith only[B,I,J,L,Q,b5,b9,bad62,c0,c4,h,j2,al,p,p2,ubn,ubd,ak,ab,r,t,y];linarith only[B,C,F,I,bad62,c0,e3,f6,g7,h,ubn,ubd,ak,ab,udJ,q,r,ai,t,w8,y];obtain ubd|ubd:=ubd;rcases Xh with Xh|Xh|Xh;linarith only[B8,C,I,M,Xh,a2,b5,b9,bad62,d3,f6,g7,n,ubd,ak,udJ,q,ai];linarith only[B8,C,M,Xh,a2,b9,bad62,d3,d5,f6,g7,h1,n,ubd,ak,udJ,q,ai,t,w8];rcases plusintD with plusintD|plusintD;linarith only[B,I,L,Xh,a2,a3,b5,b9,bad62,c0,c4,g7,h,j2,p,ubd,ab,plusintD,r,ai];obtain r0|r0:=r0;rcases P with P|P;rcases A with A|A;linarith only[A,P,b5,e5,r0];obtain p2|p2:=p2;obtain C3|C3:=C3;obtain j5|j5:=j5
 linarith only[A,C3,P,Q,b5,d5,e5,h9,j5,ak,r0];linarith only[B,B8,C3,I,Q,Xh,b5,b9,bad62,c0,c4,d3,g7,h9,j5,p,p2,ubd,ak,ab,q,s2,t];obtain j5|j5:=j5;obtain b2|b2:=b2;rcases W with W|W;linarith only[A,P,W,b2,b5,d5,e5,g5,r0];linarith only[A,P,W,b2,b5,e5,g5,r0,x];rcases W with W|W;obtain l0|l0:=l0;obtain c3|c3:=c3;linarith only[A,C3,I,M,W,Xh,a5,a6,b2,b5,bad62,c3,c6,d5,e5,g5,g7,j5,p2,ubd,ak,q,r0];linarith only[A,B,C,M,Xh,a2,b5,b9,bad62,c3,c4,d3,h1,j5,l0,p2,ubd,ak,ab,plusintD,q,t];linarith only[A,B,M,S,W,Xh,a3,b2,bad62,c4,d3,e5,g5,g7,h,h1,l0,n,p2,ubd,ab,q,r];obtain c3|c3:=c3;linarith only[A,C3,I,M,W,Xh,a5,a6,b2,b5,bad62,c3,c6,d5,e5,g0,g5,j5,p2,ubd,ak,q,r0,x];obtain l0|l0:=l0;linarith only[A,B,C,M,Xh,a2,b5,b9,bad62,c3,c4,d3,h1,j5,l0,p2,ubd,ak,ab,plusintD,q,t];linarith only[A,I,M,S,W,Xh,b2,b5,b9,bad62,c4,d3,g5,g7,h,l0,n,p2,ubd,ak,ab,q,r,x];linarith only[B,C3,I,Xh,a3,a5,b5,b9,bad62,c0,c4,c6,d3,g0,g7,h,j5,p,p2,ubd,ab,q,r];obtain y4|y4:=y4;linarith only[A,B,L,P,Xh,a3,b5,c0,e5,p2,q,r0,y4];obtain d4|d4:=d4;linarith only[A,B,L,P,Xh,b5,c0,d4,e5,h,q,r0,y4];rcases W with W|W;obtain j5|j5:=j5;obtain l0|l0:=l0;linarith only[B,L,P,a3,b5,c0,d4,h,j5,l0,p2,r0];linarith only[B,I,L,W,Xh,a3,b5,b9,bad62,c0,c4,d3,d4,h,l0,n,p,ubd,ab,q]
 linarith only[B,B8,I,L,W,Xh,a3,b5,b9,bad62,c0,c4,d3,d4,h,j5,p,ubd,ab,q];obtain j5|j5:=j5;obtain l0|l0:=l0;linarith only[B,L,P,a3,b5,c0,d4,h,j5,l0,p2,r0];obtain b2|b2:=b2;linarith only[A,L,M,W,a6,b2,b5,bad62,d3,d4,g5,h,l0,n,p2,ubd,ak,udJ,r,r0,aj,x];linarith only[A,I,L,M,S,W,a6,b2,b5,bad62,d3,d4,g5,h,j5,l0,al,p2,ubd,ak,r,aj,x];rcases plusumn with plusumn|plusumn;linarith only[A,B,B8,I,L,Q,W,a3,a6,b5,b9,bad62,c0,c4,d4,g5,h,j2,j5,ubd,ab,udJ,plusumn,x];obtain b2|b2:=b2;linarith only[b2,j5,s2,t];obtain c3|c3:=c3;linarith only[A,B8,I,L,M,V,W,Xh,a5,b2,b5,bad62,c3,c4,d3,d4,g5,h,j5,ubd,ak,ab,plusumn,r,x];obtain C8|C8:=C8;linarith only[B,C8,L,V,Xh,a3,b5,bad62,c0,c3,c4,d3,h,j5,p,ubd,ab,q,r,t];obtain l0|l0:=l0;obtain D4|D4:=D4;linarith only[B,D4,I,L,V,Xh,a3,b5,b9,bad62,c0,c3,c4,d3,d4,h,l0,p,ubd,ab,q,t];obtain n9|n9:=n9;obtain ubc|ubc|ubc|ubc:=ubc;linarith only[B,C8,W,Xh,a5,b0,b1,b9,bad62,d4,e5,g5,h,h1,ubc,ubd,udJ,plusumn,r0,aj];linarith only[B,B8,C8,I,M,W,Xh,b0,b9,bad62,e5,g5,h,j5,ubc,ubd,udJ,r,r0,aj,x,y4];linarith only[A,B,I,L,V,Xh,a3,a5,b1,b9,bad62,c0,c3,c4,d3,d4,h,j5,l0,p,ubc,ubd,ab,plusumn,t]
 linarith only[A,B,C,C8,D4,F,J,L,S,Xh,a3,b9,bad62,c0,d3,d4,h,l0,n9,p,ubc,ubd,t,x];linarith only[B,B8,D4,F,I,L,Xh,a3,a5,b5,b9,bad62,c0,c3,d3,d4,h,n9,p,ubd,ab,plusumn,t];linarith only[A,I,J,M,S,W,Xh,a5,b2,b5,bad62,c4,d3,d4,g0,g5,h,j5,l0,ubd,ak,ab,plusumn,r,x];linarith only[B,I,L,P,Xh,a3,b5,b9,bad62,c0,c4,g0,g7,h,j2,p,ubd,ab,r,ai];rcases plusumn with plusumn|plusumn;linarith only[B,B8,G,L,M,Q,Xh,a2,a3,a6,bad62,d3,h,n,al,ubd,udJ,plusumn,r,r0,aj];obtain C3|C3:=C3;obtain j5|j5:=j5;linarith only[B8,C3,M,Q,a6,bad62,d3,d5,e5,f6,g7,h,h1,h9,j5,ubd,ak,plusintD,udJ,q,r,w8];linarith only[B,B8,C3,M,Q,b0,b9,bad62,c4,d3,g0,h,h9,j2,j5,ubd,ak,ab,udJ,r,r0,s2,t];obtain p2|p2:=p2;rcases W with W|W;linarith only[B,C,C3,L,M,W,Xh,a3,a5,b9,bad62,c4,c6,d3,f6,h1,n,p2,ubd,ab,udJ,q,r0];linarith only[C,C3,L,M,W,Xh,a5,b9,bad62,c4,c6,d3,f6,h1,n,p2,ubd,ak,ab,udJ,q,r0,aj,x];obtain c3|c3:=c3;rcases P with P|P;obtain y4|y4:=y4;obtain b2|b2:=b2;linarith only[B,I,P,Xh,a3,a5,b2,b5,bad62,c0,g0,g5,h,p2,ubd,plusumn,q,r,w8,y4];linarith only[B,B8,I,P,Xh,a3,a5,b2,b5,bad62,c0,c3,g0,g5,h,p2,ubd,plusumn,q,r,w8,y4];linarith only[B,B8,I,M,V,a3,a5,b0,b9,bad62,c3,d3,g0,h,ubd,udJ,plusumn,q,r,r0,aj,y4]
 linarith only[B,B8,C3,I,M,P,V,Xh,a5,b0,b9,bad62,c3,c6,g7,h,n,p,ubd,plusumn,r,r0,ai];obtain y4|y4:=y4;linarith only[B,I,L,V,Xh,a3,b9,bad62,c0,c3,d3,h,n,p2,ubd,plusintD,q,r,r0,t,y4];obtain x7|x7:=x7;rcases A with A|A;linarith only[A,B,L,M,Xh,b9,bad62,c3,d0,d3,e5,n,al,ubd,ak,udJ,r0,aj,t,x7,y4];obtain ubc|ubc|ubc|ubc:=ubc;linarith only[A,I,L,M,a5,a6,b1,b5,bad62,c4,e5,h,ubc,ubd,ak,ab,udJ,plusumn,r,aj,w8,x7,y4];linarith only[A,I,L,M,a5,a6,b5,bad62,c4,e5,h,al,ubc,ubd,ak,ab,udJ,plusumn,r,r0,x7,y4];linarith only[A,B,L,Xh,a3,a5,b1,bad62,c0,c3,d3,h,n,p2,ubc,ubd,udJ,plusumn,q,r,r0,aj,t,y4];linarith only[A,B,C,L,M,Xh,a6,b9,bad62,c3,d3,n,al,ubc,ubd,ak,udJ,r0,t,x,x7,y4];linarith only[B,I,L,Xh,a3,a5,a6,b5,b9,bad62,c0,c3,d3,n,al,ubd,udJ,plusumn,r0,t,x7];obtain C3|C3:=C3;obtain j5|j5:=j5;linarith only[B8,C3,M,Q,a2,a6,b0,bad62,d5,e5,f6,g7,h,h9,j5,p,ubn,ubd,ak,r,ai,w8];linarith only[B,B8,C3,I,Q,b5,b9,bad62,c0,c4,g7,h,h9,j5,p,ubn,ubd,ak,ab,q,r,s2,t];rcases Xh with Xh|Xh|Xh;linarith only[B,B8,C,C3,I,M,V,Xh,a2,a5,b9,bad62,c6,e3,f6,n,ubn,ubd,udJ,q,t,w8];linarith only[B,B8,C,C3,I,M,Xh,a2,a5,b9,bad62,c6,f6,n,p,ubn,ubd,ak,q,ai,t,w8]
 obtain a9|a9|a9|a9:=a9;linarith only[ubn,a9];linarith only[B,I,L,Xh,a3,b5,b9,bad62,c0,c4,g0,g7,h,j2,p,ubd,a9,ab,r,ai];linarith only[B8,C3,I,J,L,M,Xh,a5,a6,b5,bad62,c6,e3,e5,f6,n,p,am,ubn,ak,a9,t,w8];obtain ubc|ubc|ubc|ubc:=ubc;linarith only[B,B8,C3,G,M,Xh,a2,a5,a6,b1,bad62,c6,e5,f6,n,ubc,ubn,ubd,ak,a9,udJ,aj,w8];linarith only[B8,C3,I,J,L,M,Xh,a5,a6,b5,bad62,c6,e3,e5,f6,n,p,ubc,am,ubn,ak,t,w8];rcases A with A|A;obtain r0|r0:=r0;linarith only[A,b5,e5,am,r0];rcases plusintD with plusintD|plusintD;linarith only[B,B8,C3,I,L,Xh,a2,a3,a5,b1,b9,bad62,c0,c4,c6,e5,n,p,ubc,ubn,ubd,ab,plusintD,r0];rcases plusumn with plusumn|plusumn;linarith only[A,B,B8,I,J,L,M,Q,S,Xh,a3,a6,bad62,e5,h,n,al,ubn,ubd,udJ,plusumn,r,r0];obtain c3|c3:=c3;rcases W with W|W;linarith only[A,B,B8,C3,I,L,M,V,W,Xh,a5,b9,bad62,c3,c6,e5,h,n,p,ubn,ubd,plusumn,r,r0];obtain b2|b2:=b2;linarith only[B8,I,M,V,W,Xh,a5,b2,b5,b9,bad62,c3,e5,g0,g5,j2,n,ubn,ubd,ak,plusumn,r0,x];linarith only[B,B8,I,M,V,W,Xh,a5,b2,b5,b9,bad62,c3,e5,g0,g5,j2,ubn,ubd,ak,plusumn,r0,x]
 obtain y4|y4:=y4;linarith only[A,B,I,L,V,Xh,b9,bad62,c3,e5,n,ubn,ubd,plusintD,q,r0,t,y4];linarith only[A,B,I,L,Xh,a5,a6,b9,bad62,c3,e5,n,al,p,ubn,ubd,plusumn,r0,t,y4];obtain d4|d4:=d4;linarith only[A,B,B8,C3,I,V,Xh,a5,a6,b1,b5,bad62,c0,c6,d4,h,n,ubc,ubn,ubd,ak,udJ,aj,t,w8];rcases plusumn with plusumn|plusumn;linarith only[B,E,I,L,Q,a3,b5,bad62,c0,c4,d4,g0,h,j2,al,p,ubn,ubd,ab,plusumn,r];rcases W with W|W;linarith only[A,B,C3,I,W,Xh,a3,a5,b1,b9,bad62,c0,c4,c6,d4,h,n,al,p,ubc,ubn,ubd,a9,ab,plusumn];linarith only[A,B,C3,I,W,Xh,a3,a5,b1,b9,bad62,c0,c4,c6,h,n,al,p,ubc,ubn,ubd,a9,ab,plusumn,r];linarith only[d0,ubc,a9,x];obtain B8|B8:=B8;obtain p2|p2:=p2;obtain ubd|ubd:=ubd;rcases plusintD with plusintD|plusintD;linarith only[B,C,I,J,a2,a3,b5,b9,bad62,e3,e5,g7,h,p,ubd,plusintD,r,t,w8];obtain j5|j5:=j5;rcases y with y|y;linarith only[B,B8,C,E,Q,V,a2,a6,b9,bad62,e3,e4,f6,g5,h,j5,p2,ubd,udJ,aj,t,y];obtain C3|C3:=C3;linarith only[B,B8,C,C3,F,Q,V,a3,bad62,c0,d3,e4,g7,h,h1,h9,j5,ubd,plusintD,udJ,r,t,w8,y];linarith only[B,B8,C,C3,F,I,J,S,a3,a5,a6,bad62,c0,c6,e3,e4,g5,h,h1,j5,ubd,udJ,t,y]
 rcases y with y|y;linarith only[B,L,M,Q,V,b9,bad62,c4,d3,g5,g7,h,h1,j5,p2,ubd,ab,udJ,r,s2,t,w8,y];linarith only[B,F,I,V,a2,b5,b9,bad62,d3,g7,h,j5,ubd,plusintD,q,t,y];rcases y with y|y;linarith only[B,B8,C,I,L,M,Q,V,a2,b0,b9,bad62,f6,g7,h,p2,ubn,ubd,udJ,r,t,w8,y];rcases plusintD with plusintD|plusintD;linarith only[B,F,I,J,a2,b9,bad62,e3,g7,h,p,ubn,ubd,plusintD,udJ,t,w8,y];obtain j5|j5:=j5;rcases Xh with Xh|Xh|Xh;linarith only[B,B8,C,F,I,V,Xh,a2,a3,b9,bad62,c0,e3,e4,h,ubn,ubd,plusintD,q,t,y];linarith only[B,B8,C,V,Xh,a2,a3,b0,b9,bad62,c0,e4,e5,j5,ubn,ubd,plusintD,q,t];linarith only[B,B8,C,E,V,Xh,a2,b0,b9,bad62,e4,f6,j5,p,p2,ubn,ubd,udJ,q,t];linarith only[B,C,F,I,V,a2,b9,bad62,e3,f6,g7,h,j5,ubn,ubd,plusintD,q,t,y];rcases plusumn with plusumn|plusumn;rcases y with y|y;linarith only[B,B8,J,L,Q,V,a2,a3,a6,bad62,c0,e3,g5,h,ubn,udJ,plusumn,r,aj,t,w8,y];linarith only[B,B8,E,F,L,Q,V,a2,a3,a6,bad62,c0,e3,g5,h,ubn,udJ,plusumn,r,aj,t,w8,y];rcases y with y|y;obtain j5|j5:=j5;obtain x7|x7:=x7;rcases Xh with Xh|Xh|Xh;linarith only[B,B8,C,Q,V,Xh,a2,a3,b9,bad62,c0,e3,e4,g5,h,j5,udJ,r,t,w8,x7,y];linarith only[B,B8,C,L,Q,V,Xh,a2,a3,bad62,c0,e4,g5,h,j5,ubn,udJ,r,t,x7,y]
 linarith only[B,B8,C,E,L,V,Xh,a3,bad62,c0,e4,g5,h,j5,ubn,udJ,plusumn,q,r,t,x7,y];rcases Xh with Xh|Xh|Xh;linarith only[B,C,I,J,L,Q,Xh,a3,bad62,c0,e3,e4,g5,h,udJ,plusumn,r,t,x7,y];linarith only[B,C,I,J,L,Q,Xh,a3,bad62,c0,e3,e4,g5,h,h1,ubn,udJ,plusumn,r,t,x7,y];linarith only[B,B8,I,L,V,Xh,a3,b5,bad62,c0,g0,h,j5,ubn,udJ,plusumn,q,r,s2,t,x7,y];linarith only[B,J,L,Q,V,a3,b5,b9,bad62,d0,g5,g7,h,j5,ubn,udJ,r,t,w8,y];obtain j5|j5:=j5;obtain c3|c3:=c3;rcases Xh with Xh|Xh|Xh;linarith only[B,B8,C,F,V,Xh,a3,a5,bad62,c0,c3,e3,e4,g5,h,j5,p2,udJ,plusumn,r,t,w8,y];linarith only[B,B8,C,L,V,Xh,a3,a5,bad62,c0,c3,e4,g5,h,j5,p2,ubn,udJ,plusumn,q,r,t];linarith only[B,B8,C,F,L,V,Xh,a3,a5,b9,bad62,c0,c3,e4,g5,h,j5,ubn,udJ,plusumn,r,t,y];rcases plusintD with plusintD|plusintD;linarith only[B,F,I,J,S,a2,a6,b9,bad62,e3,h,j5,p,am,plusintD,udJ,t,w8,y];obtain C3|C3:=C3;linarith only[B,B8,C,C3,F,I,Q,V,a2,a6,bad62,c0,c3,e3,e4,h,h9,j5,ubn,plusintD,udJ,r,t,y];rcases Xh with Xh|Xh|Xh;linarith only[B,B8,C,C3,F,J,S,Xh,a3,a5,bad62,c0,c6,e3,e4,g5,h,h1,j5,udJ,t,y];linarith only[B,B8,C,C3,J,L,S,Xh,a2,a3,a5,bad62,c0,c6,e4,g5,j5,p2,ubn,udJ,q,t];linarith only[B,B8,C,C3,F,I,J,L,V,Xh,a3,a5,bad62,c0,c6,e3,e4,g5,h,ubn,udJ,plusumn,q,t,y]
 linarith only[B,F,I,L,V,a2,a3,b9,bad62,c0,e3,g7,h,h1,j5,p2,ubn,udJ,q,t,y];rcases n with n|n;rcases y with y|y;obtain p2|p2:=p2;obtain ubd|ubd:=ubd;linarith only[B,C,J,M,Q,S,b9,bad62,d3,f6,g0,g7,h,j2,n,p2,ubd,udJ,r,ai,aj,w8,y];linarith only[B,C,I,J,M,Q,S,a6,b0,b9,bad62,f6,h,j2,n,al,p2,ubn,ubd,udJ,r,w8,y];rcases plusumn with plusumn|plusumn;linarith only[B,C,J,L,Q,S,a2,a3,a6,bad62,e3,e4,g5,h,n,ubn,udJ,plusumn,q,r,w8,y];obtain ubd|ubd:=ubd;rcases Xh with Xh|Xh|Xh;linarith only[B,C,E,I,J,L,S,Xh,a3,b9,bad62,c0,d3,e4,h,n,p2,ubd,udJ,q,r,w8];linarith only[B,C,E,J,L,S,Xh,a3,a5,b9,bad62,c0,e4,g5,n,p2,ubd,udJ,plusumn,q];linarith only[B,E,I,J,L,S,Xh,a3,b9,bad62,c0,d3,h,n,p2,ubd,udJ,q,r,aj,w8];obtain x7|x7:=x7;linarith only[B,C,E,J,L,M,Q,S,a3,b0,b9,bad62,e4,h,j2,n,p,ubn,ubd,r,w8,x7,y];linarith only[B,E,I,J,L,S,a3,a5,b9,bad62,c0,e3,g0,h,n,p,ubn,ubd,plusumn,r,w8,x7];linarith only[B,C,E,F,J,S,a2,a6,b9,bad62,e3,e4,f6,g5,h,n,ubn,udJ,w8,y];obtain ubd|ubd:=ubd;rcases plusintD with plusintD|plusintD;linarith only[B,B8,I,J,M,S,a2,b5,b9,bad62,e3,g7,h,p,ubd,plusintD,udJ,r,w8];obtain c3|c3:=c3;linarith only[B,B8,C,G,I,M,V,b9,bad62,c3,d3,f6,g0,g5,h,h1,n,ubd,udJ,r,w8]
 obtain C3|C3:=C3;linarith only[B,B8,C3,M,Q,a2,b9,bad62,c3,c4,d3,g7,h,h1,h9,j3,ubd,ab,udJ,q,r,t,w8];rcases Xh with Xh|Xh|Xh;linarith only[B8,C,C3,J,M,S,Xh,a2,a5,b5,bad62,c6,d3,f6,g5,g7,h1,n,ubd,udJ,q];linarith only[B,B8,C,C3,J,M,S,Xh,a5,bad62,c6,d3,f6,h1,n,ubd,plusintD,udJ,q,ai,t];linarith only[B,C3,L,V,Xh,a3,a5,b9,bad62,c0,c3,c4,c6,d3,h,n,ubd,ab,udJ,q,r,aj,t,w8];rcases y with y|y;linarith only[B,B8,J,L,M,Q,S,a6,b0,b9,bad62,c4,h,n,ubn,ubd,ab,udJ,r,aj,t,w8,y];obtain c3|c3:=c3;linarith only[B,B8,C,I,M,V,b0,b9,bad62,c3,e4,g0,h,j2,n,ubn,ubd,udJ,r,t,w8];rcases plusintD with plusintD|plusintD;linarith only[B,B8,F,I,J,M,S,a2,b9,bad62,e3,g7,h,j3,p,am,plusintD,udJ,r,w8,y];obtain C3|C3:=C3;linarith only[B,B8,C,C3,F,M,Q,a2,b0,b9,bad62,c3,f6,g7,h,h9,j3,ubn,ubd,ab,plusintD,r,t,y];linarith only[B,B8,C,C3,F,I,J,M,S,a5,a6,b0,b9,bad62,c6,f6,h,n,ubn,ubd,plusintD,t,w8,y];rcases n with n|n;linarith only[B,C,F,S,a2,a6,bad62,d5,e3,e4,g5,g7,h,n,ubn,udJ,q,r];obtain c3|c3:=c3;linarith only[B,F,I,a2,a6,bad62,c3,e3,g5,g7,h,h1,ubn,udJ,q,r,t];obtain B8|B8:=B8;obtain C3|C3:=C3;rcases y with y|y;obtain ubd|ubd:=ubd;linarith only[B,F,I,L,Q,V,a2,a6,b5,bad62,e3,h,n,p,ubd,udJ,r,t,y]
 rcases Xh with Xh|Xh|Xh;linarith only[B,C,F,I,L,Q,V,Xh,a2,bad62,e3,e4,h,n,p,ubn,ubd,r,t,y];linarith only[B,B8,C,C3,I,L,Q,V,Xh,a2,b9,bad62,c0,c3,e3,e4,h,h9,p,ubn,ubd,udJ,t,y];linarith only[B,F,I,L,Xh,a2,a6,b5,bad62,c3,h,n,al,ubn,ubd,udJ,r,t];obtain j5|j5:=j5;rcases Xh with Xh|Xh|Xh;linarith only[B,B8,C,C3,F,J,Q,V,Xh,a2,bad62,c0,e3,e4,h,h1,h9,j5,udJ,r,t,y];linarith only[B,B8,C,C3,F,Q,V,Xh,a2,bad62,c0,c3,d3,e4,g7,h,h9,j5,p,ubn,udJ,q,r,t];linarith only[B,B8,C3,F,I,L,Q,V,Xh,a2,bad62,c0,c3,e3,h,h9,n,p,ubn,udJ,q,r,t,y];linarith only[B,F,I,J,a2,b5,b9,bad62,e3,g5,g7,h,j5,ubn,udJ,q,r,t,y];obtain x7|x7:=x7;rcases y with y|y;linarith only[B,B8,C3,F,I,L,Q,V,a2,a3,a6,b5,bad62,c0,c6,g5,h,ubn,udJ,r,t,x7,y];obtain j5|j5:=j5;rcases Xh with Xh|Xh|Xh;linarith only[B,B8,C,C3,F,J,S,Xh,a3,a5,bad62,c0,c6,e3,e4,g5,h,h1,j5,udJ,t,y];linarith only[B,B8,C,C3,J,S,Xh,a2,a3,a5,bad62,c0,c6,d3,e4,g5,g7,j5,ubn,udJ,q,t];linarith only[B,B8,C3,I,L,V,Xh,a2,a3,a5,b5,bad62,c0,c3,c6,e3,j5,ubn,udJ,q,t,x7];linarith only[B,C,C3,F,I,J,S,a3,a5,b5,bad62,c6,f6,g5,g7,h,j5,ubn,udJ,q,r,t,y];rcases y with y|y;obtain ubd|ubd:=ubd;linarith only[B,C3,F,I,J,L,Q,a2,a3,a6,b5,bad62,c6,h,n,al,p,ubd,udJ,r,t,y]
 rcases Xh with Xh|Xh|Xh;linarith only[B,C3,I,J,L,Q,Xh,a2,a3,bad62,c6,e3,h,n,al,ubn,ubd,udJ,q,t,y];linarith only[B,C3,I,J,L,Q,V,Xh,a2,a3,bad62,c0,c6,e3,h,n,ubn,ubd,udJ,q,t,x7,y];linarith only[B,F,I,L,Xh,a2,a6,b5,bad62,c3,h,n,al,ubn,ubd,udJ,r,t];linarith only[B,C,C3,F,I,L,S,a3,a5,bad62,c0,c6,e3,e4,g5,g7,h,h1,n,ubn,udJ,aj,t,x7,y];obtain C3|C3:=C3;rcases A with A|A;linarith only[A,B8,C3,F,I,M,Q,a2,b5,bad62,c3,e5,g7,h,h9,j3,n,p,ubn,ab,udJ,q,r,t];linarith only[A,B,B8,C3,F,I,M,Q,a2,b5,bad62,c3,e5,g7,h,h9,j3,p,ubn,ab,udJ,q,r,t];obtain ak|ak:=ak;obtain w8|w8:=w8;rcases Xh with Xh|Xh|Xh;linarith only[B,C3,I,V,Xh,a2,a5,b5,bad62,c3,c6,e3,n,ak,udJ,q,ai,t,w8];linarith only[B,C,C3,I,Xh,a2,a5,bad62,c0,c4,c6,e3,f6,n,am,ubn,ak,ab,udJ,q,ai,t,w8];linarith only[B,B8,F,I,L,Xh,a2,a6,b5,bad62,c0,c3,h,n,al,ubn,ak,ab,udJ,q,r,t];obtain b2|b2:=b2;linarith only[b2,c3,n,t];obtain ubd|ubd:=ubd;rcases y with y|y;linarith only[B,C3,F,L,Q,S,b5,bad62,c6,d0,g5,h,j2,n,ubd,ak,udJ,r,aj,t,w8,y];linarith only[B,C,C3,F,I,J,S,a5,b2,b5,bad62,c6,e3,f6,g0,g5,h,n,ubd,ak,udJ,ai,y]
 linarith only[B,C3,F,I,S,a5,b2,bad62,c6,e3,g0,g5,h,j2,n,ubn,ubd,ak,r,ai,w8];obtain w8|w8:=w8;rcases Xh with Xh|Xh|Xh;linarith only[B8,C,C3,I,M,V,Xh,a2,a3,a5,b5,bad62,c3,c6,e3,f6,n,udJ,q,ai,t,w8];linarith only[B,B8,C,C3,I,M,V,Xh,a2,a5,b5,bad62,c3,c6,f6,h,n,p,ubn,ab,q,r,t,w8];obtain d4|d4:=d4;linarith only[B,C3,I,L,V,Xh,a2,a3,a5,b5,bad62,c0,c3,c6,d4,h,n,p,ubn,q,t,w8];linarith only[B,B8,F,I,L,Xh,a2,a3,b5,bad62,c0,c3,d4,h,n,al,ubn,ab,udJ,q,r,t];obtain ubd|ubd:=ubd;rcases Xh with Xh|Xh|Xh;linarith only[B8,C,F,I,M,S,Xh,a2,a6,b9,bad62,d3,f6,h,n,ubd,ak,udJ,q,r,ai,w8];linarith only[B,B8,C,M,Xh,a2,b9,bad62,d3,f6,g7,h1,n,ubd,ak,udJ,q,ai,t];linarith only[B,B8,C3,F,L,M,V,Xh,a2,a5,b9,bad62,c3,c6,d3,h,h1,n,ubd,udJ,q,r,t,w8];linarith only[B,B8,C,F,M,S,a2,a6,b0,bad62,f6,h,j2,n,p,ubn,ubd,ak,r,ai,t,w8]
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem _Y (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .ha k l s a d o i b yy P R H T v)
 (al:umA .ha false (k+4*H) o l a g yy R T v fee):
 0<=9*k-3*l-9*s+4*a+6*d-3*(a%2)+38*i-8*b+8*yy-3*R+9*H+4*v+6*w:=by
 have ab:=row_i r pr
 simp only[grade] at ab
 have a9:=kMa r pr
 have ai:=kEv r pr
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
 have aj:=r.ke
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
 have ak:=K0y r pr al
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=al
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine a7 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aw;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-am r18;omega
 ·clear*-am r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-ap;omega
 ·clear*-red;omega
 ·clear*-av;omega
 ·clear*-r0 r13 am r18 r44 r5 r6 r7;omega
 ·clear*-aA;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r20 r8;omega
 ·clear*-r18 r25 r43;omega
 ·clear*-r18 aq r41 r43 r8;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-ty;omega
 ·clear*-tw;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf nl;omega
 ·clear*-previous;omega
 ·clear*-pa;omega
 ·clear*-pc;omega
 ·clear*-pd;omega
 ·clear*-pe;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf nl;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf nh;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ab;omega
 ·simp only[ue7] at a9;linarith only[a9]
 ·clear*-ai;omega
 ·clear*-r26 aj r0 r11;omega
 ·clear*-r0 r7 r6 r5 r13;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r3 r0;omega
 ·clear*-aj ao r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-r33 r0 r3 r5 r11;omega
 ·clear*-aj ao r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-;omega
 ·clear*-ak;omega
 ·clear*-aj ao r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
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
private abbrev JA:=jD 1480589 0xc1873ff96ae6fcfebdde9acb812001f0140f17bf00c1821ac0523c5cb782
private abbrev JB:=jD 399237 0x1673f0ce60f08
private abbrev JC:=jD 1573773 0x577848eaee3e7877831e9be41bc06753f35de19049e4b57f286364fc89e8
private abbrev JD:=jD 1749906 (n75 ["(3=;x_U}?XBOS<<md","76u|cZ~fOubVI^4An","}/A8TKn~>p}A1.:U"])
private abbrev JE:=jD 1745806 (n75 ["Hj}cRb.HM/b|k1=",";S*GS*$~>+=?F\\<","((~DP8d<LV[h*L"])
private abbrev JF:=jD 1472399 0x816da6fdf907a69bfad7c20dbd41cb80c2144ce146ac153005e028660f081a7b82
private abbrev JG:=jD 1880975 (n75 ["GQX+G2knLlCI(`0","9?b|q']'L)k<Pb=","^'Qj#Q3FUF$*McI"])
private abbrev JH:=wVD (n75 ["unU@03s~j$8x89N","7dF*&?iQXdA`$c$","pa7H8O3:h~d,[Yy"])
private abbrev JI:=jD 1074064 0x1d6393acc2ff4c1f782011dd20c07fe632807f4c1d66b18d98549075752
private abbrev JJ:=wQd (n75 ["$RdBa5,Q{;ir=zd","{Ba>+sgH{Gc:Iqt","tQt/bhGj8leZf"])
private abbrev JK:=WD 50 (WD 44 (jD 1745808 (n75 ["1dA/Sm1+l~EA}>(u","qy4aZ:[vcQ96L,;X","Rq$hyE6L381d/O"])) JJ) JD
private abbrev JL:=waB (n75 ["$*/ShO<^iQ&molV%J","C\\jl;*(c'Fk>k2PID","evrJKRA7DJkp;Df"])
private abbrev JM:=jD 1471375 0x4a6243b6b80bf28e0f7e3031e81e5ba1b5936b464a290f7945f335b6bd3c7a
private abbrev JN:=jD 2008977 (n75 ["M^7[bL\\6ctXSBJzr~d;","dpxL&(]`Eat@n&k+]\\2","UdeSzQJ5\\@.d{\\#wk"])
private abbrev JO:=jD 1880978 (n75 ["+h\\aD$EjEX+:>zR5[=","nj3\\)7Y\\|I\\36w>4{^","5M|fJmiYX>{^`%~}it"])
private abbrev JP:=wES 0x408a249256
private abbrev JQ:=jD 1885067 0x1bbf99cf6221b5c79c0bbb18a0b1804f93f2f63ea2dc40dd15fd9bb7a
private abbrev JR:=WD 332 JQ (jD 1881364 (n75 ["$O#mWD=vS~uReA*}C","2,12ZKUBduuUAHs~+","\\+\\KJpuq%pFFOSn%{","XJKb`~4.l;)D_t4"]))
private abbrev JS:=jD 2286481 (n75 ["%$#eQc{Wk_fwq5pq+:<]","A^:}1(it]RW:,:[BsN&Q","'`w~c>e7'_3lvVA{{Ym"])
private abbrev JT:=jD 2020242 (n75 ["0Apitk8207OXUJ>RiJ&","Hn(n}Z[qVHF\\{*}FS*(","cS/VYH#Lm91(CPZ]tNF"])
private abbrev JU:=jD 2098325 (n75 ["$7j,5F'zzj1>[vz:q8","'ND_jcfNWNu(jBF}U4","pqp`&S]:`p|jHWsfv`","25&[kYWV0;[Pi/,~,1"])
private abbrev JV:=jD 1181326 0x1a3bf4622ffd1fa23bc9209fc10088d11f2a276c370834517760c7c0
private abbrev JW:=jD 1180815 0x68c17fe8ef4619bf4615bc460bfc9227f100a345f2a9db3708d1577631f0
private abbrev JX:=wBm (n75 ["%\\Y?yMY){,gBNO\\D~","Y3GsJK?lm3Lo04=$5","dml`CZzbwIC,@.uJ)"])
private abbrev JY:=jD 1885841 (n75 ["$y1*{$aEYpuP'CK5gq","1LO9(pLkfy%;|MC<M&","Fa|wD{61uf]}bUN/'="])
private abbrev JZ:=jD 1746572 0x1ad065fcd6f6e78f6b6fff4975e3081b1c5d7614c704a98036fc935bc2
private abbrev Ja:=jD 2008212 (n75 ["(iK^`p'2y^^Rj{Vz","'56Wf:DVbSP1a8qx","5$M\\%PlCtT_z('2J",":Fj6Zr{P||3Cch}"])
private abbrev Jb:=jD 1311891 (n75 ["4(lWMt&3<LsVz11I","U)Ml5YG(eE(pnYf3","kH6`7@ImhIs2an8o"])
private abbrev Jc:=jD 1480333 0x8976747fd17888ca600817b810a89458534808c82d1818c876082
private abbrev Jd:=WD 332 JQ (jD 1741971 (n75 ["M;9%f2A`._B73j9zVyE","Hu{UHuG?@S2=IjefzFs",">oz:/`r}P^C_?eU}h"]))
private abbrev Je:=WD 204 (jD 1311891 (n75 ["{s]j'oYYf9g&A{KKu","mH5gm9A;%Z~&@]~e/",")cGsfgSaP>L$WqibC"])) Jd
private abbrev Jf:=jD 2155665 (n75 ["4tw{_#Fpq_&Ad<%x]u3e","VVW4`By^Hea7)=|;m[fj","6m;TK<`N:6/9\\Nq]qz"])
private abbrev Jg:=wES 0x408a4ad38e
private abbrev Jh:=WD 199 Jg (wBG 0x232548e)
private abbrev Ji:=jD 1882003 (n75 [",HdoO`M\\an.*B~fvo|_6",":YT^[Qo&??wjfO^F:5zq","_:CdeLRmW;6TSI_tGKq"])
private abbrev Jj:=jD 1614993 (n75 ["+Hyo3Ff9#V<`Z|s'","{*.pa(0[l8%sm)sJ","Ln5QC8BzWGN.)0V"])
private abbrev Jk:=jD 1606546 (n75 ["+`rLFq4yB*0D8#&r@","QbkpT*q:5o:SPE$/x","UU}<B`$e2L4.o#~"])
private abbrev Jl:=wa2 (n75 ["KA[J]gwyY.A#%}+C(0c","|>M^woY`r9H.uI`Lq|T","Zk6m*HOSEf)4Cy8Ph]N"])
private abbrev Jm:=wNZ (n75 ["$XJeh@ERPF;zt3/#k","e8m7Wg9g$CI,0T/D'","qQ]bk4iL}QbCV9GM"])
private abbrev Jn:=jD 1610774 (n75 ["lV=+TlklTQV,na&#unIf","K`[VQsoD?y7o(,2vC_{W","Xr2C}KfdeY:>DPQ(F0Z"])
private abbrev Jo:=jD 1881110 (n75 ["%RQ*eVV#L`a\\hXP_nP","4.xeQMn/T8xqB;%./d","7&<l9k`$vpmn{z$afL","ozDoJ}]p7G4U@XIa"])
private abbrev Jp:=jD 1610643 (n75 ["v422D.:O1RWpnN:]O","^bX~44.w*[BW12:JA","A#o6lh;C}(+@e.1q"])
private abbrev Jq:=jD 1070097 0x9b311ff04af7b81df5fdfc42ff461efca0bbeb2ada5fb4d9bbe656e53d3f8a9cea0
private abbrev Jr:=jD 1881110 (n75 [".1vtCFVQ}(fI0oj_y","*\\aoy&dGpFX9R,)Ak","y$GAnBO)A;JkHD[pE","aCOY[1qo/eYp4S%+["])
private abbrev Js:=jD 1880976 (n75 ["I8d.SL6?4c|>RS#}","\\oYRJdVKRUhraib7","\\[D%h5Iw(7<J7l:'"])
private abbrev Jt:=wVj (n75 ["$k'#r3_dTdoEPWczc.r","[_'1/0%]^GXR$ja:(0\\","Vke|m`Pt}~.wjdPcHL"])
private abbrev Ju:=jD 799883 0xea2e2c37c3f7930d1e7c17f927527161e6
private abbrev Jv:=WD 332 JQ (jD 131972 0x6d9dfeb)
private abbrev Jw:=wN8 (n75 ["${C}>eufpwM7TxY,","Gi#OqqQZ<>aj%Biu","7CrxsU'eCYwy5N"])
private abbrev Jx:=wC6 (n75 ["*jwO%6mSwwv,#3anRK","hteT_?K@hg*.%N\\wtL","hT=C=,n~LX;]3IdTA_"])
private abbrev Jy:=jD 1885205 (n75 ["$4nG1#9t*?v/[/7jx@","DEhw`p'|>n0|zxM0ye","omYo=ioXyBMTjPlz8<","MtFh#YruX|4|c%)Pf"])
private abbrev Jz:=wBm (n75 ["<Sxa^2Iy=0n4t4AJ,m","*P~JVUE@<deu3tPUky","g/+jMbTwVx5i7LfHb"])
private abbrev J0:=jD 1614871 (n75 ["$@W=%QGM#R'[&/*G","(u^?Nb\\3)4OVgyoI","tah#|Y69UO6g(q6M","m+YAYSZ^nAPsao4"])
private abbrev J1:=jD 1614739 (n75 ["/7d(z_./.h[k_wt%9SN","vK#Lo$NdscRZayS$ttc","Y5La5dh=rNyg_eHF>"])
private abbrev J2:=jD 1745942 (n75 ["QF`8|Ws\\wl_.sMTs","]IFfSPV0e.fmR$0|","i^GIGS*WyJ^]s+Im","@XB@wI{BPcvfXX6"])
set_option maxRecDepth 19000
private def bKA:=tree85 WD (fun i=>[JA,JB,JC,JD,JE,JF,JG,JH,JI,JK,JL,JM,JN,JO,JP,JR,JS,JT,JU,JV,JW,JX,JY,JZ,Ja,Jb,Jc,Jd,Je,Jf,Jh,JJ,Ji,JQ,Jj,Jk,Jl,Jm,Jn,Jo,Jp,Jg,Jq,Jr,Js,Jt,Ju,Jv,Jw,Jx,Jy,Jz,J0,J1,J2].getD i JA) (fun i=>[((fun t=>jD (t%268435456) (t >>> 28))),(wBG),(wGm),(wQq),(wES),(wOb),(wHf),(wOR),(wOW),(wXx),(wVH),(waZ),(wXf),(wSJ),(wEJ),(wMk),(wXl),(wYA),(wIh),(wTZ),(wa2),(wFH),(wMm),(wVj),(wU8),(wSk),(wHe),(wVM),(wR8),(wLF),(wKu),(wPq),(wHg),(wFn),(wAO),(wJq),(wKQ),(wC6),(wIp),(wDz),(wNZ),(waz),(wBM),(wR5),(wOm)].getD i ((fun t=>jD (t%268435456) (t >>> 28)))) ((fun t=>jD (t%268435456) (t >>> 28))) 9 6 6
set_option maxHeartbeats 140000000 in
private theorem a8 {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0<=i)
 (j:0<=b)
 (F0:0<=i-b)
 (x:0<= -i+e)
 (b1:0<=1-e)
 (B:0<=H)
 (N:0<=1-i-H)
 (d8:0<= -H+e)
 (b5:0<=a)
 (I:0<=a-z)
 (d0:0<=z)
 (b0:0<=1-z)
 (d5:x6B o g m)
 (C:0<=k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<=1+2*d-o)
 (a2:x9r a d o i)
 (t:0<=yy)
 (b2:x7Q g yy)
 (q:0<= -l+2*s-o)
 (h1:0<= -d+o-z+i)
 (L:0<=k+3*i+T)
 (e5:bZm l i m)
 (Xh:bZG s yy R T g)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (h:bZh l a o R g yr)
 (F:0<=a-o-yy+R-g+zz)
 (c4:x7y a o yy R g zz)
 (d4:x8R xr yr)
 (J:0<=2+yy+v-g)
 (g7:xfl k s a d o z i b)
 (g0:J4z k l s a d o z i b yy H v)
 (g3:J8k k l s a d o z i b yy v)
 (G:J4H k l s a d z i b yy v)
 (j2:J7p k s a d z i b yy v)
 (a6:J4F k s a d z i b yy v)
 (s2:0<=rA)
 (S:0<=2-rA)
 (V:0<=yy+v-g+rA)
 (j3:0<=rE)
 (a3:0<=2-rE)
 (c8:x_r yy g)
 (b6:x8v d)
 (d7:bZH d)
 (c3:xc1 rA)
 (e3:J6q k z)
 (P:bZH i)
 (B8:J8x yy g xr rA rE)
 (j5:J5f yy g rA)
 (C8:J9B k z)
 (k1:xc1 rE)
 (x9:J7D R T)
 (w6:J96 yy g xr rA rE)
 (n9:J9a yy g rA)
 (l0:J6S yy g xr rA rE)
 (q1:J9V yy g rA)
 (r6:Jb2 yy g xr rA rE)
 (x3:0<=40-k-2*z\/0<= -44+k+2*z)
 (z9:0<=52-k+2*a\/0<= -56+k-2*a)
 (A0:Jd4 k z)
 (D0:0<=12+yy-g+rA\/0<= -16-yy+g-rA)
 (E7:Jaw yy R T g zz rA)
 (E8:0<= -36+l-2*a-o-2*g\/0<=32-l+2*a+o+2*g)
 (x7:0<=4-R+T+xr-rE\/0<= -8+R-T-xr+rE)
 (z7:0<= -4+4*yy-R+T-4*g+2*zz+4*rA\/0<= -4*yy+R-T+4*g-2*zz-4*rA)
 (C6:J9U k z)
 (z8:0<= -32+l-2*a-o-2*g\/0<=28-l+2*a+o+2*g)
 (w9:0<=4+3*yy-R+T-3*g+2*zz+3*rA\/0<= -8-3*yy+R-T+3*g-2*zz-3*rA)
 (ubc:bZC a e i m k z)
 (ucr:bZR e g o d)
 (aj:0<=1+o)
 (ubW:xvs o d)
 (ak:0<=1-i)
 (ubn:0<=1-b)
 (ab:bZo b m k i)
 (udT:Jbi R)
 (ubp:Jbb d R)
 (uhI:0<=(-2)-(v-1*g)\/0<=(v-1*g)-(-1))
 (ufy:0<=(3)-(d-1*g)\/0<=(d-1*g)-(4))
 (ai:0<=v-g+yy+zz-xr+rE)
 (a9:bZM o g m i a R)
 (udJ:0<=2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v):
 0<=59*k-42*l-15*s+20*a+34*d-17*o-5*z+244*i-42*b+52*yy+26*v:=by
 by_contra! bad62
 exact IntSum67.M71.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf w) (.branch 16 (.leaf g) (.leaf e))) (.branch 19 (.branch 18 (.leaf m) (.leaf π₀)) (.branch 20 (.leaf xr) (.leaf yr)))) (.branch 25 (.branch 23 (.branch 22 (.leaf uu) (.leaf zz)) (.branch 24 (.leaf rA) (.leaf rB))) (.branch 27 (.branch 26 (.leaf rD) (.leaf rE)) (.branch 28 (.leaf rF) (.leaf fee))))))
  yqa
  (WD 23 (jD 1201291 0xaec217f567025f4dc5ac53c9df02915f156d64f2) (WD 47 (jD 1475723 0x15dc2d7a7a15bc2cec13f99f8a9b0dfc90ac7947dee3b28) (WD 76 (wBG 0x212d198) (WD 58 (WD 24 (WD 56 (WD 53 (WD 82 (bKA (n75 ["9[A[;.&l'?3#kl7[o6CF","3x>g[U'Y3(d9UOIpXcA6","eM#WFb2x(@3z~+(hEWbP","exd_[kZTcS3?Ph]LHM]R","K;Gb%P>dAsn/zhy}6K2M",">LCGe1KeT=wd%3$1~(?]","h;\\;VNpwe^;xq}iFecw=","7XGkHYulEx(_6ERH7rip","\\P<AE_dOo;LFv028+VZz","q7/ODauGf],Gm$JfxKH<","M^fr{e^<6g.mq2@]|~)C","_\\40c+)+dYzr*sX[]MhF","|]qek3|%48]88$#x+Ybu","1o*L.l9|`pb#Z(K,o|(*","IIkef\\7*,i.4<rM73Xm\\","[ICn+vRhCw27/m&,]P`6","[Hi)4Wy3FHTeA9N;1j]t","79_L2uE\\=VLbd(z*m}i+","3=eqZ?GQHb;=he7,oN~U","iicR({T<1{[+#%v]YrmG","&kg>;%v9Z0mb#5_?npT|","ktSZLC>nS{qRdmmT.>89","pr6zL037qt^qWpt%3.gD","xgN_enzs5u*i[,;G(Y}]","s=cgNAoveD`G\\AbW8lhp","DK/Jdh<O$l]eUJ?fb40Z","bGL5K#t+&~1C@U0sWEqJ","g04b_*(Y,v]M~ST,?cve","?**~'V`HV@72GF5IKq~h","59z%{qQ?)UtP#oa0DjGK","%.bg%RKsNqz$gmn%4H[X","{^9~X+6m4hlA&j~FElO3","E_J1Mm=Y,UDaNQ'hN};i","[.@X#w8[w_gQH:7wXU^s","<tiH|iaW4QL^ddDJM3N9","n4+PSo'gL'<d^XMM~1Sq","*ksJ+'y4nk?EK3DJ>|h'","'beBEBep"])) (bKA (n75 ["9M>d`e=6bwoqK$1sJ$?}","w#t#55L%i]jtT~(K9KPl","K^#d#x_Z?c5TTS_RlDZM","6:m*ge}RI/\\^TX;0V2rQ","o:;b\\#*q_&[.Me@)j[8u","u3X`Ll:&2]N[1DUZw<1u","J+lY#<zacskIHII_g[Dt","Wd:L.*y]R?<O%UqHD+7}",".BkyC^8wo;i:Kb*8/R+W",">_DTH|98J8S0C./4].NU",":/$=\\#m}4,qxd;aL%%OB","ghb@929x$(vs:eOo6MbH","jS.w1J]6qd[>?M\\aLP;`","y=KkzD%s_}zGhX\\SuUIk","uT|T)~jC7XLaalVN|~R:","{f_#ux=saT.8n=[ub&;#","0j^IYJjdA]Jt];@|zR?X","e=K$q@jOpl9M=xbkhi_i","y?972Khf0m4|tJM$Z(]v","`op}|za[==pe~U#=Y}nb","wbM{<h,,uXajzk}3%<:R","kGYg+t70CZ]Qkl`&5[p5","NQNx<E[0exA}oecs~\\kt","q2VGkfObJ:P&L9UPQy~9","$P'A.nDHlz#yq48;o?_B","{N_Z]2iFl4#]Y]j=QE$t","<X`YFa\\O['\\l)[[/]|3|","K9@}|`KgGFlkA~b%&s[p","^hM0I89r5Qvq\\C>\\I<ka","DC0jSZMb@XkDp`=:2JgR","i+ob<YT0:QO1[9'4P~y|","WPiv)mz`O~b(B5?O^wb[","tp2ak<Oi$IerJO[y6+.Z","s;*zxnN_S(FYS>CeHBTe",".1i?`~9hP0\\zGDOA1xrQ","bNF<U|Z?k8j4JE#(y3D5","9D]2rDJAiWWQ[C4I%iD[","e>O}d~V1yC24cJ,|EY%U","N/EyABz+<$bl?pjCy#OA","%=J_mhnn;^I@J2$/T(S?","^)k:})\\,w1uG<<,Y/Y^e","Lq'39aG5]/F]]Yg2:)5*","tB9Nc7|1VZuZ;'uy5O)?","L{$K+j|[tCIyl&?rG\\}j","emzzIoe.L4P1#|XS7jNU","QH9`\\cR3?%r%C>Ls3?`W","xygw/,UI)&uCZc)HlGCt",";6OUsk#>.;B[o>GUC}n\\","M]RGxa_9lk<Yq\\]$fO/v","Xq<1aAAY`]E6Avi?`wpk","F_A?W8$U?~XILV%i(?c&","uEm.E>;`D.=qK|;tT`1<","{Gn8*r,l~W}Cmzm*GUxg","q9V1n,X%9+y+o(TkW2Vw","N,JK=gEFbcI@af'@>,Ty","M^w:gz;@R2pPQ~t|63/?","1S,b|%h.G4hV2$Kl3}AA","~8k@$D<'Z4QdN+ffLO7H","SD=Q@C+c@uA3Wxm'i0.X","C?xZ'J')~UUS}TNKaJMS","@RfE+_n5*<4Jkmt_jSv=","Xs60Ttyccgn}835YFH3L","\\)*XdWAM>f)VVzQ0h(KC","H=,pj9Zz5]Z2m,;W.^6f","$aqDcL6BCY*F`HALrf'.","'a{\\RZY\\qrXzqhBQj@3P","\\O;$@&~1tEXNUw,wVE+L","r9o.k$3u.g(Ux+o0V{CI","]'orzmDAAt)?8E^LH*Ng","m9T5?CV4>aMlz,T+BO~G","Su=L*V(^g+6Ue&0#`}+U","F~Jx>>>n{gVe4Ow'y"]))) (bKA (n75 ["30cH_|_,}53.E{Ipsh",";jv3f=m5k@]V6{7vN@","YVU@M.}jgi\\|:VIAnq","dln:6z,u#VU(Y)^(^l","%GLY;52}v4lofT,s47","1KNdsR*$3Y.cc#u8"]))) (bKA (n75 ["nl1K[=M%P_ZvWT|J#DjY","?tS_Qa1qzu[<.xtH>2mu","JAcEL183&YC8Vf\\O<HC5","kGw+RIKXxg\\c6Ne4Bij6","[A>s5.$5V7|+ZO{[bDIa","aV&g{zr^kP8C?_x*;62*","bOIv5e?vHGjedK]i_b_T","R`6++_~grM&mx[{F}1wU","w'IR;Idz\\i_gt{p2x0TT",";t~O(l_%8_Sz:O/ih;nQ","&d1<Dt~`f8R*[j&fmPHM","R/64#nb/QKz>XCYN?/$L","A}3MbKs<A&HJ9[54['nc","3<=?ogsL1wj3Rema?.'4","0WnFzFL^L$7]FX_~D`f0","4/,;*?'t;1bis0N^0dcB","{?x9gc3bls=31qZ+x'hf","ocmU1eM/t/HA<RrQ9)&M","aCT?/2y<kt8'#d*Dm/m:","U+)wKW%J7_zTl/H0aQ$?","tX`/59f<7'3,Wc{a)d$k","uR#`?g$GO19mBJ.4B#Qn","gh0EtSC.R(j;Qz5a1wAq","aVxJ|\\R*jA_V18T%zW[Y","cGg\\nbb:.p<,/#0G]}I6","21i.xA{PSMzCc(I[`Dq,","|+6qz2y'`NE_iDN4G7"]))) (WD 78 (WD 66 (WD 49 (WD 151 (WD 50 Jf JD) (jD 1573781 (n75 ["$}CsD}qlkgP4n{{PX`I",".0i=wO|9p6oO3#waMur","`n#qz;w7orBvA4wZ|J"]))) (WD 30 (bKA (n75 ["*RcF2+`N[8|B_<:t'eR|","jup:CwOGU$G=I8`i1(J&","E.bDu_jC'%j#DP89`=tm","ZNMD5v~>*r3\\UoCSMgb[","*j^LvnJUB{CT/>(V>u;[","'p,`Bvj:#1v3<{:2bpID","VNi>m>>(tA'r^l}]>t9m","rlen^{f1k+AxV#TO4RxO",">Xtlm;mM]}z0iRL6[fqQ","z{(<G(nE|;gy/qn,j=d.","g;5V\\)*e8l5~|;ut4`?~","8S+oydEzZ[YTiaW}Eva>","gD#D$JXwa`&Hz1db8x4e","=fsM:cc1^ImPu+j)@Sc7","LAB6QcLUdnSHFV)&Lnhc","H.jt_d'<;7Z~FslE2p&U","ryVgD3[*n}.t{mPwGbU8","oD?tY'u1y51zg4ENeFl9","g6xG"])) (WD 52 (bKA (n75 [",m~oN_ctkl5fJo,>e$wc",")^MSj<M#]Nr=>U.'\\e.C",",cJFoSq:B`M_*MkN=Eq,","tohvRH*~+Cn]=JLE*v4}","{18\\b<djUS(%62>\\L.`y","j_u'Z5\\5rO@?ev%=r3wc",")L=Sdo~yMpAvT$%&H+Dg","(p\\?Q+p47.@I/rX{:o4H",":0Rn&3t&/%vi(4.n1p]l","d?`4?``<`zJ%MiC+cb[R","*,@F|~WrNFdj,zyYBL4I","#8hV6Uw53<L[.=/D&|[/","R.iO%RWy.CorZ<~[Egt7","sFh))00D9BeU(n`Zdt`5","#iOdyAa0tja$aLWo%*._","W(jm{lfSd7ky:|lym5Xs","#CQp/1+F%7w@*@G0R.G4","f2S2m7j$mI0,|A?8YfZ8","||_lsO1p(HljnX@>`o3v","'=pe_=c8byS3IRMiQ1sZ","CL?,KT,j~H<fa;.N,20o",":AnK$}$MK6~}`WKhRb^j","|zGra$/@NA@fS2*Li*(\\","'0f8M8W&v9=/faVS=DQn","_U~iMzJ@1N.q@@g#~;VZ","HMWjT~w"])) (WD 46 (bKA (n75 ["%%&lkO/9v9'6>m\\E[fc~","M|6'KRpbm?5)+*7D3d%4","_r/^R`tlfMd:<NiHa1vJ","i__X9;y54iwQg@ACS@,y","Uxjz<cylloyAS8x<p{CN","~Koc\\.fhy=)_#57KojrL","C{b$ErXvhhmd@)Na|q.1","8QK3uGm?;9`9U7zuRsWA","NAO8h{9/W:C)CbCTd0XT","A_];[;maG8>/3gG6jG_~","Z:mN{9*}l\\;550"])) (WD 56 (WD 43 JO (bKA (n75 ["/$qtPq/\\l9uIx%[0#3Ah","+&dX@l@^]oOYZvm%9sye","f~%/(d4jyk35$o}'%mNE","/V..w~}OM?i6s<W:_e|8","%jFy:T,r|RV*$~>V+DBA","1`/SKI'2B_PP&oZ~5QA=","1>s9@tzYH<G%RyI*r=yn","c`KR\\;>H@o8$#<y$LW2V","qun4|*8&_^p|1w^4rOF2","SR6$\\uRq(8#8PB=o^6~J","7L$3abIRMfpvRy:m~nwP","tpM*vt5R3:vU]@D2>oAv","Q\\N[Mv:;?,Q2}w75n\\ic",".KPLvotav>tJJOKlr@tn",",Z6mT;=uI/r5S{q)TE_v","|jGd'tl#.i9,I<ERrx'k",",,^b5{;F@EgLV]T;,c;=","=4OG{H5E*mozod&Qk0t8","QPk`OPf((^M}QSF$VkUC","A##cPi0WvVGTGw~1F{W)","pIGl,0Mvt6[CT+|d>1cR","..x2TYa2+0)Z1e&%,$*Z","nhC5QgV:*<m{5si\\_Fge","//?ZN4`J[Ni}2UWVY6d}","=o65w]ZNjq>{f{8&%N.Z","dk/gj|j~ioYJ</K;rVg1","Gz8cJ_SLM;k|mU^h^;=0","@N2x7W_T|jag65so;H4`","#ON.1ntEyX+qj;O/k`V%","av:@gk48{/^|U>`(^R.p","iB+2\\2PDFBci4imUe%3m","k]?7i@hg=GUI3a%a=ec=","o@M\\D\\v6Z`5e6E8e6Y1C","k]#'jB9b6CCOyRhfmOm1","0p_l/\\32s/g8#i|.3h'_","E5vjw@c+D@hnyy(b]NdW","KxH|Gx;Y$#T5c@h`SZ{f","f~JmD24<=j_O/vlvvh'j",":IUa}Ud+_D;o}ip~R*W*","X}yRIS]zTjDVsc.~B$hN","T]Bb#<WqSB+$alghT~fi","&]lY^a,f+0+mE5YcHc,n","\\KF^5BQ`^$RMIN4=UaXR","MLG^w(Ws9KUNrZ=qgu?:","VG*h8Upcnx5S/}>'(6R1","q]4C3p@uMAoXdZdsl:bP","z6^<Cy_P%3?fO3tN8N.r","I^*6'190h3e&Yt~BCx%u","xw>CS&lk2#oLtV9<v'?P","K+6|,RBKDUu744CQlitU","IAQ90j{K6{^B6<.RPOj*","2/CE8%<,~f3}GCIzu(Xw","']hq|~\\G,kkt}tLz@tW}","k|3:u.=_FEn;O~EWYr=K","uP*3(Z'$\\TAyhHD[kDi=","R.WH=1&KFA8#EJR~.^[{","JN+~^n(DpvcZy5oqUpb_","r(U_yfM50t'5zm]5wN1r","gUiu)td_)E)Nr=QskQcX","2o^.:/qY`uDX4ht{CD96","U|XDqpM>Mmkw`NLY+@Ic","W_=TcOx6mOs%CIDT`XsC","3Z#\\<oqC63S12i|5pzto","Qa#;+hP9G,GeF6%\\|c~,","x?Fp|TQI\\[X0/2HUH\\eF","ov[g9|e1<}_nb^rkEt0%","/n+B`<,nw]kFV'5P5J[u","e[$=2=EOa[Fpf}XKFs5T","xHWQFKIpR|7([\\pXER_I",">04sY~A4'mFe:}_>1+iz",".gYut%5nOcyaJ:+/S@g{","NK_2];TGa1]0sLz;>8H'","oa%jEM`@s@@6$EBI9Lz|","MRpLC2i1g+_0/QW>`{ws","s'CIL]u>XMwdwY~Ac1ig","MK6HU`ZR5<x09VU\\hl&q",">kC~I5P?k/PaV1\\$i>y~","uD~s1*&5AwwFy8Br]f]V","d~~,.Z2X[@/OL0|%t]gh","kcu@5=V$vzcgI(_h1pB*","nk&geLwrx9I(@&vs#kRG","QBhd(qEsoKFHp^<H@N#J","<7l7_DI;*e{Ez&N~cnT8",".[0qr;p/~KhD(G|u&tX+",".+K['z`<zK#>{#9+&=/k","Ka:_pmHHI>]'W=tB6vQ?","n5llE1a%#Eci/@WT6_@D","6>rwItbtX@ip+C|t8u*[","li,>mY96OKaL0y){7oe,",">~B'U~DN8(04yswn>On8","5qkS0,rUYg142L_fn=aT","JA?NN+_huoZhS[r;<Bg~",";ax/5)?`o(7*2{]q#X\\b","zahN@K3uy]@'L[z(:'^h","|Rq&`0o^\\_OB{<Gx?B@J","XTV5v'bI:?KS2x_V1d57","J.izWmdyH%PY1.'3>{+&","D2w(aWN=PFC,2D:qB6=h","c6iwaHMmrbjzQ9Ioof8h","T~jW#;+uII1[jV>*e|r$","T9Dh{d1I)<l&R79H;"]))) (bKA (n75 ["G\\M%UJm8&mi9f3J5k^f,","Ib$L}h#_&F/dDm5.A)Ck","'DKtgyv/MnnFDFT<Iy:0","A?I08%[h1h86KXcGPup4","&odj,*(=i2pS{[)%>6I=","Dk75|@WFK6d@*@I@[~Y/","r@\\6L\\1ly.ivGodALqpq","ns_yk_}MslOjV|]9bgE4","{DDN6~RI>/Wrr`snW~Yl","TwI:3@PW}afreDRFV3"]))))))) (WD 49 (bKA (n75 ["%3#1Zqfg4PShocK&>'?'","bMCQ#b+Efa^JZPH0(>P?","9BelDUjLe%DK`Htz(N)u","Ou*iCS_jyTUcpKh4Gq''","CN8,~DN?I9$z<iQrt%j<","eG^_rg5OtJP4I_VfqLx/","H;xHZ>Q)^&l.69l\\)[&d","2d}}at8yE6=6NIW|KYJO","Sll[bxpq69QBIcN),px3","%G[uw?utp\\D4`PzSl*B5","#Kg`]m$k*_t/I%j<d8:N","}qKMiuRcL9a=[{Hahq6,","3UV0K(n;}g@{A$DD=S#%","umkr1cD{*H%3mBPMZV|u","4]bWj/Y$Z^N4svBz:@iM","ykG93;p}u<P$@$Cwnn)c","[#^/)uqFw+,4t/\\(uhuQ","hC@$Mor`(1/CFfm'C)P1","{Axy=PU3\\_rS4%A~3X;I","rQxQ0MepXZPqGJi=:jJ(","4i)?<Yj@H|`ol;8Y$s:w","e$IeMn:Rpd,i^ET|fE~&","TYMvU[hX&hSh]LSS#bW;","iV_s0Sa=u]j4MzF&TwE6","#Sio(>S_'Ab?`.)|=T,O","fh[cJa&CFWcQft4z'(g{","ft~U2#y<elO*TT~%/tdA","&p5EQ_&<vTt85Q)&YE,k","_.ilwBMy4`;D^G$nYHr<","Dvyy#{zn#Gvk7D#.dk,t","}*CW%;&`BZ|K$L<BZPsE","U5W:zWQ|EYU)Cdd0{6(o","AQ8SJKYp'aa%uQ9n.gT#","8=Y^cIxO4ggr[6>FSMiD","GNIzG$*kf.>NB&*(xL}/","'KChypp>uRlXzs6ms3gr","7|u3q}@,$U]9zz\\foq}g","}6&RSw~$&Rwf#$^9]3q#","m%Q3PAY8.|X3H2F:^%Ql","UzA0+x_w$><zTAg>RqfW","?]x0LTn`(^@Byrr8Q;#&","KxS?g\\mzZQTq&w2IJ9F^","qgm6fgU?6A}VQ]/|h+7C","K8?G_5K45bo~k1ItkSI/","Z1vCq#@tMg61qd@>Y:v|","8x2D%=4K_MhvjRFj&/zi","Q:obZS*eLAE6gYZwcR%`","y(7Bcxt|;s*C6nz$hH){","r~+2E:Uk4%HT0blgBY'U","gOcRS(*#i*~c9>6wa/64","["])) (WD 52 (bKA (n75 ["+O8+#cl}EmokmhbFUV'Y","39z05=C+XshKl1XijmMk","+R7&?ba,>PLSdd.cqG1)","?G^QG[P.qzxlq%UX;'2@","uAZSrh8CIFChD]iYBc:N","I_~Q@#Z8F~$Tiwnwm.\\E","2%^DSAhsB%)RHiI]RTk4","lh<W~$)>D^F/5&up;x]R","`bHBzV'~5&IT)x>+zWJ:","/^KcjMY1']pa3RKv6'2,","%9.t>^Lg{17.Pq\\.n|=}","0[7N*YtQ6g,4?g`x]R1u","oM19Y:TUWbv;[.NRnW8I","\\`Wzk6xuru7NmnT^r6]#","i;OJ|#mz0@7vh|.ti/rR","p%?(>TlL6tT>vK4+wxy`","&SiYG<&SCzFo~|s]8W}t","_i\\6@~hfrkyp.Dcef%)X","Y)kw,8^qT{5b3]x&1Z$2","(l/PZce<r..59}dGXCMp","(86w/;*,nez0x^AJHtF<","I2'Gswn]<r#R4b8>@:EL","mY#q]#@`kRxuv_l^|{?m","lLR7*w3<p{7~;)7^96N,","bO~$pg?;']z0S\\$h%UEa","h~hTauXP@k?Zva7oRcei","6)hyY9G0}fx[O?>GDpC*","kgkD59JOJvUgZmHJWN?1","8=P2og,`Z`Pmu8;\\cSl_","6S;9^2=g@P_WF@.R9;qS","ypOR$[T$sZ3IH@huf:AK","rnNR7]woQr>r]aY=[JgA","sV:GLs_Wtg_(.;kW_*Od","]e}:n^cyHazv(f'ap_YE","wU:s{Gs)7<Hq3/M.[Ta\\","#T1D.U)QxbiL#/9T_Sp}","wBqy[PJTR24\\>~XQtz,'",")icCVLV,mhv;w1r|oxEp","*d5/x9QvZ;?nolESb<A.","o)?i0qNW{.]gjx%Q2i`~","F^S9waxx883Gz3@ppakb","0wp{VTh(L'h))w.&BQ;b","\\)dR{cE^rwt%L%6yfK^_","~o~lC5$V>pZX'%r?&r^s","}D8.Wzl)aH^GJv@8%Suu","&4HLt%sZRh2|%nNFe$c"])) (WD 30 JU (WD 73 (bKA (n75 ["$B{He?>f98~$iE,7`'5.","+S>{&mGYrwdZ:k;ps{}Q","F#5d4:G&ahNy]B=Y}%]&","&bs{MZqc;3^h,vazST{j","8WAy*?D7Aws0S<_%C5a~","GUudsxoH]z3oqGeb4PDB","JmwQ)jLu+BuWg;hh;T:(","dsx&hvxgD=K94xjGTV0K","w1O_O\\==UzS$0i'4Pfz|","_llr{l4IO~.+m6_R\\,Hc","Ta0oUbPQb+GFnI95,wy@","vE{aQZC~#0`eRML$8,;&","4n6Nt36nNNF+i6*Ql>b[","QfNf[mYzJnPH`('8W)*=","6\\eRbmo>16y%j/sq4T*|","o^S59^fnt'`EacuElk5\\","g'R1)ibC^puiq}}e{r4}","Y'M?G^3)Q&6mLjf&J+[g","'E,rk3vx~u\\Vr_n&A3H.","&b?v;ga"])) (bKA (n75 ["(w)Hx|M:fxcZCA#R\\W9G","u_@YHE@EiiyBhn;.MGn&","](,_`$R;C^v(JVX]lGMe","%m)v>JHhY}`Q\\z6yu|J~","E|Kv[{GLm04@;\\lrJlUi","Vn0sJ*]>lk12L[MC>^i|","nRk/dNn;kZZ.]&#h~m|o","=4&uZBFp2MsAcY)=F${w","G\\#Yv{,qjzl].G+RZcY:",":t|7O.n+ie.9h+xWHPEv","_NUn[Y?>+,6#+t[d;lTF","fxk@IP#8A0@ngW3NHyN%","_&DN6AMh/E_\\@jFsHTgd","cDM5,a+t@9TfeVP:6\\r<","Ydhk0DPds~GeU?6/rRD2","w:7<0<yrM#u:h6g=R1iS","t_^^&1\\JT?<w5VV(|o,b","jq^6vo*yb}tIB{~{^9x,","Q[j(\\BP.1(Vq@i`#S1Z[","1IBCz\\HZNJ;dGge]Ly43","*:qhLO9$6XDru8]xynab","i$2L{8hyNLVo+Q]o)35{","_GO;4%zB;ClU6I:jq77?","TQHt;ah6rs>IpHWO3fZH","<\\L+R4wGsltgHdHTW+.5","oz}tgclBB{7wAJ$VukBH",">|lOZ+b;~Upg7F)+=t,Q","A6(WD.?;s2xT>({KM^,N",">(7%6fz>M%vW>re(qa=:","5~#P`;tZs[OK,XP/Qf5\\","p2fZZx6}\\hGySi;E9,XA","]pq5QI9%6~yxRlRyBNu]","o+V7T(zCI6Qf,_fXxWI7","epAD++u*GcHku<6nBZ7a","Wz.TJ*svON[][}k]@C'n","bgkfsy90G%Et&Skk{w6K","'D#7<V\\H,G}qb~Ye$~,&",">T}`O)c8gJR7_ib|Ie[E","u\\UQ(17F%U{p%~Bsvm6'","GF{ln+F[0Md\\4T))sBn$","QBxALlOcm<g)o:=@4v`P","jTy23AE(/=*|/`u8WP|9","Xqd+GngjeSN0JH[D<Ej1","/W&=3`v+7+iQ_Scr9Wg\\","+\\kQ2Q.EH*c52=@&>81'","@#Hd+*[h9fMHJQkM}Er5",")hmz~7S})dzp^aBA8mDE","zJ#h27b0+(ff6jHPo5C)","51+Z1t`o<rFf7,`CbxGp","PvvWi&kl\\QHYt}_\\N9dx","ad5(,llo/@h2.9Rw@uKw","S\\{zv<So[vmaC{l1o7sX","6@1FUf3PhQkf/XOpb3N>","/y/P1I=g#*~v3$?(uYq:","{&^SJM6,TxZmg>y0i~`U",">h]=`8EXdAzW(cy<Nbvf","z2oxSY>d#C$&\\u=/P,6c","j/X~dtw3Ov>/(Eu3Q,U?","VLy=5r6Pg`}XiZ4[?Uuu","<XE2`^8f[,%g[?yEI5Un","XLz`26x(YYC%UYPN<O~D","&=>l(wfr75x[W``*|.o>","J8Qr77&*`mCai|=8LOt`","Hn1tFLFU#OV>6GrjmPni","q2.%nXxCK5#WOqj\\53Qc","x}SVtW1}+]@cqCQQ`hBe","kz>z[`r0d#+Ykjy(m(xk","\\C12d*7]iYqr*})NosbW","+jVU){Sl+@4r$IL30xO:","iTG<@.Dp*y2MQ]B`&6_u","]HCJ~B3^0ksDY@qJ,yFB","PG487Q}$'+Muz@[uLC88","aDE=4LzdbGqc>LPq'4Lg","Q?Cg};}^6|0V#a;VGL}Z","C4hx@4xkN]x;Uc$j]);H","F`use}lFazBVpc+aDZqk","o$@>{gblV9U*#?U6\\Pp.","~;qx+7L?#1V+>y7T19T#","HBRUr3j%e@{Qy8VD\\2,V","ux&Qh0C~R+&/r7$1_Oij","E&_hPUU@GM/.$xg[y&K:","7lio5&J3@S91'YqT,Z`S","3Apukdtn1dQlX=ZUu\\~1","YWM%4UT|PT(r*^8WecQJ","H`y).pg5kh9/5nfk~aEI","/vPY=+%%>Nz3)16B@^Kr","V:WY779.zHrS0L`=g%nP","9E?MnU_"]))))))) (bKA (n75 ["Lba2uMp1+GzT}N6(&Ou^","2xv}Cvx&0D6\\n^,%P~zc","eLA3;9jf0$)2fbIF;FJ[","g**x3U`8E;{/g2]Y[&w]","notJw@YKXhy{dTj$S'PP","$RMy*SlJ7X)ufzt1*2cr","VDlsWw6:8PrjJ.9{McSH","]'D[S~K`6DflVtXkJ7tw","Jj0zK)t]zrLOp$j(Gm]p","54FuyR~%asDAT4gm/N,D","%L/V]5,7)/HBf?8QArZL","xyUt9)=SRBq7h.O}#N(~","R?d`<7RmV{5#e,S9HVyM","B2~Wa=Z(^7}i*z:3St:t","tvY,Bh1yyr`,P3XkG#;H","#qmfUyFQzg3VLN)0^@X{","<BCCn53KBQ~OF?]nly3z","&V:'(?s3$t#O9N^@%'#O","PG(Jp7?B]Vr\\DKdpWI7o","pGAyfpsZO+LW0gr6rE2_","kC~TC1{YL%)i~[IM/KsN","APv{y;{[`%7^]tCp`f*s","T&DputytLrg>[%\\=RXkI","j2R5?*Koi8~*jbT1]W3U","4yD's/j>H^H@h[,K{#P@","i|<mv<j?zp8oy&cu:z41","k3b,Y9_jdswCb_~%.j~h","3Ie7gv^*tx9Kc`<oF;uN","7(vH2yC7m'klEC+6~J|p","xbt)GWc_,vo^FahVQV])","i[7WSYa3Lk<&]D\\ix8\\\\","dg\\;=}+uZkn\\[k=*i%*(","D`|Lw}4`:Y=:0jWx^ebt","Yq10y|>BU%EqB2|E)Ic1","%2t0hTK/eKb{KJwX'v+q","U+RXH)hP[M76(e7kE/ri",")_LF3=;;Ld:Ps4N~xewN","d?g+^+P[rC,RZ_FZP?.4","[nKNup#S),bw]0JVP8O$","5|l/O^=_Z*oec_a}rQ(`","$79d|Ld}R<ci+B_\\r6q=","G(2*8V1V2j(vY=_Ke}_L","(YIWj#gu+7LNj=Qq_{+W","$SkXu,>E}=M.&[HM/}eu","Hvn_)I56/3d.G|G#Sqa)","6e,^0~o0u<fWP}>ujk=_","+k)}M92].Y2~UPhitCOD","0l5Ty?ZtOf+3~<8VX)Ok","^irziHe(mHz?%VWS2'`X","`J\\phMH/<{#\\\\y6Wlu%s","gOu7z}]OZZQfYvEjj/),","zh~kf~>KEu,MrrSLsJQS","Dt3o2k\\Ro~OF$@$.X>W5","E.ytdMJnjAPW}eLS*p?f","SP=o/^v]`Wz~?Tb>QU`P","|qTR%?+ZG:>V#qS)M>+O","x2YU8.mw5iS2:7(eIEk^","~`(w*4O06Q(yhm@qmi@g","dJdQ\\_rkHlhUHQ)SH(NH","f53Ln$^:N(v}x>+9[?Q1","I[vk/Y^:\\'f]|NO?Palq","3br=n0[A@),+)q4l'aeq","y7%]%A)PP+yvo<|\\JtrJ","{xn0Br`JpsDHD8}yc9|/","eqZ/Y9/Gg;heT?5PGdV=","itM1V*2i=o6YG2CBN\\w`","Gle)Z+b$NK(q(Rk1s|3j","DGTgwb%PRZJ2'W@el^BF","z7mcIg;xA{y/[NHm\\A,T","o3UD}KxIZlH?)7>7dAfg","TtkF~,L11}o'HPbwBWY&","c9v?0|`5bxR4e&aTZC]H","g(X5PbiSqbP043c/,+<C","5.CllSiu}1*:dO&y~@fj","O>8(**cXg]&tM@iG(,']","g/Y_jDld=j^7^}Qaq5E'",",YxU4bCONVLR3,6\\;10u",".f(g.NR'd$(Vep_6$[R~","9rbh\\xP;bI,*iY@nGUll","e@2l.168.thV6ZkCgVg`",".C^KG('gcHkF4SH%xW.r","T_WN?k:Zy?lV,')$IhTJ","oY{Nz|VE.p/4|I`r>se$","*}5F\\nR}AGdAGR1o`2sW","UWc4d,OSjEy+$OSjc\\yt","PQN|Pg4K*V$pL4S\\,~dD","$%Xob|57mC^F2>U7;\\DP","guWzeFeU*'Z)+bG'VR^L","@%jJ56[yUmN)8TC,V}5v","h7/<mf8zP7xI_f&')%iO","2m8Q3OarCy%qF05,g;_d","W&+l+EFD9C~qFS^;+%2S","p2*vS~;y_Y^hVW<(#UE`","\\r(P4xd,~k*0*2,>D;07","ftA_v/ij)v.,2J*iR]@8","2=wd:MQ#^P,`&OvhJD7i","etOq=.A(')w+|ogt\\k:;","C,G?A6z96/24Lmn>oIod","zSL.tiv)Nkx/w2LeX8t+","NlOqHD''Ru%SGRFN?)$o","A|nApdACKPMWE%lpe85x","(J27A(u:]K]>aK.Ws(sI","Cv~jq?,Bgt)~v8HTThC&","(4;x{4s([Q??yuG<^_,~","KAytPWSBGr63/62t_jpp","u8tJ"])))) (bKA (n75 ["Z~`(K26r>bIBe*u9E5I~",")R<XFt:bG|MgUvuQVr=n","}El7M033[n(Ylx)gG0#7","5.e.n^xb7HC5S>9bEDM}","xofZV~_u<O3p0{fZt4eW","1}dZDeiQ/=F4,V*/:n7F","o)`se%S%Otdf;.ss#Qri","X+Wf%ll<(v{MOw^tTAel","X5XjYF}%~z~koF;jxb<J","tuQvH3UWRvf#wXT}eI]b","}gVX[CW5n_~KoLBI,g).","C_\\;uq,Xt@J{C$<%HqdP","2?/Gr9&siC)WYD\\0;&pG","i|+vAr63$Z,&9o*GhI42","s0sesRc*IN`x#uLq3ytr","SS%`DKFsmI_X=$Eme6gU","e:mu|:?F/I?mK|yZQ]%1","2C~J(9k)tpqq7Y)z`Sqg","oRnr#zqBU>TY7dL=n<(b","y\\HA5vzdlLMoBG<e"]))))))
  ⟨⟨⟨⟨⟨⟨d3,j⟩,⟨F0,⟨x,b1⟩⟩⟩,⟨⟨B,N⟩,⟨d8,⟨b5,I⟩⟩⟩⟩,⟨⟨⟨d0,b0⟩,⟨d5,⟨C,g5⟩⟩⟩,⟨⟨p,⟨a2,t⟩⟩,⟨b2,⟨q,h1⟩⟩⟩⟩⟩,⟨⟨⟨⟨L,e5⟩,⟨Xh,⟨W,c0⟩⟩⟩,⟨⟨M,h⟩,⟨F,⟨c4,d4⟩⟩⟩⟩,⟨⟨⟨J,g7⟩,⟨g0,⟨g3,G⟩⟩⟩,⟨⟨j2,⟨a6,s2⟩⟩,⟨S,⟨V,j3⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨a3,c8⟩,⟨b6,⟨d7,c3⟩⟩⟩,⟨⟨e3,P⟩,⟨B8,⟨j5,C8⟩⟩⟩⟩,⟨⟨⟨k1,x9⟩,⟨w6,⟨n9,l0⟩⟩⟩,⟨⟨q1,⟨r6,x3⟩⟩,⟨z9,⟨A0,D0⟩⟩⟩⟩⟩,⟨⟨⟨⟨E7,E8⟩,⟨x7,⟨z7,C6⟩⟩⟩,⟨⟨z8,⟨w9,ubc⟩⟩,⟨ucr,⟨aj,ubW⟩⟩⟩⟩,⟨⟨⟨ak,ubn⟩,⟨ab,⟨udT,ubp⟩⟩⟩,⟨⟨uhI,⟨ufy,ai⟩⟩,⟨a9,⟨udJ,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem KaF (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .ha k l s a d o i b yy P R H T v)
 (aj:umA .ha false (k+4*H) o l a g yy R T v fee):
 0<=59*k-42*l-15*s+20*a+34*d-17*o-5*(a%2)+244*i-42*b+52*yy+26*v:=by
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
 have ak:=r.data.second_source
 have al:=r.data.denominator
 have r18:=r.data.second_factor
 have am:=r.data.second_wronskian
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
 have ab:=r.par
 have r31:=r.s0
 have a9:=r.ke
 have r33:=r.boost
 have ap:=r.h0
 have r35:=r.hc
 have aq:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,ao,r46,r47,dy⟩:=r.ze rfl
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
 have ai:=K0y r pr aj
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=aj
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine a8 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r3;omega
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-ap;omega
 ·clear*-r35;omega
 ·clear*-hh;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-ak r18;omega
 ·clear*-ak r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-al;omega
 ·clear*-red;omega
 ·clear*-ao;omega
 ·clear*-r0 r13 ak r18 r44 r5 r6 r7;omega
 ·clear*-aq;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r18 r25 r43;omega
 ·clear*-r18 am r41 r43 r8;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-ty;omega
 ·clear*-ex ey je op we;omega
 ·clear*-previous;omega
 ·clear*-pa;omega
 ·clear*-pb;omega
 ·clear*-pc;omega
 ·clear*-pd;omega
 ·clear*-pe;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex nc;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex nc;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-r26 a9 r0 r11;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-r0 r7 r6 r5 r13;omega
 ·clear*-;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r33 r0 r3 r5 r11;omega
 ·clear*-a9 ab r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-a9 ab r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-a9 ab r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-a9 ab r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-a9 ab r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-r20 r8;omega
 ·clear*-ai;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionHaX71
