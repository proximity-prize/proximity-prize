import Mathlib.Tactic
set_option Elab.async false
set_option linter.all false
section
section UnitFrame53Part3
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
set_option maxRecDepth 9000
set_option maxHeartbeats 2800000 in
theorem K5J {k l s a d o Z i b e:ℤ}
  (m:0<=i)
  (f:0<=b)
  (n:0<= -i+e)
  (p:0<=1-e)
  (q:0<=1+2*d-o)
  (r:0<= -a-2*d+3*o+i)
  (t:0<=1-Z)
  (g:0<=a-Z)
  (h:0<= -l+2*s-o)
  (u:0<= -d+o-Z+i)
  (j:0<=15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (c:0<= -1-d\/0<=d)
  (v:0<= -1-o\/0<=o) :
    0<=3*k-2*l+a+2*d-o-2*Z+11*i:=by
 by_contra! hneg
 have hc:3*k-2*l+a+2*d-o-2*Z+11*i<= -1:=by clear * - hneg;omega
 rcases c with c|c
 ·linarith only[hc,f,n,p,q,r,g,h,j,c]
 ·linarith only[hc,m,f,t,g,h,u,j,c]
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end UnitFrame53Part3
section UnitFrame52Fourth
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
set_option maxHeartbeats 7000000 in
theorem K5K {o g a y m k l R T d pole₀ π₀ zd i e b v H:ℤ}
  (s0:o=2*d+y)
  (s4:i<=e)
  (s6:H>=0)
  (s9:y>=0)
  (aw:y<=1)
  (aK:a>=0)
  (al:(a%2)<=1)
  (aN:(a%2)<=a)
  (aR:(a%2)<=d+y+i)
  (aP:2*(o+2*g)>=m)
  (am:k>=m-2*i)
  (ai:l<=2*pole₀-o)
  (ak:zd>=0)
  (av:4*R>= -m-2*i-2*a)
  (aq:T+k+3*i>=0)
  (aO:4*pole₀<=π₀+1-y)
  (aJ:4*T>= -π₀-1)
  (aB:4*R>= -π₀-1+e)
  (aI:9*k-l-10*pole₀+2*a+4*d-o-3*(a%2)+31*i+3*H>=0)
  (ao:17*k-l-20*pole₀+5*a+10*d-3*o-3*(a%2)+56*i-8*b+zd+2*R+4*H>=0)
  (aM:9*k-12*pole₀+2*a+4*d-2*(a%2)+30*i+2*H>=0)
  (aH:12*k-l-13*pole₀+5*a+7*d-3*o-2*(a%2)+39*i-12*b+zd+3*R+H>=0)
  (aj:v=R+T-4\/v=R+T)
  (a8:π₀<=2*m+a+3*i\/π₀<=4*m+4*i-e)
  (aA:pole₀<=0\/pole₀ <= -zd-R\/pole₀ <= -g-T)
  (aF:2*R>=2*d+2*y-2*g-2*a\/4*R>=2*y-8*g-2*a+m-2)
  (a7:i=0/\b=0\/i=1/\b=0\/i=1/\b=1)
  (a9:k+2*i>=4\/k+2*i=2\/k+2*i=0)
  (aQ:pole₀<=0\/pole₀>=1)
  (aL:d<=2\/d>=3)
  (aD:zd<=0\/zd>=1)
  (aC:o+2*g-l-2*a-4*R<=0\/o+2*g-l-2*a-4*R>=8)
  (ap:o-l+2*zd-2*a-4*R<= -8\/o-l+2*zd-2*a-4*R>=0)
  (ab:v-2*T<= -8\/v-2*T>=0)
  (aG:v-2*T<=0\/v-2*T>=8) :
  0<=10*k-2*l-7*pole₀+3*a+5*d-3*o-2*(a%2)+33*i-4*b+2*zd+v+R+2*H:=by
 by_contra! hneg
 have hc:10*k-2*l-7*pole₀+3*a+5*d-3*o-2*(a%2)+33*i-4*b+2*zd+v+R+2*H<= -1:=by clear * - hneg;omega
 rcases aG with aG|aG;rcases aj with aj|aj;rcases ab with ab|ab;rcases a9 with a9|a9|a9;rcases a7 with a7|a7|a7;rcases a8 with a8|a8;linarith only[hc,s4,al,am,ai,ak,aB,ao,aj,a8,a7,a9,ab];linarith only[hc,s4,al,am,ai,ak,av,aB,ao,aj,a8,a7,a9,ab];rcases a8 with a8|a8;linarith only[hc,s4,al,am,ai,ak,aB,ao,aj,a8,a7,a9,ab];linarith only[hc,s4,al,am,ai,ak,av,aB,ao,aj,a8,a7,a9,ab];rcases a8 with a8|a8;linarith only[hc,s4,al,am,ai,ak,aB,ao,aj,a8,a7,a9,ab];linarith only[hc,s4,al,am,ai,ak,av,aB,ao,aj,a8,a7,a9,ab];rcases a7 with a7|a7|a7;rcases a8 with a8|a8;linarith only[hc,s4,al,am,ai,ak,aB,ao,aj,a8,a7,a9,ab];linarith only[hc,s4,al,am,ai,ak,av,aB,ao,aj,a8,a7,a9,ab];rcases a8 with a8|a8;linarith only[hc,s4,al,am,ai,ak,aB,ao,aj,a8,a7,a9,ab];linarith only[hc,s4,al,am,ai,ak,av,aB,ao,aj,a8,a7,a9,ab];rcases a8 with a8|a8;linarith only[hc,s4,al,am,ai,ak,aB,ao,aj,a8,a7,a9,ab];linarith only[hc,s4,al,am,ai,ak,av,aB,ao,aj,a8,a7,a9,ab];rcases a7 with a7|a7|a7;rcases a8 with a8|a8;rcases aQ with aQ|aQ;linarith only[hc,s0,s4,s6,aw,am,ai,ak,aB,aI,ao,aH,aj,a8,a7,a9,aQ,ab];linarith only[hc,s0,s4,aw,am,ai,ak,aO,aB,aI,aM,aj,a8,a7,a9,aQ,ab]
 linarith only[hc,s0,s4,s6,aw,am,ai,ak,av,aB,aI,aM,aH,aj,a8,a7,ab];rcases a8 with a8|a8;linarith only[hc,s4,al,am,ai,ak,aB,ao,aj,a8,a7,a9,ab];linarith only[hc,s4,al,am,ai,ak,av,aB,ao,aj,a8,a7,a9,ab];rcases a8 with a8|a8;linarith only[hc,s4,al,am,ai,ak,aB,ao,aj,a8,a7,a9,ab];linarith only[hc,s4,al,am,ai,ak,av,aB,ao,aj,a8,a7,a9,ab];rcases aA with aA|aA|aA;rcases a7 with a7|a7|a7;linarith only[hc,s0,s6,aw,aK,aR,ai,ak,aq,aI,ao,aH,aA,a7,ab];linarith only[hc,s0,s6,aw,aK,aR,ai,ak,aq,aI,ao,aH,aA,a7,ab];linarith only[hc,s0,s6,aw,aK,aR,ai,ak,aq,aI,ao,aH,aA,a7,ab];linarith only[hc,s0,s6,aw,aK,al,aR,am,ai,ak,av,aq,ao,aH,aj,aA,ab];rcases a8 with a8|a8;linarith only[hc,s0,s6,aw,aK,al,am,ai,ak,aq,aJ,aI,ao,aH,a8,ab];rcases a9 with a9|a9|a9;rcases ap with ap|ap;rcases a7 with a7|a7|a7;linarith only[hc,s0,s4,s6,aw,al,aP,ai,ak,aq,aJ,aM,aj,a8,aA,a7,a9,ap,aG];linarith only[hc,s0,s4,s6,aw,al,aP,ai,ak,aq,aJ,aM,aj,a8,aA,a7,a9,ap,aG];linarith only[hc,s0,s4,s6,aw,al,aP,ai,ak,av,aq,aJ,ao,aH,aj,a8,aA,a7,ab];rcases a7 with a7|a7|a7;rcases aF with aF|aF;linarith only[hc,s0,s6,al,am,ai,av,aq,aI,aA,aF,a7,ap,ab]
 rcases aC with aC|aC;rcases aL with aL|aL;rcases aD with aD|aD;linarith only[hc,s0,s4,s6,aN,ai,aJ,aM,aj,a8,aF,a7,a9,aL,aD,aC,ap];linarith only[hc,s0,s4,s6,aN,ai,aq,aJ,ao,aM,aj,a8,aF,a7,aD,aC,ap,ab];linarith only[hc,s0,s4,s9,ai,ak,aq,aO,aI,aj,a8,aA,aF,a7,a9,aL,aC,aG];linarith only[hc,s0,s4,s6,aw,aN,ai,ak,av,aq,aJ,aj,a8,aA,aF,a7,a9,aC];rcases aF with aF|aF;linarith only[hc,s0,s6,al,am,ai,av,aq,aI,aA,aF,a7,ap,ab];rcases aD with aD|aD;rcases aC with aC|aC;linarith only[hc,s0,s4,s6,s9,al,am,ai,aJ,aj,a8,aA,aF,a7,a9,aD,aC,ap,aG];linarith only[hc,s0,s4,s6,aw,al,am,ai,ak,av,aJ,aH,aj,a8,aA,aF,a7,a9,aC];linarith only[hc,s0,s4,s6,aw,al,aN,am,ai,aJ,aH,aj,a8,aA,aF,a7,aD,ap,ab];linarith only[hc,s0,s4,s6,aw,al,aP,ai,ak,av,aq,aO,ao,aH,aj,a8,aA,a7,ab];rcases a7 with a7|a7|a7;rcases ap with ap|ap;linarith only[hc,s0,s6,aw,aK,al,ai,ak,aq,aM,aj,a7,a9,ap,ab];linarith only[hc,s0,s4,s6,aw,aK,al,am,ai,ak,aq,aO,aj,a8,a7,a9,ap,ab];rcases ap with ap|ap;linarith only[hc,s0,s6,aw,aK,al,ai,ak,aq,aM,aj,a7,a9,ap,ab];linarith only[hc,s0,s4,s6,aw,aK,al,am,ai,ak,aq,aO,aj,a8,a7,a9,ap,ab]
 linarith only[hc,s0,s4,s6,aw,al,aP,am,ai,ak,aq,aO,aH,aj,a8,aA,a7,a9,ab];linarith only[hc,aN,ai,ak,aq,ao,a9,ab];rcases a7 with a7|a7|a7;rcases a9 with a9|a9|a9;linarith only[hc,al,am,ai,ak,av,aq,ao,aj,a7,a9];linarith only[hc,al,am,ai,ak,av,aq,ao,aj,a7,a9];linarith only[hc,al,am,ai,ak,av,aq,ao,aj,a7,a9];rcases a9 with a9|a9|a9;linarith only[hc,al,am,ai,ak,av,aq,ao,aj,a7,a9];linarith only[hc,al,am,ai,ak,av,aq,ao,aj,a7,a9];linarith only[hc,al,am,ai,ak,av,aq,ao,aj,a7,a9];rcases a9 with a9|a9|a9;linarith only[hc,al,am,ai,ak,av,aq,ao,aj,a7,a9];linarith only[hc,al,am,ai,ak,av,aq,ao,aj,a7,a9];linarith only[hc,al,am,ai,ak,av,aq,ao,aj,a7,a9];rcases aj with aj|aj;linarith only[hc,s0,s6,aw,aN,am,ai,ak,av,aq,aI,ao,aH,aj,aG];linarith only[hc,s0,s6,aw,aN,am,ai,ak,av,aq,aI,ao,aH,aj,aG]
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end UnitFrame52Fourth
section UnitFrame52Eighth
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
set_option maxHeartbeats 7000000 in
theorem K5L {o g a y m k l R T d pole₀ π₀ zd i e b H:ℤ}
  (s0:o=2*d+y)
  (s4:i<=e)
  (s7:H+i<=1)
  (s9:y>=0)
  (al:(a%2)<=1)
  (aq:(a%2)<=a)
  (aN:(a%2)<=d+y+i)
  (ak:2*o+y-a>= -i)
  (ab:l<=2*pole₀-o)
  (aL:zd>=0)
  (ao:4*R>= -m-2*i-2*a)
  (aJ:T+k+3*i>=0)
  (aF:4*T>= -π₀-1)
  (aH:4*R>= -π₀-1+e)
  (aM:17*k-l-20*pole₀+5*a+10*d-3*o-3*(a%2)+56*i-8*b+zd+2*R+4*H>=0)
  (aD:10*k-13*pole₀+3*a+4*d-2*(a%2)+33*i-4*b+R+H>=0)
  (aI:12*k-l-13*pole₀+5*a+7*d-3*o-2*(a%2)+39*i-12*b+zd+3*R+H>=0)
  (am:π₀<=2*m+a+3*i\/π₀<=4*m+4*i-e)
  (ai:pole₀<=0\/pole₀ <= -zd-R\/pole₀ <= -g-T)
  (a7:m=0\/k>=m-2*i+b)
  (aK:pole₀<=0\/l=2*pole₀-o)
  (aA:2*R>=2*d+2*y-2*g-2*a\/4*R>=2*y-8*g-2*a+m-2)
  (a8:i=0/\b=0\/i=1/\b=0\/i=1/\b=1)
  (a9:k = -2*i\/k>=2-2*i)
  (aj:e=0\/g=0/\y=0\/g>=1/\y=1)
  (aB:(a%2)=1\/k=0\/k>=4)
  (av:2*(o+2*g)>=3*m\/2*R=o+2*g-m-i-a)
  (ap:l-y<=0\/l-y>=2)
  (aC:a-(a%2)<=2\/a-(a%2)>=4)
  (aG:o+2*g-l-2*a-4*R<=0\/o+2*g-l-2*a-4*R>=8)
  (aw:R-T<=0\/R-T>=8) :
  0<=7*k-2*l-5*pole₀+2*a-2*(a%2)+24*i-8*b+R:=by
 by_contra! hneg
 have hc:7*k-2*l-5*pole₀+2*a-2*(a%2)+24*i-8*b+R<= -1:=by clear * - hneg;omega
 rcases a8 with a8|a8|a8;rcases a7 with a7|a7;rcases a9 with a9|a9;rcases aC with aC|aC;linarith only[hc,s0,s7,s9,aN,ak,ab,ao,aD,a7,a8,a9,aC];linarith only[hc,s0,s7,s9,al,ak,ab,ao,aD,a7,a8,a9,aC];linarith only[hc,s0,s7,s9,al,aN,ak,ab,ao,aD,a7,a8,a9];rcases aC with aC|aC;linarith only[hc,s0,s7,s9,aN,ak,ab,ao,aD,a7,a8,aC];linarith only[hc,s0,s7,s9,al,ak,ab,ao,aD,a7,a8,aC];rcases a7 with a7|a7;rcases a9 with a9|a9;linarith only[hc,s0,s7,s9,al,aq,ak,ab,ao,aD,a7,a8,a9];linarith only[hc,s0,s7,s9,al,aq,ak,ab,ao,aD,a7,a8,a9];linarith only[hc,s0,s7,s9,al,aq,ak,ab,ao,aD,a7,a8];rcases a9 with a9|a9;rcases aB with aB|aB|aB;rcases ai with ai|ai|ai;rcases aj with aj|aj|aj;linarith only[hc,s4,a8,aj];rcases a7 with a7|a7;linarith only[hc,aq,ak,ab,ao,ai,a7,a8,a9,aj,aB];linarith only[hc,aq,ak,ab,ao,ai,a7,a8,a9,aj,aB];rcases a7 with a7|a7;linarith only[hc,aq,ak,ab,ao,ai,a7,a8,a9,aj,aB];linarith only[hc,aq,ak,ab,ao,ai,a7,a8,a9,aj,aB];rcases a7 with a7|a7;rcases am with am|am;rcases ap with ap|ap;linarith only[hc,s0,s4,s7,al,ak,ab,ao,aH,aI,am,ai,a7,a8,a9,ap];linarith only[hc,s0,s7,s9,ak,ab,aM,ai,a8,a9,aB,ap]
 rcases ap with ap|ap;linarith only[hc,s0,s4,s7,al,ak,ab,ao,aH,aI,am,ai,a7,a8,a9,ap];linarith only[hc,s0,s7,s9,ak,ab,aM,ai,a8,a9,aB,ap];rcases ap with ap|ap;linarith only[hc,s0,s7,al,ab,ao,aM,aI,ai,a7,a8,a9,ap];linarith only[hc,s0,s7,s9,ak,ab,aM,ai,a8,a9,aB,ap];rcases aj with aj|aj|aj;linarith only[hc,s4,a8,aj];rcases aG with aG|aG;rcases aK with aK|aK;linarith only[hc,aq,ak,ab,aK,a8,a9,aj,aB,aG];rcases aw with aw|aw;rcases ap with ap|ap;linarith only[hc,al,ai,aK,a8,a9,aj,ap,aG,aw];linarith only[hc,s0,s7,s9,ak,ab,aJ,aD,ai,a8,a9,aj,aB,ap,aw];linarith only[hc,aq,ak,ab,aJ,ai,a8,a9,aj,aB,aw];rcases a7 with a7|a7;linarith only[hc,al,aq,ab,ao,aJ,ai,a7,a8,aj,aG];linarith only[hc,al,aq,ab,ao,aJ,ai,a7,a8,a9,aj,aG];rcases a7 with a7|a7;linarith only[hc,aq,ak,ab,ao,aJ,ai,a7,a8,a9,aj,aB];linarith only[hc,aq,ak,ab,ao,aJ,ai,a7,a8,a9,aj,aB];linarith only[hc,a8,a9,aB];linarith only[hc,a8,a9,aB];rcases ai with ai|ai|ai;rcases a7 with a7|a7;linarith only[hc,s0,s7,aq,ak,ab,ao,aD,ai,a7,a8,a9];linarith only[hc,s0,s7,aq,ak,ab,ao,aD,ai,a7,a8,a9];rcases am with am|am;rcases a7 with a7|a7;linarith only[hc,s0,s4,s7,s9,al,ak,ab,aL,aH,aI,am,ai,a7,a8,a9]
 linarith only[hc,s0,s4,s7,s9,al,ak,ab,aL,aH,aI,am,ai,a7,a8,a9];rcases a7 with a7|a7;linarith only[hc,s0,s4,s7,s9,al,ak,ab,aL,aH,aI,am,ai,a7,a8,a9];linarith only[hc,s0,s4,s7,s9,al,ak,ab,aL,aH,aI,am,ai,a7,a8,a9];rcases am with am|am;rcases aj with aj|aj|aj;linarith only[hc,s4,a8,aj];rcases a7 with a7|a7;rcases av with av|av;linarith only[hc,al,ak,ab,ao,aF,am,ai,a7,a8,a9,aj,av];linarith only[hc,al,ak,ab,ao,aF,am,ai,a7,a8,a9,aj,av];rcases av with av|av;linarith only[hc,al,ak,ab,ao,aF,am,ai,a7,a8,a9,aj,av];linarith only[hc,al,ak,ab,ao,aF,am,ai,a7,a8,a9,aj,av];rcases a7 with a7|a7;linarith only[hc,al,aq,ak,ab,ao,aF,am,ai,a7,a8,a9,aj];linarith only[hc,al,aq,ak,ab,ao,aF,am,ai,a7,a8,a9,aj];rcases av with av|av;rcases aw with aw|aw;rcases a7 with a7|a7;rcases aA with aA|aA;linarith only[hc,s0,s4,s7,s9,al,ab,aH,aD,am,ai,a7,aA,a8,a9,av,aw];linarith only[hc,s4,s9,al,aq,ab,aH,am,ai,a7,aA,a8,a9,av,aw];rcases aA with aA|aA;linarith only[hc,s0,s4,s7,s9,al,ab,aH,aD,am,ai,a7,aA,a8,a9,av,aw];linarith only[hc,s4,s9,al,aq,ab,aH,am,ai,a7,aA,a8,a9,av,aw];rcases a7 with a7|a7;linarith only[hc,s0,s4,s7,s9,al,aq,ab,aF,aD,am,ai,a7,a8,a9,av,aw]
 linarith only[hc,s0,s4,s7,s9,al,aq,ab,aF,aD,am,ai,a7,a8,a9,av,aw];rcases aj with aj|aj|aj;linarith only[hc,s4,a8,aj];rcases a7 with a7|a7;linarith only[hc,s4,al,aq,ab,ao,aF,am,ai,a7,a8,a9,aj,av];rcases aA with aA|aA;linarith only[hc,s0,s4,s9,al,ab,ao,aF,am,ai,a7,aA,a8,a9,aj,av];linarith only[hc,s4,s9,al,aq,ab,aF,am,ai,a7,aA,a8,a9,aj,av];rcases a7 with a7|a7;linarith only[hc,s4,al,aq,ab,ao,aF,am,ai,a7,a8,a9,aj,av];rcases aA with aA|aA;linarith only[hc,s0,s4,al,aq,ab,ao,aF,am,ai,a7,aA,a8,aj,av];linarith only[hc,s4,al,aq,ab,ao,aF,am,ai,a7,aA,a8,aj,av]
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end UnitFrame52Eighth
section UnitFrame52Even
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
set_option maxHeartbeats 8000000 in
theorem K5M {o g a y m k l R T d pole₀ π₀ zd i e b v H Ex:ℤ}
  (s0:o=2*d+y)
  (s1:i>=0)
  (s2:b<=i)
  (s4:i<=e)
  (s6:H>=0)
  (s8:Ex>=H)
  (aA:a>=0)
  (aF:(a%2)<=a)
  (aJ:m>=0)
  (aD:2*(o+2*g)>=m)
  (ai:k>=m-2*i)
  (aQ:2*o+y-a>= -i)
  (av:zd>=0)
  (am:T+k+3*i>=0)
  (ak:4*T>= -π₀-1)
  (aB:4*R>= -π₀-1+e)
  (aN:21*k-20*pole₀+6*a+4*d+68*i-4*b+8*v>=0)
  (al:2*v>=R+T-2)
  (ab:π₀<=2*m+a+3*i\/π₀<=4*m+4*i-e)
  (aq:4*R>=m-2*i-2*a\/2*R>=o+2*g-m-i-a)
  (aI:pole₀<=0\/l=2*pole₀-o)
  (aP:2*R>=2*d+2*y-2*g-2*a\/4*R>=2*y-8*g-2*a+m-2)
  (ap:y=0\/y=1)
  (aO:d = -1\/d=0\/d>=1)
  (aL:e=0\/g=0/\y=0\/g>=1/\y=1)
  (a8:(a%2)=0\/k = -2\/k=2\/k>=6)
  (a7:(a%2)=1\/k=0\/k>=4)
  (a9:pole₀<=0\/4*pole₀<=π₀-4*zd\/4*pole₀ <= -y-4*T)
  (aC:e=0\/i=1\/a=0\/Ex>=1)
  (aw:m=0\/a>=m-e+i\/m>=a+e-i+2)
  (ao:b=0\/m=0\/k>=m-2*i+1)
  (aH:v<= -2\/v>= -1)
  (aM:R<= -1\/R>=0)
  (aK:a-(a%2)<=2\/a-(a%2)>=4)
  (aj:v-T<= -2\/v-T>=0)
  (aR:2*y-o-l+2*g-2*a<= -8\/2*y-o-l+2*g-2*a>= -4)
  (aG:v-T<=0\/v-T>=2)
  (aS:a-(a%2)<=6\/a-(a%2)>=8) :
  0<=6*k-pole₀+2*a+23*i-5*b+7*v+Ex:=by
 rcases aG with aG|aG
 ·rcases aI with aI|aI
  ·rcases ab with ab|ab
   ·rcases a8 with a8|a8|a8|a8
    ·rcases a7 with a7|a7|a7
     ·clear * - a8 a7;omega
     ·clear * - s1 s2 s4 s6 s8 aA ai am ak aB al ab aI a8 a7 aM aK aj;omega
     ·clear * - s1 s2 s4 s6 s8 aA ai ak aB al ab aI a7;omega
    ·clear * - s2 s4 s6 s8 aF aJ ai am ak aB al ab aI a8 a7 aj;omega
    ·clear * - s1 s2 s4 s6 s8 aF ai am ak aB al ab aI a8 a7 aj;omega
    ·clear * - s1 s2 s4 s6 s8 aA ai ak aB al ab aI a8;omega
   ·rcases a7 with a7|a7|a7
    ·rcases a8 with a8|a8|a8|a8
     ·clear * - a8 a7;omega
     ·clear * - s1 s2 s4 s6 s8 aF aD ai ak aB al ab aq aI a8 a7 aj;omega
     ·clear * - s1 s2 s4 s6 s8 aF aD ai am ak aB al ab aq aI a8 a7 ao aj;omega
     ·clear * - s1 s2 s4 s6 s8 aD ai am ak al ab aq aI a8 aG;omega
    ·clear * - s1 s2 s4 s6 s8 aA aD ai am ak aB al ab aq aI a7 ao aj;omega
    ·clear * - s1 s2 s4 s6 s8 aA aD ai am ak al ab aq aI a7;omega
  ·rcases ab with ab|ab
   ·rcases aK with aK|aK
    ·rcases a9 with a9|a9|a9
     ·rcases aM with aM|aM
      ·clear * - s1 s2 s4 s6 s8 aJ ai am ak aB al ab a8 a9 aM aK aj;omega
      ·clear * - s1 s2 s6 s8 aA aF aJ ai am ak al ab a7 a9 aM aj;omega
     ·rcases a8 with a8|a8|a8|a8
      ·clear * - s1 s2 s4 s6 s8 aA ai av am ak aB al ab a8 a7 a9 aM aK aj;omega
      ·clear * - s2 s4 s6 s8 aF aJ ai av am ak aB al ab a8 a7 a9 aj;omega
      ·clear * - s1 s2 s4 s6 s8 ai av ak aB al ab a8 a9 aj;omega
      ·clear * - s1 s2 s4 s6 s8 ai av ak aB al ab a8 a9;omega
     ·rcases aj with aj|aj
      ·clear * - s1 s2 s4 s6 s8 aJ ai aB al ab ap a9 aj;omega
      ·rcases a8 with a8|a8|a8|a8
       ·rcases a7 with a7|a7|a7
        ·clear * - a8 a7;omega
        ·clear * - s2 s6 s8 aF ai am ak ab ap a8 a7 a9 ao aj;omega
        ·clear * - s2 s6 s8 aF ai am ak ab ap a8 a7 a9 aj;omega
       ·rcases a7 with a7|a7|a7
        ·clear * - s2 s6 s8 aF ai am ak ab ap a8 a7 a9 ao aj;omega
        ·clear * - a8 a7;omega
        ·clear * - a8 a7;omega
       ·clear * - s1 s2 s6 s8 ai ak ab ap a8 a9 aj;omega
       ·clear * - s1 s2 s6 s8 ai ak ab ap a8 a9 aj;omega
    ·rcases aH with aH|aH
     ·rcases a8 with a8|a8|a8|a8
      ·rcases a9 with a9|a9|a9
       ·clear * - s2 s4 s6 s8 aJ ai am ak aB al ab a9 aH aj;omega
       ·clear * - s2 s4 s6 s8 ai av am ak aB al ab a8 a7 a9 aH aj aS;omega
       ·clear * - s2 s4 s6 s8 ai am ak aB al ab ap a8 a7 a9 aH aj;omega
      ·clear * - s2 s4 s6 s8 aJ ai av am ak aB al ab ap a8 a9 aH aj;omega
      ·clear * - s1 s2 s4 s6 s8 ai av ak aB al ab ap a8 a9 aH aj;omega
      ·clear * - s1 s2 s4 s6 s8 ai av ak aB al ab ap a8 a9 aH;omega
     ·rcases a8 with a8|a8|a8|a8
      ·rcases a9 with a9|a9|a9
       ·clear * - s1 s2 s6 s8 a8 a7 a9 aH aK;omega
       ·clear * - s1 s2 s6 s8 ai av ab a8 a7 a9 aH aK;omega
       ·clear * - s1 s2 s6 s8 am ap a8 a7 a9 aH aK;omega
      ·rcases a7 with a7|a7|a7
       ·clear * - s2 s6 s8 aJ ai av am ab ap a8 a7 a9 aH aK;omega
       ·clear * - a8 a7;omega
       ·clear * - a8 a7;omega
      ·rcases a7 with a7|a7|a7
       ·clear * - s1 s2 s6 s8 ai av am ab ap a8 a7 a9 aH aK;omega
       ·clear * - a8 a7;omega
       ·clear * - a8 a7;omega
      ·clear * - s1 s2 s6 s8 aA ai av am ab ap a8 a9 aH;omega
   ·rcases aj with aj|aj
    ·rcases a9 with a9|a9|a9
     ·clear * - s1 s2 s4 s6 s8 aA aJ aD ai aB al ab aq a9 aM aj;omega
     ·clear * - s1 s2 s4 s6 s8 aA aJ aD ai av aB al ab aq a9 aM aj;omega
     ·clear * - s1 s2 s4 s6 s8 aA aJ aD ai aB al ab aq ap a9 aM aj;omega
    ·rcases ao with ao|ao|ao
     ·rcases aw with aw|aw|aw
      ·clear * - s1 s4 s6 s8 aA av am ak ab ap a9 aw ao aj;omega
      ·rcases a9 with a9|a9|a9
       ·clear * - s1 s6 s8 aA aF ai am ak ab a7 a9 aw ao aj;omega
       ·rcases aC with aC|aC|aC|aC
        ·clear * - s1 s6 s8 av am ak ab a9 aC aw ao aj;omega
        ·clear * - s6 s8 ai av ak ab a9 aC aw ao aj;omega
        ·clear * - s1 s6 s8 aA aF aD ai av am ak al ab aq a7 a9 aC aw ao aj aG;omega
        ·clear * - s1 ai av ak ab a9 aC aw ao aj;omega
       ·rcases aC with aC|aC|aC|aC
        ·clear * - s1 s6 s8 am ak ab ap a9 aC aw ao aj;omega
        ·clear * - s6 s8 ai ak ab ap a9 aC aw ao aj;omega
        ·clear * - s1 s6 s8 aA aF aD ai am ak al ab aq ap a7 a9 aC aw ao aj aG;omega
        ·rcases a7 with a7|a7|a7
         ·rcases aL with aL|aL|aL
          ·clear * - s1 am ak ab ap aL a9 aC aw ao aj;omega
          ·clear * - s0 s1 aF ai am ak aN al ab aq aI aL a7 a9 aC aw ao aj aR;omega
          ·clear * - s1 ai ak ab aL a9 aC aw ao aj;omega
         ·clear * - aA ai am ak ab ap a7 a9 aC aw ao aj;omega
         ·clear * - s0 s1 ai am ak aN al ab aq ap aL a7 a9 aC aw ao aj;omega
      ·rcases aq with aq|aq
       ·clear * - s1 s4 s6 s8 aA ai av al ab aq ap a9 aw ao aG;omega
       ·rcases a8 with a8|a8|a8|a8
        ·rcases a7 with a7|a7|a7
         ·clear * - a8 a7;omega
         ·clear * - s0 s4 s6 s8 aA aD ai am aN al aq aL a7 aw ao;omega
         ·rcases aO with aO|aO|aO
          ·clear * - s0 s1 s6 s8 aD ai aQ aN al aq ap aO a7 ao aG;omega
          ·clear * - s0 s1 s6 s8 aD ai aQ aN al aq aI aP ap aO a8 a7 ao aK aR aG;omega
          ·clear * - s0 s1 s4 s6 s8 ai aN al aq aP ap aO a7 aw ao aG;omega
        ·clear * - s0 s4 s6 s8 aF aD ai aN al aq aL a8 a7 aw ao aG;omega
        ·rcases a7 with a7|a7|a7
         ·clear * - s0 s4 s6 s8 aF aD ai aQ aN al aq aO aL a8 a7 aw ao aG;omega
         ·clear * - a8 a7;omega
         ·clear * - a8 a7;omega
        ·clear * - s0 s1 s4 s6 s8 aD ai aN al aq aP ap a8 aw ao aG;omega
     ·rcases a7 with a7|a7|a7
      ·rcases a8 with a8|a8|a8|a8
       ·clear * - a8 a7;omega
       ·clear * - s2 s4 s6 s8 aF av am ak ab ap a8 a7 a9 ao aj;omega
       ·clear * - s2 s4 s6 s8 aF av am ak ab ap a8 a7 a9 ao aj;omega
       ·clear * - s2 s4 s6 s8 aF av am ak ab ap a8 a7 a9 ao aj;omega
      ·clear * - s2 s4 s6 s8 aA av am ak ab ap a7 a9 ao aj;omega
      ·clear * - s2 s4 s6 s8 aA av am ak ab ap a7 a9 ao aj;omega
     ·clear * - s1 s2 s4 s6 s8 aA aD av ak al ab aq ap a9 ao aj;omega
 ·rcases aq with aq|aq
  ·clear * - s2 s4 s6 s8 aA aJ ai av am ak al ab aq ap a9 aG;omega
  ·clear * - s0 s2 s4 s6 s8 aA aJ aD ai am ak aN al ab aq aP ap aG;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end UnitFrame52Even
end
section
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
set_option maxHeartbeats 8000000 in
theorem K5N {o g a y m k l R T d pole₀ π₀ zd i e b v H:ℤ}
  (s0:o=2*d+y)
  (s1:i>=0)
  (s2:b<=i)
  (s4:i<=e)
  (s6:H>=0)
  (s7:H+i<=1)
  (av:g>=0)
  (aw:2*o+y-a>= -i)
  (a8:l<=2*pole₀-o)
  (aG:4*R>= -m-2*i-2*a)
  (aH:T+k+3*i>=0)
  (aL:4*T>= -π₀-1)
  (aj:2*k-3*pole₀+a+2*d-(a%2)+8*i-b+2*zd+v>=0)
  (aq:10*k-2*l-10*pole₀+3*a+6*d-2*o-(a%2)+34*i-2*b+4*zd+2*v+H>=0)
  (aJ:3*k-l-3*pole₀+2*a+2*d-3*(a%2)+13*i-b+6*zd+3*v>=0)
  (aB:3*k-5*pole₀+2*a+4*d-2*(a%2)+13*i-2*b+7*zd+3*v>=0)
  (aI:π₀<=2*m+a+3*i\/π₀<=4*m+4*i-e)
  (ai:pole₀<=0\/pole₀ <= -zd-R\/pole₀ <= -g-T)
  (aF:2*R>=2*d+2*y-2*g-2*a\/4*R>=2*y-8*g-2*a+m-2)
  (a7:(a%2)=0\/(a%2)=1)
  (a9:y=0\/y=1)
  (ao:(a%2)=1\/a=0\/a>=2)
  (am:d = -1\/d=0\/d>=1)
  (aA:zd=0\/zd>=1)
  (ap:(a%2)=1\/k=0\/k>=4)
  (aD:2*(o+2*g)>=3*m\/2*R=o+2*g-m-i-a)
  (al:k=m-2*i\/k>=m-2*i+1)
  (ak:b=0\/m=0\/k>=m-2*i+1)
  (ab:g-zd=v\/g-zd=v+2)
  (aN:R-T-3*v<=4\/R-T-3*v>=8)
  (aC:v<= -4\/v>=0)
  (aM:k+2*(a%2)-4*v<=12\/k+2*(a%2)-4*v>=16)
  (aK:pole₀-3*v<=12\/pole₀-3*v>=13) :
  0<=10*k-7*l-pole₀+4*a+9*d-7*o-2*(a%2)+39*i-6*b+10*zd+5*v:=by
 rcases al with al|al
 ·rcases ak with ak|ak|ak
  ·rcases ai with ai|ai|ai
   ·rcases a7 with a7|a7
    ·rcases ap with ap|ap|ap
     ·clear * - a7 ap;omega
     ·clear * - s0 s1 av aw a8 aj aB ai a7 a9 ap ak ab aC;omega
     ·clear * - s0 s1 av aw a8 aj aB ai a7 a9 ap ak ab;omega
    ·rcases a9 with a9|a9
     ·clear * - s0 s1 s7 av aw a8 aj aq aB ai a7 a9 ak ab aC;omega
     ·clear * - s0 s1 s7 av aw a8 aj aq aB ai a7 a9 ak ab aC;omega
   ·rcases am with am|am|am
    ·clear * - s0 s6 s7 aw a8 aj a7 a9 am ak;omega
    ·clear * - s1 s7 av a8 aG aj aq ai am aA al ak ab aC;omega
    ·clear * - s1 s7 av a8 aG aj aq ai am aA al ak ab aC;omega
   ·rcases aA with aA|aA
    ·rcases aD with aD|aD
     ·clear * - s0 s1 s7 av a8 aH aj aq aB ai a7 a9 aA aD al ak;omega
     ·rcases aF with aF|aF
      ·rcases a7 with a7|a7
       ·clear * - s0 s1 a8 aG aH aB ai aF a7 a9 aA aD al ak ab aN;omega
       ·clear * - s0 s1 a8 aG aH aJ aB ai aF a7 a9 aA aD al ak ab aN;omega
      ·clear * - s0 s1 s7 a8 aH aj aq aB ai aF a7 aA aD al ak;omega
    ·rcases a7 with a7|a7
     ·rcases ab with ab|ab
      ·rcases aD with aD|aD
       ·clear * - s0 s1 s7 av a8 aj aq a7 a9 am aA aD al ak ab;omega
       ·clear * - s0 s1 s7 a8 aG aj aq aF a7 am aA aD al ak ab;omega
      ·rcases aK with aK|aK
       ·rcases a9 with a9|a9
        ·clear * - s0 s1 aw a8 aH aJ ai a7 a9 aA ak ab aM aK;omega
        ·rcases am with am|am|am
         ·clear * - s0 s7 aw a8 aj aq aJ a7 a9 am ak;omega
         ·clear * - s0 s1 s7 a8 aH aj aq aJ ai a7 a9 ao am aA ak ab aM aK;omega
         ·clear * - s0 s1 s7 a8 aH aj aq aJ ai a7 a9 am aA ak ab aM aK;omega
       ·rcases aF with aF|aF
        ·clear * - s0 s1 s7 av aw a8 aH aj aq ai aF a7 a9 ao aA aD al ak ab aK;omega
        ·clear * - s0 s1 s7 av a8 aj aq aF a7 a9 ao aD al ak ab aK;omega
     ·rcases am with am|am|am
      ·clear * - s0 s1 s7 aw a8 aq aJ a7 a9 am ak;omega
      ·clear * - s0 s1 s7 aw a8 aq aJ a7 a9 am ak;omega
      ·clear * - s0 s1 s7 av aw a8 aG aH aq aJ ai aF a7 a9 am aA aD al ak ab;omega
  ·rcases ap with ap|ap|ap
   ·clear * - s0 s2 s6 s7 av aw a8 aj aq a9 aA ap al ak ab aC;omega
   ·rcases aC with aC|aC
    ·rcases ao with ao|ao|ao
     ·clear * - s0 s2 s7 av aw a8 aj aq a9 ao ap al ak ab aC;omega
     ·clear * - s2 s7 av a8 aj aq a7 ao ap al ak ab aC;omega
     ·clear * - s0 s2 s7 av aw a8 aj aq a9 ao ap al ak ab aC;omega
    ·rcases ao with ao|ao|ao
     ·clear * - s0 s2 s7 aw a8 aj aq a9 ao aA ap al ak aC;omega
     ·clear * - s2 s7 a8 aj aq a7 ao aA ap al ak aC;omega
     ·clear * - s0 s2 s7 aw a8 aj aq a9 ao aA ap al ak aC;omega
   ·clear * - s1 ap al ak;omega
  ·clear * - al ak;omega
 ·rcases ai with ai|ai|ai
  ·rcases a7 with a7|a7
   ·rcases ao with ao|ao|ao
    ·clear * - a7 ao;omega
    ·clear * - s1 s2 av a8 aj aB ai a7 ao ap ab;omega
    ·clear * - s0 s1 s2 av aw a8 aB ai a7 a9 ao ap ab;omega
   ·rcases ab with ab|ab
    ·clear * - s0 s2 s7 av aw a8 aj aq aB ai a7 a9 am ab;omega
    ·clear * - s0 s2 s6 s7 av aw a8 aj aq aB ai a7 a9 ab aC;omega
  ·rcases am with am|am|am
   ·rcases a7 with a7|a7
    ·clear * - s0 s2 aw a8 aG aj aB ai a7 a9 am aA ap al;omega
    ·clear * - s0 s2 s6 s7 aw a8 aj a7 a9 am;omega
   ·clear * - s1 s2 s7 av a8 aG aq aB ai am aA al ab aC;omega
   ·clear * - s1 s2 s7 av a8 aG aq aB ai am aA al ab aC;omega
  ·rcases aI with aI|aI
   ·rcases a9 with a9|a9
    ·clear * - s0 s2 s6 s7 av aw a8 aL aj aq aB aI ai a7 a9 al ab aC;omega
    ·rcases ap with ap|ap|ap
     ·clear * - s0 s2 s6 s7 av aw a8 aH aL aj aB aI ai a9 ap al ab aC;omega
     ·clear * - s0 s1 s2 av aw a8 aL aj aB aI ai a7 a9 ap al ab aC;omega
     ·clear * - s0 s1 s2 av aw a8 aL aj aB aI ai a7 a9 ap al ab;omega
   ·rcases a7 with a7|a7
    ·rcases ao with ao|ao|ao
     ·clear * - a7 ao;omega
     ·clear * - s0 s1 s2 s4 s6 s7 av a8 aG aL aj aB aI ai aF a7 a9 ao aD al ab;omega
     ·clear * - s0 s1 s2 s4 s6 s7 av a8 aG aL aj aB aI ai aF a7 a9 ao aD al ab;omega
    ·clear * - s0 s1 s2 s4 s6 s7 av a8 aG aL aj aq aJ aB aI ai aF a7 a9 aD al ab;omega
end ucs
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
