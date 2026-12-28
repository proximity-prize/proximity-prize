import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
import ProximityPrize.SubmissionBinaryLower.BinPack01
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
section ProofsH16PassP067
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uChb:Rules53 .p 16 ⟨462809532,179775701,-368229252,100000200,120385583,-220385183,-79775281,0,23916583,260995235,0,100000000,-51845857,20,2487961,3130016,5417335⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨f,D,g,E,j,l,m,n,o,s,t,x,cm,rb⟩,I,P,N,J,K,O,S,W,Q,_,_,_,d,_,U,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,B,C,R⟩|⟨A,B,C,R,V⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩;linarith only[I,O,K,J,S,P,D,E,ezr,erz,A,B,C,R];linarith only[I,O,K,J,S,D,E,ezr,erz,A,B,C,R,V];linarith only[I,N,Q,O,K,U,J,P,D,E,ezr,erz,A,B];linarith only[I,N,Q,O,K,U,J,D,E,ezr,erz,A,B,C];linarith only[I,N,Q,O,K,U,J,P,D,E,ezr,erz,A,B];obtain F|F:=h.byR74 1;linarith only[K,ez,kwz,A,F];linarith only[I,N,O,J,S,P,D,E,ez,kz,A,B,C,F];linarith only[I,N,Q,W,K,J,D,E,ez,kz,kwz,A,B,C];obtain F|F:=h.byR74 3;linarith only[K,ez,kwz,A,F];linarith only[I,N,Q,d,J,S,P,D,E,ez,kz,A,B,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨W,C,d,D,N,S,f,g,j,l,m,n,E,o⟩,_,I,Q,J,_,P,R,_,K,_,U,_,_,_,_,_,_,_,_,V⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩;linarith only[Q,K,P,V,J,R,I,C,D,N,E,ie,gr,her,A];linarith only[Q,K,P,J,R,I,C,D,N,E,ie,gr,her,A,F];rcases hf with O|O;linarith only[K,U,J,R,I,C,D,N,E,hg,ie,B,A,F,O];linarith only[K,P,J,I,C,D,S,E,hg,ie,ef,gr,B,A,F,O];linarith only[Q,K,P,J,I,C,D,N,E,ie,gr,her,hw,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨g,D,j,E,U,R,l,m,n,o,s,t,W,x⟩,N,F,_,I,_,d,J,_,_,Q,V,_,_,_,f,_,S,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,K,P⟩|⟨B,C,K,P⟩|⟨B,C,K⟩;rcases nu with A|A;linarith only[N,Q,S,I,J,F,D,E,R,hg,ie,hs,hL,hX,B,C,A];linarith only[N,V,I,J,F,D,E,U,hg,ie,hs,hL,hX,B,C,A];rcases nu with A|A;linarith only[N,Q,S,I,J,F,D,E,R,hg,ie,hs,B,C,K,P,A];linarith only[N,V,I,J,F,D,E,U,hg,ie,hs,B,C,K,P,A];rcases nu with A|A;linarith only[N,Q,S,I,J,F,D,E,R,hg,ie,hs,B,C,K,P,A];linarith only[N,V,I,J,F,D,E,U,hg,ie,hs,B,C,K,P,A];linarith only[N,Q,d,f,I,J,F,D,E,hs,rv,O,B,C,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[Q,S,I,J,F,D,E,R,W,ie,hs,hX,lmu,xmu,O,y,A];linarith only[Q,d,f,I,J,F,D,E,W,hs,rv,lmu,xmu,O,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,m,um,K,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,N,E,Q,J,S,l,s,A0,P,d,D0,g,E0,_,_,_,o,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,C0⟩|⟨B,C0⟩|⟨B,C0⟩
  ·specialize one B
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,D,U,H0⟩|⟨C,D,U⟩|⟨C,D,U⟩|⟨C,D⟩|⟨C,D,U,H0⟩|⟨C,D,U⟩|⟨C,D,U,_⟩|⟨C,D⟩
   ·linarith only[S,D0,o,E0,s,hg,hw,high.eq,C]
   ·linarith only[S,D0,o,E0,s,hg,hw,high.eq,C]
   ·linarith only[N,P,A0,S,s,E,m,K,hg,ie,la,hw,high.eq,C,D,U]
   ·obtain A|A:=step53 r 14;linarith only[N,Q,P,S,o,s,E,m,K,hg,ie,la,high.eq,C,D,A];linarith only[N,Q,P,l,J,s,E,m,K,av,hg,ie,high.eq,C,D,A]
   ·obtain A|A:=h.byR74 6;linarith only[N,S,o,J,E,m,K,hg,ie,la,high.eq,C,D,U,H0,A];linarith only[N,d,E0,J,s,E,m,K,ie,B,C,D,U,H0,A]
   ·obtain A|A:=h.byR74 5;linarith only[N,Q,S,o,J,E,m,K,hg,ie,la,high.eq,C,D,U,A];obtain R|R:=step53 k 10;linarith only[N,Q,A0,S,s,E,m,K,ie,B,C,D,U,A,R];rcases h.vCases with F|⟨F,N0,R0,S0,T0,O0⟩;linarith only[N,Q,d,l,J,E,m,K,B,C,D,U,A,R,F];linarith only[N,Q,l,J,E,g,ie,high.eq,B,C,D,U,A,F,N0,O0]
   ·rcases h.vCases with A|⟨A,t,I0,P0,K0,J0⟩;rcases h.ubv high with ⟨R,O⟩|⟨R,O,f,n⟩|⟨R,O,f,n⟩|⟨R,O,f,n,F0⟩|⟨R,O,f,n,F0⟩;linarith only[N,P,d,J,E,av,ie,lm,high.eq,high.w2,B,C,D,U,A,R];obtain F|F:=h.byR74 5;linarith only[N,P,S,o,J,E,g,K,lm,high.eq,high.w2,B,C,D,U,F];linarith only[N,P,d,l,J,E,g,K,high.eq,B,C,D,U,A,O,F];linarith only[N,P,l,o,J,E,g,K,lm,high.eq,B,C,D,U,A,O];linarith only[N,P,d,J,E,g,K,ie,lm,high.eq,B,C,D,U,A,O];linarith only[N,P,d,J,E,g,K,ie,lm,high.eq,B,C,D,U,A,O];linarith only[N,P,l,J,E,g,ie,high.eq,high.w2,B,C,D,U,A,t,J0]
   ·rcases se B C with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with A|⟨A,t,I0,P0,K0,J0⟩;rcases h.ubv high with ⟨R,O⟩|⟨R,O,f,n⟩|⟨R,O,f,n⟩|⟨R,O,f,n,F0⟩|⟨R,O,f,n,F0⟩;linarith only[N,Q,P,d,J,E,av,ie,lm,high.eq,high.w2,B,C,D,A,R];obtain F|F:=h.byR74 5;obtain x|x:=step53 r 10;linarith only[S,D0,o,hg,lm,high.eq,O,x];linarith only[N,Q,P,o,J,E,g,K,high.eq,B,C,D,A,f,F,x];linarith only[N,Q,P,d,l,J,E,g,K,high.eq,B,C,D,A,O,F];obtain F|F:=step53 k 17;linarith only[A0,lm,high.eq,B,C,A,O,F];linarith only[N,Q,P,l,o,J,E,g,K,hg,high.eq,D,eq7,A,f,F];obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[S,ay,ie,lm,high.eq,O,F];obtain x|x:=step53 p 231;obtain V|V:=step53 w 22;linarith only[d,S,ya,hg,ie,high.eq,C,n,F,x,V];obtain W|W:=step53 r 12;obtain I|I:=step53 e 0;linarith only[S,ie,lm,high.eq,B,V,W,I];obtain j|j:=h.byR74 5;linarith only[A0,S,D0,ya,lm,high.eq,F,V,j];linarith only[W,I,j];obtain I|I:=h.byR74 6;linarith only[N,Q,P,J,E,g,K,high.w5,B,C,D,A,f,W,I];linarith only[N,Q,P,d,l,J,E,g,K,high.w5,B,C,D,A,I];obtain V|V:=step53 w 22;linarith only[d,ya,hg,high.eq,O,F,V];obtain W|W:=step53 r 12;obtain I|I:=step53 e 0;linarith only[S,ie,lm,high.eq,B,V,W,I];obtain j|j:=h.byR74 5;linarith only[A0,S,D0,ya,lm,high.eq,F,V,j];linarith only[W,I,j];obtain I|I:=h.byR74 6;linarith only[N,Q,P,J,E,g,K,high.w5,B,D,eq7,A,f,W,I];linarith only[N,Q,P,d,l,J,E,g,K,high.w5,B,C,D,A,I];obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[S,ay,ie,lm,high.eq,O,F];obtain x|x:=step53 p 231;obtain V|V:=step53 w 22;linarith only[d,S,ya,hg,ie,high.eq,C,n,F,x,V];obtain W|W:=step53 r 12;obtain I|I:=step53 e 0;linarith only[S,ie,lm,high.eq,B,V,W,I];obtain j|j:=h.byR74 5;linarith only[A0,S,D0,ya,lm,high.eq,F,V,j];linarith only[W,I,j];obtain I|I:=h.byR74 6;linarith only[N,Q,P,J,E,g,K,high.w5,B,C,D,A,f,W,I];linarith only[N,Q,P,d,l,J,E,g,K,high.w5,B,C,D,A,I];obtain V|V:=step53 w 22;linarith only[d,ya,hg,high.eq,O,F,V];obtain W|W:=step53 r 12;obtain I|I:=step53 e 0;linarith only[S,ie,lm,high.eq,B,V,W,I];obtain j|j:=h.byR74 5;linarith only[A0,S,D0,ya,lm,high.eq,F,V,j];linarith only[W,I,j];obtain I|I:=h.byR74 6;linarith only[N,Q,P,J,E,g,K,high.w5,B,D,eq7,A,f,W,I];linarith only[N,Q,P,d,l,J,E,g,K,high.w5,B,C,D,A,I];rcases h.ubv high with ⟨R,O⟩|⟨R,O,f,n⟩|⟨R,O,f,n⟩|⟨R,O,f,n,F0⟩|⟨R,O,f,n,F0⟩;clear * - K0 R;omega;obtain F|F:=h.byR74 5;linarith only[A0,D0,hg,high.eq,high.w2,A,t,F];linarith only[N,Q,P,l,J,E,g,ie,high.eq,B,C,D,A,t,J0,F];linarith only[A0,l,high.w2,A,t,f];linarith only[ie,high.w2,A,t,O];linarith only[ie,high.w2,A,t,O]
    ·linarith only[N,Q,P,l,J,E,m,K,uv,ie,high.w2,high.w5,B,D,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,P,d,o,E0,J,s,E,m,K,lm,high.eq,high.w2,B,C0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 B with A|⟨A,t,I0⟩|A;linarith only[Q,P,d,o,E0,J,s,E,m,K,av,high.eq,B,C0,y,A];linarith only[d,o,E0,J,s,E,m,K,lm,high.eq,high.w2,B,C0,y,t,I0];linarith only[Q,P,E0,J,E,m,K,uv,ie,high.w2,high.w5,B,C0,y,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[Q,P,d,l,J,s,E,m,K,cm,lm,la,high.eq,high.w2,C0,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end EarlierProof

end ProofsH16PassP067
end
section
open ProximityPrize.SubmissionBinaryLower.uiD
section ProofsLocalE64Small72
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBVJ:EvenRules53 64 ⟨3513088182,2733838471,-3104216793,1027564562,1502657452,-2465063723,-1535236198,0,540250782,3544084980,57498643,92801385,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with K|K|K;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,un,erz,K];linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.pay.floor,un,ez,erz,az,K];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,kwz,K]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  obtain K|K:=ubV hb0 (by decide) 2
  ·obtain D|D:=h.byR74 25;obtain F|F:=step53 k 37;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,ie,la,high.eq,F];linarith only[h.q.hv.1,h.b0,h.pay.pos,h.pay.pole.1,un,yn,ya,cm,hg,la,high.eq,K,D,F];rcases h.ueM high.toHigh53 with ⟨F,a2⟩|F|⟨F,a2,b2,b3⟩|⟨F,a2,b2,b3⟩;obtain S|S:=h.byT74 0;linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,av,cm,hg,high.eq,K,F,S];obtain J|J:=step53 k 38;linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,cm,hg,ie,D,S,J];rcases h.vCases with I|⟨I,a0,a9,t,b7,c0⟩;linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,un,cm,hg,K,S,J,I];linarith only[F,b7];rcases h.bucket hg with S|⟨S,M⟩|⟨S,M⟩|⟨S,M⟩;obtain J|J:=step53 k 38;linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,un,ut,hg,ie,D,J];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ie,high.eq,K,D,F,S,J];linarith only[h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ie,la,hw,high.eq,K,S,M];linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,K,S];linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,K,S];obtain S|S:=ubS (ubj a) (by decide) 0;linarith only[ay,a2,S];obtain J|J:=step53 r 52;linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,K,D,a2,J];obtain I|I:=h.byR74 26;linarith only[h.q.hv.1,h.b0,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,K,J,I];linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,hg,K,I];linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,h.pay.floor,un,cm,hg,high.eq,K,b2]
  ·rcases h.bucket hg with D|⟨D,a3⟩|⟨D,a3⟩|⟨D,a3⟩
   ·rcases h.vCases with F|⟨F,a2,b2,b3,b6,b8⟩
    ·rcases h.ubv high.toHigh53 with ⟨S,M⟩|⟨S,M,o,B⟩|⟨S,M,o,B⟩|⟨S,M,o,B,b1⟩|⟨S,M,o,B,b1⟩
     ·rcases h.cash67 with J|⟨J,U⟩;linarith only[S,J];obtain I|I:=ubS (ubj a) (by decide) 1;obtain O|O:=step53 k 53;obtain Q|Q:=step53 e 0;linarith only[h.q.hv.1,ie,lm,high.eq,K,D,O,Q];obtain N|N:=h.byT74 24;obtain V|V:=h.byR74 21;linarith only[h.q.hc,h.q.hv.2,h.bi,un,lm,high.eq,K,D,F,U,Q,N,V];linarith only[ay,high.eq,K,D,I,O,Q,V];obtain V|V:=h.byR74 21;linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.floor,un,lm,high.eq,K,D,F,Q,N,V];linarith only[ay,high.eq,K,D,I,O,Q,V];obtain Q|Q:=h.byT74 22;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,lm,high.eq,D,F,U,I,O,Q];linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ay,ie,lm,high.eq,D,F,I,O,Q];obtain O|O:=h.byR74 22;obtain Q|Q:=h.byT74 22;obtain N|N:=step53 r 44;linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,I,N];linarith only[h.q.hc,h.bi,un,ie,high.eq,high.w5,K,D,F,U,O,Q,N];obtain N|N:=step53 r 44;linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,I,N];obtain V|V:=h.byT74 24;linarith only[h.q.hc,h.bi,un,ie,high.eq,high.w5,K,D,F,U,O,N,V];linarith only[h.q.hc,h.bi,h.pay.floor,un,ie,high.eq,high.w5,K,D,F,O,N,V];obtain Q|Q:=step53 p 47;obtain N|N:=step53 a 6;linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.floor,un,ie,high.eq,K,D,U,O,Q,N];obtain V|V:=step53 T 83;linarith only[h.q.hv.1,h.pay.floor,un,ie,high.eq,high.w5,K,D,U,Q,N,V];obtain W|W:=step53 k 53;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,K,D,O,W];linarith only[h.q.hc,h.bi,h.pay.floor,un,ie,high.eq,high.w5,D,F,U,Q,V,W];obtain N|N:=step53 k 53;linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,K,D,O,N];obtain V|V:=h.byT74 21;obtain W|W:=step53 p 48;obtain j|j:=ubS (ubj a) (by decide) 4;linarith only[h.q.he.1,h.pay.floor,un,ay,high.eq,high.w5,D,U,N,V,W,j];obtain s|s:=step53 T 83;linarith only[h.q.he.1,h.q.hv.1,un,ie,high.eq,high.w5,K,D,U,N,W,s];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ya,high.eq,high.w5,D,F,Q,N,j,s];obtain j|j:=step53 r 47;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.eq,high.w5,D,F,U,N,V,j];obtain s|s:=ubS (ubj a) (by decide) 4;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,ay,high.eq,K,D,F,U,V,j,s];obtain a4|a4:=step53 T 83;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.eq,high.w5,K,D,F,U,N,a4];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,un,high.w5,D,F,N,W,j,a4];obtain W|W:=step53 w 88;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,high.eq,D,F,O,N,V,W];linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.floor,un,ie,high.eq,high.w5,D,F,N,V,W]
     ·rcases h.high72 high.toHigh53 with ⟨J,U⟩|J|⟨J,U,l⟩|⟨J,U,l⟩;linarith only[S,J];obtain I|I:=h.byR74 21;obtain O|O:=step53 p 158;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,K,D,M,B,J,O];linarith only[h.q.hc,h.bi,h.pay.pole.1,un,hg,high.eq,K,F,M,o,J,I,O];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,K,D,F,B,J,I];obtain I|I:=h.byR74 21;obtain O|O:=step53 r 42;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,M,O];linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.eq,K,D,F,M,o,l,I,O];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,K,D,F,M,l,I];obtain I|I:=h.byR74 21;obtain O|O:=step53 b 0;obtain Q|Q:=step53 i 0;linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.pay.pole.1,un,hg,high.eq,K,o,l,I,O,Q];linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,high.eq,high.w2,K,D,F,M,l,O,Q];obtain Q|Q:=h.byR74 20;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,Q];linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,high.eq,K,D,F,M,l,O,Q];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,K,D,F,M,o,l,I]
     ·rcases h.ueM high.toHigh53 with ⟨J,U⟩|J|⟨J,U,l,a1⟩|⟨J,U,l,a1⟩;linarith only[S,J];obtain I|I:=step53 b 0;obtain O|O:=step53 k 53;linarith only[h.q.he.2,lm,high.eq,K,D,F,M,O];linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,lm,high.eq,D,F,M,B,J,I,O];linarith only[h.q.he.2,h.bi,F,M,I];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,K,D,F,M,U,l,a1];rcases h.uBVI high.toHigh53 with I|I|I|I|I|I;linarith only[S,I];linarith only[h.q.he.2,F,M,I];linarith only[U,I];linarith only[h.q.hi,F,M,I];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,K,D,F,U,a1,I];obtain O|O:=step53 r 44;obtain Q|Q:=step53 a 2;obtain N|N:=ubS (ubj a) (by decide) 0;linarith only[ay,U,N];obtain V|V:=h.byR74 21;linarith only[h.q.he.2,hg,lm,F,M,U,V];linarith only[h.q.hi,F,M,O,V];linarith only[h.q.he.2,hg,lm,F,M,O,Q];obtain Q|Q:=ubS (ubj a) (by decide) 1;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,K,D,F,a1,O,Q];obtain N|N:=step53 e 0;linarith only[h.q.hi,F,M,N];linarith only[h.q.hc,h.bi,h.pay.pole.1,un,high.eq,high.w5,K,D,F,M,I,O,N]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,K,D,B]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,high.w5,K,D,B]
    ·rcases h.ubv high.toHigh53 with ⟨S,M⟩|⟨S,M,o,B⟩|⟨S,M,o,B⟩|⟨S,M,o,B,b1⟩|⟨S,M,o,B,b1⟩;linarith only[b6,S];linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ie,high.eq,high.w2,K,D,F,a2,B];linarith only[h.q.he.2,h.q.hi,high.w2,F,a2,o];linarith only[ie,high.w2,F,a2,M];linarith only[ie,high.w2,F,a2,M]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,lm,high.eq,high.w2,D,a3]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,lm,high.eq,high.w2,D,a3]
   ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,cm,ie,lm,high.eq,high.w2,a3]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalE64Small72
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCRF:EvenRules53 128 ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.oddLimit,un,ut,ezr,erz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨S,D,g,L,j,l,m,n,o,s,U,t,x,y⟩,E,_,_,F,R,I,M,K,_,_,d,N,_,_,f,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with C|⟨C,O,P,Q,V,W⟩;obtain B|B:=step53 k 0;obtain A|A:=ubV hb0 (by decide) 0;linarith only[E,R,f,F,M,h.oddLimit,S,D,L,hg,B,A];linarith only[R,d,hw,B,A];obtain A|A:=h.byR74 0;linarith only[E,K,I,F,h.oddLimit,D,L,hg,hw,C,B,A];linarith only[E,K,I,F,M,h.oddLimit,D,L,hg,hw,C,A];obtain B|B:=ubS (ubj a) (by decide) 0;obtain A|A:=step53 k 2;linarith only[E,K,I,F,N,D,hg,C,P,Q,B,A];obtain J|J:=h.byR74 0;linarith only[E,K,I,F,N,D,hg,hw,C,B,A,J];linarith only[E,I,F,M,N,D,hg,ie,hw,C,B,J];linarith only[U,O,B]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,A,um,ut,uv,av,uk,ur,ue,yn,I,z,o,rb⟩,Q,_,_,B,R,J,L,N,_,x,y,E,s,_,_,_,I0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with D|⟨D,E0,L0,M0,N0,O0⟩
  ·obtain m|m:=h.byR74 42
   ·obtain n|n:=ubV hb0 (by decide) 2;linarith only[N,R,y,I0,s,L,hg,high.eq,m,n];linarith only[N,R,y,B,A,ut,I,o,hg,lm,high.w2,m,n]
   ·rcases h.ueM high.toHigh53 with ⟨n,g⟩|n|⟨n,g,l,J0⟩|⟨n,g,l,J0⟩
    ·linarith only[x,J,B,L,A,I,o,hg,lm,high.eq,D,m,n]
    ·rcases h.bucket hg with S|⟨S,K⟩|⟨S,K⟩|⟨S,K⟩;obtain F|F:=ubS (ubj a) (by decide) 0;obtain C|C:=step53 k 85;obtain M|M:=ubV hb0 (by decide) 2;obtain O|O:=step53 r 102;linarith only[Q,R,I0,L,A,ut,hg,ie,la,high.eq,F,M,O];linarith only[Q,N,J,R,B,L,A,ut,hg,F,M,O];linarith only[R,y,ie,high.w5,m,S,C,M];obtain M|M:=ubV hb0 (by decide) 2;linarith only[Q,N,J,B,A,ut,high.eq,D,n,S,F,C,M];linarith only[Q,x,J,B,A,ut,high.eq,D,m,n,S,F,M];linarith only[I,n,F];linarith only[J,B,L,A,ut,I,lm,la,high.eq,high.w2,D,S,K];linarith only[J,B,L,A,ut,I,lm,la,high.eq,high.w2,D,S,K];linarith only[J,I0,B,L,A,ut,I,o,lm,la,high.eq,D,K]
    ·obtain S|S:=ubV hb0 (by decide) 2;linarith only[N,J,R,B,L,E,A,I,o,hg,high.eq,g,S];rcases h.bucket hg with F|⟨F,G0⟩|⟨F,G0⟩|⟨F,G0⟩;linarith only[Q,x,B,E,A,I,ie,lm,high.eq,D,l,S,F];linarith only[x,R,B,L,E,A,I,ie,high.eq,g,l,F,G0];linarith only[x,R,B,L,E,A,I,ie,high.eq,g,l,F,G0];linarith only[x,R,B,L,E,A,I,o,ie,high.eq,g,l,G0]
    ·rcases h.ubv high.toHigh53 with ⟨S,K⟩|⟨S,K,B0,C0⟩|⟨S,K,B0,C0⟩|⟨S,K,B0,C0,K0⟩|⟨S,K,B0,C0,K0⟩
     ·clear * - n S;omega
     ·obtain F|F:=step53 w 171;obtain C|C:=step53 k 85;linarith only[N,R,s,L,hg,high.eq,m,l,F,C];obtain M|M:=ubV hb0 (by decide) 2;linarith only[N,J,s,L,hg,high.eq,l,F,C,M];linarith only[N,J,B,E,A,I,o,hg,high.eq,D,g,F,M];rcases h.bucket hg with C|⟨C,V⟩|⟨C,V⟩|⟨C,V⟩;obtain M|M:=ubV hb0 (by decide) 2;linarith only[Q,N,J,R,B,L,E,A,I,hg,high.eq,l,M];linarith only[Q,J,B,E,A,I,high.eq,D,K,B0,F,C,M];linarith only[J,B,L,E,A,I,high.eq,D,g,K,B0,C,V];linarith only[J,B,L,E,A,I,high.eq,D,g,K,B0,C,V];linarith only[J,B,L,E,A,I,o,high.eq,D,g,K,B0,V]
     ·obtain F|F:=step53 a 2;rcases h.bucket hg with C|⟨C,V⟩|⟨C,V⟩|⟨C,V⟩;obtain M|M:=ubV hb0 (by decide) 2;linarith only[N,J,R,s,L,hg,high.eq,l,F,M];linarith only[Q,J,B,E,A,I,high.eq,D,m,K,F,C,M];linarith only[N,J,B,L,E,A,I,lm,high.eq,D,g,C,V];linarith only[N,J,B,L,E,A,I,lm,high.eq,D,g,C,V];linarith only[N,J,B,L,E,A,I,o,lm,high.eq,D,g,V];obtain C|C:=ubS (ubj a) (by decide) 1;obtain M|M:=ubV hb0 (by decide) 2;linarith only[N,J,R,s,L,z,hg,high.eq,l,C,M];rcases h.bucket hg with O|⟨O,t⟩|⟨O,t⟩|⟨O,t⟩;linarith only[Q,J,B,E,A,z,lm,high.eq,D,K,C,M,O];linarith only[N,J,B,L,E,A,lm,high.eq,D,F,C,O,t];linarith only[N,J,B,L,E,A,lm,high.eq,D,F,C,O,t];linarith only[J,B,L,E,A,o,lm,high.eq,high.w5,D,F,C,t];obtain M|M:=h.byR74 43;linarith only[N,I,hg,lm,D,K,C,M];rcases h.bucket hg with O|⟨O,t⟩|⟨O,t⟩|⟨O,t⟩;obtain j|j:=step53 w 173;obtain U|U:=step53 k 86;obtain P|P:=step53 b 0;obtain d|d:=ubS (ubj a) (by decide) 2;obtain W|W:=ubV hb0 (by decide) 2;linarith only[N,J,R,s,L,z,hg,high.eq,l,d,W];linarith only[ie,lm,high.w5,K,F,M,j,U,W];obtain W|W:=ubV hb0 (by decide) 2;linarith only[N,J,R,s,L,hg,high.eq,l,j,W];linarith only[ie,lm,high.w5,K,F,M,j,U,W];linarith only[N,B,D,K,P];obtain P|P:=ubV hb0 (by decide) 2;linarith only[N,J,s,L,hg,high.eq,l,j,U,P];linarith only[Q,J,B,E,A,I,hg,high.eq,D,K,M,j,P];obtain U|U:=ubS (ubj a) (by decide) 3;obtain P|P:=step53 k 86;linarith only[N,R,s,L,K,j,P];obtain d|d:=ubV hb0 (by decide) 2;linarith only[N,J,s,L,z,l,j,U,P,d];linarith only[Q,B,E,A,high.w5,D,K,M,O,j,U,d];obtain P|P:=h.byR74 44;linarith only[N,I,hg,high.eq,high.w5,D,K,U,P];obtain d|d:=step53 k 87;obtain W|W:=step53 b 0;obtain f|f:=ubV hb0 (by decide) 2;linarith only[N,R,y,s,L,hg,high.eq,l,d,f];linarith only[R,y,high.w5,K,O,P,d,f];linarith only[N,B,D,K,W];obtain W|W:=h.byR74 45;obtain f|f:=ubV hb0 (by decide) 2;linarith only[N,j,d,W,f];linarith only[Q,J,B,E,A,I,high.eq,high.w5,D,K,O,P,f];obtain f|f:=ubS (ubj a) (by decide) 6;obtain D0|D0:=ubV hb0 (by decide) 2;linarith only[N,J,s,L,z,l,j,d,f,D0];linarith only[Q,J,B,E,A,z,high.eq,D,K,O,W,f,D0];obtain D0|D0:=step53 k 88;obtain F0|F0:=step53 b 0;obtain H0|H0:=ubV hb0 (by decide) 2;linarith only[N,R,y,s,L,hg,high.eq,l,D0,H0];linarith only[R,y,high.w5,K,O,W,D0,H0];linarith only[N,B,D,K,F0];obtain F0|F0:=ubV hb0 (by decide) 2;linarith only[Q,N,J,R,B,L,E,A,I,hg,high.eq,l,F0];linarith only[Q,J,B,E,A,I,high.eq,high.w5,D,K,O,f,F0];linarith only[J,B,L,E,A,I,high.eq,high.w5,D,K,C,O,t];linarith only[J,B,L,E,A,I,high.eq,high.w5,D,K,C,O,t];linarith only[J,B,L,E,A,I,o,high.eq,high.w5,D,K,C,t]
     ·obtain F|F:=ubV hb0 (by decide) 2;linarith only[R,y,L,E,A,I,o,hg,ie,hw,high.eq,K,F];rcases h.bucket hg with C|⟨C,V⟩|⟨C,V⟩|⟨C,V⟩;obtain M|M:=h.byR74 43;linarith only[Q,B,E,A,I,ie,lm,high.eq,high.w5,D,F,C,M];obtain O|O:=ubS (ubj a) (by decide) 2;linarith only[Q,x,J,B,E,A,z,high.eq,D,F,C,M,O];obtain j|j:=step53 p 809;obtain U|U:=step53 r 88;linarith only[R,I,hg,ie,high.eq,high.w5,M,O,U];obtain P|P:=ubS (ubj a) (by decide) 3;linarith only[R,z,ie,high.eq,high.w5,C0,F,C,j,U,P];linarith only[Q,B,E,A,I,ie,high.eq,high.w5,D,C0,F,C,j,P];obtain U|U:=step53 w 173;linarith only[Q,J,B,E,A,I,hg,high.eq,D,K,F,O,U];obtain P|P:=h.byR74 44;linarith only[Q,B,E,A,I,ie,high.eq,high.w5,D,F,C,U,P];obtain d|d:=ubS (ubj a) (by decide) 4;linarith only[Q,x,B,E,A,ie,high.w5,D,F,C,P,d];obtain W|W:=h.byR74 45;linarith only[Q,B,E,A,I,ie,high.eq,high.w5,D,F,C,d,W];obtain f|f:=step53 k 107;linarith only[R,y,ie,high.w5,F,C,W,f];linarith only[Q,x,B,E,A,I,ie,high.eq,high.w5,D,F,C,f];linarith only[J,B,L,E,A,I,lm,high.eq,D,g,K,C,V];linarith only[J,B,L,E,A,I,lm,high.eq,D,g,K,C,V];linarith only[J,B,L,E,A,I,o,lm,high.eq,D,g,K,V]
     ·obtain F|F:=ubV hb0 (by decide) 2;linarith only[R,y,L,E,A,I,o,hg,ie,hw,high.eq,K,F];rcases h.bucket hg with C|⟨C,V⟩|⟨C,V⟩|⟨C,V⟩;obtain M|M:=h.byR74 43;linarith only[Q,B,E,A,I,ie,lm,high.eq,high.w5,D,F,C,M];obtain O|O:=ubS (ubj a) (by decide) 2;linarith only[Q,x,J,B,E,A,z,high.eq,D,F,C,M,O];obtain j|j:=step53 p 809;obtain U|U:=step53 r 88;linarith only[R,I,hg,ie,high.eq,high.w5,M,O,U];obtain P|P:=ubS (ubj a) (by decide) 3;linarith only[R,z,ie,high.eq,high.w5,C0,F,C,j,U,P];linarith only[Q,B,E,A,I,ie,high.eq,high.w5,D,C0,F,C,j,P];obtain U|U:=step53 w 173;linarith only[Q,J,B,E,A,I,hg,high.eq,D,K,F,O,U];obtain P|P:=h.byR74 44;linarith only[Q,B,E,A,I,ie,high.eq,high.w5,D,F,C,U,P];obtain d|d:=ubS (ubj a) (by decide) 4;linarith only[Q,x,B,E,A,ie,high.w5,D,F,C,P,d];obtain W|W:=h.byR74 45;linarith only[Q,B,E,A,I,ie,high.eq,high.w5,D,F,C,d,W];obtain f|f:=step53 k 107;linarith only[R,y,ie,high.w5,F,C,W,f];linarith only[Q,x,B,E,A,I,ie,high.eq,high.w5,D,F,C,f];linarith only[J,B,L,E,A,I,lm,high.eq,D,g,K,C,V];linarith only[J,B,L,E,A,I,lm,high.eq,D,g,K,C,V];linarith only[J,B,L,E,A,I,o,lm,high.eq,D,g,K,V]
  ·obtain m|m:=ubS (ubj a) (by decide) 0;obtain n|n:=ubV hb0 (by decide) 2;linarith only[N,J,B,L,E,A,o,hg,high.eq,D,E0,m,n];rcases h.bucket hg with S|⟨S,K⟩|⟨S,K⟩|⟨S,K⟩;linarith only[Q,N,J,B,E,A,high.eq,high.w2,D,E0,m,n,S];linarith only[N,J,B,L,E,A,high.eq,high.w2,D,E0,m,S,K];linarith only[N,J,B,L,E,A,high.eq,high.w2,D,E0,m,S,K];linarith only[N,J,B,L,E,A,o,high.eq,high.w2,D,E0,m,K];linarith only[I,E0,m]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
open ProximityPrize.SubmissionBinaryLower.uiD
section ProofsPrice73fix73F128r4x0
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCDt:Rules53 .f 128 ⟨60000003000,39260529316,-59999997000,13823468743,16176531657,-30000000000,-5116928808,0,5294391556,52317880915,0,60000000200,-12058671158,10,808671358,0,294132864⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,re,un,ut,ezr,erz,t0,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,h.oddLimit,un,ut,yn,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   obtain I|I:=h.byR74 15
   ·linarith only[h.q.hv.1,ez,kwz,tf,I]
   ·obtain F|F:=ubV hb0 (by decide) (-2)
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uk,ez,kz,kwz,y0,F]
    ·rcases h.neg hz with O|⟨O,s⟩
     ·rcases h.vCases with Q|⟨Q,a2,b2,b9,f0,c5⟩
      ·rcases h.ucJ with ⟨W,a4⟩|⟨W,a4⟩|⟨W,a4,b6,c3⟩|⟨W,a4,b6,c3⟩|⟨W,a4,b6,c3⟩|⟨W,a4,b6,c3⟩|⟨W,a4,b6,c3⟩;linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,uk,y0,I,F,Q,W];obtain U|U:=ubS (ubj a) (by decide) 0;obtain V|V:=step53 w 0;linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,y0,I,F,Q,V];linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,ez,y0,I,a4,U,V];obtain V|V:=step53 w 0;linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,y0,I,F,Q,V];obtain l|l:=step53 k 0;linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,tf,y0,V,l];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,tf,y0,Q,V,l];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,Q,a4,b6];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,Q,a4,b6];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,Q,a4,b6];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,Q,a4,b6];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,Q,a4,b6]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
       linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,tf,y0,O,Q,b9,c5,ve]
     ·rcases h.vCases with Q|⟨Q,a2,b2,b9,f0,c5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,y0,I,F,O,s,Q]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
       obtain W|W:=h.byR74 16;linarith only[tf,s,Q,ve,W];linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,y0,F,O,Q,c5,W]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨a7,a1⟩|⟨a7,a1⟩;rcases hf with I|I;rcases more (by omega) with F|F;linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,a1,I,F];linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,a7,a1,F];rcases more (by omega) with F|F;linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,ie,a7,a1,F];linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,a7,a1,F];linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,her,a7,a1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step hg
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,K⟩|⟨D,K,N,B⟩|⟨D,K,N,B⟩|⟨D,K,N⟩;rcases nu with I|I;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,ie,hk,hL,D,K,I];linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,hL,D,K,I];rcases nu with I|I;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,ie,hk,D,K,B,I];linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,D,K,B,I];rcases nu with I|I;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,ie,hk,D,K,B,I];obtain F|F:=h.byR74 31;linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,un,ut,hg,ie,hk,D,K,B,I,F];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,ie,hk,J,K,B,F];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.cz,un,ut,hk,rv,J,D,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with I|I;linarith only[h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,ie,hs,rv,lmu,J,y,I];rcases uca nuq with F|⟨F,j⟩;linarith only[h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,ie,hk,lmu,J,y,I,F];rcases h.bucket hg with O|⟨O,s⟩|⟨O,s⟩|⟨O,s⟩;linarith only[J,O];linarith only[h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.cz,un,ut,hk,rv,J,y,F,j,s];linarith only[h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.cz,un,ut,hk,rv,y,F,j,O,s];linarith only[h.q.hi,h.q.hr,h.bi,h.so,h.cz,un,ut,cm,ie,hk,rv,y,I,F,s]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,a5⟩|⟨J,a5⟩|⟨J,a5⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,K,N,B⟩|⟨D,K,N⟩|⟨D,K,N⟩|⟨D,K⟩|⟨D,K,N,B⟩|⟨D,K,N⟩|⟨D,K,N,_⟩|⟨D,K⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,D]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,D]
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,hg,ie,hw,high.eq,D,K,N]
   ·obtain I|I:=h.byR74 57;linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,hg,la,high.eq,D,K,I];rcases h.ueM high with ⟨F,j⟩|F|⟨F,j,b3,b5⟩|⟨F,j,b3,b5⟩;linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,av,ie,high.eq,J,D,K,I,F];linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ie,high.eq,J,D,K,I,F];linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,hg,ie,high.eq,D,K,j];linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,D,b3]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,ie,high.eq,D,K,B]
   ·obtain I|I:=step53 r 89;linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,hg,ie,high.eq,D,N,I];rcases h.vCases with F|⟨F,j,b3,b5,b7,b4⟩;obtain O|O:=step53 a 0;linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,high.eq,J,D,N,I,F,O];obtain Q|Q:=step53 k 83;linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ie,J,D,N,I,Q];linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,high.eq,J,D,N,F,O,Q];linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hg,ie,high.eq,D,N,F,j,b4]
   ·rcases h.ubv high with ⟨I,S⟩|⟨I,S,o,a8⟩|⟨I,S,o,a8⟩|⟨I,S,o,a8,c0⟩|⟨I,S,o,a8,c0⟩;linarith only[h.q.hc,h.q.hi,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,J,D,K,N,I];obtain F|F:=h.byR74 42;linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,lm,high.w2,D,K,N,F];rcases h.vCases with O|⟨O,s,f3,d2,g0,c6⟩;linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,J,D,K,N,S,F,O];linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,J,D,K,N,F,O,s,c6];rcases h.vCases with F|⟨F,j,b3,b5,b7,b4⟩;linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,J,D,K,N,S,F];linarith only[h.q.he.2,h.q.hi,high.w2,o,F,j];rcases h.vCases with F|⟨F,j,b3,b5,b7,b4⟩;obtain O|O:=ubS (ubj a) (by decide) 0;linarith only[h.q.hv.1,ay,ie,lm,high.eq,S,O];obtain Q|Q:=step53 k 106;linarith only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,ya,ie,lm,high.eq,J,D,K,N,F,O,Q];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,D,K,N,S,F,Q];linarith only[ie,high.w2,S,F,j];rcases h.vCases with F|⟨F,j,b3,b5,b7,b4⟩;obtain O|O:=ubS (ubj a) (by decide) 0;linarith only[h.q.hv.1,ay,ie,lm,high.eq,S,O];obtain Q|Q:=step53 k 106;linarith only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,ya,ie,lm,high.eq,J,D,K,N,F,O,Q];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,D,K,N,S,F,Q];linarith only[ie,high.w2,S,F,j]
   ·rcases se J D with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ie,lm,high.eq,high.w2,J,D,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ie,lm,high.eq,high.w2,J,K,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,ie,lm,high.eq,J,a5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,ie,lm,high.eq,J,a5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,ie,lm,high.eq,J,a5,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsPrice73fix73F128r4x0
end
section
open ProximityPrize.SubmissionBinaryLower.uiD
section ProofsH16PassF267
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uChX:Rules53 .f 16 ⟨612512162,306256251,-289697742,100000200,137592151,-237591751,-43396982,0,30859061,50,0,100000000,-89713613,20,9570495,0,1714389⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -16 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,kz,t0,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   obtain D|D:=h.byR74 1
   ·linarith only[h.q.hv.1,ez,kwz,tf,D]
   ·obtain F|F:=ubV hb0 (by decide) (-2)
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uk,ez,kz,kwz,y0,F]
    ·rcases h.vCases with J|⟨J,s,b9,b6,c0,a8⟩
     ·rcases h.ucJ with ⟨U,a3⟩|⟨U,a3⟩|⟨U,a3,a9,b2⟩|⟨U,a3,a9,b2⟩|⟨U,a3,a9,b2⟩|⟨U,a3,a9,b2⟩|⟨U,a3,a9,b2⟩;linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,uk,y0,D,F,J,U];obtain B|B:=ubS (ubj a) (by decide) 0;linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,y0,D,F,J,a3,B];obtain a6|a6:=step53 w 0;linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,kwz,y0,D,F,J,a6];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,a6];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,J,a3,a9];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,J,a3,a9];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,J,a3,a9];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,J,a3,a9];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,J,a3,a9]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,kz,kwz,y0,D,J,a8,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨K,Q⟩|⟨K,Q⟩;rcases more (by omega) with D|D;linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,av,cm,hg,K,Q,D];linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,K,Q,D];linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,gr,her,K,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,N⟩|⟨I,N,V,o⟩|⟨I,N,V,o⟩|⟨I,N,V⟩
   ·rcases nu with D|D;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,hL,I,N,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hk,hL,I,N,D]
   ·rcases nu with D|D;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,I,N,o,D];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hk,I,N,o,D]
   ·rcases h.vCases with D|⟨D,j,a0,a5,b3,a7⟩
    ·rcases nu with F|F;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,I,N,o,F];obtain J|J:=h.byR74 3;linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,un,ut,hg,hk,I,N,o,D,F,J];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,hk,O,N,o,D,J]
    ·have vr:=hv D
     rcases nu with F|F;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hg,hs,I,N,o,D,j,a7,F];obtain J|J:=h.byR74 3;linarith only[h.q.he.2,h.q.hv.2,hg,I,D,F,J];obtain U|U:=step53 w 4;linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,hk,O,N,o,D,a7,J,U];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,O,N,o,D,a7,U]
   ·rcases h.vCases with D|⟨D,j,a0,a5,b3,a7⟩
    ·obtain F|F:=step53 w 0;linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.cz,re,un,ut,hk,O,I,V,D,F];obtain J|J:=step53 k 0;linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,re,un,ut,O,I,V,F,J];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,hk,O,I,V,D,F,J]
    ·have vr:=hv D
     obtain F|F:=h.byR74 0;linarith only[h.q.he.2,vr,F];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,O,I,V,D,a7,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,av,ue,cm,hs,lmu,O,y,D]
   ·rcases h.bucket hg with F|⟨F,S⟩|⟨F,S⟩|⟨F,S⟩
    ·linarith only[O,F]
    ·rcases h.vCases with J|⟨J,s,b9,b6,c0,a8⟩
     ·rcases uca nuq with U|⟨U,a3⟩;linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,hk,lmu,O,y,D,S,J,U];linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ue,hk,O,y,S,J,U,a3]
     ·have vr:=hv J
      rcases uca nuq with U|⟨U,a3⟩;linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,lmu,O,y,D,S,J,a8,U];linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,O,y,S,J,a8,vr,U,a3]
    ·rcases h.vCases with J|⟨J,s,b9,b6,c0,a8⟩
     ·rcases uca nuq with U|⟨U,a3⟩;linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,hk,lmu,y,D,F,S,J,U];obtain B|B:=step53 w 0;linarith only[h.q.hi,h.q.hr,h.bi,h.cz,re,un,ut,hk,y,F,S,J,U,a3,B];obtain a6|a6:=step53 k 0;linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,re,un,ut,y,F,S,U,a3,B,a6];linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,hk,y,F,S,J,U,a3,B,a6]
     ·have vr:=hv J
      rcases uca nuq with U|⟨U,a3⟩;linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,lmu,y,D,F,S,J,a8,U];obtain B|B:=h.byR74 0;linarith only[h.q.he.2,vr,B];linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,y,F,S,J,a8,U,a3,B]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ue,cm,hk,rv,lmu,y,D,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with O|⟨O,a4⟩|⟨O,a4⟩|⟨O,a4⟩
  ·specialize one O
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨I,N,V,o⟩|⟨I,N,V⟩|⟨I,N,V⟩|⟨I,N⟩|⟨I,N,V,o⟩|⟨I,N,V⟩|⟨I,N,V,_⟩|⟨I,N⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,I]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,I]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hg,la,hw,high.eq,I,N,V]
   ·obtain D|D:=step53 r 14;linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,un,ut,hg,la,high.eq,I,N,D];rcases h.vCases with F|⟨F,S,l,a1,b4,b7⟩;linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,O,I,N,D,F];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hg,high.eq,I,N,F,S,b7]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,hg,la,high.eq,I,N,o]
   ·obtain D|D:=step53 r 11;linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.cz,un,ut,av,hg,la,high.eq,I,V,D];rcases h.vCases with F|⟨F,S,l,a1,b4,b7⟩;obtain J|J:=h.byR74 5;linarith only[h.q.he.2,D,J];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,O,I,V,F,J];obtain J|J:=step53 r 12;linarith only[hg,high.eq,I,S,a1,J];linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,O,I,V,F,S,b7,J]
   ·rcases h.vCases with D|⟨D,j,a0,a5,b3,a7⟩;rcases h.ubv high with ⟨F,S⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1⟩|⟨F,S,l,a1,b4⟩|⟨F,S,l,a1,b4⟩;linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,av,lm,high.eq,O,I,N,V,D,F];obtain J|J:=step53 k 13;linarith only[h.q.hc,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,O,I,N,V,D,l,J];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,I,N,V,D,J];obtain J|J:=step53 k 13;linarith only[h.q.he.2,lm,high.eq,O,I,D,S,J];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,I,N,V,D,J];linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,O,I,N,V,D,S];linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,O,I,N,V,D,S];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,O,I,N,V,D,j,a7]
   ·rcases se O I with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,O,I,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,O,N,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,la,high.eq,high.w2,O,a4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,la,high.eq,high.w2,O,a4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,la,high.eq,high.w2,O,a4,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end EarlierProof

end ProofsH16PassF267
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBSe:Rules53 .g 64 ⟨394091392,394091392,-1108566400,235663364,318619836,-554283200,-158428028,0,16848554,559966848,0,0,-158492760,0,14818353,0,11024372⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨A,B,D,C⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩;linarith only[A,erz,ezr,h.q.hc,un,B,C];linarith only[un,h.q.hc,erz,ezr,h.q.hL,B,A];linarith only[un,h.q.hc,erz,ezr,h.q.hL,B,A];linarith only[un,h.q.hc,erz,ezr,h.q.hL,B,A];linarith only[ez,kwz,h.q.hc,h.q.hi,kz,uk,h.q.hL,B,uv,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨W,R,d,f,E,S,j,l,m,n,o,s,N,t⟩,O,_,D,_,_,F,J,P,_,_,Q,_,K,_,_,_,_,_,_,V⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,I⟩|⟨B,C,I⟩|⟨B,C⟩;rcases hf with A|A;linarith only[F,A,ie,V,J,O,K,Q,E,D,C,hg];linarith only[B,A,ie,J,O,K,Q,S,R,D,C,hg];rcases hf with A|A;linarith only[J,B,Q,F,O,K,ie,A,E,D,C,hg];linarith only[J,B,ie,Q,O,K,S,A,R,D,C,hg];rcases id hp with A|⟨A,U⟩|A;clear * - A B;omega;linarith only[J,ie,P,her,gr,K,N,F,E,U,I,B];linarith only[hw,ie,P,her,gr,N,F,E,D,I,A];linarith only[hw,ie,P,her,gr,N,E,F,D,I,B];linarith only[hw,ie,P,her,gr,E,N,F,D,C,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨V,O,t,x,P,Q,W,ur,ue,yn,ya,ay,R,rb⟩,N,_,_,_,_,U,C,_,_,n,E,_,D,_,o,_,_,_,s,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step hg
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,I⟩|⟨B,I,J,K⟩|⟨B,I,J,K⟩|⟨B,I,J⟩
   ·rcases nu with A|A;linarith only[hk,E,C,A,N,D,ie,Q,O,B,I,lmu,hg];linarith only[C,hk,E,U,A,N,D,ie,P,B,I,lmu,hg]
   ·rcases nu with A|A;linarith only[hk,E,C,A,N,D,ie,Q,O,K,B,hg,I];linarith only[C,hk,E,U,A,N,D,ie,P,K,B,hg,I]
   ·rcases nu with A|A;linarith only[hk,E,C,B,N,D,ie,Q,O,hg,A,lmu,K];linarith only[C,hk,E,U,B,N,D,ie,P,hg,A,lmu,K]
   ·rcases nu with A|A
    ·linarith only[hk,E,C,rv,A,F,D,ie,Q,O,R,lmu,J]
    ·rcases h.vCases with S|⟨S,d,f,j,l,m⟩
     ·linarith only[hk,s,n,S,F,W,R,B,o,J]
     ·have vr:=hv S
      linarith only[C,hk,P,F,D,U,ie,S,R,B,rv,J]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[hk,E,C,A,Q,D,ie,R,O,y,hL,lmu,F];linarith only[C,hk,E,A,ie,D,R,P,y,rv,lmu,V,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,x,uv,j,uk,ur,ue,yn,ya,ay,Q,rb⟩,t,_,U,_,O,V,o,d,_,C0,P,_,m,_,_,_,D0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,G0⟩|⟨E,G0⟩|⟨E,G0⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,R,S,Q0⟩|⟨A,R,S⟩|⟨A,R,S⟩|⟨A,R⟩|⟨A,R,S,Q0⟩|⟨A,R,S⟩|⟨A,R,S,_⟩|⟨A,R⟩
   ·linarith only[hw,high.eq,m,P,O,o,D0,A,hg]
   ·linarith only[O,D0,P,A,m,hw,o,high.eq,hg]
   ·linarith only[j,o,ie,un,t,m,P,hg,high.eq,R,S,A]
   ·linarith only[ie,high.eq,o,P,t,m,j,hg,un,U,R,A]
   ·linarith only[ie,high.eq,m,o,P,t,j,hg,un,R,Q0,A]
   ·obtain B|B:=h.byR74 22;rcases h.vCases with D|⟨D,K,n,s,B0,I0⟩;obtain C|C:=h.byR74 21;linarith only[P,O,o,C,D0,high.eq,m,hg,d,A];obtain I|I:=step53 r 44;linarith only[ie,high.eq,m,D0,o,O,hg,C,I,A];rcases h.uCases with F|⟨F,D1,S0,E1,F1⟩;obtain N|N:=step53 k 41;obtain J|J:=step53 i 0;linarith only[I,J,O,m,N,o,A];rcases h.ueM high with ⟨f,N0⟩|f|⟨f,N0,R0,T0⟩|⟨f,N0,R0,T0⟩;obtain l|l:=h.byT74 0;linarith only[l,F,f];obtain A0|A0:=step53 k 40;linarith only[o,P,I,O,A0,m,A];linarith only[J,I,E,P,ie,F,Q,U,S,A0,A];linarith only[high.eq,J,Q,I,E,P,ie,F,U,S,f,A];linarith only[m,high.eq,N0,hg,O,d,o,P,B,A];linarith only[B,hg,high.eq,o,O,R0,d,m,A];linarith only[I,high.eq,N,B,t,m,D,V,la,j,U,S,A];linarith only[d,high.eq,o,S0,O,m,hg,B,P,A];linarith only[B,K,high.eq,d,hg,s,A];rcases h.vCases with D|⟨D,K,n,s,B0,I0⟩;linarith only[B,high.eq,C0,Q,D,E,m,j,ie,U,S,o,A];linarith only[high.eq,ie,j,V,E,B,Q,uv,U,S,K,A]
   ·rcases h.vCases with B|⟨B,W,F0,L0,O0,G1⟩;rcases h.ubv high with ⟨D,K⟩|⟨D,K,n,s⟩|⟨D,K,n,s⟩|⟨D,K,n,s,B0⟩|⟨D,K,n,s,B0⟩;rcases h.cash67 with C|⟨C,U0⟩;clear * - D C;omega;obtain I|I:=h.byT74 0;obtain F|F:=step53 k 53;obtain N|N:=step53 e 0;linarith only[O,N,high.eq,E,ie,F,lm,A];obtain J|J:=h.byR74 21;linarith only[hg,J,P,j,O,lm,D,I,d];linarith only[Q,high.w5,J,E,N,um,R,S,B,A];linarith only[B,A,high.eq,t,D,V,j,F,I,R,S,C0,hg];obtain F|F:=h.byR74 21;obtain N|N:=step53 r 42;linarith only[ie,D0,hg,O,lm,P,N];rcases h.uCases with J|⟨J,V0,P0,W0,X0⟩;obtain f|f:=step53 k 53;obtain l|l:=step53 i 0;linarith only[high.eq,l,f,lm,E,F,N,A];obtain A0|A0:=step53 k 52;linarith only[A0,high.eq,ie,lm,E,P,O,A];linarith only[ie,l,A,Q,N,B,E,A0,J,R,S];linarith only[N,V,F,A,B,t,D0,high.eq,f,j,R,S];linarith only[hg,P,F,lm,O,P0,d];rcases h.uCases with N|⟨N,Y0,Z0,A1,B1⟩;obtain J|J:=step53 k 53;linarith only[Q,N,ie,high.eq,E,F,J,B,R,S,lm,A];linarith only[C0,V,A,E,B,J,N,R,S,F,Q];obtain J|J:=step53 k 53;obtain f|f:=ubS (ubj a) (by decide) 1;linarith only[ie,F,lm,high.eq,E,ay,f,J,O,A];obtain l|l:=step53 r 44;linarith only[ie,hg,lm,ya,l,F,f,O];linarith only[ie,Q,um,high.w5,E,J,l,R,S,B,A];linarith only[hg,V,A,high.eq,t,uv,J,j,N,R,S,C0];obtain C|C:=h.byR74 21;obtain I|I:=step53 r 42;linarith only[O,P,K,I,lm,hg,high.eq,D0];linarith only[high.eq,n,B,I,Q,E,D,x,R,S,C,A];linarith only[K,C0,B,C,E,Q,high.eq,D,x,R,S,V,A];obtain C|C:=step53 k 53;linarith only[lm,C,E,d,K,B,high.eq,A];linarith only[hg,n,d,V,t,C,B,D,x,R,S,high.eq,A];obtain C|C:=ubS (ubj a) (by decide) 0;linarith only[lm,O,high.eq,ay,K,ie,C];obtain I|I:=step53 k 53;obtain F|F:=h.byR74 21;linarith only[lm,O,ya,P,hg,C,F,d];linarith only[ie,B,F,I,E,high.w5,D,x,R,S,Q,A];linarith only[B,I,K,V,t,C0,hg,D,x,R,S,A,high.eq];obtain C|C:=ubS (ubj a) (by decide) 0;linarith only[K,ie,high.eq,O,lm,ay,C];obtain I|I:=step53 k 53;obtain F|F:=h.byR74 21;linarith only[hg,F,P,d,lm,C,ya,O];linarith only[Q,high.w5,I,E,ie,F,D,x,R,S,B,A];linarith only[high.eq,I,ie,B,A,t,K,D,x,R,S,V,hg];rcases h.ubv high with ⟨D,K⟩|⟨D,K,n,s⟩|⟨D,K,n,s⟩|⟨D,K,n,s,B0⟩|⟨D,K,n,s,B0⟩;clear * - D O0;omega;obtain C|C:=h.byR74 21;linarith only[B,P,C,high.eq,hg,high.w2,W,d];linarith only[high.eq,j,C,E,V,Q,ie,uv,R,S,W,A];linarith only[V,B,n,d,high.w2,W];linarith only[B,high.w2,ie,K,W];linarith only[K,ie,B,high.w2,W]
   ·rcases se E A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨B,W⟩|⟨B,W,F0,L0⟩|⟨B,W,F0,L0⟩|⟨B,W,F0,L0,O0⟩|⟨B,W,F0,L0,O0⟩;rcases h.cash67 with D|⟨D,K⟩;clear * - B D;omega;rcases h.vCases with C|⟨C,U0,H1,I1,C1,J1⟩;obtain I|I:=h.byT74 0;obtain F|F:=step53 k 69;obtain N|N:=step53 e 0;linarith only[O,N,high.eq,E,ie,F,lm,A];obtain J|J:=h.byR74 21;linarith only[hg,B,P,j,lm,O,J,I,d];linarith only[Q,um,high.w5,E,N,J,U,y7,C,A];linarith only[B,eq7,high.eq,t,uv,V,j,F,I,U,y7,C0,hg];obtain F|F:=h.byR74 21;obtain N|N:=step53 r 42;linarith only[ie,hg,D0,O,P,lm,N];rcases h.uCases with J|⟨J,V0,P0,W0,X0⟩;obtain f|f:=step53 k 69;obtain l|l:=step53 i 0;linarith only[high.eq,l,f,F,E,N,lm,A];obtain A0|A0:=step53 k 68;linarith only[A0,high.eq,ie,P,E,lm,O,A];linarith only[ie,E,eq7,Q,N,C,l,A0,J,U,y7];linarith only[N,V,F,eq7,C,t,D0,high.eq,f,j,U,y7];linarith only[hg,P,F,lm,O,P0,d];rcases h.uCases with N|⟨N,Y0,Z0,A1,B1⟩;obtain J|J:=step53 k 69;linarith only[Q,high.eq,ie,E,F,J,C,N,U,y7,lm,A];linarith only[C0,V,eq7,E,C,J,N,U,y7,F,Q];obtain J|J:=step53 k 69;obtain f|f:=ubS (ubj a) (by decide) 1;linarith only[ie,high.eq,F,ay,lm,E,f,J,O,A];obtain l|l:=step53 r 44;linarith only[ie,lm,hg,l,f,F,O,ya];linarith only[ie,Q,high.w5,J,E,l,C,um,U,y7,A];linarith only[hg,V,eq7,high.eq,t,uv,J,j,N,U,y7,C0];clear * - C1 B;omega;rcases h.vCases with D|⟨D,K,n,s,B0,I0⟩;obtain C|C:=h.byR74 21;obtain I|I:=step53 r 42;linarith only[lm,P,W,I,O,hg,high.eq,D0];linarith only[D,high.eq,I,F0,E,Q,B,x,U,y7,C,A];linarith only[W,D,V,C0,E,Q,high.eq,B,x,U,y7,C,A];obtain C|C:=h.byR74 21;linarith only[high.eq,P,K,D,hg,high.w2,C,d];linarith only[V,ie,j,E,Q,high.eq,C,uv,U,y7,K,A];rcases h.vCases with D|⟨D,K,n,s,B0,I0⟩;obtain C|C:=step53 k 69;linarith only[lm,D,E,d,W,C,high.eq,A];linarith only[high.eq,F0,d,hg,t,C,D,B,x,U,y7,V,eq7];linarith only[V,F0,high.w2,d,D,K];rcases h.vCases with D|⟨D,K,n,s,B0,I0⟩;obtain C|C:=ubS (ubj a) (by decide) 0;linarith only[O,high.eq,lm,W,ie,ay,C];obtain I|I:=step53 k 69;obtain F|F:=h.byR74 21;linarith only[O,hg,ya,lm,P,C,F,d];linarith only[F,Q,ie,high.w5,E,D,I,B,x,U,y7,A];linarith only[C0,hg,W,D,V,t,high.eq,I,B,x,U,y7,eq7];linarith only[D,high.w2,W,ie,K];rcases h.vCases with D|⟨D,K,n,s,B0,I0⟩;obtain C|C:=ubS (ubj a) (by decide) 0;linarith only[W,ay,high.eq,O,lm,ie,C];obtain I|I:=step53 k 69;obtain F|F:=h.byR74 21;linarith only[C,hg,P,lm,F,O,ya,d];linarith only[I,high.w5,D,F,E,Q,B,x,U,y7,ie,A];linarith only[I,high.eq,ie,W,eq7,t,D,B,x,U,y7,V,hg];linarith only[W,D,high.w2,ie,K]
    ·linarith only[ge8,d,V,ie,E,Q,high.w2,high.w5,U,R,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 E with B|⟨B,W⟩|B;linarith only[j,high.eq,P,G0,B,m,ie,o,un,U,y,E];linarith only[o,j,G0,high.eq,P,m,E,ie,un,W,y,B];linarith only[B,V,d,G0,ie,E,high.w2,high.w5,U,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 E with B|⟨B,W,F0⟩|B;linarith only[j,G0,P,B,high.eq,m,ie,o,un,U,y,E];rcases h.vCases with D|⟨D,K,n,s,B0,I0⟩;linarith only[E,lm,D,D0,high.eq,ie,o,B,Q,j,W,y,m];linarith only[E,V,uv,high.eq,high.w2,ie,Q,D,W,y,K,B];linarith only[B,E,V,d,ie,Q,high.w2,high.w5,U,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[j,high.eq,P,high.w2,G0,m,ie,o,un,U,y,Q]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBQ7:Rules53 .p 256 ⟨891392,891392,-2183168,534412,557172,-1091584,-356980,0,58188,1291776,0,0,-265642,0,10387,22338,26180⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨d,J,V,f,Q,g,j,l,m,R,n,o,s,t⟩,D,_,E,_,_,F,N,O,I,U,W,_,P,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,B,C,K⟩|⟨A,B,C,K,S⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩;linarith only[D,J,ezr,erz,A,B,C,K];linarith only[D,J,ezr,erz,A,B,C,S];linarith only[D,E,I,J,ezr,erz,A,B];linarith only[D,E,I,U,F,h.oddLimit,R,ez,ezr,erz,A,C];linarith only[D,E,I,U,F,h.oddLimit,R,ez,ezr,erz,A,B];linarith only[D,E,O,F,P,N,Q,ez,kwz,A,B,C];linarith only[D,E,I,O,F,W,P,N,V,kwz,A,C];linarith only[D,E,I,O,F,P,N,Q,ez,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨s,f,t,x,O,R,uk,ur,ue,yn,ya,ay,U,rb⟩,K,_,Q,_,_,D,J,N,E,m,n,_,F,_,_,_,d,_,_,o⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,I⟩|⟨B,A,I⟩|⟨B,A⟩;rcases hf with C|C;linarith only[K,Q,E,N,D,o,F,J,O,hg,ie,A,C];linarith only[K,Q,E,N,D,d,F,J,R,hg,ie,B,A,C];linarith only[K,Q,E,m,D,n,F,J,O,hg,gr,A,I];rcases hf with C|C;linarith only[K,E,N,D,F,J,O,hg,ie,B,A,I,C];obtain P|P:=step53 r 257;rcases h.vCases with S|⟨S,V,g,W,j,l⟩;linarith only[K,E,D,d,F,J,R,ie,her,B,A,I,C,S];linarith only[hg,B,C,P,V,W];linarith only[E,N,D,F,J,f,R,U,ie,B,A,I,C,P];linarith only[Q,E,N,D,F,O,U,ie,ef,gr,hw,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨j,l,V,m,W,J,n,d,o,s,t,x,R,rb⟩,O,_,f,_,_,D,F,E,_,_,_,_,I,_,_,S,Q,_,g,U⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,P,N⟩|⟨B,C,P,N⟩|⟨B,C,P⟩;rcases nu with A|A;linarith only[O,E,D,Q,I,F,J,hg,ie,hs,lmu,xmu,B,C,A];linarith only[O,E,D,I,F,S,J,hg,ie,hk,hX,lmu,B,C,A];rcases nu with A|A;linarith only[O,E,D,Q,I,F,J,hg,ie,hs,xmu,B,C,N,A];linarith only[O,E,D,I,F,W,hg,ie,hs,xmu,B,C,N,A];rcases nu with A|A;linarith only[O,E,D,Q,I,F,J,hg,ie,hs,lmu,xmu,B,N,A];linarith only[O,E,D,U,V,hg,ie,hk,lmu,xmu,B,N,A];linarith only[D,I,F,d,R,ie,hs,rv,K,B,C,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[f,E,D,Q,U,g,J,R,ie,hs,hX,K,y,A];linarith only[E,D,I,F,S,J,R,ie,hs,rv,lmu,xmu,K,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,x,uv,U,uk,ur,ue,yn,ya,ay,Q,rb⟩,g,_,I,_,j,d,V,f,K,n,o,_,S,_,_,_,B0,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,E0⟩|⟨C,E0⟩|⟨C,E0⟩
  ·specialize one C
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,B,W,A0⟩|⟨A,B,W⟩|⟨A,B,W⟩|⟨A,B⟩|⟨A,B,W,A0⟩|⟨A,B,W⟩|⟨A,B,W,_⟩|⟨A,B⟩
   ·linarith only[g,f,B0,S,V,U,hg,ie,hw,high.eq,A,B,W,A0]
   ·linarith only[j,o,B0,S,V,hg,hw,high.eq,A]
   ·obtain J|J:=step53 r 255;linarith only[f,j,B0,S,V,hg,ie,high.eq,A,J];linarith only[K,f,S,V,U,Q,ie,hw,high.eq,C,A,B,W,J]
   ·linarith only[g,I,K,f,S,V,U,hg,ie,la,high.eq,A,B]
   ·obtain J|J:=h.byR74 101;linarith only[f,j,o,B0,S,hg,la,high.eq,A,J];rcases h.vCases with N|⟨N,s,J0,F0,H0,K0⟩;obtain E|E:=step53 r 204;linarith only[j,B0,S,V,hg,ie,high.eq,A,J,E];rcases h.uCases with F|⟨F,R0,N0,S0,T0⟩;obtain D|D:=h.byR74 102;obtain P|P:=step53 k 153;obtain O|O:=step53 i 0;linarith only[g,S,V,la,high.eq,A,B,W,A0,E,F,D,P,O];rcases h.ueM high with ⟨R,O0⟩|R|⟨R,O0,U0,W0⟩|⟨R,O0,U0,W0⟩;obtain t|t:=h.byT74 0;linarith only[f,j,o,S,V,U,hg,high.eq,A,D,R,t];obtain l|l:=step53 k 152;linarith only[j,o,S,V,A,E,l];linarith only[Q,C,A,B,W,A0,N,E,F,D,O,l];linarith only[Q,ie,high.eq,C,A,B,W,A0,N,E,F,O,R];linarith only[f,j,o,S,V,hg,high.eq,A,D,O0];linarith only[g,o,S,V,U,hg,high.eq,A,B,W,A0,J,P,U0];linarith only[d,U,Q,high.eq,C,A,B,W,A0,N,E,D,P];linarith only[n,S,V,Q,C,A,B,W,A0,N,F,D];linarith only[g,o,S,V,U,hg,ie,high.eq,A,B,W,A0,F];obtain E|E:=h.byR74 102;linarith only[f,hg,high.eq,A,s,F0,E];linarith only[g,d,U,ie,high.eq,C,A,B,W,A0,N,s,E]
   ·obtain J|J:=step53 r 178;linarith only[j,o,B0,S,V,hg,high.eq,A,J];rcases h.vCases with N|⟨N,s,J0,F0,H0,K0⟩;obtain E|E:=h.byR74 89;rcases h.uCases with F|⟨F,R0,N0,S0,T0⟩;obtain D|D:=step53 k 165;linarith only[j,o,S,V,A,J,D];obtain P|P:=step53 i 0;linarith only[g,I,j,B0,S,U,hg,la,high.eq,A,B,W,E,P];linarith only[I,U,Q,high.eq,C,A,B,W,J,N,E,D,P];linarith only[f,j,o,S,V,hg,high.eq,A,E,N0];rcases h.uCases with F|⟨F,R0,N0,S0,T0⟩;rcases h.ueM high with ⟨D,L0⟩|D|⟨D,L0,M0,V0⟩|⟨D,L0,M0,V0⟩;obtain P|P:=h.byT74 0;linarith only[F,D,P];obtain O|O:=step53 k 166;linarith only[I,j,S,V,Q,ie,C,A,B,W,E,F,O];linarith only[I,n,d,Q,C,A,B,W,N,E,F,O];linarith only[I,d,Q,ie,high.eq,C,A,B,W,E,F,D];obtain P|P:=ubS (ubj a) (by decide) 0;linarith only[ay,L0,P];obtain O|O:=step53 k 166;linarith only[g,I,j,S,V,x,ie,high.eq,A,B,W,E,D,L0,O];linarith only[I,n,d,x,Q,high.eq,C,A,B,W,N,D,L0,O];linarith only[g,I,f,o,S,V,U,hg,high.eq,A,B,W,E,M0];obtain D|D:=step53 r 180;linarith only[j,S,V,hg,ie,high.eq,A,E,N0,D];linarith only[I,n,S,V,uv,Q,C,A,B,W,F,D];obtain E|E:=step53 r 180;linarith only[hg,high.eq,A,s,F0,E];linarith only[I,f,d,uv,Q,ie,high.eq,C,A,B,W,s,E]
   ·linarith only[K,f,d,uv,Q,ie,high.w2,high.w5,C,A,B,W]
   ·rcases se C A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨J,m⟩|⟨J,m,D0,P0⟩|⟨J,m,D0,P0⟩|⟨J,m,D0,P0,X0⟩|⟨J,m,D0,P0,X0⟩
     ·rcases h.vCases with N|⟨N,s,J0,F0,H0,K0⟩;obtain E|E:=h.byT74 0;obtain F|F:=step53 k 277;obtain D|D:=step53 e 0;linarith only[j,U,ie,lm,high.w5,C,A,J,E,F,D];obtain P|P:=h.byR74 85;linarith only[g,I,K,f,o,U,hg,lm,high.w5,A,B,J,E,P];linarith only[I,K,uv,Q,high.w5,C,A,B,J,E,D,P];obtain D|D:=step53 r 172;linarith only[g,I,K,n,U,hg,high.eq,high.w5,B,eq7,J,E,F,D];linarith only[I,K,n,d,uv,Q,C,B,eq7,J,E,F,D];obtain F|F:=h.byR74 85;obtain D|D:=step53 r 170;linarith only[g,I,K,f,B0,U,hg,ie,lm,high.w5,A,B,D];rcases h.uCases with P|⟨P,A1,Y0,B1,C1⟩;obtain O|O:=step53 k 276;linarith only[I,K,f,U,Q,ie,lm,high.eq,high.w2,C,A,B,O];obtain R|R:=step53 i 0;obtain t|t:=step53 T 192;obtain l|l:=step53 k 277;linarith only[lm,high.eq,C,A,F,D,R,l];linarith only[I,K,d,Q,C,B,eq7,N,F,D,P,l];obtain l|l:=step53 k 277;linarith only[lm,high.eq,C,A,F,D,R,l];linarith only[I,K,d,Q,C,B,eq7,N,F,D,P,l];linarith only[I,K,Q,C,B,eq7,N,F,D,P,O,R];linarith only[g,I,K,f,o,U,hg,lm,high.w5,A,B,F,Y0];rcases h.uCases with D|⟨D,L0,M0,V0,D1⟩;obtain P|P:=step53 k 277;obtain O|O:=ubS (ubj a) (by decide) 1;linarith only[I,K,ay,Q,ie,lm,high.eq,C,A,B,F,D,P,O];obtain R|R:=step53 r 172;linarith only[g,I,K,ya,hg,ie,lm,high.w5,A,B,F,D,O,R];linarith only[I,K,Q,ie,high.w5,C,A,B,N,D,P,R];linarith only[I,K,n,d,Q,C,B,eq7,N,F,D,P];obtain P|P:=h.byT74 47;obtain O|O:=step53 k 277;obtain R|R:=ubS (ubj a) (by decide) 1;linarith only[j,ay,ie,lm,high.eq,C,A,F,O,R];obtain t|t:=step53 r 172;linarith only[g,I,K,U,ya,hg,ie,lm,high.w5,A,B,F,R,t];obtain l|l:=step53 e 0;linarith only[I,K,U,Q,ie,lm,high.w5,C,A,B,O,t,l];linarith only[I,K,uv,Q,high.w5,C,A,B,N,F,l];obtain R|R:=step53 r 172;linarith only[hg,high.eq,eq7,M0,O,R];linarith only[I,K,n,d,um,Q,C,B,eq7,N,O,R];obtain O|O:=step53 k 277;obtain R|R:=ubS (ubj a) (by decide) 1;linarith only[j,ay,ie,high.eq,high.w5,C,A,F,O,R];obtain t|t:=step53 r 172;linarith only[g,I,K,U,ya,hg,ie,lm,high.w5,A,B,F,R,t];obtain l|l:=step53 e 0;linarith only[I,K,um,Q,ie,high.w5,C,A,B,O,t,l];linarith only[I,K,uv,Q,high.w5,C,A,B,N,F,l];obtain R|R:=step53 r 172;linarith only[hg,high.eq,eq7,M0,O,R];linarith only[I,K,n,d,um,Q,C,B,eq7,N,O,R];clear * - J H0;omega
     ·rcases h.vCases with N|⟨N,s,J0,F0,H0,K0⟩;obtain E|E:=h.byR74 85;obtain F|F:=step53 r 170;linarith only[g,I,K,n,o,B0,U,hg,lm,A,B,m,F];linarith only[I,K,x,Q,high.eq,C,A,B,J,D0,N,E,F];linarith only[I,K,n,d,x,Q,high.eq,C,A,B,J,m,N,E];obtain E|E:=h.byR74 85;linarith only[g,I,K,f,o,U,high.eq,high.w2,A,B,N,s,E];linarith only[I,K,d,x,Q,ie,high.eq,C,A,B,J,s,E]
     ·rcases h.vCases with N|⟨N,s,J0,F0,H0,K0⟩;obtain E|E:=step53 k 277;linarith only[f,lm,high.eq,C,A,m,N,E];linarith only[g,I,K,d,x,U,hg,high.eq,B,eq7,J,D0,N,E];linarith only[f,d,high.w2,D0,N,s]
     ·rcases h.vCases with N|⟨N,s,J0,F0,H0,K0⟩;obtain E|E:=ubS (ubj a) (by decide) 0;linarith only[j,ay,ie,lm,high.eq,m,E];obtain F|F:=step53 k 277;obtain D|D:=h.byR74 85;linarith only[g,I,K,f,U,ya,hg,ie,lm,high.w5,A,B,E,D];obtain P|P:=ubS (ubj a) (by decide) 1;linarith only[I,K,x,ay,Q,ie,lm,high.eq,C,A,B,J,F,D,P];obtain O|O:=step53 r 172;linarith only[g,I,K,x,ya,ie,lm,high.w5,A,B,J,F,D,P,O];linarith only[I,K,x,Q,ie,high.w5,C,A,B,J,N,F,O];linarith only[g,I,K,n,d,x,hg,high.eq,B,eq7,J,m,N,F];linarith only[ie,high.w2,m,N,s]
     ·rcases h.vCases with N|⟨N,s,J0,F0,H0,K0⟩;obtain E|E:=ubS (ubj a) (by decide) 0;linarith only[j,ay,ie,lm,high.eq,m,E];obtain F|F:=step53 k 277;obtain D|D:=h.byR74 85;linarith only[f,j,o,ya,hg,lm,E,D];obtain P|P:=ubS (ubj a) (by decide) 1;linarith only[j,ay,ie,high.eq,high.w5,C,A,F,D,P];obtain O|O:=step53 r 172;linarith only[n,j,o,ya,hg,lm,P,O];linarith only[I,K,x,Q,ie,high.w5,C,A,B,J,N,F,O];linarith only[g,I,K,n,d,x,hg,high.eq,B,eq7,J,m,N,F];linarith only[n,ie,D0,N]
    ·linarith only[I,K,d,un,uv,Q,ie,high.w2,high.w5,C,B,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 C with J|⟨J,m⟩|J;linarith only[I,K,f,S,V,U,ie,la,high.eq,C,E0,y,J];linarith only[K,f,S,V,U,ie,la,high.eq,C,E0,y,J,m];linarith only[I,K,d,S,V,uv,ie,high.w2,high.w5,C,E0,y,J]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 C with J|⟨J,m,D0⟩|J;linarith only[I,K,f,S,V,U,ie,la,high.eq,C,E0,y,J];linarith only[n,d,B0,S,V,U,Q,ie,high.eq,high.w2,y,J,m,D0];linarith only[I,K,d,S,V,uv,ie,high.w2,high.w5,C,E0,y,J]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[I,K,n,d,B0,S,V,U,Q,ie,high.eq,high.w2,E0,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000



theorem uqj {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(4*t=0*H∧R0) ∨ (4*t=1*H∧R1) ∨ (4*t=2*H∧R2) ∨ (4*t=3*H∧R3) ∨ (4*t=4*H∧R4) ∨ (4*t=5*H∧R5) ∨ (4*t=6*H∧R6) ∨ (7*H≤4*t∧R7))
 (tag:4*t=2*H) (pos:0<H) :
  (4*t=2*H∧R2):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega

theorem uqk {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(4*t=0*H∧R0) ∨ (4*t=1*H∧R1) ∨ (4*t=2*H∧R2) ∨ (4*t=3*H∧R3) ∨ (4*t=4*H∧R4) ∨ (4*t=5*H∧R5) ∨ (4*t=6*H∧R6) ∨ (7*H≤4*t∧R7))
 (tag:4*t=3*H) (pos:0<H) :
  (4*t=3*H∧R3):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega

theorem uql {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(4*t=0*H∧R0) ∨ (4*t=1*H∧R1) ∨ (4*t=2*H∧R2) ∨ (4*t=3*H∧R3) ∨ (4*t=4*H∧R4) ∨ (4*t=5*H∧R5) ∨ (4*t=6*H∧R6) ∨ (7*H≤4*t∧R7))
 (tag:4*t=4*H) (pos:0<H) :
  (4*t=4*H∧R4):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega

theorem uqm {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(4*t=0*H∧R0) ∨ (4*t=1*H∧R1) ∨ (4*t=2*H∧R2) ∨ (4*t=3*H∧R3) ∨ (4*t=4*H∧R4) ∨ (4*t=5*H∧R5) ∨ (4*t=6*H∧R6) ∨ (7*H≤4*t∧R7))
 (tag:4*t=5*H) (pos:0<H) :
  (4*t=5*H∧R5):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact h
 ·have := h.1; omega
 ·have := h.1; omega

theorem uiO {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(4*t=0*H∧R0) ∨ (4*t=1*H∧R1) ∨ (4*t=2*H∧R2) ∨ (4*t=3*H∧R3) ∨ (4*t=4*H∧R4) ∨ (4*t=5*H∧R5) ∨ (4*t=6*H∧R6) ∨ (7*H≤4*t∧R7))
 (tag:4*t=6*H) (pos:0<H) :
  (4*t=6*H∧R6):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact h
 ·have := h.1; omega

theorem ued {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(4*t=0*H∧R0) ∨ (4*t=1*H∧R1) ∨ (4*t=2*H∧R2) ∨ (4*t=3*H∧R3) ∨ (4*t=4*H∧R4) ∨ (4*t=5*H∧R5) ∨ (4*t=6*H∧R6) ∨ (7*H≤4*t∧R7))
 (tag:7*H≤4*t) (pos:0<H) :
  (7*H≤4*t∧R7):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact h

theorem uqn {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(t=0∧R0) ∨ (t=0∧R1) ∨ (4*t=H∧R2) ∨ (4*t=H∧R3) ∨ (2*H≤4*t∧R4) ∨ (4*t= -H∧R5) ∨ (4*t= -H∧R6) ∨ (4*t≤ -2*H∧R7))
 (tag:t=0) (pos:0<H) :
  (t=0∧R0) ∨ (t=0∧R1):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·exact .inl h
 ·exact .inr (h)
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega

theorem uhz {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(t=0∧R0) ∨ (t=0∧R1) ∨ (4*t=H∧R2) ∨ (4*t=H∧R3) ∨ (2*H≤4*t∧R4) ∨ (4*t= -H∧R5) ∨ (4*t= -H∧R6) ∨ (4*t≤ -2*H∧R7))
 (tag:4*t=H) (pos:0<H) :
  (4*t=H∧R2) ∨ (4*t=H∧R3):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact .inl h
 ·exact .inr (h)
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega

theorem ugc {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(t=0∧R0) ∨ (t=0∧R1) ∨ (4*t=H∧R2) ∨ (4*t=H∧R3) ∨ (2*H≤4*t∧R4) ∨ (4*t= -H∧R5) ∨ (4*t= -H∧R6) ∨ (4*t≤ -2*H∧R7))
 (tag:4*t=2*H) (pos:0<H) :
  (2*H≤4*t∧R4):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega

theorem ugT {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(t=0∧R0) ∨ (t=0∧R1) ∨ (4*t=H∧R2) ∨ (4*t=H∧R3) ∨ (2*H≤4*t∧R4) ∨ (4*t= -H∧R5) ∨ (4*t= -H∧R6) ∨ (4*t≤ -2*H∧R7))
 (tag:3*H≤4*t) (pos:0<H) :
  (2*H≤4*t∧R4):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega

theorem uqo {t H:ℤ} {R0 R1 R2 R3 R4 R5 R6 R7:Prop}
 (allRows:(t=0∧R0) ∨ (t=0∧R1) ∨ (4*t=H∧R2) ∨ (4*t=H∧R3) ∨ (2*H≤4*t∧R4) ∨ (4*t= -H∧R5) ∨ (4*t= -H∧R6) ∨ (4*t≤ -2*H∧R7))
 (tag:4*t≤ -H) (pos:0<H) :
  (4*t= -H∧R5) ∨ (4*t= -H∧R6) ∨ (4*t≤ -2*H∧R7):=by
 rcases allRows with h|h|h|h|h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact .inl h
 ·exact .inr (.inl h)
 ·exact .inr (.inr (h))

theorem ulh {t H:ℤ} {R0 R1 R2 R3:Prop}
 (allRows:(4*t≤0∧R0) ∨ (0≤4*t∧4*t≤H∧R1) ∨ (4*t=2*H∧R2) ∨ (3*H≤4*t∧R3))
 (tag:4*t≤0) (pos:0<H) :
  (4*t≤0∧R0) ∨ (0≤4*t∧4*t≤H∧R1):=by
 rcases allRows with h|h|h|h
 ·exact .inl h
 ·exact .inr (h)
 ·have := h.1; omega
 ·have := h.1; omega

theorem uet {t H:ℤ} {R0 R1 R2 R3:Prop}
 (allRows:(4*t≤0∧R0) ∨ (0≤4*t∧4*t≤H∧R1) ∨ (4*t=2*H∧R2) ∨ (3*H≤4*t∧R3))
 (tag:4*t=H) (pos:0<H) :
  (0≤4*t∧4*t≤H∧R1):=by
 rcases allRows with h|h|h|h
 ·have := h.1; omega
 ·exact h
 ·have := h.1; omega
 ·have := h.1; omega

theorem umh {t H:ℤ} {R0 R1 R2 R3:Prop}
 (allRows:(4*t≤0∧R0) ∨ (0≤4*t∧4*t≤H∧R1) ∨ (4*t=2*H∧R2) ∨ (3*H≤4*t∧R3))
 (tag:2*H≤4*t) (pos:0<H) :
  (4*t=2*H∧R2) ∨ (3*H≤4*t∧R3):=by
 rcases allRows with h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact .inl h
 ·exact .inr (h)

theorem uqh {t H:ℤ} {R0 R1 R2 R3:Prop}
 (allRows:(4*t≤0∧R0) ∨ (0≤4*t∧4*t≤H∧R1) ∨ (4*t=2*H∧R2) ∨ (3*H≤4*t∧R3))
 (tag:5*H≤4*t) (pos:0<H) :
  (3*H≤4*t∧R3):=by
 rcases allRows with h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact h

theorem uqi {t H:ℤ} {R0 R1 R2 R3:Prop}
 (allRows:(4*t≤0∧R0) ∨ (0≤4*t∧4*t≤H∧R1) ∨ (4*t=2*H∧R2) ∨ (3*H≤4*t∧R3))
 (tag:7*H≤4*t) (pos:0<H) :
  (3*H≤4*t∧R3):=by
 rcases allRows with h|h|h|h
 ·have := h.1; omega
 ·have := h.1; omega
 ·have := h.1; omega
 ·exact h


theorem uq7 {G H L xNear a b M R:ℤ}
 (u:a≤M∨b≤M) (v:M-H≤L) (w:M-2*H≤xNear) (q:4*G-H<M→4*G≤L∧4*G≤M)
 (u':a≤R∨b≤R) (v':R-H≤L) (w':R-2*H≤xNear) (q':4*G-H<R→4*G≤L∧4*G≤R) :
 ∃ U:ℤ,(a≤U∨b≤U)∧U-H≤L∧U-2*H≤xNear∧(4*G-H<U→4*G≤L∧4*G≤U)∧U≤M∧U≤R:=by
 obtain h|h:=le_total M R
 ·exact ⟨M,u,v,w,q,le_rfl,h⟩
 ·exact ⟨R,u',v',w',q',h,le_rfl⟩

theorem uz3 {H L xNear yNear wNear M R U:ℤ}
 (f:(M≤H∧-5*H≤yNear) ∨ (M≤2*H∧2*H≤L∧0≤xNear∧2*H≤yNear) ∨ (M≤3*H∧2*H≤L∧H≤xNear∧9*H≤yNear) ∨ (4*H≤L∧3*H≤xNear∧9*H≤yNear))
 (s:(R≤H∧-4*H≤wNear) ∨ (R≤2*H∧2*H≤L∧0≤xNear∧0*H≤wNear) ∨ (R≤3*H∧2*H≤L∧H≤xNear∧0*H≤wNear) ∨ (4*H≤L∧3*H≤xNear∧6*H≤wNear)) (m:U≤M) (r:U≤R) (pos:0<H):
  ((U≤H∧-5*H≤yNear)∧(U≤H∧-4*H≤wNear)) ∨
  ((U≤2*H∧2*H≤L∧0≤xNear∧2*H≤yNear)∧(U≤2*H∧2*H≤L∧0≤xNear∧0*H≤wNear)) ∨
  ((U≤3*H∧2*H≤L∧H≤xNear∧9*H≤yNear)∧(U≤3*H∧2*H≤L∧H≤xNear∧0*H≤wNear)) ∨
  ((4*H≤L∧3*H≤xNear∧9*H≤yNear)∧(4*H≤L∧3*H≤xNear∧6*H≤wNear)):=by
 rcases f with f|f|f|f <;> rcases s with s|s|s|s
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; right; right; refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> omega

theorem u1e {H L xNear yNear wNear M R U:ℤ}
 (f:(M≤H∧-5*H≤yNear) ∨ (M≤2*H∧2*H≤L∧0≤xNear∧2*H≤yNear) ∨ (M≤3*H∧2*H≤L∧H≤xNear∧9*H≤yNear) ∨ (4*H≤L∧3*H≤xNear∧9*H≤yNear))
 (s:(R≤H∧-2*H≤wNear) ∨ (R≤2*H∧2*H≤L∧0≤xNear∧0*H≤wNear) ∨ (R≤3*H∧2*H≤L∧H≤xNear∧3*H≤wNear) ∨ (4*H≤L∧3*H≤xNear∧15*H≤wNear)) (m:U≤M) (r:U≤R) (pos:0<H):
  ((U≤H∧-5*H≤yNear)∧(U≤H∧-2*H≤wNear)) ∨
  ((U≤2*H∧2*H≤L∧0≤xNear∧2*H≤yNear)∧(U≤2*H∧2*H≤L∧0≤xNear∧0*H≤wNear)) ∨
  ((U≤3*H∧2*H≤L∧H≤xNear∧9*H≤yNear)∧(U≤3*H∧2*H≤L∧H≤xNear∧3*H≤wNear)) ∨
  ((4*H≤L∧3*H≤xNear∧9*H≤yNear)∧(4*H≤L∧3*H≤xNear∧15*H≤wNear)):=by
 rcases f with f|f|f|f <;> rcases s with s|s|s|s
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> omega
 ·right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; right; left; refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> omega
 ·right; right; right; refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> omega

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBQ6:Rules53 .p 128 ⟨68800,68800,-137600,34052,34748,-68800,-21820,0,2492,0,0,0,-16824,0,582,1366,1733⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,l,um,W,m,n,x,ur,ue,yn,ya,ay,cm,rb⟩,C,_,D,_,C0,F,P,K,E,O0,j,_,Q,_,_,P0,Q0,_,_,D0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨B,A,N,o⟩|⟨B,A,N,o,A0⟩|⟨B,A⟩|⟨B,A,N⟩|⟨B,A⟩|⟨B,A,N⟩|⟨B,A,N⟩|⟨B,A⟩
  ·linarith only[C,F,l,ezr,erz,B,A,N,o]
  ·linarith only[C,F,l,ezr,erz,B,A,N,A0]
  ·linarith only[C,D,E,F,l,ezr,erz,B,A]
  ·linarith only[C,D,E,F,j,re,ezr,erz,B,N]
  ·linarith only[C,D,E,O0,F,h.oddLimit,yn,ez,ezr,erz,B,A]
  ·linarith only[C,D,K,F,Q,P,m,ez,kwz,B,A,N]
  ·linarith only[C,D,E,K,F,j,Q,P,P0,n,kwz,B,N]
  ·obtain R|R:=h.byR74 31
   ·linarith only[C,D,E,K,D0,x,ez,kwz,B,A,R]
   ·rcases h.vCases with U|⟨U,s,I0,B0,J0,K0⟩
    ·rcases h.uCases with O|⟨O,t,L0,M0,N0⟩;obtain d|d:=ubV hb0 (by decide) (-3);linarith only[C,D,E,K,F,Q,P,m,ez,kwz,A,d];rcases h.ucJ with ⟨I,J⟩|⟨I,J⟩|⟨I,J,S,g⟩|⟨I,J,S,g⟩|⟨I,J,S,g⟩|⟨I,J,S,g⟩|⟨I,J,S,g⟩;obtain f|f:=h.byT74 0;linarith only[O,I,f];obtain V|V:=step53 k 0;linarith only[C,D,E,C0,Q,P,ez,A,R,O,d,V];linarith only[C,D,E,K,F,B,A,R,U,O,V];obtain f|f:=ubS (ubj a) (by decide) 0;linarith only[C,D,E,F,Q,P,W,ay,A,R,U,d,I,J,f];obtain V|V:=step53 k 0;linarith only[C,D,E,C0,Q,P,W,ez,A,R,d,I,V];linarith only[C,D,E,K,F,W,B,A,R,U,I,V];linarith only[C,D,E,K,F,D0,um,B,A,U,J,S];linarith only[C,D,E,K,Q0,ez,az,B,A,U,O,J];linarith only[C,D,E,K,F,Q,P,W,ez,B,A,I,J,S];linarith only[C,D,E,K,F,Q,P,W,ez,B,A,I,J,S];linarith only[C,D,E,K,F,Q,P,W,ez,B,A,I,J,S];linarith only[C,D,E,K,F,m,x,B,A,R,O]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
     rcases h.neg hz with O|⟨O,t⟩;linarith only[C,D,E,j,Q,P,n,B,A,s,B0,ve,O];linarith only[C,D,E,F,j,n,kz,B,A,s,ve,t]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,ut,g,f,uk,ur,ue,yn,s,ay,U,rb⟩,j,_,m,_,B0,O,R,D,E,_,S,_,P,_,_,_,d,_,_,L0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨C,A⟩|⟨C,A,F⟩|⟨C,A,F⟩|⟨C,A⟩;rcases hf with B|B;linarith only[j,m,E,D,O,S,L0,P,R,g,hg,A,B];linarith only[j,m,E,D,O,S,d,P,R,f,hg,C,A,B];rcases hf with B|B;linarith only[j,m,E,D,O,S,P,R,g,hg,A,F,B];linarith only[j,m,E,D,O,S,d,P,R,f,hg,A,F,B];rcases hf with B|B;linarith only[j,E,D,O,S,P,R,g,hg,C,A,F,B];obtain Q|Q:=step53 r 129;rcases h.vCases with J|⟨J,V,D0,t,E0,F0⟩;rcases h.bucket hg with K|⟨K,l⟩|⟨K,l⟩|⟨K,l⟩;rcases h.uCases with N|⟨N,x,o,G0,H0⟩;obtain I|I:=step53 k 64;obtain n|n:=ubS (ubj a) (by decide) 0;obtain W|W:=step53 i 0;linarith only[E,B0,P,R,f,U,her,C,A,F,B,K,I,W];linarith only[E,D,U,ie,her,hw,C,A,F,K,N,W];obtain W|W:=step53 i 0;linarith only[j,E,B0,P,s,hg,ef,C,A,F,B,N,I,n,W];linarith only[E,D,S,s,U,hw,C,A,F,B,Q,N,n,W];linarith only[E,D,O,U,her,C,A,F,J,K,N,I];linarith only[hg,hw,B,Q,o];linarith only[d,hw,B,Q,K];linarith only[d,hw,B,Q,K];linarith only[d,hw,B,Q,K];linarith only[hg,C,B,Q,V,t];rcases h.bucket hg with J|⟨J,V⟩|⟨J,V⟩|⟨J,V⟩;rcases h.vCases with K|⟨K,l,I0,A0,J0,K0⟩;rcases h.fix with N|⟨N,x,o⟩;obtain I|I:=h.byR74 64;linarith only[D,Q,I];linarith only[E,D,O,P,R,ut,U,C,A,F,J,K,N,I];obtain I|I:=h.byR74 64;linarith only[D,Q,I];linarith only[E,D,O,P,R,g,U,ef,A,F,J,K,I];obtain N|N:=h.byR74 64;linarith only[D,Q,N];obtain I|I:=step53 k 66;linarith only[E,O,f,U,ie,C,A,F,J,l,A0,N,I];linarith only[E,D,O,S,g,U,C,A,F,J,N,I];linarith only[E,D,O,S,d,P,R,f,C,A,F,B,J,V];linarith only[E,D,O,S,d,P,R,f,C,A,F,B,J,V];linarith only[E,D,O,S,d,P,R,f,C,A,F,B,J,V];linarith only[m,E,D,O,S,P,g,U,ef,gr,hw,C,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨W,un,l,ut,m,U,uk,ur,ue,yn,ya,ay,J,rb⟩,Q,_,_,_,A0,E,R,B,_,_,O,_,S,_,_,B0,f,_,o,s⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step hg
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨C,D⟩|⟨C,D,I,V⟩|⟨C,D,I,V⟩|⟨C,D,I⟩
   ·rcases nu with A|A;linarith only[Q,B,E,O,f,S,R,U,hg,hs,lmu,xmu,C,D,A];linarith only[Q,B,E,O,S,R,m,hg,hs,hX,lmu,C,D,A]
   ·rcases nu with A|A;linarith only[Q,B,E,O,f,S,R,U,hg,hs,xmu,C,D,V,A];linarith only[Q,B,E,O,S,R,m,hg,hs,xmu,C,D,V,A]
   ·rcases nu with A|A;linarith only[Q,B,E,O,f,S,R,U,hg,hs,lmu,xmu,C,V,A];linarith only[Q,B,E,s,B0,U,hg,ie,hs,lmu,xmu,C,V,A]
   ·rcases nu with A|A
    ·linarith only[Q,B,E,f,s,W,l,J,ie,hs,lmu,xmu,I,A]
    ·rcases h.vCases with d|⟨d,n,E0,t,F0,G0⟩
     ·rcases uca nuq with P|⟨P,x⟩;linarith only[B,E,s,l,J,ie,hs,F,C,D,I,A,P];obtain K|K:=step53 k 0;rcases h.uCases with N|⟨N,H0,I0,J0,K0⟩;obtain g|g:=step53 i 0;linarith only[A0,S,R,W,J,hk,F,C,D,I,K,N,g];obtain j|j:=step53 k (-1);linarith only[B,A0,o,W,ie,hk,j];linarith only[B,W,J,ie,hk,F,D,I,P,N,g,j];linarith only[B,W,uk,J,hk,F,C,D,I,d,K,N];linarith only[B,E,ue,J,hk,F,C,D,I,d,K]
     ·have vr:=hv d
      rcases uca nuq with P|⟨P,x⟩;linarith only[B,E,O,S,R,U,J,hs,F,C,D,I,A,n,P];obtain K|K:=h.byR74 0;linarith only[B,vr,K];obtain N|N:=step53 k 2;linarith only[Q,E,U,ie,hk,F,D,I,n,t,P,K,N];linarith only[B,E,O,m,J,hk,F,C,D,I,K,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[B,E,O,f,o,S,R,l,J,hs,hL,hX,F,y,A];linarith only[B,E,O,o,B0,U,J,hs,rv,lmu,xmu,F,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,ut,uv,R,uk,ur,ue,yn,x,ay,m,rb⟩,H0,_,j,_,n,F,O,C,g,C1,S,_,I,_,_,_,t,_,D1,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,P⟩|⟨B,P⟩|⟨B,P⟩
  ·specialize one B
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,Q,l,D0⟩|⟨E,Q,l⟩|⟨E,Q,l⟩|⟨E,Q⟩|⟨E,Q,l,D0⟩|⟨E,Q,l⟩|⟨E,Q,l,_⟩|⟨E,Q⟩
   ·linarith only[H0,C,S,t,D1,R,hg,hw,high.eq,E,Q,l,D0]
   ·linarith only[H0,j,C,S,I,O,R,hg,la,hw,high.eq,E,Q,l]
   ·rcases h.vCases with A|⟨A,J,K,E0,O0,Y0⟩;obtain D|D:=step53 r 127;linarith only[n,S,t,I,O,hg,high.eq,E,D];rcases h.uCases with U|⟨U,Z0,R0,A1,B1⟩;obtain d|d:=h.byR74 63;linarith only[C,D,d];linarith only[H0,g,n,S,t,I,O,R,hw,high.eq,E,Q,l,d];linarith only[n,S,I,O,hg,hw,high.eq,E,R0];linarith only[hg,hw,high.eq,E,J,E0]
   ·obtain A|A:=step53 r 116;linarith only[H0,j,g,C,S,I,O,R,hg,la,high.eq,E,Q,A];linarith only[j,g,C,F,S,I,O,R,m,high.eq,B,E,Q,A]
   ·obtain A|A:=h.byR74 51;rcases h.vCases with D|⟨D,o,F0,B0,C0,G0⟩;obtain U|U:=h.byR74 50;linarith only[C,n,S,t,I,hg,la,high.eq,E,U];rcases h.uCases with d|⟨d,S0,M0,T0,U0⟩;linarith only[C,I,O,m,la,high.eq,B,E,Q,l,D0,D,U,d];linarith only[H0,C,F,S,I,O,R,hg,high.eq,E,Q,l,D0,d];linarith only[C,hg,high.eq,E,A,o,B0];linarith only[C,F,S,I,O,uv,m,B,E,Q,l,D0,A]
   ·linarith only[H0,j,C,F,S,I,O,un,R,hg,high.eq,E,Q,l]
   ·linarith only[g,C,F,S,uv,m,high.w2,high.w5,B,E,Q,l]
   ·rcases se B E with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨A,J⟩|⟨A,J,K,E0⟩|⟨A,J,K,E0⟩|⟨A,J,K,E0,O0⟩|⟨A,J,K,E0,O0⟩;rcases h.vCases with D|⟨D,o,F0,B0,C0,G0⟩;linarith only[j,g,C,F,t,R,m,lm,high.eq,B,E,Q,D];clear * - A C0;omega;rcases h.vCases with D|⟨D,o,F0,B0,C0,G0⟩;linarith only[j,g,S,t,R,m,high.eq,high.w2,B,E,Q,K,D];linarith only[j,g,C,F,uv,m,high.eq,high.w2,B,E,Q,D,o];rcases h.vCases with D|⟨D,o,F0,B0,C0,G0⟩;linarith only[j,g,C,F,t,R,m,lm,high.eq,B,E,Q,D];linarith only[C,F,high.w2,K,D,o];linarith only[j,g,C,ut,m,ie,lm,high.eq,high.w2,B,E,Q,A,K];linarith only[j,g,C,ut,m,ie,lm,high.eq,high.w2,B,E,Q,A,K]
    ·linarith only[j,g,C,F,S,R,m,lm,high.w2,high.w5,B,Q,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 B with A|⟨A,J⟩|A;linarith only[j,g,C,F,S,I,O,R,la,high.eq,B,P,y,A];linarith only[g,C,F,S,I,O,R,la,high.eq,B,P,y,A,J];rcases h.vCases with D|⟨D,o,F0,B0,C0,G0⟩;linarith only[j,g,C,F,t,R,lm,high.w5,B,P,y,A,D];linarith only[j,g,C,F,R,high.eq,high.w2,high.w5,B,P,y,A,o]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 B with A|⟨A,J,K⟩|A;linarith only[j,g,C,F,S,I,O,R,la,high.eq,B,P,y,A];rcases h.vCases with D|⟨D,o,F0,B0,C0,G0⟩;obtain U|U:=h.byR74 127;linarith only[C,S,t,R,lm,high.w5,B,P,y,A,J,K,U];rcases h.uCases with d|⟨d,S0,M0,T0,U0⟩;rcases h.ueM high with ⟨f,K0⟩|f|⟨f,K0,P0,V0⟩|⟨f,K0,P0,V0⟩;obtain V|V:=h.byT74 0;linarith only[d,f,V];obtain N|N:=ubS (ubj a) (by decide) 0;obtain W|W:=step53 r 256;linarith only[F,I,O,R,lm,high.eq,B,P,y,J,K,D,U,W];linarith only[F,ay,high.eq,B,P,y,A,J,K,D,U,d,N,W];obtain W|W:=step53 i 0;obtain A0|A0:=step53 k 256;linarith only[n,I,O,x,lm,B,P,y,A,J,K,d,N,W,A0];linarith only[C,F,I,O,x,m,high.eq,y,A,J,K,D,d,N,A0];obtain A0|A0:=step53 k 255;linarith only[C,n,I,O,x,ie,lm,high.eq,A,N,A0];linarith only[C,S,x,high.eq,B,P,y,A,J,K,d,N,W,A0];rcases h.ubv high with ⟨V,s⟩|⟨V,s,L0,N0⟩|⟨V,s,L0,N0⟩|⟨V,s,L0,N0,W0⟩|⟨V,s,L0,N0,W0⟩;obtain N|N:=h.byT74 0;linarith only[n,R,f,V,N];obtain W|W:=step53 r 256;linarith only[F,R,lm,high.eq,B,P,y,A,J,K,D,U,W];linarith only[F,high.eq,B,P,y,A,J,K,D,U,d,f,W];obtain N|N:=step53 r 256;linarith only[F,R,high.eq,B,P,y,A,J,K,D,U,s,N];linarith only[C,F,high.eq,B,P,y,A,J,K,D,d,L0,N];obtain N|N:=step53 k 256;linarith only[n,I,O,high.eq,B,A,U,f,s,N];linarith only[C,F,high.eq,B,P,y,J,K,D,U,d,f,N];linarith only[C,n,I,O,ie,lm,B,A,f,s];linarith only[n,ie,lm,high.eq,f,s];linarith only[S,I,O,ut,high.eq,B,P,y,A,J,K,D,f,K0,P0];obtain V|V:=ubS (ubj a) (by decide) 0;linarith only[ay,K0,V];obtain N|N:=step53 i 0;obtain W|W:=step53 k 256;linarith only[C1,n,I,O,x,lm,B,A,V,N,W];linarith only[C,F,ut,x,high.eq,B,P,y,A,J,K,D,f,V,W];obtain W|W:=step53 k 255;linarith only[C,n,I,O,x,ie,lm,high.eq,A,V,W];linarith only[C,S,ut,x,high.eq,B,P,y,A,J,K,f,V,N,W];obtain f|f:=step53 k 255;linarith only[C,n,I,O,ie,lm,high.w5,A,M0,f];obtain V|V:=step53 r 257;linarith only[high.eq,B,A,M0,f,V];obtain N|N:=h.byR74 128;linarith only[C,V,N];linarith only[C,F,I,O,uv,B,P,y,A,J,K,D,N];obtain U|U:=h.byR74 128;linarith only[C,S,high.eq,high.w2,B,D,o,U];linarith only[C,F,R,ie,high.eq,B,P,y,A,J,K,o,U];linarith only[j,g,C,F,I,O,uv,high.w2,high.w5,B,P,y,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[j,g,C,F,S,I,O,R,m,la,high.eq,high.w2,P,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
section ProofsEarlyPsi72
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uB7z:MixRules62 .psi 16 ⟨4158180365,3708783597,-3483441227,910822056,1967393006,-1552339566,-753687323,0,205291602,721773751,52364543,415283167,-993347641,10,119172177,0,57406570⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,g,um,U,uv,m,s,j,ue,yn,ya,ay,cm,rb⟩,E,F,I,J,S,V,x,_,_,K,n,W,_,f,Q,d,A0,o,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨B,A,D0,t⟩|⟨B,A⟩|⟨B,A⟩|⟨B,A⟩|⟨B,A⟩;linarith only[E,K,V,J,F,f,W,s,j,ezr,erz,kwz,A,t];rcases h.zero67 with C|C|C|⟨C,l⟩|C|C|C;rcases h.fix with D|⟨D,N,P⟩;clear * - C D;omega;linarith only[E,I,K,V,S,Q,A0,J,F,f,j,erz,B,A,P];linarith only[E,I,V,n,J,F,d,W,o,g,ez,ezr,B,A,C];rcases h.uCases with D|⟨D,N,P,O,E0⟩;linarith only[E,I,K,V,J,F,d,W,ezr,erz,hz.hw,B,A,C,D];linarith only[E,I,K,V,S,J,F,f,ezr,erz,B,A,D,N];linarith only[E,I,K,Q,J,F,d,W,j,ezr,erz,hz.hw,B,A,l];rcases h.ucJ with ⟨D,N⟩|⟨D,N⟩|⟨D,N,P,O⟩|⟨D,N,P,O⟩|⟨D,N,P,O⟩|⟨D,N,P,O⟩|⟨D,N,P,O⟩;linarith only[E,I,K,J,F,f,g,ezr,erz,az,hz.hw,B,A,C,N];linarith only[E,I,K,V,J,F,d,W,g,uv,ezr,B,A,C,N];linarith only[E,I,K,V,S,Q,J,F,U,erz,B,A,C,D,O];linarith only[E,I,K,V,S,Q,J,F,U,erz,B,A,C,D,O];linarith only[E,I,K,S,Q,A0,J,F,U,erz,B,A,D,P,O];linarith only[E,I,K,V,S,Q,J,F,U,erz,B,A,C,D,O];linarith only[E,I,K,V,S,Q,J,F,U,erz,B,A,C,D,O];linarith only[E,I,K,S,Q,J,F,d,W,j,ezr,erz,B,A,C];linarith only[E,I,K,Q,J,F,d,W,j,ezr,erz,hz.hw,B,A,C];rcases h.noGPay with C|⟨C,l⟩|C;rcases h.ucJ with ⟨D,N⟩|⟨D,N⟩|⟨D,N,P,O⟩|⟨D,N,P,O⟩|⟨D,N,P,O⟩|⟨D,N,P,O⟩|⟨D,N,P,O⟩;linarith only[E,I,K,Q,J,F,f,m,ezr,erz,hz.hw,B,A,C,N];linarith only[E,I,K,S,x,F,d,f,U,ez,B,A,C,D,N];linarith only[E,I,K,S,Q,J,F,d,U,erz,B,A,C,D,O];linarith only[E,I,K,Q,J,F,d,W,U,ezr,erz,B,A,C,O];linarith only[E,I,K,S,Q,J,F,U,erz,B,A,C,D,P,O];linarith only[E,I,n,J,F,d,W,g,ez,ezr,erz,B,A,C,O];linarith only[E,I,K,n,J,F,d,W,g,ezr,erz,B,A,C,O];linarith only[E,I,K,S,Q,J,F,f,o,m,ezr,erz,B,A,l];linarith only[E,I,K,J,F,W,U,m,ez,ezr,erz,hz.hw,B,A,C];linarith only[E,I,K,S,J,F,o,U,rb,ez,ezr,erz,az,B,A];linarith only[E,I,V,J,x,F,f,U,s,ez,kz,kwz,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨s,n,t,O,P,V,o,x,ue,yn,ya,ay,D,rb⟩,_,E,I,d,j,F,Q,J,_,_,K,f,U,N,_,_,l,m,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,C⟩|⟨A,C⟩|⟨A,C,S⟩|⟨A,C,S⟩|⟨A,C⟩;rcases hf with B|B;linarith only[I,J,F,K,d,Q,E,N,f,n,o,D,hg,C,B];linarith only[I,J,F,j,l,U,Q,E,N,f,V,D,hg,A,C,B];rcases h.far1 hg more A with B|B;rcases hf with W|W;linarith only[I,J,F,K,U,Q,E,N,O,P,D,hg,A,C,W];linarith only[I,J,F,j,l,U,Q,E,N,f,V,D,hg,A,C,W];linarith only[I,J,F,K,U,Q,E,N,O,P,D,gr,A,C,B];rcases id hp with B|⟨B,g⟩|B;clear * - A B;omega;linarith only[F,K,U,Q,E,N,O,P,D,ie,gr,her,A,S,g];linarith only[I,J,F,K,d,E,N,O,P,D,gr,her,hw,S,B];linarith only[I,J,F,K,d,E,m,O,P,V,D,gr,her,hw,A,S];linarith only[I,J,F,K,d,E,m,O,P,V,D,gr,her,hw,A,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,U,um,g,W,V,s,ur,j,yn,ya,ay,l,rb⟩,O,C,_,B0,f,D,E,K,_,x,_,I,N,F,_,_,d,_,C0,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain P|P:=h.step hg
  ·specialize eqn2 P
   simp only[ubq,psiSpec] at eqn2
   specialize eqn P
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨Q,J⟩|⟨Q,J,m,S⟩|⟨Q,J,m,S⟩|⟨Q,J,m⟩;obtain B|B:=nu2;rcases nu with A|A;linarith only[O,K,D,f,d,N,E,C,F,I,V,hg,hs,lmu2,Q,J,B,A];linarith only[O,K,D,N,E,C,F,I,U,W,hg,hs,hL,Q,J,A];rcases nu with A|A;linarith only[O,K,D,f,d,N,E,C,F,I,V,hg,hs,lmu2,Q,J,B,A];linarith only[O,K,D,N,E,C,F,I,U,W,hg,hs,hL,Q,J,A];rcases nu with B|B;linarith only[O,K,D,f,d,N,E,C,F,I,V,hg,hs,Q,J,S,B];linarith only[O,K,D,N,E,C,F,I,U,W,hg,hs,Q,J,S,B];obtain B|B:=nu2;linarith only[O,D,d,C0,B0,E,C,F,I,re,V,hs,rv,lmu2,P,S,B];rcases eqn2 with ⟨A,n⟩|⟨A,n,o,t⟩|⟨A,n,o,t⟩|⟨A,n,o⟩;linarith only[O,K,D,N,E,C,F,I,U,W,hg,hs,J,S,B,A];linarith only[O,K,D,N,E,C,F,I,U,W,hg,hs,J,S,B,A];linarith only[O,K,D,N,E,C,F,I,U,W,hg,hs,J,S,B,A];linarith only[O,x,D,E,C,F,I,g,s,j,hs,rv,P,S,A];linarith only[O,x,D,E,C,F,I,g,s,j,hs,rv,P,Q,m]
  ·have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain B|B:=nu2;rcases nu with A|A;linarith only[K,D,f,d,N,E,C,F,I,V,l,hs,hL,lmu,P,y,A];linarith only[K,D,N,E,C,F,I,U,V,j,l,hs,rv,lmu2,P,y,B,A];rcases nu with A|A;linarith only[K,D,f,d,N,E,C,F,g,V,l,hs,lmu2,lmu,P,y,B,A];linarith only[K,D,N,E,C,F,I,g,j,l,hs,rv,lmu,P,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,W,uv,t,uk,ur,ue,yn,ya,ay,cm,rb⟩,J,E,K,U,o,I,j,Q,_,E0,H0,m,f,V,_,_,s,L0,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,x⟩|⟨C,x⟩|⟨C,x⟩
  ·have extra:=mainY C
   simp only[Main,ubq,psiSpec] at extra
   specialize one C
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,O,g,M0⟩|⟨D,O,g⟩|⟨D,O,g⟩|⟨D,O⟩|⟨D,O,g,M0⟩|⟨D,O,g⟩|⟨D,O,g,_⟩|⟨D,O⟩
   ·linarith only[o,H0,s,f,j,hg,hw,high.eq,D]
   ·linarith only[o,H0,s,f,j,hg,hw,high.eq,D]
   ·linarith only[J,o,f,j,E,V,m,W,t,hg,la,hw,high.eq,D,O,g]
   ·obtain B|B:=step53 r 14;linarith only[J,K,o,s,f,j,E,V,m,t,hg,la,high.eq,D,O,B];rcases h.uCases with A|⟨A,F,S,N,B0⟩;rcases h.vCases with P|⟨P,I0,N0,R0,S0,W0⟩;linarith only[J,K,Q,I,f,j,E,V,m,C,D,O,B,A,P];linarith only[J,K,Q,I,f,j,E,V,m,hg,high.eq,D,O,A,P,I0];linarith only[J,K,Q,I,o,f,j,E,V,um,hg,high.eq,D,O,F,S]
   ·linarith only[J,I,o,f,j,E,V,m,W,t,hg,la,high.eq,D,O,M0]
   ·obtain B|B:=h.byR74 5;obtain A|A:=step53 i 0;linarith only[Q,o,s,f,hg,la,high.eq,D,B,A];obtain P|P:=step53 r 10;linarith only[o,H0,s,f,j,hg,high.eq,D,P];rcases h.uCases with l|⟨l,J0,K0,O0,X0⟩;obtain n|n:=step53 k 9;linarith only[o,H0,f,j,D,P,n];linarith only[J,K,Q,H0,U,E,V,m,C,D,g,A,P,l,n];linarith only[Q,o,H0,f,j,hg,high.eq,D,B,K0];rcases h.vCases with A|⟨A,F,S,N,B0,T0⟩;rcases h.uCases with P|⟨P,I0,N0,R0,S0⟩;rcases h.ueM high with ⟨l,J0⟩|l|⟨l,J0,K0,O0⟩|⟨l,J0,K0,O0⟩;linarith only[J,K,E0,I,f,j,E,V,C,D,g,B,A,P,l];linarith only[J,K,E0,I,U,E,V,m,high.eq,C,D,g,B,A,P,l];obtain n|n:=ubS (ubj a) (by decide) 0;linarith only[ay,J0,n];obtain F0|F0:=step53 r 12;linarith only[o,f,j,hg,ie,high.eq,D,B,J0,F0];linarith only[J,K,Q,I,f,j,E,V,m,C,D,g,A,P,F0];linarith only[J,K,I,f,j,E,V,m,high.eq,C,D,g,B,A,P,K0];linarith only[J,K,Q,I,o,f,j,E,V,um,hg,high.eq,D,g,I0,N0];linarith only[J,K,I,U,E,V,m,ie,high.eq,C,D,g,B,A,F,T0]
   ·rcases h.vCases with B|⟨B,d,D0,A0,G0,C0⟩;rcases h.ubv high with ⟨A,F⟩|⟨A,F,S,N⟩|⟨A,F,S,N⟩|⟨A,F,S,N,B0⟩|⟨A,F,S,N,B0⟩;rcases h.cash67 with P|⟨P,I0⟩;clear * - A P;omega;linarith only[J,E0,I,U,E,t,lm,high.eq,high.w2,C,D,O,g,B,A,I0];obtain P|P:=h.byR74 4;linarith only[Q,o,H0,s,hg,lm,P];obtain l|l:=step53 r 10;linarith only[s,hg,high.eq,F,P,l];obtain n|n:=step53 k 13;linarith only[J,U,E,V,W,high.eq,C,D,O,g,B,A,F,S,l,n];obtain F0|F0:=step53 p 34;linarith only[J,Q,U,E,W,high.eq,C,D,O,g,B,A,S,N,n,F0];linarith only[J,Q,I,U,E,W,C,D,O,g,B,A,l,n,F0];obtain P|P:=step53 k 13;linarith only[Q,lm,high.eq,C,D,B,F,P];obtain l|l:=step53 p 34;obtain n|n:=step53 a 0;linarith only[Q,high.eq,C,D,B,S,N,P,l,n];linarith only[J,Q,I,U,E,W,high.eq,C,D,O,g,B,A,N,P,n];linarith only[J,Q,I,s,U,E,W,hg,high.eq,D,O,g,B,A,P,l];linarith only[J,E0,U,E,W,ie,lm,high.eq,C,D,O,g,B,A,F,N];linarith only[J,E0,U,E,W,ie,lm,high.eq,C,D,O,g,B,A,F,N];rcases h.ubv high with ⟨A,F⟩|⟨A,F,S,N⟩|⟨A,F,S,N⟩|⟨A,F,S,N,B0⟩|⟨A,F,S,N,B0⟩;clear * - G0 A;omega;linarith only[J,Q,I,U,E,m,high.eq,high.w2,C,D,O,g,B,d,C0,N];linarith only[Q,I,high.w2,B,d,S];linarith only[ie,high.w2,B,d,F];linarith only[ie,high.w2,B,d,F]
   ·rcases se C D with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with B|⟨B,d,D0,A0,G0,C0⟩;rcases h.ubv high with ⟨A,F⟩|⟨A,F,S,N⟩|⟨A,F,S,N⟩|⟨A,F,S,N,B0⟩|⟨A,F,S,N,B0⟩;linarith only[J,K,U,E,V,L0,t,ie,lm,high.eq,high.w2,C,D,y7,B,F];linarith only[J,K,s,U,E,W,lm,high.eq,high.w2,C,D,y7,B,A,S,N];linarith only[J,K,Q,I,s,U,E,W,lm,high.eq,C,D,y7,B,A,N];linarith only[J,K,E0,U,E,W,ie,lm,high.eq,C,D,y7,B,A,F,N];linarith only[J,K,E0,U,E,W,ie,lm,high.eq,C,D,y7,B,A,F,N];rcases h.ubv high with ⟨A,F⟩|⟨A,F,S,N⟩|⟨A,F,S,N⟩|⟨A,F,S,N,B0⟩|⟨A,F,S,N,B0⟩;clear * - G0 A;omega;linarith only[J,K,Q,I,U,E,m,high.eq,high.w2,C,D,y7,B,d,C0,N];linarith only[Q,I,high.w2,B,d,S];linarith only[ie,high.w2,B,d,F];linarith only[ie,high.w2,B,d,F]
    ·rcases h.ubv high with ⟨B,d⟩|⟨B,d,D0,A0⟩|⟨B,d,D0,A0⟩|⟨B,d,D0,A0,G0⟩|⟨B,d,D0,A0,G0⟩;linarith only[J,K,Q,U,E,L0,uv,t,ie,lm,high.eq,high.w2,C,O,ge8,d];linarith only[J,K,I,U,E,W,t,lm,high.eq,high.w2,C,O,ge8,B,D0,A0];linarith only[J,K,Q,I,U,E,m,W,uv,high.eq,high.w2,high.w5,C,O,ge8,A0];linarith only[J,K,E0,I,U,E,W,ie,lm,high.eq,C,O,ge8,B,d,A0];linarith only[J,K,E0,I,U,E,W,ie,lm,high.eq,C,O,ge8,B,d,A0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases h.vCases with B|⟨B,d,D0,A0,G0,C0⟩;rcases hb2 C with A|⟨A,F⟩|A;linarith only[K,I,o,s,f,j,E,V,W,t,la,high.eq,C,x,y,A];linarith only[I,o,s,f,j,E,V,W,t,la,high.eq,C,x,y,A,F];linarith only[K,Q,I,s,U,E,V,W,t,lm,high.eq,C,x,y,B,A];linarith only[K,Q,I,f,j,E,V,m,high.eq,high.w2,C,x,y,B,d,C0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases h.vCases with B|⟨B,d,D0,A0,G0,C0⟩;rcases hb3 C with A|⟨A,F,S⟩|A;linarith only[K,I,o,s,f,j,E,V,W,t,la,high.eq,C,x,y,A];linarith only[I,s,f,E,V,W,t,lm,la,high.eq,high.w2,C,x,y,B,F];linarith only[K,I,s,U,E,V,L0,W,t,lm,high.eq,C,x,y,B,A];rcases hb3 C with A|⟨A,F,S⟩|A;linarith only[K,Q,I,f,j,E,V,m,high.eq,C,x,y,B,d,C0,A];linarith only[Q,I,U,E,V,m,high.eq,high.w2,C,x,y,B,d,C0,A,F];linarith only[K,Q,I,U,E,m,L0,high.eq,high.w2,C,x,y,B,d,C0,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[K,Q,I,f,E,V,m,W,t,cm,lm,la,high.eq,high.w2,x,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsEarlyPsi72
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBSf:Rules53 .p 16 ⟨17138279413758080,17138279413758080,-34966907842649888,8836134430600312,9516582896591376,-18352717327191688,-6563618171424280,0,1917646124325648,19567155240625296,0,0,-4374920401854298,0,222610341632581,488367496711020,336562757531819⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨R,J,W,d,S,f,V,g,j,l,m,n,o,s⟩,E,_,I,_,K,F,P,_,N,_,_,_,Q,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,B,C,O⟩|⟨A,B,C,O,U⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩;linarith only[F,A,R,erz,ezr,E,J,B,C,O];linarith only[F,A,R,erz,ezr,E,J,B,C,U];linarith only[K,erz,ezr,E,F,J,I,N,B,A];linarith only[K,erz,ezr,E,F,J,I,N,C,A];linarith only[F,K,erz,E,ezr,J,I,N,B,A];obtain D|D:=h.byR74 1;linarith only[K,ez,kwz,D,A];linarith only[P,kz,D,ez,E,Q,F,I,B,C,S,A];linarith only[P,kz,kwz,ez,E,Q,F,V,I,N,C,A];obtain D|D:=h.byR74 3;linarith only[D,K,kwz,ez,A];linarith only[P,kz,D,ez,E,Q,F,I,N,B,S,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨s,R,t,x,S,P,uk,ur,ue,yn,ya,ay,U,rb⟩,V,_,J,_,_,F,N,d,D,n,O,_,I,_,_,_,o,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨E,B⟩|⟨E,B,K⟩|⟨E,B,K⟩|⟨E,B⟩;linarith only[d,I,E,ie,her,gr,F,N,S,J,D,B,U];rcases hf with A|A;linarith only[N,B,ie,F,O,V,I,A,S,J,D,K,hg];linarith only[N,B,ie,O,V,I,P,A,R,J,D,K,hg];rcases hf with A|A;linarith only[N,A,ie,F,V,I,hg,O,S,B,D,K,E];obtain C|C:=step53 r 17;rcases h.vCases with W|⟨W,f,j,g,l,m⟩;linarith only[A,her,o,F,N,I,E,U,n,P,B,D,K,W];linarith only[g,A,f,E,hg,C];linarith only[U,ie,F,C,N,I,P,d,A,R,B,D,K,E];rcases hf with A|A;linarith only[N,A,ie,F,V,I,hg,O,S,J,D,B,ef];rcases h.bucket hg with C|⟨C,Q⟩|⟨C,Q⟩|⟨C,Q⟩;linarith only[E,d,ie,U,F,hw,her,C,S,J,D,B];linarith only[ef,O,Q,A,hw,I,ie,C,F,R,J,D,B,P];linarith only[C,Q,O,hw,ef,I,ie,A,F,R,J,D,B,P];linarith only[A,hw,O,F,Q,ef,I,P,ie,R,J,D,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨V,O,W,d,P,Q,f,U,g,j,l,m,S,n⟩,K,_,_,_,_,N,D,_,_,_,F,_,E,_,_,_,_,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step hg
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,C⟩|⟨B,C,R,J⟩|⟨B,C,R,J⟩|⟨B,C,R⟩;rcases nu with A|A;linarith only[hk,F,D,A,K,E,ie,Q,O,B,hX,C,lmu,hg];linarith only[D,hk,F,N,A,K,E,ie,P,B,hX,C,lmu,hg];rcases nu with A|A;linarith only[hk,F,D,J,K,E,ie,Q,O,hg,B,A,xmu,C];linarith only[D,hk,F,N,J,K,E,ie,P,hg,B,A,xmu,C];rcases nu with A|A;linarith only[hk,F,D,B,K,E,ie,Q,O,hg,A,xmu,lmu,J];linarith only[D,hk,F,N,B,K,E,ie,P,hg,A,xmu,lmu,J];linarith only[U,hk,E,rv,ie,I,N,D,C,S,B,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[hk,F,D,A,Q,E,ie,S,O,y,hX,xmu,lmu,I];linarith only[D,hk,N,A,ie,E,S,P,y,rv,xmu,lmu,U,I]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,s,uv,l,uk,ur,ue,yn,ya,ay,N,rb⟩,x,_,W,_,Q,S,V,j,O,n,f,_,U,_,_,_,t,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,I0⟩|⟨I,I0⟩|⟨I,I0⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,C,P,C0⟩|⟨A,C,P⟩|⟨A,C,P⟩|⟨A,C⟩|⟨A,C,P,C0⟩|⟨A,C,P⟩|⟨A,C,P,_⟩|⟨A,C⟩
   ·linarith only[hw,high.eq,f,t,U,Q,V,A,hg]
   ·linarith only[Q,high.eq,f,hw,t,A,U,V,hg]
   ·rcases h.vCases with B|⟨B,D0,L0,P0,V0,W0⟩;obtain F|F:=step53 r 15;linarith only[V,high.eq,U,t,Q,hg,F,f,A];linarith only[U,V,l,N,F,I,ie,f,hw,C,O,P,high.eq,A];linarith only[P0,high.eq,D0,hg,hw,A]
   ·obtain B|B:=h.byR74 7;rcases h.vCases with F|⟨F,R,m,o,B0,M0⟩;obtain E|E:=h.byR74 6;linarith only[E,high.eq,V,Q,t,f,hg,A,U,j];obtain D|D:=step53 k 8;rcases h.uCases with J|⟨J,Q0,E0,R0,S0⟩;linarith only[D,Q,E,V,I,U,N,ie,J,W,O,C,A];linarith only[Q,high.eq,hg,E0,B,j,A,V,f,U];obtain J|J:=step53 r 14;linarith only[high.eq,D,t,J,hg,A];rcases h.uCases with K|⟨K,F0,G0,N0,X0⟩;linarith only[S,B,K,J,I,U,F,V,N,W,O,C,A];linarith only[B,A,D,G0,hg,high.eq,j];linarith only[B,high.eq,R,j,A,hg,o];linarith only[ie,I,j,S,V,U,B,N,uv,W,O,C,A]
   ·obtain B|B:=h.byR74 6;rcases h.vCases with F|⟨F,R,m,o,B0,M0⟩;obtain E|E:=h.byR74 5;linarith only[high.eq,E,Q,t,V,j,f,hg,U,A];obtain D|D:=step53 r 12;linarith only[E,high.eq,Q,t,hg,D,U,V,ie,A];rcases h.uCases with J|⟨J,Q0,E0,R0,S0⟩;obtain K|K:=step53 k 9;obtain d|d:=step53 i 0;linarith only[d,Q,V,K,D,U,A];rcases h.ueM high with ⟨g,T0⟩|g|⟨g,T0,Y0,B1⟩|⟨g,T0,Y0,B1⟩;obtain H0|H0:=h.byT74 0;linarith only[H0,J,g];obtain U0|U0:=step53 k 8;linarith only[V,f,D,Q,U0,U,A];linarith only[d,D,I,f,ie,J,N,C,P,C0,U0,A];linarith only[f,d,J,N,D,I,ie,high.eq,C,P,C0,g,A];linarith only[U,j,Q,T0,hg,A,high.eq,f,B,V];linarith only[B,j,A,V,Y0,U,high.eq,hg,Q];linarith only[B,la,l,D,U,x,F,K,S,high.eq,C,P,C0,A];linarith only[j,V,A,E0,U,Q,hg,B,high.eq,f];linarith only[high.eq,B,R,j,o,hg,A];rcases h.vCases with F|⟨F,R,m,o,B0,M0⟩;rcases h.uCases with E|⟨E,Z0,C1,D1,E1⟩;linarith only[N,n,B,I,S,F,U,E,C,P,C0,V,A];linarith only[V,B,high.eq,C1,x,U,hg,ie,um,C,P,C0,F,A];linarith only[l,ie,high.eq,N,S,I,A,F,C,P,C0,R,B]
   ·obtain B|B:=step53 r 12;rcases h.vCases with F|⟨F,R,m,o,B0,M0⟩;obtain E|E:=step53 r 10;linarith only[E,f,t,high.eq,V,U,hg,Q,A];obtain D|D:=h.byR74 5;rcases h.uCases with J|⟨J,Q0,E0,R0,S0⟩;obtain K|K:=step53 k 9;linarith only[f,E,Q,U,V,K,A];obtain d|d:=step53 i 0;linarith only[D,high.eq,la,j,U,Q,t,d,hg,A];linarith only[high.eq,ie,E,l,I,f,K,d,N,W,C,P,A];linarith only[j,high.eq,f,V,U,Q,E0,hg,D,A];rcases h.uCases with J|⟨J,Q0,E0,R0,S0⟩;rcases h.ueM high with ⟨K,F0⟩|K|⟨K,F0,G0,N0⟩|⟨K,F0,G0,N0⟩;obtain d|d:=h.byT74 0;linarith only[d,J,K];obtain g|g:=step53 k 10;linarith only[U,D,ie,Q,g,V,B,A];linarith only[F,N,n,D,I,J,g,S,W,C,P,A];linarith only[D,high.eq,J,n,S,I,F,N,W,C,P,K,A];linarith only[Q,high.eq,V,F0,D,B,U,ie,hg,A];linarith only[V,high.eq,A,D,U,G0,Q,hg,B];linarith only[B,high.eq,V,E0,Q,U,D,hg,ie,A];linarith only[B,R,high.eq,hg,o,A];rcases h.vCases with F|⟨F,R,m,o,B0,M0⟩;linarith only[ie,B,S,I,U,l,F,N,high.eq,W,C,P,V,A];linarith only[ie,B,S,uv,I,F,N,high.eq,W,C,P,R,A]
   ·rcases h.vCases with B|⟨B,D0,L0,P0,V0,W0⟩;rcases h.ubv high with ⟨F,R⟩|⟨F,R,m,o⟩|⟨F,R,m,o⟩|⟨F,R,m,o,B0⟩|⟨F,R,m,o,B0⟩;rcases h.cash67 with E|⟨E,Z0⟩;clear * - F E;omega;obtain D|D:=h.byT74 0;obtain J|J:=step53 k 13;obtain K|K:=step53 e 0;linarith only[Q,J,ie,high.eq,I,K,lm,A];linarith only[high.eq,F,N,lm,l,I,uv,D,K,C,O,P,J,A];linarith only[high.eq,l,n,x,A,F,S,D,J,C,O,P,N,B];obtain J|J:=h.byR74 5;obtain K|K:=step53 r 10;linarith only[ie,K,hg,Q,lm,t,f];linarith only[high.eq,N,K,lm,I,B,S,l,J,C,O,P,A];rcases h.uCases with K|⟨K,F0,G0,N0,X0⟩;obtain d|d:=step53 k 13;linarith only[d,high.w5,K,high.eq,I,ie,J,N,C,O,P,lm,A];linarith only[N,J,S,I,K,B,n,C,O,P,d,A];obtain d|d:=step53 T 18;obtain g|g:=step53 k 13;linarith only[J,high.eq,ie,g,lm,I,uv,K,C,O,P,N,A];linarith only[high.eq,l,n,g,x,uv,A,S,C,O,P,K,N];obtain g|g:=step53 k 13;linarith only[K,uv,J,lm,I,ie,N,high.eq,C,O,P,g,A];linarith only[N,B,n,l,x,K,A,high.eq,C,O,P,g,S];obtain E|E:=h.byR74 5;obtain D|D:=step53 r 10;linarith only[Q,R,f,D,t,high.eq,hg,lm];linarith only[high.eq,E,B,D,I,N,m,S,F,s,C,O,P,A];linarith only[high.eq,R,B,E,I,N,n,S,F,s,C,O,P,A];obtain E|E:=step53 k 13;linarith only[E,j,B,lm,I,high.eq,R,A];linarith only[E,N,high.eq,t,x,B,m,F,s,C,O,P,S,A];obtain E|E:=ubS (ubj a) (by decide) 0;linarith only[Q,lm,ay,ie,high.eq,R,E];obtain D|D:=step53 k 13;linarith only[E,lm,N,B,ie,high.eq,I,ya,F,s,C,O,P,D,A];linarith only[D,hg,B,A,S,x,n,R,F,s,C,O,P,high.eq];obtain E|E:=ubS (ubj a) (by decide) 0;linarith only[Q,high.eq,ay,lm,ie,R,E];obtain D|D:=step53 k 13;linarith only[high.eq,N,B,ie,lm,I,E,D,F,s,C,O,P,ya,A];linarith only[D,hg,ie,R,high.eq,x,B,F,s,C,O,P,S,A];linarith only[B,S,high.eq,I,ie,N,high.w2,uv,C,O,P,D0,A]
   ·rcases se I A with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with B|⟨B,D0,L0,P0,V0,W0⟩;rcases h.ubv high with ⟨F,R⟩|⟨F,R,m,o⟩|⟨F,R,m,o⟩|⟨F,R,m,o,B0⟩|⟨F,R,m,o,B0⟩;rcases h.cash67 with E|⟨E,Z0⟩;clear * - E F;omega;obtain D|D:=h.byT74 0;obtain J|J:=step53 k 17;obtain K|K:=step53 e 0;linarith only[Q,J,high.eq,I,ie,K,lm,A];linarith only[high.eq,N,J,lm,I,K,l,F,D,W,O,C,uv,A];linarith only[B,eq7,high.eq,x,F,S,l,D,J,W,O,C,n,N];obtain J|J:=h.byR74 5;obtain K|K:=step53 r 10;linarith only[ie,Q,t,hg,f,lm,K];linarith only[high.eq,B,K,J,lm,I,S,l,N,W,O,C,A];rcases h.uCases with K|⟨K,F0,G0,N0,X0⟩;obtain d|d:=step53 k 17;linarith only[K,d,ie,high.eq,I,J,B,N,W,O,C,lm,A];linarith only[d,eq7,J,I,n,S,K,W,O,C,B,N];obtain d|d:=step53 k 17;obtain g|g:=ubS (ubj a) (by decide) 1;linarith only[ie,d,ay,J,high.eq,I,Q,lm,g,A];obtain H0|H0:=step53 r 12;linarith only[J,ya,ie,lm,Q,hg,g,H0];linarith only[ie,H0,d,high.w5,N,I,B,um,W,O,C,A];linarith only[d,n,eq7,high.eq,x,uv,S,K,W,O,C,l,N];obtain E|E:=h.byR74 5;obtain D|D:=step53 r 10;linarith only[Q,f,D,lm,R,hg,high.eq,t];linarith only[B,m,high.eq,D,N,I,S,F,s,W,O,C,E,A];linarith only[B,n,high.eq,E,I,N,S,F,s,W,O,C,R,A];obtain E|E:=step53 k 17;linarith only[E,B,I,j,R,lm,high.eq,A];linarith only[E,hg,m,j,S,x,B,F,s,W,O,C,high.eq,eq7];obtain E|E:=ubS (ubj a) (by decide) 0;linarith only[Q,R,high.eq,ay,ie,lm,E];obtain D|D:=step53 k 17;obtain J|J:=h.byR74 5;linarith only[Q,E,hg,j,lm,ya,J,f];linarith only[lm,ie,J,high.eq,D,I,high.w5,F,s,W,O,C,N,A];linarith only[D,n,eq7,S,x,B,hg,F,s,W,O,C,high.eq,R];obtain E|E:=ubS (ubj a) (by decide) 0;linarith only[Q,ie,R,ay,high.eq,lm,E];obtain D|D:=step53 k 17;obtain J|J:=h.byR74 5;linarith only[ya,j,f,Q,lm,E,J,hg];linarith only[high.eq,high.w5,lm,D,I,N,J,F,s,W,O,C,ie,A];linarith only[D,eq7,hg,high.eq,x,B,R,F,s,W,O,C,ie,S];linarith only[B,S,high.eq,I,ie,N,high.w2,uv,W,O,C,D0,A]
    ·linarith only[ge8,S,j,ie,I,N,high.w2,uv,W,O,C,high.w5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[l,high.eq,n,I0,high.w2,U,ie,V,un,W,O,y,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 I with B|⟨B,D0,L0⟩|B;linarith only[l,I0,f,B,high.eq,U,ie,V,un,W,O,y,I];linarith only[ie,l,n,high.eq,high.w2,U,N,V,un,D0,L0,y,I];linarith only[I,S,j,ie,high.w5,B,N,high.w2,W,O,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[l,high.eq,n,high.w2,I0,U,ie,V,un,W,O,y,N]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBQ5:Rules53 .p 128 ⟨2244672,213056,-5381504,1341540,1349212,-2690752,-903132,0,132188,2031616,0,223040,-616184,0,15446,53734,65533⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨d,n,um,K,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,D,_,o,E,g,j,I,s,t,B0,l,W,_,_,_,M0,_,_,m,N0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,B,C,Q⟩|⟨A,B,C,Q,R⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B⟩|⟨A,B,C⟩|⟨A,B,C⟩|⟨A,B⟩
  ·rcases h.ucJ with ⟨S,F⟩|⟨S,F⟩|⟨S,F,N,V⟩|⟨S,F,N,V⟩|⟨S,F,N,V⟩|⟨S,F,N,V⟩|⟨S,F,N,V⟩
   ·obtain J|J:=h.byT74 0
    ·linarith only[D,s,m,E,I,ez,ezr,A,B,C,Q,S,J]
    ·obtain P|P:=step53 k (-1)
     ·linarith only[D,B0,g,I,d,ez,A,B,C,Q,J,P]
     ·rcases h.vCases with O|⟨O,E0,F0,G0,x,H0⟩
      ·obtain U|U:=step53 r 0;linarith only[D,E,I,d,n,ezr,A,B,C,Q,J,P,U];linarith only[D,E,I,ez,erz,A,B,C,Q,J,O,U]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv O
       linarith only[n,J,x]
   ·obtain J|J:=step53 k (-1)
    ·linarith only[D,g,l,m,I,W,d,ezr,A,B,C,Q,J]
    ·rcases h.vCases with P|⟨P,A0,I0,J0,K0,L0⟩
     ·obtain O|O:=step53 r 0;linarith only[D,E,W,n,ezr,erz,A,B,C,Q,J,O];obtain U|U:=ubS (ubj a) (by decide) 0;linarith only[D,E,K,ay,ez,erz,A,B,C,Q,F,P,O,U];obtain f|f:=step53 e 0;linarith only[D,E,I,K,A,B,C,Q,J,P,O,f];linarith only[D,g,E,K,ez,erz,A,B,C,Q,O,f]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv P
      linarith only[D,j,l,E,W,ezr,A,B,C,Q,F,A0,ve,vr]
   ·linarith only[D,E,I,W,K,av,ez,erz,A,B,C,Q,F,N]
   ·linarith only[D,B0,E,I,K,ez,erz,A,B,C,Q,F,N]
   ·linarith only[D,j,E,I,K,ez,erz,A,B,C,Q,F,N]
   ·linarith only[D,j,E,I,K,ez,erz,A,B,C,Q,F,N]
   ·linarith only[D,E,I,W,K,ez,ezr,erz,A,B,C,Q,F,N]
  ·rcases h.ucJ with ⟨S,F⟩|⟨S,F⟩|⟨S,F,N,V⟩|⟨S,F,N,V⟩|⟨S,F,N,V⟩|⟨S,F,N,V⟩|⟨S,F,N,V⟩
   ·obtain J|J:=h.byT74 0
    ·linarith only[D,s,m,E,I,ez,ezr,A,B,C,R,S,J]
    ·obtain P|P:=step53 k (-1)
     ·linarith only[D,B0,g,I,d,ez,A,B,C,R,J,P]
     ·rcases h.vCases with O|⟨O,E0,F0,G0,x,H0⟩
      ·obtain U|U:=step53 r 0;linarith only[D,E,I,d,n,ezr,A,B,C,R,J,P,U];linarith only[D,E,I,ez,erz,A,B,C,R,J,O,U]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv O
       linarith only[n,J,x]
   ·obtain J|J:=step53 k (-1)
    ·linarith only[D,g,l,m,I,W,d,ezr,A,B,C,R,J]
    ·rcases h.vCases with P|⟨P,A0,I0,J0,K0,L0⟩
     ·obtain O|O:=step53 r 0;linarith only[D,E,W,n,ezr,erz,A,B,C,R,J,O];obtain U|U:=ubS (ubj a) (by decide) 0;linarith only[D,E,K,ay,ez,erz,A,B,C,R,F,P,O,U];obtain f|f:=step53 e 0;linarith only[D,E,I,K,A,B,C,R,J,P,O,f];linarith only[D,g,E,K,ez,erz,A,B,C,R,O,f]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv P
      linarith only[D,j,l,E,W,ezr,A,B,C,R,F,A0,ve,vr]
   ·linarith only[D,E,I,W,K,av,ez,erz,A,B,C,R,F,N]
   ·linarith only[D,B0,E,I,K,ez,erz,A,B,C,R,F,N]
   ·linarith only[D,j,E,I,K,ez,erz,A,B,C,R,F,N]
   ·linarith only[D,j,E,I,K,ez,erz,A,B,C,R,F,N]
   ·linarith only[D,j,E,I,K,ez,erz,A,B,C,R,F,N]
  ·linarith only[D,o,t,g,l,E,W,d,ezr,erz,A,B]
  ·linarith only[D,o,t,l,m,E,d,K,ez,erz,A,C]
  ·linarith only[D,o,t,l,E,M0,d,K,ez,erz,az,A,B]
  ·linarith only[D,o,s,m,E,I,K,ez,kwz,A,B,C]
  ·linarith only[D,o,t,s,m,E,I,K,ez,kwz,A,C]
  ·linarith only[D,o,t,s,N0,E,I,K,ez,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,R,uv,P,uk,ur,ue,yn,s,ay,d,rb⟩,l,_,m,I,_,o,K,D,E,G0,O,Q,_,_,_,_,n,_,W,H0⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩;rcases hf with C|C;linarith only[l,m,E,D,O,H0,I,K,Q,R,uv,hg,A,C];linarith only[l,m,E,D,O,n,W,I,K,Q,P,hg,B,A,C];linarith only[m,E,D,o,I,K,R,d,ie,gr,her,A,F];rcases hf with C|C;linarith only[l,E,D,O,W,I,K,R,hg,B,A,F,C];rcases h.vCases with f|⟨f,g,B0,t,C0,D0⟩;rcases h.bucket hg with J|⟨J,j⟩|⟨J,j⟩|⟨J,j⟩;rcases h.uCases with N|⟨N,S,x,E0,F0⟩;obtain U|U:=ubS (ubj a) (by decide) 0;obtain V|V:=step53 b 0;linarith only[E,G0,K,R,d,her,B,A,F,f,J,V];linarith only[E,D,I,R,d,her,hw,B,A,F,f,J,V];obtain V|V:=step53 b 0;linarith only[l,E,D,R,s,hg,ie,ef,B,A,F,C,f,U,V];linarith only[E,D,I,R,s,d,hw,B,A,F,C,f,J,U,V];linarith only[l,E,D,I,P,d,ef,hw,B,A,F,C,f,S,x];linarith only[E,D,O,n,W,I,K,Q,P,B,A,F,C,J,j];linarith only[E,D,O,n,W,I,K,Q,P,B,A,F,C,J,j];linarith only[E,D,O,n,W,I,K,Q,P,B,A,F,C,J,j];obtain J|J:=step53 r 129;linarith only[hg,B,C,g,t,J];rcases h.bucket hg with N|⟨N,S⟩|⟨N,S⟩|⟨N,S⟩;obtain U|U:=h.byR74 64;linarith only[D,J,U];linarith only[E,D,o,I,K,Q,P,d,ie,B,A,F,g,N,U];linarith only[E,D,O,W,I,K,Q,P,B,A,F,C,g,N,S];linarith only[E,D,O,W,I,K,Q,P,B,A,F,C,g,N,S];linarith only[E,D,O,W,I,K,Q,P,B,A,F,C,g,N,S];linarith only[m,E,D,o,O,I,K,R,d,gr,hw,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨f,un,um,S,uv,N,x,ur,ue,yn,ya,ay,O,rb⟩,P,_,_,C,m,s,F,D,_,_,K,Q,_,_,t,J0,j,_,R,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain I|I:=h.step hg
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨B,E⟩|⟨B,E,J,W⟩|⟨B,E,J,W⟩|⟨B,E,J⟩
   ·rcases nu with A|A;linarith only[P,D,K,j,R,C,F,Q,N,hg,hs,lmu,xmu,B,E,A];linarith only[P,D,K,R,C,F,S,hg,hs,lmu,xmu,B,E,A]
   ·rcases nu with A|A;linarith only[P,D,K,j,R,C,F,Q,N,hg,hs,xmu,B,E,W,A];linarith only[P,D,K,R,C,F,S,hg,hs,xmu,B,E,W,A]
   ·rcases nu with A|A;linarith only[P,D,K,j,R,C,F,Q,N,hg,hs,lmu,xmu,B,W,A];linarith only[P,D,K,R,C,F,S,hg,hs,lmu,xmu,B,W,A]
   ·rcases nu with A|A
    ·linarith only[P,s,K,t,j,C,F,Q,f,N,O,hs,lmu,xmu,J,A]
    ·rcases h.vCases with d|⟨d,n,B0,C0,D0,E0⟩
     ·rcases h.uCases with U|⟨U,o,F0,G0,H0⟩;rcases uca nuq with V|⟨V,I0⟩;linarith only[D,m,C,F,S,O,ie,hs,I,B,E,J,A,V];obtain g|g:=step53 k (-1);linarith only[D,m,R,f,ie,hk,g];obtain l|l:=step53 b 0;linarith only[C,F,f,S,O,hk,I,B,E,J,d,g,l];linarith only[D,C,f,S,O,hk,I,B,E,J,d,g,l];linarith only[D,C,f,S,x,O,ie,hk,I,B,E,J,d,U]
     ·have vr:=hv d
      rcases uca nuq with U|⟨U,o⟩;linarith only[D,K,R,C,F,Q,N,O,hs,I,B,E,J,A,n,U];obtain V|V:=h.byR74 0;linarith only[D,vr,V];linarith only[D,s,C,F,Q,N,O,ie,hs,I,E,J,n,U,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A;linarith only[P,D,m,K,t,j,C,F,Q,N,hs,hL,hX,I,y,A];linarith only[D,m,K,C,F,J0,Q,h.oddLimit,N,yn,O,hs,lmu,xmu,I,y,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨⟨re,un,um,f,uv,n,uk,ur,ue,yn,ya,ay,S,rb⟩,s,_,j,E,V,D0,J,C,l,R0,O,m,O0,_,_,I1,t,_,W0,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,g⟩|⟨B,g⟩|⟨B,g⟩
  ·specialize one B
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,K,U,o⟩|⟨D,K,U⟩|⟨D,K,U⟩|⟨D,K⟩|⟨D,K,U,o⟩|⟨D,K,U⟩|⟨D,K,U,_⟩|⟨D,K⟩
   ·linarith only[V,O,t,W0,hg,hw,high.eq,D]
   ·linarith only[s,j,C,V,O,t,E,J,m,um,hg,high.eq,D,K,U]
   ·obtain A|A:=h.byR74 63;linarith only[C,V,O,t,O0,hg,la,high.eq,D,A];linarith only[l,C,V,J,f,S,ie,hw,B,D,K,U,A]
   ·linarith only[s,j,l,C,V,O,E,J,m,n,hg,la,high.eq,D,K]
   ·obtain A|A:=step53 r 102;obtain Q|Q:=h.byR74 50;linarith only[C,V,O,t,O0,hg,la,high.eq,D,Q];linarith only[V,t,O0,J,hg,ie,high.eq,D,A,Q];rcases h.vCases with Q|⟨Q,x,G0,H0,I0,P0⟩;rcases h.uCases with W|⟨W,d,B0,J0,Q0⟩;rcases h.ueM high with ⟨F,C0⟩|F|⟨F,C0,L0,M0⟩|⟨F,C0,L0,M0⟩;obtain I|I:=h.byT74 0;linarith only[W,F,I];obtain N|N:=ubS (ubj a) (by decide) 0;linarith only[C,E,J,ay,S,high.eq,B,D,K,U,o,A,Q,I,N];obtain A0|A0:=step53 k 76;linarith only[s,C,V,J,ya,ie,high.eq,D,K,U,o,A,I,N,A0];linarith only[s,C,E,J,ya,S,high.eq,D,K,U,o,Q,I,N,A0];linarith only[C,E,J,f,S,high.eq,B,D,K,U,o,A,Q,F];obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[ay,C0,I];obtain N|N:=step53 k 76;linarith only[s,C,V,J,f,hg,ie,high.eq,D,K,U,o,C0,N];linarith only[s,C,O,E,J,f,ya,high.eq,D,K,U,o,Q,I,N];linarith only[s,C,D0,O,E,J,m,um,lm,D,K,U,o,A,L0];obtain F|F:=h.byR74 51;linarith only[s,C,V,O,J,n,hg,high.eq,D,K,U,o,W,d,F];linarith only[C,E,J,uv,n,S,ie,high.eq,D,K,U,o,W,d,F];obtain W|W:=h.byR74 51;linarith only[C,hg,high.eq,D,x,H0,W];linarith only[C,D0,E,m,n,S,ie,high.eq,B,D,K,U,o,x,W]
   ·obtain A|A:=h.byR74 44;linarith only[s,j,C,V,J,f,hg,ie,la,high.eq,D,K,U,A];linarith only[s,j,C,E,J,f,hg,ie,la,high.eq,D,K,U,A]
   ·linarith only[l,C,O,E,J,f,S,high.w2,high.w5,B,D,K,U]
   ·rcases se B D with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨A,P⟩|⟨A,P,R,N0⟩|⟨A,P,R,N0⟩|⟨A,P,R,N0,T0⟩|⟨A,P,R,N0,T0⟩;rcases h.vCases with Q|⟨Q,x,G0,H0,I0,P0⟩;linarith only[j,l,C,t,E,n,S,ie,lm,high.eq,B,D,K,A,Q];clear * - A I0;omega;linarith only[j,l,C,O,E,f,S,high.eq,high.w2,B,D,K,P,R];rcases h.vCases with Q|⟨Q,x,G0,H0,I0,P0⟩;linarith only[j,l,C,t,E,f,S,lm,high.eq,B,D,K,P,Q];linarith only[j,l,C,E,m,n,S,high.eq,high.w2,B,D,K,R,Q,x];linarith only[j,l,C,E,f,S,ie,lm,high.eq,B,D,K,P,R];linarith only[j,l,C,E,f,S,ie,lm,high.eq,B,D,K,P,R]
    ·linarith only[j,l,R0,D0,O,E,I1,m,n,S,high.w2,high.w5,B,K,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 B with A|⟨A,P⟩|A;linarith only[j,l,C,O,W0,E,J,m,n,la,high.eq,B,g,y,A];linarith only[l,C,V,O,E,J,m,n,la,high.eq,B,g,y,A,P];linarith only[j,l,C,O,E,J,f,high.w2,high.w5,B,g,y,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 B with A|⟨A,P,R⟩|A;linarith only[j,l,C,V,O,E,J,m,n,la,high.eq,B,g,y,A];rcases h.uCases with Q|⟨Q,x,G0,H0,I0⟩;rcases h.ubv high with ⟨W,d⟩|⟨W,d,B0,J0⟩|⟨W,d,B0,J0⟩|⟨W,d,B0,J0,Q0⟩|⟨W,d,B0,J0,Q0⟩;obtain F|F:=h.byT74 0;linarith only[Q,W,F];obtain I|I:=h.byR74 127;linarith only[C,V,O,t,lm,B,I];rcases h.vCases with N|⟨N,Y0,Z0,A1,U0,B1⟩;linarith only[C,E,J,S,ie,lm,high.eq,B,y,P,R,F,I,N];linarith only[un,F,U0];obtain F|F:=h.byR74 127;linarith only[C,V,O,t,lm,B,F];rcases h.vCases with I|⟨I,C1,D1,V0,E1,F1⟩;obtain N|N:=step53 r 256;linarith only[E,J,f,S,ie,B,y,A,P,R,F,I,N];linarith only[E,f,S,high.eq,B,y,A,P,R,d,B0,F,I,N];obtain N|N:=h.byR74 128;linarith only[C,O,E,m,um,S,high.w2,B,y,A,P,R,I,N];linarith only[C,D0,E,m,um,ie,B,g,y,A,P,R,V0,N];rcases h.vCases with F|⟨F,C0,L0,M0,G1,H1⟩;obtain I|I:=step53 w 512;obtain N|N:=h.byR74 127;linarith only[C,t,lm,high.eq,high.w2,B,d,N];linarith only[E,J,m,S,B,y,A,P,R,Q,d,F,I,N];obtain N|N:=ubS (ubj a) (by decide) 0;linarith only[C,V,O0,J,ay,high.eq,B,A,d,I,N];obtain A0|A0:=step53 b 0;linarith only[C,J,f,S,B,y,A,P,R,d,F,I,A0];linarith only[C,O,E,d,A0];linarith only[C,D0,O,high.eq,B,A,B0,C0,M0];obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[V,ay,ie,lm,high.eq,d,F];obtain I|I:=step53 k 255;linarith only[V,O,J,m,ya,ie,lm,B,g,y,P,R,Q,d,F,I];linarith only[O,E,J,m,ie,high.eq,B,g,y,A,P,R,Q,d,I];obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[V,ay,ie,lm,high.eq,d,F];obtain I|I:=step53 k 255;linarith only[R0,V,O,J,f,ya,lm,high.w5,g,y,A,P,R,F,I];linarith only[C,E,J,f,ie,high.eq,B,g,y,A,P,R,d,I];obtain W|W:=step53 r 257;linarith only[V,O,J,n,lm,high.eq,B,g,y,A,P,R,x,G0,W];linarith only[C,O,E,J,uv,lm,high.eq,B,g,y,P,R,Q,x,W];linarith only[j,l,R0,D0,O,E,m,n,lm,high.w2,high.w5,B,g,y,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[j,l,C,O,E,J,m,n,S,la,high.eq,high.w2,high.w5,g,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
