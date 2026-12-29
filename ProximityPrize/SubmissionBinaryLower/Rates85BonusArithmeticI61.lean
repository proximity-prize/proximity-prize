import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false
set_option linter.all false
noncomputable section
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
