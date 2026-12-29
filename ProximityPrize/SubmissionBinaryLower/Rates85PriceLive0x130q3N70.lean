import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85AlignCore85
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uiD
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem uBh4:Rules53 .p 1024 ⟨1615002398,1131579059,-1586520287,344122791,949960865,-1294067657,-316103236,0,89797542,5000,28973267,43346964,-458369276,3122079569,18450097,37043138,45574246⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e0:=h.q.hc
  have e1:=h.bi
  have e2:=h.q.hL
  have e3:=h.cz
  have e4:=h.q.hX
  have e5:=h.q.hv.1
  have e6:=h.q.hr
  have e7:=h.q.he.1
  have e8:=h.pay.pole.1
  have e9:=h.q.hv.2
  have f0:=h.q.hi
  have g0:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨I,F,a2,c1⟩|⟨I,F,a2,c1,c6⟩|⟨I,F⟩|⟨I,F,a2⟩|⟨I,F⟩|⟨I,F,a2⟩|⟨I,F,a2⟩|⟨I,F⟩
  ·linarith only[e0,f0,e5,e1,h.so,e3,g0,e8,re,ezr,erz,I,F,a2,c1]
  ·linarith only[e0,f0,e5,e1,h.so,g0,e8,re,ezr,erz,I,F,a2,c1,c6]
  ·rcases h.noGPay with D|⟨D,V⟩|D
   ·linarith only[e7,e5,e9,h.b0,h.so,az,hz.hw,I,D]
   ·rcases h.cash67 with J|⟨J,W⟩;linarith only[D,J];linarith only[e0,e2,e4,e5,e9,e1,e3,h.pay.floor,re,av,ezr,erz,hz.hw,I,F,W]
   ·rcases h.ucJ with ⟨J,W⟩|⟨J,W⟩|⟨J,W,a9,a0⟩|⟨J,W,a9,a0⟩|⟨J,W,a9,a0⟩|⟨J,W,a9,a0⟩|⟨J,W,a9,a0⟩
    ·rcases h.cash67 with N|⟨N,j⟩;linarith only[J,N];linarith only[e0,e2,e4,e5,e9,e1,e3,re,av,ezr,erz,hz.hw,I,F,D,j]
    ·linarith only[e0,e2,e4,h.q.he.2,f0,e1,e3,h.limit,e8,un,ez,ezr,I,F,D,W]
    ·rcases h.ucM with N|N|N|N|⟨N,j⟩|N|N|N;linarith only[J,N];linarith only[W,N];linarith only[e0,e2,e4,e5,e6,e1,e3,ut,ez,erz,I,F,J,a9,a0,N];linarith only[e0,e2,e4,e7,e5,e6,e1,e3,h.limit,ut,ez,erz,I,F,J,N];linarith only[e0,e2,e4,e7,e1,e3,h.limit,e8,un,ez,ezr,erz,hz.hw,I,F,j];linarith only[e0,e2,e4,e7,e6,e1,e3,ut,ez,erz,hz.hw,I,F,J,a9,N];linarith only[e0,e2,e4,e7,e1,e3,h.limit,e8,un,ez,ezr,erz,hz.hw,I,F,N];linarith only[e0,e2,e4,e7,e1,e3,h.limit,e8,un,ez,ezr,erz,hz.hw,I,F,N]
    ·rcases h.ucM with N|N|N|N|⟨N,j⟩|N|N|N;linarith only[J,N];linarith only[W,N];linarith only[e0,e2,e4,f0,e5,e6,e1,e3,e8,un,ezr,erz,I,F,a0,N];linarith only[e0,e2,e4,e7,e5,e6,e1,e3,h.limit,ut,ez,erz,I,F,J,N];linarith only[e0,e2,e4,e7,e5,e6,e1,e3,h.limit,ut,ez,erz,I,F,J,j];linarith only[e0,e2,e4,e7,e5,e9,e1,e3,e8,un,ezr,erz,I,F,a0,N];linarith only[e0,e2,e4,e7,e5,e6,e1,e3,h.limit,ut,ez,erz,I,F,J,N];linarith only[e0,e2,e4,e7,e5,e6,e1,e3,h.limit,ut,ez,erz,I,F,J,N]
    ·linarith only[e0,e2,e4,e7,e5,e6,e1,e3,ut,ez,erz,I,F,J,a9,a0]
    ·rcases h.vCases with N|⟨N,j,a7,a3,c2,b8⟩
     ·rcases h.ufO J W with ⟨K,alignedPay⟩|⟨⟨K,a1⟩,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩;rcases alignedPay with O|O;linarith only[e0,e2,e4,e7,e5,e6,e1,e3,ut,erz,I,F,J,a0,K,O];linarith only[e0,e2,e4,e7,e5,e9,e6,e1,e3,h.limit,ut,erz,I,F,J,O];rcases alignedPay with O|⟨O,b2⟩;linarith only[e0,e2,e4,e6,e1,e3,re,ut,erz,I,F,J,a0,N,a1,O];linarith only[e0,e2,e4,e7,e5,e9,e6,e1,e3,h.limit,ut,erz,I,F,J,b2];linarith only[e0,e2,e4,e7,e5,e9,e6,e1,e3,ut,erz,I,F,J,a0,K];rcases alignedPay with O|O;linarith only[e0,e2,e4,e6,e1,e3,re,ut,erz,I,F,J,a0,N,K,O];linarith only[e0,e2,e4,e7,e5,e9,e6,e1,e3,h.limit,ut,erz,I,F,J,O];rcases alignedPay with O|O;linarith only[e0,e2,e4,e6,e1,e3,re,ut,erz,I,F,J,a0,N,K,O];linarith only[e0,e2,e4,e7,e5,e9,e6,e1,e3,h.limit,ut,erz,I,F,J,O]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv N
      rcases h.zero67 with K|K|K|⟨K,a1⟩|K|K|K;linarith only[J,K];linarith only[W,K];linarith only[e0,e2,e4,f0,e1,e3,e8,I,F,a0,N,j,b8,ve,vr,K];linarith only[e0,e2,e4,f0,e1,e3,e8,I,F,a0,N,j,b8,ve,vr,a1];linarith only[e0,e2,e4,f0,e1,e3,e8,I,F,a0,N,j,b8,ve,vr,K];linarith only[e0,e2,e4,f0,e1,e3,e8,I,F,a0,N,j,b8,ve,vr,K];linarith only[e0,e2,e4,f0,e1,e3,e8,I,F,a0,N,j,b8,ve,vr,K]
    ·rcases h.ufO J W with ⟨N,alignedPay⟩|⟨⟨N,j⟩,alignedPay⟩|⟨N,alignedPay⟩|⟨N,alignedPay⟩|⟨N,alignedPay⟩;rcases alignedPay with K|K;linarith only[e0,e2,e4,e6,e1,e3,re,ut,ezr,erz,I,F,J,a0,N,K];linarith only[e0,e2,e4,e7,e5,e9,e6,e1,e3,h.limit,ut,erz,I,F,J,K];rcases alignedPay with K|⟨K,a1⟩;linarith only[e0,e2,e4,e6,e1,e3,re,ut,ezr,erz,I,F,J,a0,j,K];linarith only[e0,e2,e4,e7,e5,e9,e6,e1,e3,h.limit,ut,erz,I,F,J,a1];linarith only[e0,e2,e4,e7,e5,e9,e1,e3,e8,un,ezr,erz,I,F,a0,N];rcases alignedPay with K|K;linarith only[e0,e2,e4,e6,e1,e3,e8,re,ut,ezr,erz,I,F,a0,N,K];linarith only[e0,e2,e4,e7,e5,e9,e6,e1,e3,h.limit,ut,erz,I,F,J,K];rcases alignedPay with K|K;linarith only[e0,e2,e4,e6,e1,e3,re,ut,ezr,erz,I,F,J,a0,N,K];linarith only[e0,e2,e4,e7,e5,e9,e6,e1,e3,h.limit,ut,erz,I,F,J,K]
  ·linarith only[e0,e2,e4,e9,e1,h.pay.floor,re,av,rb,ez,ezr,erz,hz.hw,I,F,a2]
  ·rcases h.noGPay with D|⟨D,V⟩|D;linarith only[e7,e5,e9,h.b0,h.so,az,hz.hw,I,D];rcases h.cash67 with J|⟨J,W⟩;linarith only[D,J];linarith only[e0,e2,e4,e5,e1,e3,h.pay.floor,re,av,ez,ezr,erz,hz.hw,I,F,W];rcases h.ucJ with ⟨J,W⟩|⟨J,W⟩|⟨J,W,a9,a0⟩|⟨J,W,a9,a0⟩|⟨J,W,a9,a0⟩|⟨J,W,a9,a0⟩|⟨J,W,a9,a0⟩;linarith only[e0,e2,e4,e7,e1,e3,av,ez,ezr,erz,az,hz.hw,I,F,D,W];linarith only[e0,e2,e4,h.q.he.2,f0,e1,e3,h.limit,e8,un,ez,ezr,I,F,D,W];linarith only[e0,e2,e4,e7,e1,e3,h.limit,ut,ez,ezr,erz,hz.hw,I,F,J,a0];linarith only[e0,e2,e4,e5,e6,e1,e3,h.limit,e8,un,ez,ezr,erz,I,F,a0];linarith only[e0,e2,e4,e7,e5,e6,e1,e3,ut,ez,erz,I,F,J,a9,a0];linarith only[e0,e2,e4,f0,e1,e3,h.limit,e8,un,uv,ez,ezr,I,F,D,a0];linarith only[e0,e2,e4,h.q.he.2,f0,e1,e3,h.limit,e8,un,ez,ezr,erz,I,F,a0]
  ·linarith only[e0,e2,f0,e1,e3,g0,ut,uv,uk,ez,kz,kwz,I,F,a2]
  ·linarith only[e0,e2,e4,f0,e1,g0,ut,uv,uk,ez,kz,kwz,I,F,a2]
  ·linarith only[e0,e2,e4,f0,e1,e3,g0,ut,uv,uk,ez,kz,kwz,I,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e0:=h.q.he.2
  have e1:=h.q.hX
  have e2:=h.bi
  have e3:=h.cz
  have e4:=h.pay.pos
  have e5:=h.q.hi
  have e6:=h.so
  have e7:=h.pay.pole.1
  have e8:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨I,F⟩|⟨I,F,a2⟩|⟨I,F,a2⟩|⟨I,F⟩;rcases hf with D|D;linarith only[h.q.hL,e1,e0,e5,h.q.hK,e2,e6,e3,e4,e7,uv,cm,hg,ie,F,D];linarith only[h.q.hL,e1,e0,e5,e8,h.q.ha,e2,e6,e3,e4,e7,av,cm,hg,I,F,D];linarith only[h.q.hL,e1,e0,e5,e2,e6,e3,e4,e7,un,uv,cm,gr,her,F,a2];rcases hf with D|D;linarith only[e1,e0,e2,e6,e3,e4,um,ut,uv,cm,hg,ie,I,F,a2,D];rcases h.vCases with J|⟨J,W,a9,a0,c3,b9⟩;rcases h.bucket hg with N|⟨N,j⟩|⟨N,j⟩|⟨N,j⟩;rcases h.uCases with K|⟨K,a1,b3,b7,d8⟩;obtain O|O:=step53 k 512;linarith only[h.q.hc,e1,e8,e2,e6,e3,e4,e7,ef,her,I,F,a2,N,K,O];linarith only[h.q.hc,e1,e0,e5,e2,e3,e4,e7,her,I,F,a2,J,N,K,O];obtain O|O:=h.byR74 512;linarith only[e0,hg,hw,D,b3,O];linarith only[h.q.hc,e1,e0,e5,e2,e6,e3,e4,um,I,F,a2,J,N,a1,O];linarith only[e1,e0,e5,e8,h.q.ha,e2,e6,e3,e4,e7,av,I,F,a2,D,N,j];linarith only[e1,e0,e5,e8,h.q.ha,e2,e6,e3,e4,e7,av,I,F,a2,D,N,j];linarith only[e1,e0,e5,e8,h.q.ha,e2,e6,e3,e4,e7,av,I,F,a2,D,N,j];obtain N|N:=step53 r 1025;linarith only[hg,I,D,W,a0,N];rcases h.bucket hg with K|⟨K,a1⟩|⟨K,a1⟩|⟨K,a1⟩;obtain O|O:=h.byR74 512;linarith only[e0,N,O];linarith only[h.q.hc,e1,e0,e5,e2,e6,e3,e4,e7,I,F,a2,J,b9,K,O];linarith only[e1,e0,e5,e2,e6,e3,e4,e7,I,F,a2,D,J,W,b9,K,a1];linarith only[e1,e0,e5,e2,e6,e3,e4,e7,I,F,a2,D,J,W,b9,K,a1];linarith only[e1,e0,e5,e2,e6,e3,e4,e7,I,F,a2,D,J,W,b9,K,a1];linarith only[h.q.hL,e1,e0,e5,h.q.hv.2,e2,e3,e7,h.pay.floor,uv,av,cm,gr,her,hw,I,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e0:=h.q.he.2
  have e1:=h.bi
  have e2:=h.cz
  have e3:=h.pay.pos
  have e4:=h.q.hc
  have e6:=h.q.hi
  have e7:=h.pay.pole.1
  have e8:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain Q|Q:=h.step hg
  ·specialize eqn Q
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨S,U⟩|⟨S,U,s,a8⟩|⟨S,U,s,a8⟩|⟨S,U,s⟩
   ·rcases nu with D|D;linarith only[e4,e0,e6,e8,h.q.ha,e1,h.so,e2,e3,e7,av,hg,hs,hL,hX,S,U,D];linarith only[e4,e0,h.q.hv.2,e1,h.so,e2,e3,um,ut,uv,hg,hk,hL,hX,S,U,D]
   ·rcases nu with D|D;linarith only[e4,e0,e6,e8,h.q.ha,e1,h.so,e2,e3,e7,av,hg,hs,S,U,s,a8,D];linarith only[e4,e0,h.q.hv.2,e1,h.so,e2,e3,um,ut,uv,hg,hk,S,U,s,a8,D]
   ·rcases nu with D|D;linarith only[e4,e0,e6,e8,h.q.ha,e1,h.so,e2,e3,e7,av,hg,hs,S,U,s,a8,D];linarith only[e4,e0,h.q.hv.2,e1,h.so,e2,e3,um,ut,uv,hg,hk,S,U,s,a8,D]
   ·rcases h.vCases with D|⟨D,V,l,a4,b5,d2⟩
    ·obtain J|J:=step53 w 0;linarith only[e4,e6,e1,e2,e3,e7,re,uk,ue,hk,Q,S,U,s,D,J];rcases h.uCases with N|⟨N,j,a7,a3,c2⟩;obtain K|K:=step53 i 0;obtain O|O:=step53 k 0;linarith only[e8,h.b0,h.so,J,K,O];linarith only[e4,e0,e6,e1,e2,e3,e7,hk,Q,S,U,s,D,J,N,O];linarith only[e4,e0,e1,h.so,e2,e3,e7,re,hk,Q,S,U,s,D,N,K];rcases h.cash67 with K|⟨K,a1⟩;linarith only[j,K];linarith only[e4,e0,h.q.hv.2,e1,e2,e3,uk,ur,hk,Q,S,U,s,D,N,a7,a1]
    ·have vr:=hv D
     obtain J|J:=h.byR74 0;linarith only[e0,vr,J];linarith only[e4,e0,e6,e1,h.so,e2,e3,e7,hs,Q,S,U,s,D,d2,J]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[e0,e6,e8,h.q.ha,e1,h.so,e2,e3,e7,av,cm,hs,hX,lmu,xmu,Q,y,D];linarith only[e0,e6,e1,h.so,e2,e3,ut,uv,ue,cm,hs,rv,lmu,xmu,Q,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e0:=h.cz
  have e1:=h.q.he.2
  have e2:=h.bi
  have e3:=h.q.hv.1
  have e4:=h.q.hc
  have e5:=h.q.hv.2
  have e6:=h.q.hL
  have e7:=h.q.hX
  have e8:=h.q.hi
  have e9:=h.pay.pos
  have f0:=h.so
  have g0:=h.pay.pole.1
  have g1:=h.b0
  have g2:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with Q|⟨Q,a5⟩|⟨Q,a5⟩|⟨Q,a5⟩
  ·specialize one Q
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨S,U,s,a8⟩|⟨S,U,s⟩|⟨S,U,s⟩|⟨S,U⟩|⟨S,U,s,a8⟩|⟨S,U,s⟩|⟨S,U,s,_⟩|⟨S,U⟩
   ·linarith only[e3,e5,g2,g1,f0,hg,hw,high.eq,S]
   ·linarith only[e3,e5,g2,g1,f0,hg,hw,high.eq,S]
   ·rcases h.uCases with D|⟨D,V,l,a4,b5⟩;obtain J|J:=step53 r 1023;linarith only[e3,e5,g2,g1,f0,hg,high.eq,S,J];obtain N|N:=h.byR74 511;linarith only[e1,J,N];linarith only[e3,e5,g1,f0,ie,hw,S,N];linarith only[e3,e5,g1,f0,hg,hw,high.eq,S,l]
   ·linarith only[e4,e6,e7,e1,e8,e3,g1,f0,e0,e9,ut,av,hg,la,high.eq,S,U]
   ·rcases h.uCases with D|⟨D,V,l,a4,b5⟩;obtain J|J:=step53 r 819;obtain N|N:=step53 i 0;linarith only[e3,g2,g1,f0,hg,high.eq,S,J,N];obtain K|K:=step53 r 818;linarith only[e3,e5,g2,g1,f0,hg,high.eq,S,K];obtain O|O:=step53 w 1229;linarith only[e4,e1,e5,e2,e0,e9,g0,Q,S,U,s,a8,D,N,K,O];linarith only[e3,e5,g1,f0,S,J,O];rcases h.vCases with N|⟨N,j,a7,a3,c2,b8⟩;rcases h.ueM high with ⟨K,a1⟩|K|⟨K,a1,b3,b7⟩|⟨K,a1,b3,b7⟩;linarith only[e4,e1,e8,e2,f0,e0,e9,Q,S,U,s,a8,D,J,N,K];linarith only[e4,e1,e8,e2,e0,e9,g0,high.eq,Q,S,U,s,a8,D,J,N,K];linarith only[e4,e1,e8,e2,f0,e0,e9,g0,hg,high.eq,S,U,s,a8,D,N,a1];linarith only[e4,e1,e3,e5,g1,f0,e0,g0,h.pay.floor,hg,high.eq,S,U,s,a8,D,b3];obtain K|K:=step53 r 820;linarith only[hg,high.eq,S,j,a3,K];linarith only[e4,e1,e8,e2,e0,e9,g0,high.eq,Q,S,U,s,a8,D,N,j,K];linarith only[e4,e1,e8,e2,f0,e0,e9,um,uv,hg,high.eq,S,U,s,a8,V,l]
   ·rcases h.uCases with D|⟨D,V,l,a4,b5⟩;linarith only[e4,e6,e1,e8,g2,g1,e0,e9,g0,av,hg,la,high.eq,S,U,s,D];linarith only[e4,e6,e1,e8,e2,f0,e0,e9,um,uv,hg,high.eq,S,U,s,V,l]
   ·linarith only[e4,e7,e1,e3,e5,e2,e0,g0,h.pay.floor,av,lm,high.eq,high.w2,Q,S,U,s]
   ·rcases se Q S with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,V⟩|⟨D,V,l,a4⟩|⟨D,V,l,a4⟩|⟨D,V,l,a4,b5⟩|⟨D,V,l,a4,b5⟩;rcases h.cash67 with J|⟨J,W⟩;linarith only[D,J];rcases h.vCases with N|⟨N,j,a7,a3,c2,b8⟩;obtain K|K:=h.byR74 340;linarith only[e1,e3,e5,g2,hg,lm,K];rcases h.uCases with O|⟨O,b2,c4,c9,d9⟩;obtain B|B:=step53 T 3427;obtain o|o:=h.byT74 856;obtain a6|a6:=step53 p 3358;obtain b1|b1:=step53 b 0;obtain b4|b4:=step53 i 0;linarith only[h.q.he.1,h.pay.floor,lm,high.eq,high.w5,Q,S,a6,b4];linarith only[e4,e6,e7,e1,e0,lm,high.eq,Q,S,U,W,N,K,O,o,b1,b4];obtain b4|b4:=step53 p 3355;obtain b6|b6:=step53 a 1;linarith only[e3,e2,un,ie,high.eq,Q,S,W,K,o,b1,b4,b6];obtain d0|d0:=ubS (ubj a) (by decide) 0;linarith only[ay,b6,d0];obtain c7|c7:=step53 k 1108;linarith only[e3,e5,ie,lm,high.eq,Q,S,c7];linarith only[e4,e6,e7,e1,e2,e0,high.eq,Q,U,eq7,W,N,O,o,b1,b4,c7];obtain b6|b6:=step53 k 1108;linarith only[e3,e5,ie,lm,high.eq,Q,S,b6];linarith only[e4,e6,e7,e1,e2,e0,high.eq,Q,U,eq7,W,N,O,o,a6,b1,b6];obtain b1|b1:=step53 b 0;obtain b4|b4:=h.byT74 854;linarith only[e4,e6,e7,e1,e8,e0,lm,high.eq,Q,S,U,W,N,K,O,b1,b4];obtain b6|b6:=step53 k 1109;linarith only[e4,e6,e7,e1,e0,lm,high.eq,Q,S,U,W,N,K,O,a6,b1,b6];linarith only[e4,e6,e7,e1,e8,g2,e0,h.pay.floor,high.eq,Q,U,eq7,W,N,O,b1,b6];obtain b4|b4:=step53 k 1108;linarith only[e3,e5,ie,lm,high.eq,Q,S,b4];linarith only[e4,e6,e7,e1,e2,e0,high.eq,Q,U,eq7,W,N,K,O,o,b1,b4];linarith only[un,B,o];obtain o|o:=step53 k 1108;linarith only[e3,e5,ie,lm,high.eq,Q,S,o];obtain a6|a6:=step53 p 3355;obtain b1|b1:=step53 b 0;linarith only[e4,e6,e7,e1,e0,h.pay.floor,high.eq,Q,U,eq7,N,K,O,B,o,a6,b1];linarith only[e4,e6,e7,e1,e2,e0,h.pay.floor,high.eq,Q,U,eq7,W,N,K,O,o,b1];obtain b1|b1:=step53 b 0;linarith only[e4,e6,e7,e1,e0,h.pay.floor,lm,high.eq,Q,S,U,N,K,O,B,a6,b1];linarith only[e4,e6,e7,e1,e2,e0,high.eq,Q,U,eq7,W,N,K,O,o,a6,b1];obtain B|B:=h.byR74 341;linarith only[e1,e3,e5,hg,lm,c4,B];linarith only[e4,e6,e7,e5,e2,e0,h.pay.floor,um,ie,high.eq,high.w5,Q,S,U,W,N,B];linarith only[D,c2];obtain J|J:=h.byR74 340;linarith only[e1,e3,e5,g2,hg,lm,J];rcases h.vCases with N|⟨N,j,a7,a3,c2,b8⟩;linarith only[e4,e6,e7,e2,e0,ut,ie,high.eq,Q,S,U,D,V,l,a4,J,N];linarith only[e4,e6,e7,e1,e5,e2,e0,g0,high.eq,high.w2,Q,S,U,a4,N,j,b8];rcases h.vCases with J|⟨J,W,a9,a0,c3,b9⟩;obtain N|N:=step53 b 0;obtain K|K:=step53 i 0;linarith only[e4,e6,e7,e1,g2,e0,ut,lm,high.eq,Q,S,U,D,a4,J,N,K];linarith only[e1,V,J,K];linarith only[e1,e2,V,J,N];linarith only[e1,e8,high.w2,l,J,W];linarith only[e4,e6,e7,e3,e5,e2,e0,ut,ie,lm,high.eq,Q,S,U,D,V,a4];linarith only[e4,e6,e7,e1,e3,e2,e0,ut,ie,lm,high.eq,Q,S,U,D,V,a4]
    ·rcases h.ubv high with ⟨D,V⟩|⟨D,V,l,a4⟩|⟨D,V,l,a4⟩|⟨D,V,l,a4,b5⟩|⟨D,V,l,a4,b5⟩;linarith only[e4,e6,e7,e1,e3,e5,e2,e0,h.pay.floor,av,lm,high.eq,high.w2,Q,U,ge8,V];linarith only[e4,e6,e7,e1,e3,e5,e2,e0,ut,high.eq,high.w2,Q,U,ge8,D,l,a4];linarith only[e4,e6,e7,e1,e5,e2,e0,ut,uv,high.eq,high.w2,high.w5,Q,U,ge8,D,a4];linarith only[e4,e6,e7,e3,e5,e2,e0,ut,ie,lm,high.eq,Q,U,ge8,D,V,a4];linarith only[e4,e6,e7,e3,e5,e2,e0,ut,ie,lm,high.eq,Q,U,ge8,D,V,a4]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 Q with D|⟨D,V⟩|D;linarith only[e6,e7,e1,e8,e3,g1,f0,e0,e9,ut,av,la,high.eq,Q,a5,y,D];linarith only[e7,e1,e8,e3,g1,f0,e0,e9,ut,av,la,high.eq,Q,a5,y,D,V];linarith only[e6,e7,e1,e3,e5,e2,e0,g0,h.pay.floor,av,lm,high.eq,high.w2,Q,a5,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 Q with D|⟨D,V,l⟩|D;linarith only[e6,e7,e1,e8,e3,g1,f0,e0,e9,ut,av,la,high.eq,Q,a5,y,D];rcases h.vCases with J|⟨J,W,a9,a0,c3,b9⟩;rcases h.uCases with N|⟨N,j,a7,a3,c2⟩;obtain K|K:=h.byR74 1023;linarith only[e1,e3,e5,g2,lm,Q,K];rcases h.ueM high with ⟨O,b2⟩|O|⟨O,b2,c4,c9⟩|⟨O,b2,c4,c9⟩;obtain B|B:=h.byT74 0;linarith only[N,O,B];obtain o|o:=ubS (ubj a) (by decide) 0;obtain a6|a6:=step53 r 2048;linarith only[e8,e3,e2,e0,e9,high.w2,Q,a5,y,D,V,l,N,K,B,a6];linarith only[e1,e8,e2,e0,e9,ay,high.eq,Q,a5,y,D,V,l,J,N,B,o,a6];obtain a6|a6:=step53 k 2048;linarith only[e1,e3,f0,e0,e9,ya,lm,high.eq,Q,a5,y,D,V,l,N,B,o,a6];linarith only[e1,e8,e2,e0,e9,ya,high.eq,Q,a5,y,D,V,l,J,N,B,o,a6];rcases h.ubv high with ⟨B,c0⟩|⟨B,c0,c5,c8⟩|⟨B,c0,c5,c8⟩|⟨B,c0,c5,c8,d3⟩|⟨B,c0,c5,c8,d3⟩;obtain o|o:=h.byT74 0;linarith only[N,B,o];obtain a6|a6:=step53 r 2048;linarith only[e8,e3,e2,e0,e9,high.w2,Q,a5,y,D,V,l,N,K,o,a6];linarith only[e1,e8,e2,e0,e9,high.eq,Q,a5,y,D,V,l,J,N,O,o,a6];obtain o|o:=step53 r 2048;linarith only[e8,e3,e2,e0,e9,g0,high.w2,Q,a5,y,D,V,l,N,K,o];linarith only[e1,e8,e2,e0,e9,g0,high.eq,Q,a5,y,D,V,l,J,N,O,o];obtain o|o:=step53 w 4096;linarith only[e8,e2,e0,e9,g0,high.eq,Q,a5,y,D,V,l,J,N,K,c5,o];linarith only[e3,g1,f0,high.eq,Q,D,K,O,c0,o];linarith only[e3,ie,lm,high.eq,O,c0];linarith only[e3,ie,lm,high.eq,O,c0];linarith only[e5,e2,e0,e9,g0,ie,high.eq,Q,a5,y,D,V,l,J,N,b2,c4];obtain B|B:=ubS (ubj a) (by decide) 0;linarith only[ay,b2,B];obtain o|o:=step53 k 2048;obtain a6|a6:=step53 i 0;linarith only[e3,g1,f0,high.eq,Q,D,b2,o,a6];linarith only[e1,e2,f0,e0,e9,g0,Q,a5,y,D,V,l,J,N,K,a6];linarith only[e1,e8,e2,e0,e9,g0,high.eq,Q,a5,y,D,V,l,J,N,b2,o];obtain K|K:=h.byR74 1024;linarith only[e1,e3,e5,lm,Q,a7,K];linarith only[e1,e8,e2,f0,e0,e9,um,Q,a5,y,D,V,l,J,j,K];obtain N|N:=h.byR74 1024;linarith only[e1,e5,high.eq,high.w2,Q,J,W,N];linarith only[e8,e2,e0,g0,h.pay.floor,ie,high.eq,Q,a5,y,D,V,l,J,W,b9,N];linarith only[e6,e7,e1,e3,e5,e2,e0,g0,h.pay.floor,av,lm,high.eq,high.w2,Q,a5,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e6,e7,e1,e8,e2,f0,e0,e9,ut,av,cm,lm,la,high.eq,high.w2,a5,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
