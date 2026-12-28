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
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCgr:MixRules62 .skip 32 ⟨4116344785,3592618437,-3916348565,847840659,2351307656,-3199132315,-1033428264,12787133,340732664,3033298125,67491961,71315355,-884091833,100,731906,81689294,70678037⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c5:=h.q.hc
  have c6:=h.cz
  have c7:=h.bi
  have c8:=h.q.hL
  have c9:=h.q.hX
  have d0:=h.q.hv.1
  have d1:=h.q.he.1
  have d2:=h.q.hr
  have d3:=h.q.hv.2
  have d4:=h.pay.pole.1
  have d5:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨J,K,a7,b7⟩|⟨J,K⟩|⟨J,K⟩|⟨J,K⟩|⟨J,K⟩
  ·linarith only[c5,h.q.hi,c7,h.so,c6,d5,d4,un,ue,yn,ezr,erz,J,K,a7,b7]
  ·rcases h.noGPay with N|⟨N,l⟩|N
   ·rcases h.ucJ with ⟨D,U⟩|⟨D,U⟩|⟨D,U,j,O⟩|⟨D,U,j,O⟩|⟨D,U,j,O⟩|⟨D,U,j,O⟩|⟨D,U,j,O⟩
    ·rcases h.cash67 with F|⟨F,a0⟩;linarith only[D,F];linarith only[c5,c8,c9,d1,d0,d2,c7,c6,d5,av,yn,ezr,erz,J,K,N,a0]
    ·linarith only[c5,c8,c9,d0,d3,h.so,c6,h.limit,d5,ut,ay,ez,J,K,N,D,U]
    ·rcases h.ucM with F|F|F|F|⟨F,a0⟩|F|F|F;linarith only[D,F];linarith only[U,F];linarith only[c5,c8,c9,d1,d0,d2,c7,c6,ut,yn,erz,J,K,D,j,O,F];obtain I|I:=step53 a 10;obtain S|S:=ubS (ubj a) (by decide) 4;obtain V|V:=step53 r 3;obtain a3|a3:=h.byR74 1;linarith only[c5,c8,c9,d1,d0,d3,c7,c6,h.limit,ut,ay,erz,J,K,D,F,a3];linarith only[d1,V,a3];linarith only[c5,c8,c9,d1,d0,d3,c7,c6,ut,ay,erz,J,K,D,F,S,V];linarith only[c5,c8,c9,d1,d0,c7,c6,h.oddLimit,ut,ez,erz,J,K,D,F,I,S];linarith only[c5,c8,c9,d1,d0,c7,c6,h.limit,d5,ut,ay,erz,J,K,D,F,I];linarith only[c5,c8,c9,d1,d0,d3,c7,c6,h.limit,d4,un,ay,ezr,erz,J,K,F];linarith only[c5,c8,c9,d1,d0,d3,d2,c7,c6,ut,yn,erz,J,K,D,j,F];linarith only[c5,c8,c9,d1,d0,d3,d2,c7,c6,h.limit,ut,ay,erz,J,K,D,F];linarith only[c5,c8,c9,d1,d0,d3,d2,c7,c6,h.limit,ut,ay,erz,J,K,D,F]
    ·rcases h.zero66 with F|F|F|F;linarith only[D,F];linarith only[U,F];rcases h.ucM with I|I|I|I|⟨I,a4⟩|I|I|I;linarith only[D,I];linarith only[U,I];linarith only[c5,c8,c9,d2,c7,c6,ut,yn,ezr,erz,J,K,N,D,O,F,I];linarith only[c5,c8,c9,d1,d3,c7,c6,h.limit,ut,ay,erz,hz.hw,J,K,D,O,I];linarith only[c5,c8,c9,d1,d0,d3,d2,c7,c6,h.limit,ut,ay,erz,J,K,D,a4];linarith only[c5,c8,c9,d1,d0,d3,d2,c7,c6,ut,ay,erz,J,K,D,O,I];linarith only[c5,c8,c9,d1,d0,d3,d2,c7,c6,h.limit,ut,ay,erz,J,K,D,I];linarith only[c5,c8,c9,d1,d0,d3,d2,c7,c6,h.limit,ut,ay,erz,J,K,D,I];linarith only[c5,c8,c9,d3,c7,c6,ut,ay,ez,erz,J,K,N,D,j,O,F]
    ·linarith only[c5,c8,c9,d1,d0,d2,c7,c6,ut,yn,ez,erz,J,K,D,j,O]
    ·rcases h.zero66 with F|F|F|F
     ·linarith only[D,F]
     ·linarith only[U,F]
     ·rcases h.vCases with I|⟨I,a4,b8,b9,c0,c1⟩
      ·rcases h.ufO D U with ⟨S,alignedPay⟩|⟨⟨S,a9⟩,alignedPay⟩|⟨S,alignedPay⟩|⟨S,alignedPay⟩|⟨S,alignedPay⟩;rcases alignedPay with V|V;linarith only[c5,c8,c9,d2,c7,c6,ut,yn,erz,J,K,N,D,O,F,I,V];linarith only[c5,c8,c9,d1,d0,c7,c6,h.limit,ut,ay,ez,erz,J,K,D,O,V];rcases alignedPay with V|⟨V,b4⟩;linarith only[c5,c8,c9,d2,c7,c6,ut,yn,erz,J,K,N,D,O,F,I,V];linarith only[c5,c8,c9,d1,d0,d2,c7,c6,h.limit,ut,ay,ez,erz,J,K,D,b4];linarith only[c5,c8,c9,d1,d0,d2,c7,c6,ut,ay,ez,erz,J,K,D,O,S];rcases alignedPay with V|V;linarith only[c5,c8,c9,d2,c7,c6,ut,yn,erz,J,K,N,D,O,F,I,V];linarith only[c5,c8,c9,d1,d0,d2,c7,c6,h.limit,ut,ay,ez,erz,J,K,D,V];rcases alignedPay with V|V;linarith only[c5,c8,c9,d2,c7,c6,ut,yn,erz,J,K,N,D,O,F,I,V];linarith only[c5,c8,c9,d1,d0,d2,c7,c6,h.limit,ut,ay,ez,erz,J,K,D,V]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
       linarith only[d1,d3,J,N,j,I,vr,vw]
     ·linarith only[c5,c8,c9,d3,c7,c6,ut,ay,ez,erz,J,K,N,D,j,O,F]
    ·rcases h.zero66 with F|F|F|F
     ·linarith only[D,F]
     ·linarith only[U,F]
     ·rcases h.vCases with I|⟨I,a4,b8,b9,c0,c1⟩
      ·rcases h.ufO D U with ⟨S,alignedPay⟩|⟨⟨S,a9⟩,alignedPay⟩|⟨S,alignedPay⟩|⟨S,alignedPay⟩|⟨S,alignedPay⟩;rcases alignedPay with V|V;linarith only[c5,c8,c9,d2,c7,c6,ut,yn,erz,J,K,N,D,O,F,I,V];linarith only[c5,c8,c9,d1,d0,c7,c6,h.limit,ut,ay,ez,erz,J,K,D,O,V];rcases alignedPay with V|⟨V,b4⟩;linarith only[c5,c8,c9,d2,c7,c6,ut,yn,erz,J,K,N,D,O,F,I,V];linarith only[c5,c8,c9,d2,c7,c6,h.limit,ut,ay,ez,erz,J,K,D,F,I,V];linarith only[c5,c8,c9,d1,d0,d2,c7,c6,ut,ay,ez,erz,J,K,D,O,S];rcases alignedPay with V|V;linarith only[c5,c8,c9,d2,c7,c6,ut,yn,erz,J,K,N,D,O,F,I,V];linarith only[c5,c8,c9,d1,d0,d2,c7,c6,h.limit,ut,ay,ez,erz,J,K,D,V];rcases alignedPay with V|V;linarith only[c5,c8,c9,d2,c7,c6,ut,yn,erz,J,K,N,D,O,F,I,V];linarith only[c5,c8,c9,d1,d0,d2,c7,c6,h.limit,ut,ay,ez,erz,J,K,D,V]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
       linarith only[d1,d3,J,N,j,I,vr,vw]
     ·linarith only[c5,c8,c9,d3,c7,c6,ut,ay,ez,erz,J,K,N,D,j,O,F]
   ·rcases h.cash67 with D|⟨D,U⟩;linarith only[N,D];linarith only[c5,c8,c9,d1,d0,d2,c7,c6,d5,h.pay.floor,av,yn,ezr,erz,J,K,U]
   ·rcases h.ucJ with ⟨D,U⟩|⟨D,U⟩|⟨D,U,j,O⟩|⟨D,U,j,O⟩|⟨D,U,j,O⟩|⟨D,U,j,O⟩|⟨D,U,j,O⟩
    ·rcases h.cash67 with F|⟨F,a0⟩;linarith only[D,F];linarith only[c5,c8,c9,d1,d0,d3,c7,c6,av,yn,ezr,erz,az,J,K,N,a0]
    ·linarith only[c5,c8,c9,h.q.hi,c7,c6,h.limit,d4,un,uv,ay,ez,ezr,J,K,N,U]
    ·rcases h.ucM with F|F|F|F|⟨F,a0⟩|F|F|F;linarith only[D,F];linarith only[U,F];linarith only[c5,c8,c9,d1,d0,d2,c7,c6,ut,yn,erz,J,K,D,j,O,F];obtain I|I:=step53 a 10;obtain S|S:=ubS (ubj a) (by decide) 4;obtain V|V:=step53 r 3;obtain a3|a3:=h.byR74 1;linarith only[c5,c8,c9,d1,d0,d3,c7,c6,h.limit,ut,ay,erz,J,K,D,F,a3];linarith only[d1,V,a3];linarith only[c5,c8,c9,d1,d0,c7,c6,ut,ay,ez,erz,J,K,D,F,S,V];linarith only[c5,c8,c9,d1,d0,c7,c6,h.limit,ut,ez,erz,J,K,D,F,I,S];linarith only[c5,c8,c9,d1,d0,c7,c6,h.limit,d5,ut,ay,erz,J,K,D,F,I];linarith only[c5,c8,c9,d1,d0,d3,c7,c6,h.limit,d4,un,ay,ezr,erz,J,K,F];linarith only[c5,c8,c9,d1,d0,d3,d2,c7,c6,ut,yn,erz,J,K,D,j,F];linarith only[c5,c8,c9,d1,d0,d3,d2,c7,c6,h.limit,ut,ay,erz,J,K,D,F];linarith only[c5,c8,c9,d1,d0,d3,d2,c7,c6,h.limit,ut,ay,erz,J,K,D,F]
    ·rcases h.zero66 with F|F|F|F;linarith only[D,F];linarith only[U,F];rcases h.ucM with I|I|I|I|⟨I,a4⟩|I|I|I;linarith only[D,I];linarith only[U,I];rcases h.zero67 with S|S|S|⟨S,a9⟩|S|S|S;linarith only[D,S];linarith only[U,S];linarith only[c5,c8,c9,d1,d2,c7,c6,ut,yn,erz,hz.hw,J,K,D,O,I,S];linarith only[c5,c8,c9,d0,d2,c7,c6,ut,yn,erz,J,K,D,O,F,I,a9];linarith only[c5,c8,c9,d0,d2,c7,c6,ut,yn,erz,J,K,D,O,F,I,S];linarith only[c5,c8,c9,d0,d2,c7,c6,ut,yn,erz,J,K,D,O,F,I,S];linarith only[c5,c8,c9,d0,d2,c7,c6,ut,yn,erz,J,K,D,O,F,I,S];linarith only[c5,c8,c9,d1,d3,c7,c6,h.limit,ut,ay,erz,hz.hw,J,K,D,O,I];linarith only[c5,c8,c9,d1,d0,d3,d2,c7,c6,h.limit,ut,ay,erz,J,K,D,a4];linarith only[c5,c8,c9,d1,d0,d3,d2,c7,c6,ut,ay,erz,J,K,D,O,I];linarith only[c5,c8,c9,d1,d0,d3,d2,c7,c6,h.limit,ut,ay,erz,J,K,D,I];linarith only[c5,c8,c9,d1,d0,d3,d2,c7,c6,h.limit,ut,ay,erz,J,K,D,I];linarith only[c5,c8,c9,h.q.he.2,h.q.hi,d0,c7,c6,d4,un,ay,ezr,erz,J,K,O,F]
    ·linarith only[c5,c8,c9,d1,d0,d2,c7,c6,ut,yn,ez,erz,J,K,D,j,O]
    ·rcases h.ufO D U with ⟨F,alignedPay⟩|⟨⟨F,a0⟩,alignedPay⟩|⟨F,alignedPay⟩|⟨F,alignedPay⟩|⟨F,alignedPay⟩;rcases alignedPay with I|I;linarith only[c5,c8,c9,d1,d0,d2,c7,c6,ut,yn,erz,J,K,D,O,F,I];linarith only[c5,c8,c9,d1,d0,c7,c6,h.limit,ut,ay,ez,erz,J,K,D,O,I];rcases alignedPay with I|⟨I,a4⟩;linarith only[c5,c8,c9,d0,d2,c7,c6,ut,yn,ezr,erz,J,K,D,F,a0,I];linarith only[c5,c8,c9,d1,d0,d3,c7,c6,h.limit,d4,un,ay,ezr,erz,J,K,I];linarith only[c5,c8,c9,d1,d0,d3,c7,c6,d4,ut,ay,ezr,erz,J,K,O,F];rcases alignedPay with I|I;linarith only[c5,c8,c9,d0,d2,c7,c6,re,ut,yn,erz,J,K,D,O,F,I];linarith only[c5,c8,c9,d1,d0,d3,c7,c6,h.limit,d4,ut,ay,ezr,erz,J,K,I];rcases alignedPay with I|I;linarith only[c5,c8,c9,d0,d2,c7,c6,re,ut,yn,erz,J,K,D,O,F,I];linarith only[c5,c8,c9,d1,d0,d3,d2,c7,c6,h.limit,ut,ay,erz,J,K,D,I]
    ·rcases h.ufO D U with ⟨F,alignedPay⟩|⟨⟨F,a0⟩,alignedPay⟩|⟨F,alignedPay⟩|⟨F,alignedPay⟩|⟨F,alignedPay⟩;rcases alignedPay with I|I;linarith only[c5,c8,c9,d1,d0,d2,c7,c6,ut,yn,erz,J,K,D,O,F,I];linarith only[c5,c8,c9,d1,d0,c7,c6,h.limit,ut,ay,ez,erz,J,K,D,O,I];rcases alignedPay with I|⟨I,a4⟩;linarith only[c5,c8,c9,d0,d2,c7,c6,ut,yn,ezr,erz,J,K,D,O,a0,I];linarith only[c5,c8,c9,d1,d0,d3,c7,c6,h.limit,d4,un,ay,ezr,erz,J,K,I];linarith only[c5,c8,c9,d1,d0,d3,c7,c6,d4,ut,ay,ezr,erz,J,K,O,F];rcases alignedPay with I|I;linarith only[c5,c8,c9,d0,d2,c7,c6,re,ut,yn,erz,J,K,D,O,F,I];linarith only[c5,c8,c9,d1,d0,d3,c7,c6,h.limit,d4,ut,ay,ezr,erz,J,K,I];rcases alignedPay with I|I;linarith only[c5,c8,c9,d0,d2,c7,c6,re,ut,yn,erz,J,K,D,O,F,I];linarith only[c5,c8,c9,d1,d0,d3,d2,c7,c6,h.limit,ut,ay,erz,J,K,D,I]
  ·rcases h.fix with N|⟨N,l,a1⟩;rcases h.noGPay with D|⟨D,U⟩|D;linarith only[c5,c8,c9,d1,d0,d3,c7,c6,d5,ut,ay,erz,az,J,K,N,D];linarith only[N,D];linarith only[c5,c8,c9,d1,d0,d3,h.q.ha,c7,c6,ut,yn,erz,az,J,K,N,D];rcases h.cash67 with D|⟨D,U⟩;linarith only[N,D];linarith only[c5,c8,c9,d1,d0,d3,d2,c7,c6,h.pay.floor,av,yn,ezr,erz,J,K,U]
  ·rcases h.fix with N|⟨N,l,a1⟩;linarith only[c5,c8,c9,d1,d0,d3,c7,c6,h.pay.floor,ut,ay,rb,erz,az,J,K,N];linarith only[c5,c8,c9,d1,d0,d3,d2,h.q.ha,c7,c6,h.pay.floor,yn,ezr,erz,J,K,a1]
  ·linarith only[c5,c8,c9,h.q.he.2,h.q.hi,c7,h.so,c6,d5,ut,uk,yn,ez,kwz,J,K]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c5:=h.q.hL
  have c6:=h.q.hi
  have c9:=h.pay.pos
  have d0:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨J,K⟩|⟨J,K⟩|⟨J,K,a7⟩|⟨J,K,a7⟩|⟨J,K⟩;rcases hf with N|N;linarith only[c5,h.q.hX,h.q.he.2,c6,h.q.hv.2,h.bi,h.so,h.cz,c9,d0,uv,uk,yn,cm,hg,K,N];linarith only[c5,h.q.hX,h.q.he.2,c6,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,c9,d0,av,yn,cm,hg,J,K,N];rcases h.far1 hg more J with N|N;linarith only[c5,c6,h.b0,h.so,h.cz,c9,ut,uv,av,ay,cm,hg,ie,gr,her,J,K,N];linarith only[c5,h.q.hX,h.q.he.2,c6,h.q.hv.2,h.b0,h.so,h.cz,c9,d0,uv,yn,cm,gr,J,K,N];linarith only[c5,h.q.hX,c6,h.bi,h.cz,c9,ut,uv,av,ay,cm,hg,ie,ef,gr,her,J,a7];linarith only[c5,h.q.hX,c6,h.q.hv.2,h.bi,h.cz,d0,h.pay.floor,uv,av,yn,cm,ie,gr,her,hw,J,a7];linarith only[c5,h.q.hX,c6,h.q.hv.2,h.bi,h.cz,d0,h.pay.floor,uv,av,yn,cm,ie,gr,her,hw,J,K]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c5:=h.q.hi
  have c8:=h.pay.pos
  have c9:=h.pay.pole.1
  have d0:=h.q.hc
  have d1:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain W|W:=h.step hg
  ·specialize eqn W
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨Q,B⟩|⟨Q,B,o,a2⟩|⟨Q,B,o,a2⟩|⟨Q,B,o⟩;rcases nu with N|N;linarith only[d0,d1,c5,h.q.hv.1,h.q.ha,h.so,h.cz,c8,c9,av,yn,hg,hk,hs,hL,hX,Q,B,N];linarith only[d0,d1,c5,h.bi,h.so,h.cz,c8,c9,un,uv,yn,hg,hs,hL,hX,Q,B,N];rcases nu with N|N;linarith only[d0,d1,c5,h.q.hv.1,h.q.ha,h.so,h.cz,c8,c9,av,yn,hg,hk,hs,Q,B,o,a2,N];linarith only[d0,d1,c5,h.bi,h.so,h.cz,c8,c9,un,uv,yn,hg,hs,Q,B,o,a2,N];rcases nu with N|N;linarith only[d0,d1,c5,h.q.hv.1,h.q.ha,h.so,h.cz,c8,c9,av,yn,hg,hk,hs,Q,B,o,a2,N];linarith only[d0,d1,c5,h.bi,h.so,h.cz,c8,c9,un,uv,yn,hg,hs,Q,B,o,a2,N];linarith only[d0,c5,h.bi,h.so,h.cz,c8,c9,re,un,ur,yn,hs,rv,W,Q,B,o]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with N|N;linarith only[d1,c5,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,c8,c9,av,yn,cm,hs,hL,hX,xmu,W,y,N];linarith only[c5,h.bi,h.so,h.cz,c8,ut,av,ur,ue,yn,ay,cm,hs,rv,lmu,xmu,W,y,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c5:=h.cz
  have c6:=h.q.hc
  have c7:=h.q.hL
  have c8:=h.q.hX
  have c9:=h.q.hv.1
  have d0:=h.bi
  have d1:=h.so
  have d2:=h.q.hi
  have d3:=h.b0
  have d4:=h.pay.pos
  have d5:=h.q.he.2
  have d6:=h.pay.pole.1
  have d7:=h.q.he.1
  have d8:=h.q.ha
  have d9:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with W|⟨W,a5⟩|⟨W,a5⟩|⟨W,a5⟩
  ·have extra:=mainY W
   simp only[Main,ubq,skipSpec] at extra
   specialize one W
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨Q,B,o,a2⟩|⟨Q,B,o⟩|⟨Q,B,o⟩|⟨Q,B⟩|⟨Q,B,o,a2⟩|⟨Q,B,o⟩|⟨Q,B,o,_⟩|⟨Q,B⟩
   ·linarith only[c9,d9,d8,d3,d1,hg,hw,high.eq,Q]
   ·linarith only[c9,d9,d8,d3,d1,hg,hw,high.eq,Q]
   ·linarith only[c6,c8,c9,d3,d1,c5,d4,d6,av,yn,hg,ie,la,hw,high.eq,Q,B,o]
   ·obtain N|N:=h.byR74 14;obtain D|D:=step53 r 28;linarith only[c9,d9,d8,d3,d1,hg,high.eq,Q,D];rcases h.uCases with F|⟨F,a0,a6,b1,a8⟩;linarith only[c6,c7,c8,d2,d3,c5,d4,d6,yn,ya,hg,la,high.eq,Q,B,N,D,F];linarith only[d5,c9,d9,d3,d1,hg,high.eq,Q,N,a6];linarith only[c6,c7,c8,d7,d2,d3,d1,c5,d4,ut,av,ay,ie,high.eq,W,Q,B,N]
   ·obtain N|N:=step53 r 25;linarith only[c6,c9,d3,d1,c5,d4,d6,un,av,yn,hg,la,high.eq,Q,B,o,a2,N];rcases h.vCases with D|⟨D,U,j,O,b5,b2⟩;rcases h.uCases with F|⟨F,a0,a6,b1,a8⟩;obtain I|I:=h.byR74 12;linarith only[d5,N,I];obtain S|S:=step53 a 0;linarith only[c6,d2,d0,c5,d4,d6,yn,high.eq,W,Q,B,o,a2,N,D,F,I,S];linarith only[c6,d2,c9,d3,d1,c5,d4,d6,yn,hg,high.eq,Q,B,o,a2,F,I,S];linarith only[c6,d5,d2,c9,d3,d1,c5,d4,um,ay,hg,high.eq,Q,B,o,a2,a0,a6];linarith only[c6,d5,d2,d3,d1,c5,d4,d6,yn,hg,high.eq,Q,B,o,a2,D,U,b2]
   ·obtain N|N:=step53 r 22;obtain D|D:=h.byR74 10;linarith only[d5,c9,d9,d8,d3,d1,hg,high.eq,Q,D];linarith only[c9,d8,d3,d1,hg,ie,high.eq,Q,N,D];rcases h.vCases with D|⟨D,U,j,O,b5,b2⟩;rcases h.uCases with F|⟨F,a0,a6,b1,a8⟩;linarith only[c6,c7,d5,d2,d3,d1,c5,d4,d6,yn,W,Q,B,o,N,D,F];linarith only[c6,c7,d5,d2,c9,d3,d1,c5,d4,um,ay,hg,high.eq,Q,B,o,a0,a6];linarith only[c6,c7,d5,d2,d3,d1,c5,d4,d6,yn,hg,high.eq,Q,B,o,D,U,b2]
   ·clear * - Q extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se W Q with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨N,l⟩|⟨N,l,a1,s⟩|⟨N,l,a1,s⟩|⟨N,l,a1,s,b3⟩|⟨N,l,a1,s,b3⟩;rcases h.cash67 with D|⟨D,U⟩;linarith only[N,D];rcases h.vCases with F|⟨F,a0,a6,b1,a8,b6⟩;obtain I|I:=h.byR74 10;obtain S|S:=h.byT74 30;linarith only[c6,c7,c8,d5,c9,d8,d0,c5,av,yn,hg,high.eq,high.w2,Q,y7,U,I,S];linarith only[c6,c7,c8,d5,c9,d9,d0,c5,h.pay.floor,av,yn,high.eq,high.w2,W,Q,y7,I,S];rcases h.uCases with S|⟨S,a9,c2,c3,c4⟩;obtain V|V:=h.byT74 26;linarith only[c6,c7,c8,d7,d2,d0,c5,ay,lm,high.eq,W,Q,y7,U,F,I,S,V];obtain a3|a3:=step53 k 34;linarith only[c6,c7,c8,c9,d0,c5,h.pay.floor,ay,ie,high.eq,high.w5,W,Q,y7,U,I,S,a3];linarith only[c6,c7,c8,d7,d2,d0,c5,h.pay.floor,yn,high.eq,W,eq7,y7,U,F,I,S,a3];obtain V|V:=h.byR74 11;linarith only[c6,c7,c8,d0,c5,h.pay.floor,um,ay,ie,lm,high.eq,W,Q,y7,U,F,c2,V];linarith only[c6,c7,c8,d7,d0,c5,h.pay.floor,um,ay,ie,high.eq,high.w5,W,Q,y7,U,F,V];linarith only[N,a8];obtain D|D:=step53 p 213;linarith only[c6,c7,c8,d5,c9,d0,c5,ut,yn,ie,high.eq,W,Q,y7,N,l,s,D];rcases h.vCases with F|⟨F,a0,a6,b1,a8,b6⟩;obtain I|I:=step53 e 0;linarith only[c6,c7,c8,d2,d8,d0,c5,ut,yn,high.eq,W,Q,y7,N,l,s,F,I];obtain S|S:=step53 k 34;linarith only[c6,c7,c8,c9,d0,c5,ut,yn,high.eq,high.w2,W,Q,y7,N,a1,D,I,S];linarith only[c6,c7,c8,d8,d0,c5,ut,yn,high.eq,W,Q,y7,N,a1,s,F,I,S];linarith only[c6,c7,c8,d5,d2,d0,c5,d6,yn,high.eq,high.w2,W,Q,y7,s,F,a0,b6];rcases h.vCases with D|⟨D,U,j,O,b5,b2⟩;linarith only[c6,c7,c8,d5,d0,c5,ut,ay,lm,high.eq,high.w5,W,Q,y7,N,l,s,D];linarith only[d5,d2,high.w2,a1,D,U];linarith only[c6,c7,c8,d7,c9,d0,c5,ut,ay,ie,lm,high.eq,W,Q,y7,N,l,s];linarith only[c6,c7,c8,d7,c9,d0,c5,ut,ay,ie,lm,high.eq,W,Q,y7,N,l,s]
    ·rcases h.ubv high with ⟨N,l⟩|⟨N,l,a1,s⟩|⟨N,l,a1,s⟩|⟨N,l,a1,s,b3⟩|⟨N,l,a1,s,b3⟩;rcases h.cash67 with D|⟨D,U⟩;linarith only[N,D];linarith only[c6,c7,c8,d2,d0,c5,h.pay.floor,uv,av,ay,ie,lm,high.eq,high.w2,W,B,ge8,U];linarith only[c6,c7,c8,c9,d0,c5,ut,yn,lm,high.eq,high.w2,W,B,ge8,N,l,a1,s];linarith only[c6,c7,c8,d5,d0,c5,ut,uv,ay,ie,high.eq,high.w2,high.w5,W,B,ge8,N,s];linarith only[c6,c7,c8,d7,c9,d0,c5,ut,ay,ie,lm,high.eq,W,B,ge8,N,l,s];linarith only[c6,c7,c8,d7,c9,d0,c5,ut,ay,ie,lm,high.eq,W,B,ge8,N,l,s]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[c7,c8,d2,c9,d0,d1,c5,d4,d6,av,yn,lm,la,high.eq,high.w2,W,a5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 W with N|⟨N,l,a1⟩|N;linarith only[c7,c8,d7,d2,c9,d3,d1,c5,d4,d6,av,yn,la,high.eq,W,a5,y,N];linarith only[d2,c9,d0,d1,c5,d4,d6,un,av,yn,lm,high.w2,W,a5,y,N,l,a1];linarith only[c7,c8,d9,d0,c5,h.pay.floor,ut,uv,av,ay,ie,lm,high.eq,high.w2,W,a5,y,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[c7,c8,d2,c9,d0,d1,c5,d4,d6,av,yn,cm,lm,la,high.eq,high.w2,a5,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
