import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uiD
section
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
theorem uBYc:EvenRules53 64 ⟨22415780,6206914,-25238053,7206393,5413234,-12619027,-7198870,892993,1778479,10823149,0,5000000000,206,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.hc
  have e0:=h.bi
  have e1:=h.pay.pole.1
  have e2:=h.so
  have e3:=h.q.he.2
  have e4:=h.q.hv.1
  have e5:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with D|D|D
  ·rcases h.ucJ with ⟨J,S⟩|⟨J,S⟩|⟨J,S,a2,b2⟩|⟨J,S,a2,b2⟩|⟨J,S,a2,b2⟩|⟨J,S,a2,b2⟩|⟨J,S,a2,b2⟩
   ·linarith only[d9,e4,e0,e2,re,yn,ez,ezr,erz,D,J]
   ·obtain F|F:=step53 r 0;obtain I|I:=step53 k (-1);linarith only[d9,h.q.he.1,e4,h.q.hr,e2,e1,ut,ay,ez,D,S,I];linarith only[d9,h.q.hi,e0,e1,re,un,yn,ezr,D,F,I];obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[d9,e0,e1,un,ay,ez,ezr,erz,D,S,F,I];obtain K|K:=step53 e 0;linarith only[d9,e5,e0,e2,e1,un,ezr,D,F,I,K];linarith only[d9,e4,e0,e1,ut,ay,ez,erz,D,S,I,K]
   ·obtain F|F:=step53 k 0
    ·linarith only[d9,e4,e0,e2,e1,ut,ay,ez,D,S,a2,F]
    ·rcases h.vCases with I|⟨I,B,a5,a7,c6,c1⟩
     ·obtain K|K:=h.byR74 0;linarith only[e3,D,S,a2,K];obtain N|N:=ubS (ubj a) (by decide) 1;linarith only[d9,e0,e1,ut,ay,az,D,a2,F,I,K,N];linarith only[d9,e3,e0,e2,e1,ut,ez,erz,F,I,N]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      linarith only[d9,e5,e0,e1,yn,kz,I,c1,ve,vr,vw]
   ·obtain F|F:=step53 k 0
    ·linarith only[d9,e4,e0,e2,e1,ut,ay,ez,D,S,a2,F]
    ·rcases h.vCases with I|⟨I,B,a5,a7,c6,c1⟩
     ·obtain K|K:=h.byR74 0;linarith only[e3,D,S,a2,K];obtain N|N:=ubS (ubj a) (by decide) 1;linarith only[d9,e0,e1,ut,ay,az,D,a2,F,I,K,N];linarith only[d9,e3,e0,e2,e1,ut,ez,erz,F,I,N]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      linarith only[d9,e5,e0,e1,yn,kz,I,c1,ve,vr,vw]
   ·obtain F|F:=step53 k 0
    ·linarith only[d9,e4,e0,e2,e1,ut,ay,ez,D,S,a2,F]
    ·rcases h.vCases with I|⟨I,B,a5,a7,c6,c1⟩
     ·obtain K|K:=h.byR74 0;linarith only[e3,D,S,a2,K];obtain N|N:=ubS (ubj a) (by decide) 1;linarith only[d9,e0,e1,ut,ay,az,D,a2,F,I,K,N];linarith only[d9,e3,e0,e2,e1,ut,ez,erz,F,I,N]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      linarith only[d9,e5,e0,e1,yn,kz,I,c1,ve,vr,vw]
   ·obtain F|F:=step53 k 0
    ·linarith only[d9,e4,e0,e2,e1,ut,ay,ez,D,S,a2,F]
    ·rcases h.vCases with I|⟨I,B,a5,a7,c6,c1⟩
     ·obtain K|K:=h.byR74 0;linarith only[e3,D,S,a2,K];obtain N|N:=ubS (ubj a) (by decide) 1;linarith only[d9,e0,e1,ut,ay,az,D,a2,F,I,K,N];linarith only[d9,e3,e0,e2,e1,ut,ez,erz,F,I,N]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      linarith only[d9,e5,e0,e1,yn,kz,I,c1,ve,vr,vw]
   ·obtain F|F:=step53 k 0
    ·linarith only[d9,e4,e0,e2,e1,ut,ay,ez,D,S,a2,F]
    ·rcases h.vCases with I|⟨I,B,a5,a7,c6,c1⟩
     ·obtain K|K:=h.byR74 0;linarith only[e3,D,S,a2,K];obtain N|N:=ubS (ubj a) (by decide) 1;linarith only[d9,e0,e1,ut,ay,az,D,a2,F,I,K,N];linarith only[d9,e3,e0,e2,e1,ut,ez,erz,F,I,N]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      linarith only[d9,e5,e0,e1,yn,kz,I,c1,ve,vr,vw]
  ·linarith only[d9,h.q.he.1,e4,e5,e0,un,ut,yn,ay,erz,az,D]
  ·linarith only[d9,e3,e4,e0,e2,un,ut,yn,ez,kwz,D]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.hc
  have e0:=h.bi
  have e1:=h.q.hv.2
  have e2:=h.q.he.2
  have e5:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain D|D:=step53 k 2;rcases h.vCases with J|⟨J,S,a2,b2,c7,c8⟩;obtain F|F:=ubV hb0 (by decide) 0;obtain I|I:=step53 w 1;obtain K|K:=step53 k (-1);linarith only[d9,h.q.hv.1,e1,e0,h.so,re,un,ut,yn,hg,ie,K];obtain N|N:=step53 b 0;linarith only[d9,h.q.hi,h.so,re,un,ut,yn,hg,hw,J,K,N];linarith only[d9,e0,re,un,ut,yn,hg,ie,J,I,K,N];linarith only[d9,e2,h.q.hv.1,e1,e0,h.so,un,ut,yn,hg,F,I];linarith only[h.q.hv.1,e1,hw,D,F];obtain F|F:=ubV hb0 (by decide) 0;obtain I|I:=step53 w (-1);obtain K|K:=step53 k 1;obtain N|N:=ubV hb0 (by decide) (-1);linarith only[d9,e2,e1,e0,h.so,e5,un,uk,yn,hg,J,N];linarith only[a2,b2,K,N];linarith only[d9,e2,h.q.hi,e0,e5,yn,hg,J,a2,c8,I,K];obtain K|K:=h.byR74 0;linarith only[e2,b2,F,I,K];linarith only[d9,e1,e0,h.so,e5,yn,hg,ie,D,J,c8,K];linarith only[e1,hw,D,J,F];obtain J|J:=h.byR74 0;obtain F|F:=ubV hb0 (by decide) 0;linarith only[d9,e2,h.q.hi,e0,un,ut,uv,yn,hg,D,J,F];linarith only[d9,e2,e1,e0,un,ut,uv,yn,hg,hw,J,F];obtain F|F:=step53 k 3;rcases h.vCases with I|⟨I,B,a5,a7,c6,c1⟩;linarith only[d9,e2,e1,e0,h.so,un,ut,yn,hg,hw,D,I];obtain K|K:=ubV hb0 (by decide) 0;linarith only[d9,e2,h.q.hi,e0,e5,yn,hg,D,I,a7,c1,K];linarith only[e1,hw,F,I,K];obtain I|I:=h.byR74 1;obtain K|K:=ubV hb0 (by decide) 0;linarith only[d9,e2,h.q.hi,e0,un,ut,uv,yn,hg,F,I,K];linarith only[d9,e2,e1,e0,un,ut,uv,yn,hg,hw,I,K];obtain K|K:=step53 k 4;rcases h.vCases with N|⟨N,b7,c9,d1,d8,d5⟩;linarith only[d9,e2,e1,e0,h.so,un,ut,yn,hg,hw,F,N];linarith only[d9,h.q.hi,e0,e5,yn,hg,ie,I,K,N,d1,d5];obtain N|N:=h.byR74 2;linarith only[d9,e2,e1,e0,un,ut,uv,yn,hg,hw,K,N];linarith only[d9,e1,e0,h.so,un,ut,uv,yn,hg,ie,hw,N]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.pay.pole.1
  have e0:=h.q.hv.2
  have e1:=h.bi
  have e2:=h.so
  have e3:=h.q.he.2
  have e4:=h.q.hv.1
  have e5:=h.q.hc
  have e6:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with D|⟨D,a0,b4,b3,c2,c3⟩
  ·rcases h.ubv high.toHigh53 with ⟨J,S⟩|⟨J,S,a2,b2⟩|⟨J,S,a2,b2⟩|⟨J,S,a2,b2,c7⟩|⟨J,S,a2,b2,c7⟩
   ·linarith only[e0,e1,e2,av,yn,cm,hg,ie,lm,la,high.eq,D,J]
   ·obtain F|F:=ubV hb0 (by decide) 2;obtain I|I:=step53 r 51;linarith only[e4,e0,e1,d9,ut,yn,cm,hg,ie,la,high.eq,F,I];rcases h.bucket hg with K|⟨K,a9⟩|⟨K,a9⟩|⟨K,a9⟩;obtain N|N:=h.byR74 25;linarith only[e3,I,N];linarith only[e5,e0,e1,e2,d9,ut,ay,ie,high.eq,D,F,K,N];linarith only[e4,e0,e2,d9,ut,yn,ie,la,hw,high.eq,F,K,a9];linarith only[e4,e0,h.q.ha,h.b0,e2,hw,high.eq,F,K];linarith only[e4,e0,h.q.ha,h.b0,e2,hw,high.eq,F,K];rcases h.bucket hg with I|⟨I,B⟩|⟨I,B⟩|⟨I,B⟩;obtain K|K:=h.byR74 20;linarith only[e3,e4,e0,h.q.ha,hg,lm,K];obtain N|N:=step53 b 0;linarith only[e5,e6,d9,ut,yn,lm,high.eq,high.w2,D,S,F,I,N];linarith only[e5,e3,e1,d9,ut,yn,high.eq,D,S,F,I,K,N];linarith only[e3,e0,e1,e2,d9,ut,yn,la,high.eq,D,S,I,B];obtain K|K:=h.byR74 63;linarith only[e3,e4,e0,h.q.ha,lm,I,K];obtain N|N:=step53 r 128;linarith only[e4,e1,d9,ut,yn,ie,lm,la,high.w2,I,B,K,N];linarith only[e3,e0,e1,e2,d9,ut,ay,high.eq,D,S,I,B,N];linarith only[e3,e0,e1,e2,d9,ut,yn,cm,la,high.eq,D,S,B]
   ·obtain F|F:=step53 b 0;obtain I|I:=step53 w 85;obtain K|K:=ubV hb0 (by decide) 2;linarith only[e3,e6,e4,h.b0,e2,hg,high.eq,a2,I,K];linarith only[e3,e6,h.q.ha,d9,ut,yn,cm,hg,high.eq,D,F,I,K];rcases h.bucket hg with K|⟨K,a9⟩|⟨K,a9⟩|⟨K,a9⟩;rcases h.ueM high.toHigh53 with ⟨N,b7⟩|N|⟨N,b7,c9,d1⟩|⟨N,b7,c9,d1⟩;linarith only[J,N];linarith only[e3,lm,high.eq,D,S,I,K,N];obtain W|W:=ubV hb0 (by decide) 2;linarith only[e5,e3,e6,e4,e2,d9,ut,ay,hg,high.eq,a2,F,W];linarith only[e5,e6,d9,ut,ay,high.eq,D,S,F,I,K,c9,W];obtain W|W:=ubS (ubj a) (by decide) 0;linarith only[ay,b7,W];obtain s|s:=h.byR74 21;linarith only[e3,hg,lm,D,S,b7,s];obtain a1|a1:=step53 k 43;obtain a3|a3:=ubV hb0 (by decide) 2;linarith only[e3,e4,h.b0,e2,hg,high.eq,S,a2,a1,a3];linarith only[e4,e0,high.w5,S,K,s,a1,a3];obtain a3|a3:=ubS (ubj a) (by decide) 1;obtain a6|a6:=ubV hb0 (by decide) 2;linarith only[e3,e6,h.b0,e2,ay,a2,I,a1,a3,a6];linarith only[e5,e6,d9,ut,ay,high.eq,D,S,F,K,s,a3,a6];obtain a6|a6:=h.byR74 22;obtain b1|b1:=ubV hb0 (by decide) 2;linarith only[e3,I,a1,a6,b1];linarith only[e5,e6,d9,ut,ya,high.eq,high.w5,D,F,K,a3,a6,b1];obtain b1|b1:=ubV hb0 (by decide) 2;linarith only[e5,e3,e6,e4,e2,d9,ut,ay,hg,high.eq,a2,F,b1];linarith only[e5,e6,d9,ut,ay,high.eq,high.w5,D,S,F,K,a6,b1];linarith only[e6,e2,d9,ut,yn,lm,la,high.eq,D,S,F,K,a9];linarith only[e6,e2,d9,ut,yn,lm,la,high.eq,D,S,F,K,a9];linarith only[e6,e2,d9,ut,yn,cm,lm,la,high.eq,D,S,F,a9];linarith only[e3,e1,D,S,F]
   ·obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[e4,ay,ie,lm,high.eq,S,F];obtain I|I:=ubV hb0 (by decide) 2;linarith only[e4,e0,e2,d9,ut,ay,cm,hg,ie,hw,high.eq,S,I];rcases h.bucket hg with K|⟨K,a9⟩|⟨K,a9⟩|⟨K,a9⟩;obtain N|N:=h.byR74 21;linarith only[e3,e4,e0,ya,hg,lm,F,N];obtain W|W:=step53 k 52;linarith only[e4,e0,ie,high.w5,I,K,N,W];obtain s|s:=ubS (ubj a) (by decide) 1;obtain a1|a1:=step53 k 53;linarith only[e4,ay,ie,lm,high.eq,I,K,N,s,a1];linarith only[e5,h.q.he.1,e1,d9,ut,ay,ie,lm,high.eq,D,F,K,a1];obtain a1|a1:=step53 e 0;linarith only[e5,e1,d9,ut,ya,ie,high.eq,high.w5,D,I,K,s,a1];obtain a3|a3:=step53 w 88;linarith only[e5,e1,d9,ut,hg,D,a2,I,N,s,a1,a3];linarith only[e5,e0,e1,d9,ut,ay,high.eq,high.w5,D,K,W,a1,a3];linarith only[e3,e0,e1,e2,d9,ut,ya,lm,high.eq,D,F,K,a9];obtain N|N:=step53 w 257;linarith only[e1,e2,d9,ut,ya,ie,high.eq,D,S,F,K,a9,N];obtain W|W:=step53 r 129;linarith only[e4,e0,ie,lm,high.eq,K,N,W];linarith only[e3,e0,e1,e2,d9,ut,ay,high.eq,high.w5,D,K,a9,W];linarith only[e3,e0,e1,e2,d9,ut,ya,cm,lm,high.eq,D,F,a9]
   ·obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[e4,ay,ie,lm,high.eq,S,F];obtain I|I:=ubV hb0 (by decide) 2;linarith only[e4,e0,e2,d9,ut,ay,cm,hg,ie,hw,high.eq,S,I];rcases h.bucket hg with K|⟨K,a9⟩|⟨K,a9⟩|⟨K,a9⟩;obtain N|N:=h.byR74 21;linarith only[e3,e4,e0,ya,hg,lm,F,N];obtain W|W:=step53 k 52;linarith only[e4,e0,ie,high.w5,I,K,N,W];obtain s|s:=ubS (ubj a) (by decide) 1;obtain a1|a1:=step53 k 53;linarith only[e4,ay,ie,lm,high.eq,I,K,N,s,a1];linarith only[e5,h.q.he.1,e1,d9,ut,ay,ie,lm,high.eq,D,F,K,a1];obtain a1|a1:=step53 e 0;linarith only[e5,e1,d9,ut,ya,ie,high.eq,high.w5,D,I,K,s,a1];obtain a3|a3:=step53 w 88;linarith only[e5,e1,d9,ut,hg,D,a2,I,N,s,a1,a3];linarith only[e5,e0,e1,d9,ut,ay,high.eq,high.w5,D,K,W,a1,a3];linarith only[e3,e0,e1,e2,d9,ut,ya,lm,high.eq,D,F,K,a9];obtain N|N:=step53 w 257;linarith only[e1,e2,d9,ut,ya,ie,high.eq,D,S,F,K,a9,N];obtain W|W:=step53 r 129;linarith only[e4,e0,ie,lm,high.eq,K,N,W];linarith only[e3,e0,e1,e2,d9,ut,ay,high.eq,high.w5,D,K,a9,W];linarith only[e3,e0,e1,e2,d9,ut,ya,cm,lm,high.eq,D,F,a9]
  ·obtain J|J:=ubV hb0 (by decide) 2;obtain F|F:=step53 w 76;linarith only[e3,e0,e1,e2,d9,yn,cm,hg,high.eq,D,a0,c3,F];linarith only[e3,e0,e1,e2,d9,yn,cm,high.eq,D,a0,c3,J,F];rcases h.bucket hg with F|⟨F,a4⟩|⟨F,a4⟩|⟨F,a4⟩;linarith only[e5,e3,e0,e1,d9,yn,high.eq,high.w2,D,a0,c3,J,F];linarith only[e3,e0,e1,e2,d9,yn,high.eq,high.w2,D,a0,c3,F,a4];obtain I|I:=h.byR74 64;linarith only[e3,e0,high.eq,high.w2,D,a0,F,I];linarith only[e6,e1,e2,d9,yn,ie,high.eq,D,a0,c3,F,a4,I];linarith only[e3,e0,e1,e2,d9,yn,cm,high.eq,high.w2,D,a0,c3,a4]

theorem uBYd:EvenRules53 64 ⟨146106668,48041644,-94501058,28304688,18946441,-21592948,-26906982,-1622633,6563435,15565055,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases h.vCases with D|⟨D,a0,b4,b3,c2,c3⟩
  ·rcases cost with J|J|J;linarith only[h.q.hc,h.q.hs,h.b0,h.bi,h.so,h.oddLimit,un,ut,erz,D,J];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.oddLimit,un,ut,erz,D,J];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.oddLimit,un,ut,D,J]
  ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
   obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,kz,D,ve,vr,vw,J];linarith only[ya,a0,J]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.hc
  have e0:=h.bi
  have e1:=h.q.he.2
  have e2:=h.q.hi
  have e3:=h.pay.pole.1
  have e4:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with D|⟨D,a0,b4,b3,c2,c3⟩;obtain J|J:=step53 k 0;linarith only[d9,e0,h.so,h.oddLimit,re,un,ut,ue,hg,hw,D,J];obtain F|F:=h.byR74 0;linarith only[d9,e1,e2,e0,h.oddLimit,un,ut,hg,hw,D,J,F];linarith only[d9,e1,e2,e0,h.so,h.oddLimit,un,ut,hg,hw,D,F];obtain J|J:=ubS (ubj a) (by decide) 0;obtain F|F:=step53 k 2;obtain I|I:=ubV hb0 (by decide) 0;obtain K|K:=step53 w (-1);obtain N|N:=step53 k 1;linarith only[d9,e1,e2,e0,e3,un,hg,D,b4,b3,J,N];linarith only[d9,e1,e2,e0,e3,un,hg,D,b4,J,K,N];obtain N|N:=h.byR74 0;linarith only[e1,b3,I,K,N];linarith only[d9,e2,e0,h.so,e3,un,hg,ie,D,J,F,N];linarith only[e4,hw,D,F,I];obtain I|I:=h.byR74 0;obtain K|K:=ubV hb0 (by decide) 0;linarith only[d9,e1,e2,e0,e3,un,hg,D,J,F,I,K];linarith only[d9,e1,e4,e0,e3,un,hg,hw,D,J,I,K];obtain K|K:=step53 k 3;obtain N|N:=ubV hb0 (by decide) 0;linarith only[d9,e1,e2,e0,e3,un,hg,D,b3,J,F,N];linarith only[e4,hw,D,K,N];obtain N|N:=h.byR74 1;obtain W|W:=ubV hb0 (by decide) 0;linarith only[d9,e1,e2,e0,e3,un,hg,D,J,K,N,W];linarith only[d9,e1,e4,e0,e3,un,hg,hw,D,J,N,W];obtain W|W:=step53 k 4;obtain s|s:=ubV hb0 (by decide) 0;linarith only[d9,e1,e2,e0,e3,un,hg,D,b3,J,K,s];linarith only[e4,hw,D,W,s];obtain s|s:=h.byR74 2;linarith only[d9,e1,e2,e0,e3,un,hg,hw,D,J,W,s];obtain a1|a1:=step53 k 5;linarith only[d9,e2,e0,e3,un,hg,ie,D,b3,J,s,a1];linarith only[d9,e1,e2,e0,h.so,e3,un,hg,hw,D,J,a1];linarith only[ya,a0,J]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.bi
  have e0:=h.q.hi
  have e1:=h.so
  have e2:=h.pay.pole.1
  have e3:=h.q.he.2
  have e4:=h.q.hc
  have e5:=h.q.hv.1
  have e6:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with D|⟨D,a0,b4,b3,c2,c3⟩;obtain J|J:=ubV hb0 (by decide) 2;obtain F|F:=ubS (ubj a) (by decide) 0;obtain I|I:=h.byR74 25;linarith only[e3,e5,e6,d9,un,ut,cm,hg,la,high.eq,J,F,I];rcases h.bucket hg with K|⟨K,a9⟩|⟨K,a9⟩|⟨K,a9⟩;linarith only[e4,h.q.he.1,e0,d9,e1,un,ut,ay,high.eq,D,F,I,K];linarith only[e5,e6,e1,un,ut,ie,la,hw,high.eq,J,F,K,a9];linarith only[e5,e6,h.q.ha,h.b0,e1,hw,high.eq,J,K];linarith only[e5,e6,h.q.ha,h.b0,e1,hw,high.eq,J,K];obtain I|I:=step53 r 52;linarith only[e3,e5,d9,e1,un,ut,ya,cm,hg,high.eq,J,F,I];obtain K|K:=ubS (ubj a) (by decide) 1;linarith only[e3,e0,d9,e1,un,ut,cm,hg,D,J,I,K];linarith only[e3,e0,d9,e1,un,ut,ya,cm,hg,high.eq,D,J,K];rcases h.bucket hg with F|⟨F,a4⟩|⟨F,a4⟩|⟨F,a4⟩;rcases h.ubv high.toHigh53 with ⟨I,B⟩|⟨I,B,a5,a7⟩|⟨I,B,a5,a7⟩|⟨I,B,a5,a7,c6⟩|⟨I,B,a5,a7,c6⟩;linarith only[e4,h.q.he.1,d9,un,ya,ie,lm,high.eq,high.w5,D,J,F,I];linarith only[e4,e0,d9,e2,un,ya,lm,high.eq,D,J,F,B,a5];linarith only[e4,e0,d9,e2,un,ya,lm,high.eq,high.w5,D,J,F,B];obtain K|K:=h.byR74 22;linarith only[e4,d9,e2,un,ya,ie,lm,high.eq,high.w5,D,J,F,K];obtain N|N:=step53 k 53;linarith only[e5,e6,ie,high.w5,J,F,K,N];linarith only[e4,h.q.he.1,d9,e2,un,ya,ie,high.eq,high.w5,D,J,F,N];obtain K|K:=h.byR74 22;linarith only[e4,d9,e2,un,ya,ie,lm,high.eq,high.w5,D,J,F,K];obtain N|N:=step53 k 53;linarith only[e5,e6,ie,high.w5,J,F,K,N];linarith only[e4,h.q.he.1,d9,e2,un,ya,ie,high.eq,high.w5,D,J,F,N];linarith only[e0,d9,e1,un,ut,ya,lm,la,high.eq,high.w2,D,F,a4];linarith only[e0,d9,e1,un,ut,ya,lm,la,high.eq,high.w2,D,F,a4];linarith only[e0,d9,e1,un,ut,ya,cm,lm,la,high.eq,high.w2,D,a4];obtain J|J:=ubS (ubj a) (by decide) 0;obtain F|F:=ubV hb0 (by decide) 2;obtain I|I:=step53 w 76;obtain K|K:=ubV hb0 (by decide) 1;linarith only[hg,hw,high.eq,a0,b3,K];linarith only[e3,e0,d9,e2,un,cm,hg,high.eq,D,a0,J,I,K];rcases h.bucket hg with K|⟨K,a9⟩|⟨K,a9⟩|⟨K,a9⟩;linarith only[high.eq,a0,b3,F,I,K];linarith only[hw,high.eq,a0,b3,F,K];linarith only[hw,high.eq,a0,b3,F,K];linarith only[hw,high.eq,a0,b3,F,K];rcases h.bucket hg with I|⟨I,B⟩|⟨I,B⟩|⟨I,B⟩;linarith only[e4,e3,e0,d9,e2,un,high.eq,high.w2,D,a0,J,F,I];linarith only[e3,e0,d9,e1,e2,un,high.eq,high.w2,D,a0,J,I,B];obtain K|K:=h.byR74 64;linarith only[e3,e6,high.eq,high.w2,D,a0,I,K];linarith only[e0,d9,e1,e2,un,ie,high.eq,D,a0,J,I,B,K];linarith only[e3,e0,d9,e1,e2,un,cm,high.eq,high.w2,D,a0,J,B];linarith only[ya,a0,J]

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBYa:Rules53 .a 64 ⟨43193467,94397333,-142556882,35639446,35639596,-71278441,-7553772,14147025,20905573,127658064,0,5000000000,-33966754,10034671,2220044,0,1672442⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.hc
  have e0:=h.b0
  have e1:=h.q.hi
  have e2:=h.q.hL
  have e3:=h.cz
  have e4:=h.pay.pole.1
  have e6:=h.q.he.2
  have e7:=h.q.he.1
  have e8:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨Q,j,l,c0⟩|⟨Q,j,l,c0,d0⟩|⟨Q,j⟩|⟨Q,j,l⟩|⟨Q,j⟩|⟨Q,j,l⟩|⟨Q,j,l⟩|⟨Q,j⟩
  ·linarith only[d9,e1,e0,h.so,e3,re,un,ut,yn,ezr,erz,Q,j,c0]
  ·linarith only[d9,e1,e0,h.so,re,un,ut,yn,ezr,erz,Q,j,c0,d0]
  ·linarith only[d9,e2,e7,e1,e8,e0,e3,un,ut,yn,ezr,erz,Q,j]
  ·linarith only[d9,e2,e7,e1,e8,e0,un,ut,yn,ezr,erz,Q,j,l]
  ·linarith only[d9,e2,e7,e1,e8,e0,e3,un,ut,yn,ezr,erz,Q,j]
  ·obtain D|D:=h.byR74 7
   ·linarith only[e8,ez,kwz,Q,D]
   ·rcases h.neg hz with J|⟨J,S⟩
    ·rcases h.vCases with F|⟨F,a4,b8,b6,c5,b9⟩
     ·rcases h.ucJ with ⟨I,B⟩|⟨I,B⟩|⟨I,B,a5,a7⟩|⟨I,B,a5,a7⟩|⟨I,B,a5,a7⟩|⟨I,B,a5,a7⟩|⟨I,B,a5,a7⟩;linarith only[d9,e2,e6,e1,e0,e3,av,uk,ay,az,Q,l,D,F,I];obtain K|K:=ubS (ubj a) (by decide) 0;obtain N|N:=step53 r 16;linarith only[d9,e2,h.q.hK,e0,e3,e4,ut,yn,Q,l,D,J,F,N];linarith only[d9,e2,e1,e0,e3,e4,ut,ay,ez,Q,l,F,B,K,N];obtain N|N:=step53 w 0;linarith only[d9,e2,e7,e1,e0,e3,e4,ut,Q,l,D,F,K,N];linarith only[d9,e2,e6,e8,e0,h.so,e3,e4,ut,ez,Q,l,K,N];linarith only[d9,e2,e6,e1,e0,h.so,e3,e4,ut,ay,Q,l,F,B,a5];linarith only[d9,e2,e6,e1,e0,h.so,e3,e4,ut,ay,Q,l,F,B,a5];linarith only[d9,e2,e6,e1,e0,h.so,e3,e4,ut,ay,Q,l,F,B,a5];linarith only[d9,e2,e6,e1,e0,h.so,e3,e4,ut,ay,Q,l,F,B,a5];linarith only[d9,e2,e6,e1,e0,h.so,e3,e4,ut,ay,Q,l,F,B,a5]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      linarith only[d9,e2,e1,e0,e3,e4,yn,Q,l,J,F,b6,b9,ve]
    ·rcases h.vCases with F|⟨F,a4,b8,b6,c5,b9⟩
     ·linarith only[d9,e2,e1,e0,e3,un,ut,yn,Q,l,D,J,S,F]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      obtain I|I:=h.byR74 8;linarith only[Q,S,F,ve,I];linarith only[d9,e2,e7,e1,e0,e3,e4,yn,Q,l,J,F,b9,I]
  ·linarith only[d9,e2,e1,e0,h.so,un,ut,yn,ez,kz,kwz,Q,j,l]
  ·linarith only[d9,e2,e1,e0,h.so,e3,un,ut,yn,ez,kz,kwz,Q,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨Q,j⟩|⟨Q,j,l⟩|⟨Q,j,l⟩|⟨Q,j⟩;rcases hf with D|D;linarith only[h.q.hL,h.q.hi,h.q.hK,h.b0,h.so,h.cz,un,ut,uv,yn,cm,hg,ie,j,D];linarith only[h.q.hL,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,cm,hg,ie,Q,j,D];rcases hf with D|D;linarith only[h.q.hL,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,yn,cm,hg,ie,Q,l,D];linarith only[h.q.hL,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,un,ut,av,yn,cm,hg,ie,j,l,D];linarith only[h.q.hi,h.b0,h.so,h.cz,un,ut,yn,cm,ie,ef,gr,her,Q,j,l];linarith only[h.q.hL,h.q.hi,h.b0,h.cz,un,ut,uv,yn,cm,ie,gr,her,hw,Q,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.b0
  have e0:=h.so
  have e1:=h.cz
  have e2:=h.q.hi
  have e3:=h.q.he.1
  have e4:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain V|V:=h.step hg
  ·specialize eqn V
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨O,U⟩|⟨O,U,o,a8⟩|⟨O,U,o,a8⟩|⟨O,U,o⟩;rcases nu with D|D;linarith only[e4,e3,h.q.ha,d9,e0,e1,un,ut,av,yn,hg,ie,hk,hL,O,U,D];linarith only[e4,e2,d9,e0,e1,un,ut,uv,yn,hg,ie,hk,hL,O,U,D];rcases nu with D|D;linarith only[e4,e3,h.q.ha,d9,e0,e1,un,ut,av,yn,hg,ie,hk,O,U,a8,D];linarith only[e4,e2,d9,e0,e1,un,ut,uv,yn,hg,ie,hk,O,U,a8,D];rcases nu with D|D;linarith only[e4,e3,h.q.ha,d9,e0,e1,un,ut,av,yn,hg,ie,hk,O,U,a8,D];linarith only[e4,e2,d9,e0,e1,un,ut,uv,yn,hg,ie,hk,O,U,a8,D];linarith only[e4,e3,e2,h.q.hs,d9,e0,e1,un,ut,yn,hk,rv,V,O,o]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[e3,e2,h.q.ha,d9,e0,e1,un,ut,yn,cm,ie,hs,rv,lmu,V,y,D];rcases uca nuq with J|⟨J,S⟩;linarith only[e2,d9,e0,e1,un,ut,uv,yn,cm,ie,hk,lmu,V,y,D,J];rcases h.bucket hg with F|⟨F,a4⟩|⟨F,a4⟩|⟨F,a4⟩;linarith only[V,F];linarith only[e3,e2,h.q.hs,d9,e0,e1,un,ut,yn,hk,rv,V,y,J,S,a4];linarith only[e3,e2,h.q.hs,d9,e0,e1,un,ut,yn,hk,rv,y,J,S,F,a4];linarith only[e3,e2,d9,e0,e1,un,ut,yn,cm,ie,hk,rv,y,D,J,a4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.b0
  have e0:=h.cz
  have e1:=h.q.hc
  have e2:=h.so
  have e3:=h.q.hv.1
  have e4:=h.q.hL
  have e5:=h.q.he.1
  have e6:=h.q.hi
  have e7:=h.q.ha
  have e8:=h.q.hv.2
  have e9:=h.q.he.2
  have f0:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with V|⟨V,b5⟩|⟨V,b5⟩|⟨V,b5⟩
  ·specialize one V
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨O,U,o,a8⟩|⟨O,U,o⟩|⟨O,U,o⟩|⟨O,U⟩|⟨O,U,o,a8⟩|⟨O,U,o⟩|⟨O,U,o,_⟩|⟨O,U⟩
   ·linarith only[e3,e8,e7,d9,e2,hg,hw,high.eq,O]
   ·linarith only[e3,e8,e7,d9,e2,hg,hw,high.eq,O]
   ·linarith only[e1,e3,e7,d9,e2,e0,un,ut,yn,hg,ie,hw,high.eq,O,U,o]
   ·linarith only[e1,e4,e5,e7,d9,e2,e0,un,ut,av,yn,hg,ie,high.eq,O,U]
   ·linarith only[e1,e5,e7,d9,e2,e0,un,ut,av,yn,hg,ie,high.eq,O,U,a8]
   ·obtain D|D:=h.byR74 22;obtain J|J:=step53 r 44;linarith only[e3,e8,e7,d9,e2,hg,high.eq,O,J];rcases h.vCases with F|⟨F,a4,b8,b6,c5,b9⟩;obtain I|I:=step53 w 83;linarith only[e1,e4,e6,d9,e0,un,ut,yn,V,O,o,D,J,F,I];obtain K|K:=step53 i 0;linarith only[e9,e3,d9,e2,O,D,I,K];rcases h.ueM high with ⟨N,b7⟩|N|⟨N,b7,c9,d1⟩|⟨N,b7,c9,d1⟩;linarith only[e1,e4,d9,e2,e0,av,ay,ie,high.eq,V,O,o,J,F,K,N];linarith only[e1,e4,d9,e0,un,ut,yn,ie,high.eq,V,O,o,J,F,K,N];linarith only[e9,e3,e8,d9,e2,hg,high.eq,O,D,b7];linarith only[e9,e3,d9,e2,hg,high.eq,O,D,c9];linarith only[e9,hg,high.eq,O,D,a4,b6];obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[e1,e4,e5,e6,d9,e0,un,ut,ay,ie,high.eq,V,O,o,D,J];linarith only[e1,e4,e5,e6,d9,e2,e0,un,ut,ie,V,O,o,D,J]
   ·rcases h.ubv high with ⟨D,a0⟩|⟨D,a0,b4,b3⟩|⟨D,a0,b4,b3⟩|⟨D,a0,b4,b3,c2⟩|⟨D,a0,b4,b3,c2⟩;linarith only[e1,e6,d9,e0,av,yn,ay,ie,lm,high.eq,high.w2,V,O,U,o,D];obtain J|J:=h.byR74 21;obtain F|F:=step53 r 42;linarith only[e3,e8,e7,hg,lm,high.eq,a0,F];linarith only[e1,d9,e0,f0,ut,av,yn,high.eq,high.w2,V,O,U,o,b4,J,F];linarith only[e1,e6,d9,e0,f0,ut,ay,ie,high.eq,V,O,U,o,a0,b4,J];rcases h.vCases with J|⟨J,S,a2,b2,c7,c8⟩;linarith only[e1,e6,e7,d9,e0,f0,ut,yn,lm,high.eq,V,O,U,o,a0,J];linarith only[e9,e6,high.w2,b4,J,S];linarith only[e1,e5,e6,d9,e0,f0,ut,ay,ie,lm,high.eq,V,O,U,o,a0];linarith only[e1,e5,e6,d9,e0,f0,ut,ay,ie,lm,high.eq,V,O,U,o,a0]
   ·rcases se V O with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[e1,e4,e5,e6,d9,e0,un,ut,yn,ie,lm,high.eq,high.w2,V,O,U]
    ·linarith only[e1,e4,e5,e6,d9,e0,un,ut,yn,ie,lm,high.eq,high.w2,V,U,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e4,e5,e3,d9,e2,e0,un,ut,av,yn,ie,high.eq,high.w2,V,b5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e4,e5,e3,d9,e2,e0,un,ut,av,yn,ie,high.eq,high.w2,V,b5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e4,e5,e3,d9,e2,e0,un,ut,av,yn,ie,high.eq,high.w2,V,b5,y]

theorem uBYb:Rules53 .a 64 ⟨51536180,94734527,-143797368,39756202,32143083,-71898684,-11779729,0,11495864,70042072,0,5000000000,-29243568,5974807,2149175,1903317,995798⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.b0
  have e0:=h.q.hc
  have e1:=h.q.hi
  have e2:=h.q.hL
  have e3:=h.cz
  have e4:=h.so
  have e5:=h.pay.pole.1
  have e6:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨Q,j,l,c0⟩|⟨Q,j,l,c0,d0⟩|⟨Q,j⟩|⟨Q,j,l⟩|⟨Q,j⟩|⟨Q,j,l⟩|⟨Q,j,l⟩|⟨Q,j⟩
  ·linarith only[e0,e1,d9,e4,e3,re,un,ut,ezr,erz,Q,j,l,c0]
  ·linarith only[e0,e1,d9,e4,re,un,ut,ezr,erz,Q,j,l,c0,d0]
  ·linarith only[e0,e2,h.q.hX,e1,h.q.hr,d9,e3,un,ut,ezr,erz,Q,j]
  ·linarith only[e0,e2,h.q.hX,e1,h.q.hr,d9,un,ut,ezr,erz,Q,j,l]
  ·linarith only[e0,e2,h.q.hX,e1,h.q.hr,d9,e3,un,ut,ezr,erz,Q,j]
  ·obtain D|D:=h.byR74 7
   ·linarith only[h.q.hv.1,ez,kwz,Q,D]
   ·rcases h.vCases with J|⟨J,S,a2,b2,c7,c8⟩
    ·rcases h.ucJ with ⟨F,a4⟩|⟨F,a4⟩|⟨F,a4,b8,b6⟩|⟨F,a4,b8,b6⟩|⟨F,a4,b8,b6⟩|⟨F,a4,b8,b6⟩|⟨F,a4,b8,b6⟩;linarith only[e0,e2,e6,e1,d9,e4,e3,uk,Q,j,l,D,J,F];obtain I|I:=ubS (ubj a) (by decide) 0;obtain K|K:=step53 r 16;linarith only[e0,e2,e1,d9,e4,e3,e5,ut,Q,j,l,D,J,K];linarith only[e0,e2,e1,d9,e3,e5,ut,ay,ez,Q,j,l,J,a4,I,K];obtain K|K:=step53 w 0;linarith only[e0,e2,e1,d9,e3,e5,ut,kwz,Q,j,l,D,J,K];obtain N|N:=step53 k 0;obtain W|W:=step53 i 0;linarith only[h.q.hv.1,d9,e4,K,N,W];linarith only[e0,e2,h.q.hv.1,d9,e3,e5,ut,ez,kz,Q,j,l,D,W];linarith only[e0,e2,e1,d9,e3,e5,ut,ez,Q,j,l,J,K,N];linarith only[e0,e2,e6,e1,d9,e4,e3,e5,ut,Q,j,l,J,a4,b8];linarith only[e0,e2,e6,e1,d9,e4,e3,e5,ut,Q,j,l,J,a4,b8];linarith only[e0,e2,e6,e1,d9,e4,e3,e5,ut,Q,j,l,J,a4,b8];linarith only[e0,e2,e6,e1,d9,e4,e3,e5,ut,Q,j,l,J,a4,b8];linarith only[e0,e2,e6,e1,d9,e4,e3,e5,ut,Q,j,l,J,a4,b8]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
     rcases h.neg hz with F|⟨F,a4⟩;linarith only[e0,e2,e1,d9,e3,e5,Q,j,l,J,b2,c8,ve,F];obtain I|I:=h.byR74 8;linarith only[Q,J,ve,a4,I];linarith only[e0,e2,h.q.he.1,e1,d9,e3,e5,Q,j,l,J,c8,F,I]
  ·linarith only[e0,e2,h.q.hX,e1,d9,e4,un,ut,ez,kz,kwz,Q,j,l]
  ·linarith only[e0,e2,h.q.hX,e1,d9,e4,e3,un,ut,ez,kz,kwz,Q,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨Q,j⟩|⟨Q,j,l⟩|⟨Q,j,l⟩|⟨Q,j⟩;rcases hf with D|D;linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hK,h.b0,h.so,h.cz,un,ut,uv,cm,hg,j,D];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,hg,Q,j,D];rcases hf with D|D;linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,un,ut,uv,cm,hg,Q,l,D];linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,hg,j,l,D];linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,ie,gr,her,Q,j,l];linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,un,ut,uv,cm,ie,gr,her,hw,Q,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.b0
  have e0:=h.cz
  have e1:=h.q.he.2
  have e2:=h.so
  have e3:=h.q.hc
  have e4:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain V|V:=h.step hg
  ·specialize eqn V
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨O,U⟩|⟨O,U,o,a8⟩|⟨O,U,o,a8⟩|⟨O,U,o⟩
   ·rcases nu with D|D;linarith only[e3,e1,e4,h.q.ha,d9,e2,e0,un,ut,av,hg,hs,hL,hX,O,U,D];linarith only[e3,e1,e4,d9,e2,e0,un,ut,uv,hg,hk,hL,hX,O,U,D]
   ·rcases nu with D|D;linarith only[e3,e1,e4,h.q.ha,d9,e2,e0,un,ut,av,hg,hs,O,U,o,a8,D];linarith only[e3,e1,e4,d9,e2,e0,un,ut,uv,hg,hk,O,U,o,a8,D]
   ·rcases nu with D|D;linarith only[e3,e1,e4,h.q.ha,d9,e2,e0,un,ut,av,hg,hs,O,U,o,a8,D];linarith only[e3,e1,e4,d9,e2,e0,un,ut,uv,hg,hk,O,U,o,a8,D]
   ·rcases h.vCases with D|⟨D,a0,b4,b3,c2,c3⟩
    ·linarith only[e3,h.q.hr,h.q.hs,d9,e0,re,un,ut,ue,hk,V,O,U,o,D]
    ·have vr:=hv D
     obtain J|J:=h.byR74 0;linarith only[e1,vr,J];linarith only[e3,h.q.hi,d9,e2,e0,h.pay.pole.1,ie,hk,V,O,U,o,D,c3,J]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[e1,e4,h.q.ha,d9,e2,e0,un,ut,av,cm,hk,hX,lmu,xmu,V,y,D]
   ·rcases uca nuq with J|⟨J,S⟩
    ·linarith only[e1,e4,d9,e2,e0,un,ut,uv,cm,hk,lmu,xmu,V,y,D,J]
    ·rcases h.bucket hg with F|⟨F,a4⟩|⟨F,a4⟩|⟨F,a4⟩
     ·linarith only[V,F]
     ·linarith only[e1,h.q.hi,d9,e2,e0,re,un,ut,hk,rv,xmu,V,y,J,S,a4]
     ·rcases h.vCases with I|⟨I,B,a5,a7,c6,c1⟩
      ·linarith only[h.q.hr,h.q.hs,d9,e0,re,un,ut,ue,hk,xmu,y,J,S,F,a4,I]
      ·have vr:=hv I
       obtain K|K:=h.byR74 0;linarith only[e1,vr,K];linarith only[h.q.hi,d9,e2,e0,h.pay.pole.1,ie,hk,xmu,y,J,S,F,a4,I,c1,K]
     ·linarith only[e1,h.q.hi,d9,e2,e0,re,un,ut,cm,hk,rv,xmu,y,J,S,a4]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.b0
  have e0:=h.cz
  have e1:=h.q.hc
  have e2:=h.q.he.2
  have e3:=h.so
  have e4:=h.q.hX
  have e5:=h.q.hv.2
  have e6:=h.q.hL
  have e7:=h.q.ha
  have e8:=h.pay.pole.1
  have e9:=h.q.hv.1
  have f0:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with V|⟨V,b5⟩|⟨V,b5⟩|⟨V,b5⟩
  ·specialize one V
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨O,U,o,a8⟩|⟨O,U,o⟩|⟨O,U,o⟩|⟨O,U⟩|⟨O,U,o,a8⟩|⟨O,U,o⟩|⟨O,U,o,_⟩|⟨O,U⟩
   ·linarith only[e9,e5,e7,d9,e3,hg,hw,high.eq,O]
   ·linarith only[e9,e5,e7,d9,e3,hg,hw,high.eq,O]
   ·linarith only[e1,e4,e2,e5,e7,d9,e3,e0,un,ut,av,hg,high.eq,O,U,o]
   ·linarith only[e1,e6,e4,e2,e5,e7,d9,e3,e0,un,ut,av,hg,high.eq,O,U]
   ·linarith only[e1,e2,e5,e7,d9,e3,e0,un,ut,av,hg,high.eq,O,U,o,a8]
   ·obtain D|D:=h.byR74 21;linarith only[e2,e9,e5,e7,d9,e3,hg,high.eq,O,D];rcases h.vCases with J|⟨J,S,a2,b2,c7,c8⟩;obtain F|F:=step53 r 44;linarith only[e9,e7,d9,e3,hg,ie,high.eq,O,D,F];obtain I|I:=step53 w 83;linarith only[e1,e6,e2,f0,d9,e0,un,ut,V,O,U,o,J,F,I];obtain K|K:=step53 i 0;linarith only[e1,e6,e2,e9,d9,e3,e0,un,ut,V,O,U,o,I,K];rcases h.ueM high with ⟨N,b7⟩|N|⟨N,b7,c9,d1⟩|⟨N,b7,c9,d1⟩;linarith only[e1,e6,e2,e5,d9,e3,e0,av,high.eq,V,O,U,o,J,F,N];linarith only[e1,e6,e2,d9,e0,un,ut,high.eq,V,O,U,o,J,F,K,N];obtain W|W:=ubS (ubj a) (by decide) 0;linarith only[ay,b7,W];obtain s|s:=step53 r 45;linarith only[e9,e5,d9,e3,hg,high.eq,O,b7,s];linarith only[e1,e6,e2,d9,e3,e0,e8,ut,V,O,U,o,J,K,s];linarith only[e1,e6,e2,e9,d9,e3,e0,e8,ut,hg,high.eq,O,U,o,K,c9];obtain F|F:=h.byR74 22;linarith only[e2,hg,high.eq,O,S,b2,F];linarith only[e1,e6,f0,d9,e0,e8,ie,high.eq,V,O,U,o,J,S,c8,F]
   ·rcases h.vCases with D|⟨D,a0,b4,b3,c2,c3⟩;rcases h.ubv high with ⟨J,S⟩|⟨J,S,a2,b2⟩|⟨J,S,a2,b2⟩|⟨J,S,a2,b2,c7⟩|⟨J,S,a2,b2,c7⟩;linarith only[e1,e4,h.q.he.1,d9,e0,av,ie,lm,high.eq,high.w2,V,O,U,o,D,J];obtain F|F:=h.byR74 21;obtain I|I:=step53 r 42;linarith only[e9,e5,e7,hg,lm,high.eq,S,I];linarith only[e1,e4,e7,d9,e0,e8,ut,high.eq,V,O,U,o,D,a2,F,I];linarith only[e1,e4,h.q.he.1,f0,d9,e0,e8,ut,high.eq,V,O,U,o,D,S,F];linarith only[e1,e4,f0,e7,d9,e0,e8,ut,lm,high.eq,V,O,U,o,D,S];linarith only[e1,e4,h.q.he.1,d9,e0,e8,ut,ie,lm,high.eq,V,O,U,o,D,S];linarith only[e1,e4,h.q.he.1,d9,e0,e8,ut,ie,lm,high.eq,V,O,U,o,D,S];rcases h.ubv high with ⟨J,S⟩|⟨J,S,a2,b2⟩|⟨J,S,a2,b2⟩|⟨J,S,a2,b2,c7⟩|⟨J,S,a2,b2,c7⟩;linarith only[c2,J];obtain F|F:=h.byR74 21;linarith only[e2,e5,hg,high.eq,high.w2,D,a0,F];linarith only[e1,e4,f0,d9,e0,e8,ie,high.eq,V,O,U,o,D,a0,c3,F];linarith only[e2,f0,high.w2,D,a0,a2];linarith only[ie,high.w2,D,a0,S];linarith only[ie,high.w2,D,a0,S]
   ·rcases se V O with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[e1,e6,e4,f0,d9,e0,un,ut,uv,ie,high.w2,high.w5,V,O,U]
    ·linarith only[e1,e6,e4,f0,d9,e0,un,ut,uv,ie,high.w2,high.w5,V,U,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e6,e4,e2,e5,d9,e3,e0,un,ut,av,lm,high.eq,high.w2,V,b5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e6,e4,e2,e5,d9,e3,e0,un,ut,av,lm,high.eq,high.w2,V,b5,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e6,e4,e2,e5,d9,e3,e0,un,ut,av,lm,high.eq,high.w2,V,b5,y]

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
