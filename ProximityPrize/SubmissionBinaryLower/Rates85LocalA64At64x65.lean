import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
noncomputable section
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
