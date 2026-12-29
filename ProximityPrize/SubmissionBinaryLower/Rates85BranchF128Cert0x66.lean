import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
noncomputable section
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
