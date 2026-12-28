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
theorem uBYe:Rules53 .f 32 ⟨10000450,350,-9438278,3809261,3991601,-7800262,-1722341,0,1071348,10200682,0,5000000000,-2760486,20,243760,0,59517⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.hc
  have e0:=h.cz
  have e1:=h.bi
  have e2:=h.pay.pole.1
  have e3:=h.q.hv.1
  have e4:=h.so
  have e5:=h.q.hL
  have e6:=h.q.hv.2
  have e7:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.ucJ with ⟨D,W⟩|⟨D,W⟩|⟨D,W,a2,a6⟩|⟨D,W,a2,a6⟩|⟨D,W,a2,a6⟩|⟨D,W,a2,a6⟩|⟨D,W,a2,a6⟩;linarith only[d9,e3,e6,e1,e4,e0,re,ez,ezr,t0,l0,y0,D];obtain F|F:=step53 k (-1);linarith only[d9,e3,e6,h.q.hr,e4,e0,e2,re,ut,t0,l0,y0,F];obtain J|J:=step53 r 0;linarith only[d9,h.q.hi,e1,e0,e2,re,un,ezr,t0,l0,y0,F,J];obtain O|O:=ubS (ubj a) (by decide) 0;linarith only[d9,e3,e1,e0,e2,ut,ay,ez,erz,t0,l0,y0,W,J,O];obtain Q|Q:=step53 e 0;linarith only[d9,e6,e1,e4,e0,e2,ut,t0,l0,y0,F,J,Q];linarith only[d9,e3,e1,e0,e2,ut,ez,erz,t0,l0,y0,J,Q];linarith only[d9,e3,e1,e4,e0,e2,ut,ez,erz,t0,l0,y0,W,a2];linarith only[d9,e3,e1,e4,e0,e2,ut,ez,erz,t0,l0,y0,W,a2];linarith only[d9,e3,e1,e4,e0,e2,ut,ez,erz,t0,l0,y0,W,a2];linarith only[d9,e3,e1,e4,e0,e2,ut,ez,erz,t0,l0,y0,W,a2];linarith only[d9,e3,e1,e4,e0,e2,ut,ez,erz,t0,l0,y0,W,a2]
  ·linarith only[d9,e5,h.q.he.1,e3,e6,e1,e0,un,ut,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   obtain D|D:=h.byR74 3
   ·linarith only[e3,ez,kwz,tf,D]
   ·obtain F|F:=ubV hb0 (by decide) (-2)
    ·linarith only[d9,e5,e6,e1,e0,un,ut,uk,ez,kz,kwz,y0,F]
    ·rcases h.ucJ with ⟨J,o⟩|⟨J,o⟩|⟨J,o,b6,c0⟩|⟨J,o,b6,c0⟩|⟨J,o,b6,c0⟩|⟨J,o,b6,c0⟩|⟨J,o,b6,c0⟩
     ·linarith only[d9,e5,h.q.he.1,e1,e4,e0,uk,ez,kz,y0,D,F,J]
     ·obtain O|O:=step53 k (-1)
      ·linarith only[d9,e5,h.q.he.1,e3,e4,e0,e2,ut,ez,y0,D,F,O]
      ·obtain Q|Q:=step53 a 1
       ·rcases h.vCases with j|⟨j,c9,d0,d2,d8,d7⟩
        ·linarith only[d9,e5,e1,e4,e0,e2,ut,y0,D,F,o,O,Q,j]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
         linarith only[d9,e5,e6,e1,e0,e2,kz,kwz,y0,D,j,d7,ve]
       ·obtain j|j:=ubS (ubj a) (by decide) 0;linarith only[ay,Q,j];obtain l|l:=step53 r 8;linarith only[d9,e5,e6,e1,e0,e2,ut,kz,y0,D,F,O,l];obtain a1|a1:=step53 w 0;linarith only[d9,e5,h.b0,e1,e0,e2,ut,ez,kz,y0,F,l,a1];linarith only[d9,e5,e3,e1,e4,e0,e2,ut,ez,tf,y0,l,a1]
     ·linarith only[d9,e5,e7,e3,e1,e4,e0,e2,ut,ez,tf,y0,o,b6]
     ·linarith only[d9,e5,e7,e3,e1,e4,e0,e2,ut,ez,tf,y0,o,b6]
     ·linarith only[d9,e5,e7,e3,e1,e4,e0,e2,ut,ez,tf,y0,o,b6]
     ·linarith only[d9,e5,e7,e3,e1,e4,e0,e2,ut,ez,tf,y0,o,b6]
     ·linarith only[d9,e5,e7,e3,e1,e4,e0,e2,ut,ez,tf,y0,o,b6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e0:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨V,U⟩|⟨V,U⟩;rcases hf with D|D;rcases more (by omega) with F|F;linarith only[h.q.hL,e0,h.q.hv.2,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,U,D,F];linarith only[h.q.hL,e0,h.q.hv.2,h.bi,h.so,h.cz,un,ut,cm,hg,ie,V,U,F];rcases more (by omega) with F|F;linarith only[h.q.hL,e0,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,ie,V,U,F];linarith only[h.q.hL,e0,h.q.hv.2,h.bi,h.so,h.cz,un,ut,cm,hg,ie,V,U,F];linarith only[h.q.hL,e0,h.bi,h.so,h.cz,un,ut,cm,hg,ie,gr,her,V,U]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.bi
  have e0:=h.so
  have e1:=h.cz
  have e2:=h.q.hv.1
  have e3:=h.q.hc
  have e4:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,N⟩|⟨I,N,S,s⟩|⟨I,N,S,s⟩|⟨I,N,S⟩;rcases nu with D|D;linarith only[e3,e2,e4,h.q.ha,d9,e0,e1,un,ut,hg,ie,hk,hL,I,N,D];linarith only[e3,e2,e4,d9,e0,e1,un,ut,hg,ie,hk,hL,I,N,D];rcases nu with D|D;linarith only[e3,e2,e4,h.q.ha,d9,e0,e1,un,ut,hg,ie,hk,I,N,s,D];linarith only[e3,e2,e4,d9,e0,e1,un,ut,hg,ie,hk,I,N,s,D];rcases nu with D|D;linarith only[e3,e2,e4,h.q.ha,d9,e0,e1,un,ut,hg,ie,hk,I,N,s,D];obtain F|F:=step53 w 10;linarith only[e3,e4,d9,e0,e1,un,ut,hg,ie,hk,I,N,s,D,F];linarith only[e3,e2,e4,d9,e0,e1,un,ut,ie,hk,K,N,s,F];linarith only[e3,h.q.hs,d9,e0,e1,re,un,ut,ie,hk,rv,K,I,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[e2,e4,h.q.ha,d9,e0,e1,re,un,ut,cm,ie,hk,lmu,K,y,D];rcases h.bucket hg with F|⟨F,B⟩|⟨F,B⟩|⟨F,B⟩;linarith only[K,F];linarith only[e2,h.q.hr,d9,e0,e1,re,un,ut,ie,hk,lmu,K,y,D,B];rcases uca nuq with J|⟨J,o⟩;linarith only[h.q.he.2,e2,d9,e0,e1,un,ut,ie,hk,lmu,y,D,F,B,J];linarith only[h.q.hs,d9,e0,e1,re,un,ut,ie,hk,rv,y,F,B,J,o];linarith only[e2,h.q.hr,d9,e0,e1,re,un,ut,cm,ie,hk,lmu,y,D,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.hv.1
  have e0:=h.cz
  have e1:=h.q.hv.2
  have e2:=h.bi
  have e3:=h.q.hc
  have e4:=h.q.hL
  have e5:=h.so
  have e8:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a4⟩|⟨K,a4⟩|⟨K,a4⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨I,N,S,s⟩|⟨I,N,S⟩|⟨I,N,S⟩|⟨I,N⟩|⟨I,N,S,s⟩|⟨I,N,S⟩|⟨I,N,S,_⟩|⟨I,N⟩
   ·linarith only[d9,e1,h.q.ha,h.b0,e5,hg,hw,high.eq,I]
   ·linarith only[d9,e1,h.q.ha,h.b0,e5,hg,hw,high.eq,I]
   ·linarith only[e3,d9,e1,e5,e0,un,ut,hg,ie,la,hw,high.eq,I,N,S]
   ·linarith only[e3,e4,d9,e1,e2,e5,e0,un,ut,hg,ie,la,high.eq,I,N]
   ·linarith only[e3,d9,e1,e2,e5,e0,un,ut,hg,ie,la,high.eq,I,N,s]
   ·obtain D|D:=step53 r 22;obtain F|F:=h.byR74 10;linarith only[h.q.he.2,d9,e1,h.q.ha,h.b0,e5,hg,high.eq,I,F];linarith only[d9,h.q.ha,h.b0,e5,hg,ie,high.eq,I,D,F];rcases h.ueM high with ⟨F,B⟩|F|⟨F,B,a5,a7⟩|⟨F,B,a5,a7⟩;linarith only[e3,e4,d9,e1,e2,e5,e0,av,ie,high.eq,K,I,S,D,F];rcases h.vCases with J|⟨J,o,b6,c0,c7,c3⟩;obtain O|O:=h.byR74 11;linarith only[e3,e4,h.q.hi,e2,e0,un,ut,high.eq,K,I,S,D,F,J,O];linarith only[e3,e4,h.q.hi,d9,e2,e0,un,ut,ie,high.eq,K,I,S,F,O];linarith only[e3,e4,e1,e2,e5,e0,e8,hg,ie,high.eq,I,S,J,o,c3];obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[ay,B,J];obtain O|O:=step53 k 20;linarith only[e3,e4,d9,e1,e5,e0,e8,ut,ya,hg,ie,high.eq,I,S,J,O];rcases h.vCases with Q|⟨Q,d1,d3,d4,d5,d6⟩;obtain j|j:=step53 r 23;linarith only[hg,high.eq,I,B,O,j];linarith only[e3,e4,e2,e5,e0,e8,ut,ie,K,I,S,O,Q,j];linarith only[B,d1];linarith only[e3,e4,h.q.he.2,d9,h.b0,e2,e5,e0,e8,ut,hg,high.eq,I,S,a5]
   ·linarith only[e3,d9,e1,e2,e0,un,ut,ie,lm,high.eq,high.w2,K,I,N,S]
   ·rcases se K I with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[e3,e4,d9,e1,e2,e0,un,ut,ie,lm,high.eq,high.w2,K,I,y7]
    ·linarith only[e3,e4,d9,e1,e2,e0,un,ut,ie,lm,high.eq,high.w2,K,N,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e4,d9,e1,h.q.ha,e2,e0,un,ut,ie,lm,la,high.eq,K,a4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e4,d9,e1,h.q.ha,e2,e0,un,ut,ie,lm,la,high.eq,K,a4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e4,d9,e1,e2,e0,un,ut,ie,lm,la,high.eq,high.w2,K,a4,y]

theorem uBYf:Rules53 .f 32 ⟨34911842,2456046,-30632811,7186716,8130290,-15316406,-3117082,0,2145535,10779273,0,5000000000,-5490316,20,478639,0,119194⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.hc
  have e0:=h.cz
  have e1:=h.bi
  have e2:=h.pay.pole.1
  have e3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.ucJ with ⟨D,W⟩|⟨D,W⟩|⟨D,W,a2,a6⟩|⟨D,W,a2,a6⟩|⟨D,W,a2,a6⟩|⟨D,W,a2,a6⟩|⟨D,W,a2,a6⟩
   ·linarith only[d9,e1,h.so,e0,re,un,ez,ezr,erz,t0,l0,y0,D]
   ·obtain F|F:=step53 r 0
    ·obtain J|J:=step53 k (-1);linarith only[d9,h.q.he.1,h.q.hv.1,h.q.hr,h.so,e0,e2,ut,ez,t0,l0,y0,J];linarith only[d9,h.q.hi,e1,e0,e2,re,un,ezr,t0,l0,y0,F,J]
    ·rcases h.vCases with J|⟨J,o,b6,c0,c7,c3⟩
     ·obtain O|O:=ubS (ubj a) (by decide) 0;linarith only[d9,e1,e0,e2,ut,ay,ez,erz,t0,l0,y0,W,F,J,O];obtain Q|Q:=step53 e 0;linarith only[d9,e3,e1,h.so,e0,e2,ut,t0,l0,y0,F,J,Q];linarith only[d9,e1,e0,e2,ut,ez,erz,t0,l0,y0,F,J,Q]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      linarith only[d9,h.q.hi,e1,e0,e2,t0,l0,y0,W,J,o,c3,ve,vr]
   ·linarith only[d9,e3,e1,e0,e2,ut,av,ez,erz,t0,l0,y0,W,a2]
   ·linarith only[d9,e3,e1,e0,e2,ut,av,ez,erz,t0,l0,y0,W,a2]
   ·linarith only[d9,e3,e1,e0,e2,ut,av,ez,erz,t0,l0,y0,W,a2]
   ·linarith only[d9,e3,e1,e0,e2,ut,av,ez,erz,t0,l0,y0,W,a2]
   ·linarith only[d9,e3,e1,e0,e2,ut,av,ez,erz,t0,l0,y0,W,a2]
  ·linarith only[d9,h.q.hL,h.q.he.1,h.q.hv.1,e3,e1,e0,un,ut,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   obtain D|D:=h.byR74 3
   ·linarith only[h.q.hv.1,ez,kwz,tf,D]
   ·obtain F|F:=ubV hb0 (by decide) (-2)
    ·linarith only[d9,h.q.hL,h.q.he.2,e1,e0,un,ut,uk,ez,kz,kwz,y0,F]
    ·rcases h.vCases with J|⟨J,o,b6,c0,c7,c3⟩
     ·linarith only[d9,h.q.hL,h.q.he.2,e1,h.so,e0,un,ut,ez,y0,D,F,J]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      rcases h.neg hz with O|⟨O,a3⟩;linarith only[d9,h.q.hL,h.q.hi,e1,e0,e2,tf,y0,J,c0,c3,ve,O];linarith only[d9,h.q.hL,e3,e1,e0,e2,kz,tf,y0,J,c3,ve,a3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e0:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨V,U⟩|⟨V,U⟩;rcases hf with D|D;rcases more (by omega) with F|F;linarith only[h.q.hL,h.q.he.2,h.q.hv.1,e0,h.bi,h.so,h.cz,un,ut,av,cm,hg,U,D,F];linarith only[h.q.hL,h.q.he.2,e0,h.bi,h.so,h.cz,un,ut,uv,cm,hg,V,U,F];rcases more (by omega) with F|F;linarith only[h.q.hL,h.q.he.2,e0,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,hg,V,U,F];linarith only[h.q.hL,h.q.he.2,e0,h.bi,h.so,h.cz,un,ut,uv,cm,hg,V,U,F];linarith only[h.q.hL,e0,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,her,V,U]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.cz
  have e0:=h.bi
  have e1:=h.q.hv.2
  have e2:=h.q.he.2
  have e3:=h.so
  have e4:=h.q.hc
  have e5:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,N⟩|⟨I,N,S,s⟩|⟨I,N,S,s⟩|⟨I,N,S⟩
   ·rcases nu with D|D;linarith only[e4,e2,e1,h.q.ha,e0,e3,d9,un,ut,av,hg,hk,hL,I,N,D];linarith only[e4,e2,e1,e0,e3,d9,un,ut,uv,hg,hk,hL,I,N,D]
   ·rcases nu with D|D;linarith only[e4,e2,e1,h.q.ha,e0,e3,d9,un,ut,av,hg,hk,I,N,s,D];linarith only[e4,e2,e1,e0,e3,d9,un,ut,uv,hg,hk,I,N,s,D]
   ·rcases nu with D|D;linarith only[e4,e2,e1,h.q.ha,e0,e3,d9,un,ut,av,hg,hk,I,N,s,D];obtain F|F:=h.byR74 7;obtain J|J:=step53 w 10;linarith only[e4,e2,e1,e0,d9,un,ut,hg,hk,I,N,s,D,F,J];linarith only[e4,e2,e5,e1,e3,d9,un,ut,hk,K,N,s,F,J];linarith only[e4,e1,e0,e3,d9,un,ut,uv,ie,hk,K,N,s,F]
   ·rcases h.vCases with D|⟨D,W,a2,a6,c2,c1⟩
    ·obtain F|F:=step53 w 1;obtain J|J:=step53 k (-1);linarith only[e5,h.q.hs,re,ie,hk,F,J];linarith only[e4,h.q.hr,e0,d9,re,un,ut,hk,hs,K,I,S,D,J];linarith only[e4,e2,e5,e1,e0,e3,d9,un,ut,hk,K,I,S,F]
    ·have vr:=hv D
     obtain F|F:=h.byR74 0;linarith only[e2,vr,F];linarith only[e4,e1,e0,e3,d9,h.pay.pole.1,ie,hk,K,I,S,D,c1,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[e2,e1,h.q.ha,e0,e3,d9,re,un,ut,av,cm,hk,lmu,K,y,D]
   ·rcases h.bucket hg with F|⟨F,B⟩|⟨F,B⟩|⟨F,B⟩
    ·linarith only[K,F]
    ·linarith only[e2,e1,e0,e3,d9,re,un,ut,hk,rv,lmu,K,y,D,B]
    ·rcases uca nuq with J|⟨J,o⟩
     ·linarith only[e2,e1,e0,e3,d9,un,ut,uv,hk,lmu,y,D,F,B,J]
     ·rcases h.vCases with O|⟨O,a3,b2,b3,c4,c6⟩
      ·obtain Q|Q:=step53 w 1;obtain j|j:=step53 k (-1);linarith only[e5,h.q.hs,re,ie,hk,Q,j];linarith only[h.q.hr,e0,d9,re,un,ut,hk,hs,y,F,B,J,o,O,j];linarith only[e2,e5,e1,e0,e3,d9,un,ut,hk,y,F,B,J,o,Q]
      ·have vr:=hv O
       obtain Q|Q:=h.byR74 0;linarith only[e2,vr,Q];linarith only[e1,e0,e3,d9,h.pay.pole.1,ie,hk,y,F,B,J,o,O,c6,Q]
    ·linarith only[e2,e1,e0,e3,d9,re,un,ut,cm,hk,rv,lmu,y,D,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.hv.2
  have e0:=h.cz
  have e1:=h.so
  have e2:=h.q.hc
  have e3:=h.bi
  have e4:=h.q.he.2
  have e5:=h.q.hL
  have e6:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a4⟩|⟨K,a4⟩|⟨K,a4⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨I,N,S,s⟩|⟨I,N,S⟩|⟨I,N,S⟩|⟨I,N⟩|⟨I,N,S,s⟩|⟨I,N,S⟩|⟨I,N,S,_⟩|⟨I,N⟩
   ·linarith only[e6,d9,h.q.ha,h.b0,e1,hg,hw,high.eq,I]
   ·linarith only[e6,d9,h.q.ha,h.b0,e1,hg,hw,high.eq,I]
   ·linarith only[e2,e6,d9,e1,e0,un,ut,hg,ie,la,hw,high.eq,I,N,S]
   ·linarith only[e2,e5,d9,e3,e1,e0,un,ut,uv,hg,ie,la,high.eq,I,N]
   ·linarith only[e2,d9,e3,e1,e0,un,ut,uv,hg,ie,la,high.eq,I,N,s]
   ·obtain D|D:=h.byR74 11;rcases h.vCases with F|⟨F,B,a5,a7,b8,b7⟩;obtain J|J:=step53 r 22;linarith only[e2,e5,e6,d9,h.q.ha,e0,un,ut,hg,ie,la,high.eq,I,S,J];rcases h.ueM high with ⟨O,a3⟩|O|⟨O,a3,b2,b3⟩|⟨O,a3,b2,b3⟩;linarith only[e2,e5,e4,d9,e3,e1,e0,av,high.eq,K,I,S,F,J,O];linarith only[e2,e5,e4,h.q.hi,e3,e0,un,ut,high.eq,K,I,S,F,J,O];linarith only[e2,e5,e4,e6,d9,e1,e0,h.pay.pole.1,ut,hg,high.eq,I,S,D,a3];linarith only[e4,e6,h.b0,e1,hg,high.eq,I,D,b2];linarith only[e4,hg,high.eq,I,D,B,a7];linarith only[e2,e5,d9,e3,e1,e0,un,ut,uv,ie,K,I,S,D]
   ·rcases h.vCases with D|⟨D,W,a2,a6,c2,c1⟩;linarith only[e2,e4,d9,e3,e0,un,ut,lm,high.eq,high.w2,K,I,N,S,D];linarith only[e2,e4,d9,e3,e0,h.pay.pole.1,high.eq,high.w2,K,I,N,S,D,W,c1]
   ·rcases se K I with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[e2,e5,e4,d9,e3,e0,un,ut,lm,high.eq,high.w2,high.w5,K,I,y7]
    ·linarith only[e2,e5,e4,d9,e3,e0,un,ut,lm,high.eq,high.w2,high.w5,K,N,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e5,e4,d9,e3,e1,e0,un,ut,lm,la,high.eq,high.w2,K,a4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e5,e4,d9,e3,e1,e0,un,ut,lm,la,high.eq,high.w2,K,a4,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e5,e4,d9,e3,e1,e0,un,ut,lm,la,high.eq,high.w2,K,a4,y]

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uAaJ {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.hc
  have e0:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨V,U,a0,b4⟩|⟨V,U,a0,b4,c8⟩|⟨V,U⟩|⟨V,U,a0⟩|⟨V,U⟩|⟨V,U,a0⟩|⟨V,U,a0⟩|⟨V,U⟩;linarith only[d9,e0,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ezr,erz,V,U,a0,b4];linarith only[d9,e0,h.q.hv.1,h.bi,h.so,un,ut,hmin,ezr,erz,V,U,a0,b4,c8];linarith only[d9,h.q.hL,h.q.hX,h.q.he.1,e0,h.q.hv.1,h.bi,h.cz,un,ut,hmin,ezr,erz,V,U];linarith only[d9,h.q.hL,h.q.hX,h.q.he.1,e0,h.q.hv.1,h.bi,un,ut,hmin,ezr,erz,V,U,a0];linarith only[d9,h.q.hL,h.q.hX,h.q.he.1,e0,h.bi,h.cz,un,ut,hmin,ezr,erz,hz.hw,V,U];linarith only[d9,h.q.hL,h.q.he.2,e0,h.bi,h.so,h.cz,un,ut,hmin,ez,kwz,V,U,a0];linarith only[d9,h.q.hL,h.q.hX,h.q.he.2,e0,h.bi,un,ut,hmin,ez,kz,kwz,V,U,a0];linarith only[d9,h.q.hL,h.q.hX,e0,h.q.hK,h.bi,h.cz,un,ut,hmin,ez,kz,kwz,V,U]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.hX
  have e0:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨V,U⟩|⟨V,U,a0⟩|⟨V,U,a0⟩|⟨V,U⟩;rcases hf with D|D;linarith only[h.q.hc,h.q.hL,d9,e0,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,ie,U,D];linarith only[h.q.hc,h.q.hL,d9,h.q.he.1,e0,h.bi,h.so,h.cz,un,ut,av,hmin,hg,ie,V,U,D];rcases hf with D|D;linarith only[h.q.hc,h.q.hL,d9,e0,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,ie,U,a0,D];linarith only[h.q.hc,h.q.hL,d9,h.q.he.1,e0,h.bi,h.so,h.cz,un,ut,av,hmin,hg,ie,U,a0,D];rcases hf with D|D;linarith only[h.q.hc,d9,e0,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,ie,V,U,a0,D];linarith only[h.q.hc,d9,e0,h.bi,h.so,h.cz,un,ut,av,hmin,hg,ie,her,V,U,a0,D];linarith only[h.q.hL,d9,e0,h.bi,h.cz,un,ut,uv,cm,hmin,ie,ef,gr,hw,V,U]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.hi
  have e3:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,N⟩|⟨I,N,S,s⟩|⟨I,N,S,s⟩|⟨I,N,S⟩;rcases nu with D|D;linarith only[e3,h.q.he.1,d9,h.bi,h.so,h.cz,un,ut,av,hmin,hg,ie,hs,hL,hX,I,N,D];linarith only[e3,d9,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,ie,hk,hL,xmu,I,N,D];rcases nu with D|D;linarith only[e3,h.q.he.1,d9,h.bi,h.so,h.cz,un,ut,av,hmin,hg,ie,hs,I,N,S,s,D];linarith only[e3,d9,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,ie,hk,I,N,S,s,D];rcases nu with D|D;linarith only[e3,h.q.he.1,d9,h.bi,h.so,h.cz,un,ut,av,hmin,hg,ie,hs,lmu,I,S,s,D];linarith only[e3,d9,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,ie,hk,lmu,xmu,I,s,D];linarith only[e3,h.q.he.1,d9,h.q.hr,h.bi,h.so,h.cz,un,ut,hmin,hs,rv,K,I,N,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[d9,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,hmin,ie,hk,hX,lmu,xmu,K,y,D];linarith only[d9,h.bi,h.so,h.cz,un,ut,uv,cm,hmin,ie,hk,rv,lmu,xmu,K,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.cz
  have e0:=h.q.hi
  have e1:=h.bi
  have e2:=h.q.hX
  have e3:=h.q.hL
  have e4:=h.q.hc
  have e6:=h.q.he.1
  have e7:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a4⟩|⟨K,a4⟩|⟨K,a4⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨I,N,S,s⟩|⟨I,N,S⟩|⟨I,N,S⟩|⟨I,N⟩|⟨I,N,S,s⟩|⟨I,N,S⟩|⟨I,N,S,_⟩|⟨I,N⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,I]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,I]
   ·linarith only[e4,e2,h.q.hv.1,h.so,d9,un,ut,yn,ya,hmin,hg,ie,la,hw,high.eq,I,N,S]
   ·linarith only[e4,e3,e2,e6,e0,e1,h.so,d9,un,ut,hmin,hg,ie,la,high.eq,I,N]
   ·linarith only[e4,e6,e0,e1,h.so,d9,un,ut,hmin,hg,ie,la,high.eq,I,N,S,s]
   ·linarith only[e4,e3,e6,e0,e1,h.so,d9,un,ut,hmin,hg,ie,la,high.eq,I,N,S]
   ·linarith only[e4,e2,e0,e1,d9,un,ut,uv,hmin,ie,high.w2,high.w5,K,I,N,S]
   ·rcases se K I with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.ubv high with ⟨D,W⟩|⟨D,W,a2,a6⟩|⟨D,W,a2,a6⟩|⟨D,W,a2,a6,c2⟩|⟨D,W,a2,a6,c2⟩;linarith only[e4,e3,e2,e0,h.q.hv.2,e1,d9,uv,hmin,ie,high.w2,high.w5,K,I,N,D];rcases h.vCases with F|⟨F,B,a5,a7,b8,b7⟩;linarith only[e4,e3,e2,e6,e0,e1,d9,e7,ut,hmin,high.eq,high.w2,K,I,N,W,F];linarith only[e4,e3,e2,e0,e1,d9,e7,hmin,ie,high.eq,high.w2,K,I,N,F,B,b7];rcases h.vCases with F|⟨F,B,a5,a7,b8,b7⟩;linarith only[e4,e3,e2,e0,h.q.ha,e1,d9,e7,ut,hmin,lm,high.eq,K,I,N,W,F];linarith only[h.q.he.2,e0,high.w2,a2,F,B];rcases h.vCases with F|⟨F,B,a5,a7,b8,b7⟩;linarith only[e4,e3,e2,e6,e0,e1,d9,e7,ut,hmin,lm,high.eq,K,I,N,W,F];linarith only[ie,high.w2,W,F,B];rcases h.vCases with F|⟨F,B,a5,a7,b8,b7⟩;linarith only[e4,e3,e2,e6,e0,e1,d9,e7,ut,hmin,lm,high.eq,K,I,N,W,F];linarith only[ie,high.w2,W,F,B]
    ·linarith only[e4,e3,e2,e0,e1,d9,un,ut,uv,hmin,ie,high.w2,high.w5,K,N,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 K with D|⟨D,W⟩|D;linarith only[e3,e2,e6,e0,e1,h.so,d9,un,ut,hmin,ie,la,high.eq,K,a4,y,D];linarith only[e2,e6,e0,e1,h.so,d9,un,ut,hmin,ie,la,high.eq,K,a4,y,D,W];linarith only[e3,e2,e0,e1,d9,un,ut,uv,hmin,ie,high.w2,high.w5,K,a4,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 K with D|⟨D,W,a2⟩|D;linarith only[e3,e2,e6,e0,e1,h.so,d9,un,ut,cm,hmin,ie,la,high.eq,K,y,D];linarith only[e6,e0,e1,h.so,d9,un,ut,cm,hmin,lm,la,high.w2,K,y,D,W,a2];linarith only[e3,e2,e0,e1,d9,un,ut,uv,cm,hmin,ie,high.w2,high.w5,K,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e3,e2,e0,e1,h.so,d9,un,ut,cm,hmin,ie,lm,la,high.eq,high.w2,a4,y]

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section


section UnitBranchG32rangei0b068
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uC9D:Rules53 .g 32 ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.hc
  have e0:=h.cz
  have e1:=h.bi
  have e2:=h.pay.pole.1
  have e4:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨V,U,a0,b4⟩|⟨V,U⟩|⟨V,U⟩|⟨V,U⟩|⟨V,U⟩
  ·rcases h.ucJ with ⟨D,W⟩|⟨D,W⟩|⟨D,W,a2,a6⟩|⟨D,W,a2,a6⟩|⟨D,W,a2,a6⟩|⟨D,W,a2,a6⟩|⟨D,W,a2,a6⟩
   ·linarith only[d9,e4,e1,h.so,e0,re,yn,ez,ezr,erz,V,U,b4,D]
   ·obtain F|F:=step53 r 0
    ·obtain J|J:=step53 k (-1);linarith only[d9,h.q.he.1,e4,h.q.hr,h.so,e0,e2,ut,ay,ez,V,U,b4,W,J];linarith only[d9,h.q.hi,e1,e0,e2,un,yn,ezr,V,U,b4,F,J]
    ·rcases h.vCases with J|⟨J,o,b6,c0,c7,c3⟩
     ·obtain O|O:=ubS (ubj a) (by decide) 0;linarith only[d9,e1,e0,e2,ut,ay,ez,erz,V,U,b4,W,F,J,O];linarith only[d9,e1,h.so,e0,e2,ut,ez,erz,V,U,b4,F,J,O]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      linarith only[d9,h.q.hi,e1,e0,e2,yn,V,U,b4,W,J,o,c3,ve,vr]
   ·linarith only[d9,e1,h.so,e0,e2,ut,yn,ez,erz,kz,V,U,b4,W,a2]
   ·linarith only[d9,e1,h.so,e0,e2,ut,yn,ez,erz,kz,V,U,b4,W,a2]
   ·linarith only[d9,e1,h.so,e0,e2,ut,yn,ez,erz,kz,V,U,b4,W,a2]
   ·linarith only[d9,e1,h.so,e0,e2,ut,yn,ez,erz,kz,V,U,b4,W,a2]
   ·linarith only[d9,e1,h.so,e0,e2,ut,yn,ez,erz,kz,V,U,b4,W,a2]
  ·linarith only[d9,h.q.hL,e4,h.q.hv.2,h.q.hr,e1,e0,un,ut,yn,ez,erz,V,U]
  ·linarith only[d9,h.q.hL,e4,h.q.hv.2,h.q.hr,e1,e0,un,ut,yn,ez,erz,V,U]
  ·linarith only[d9,h.q.hL,e4,h.q.hv.2,h.q.hr,e1,e0,un,ut,yn,ez,erz,V,U]
  ·linarith only[d9,h.q.hL,h.q.he.2,h.q.hi,e1,h.so,e0,un,ut,yn,ez,kwz,V,U]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e1:=h.q.hL
  have e2:=h.q.hi
  have e4:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨V,U⟩|⟨V,U⟩|⟨V,U,a0⟩|⟨V,U,a0⟩|⟨V,U⟩;rcases hf with D|D;linarith only[e1,e2,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,yn,cm,hg,ie,U,D];linarith only[e1,e4,e2,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,V,U,D];rcases h.far1 hg more V with D|D;rcases hf with F|F;linarith only[e1,e4,e2,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,V,U,F];obtain J|J:=h.byR74 17;linarith only[e1,h.q.hv.1,h.bi,h.so,h.cz,un,ut,av,yn,cm,hg,ie,V,U,F,J];linarith only[e1,e4,e2,h.bi,h.so,h.cz,un,ut,av,yn,cm,ie,V,U,F,J];linarith only[e1,e4,e2,h.bi,h.so,h.cz,un,ut,yn,cm,ie,gr,V,U,D];rcases hp with D|⟨D,W⟩|D;linarith only[V,D];linarith only[e4,e2,h.bi,h.cz,un,ut,yn,cm,hg,ie,ef,gr,V,a0,W];linarith only[e1,h.q.he.2,e2,h.bi,h.cz,un,ut,yn,cm,ie,ef,gr,hw,a0,D];linarith only[e1,e2,h.bi,h.cz,un,ut,uv,yn,cm,ie,ef,gr,hw,V,a0];linarith only[e1,e2,h.bi,h.cz,un,ut,uv,yn,cm,ie,ef,gr,hw,V,U]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.he.1
  have e3:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨I,N⟩|⟨I,N,S,s⟩|⟨I,N,S,s⟩|⟨I,N,S⟩;rcases nu with D|D;linarith only[e3,d9,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hs,hL,I,N,D];linarith only[e3,d9,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hs,hL,I,N,D];rcases nu with D|D;linarith only[e3,d9,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hs,I,N,s,D];linarith only[e3,d9,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hs,I,N,s,D];rcases nu with D|D;linarith only[e3,d9,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hs,I,N,s,D];linarith only[e3,d9,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hs,I,N,s,D];linarith only[e3,d9,h.q.hi,h.q.hr,h.bi,h.so,h.cz,un,ut,yn,ie,hs,K,I,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[d9,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,cm,ie,hk,hL,lmu,K,y,D];linarith only[d9,h.q.hi,h.bi,h.so,h.cz,h.oddLimit,un,ut,yn,cm,ie,hk,lmu,K,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.cz
  have e0:=h.bi
  have e1:=h.q.hc
  have e2:=h.q.hL
  have e3:=h.so
  have e4:=h.q.hi
  have e5:=h.q.he.1
  have e6:=h.q.hv.1
  have e7:=h.q.ha
  have e8:=h.pay.pole.1
  have e9:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a4⟩|⟨K,a4⟩|⟨K,a4⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨I,N,S,s⟩|⟨I,N,S⟩|⟨I,N,S⟩|⟨I,N⟩|⟨I,N,S,s⟩|⟨I,N,S⟩|⟨I,N,S,_⟩|⟨I,N⟩
   ·linarith only[e6,h.q.hv.2,e7,h.b0,e3,hg,hw,high.eq,I]
   ·linarith only[e6,h.q.hv.2,e7,h.b0,e3,hg,hw,high.eq,I]
   ·linarith only[e1,e9,e6,e3,d9,un,ut,yn,hg,ie,la,hw,high.eq,I,N,S]
   ·obtain D|D:=h.byR74 14;obtain F|F:=step53 k 17;linarith only[e1,e2,e6,e0,e3,d9,un,ut,ay,hg,ie,la,high.eq,I,N,F];linarith only[e1,e2,e9,e0,d9,un,ut,av,yn,hg,la,high.eq,I,N,D,F];obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[e1,e2,e5,e4,e0,d9,un,ut,ay,ie,high.eq,K,I,N,D,F];linarith only[e1,e2,e5,e4,e0,e3,d9,un,ut,ya,hg,ie,high.eq,I,N,F]
   ·obtain D|D:=step53 r 25;linarith only[e1,e9,e6,e7,e3,d9,un,ut,yn,hg,ie,high.eq,I,N,s,D];linarith only[e1,e5,e4,e0,e3,d9,un,ut,yn,ie,K,I,N,s,D]
   ·obtain D|D:=step53 r 22;linarith only[e1,e2,e6,e3,d9,un,ut,av,yn,hg,ie,la,high.eq,I,S,D];obtain F|F:=h.byR74 11;rcases h.vCases with J|⟨J,o,b6,c0,c7,c3⟩;rcases h.ueM high with ⟨O,a3⟩|O|⟨O,a3,b2,b3⟩|⟨O,a3,b2,b3⟩;linarith only[e1,e2,e0,e3,d9,av,ay,ie,high.eq,K,I,S,D,F,J,O];linarith only[e1,e2,e4,e0,d9,un,ut,yn,high.eq,K,I,S,D,F,J,O];linarith only[e1,e2,e9,e6,e3,d9,e8,ut,ay,hg,ie,high.eq,I,S,F,a3];linarith only[e9,e6,h.b0,e3,hg,high.eq,I,F,b2];linarith only[e9,hg,high.eq,I,F,o,c0];obtain J|J:=step53 w 42;obtain O|O:=ubS (ubj a) (by decide) 0;linarith only[e1,e2,e5,e4,e0,d9,un,ut,ay,ie,high.eq,K,I,S,F,O];linarith only[e1,e2,e5,e4,e0,d9,un,ut,ie,K,I,S,F,J,O];obtain O|O:=step53 k 21;linarith only[e1,e2,e6,e0,e3,d9,un,ut,ay,ie,high.eq,K,I,S,F,O];linarith only[e1,e2,e4,e0,e3,d9,un,ut,ay,ie,high.eq,K,I,S,J,O]
   ·rcases h.ubv high with ⟨D,W⟩|⟨D,W,a2,a6⟩|⟨D,W,a2,a6⟩|⟨D,W,a2,a6,c2⟩|⟨D,W,a2,a6,c2⟩;linarith only[e1,h.b0,e0,d9,av,yn,ay,ie,lm,high.eq,high.w2,K,I,N,S,D];obtain F|F:=h.byR74 10;linarith only[e1,e6,e7,e0,d9,e8,ut,yn,ie,lm,high.w2,K,I,N,S,F];rcases h.vCases with J|⟨J,o,b6,c0,c7,c3⟩;linarith only[e1,e5,e4,e0,d9,e8,ut,yn,high.eq,K,I,N,S,W,F,J];linarith only[e1,e4,e0,d9,e8,yn,ie,high.eq,K,I,N,S,F,J,o,c3];linarith only[e1,e4,e0,d9,e8,ut,ay,ie,high.eq,high.w2,high.w5,K,I,N,S,W];obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[e6,ay,ie,lm,high.eq,W,F];linarith only[e1,e4,e0,d9,e8,ut,ie,lm,high.eq,K,I,N,S,W,a2,F];obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[e6,ay,ie,lm,high.eq,W,F];linarith only[e1,e4,e0,d9,e8,ut,ie,lm,high.eq,K,I,N,S,W,a2,F]
   ·rcases se K I with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[e1,e2,e5,e4,e0,d9,un,ut,yn,ie,lm,high.eq,high.w2,K,I,y7]
    ·linarith only[e1,e2,e5,e4,e0,d9,un,ut,yn,ie,lm,high.eq,high.w2,K,N,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 K with D|⟨D,W⟩|D;linarith only[e2,e5,e7,e0,e3,d9,un,ut,av,yn,ie,high.eq,K,a4,y,D];linarith only[e5,e7,e0,e3,d9,un,ut,av,yn,ie,high.eq,K,a4,y,D,W];linarith only[e2,e5,e4,e0,d9,un,ut,yn,ie,lm,high.eq,high.w2,K,a4,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 K with D|⟨D,W,a2⟩|D;linarith only[e2,e5,e7,e0,e3,d9,un,ut,av,yn,ie,high.eq,K,a4,y,D];linarith only[e5,e6,e0,e3,d9,un,ut,av,yn,ie,high.eq,high.w2,K,a4,y,W];linarith only[e2,e5,e4,e0,d9,un,ut,yn,ie,lm,high.eq,high.w2,K,a4,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[e2,e5,e0,e3,d9,un,ut,yn,cm,ie,lm,la,high.eq,high.w2,a4,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitBranchG32rangei0b068

end
section


section UnitBranchE128den67
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uC9A:EvenRules53 128 ⟨83707998,72780253,-135474716,39326998,28410960,-9290281,-38604974,-2887888,9472589,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases h.vCases with D|⟨D,W,a2,a6,c2,c1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.b0,h.so,h.oddLimit,un,ut,erz,hz.hw,D]
  ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
   obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,kz,D,ve,vr,vw,F];linarith only[ya,W,F]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.hc
  have e0:=h.q.he.2
  have e1:=h.bi
  have e2:=h.pay.pole.1
  have e3:=h.q.hi
  have e6:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with D|⟨D,W,a2,a6,c2,c1⟩;obtain F|F:=step53 k 0;obtain J|J:=ubS (ubj a) (by decide) 1;obtain O|O:=step53 r 0;linarith only[d9,e1,h.oddLimit,re,un,ut,uk,hg,ie,hw,D,O];obtain Q|Q:=step53 i 0;linarith only[d9,e0,h.q.hv.1,h.b0,h.so,un,ut,hg,F,J,O,Q];linarith only[d9,e0,h.b0,h.so,un,ut,hg,hw,D,J,O,Q];obtain O|O:=step53 k (-1);linarith only[d9,e0,h.q.hv.1,e6,h.b0,h.so,h.limit,un,ut,ya,hg,J,O];obtain Q|Q:=step53 i 0;linarith only[d9,e0,h.q.hv.1,h.b0,h.so,h.oddLimit,un,ut,hg,F,J,Q];obtain j|j:=h.byR74 0;linarith only[d9,e0,e1,h.oddLimit,un,ut,hg,hw,D,O,Q,j];linarith only[d9,h.q.hv.1,e6,h.b0,h.so,h.limit,un,ut,ya,hg,ie,F,j];obtain J|J:=h.byR74 0;linarith only[d9,e0,e3,e1,h.oddLimit,un,ut,hg,hw,D,F,J];linarith only[d9,e0,e3,h.b0,h.so,h.oddLimit,un,ut,hg,hw,D,J];obtain F|F:=ubS (ubj a) (by decide) 0;obtain J|J:=step53 k 2;obtain O|O:=ubV hb0 (by decide) 0;obtain Q|Q:=step53 w (-1);obtain j|j:=step53 k 1;linarith only[d9,e0,e3,e1,e2,un,hg,D,a2,a6,F,j];linarith only[d9,e0,e3,e1,e2,un,hg,D,a2,F,Q,j];obtain j|j:=h.byR74 0;linarith only[e0,a6,O,Q,j];linarith only[d9,e6,h.b0,h.so,e2,un,hg,ie,D,F,J,j];linarith only[e6,hw,D,J,O];obtain O|O:=h.byR74 0;obtain Q|Q:=ubV hb0 (by decide) 0;linarith only[d9,e0,e3,e1,e2,un,hg,D,F,J,O,Q];linarith only[d9,e0,e6,e1,e2,un,hg,hw,D,F,O,Q];obtain Q|Q:=step53 k 3;obtain j|j:=ubV hb0 (by decide) 0;linarith only[d9,e0,e3,e1,e2,un,hg,D,a6,F,J,j];linarith only[e6,hw,D,Q,j];obtain j|j:=h.byR74 1;obtain l|l:=ubV hb0 (by decide) 0;linarith only[d9,e0,e3,e1,e2,un,hg,D,F,Q,j,l];linarith only[d9,e0,e6,e1,e2,un,hg,hw,D,F,j,l];obtain l|l:=step53 k 4;linarith only[d9,e3,e1,e2,un,hg,ie,D,a6,F,j,l];obtain a1|a1:=h.byR74 2;linarith only[d9,e0,e3,e1,e2,un,hg,hw,D,F,l,a1];linarith only[d9,e3,h.b0,h.so,e2,un,hg,ie,hw,D,F,a1];linarith only[ya,W,F]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.pay.pole.1
  have e0:=h.q.hc
  have e1:=h.bi
  have e2:=h.q.he.2
  have e5:=h.q.hi
  have e6:=h.q.hv.2
  have e7:=h.q.hv.1
  have e8:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with D|⟨D,W,a2,a6,c2,c1⟩;obtain F|F:=ubV hb0 (by decide) 2;obtain J|J:=h.byR74 50;linarith only[e2,e7,e6,h.q.ha,h.b0,h.so,hg,high.eq,F,J];obtain O|O:=step53 k 76;linarith only[h.b0,h.so,un,ut,ya,cm,hg,ie,high.eq,D,F,J,O];obtain Q|Q:=ubS (ubj a) (by decide) 0;linarith only[e2,e5,h.so,un,ut,cm,hg,la,high.eq,D,F,O,Q];linarith only[e2,h.b0,h.so,un,ut,ya,cm,hg,high.eq,D,F,O,Q];rcases h.bucket hg with J|⟨J,o⟩|⟨J,o⟩|⟨J,o⟩;rcases h.ubv high.toHigh53 with ⟨O,a3⟩|⟨O,a3,b2,b3⟩|⟨O,a3,b2,b3⟩|⟨O,a3,b2,b3,c4⟩|⟨O,a3,b2,b3,c4⟩;linarith only[e0,e8,e1,un,ya,ie,lm,high.eq,high.w5,D,F,J,O];linarith only[e0,e5,e1,d9,un,ya,lm,high.eq,D,F,J,a3,b2];linarith only[e0,e5,e1,d9,un,ya,lm,high.eq,high.w5,D,F,J,a3];obtain Q|Q:=h.byR74 43;linarith only[e0,e1,d9,un,ya,ie,lm,high.eq,high.w5,D,F,J,Q];rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with j|j|j;linarith only[e0,e1,d9,un,ya,ie,high.eq,high.w5,D,F,J,Q,j];linarith only[e8,high.eq,J,a3,Q,j];obtain l|l:=step53 p 810;obtain a1|a1:=step53 r 89;linarith only[e7,e6,hg,ie,high.eq,high.w5,j,a1];linarith only[e0,e1,d9,un,ya,ie,high.eq,high.w5,D,F,J,b3,l,a1];obtain a1|a1:=step53 r 89;linarith only[e7,e6,hg,ie,high.eq,high.w5,j,a1];rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with a8|a8|a8;linarith only[e0,e1,d9,un,ya,ie,high.eq,high.w5,D,F,J,a1,a8];linarith only[e0,e5,e1,d9,un,ya,high.eq,D,F,J,b2,a1,a8];obtain b1|b1:=step53 k 107;linarith only[e0,e1,d9,un,ya,ie,high.eq,high.w5,D,F,J,a8,b1];linarith only[e0,e8,e1,d9,un,ya,ie,high.eq,high.w5,D,F,J,b1];obtain Q|Q:=h.byR74 43;linarith only[e0,e1,d9,un,ya,ie,lm,high.eq,high.w5,D,F,J,Q];rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with j|j|j;linarith only[e0,e1,d9,un,ya,ie,high.eq,high.w5,D,F,J,Q,j];linarith only[e8,high.eq,J,a3,Q,j];obtain l|l:=step53 p 810;obtain a1|a1:=step53 r 89;linarith only[e7,e6,hg,ie,high.eq,high.w5,j,a1];linarith only[e0,e1,d9,un,ya,ie,high.eq,high.w5,D,F,J,b3,l,a1];obtain a1|a1:=step53 r 89;linarith only[e7,e6,hg,ie,high.eq,high.w5,j,a1];rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with a8|a8|a8;linarith only[e0,e1,d9,un,ya,ie,high.eq,high.w5,D,F,J,a1,a8];linarith only[e0,e5,e1,d9,un,ya,high.eq,D,F,J,b2,a1,a8];obtain b1|b1:=step53 k 107;linarith only[e0,e1,d9,un,ya,ie,high.eq,high.w5,D,F,J,a8,b1];linarith only[e0,e8,e1,d9,un,ya,ie,high.eq,high.w5,D,F,J,b1];linarith only[e2,h.b0,h.so,un,ut,ya,lm,la,high.eq,high.w2,D,J,o];obtain O|O:=h.byR74 127;linarith only[e2,e7,e6,h.q.ha,lm,J,O];linarith only[h.b0,h.so,un,ut,ya,lm,la,high.eq,high.w2,D,J,o,O];linarith only[e2,h.b0,h.so,un,ut,ya,cm,lm,la,high.eq,high.w2,D,o];obtain F|F:=ubS (ubj a) (by decide) 0;obtain J|J:=ubV hb0 (by decide) 2;obtain O|O:=h.byR74 51;linarith only[e2,hg,high.eq,W,a6,J,O];linarith only[e5,h.b0,h.so,d9,un,cm,ie,high.eq,D,W,F,J,O];rcases h.bucket hg with O|⟨O,a3⟩|⟨O,a3⟩|⟨O,a3⟩;linarith only[e0,e2,e5,e1,d9,un,high.eq,high.w2,D,W,F,J,O];linarith only[e2,e5,h.b0,h.so,d9,un,high.eq,high.w2,D,W,F,O,a3];obtain Q|Q:=h.byR74 128;linarith only[e2,e6,high.eq,high.w2,D,W,O,Q];linarith only[e5,h.b0,h.so,d9,un,ie,high.eq,D,W,F,O,a3,Q];linarith only[e2,e5,h.b0,h.so,d9,un,cm,high.eq,high.w2,D,W,F,a3];linarith only[ya,W,F]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end UnitBranchE128den67

end
