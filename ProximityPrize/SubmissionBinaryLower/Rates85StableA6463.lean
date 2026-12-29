import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
noncomputable section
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
