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
theorem uBRv:Rules53 .g 1024 ⟨1871996560201537536,0,-5251474460037371904,1157787829683142320,1467949400335543632,-2625737230018685952,-714208730518395216,0,47620012528588093,1223886272522319872,0,376870334908574208,-775581318963117776,0,73755347806292022,0,53465871993417936⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.hc
  have e6:=h.bi
  have e8:=h.q.hv.1
  have e9:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨S,W,a3,a8⟩|⟨S,W⟩|⟨S,W⟩|⟨S,W⟩|⟨S,W⟩
  ·rcases h.ucJ with ⟨D,O⟩|⟨D,O⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩
   ·obtain F|F:=h.byT74 0;linarith only[h.so,e5,e6,e8,ezr,F,S,W,a8,ez,D];linarith only[S,ez,re,ezr,e5,e6,h.so,un,W,a8,F]
   ·obtain F|F:=step53 k (-1)
    ·linarith only[e9,re,e5,h.so,e8,S,ut,W,a8,F]
    ·rcases h.vCases with I|⟨I,a2,b3,b1,b4,b6⟩
     ·obtain Q|Q:=step53 r 0;linarith only[S,I,ezr,e5,e6,Q,F,h.pay.pole.1,re,W,a8];obtain j|j:=ubS (ubj a) (by decide) 0;linarith only[O,S,j,I,e5,e6,ay,ez,ut,W,a8,erz,Q];obtain l|l:=step53 e 0;linarith only[F,l,S,e5,e6,I,Q,ut,W,a8];linarith only[S,erz,l,e5,e6,ez,e8,ut,W,a8,h.oddLimit,j]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      linarith only[S,O,ez,vr,e9,e5,e6,h.q.hi,ut,W,a8,a2]
   ·linarith only[h.so,O,ez,S,e5,e6,h.q.hi,V,h.pay.pole.1,ut,W,a8,ezr]
   ·linarith only[V,ez,S,ut,e5,e6,h.q.hi,h.q.he.1,h.so,W,a8,O]
   ·linarith only[V,ez,S,ut,e5,e6,h.q.hi,h.q.he.1,h.so,W,a8,O]
   ·linarith only[V,ez,S,e5,e6,erz,h.q.he.1,ut,W,a8,h.so,O]
   ·linarith only[V,ez,S,e5,e6,h.so,h.q.he.1,erz,ut,W,a8,O]
  ·linarith only[ez,h.q.hr,e5,e6,erz,e9,ut,h.q.hL,W,e8,S]
  ·linarith only[ez,h.q.hr,e5,e6,erz,e9,ut,h.q.hL,W,e8,S]
  ·linarith only[ez,h.q.hr,e5,e6,erz,e9,ut,h.q.hL,W,e8,S]
  ·linarith only[e8,ez,kwz,e5,e6,kz,ut,h.q.hL,W,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.he.2
  have e6:=h.bi
  have e7:=h.q.hL
  have e9:=h.q.hv.2
  have f0:=h.q.hi
  have g1:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨S,W⟩|⟨S,W⟩|⟨S,W,a3⟩|⟨S,W,a3⟩|⟨S,W⟩;rcases hf with D|D;linarith only[f0,D,e5,h.q.hK,h.so,h.q.hc,e6,e9,ut,e7,W,hg];linarith only[h.q.hK,D,e5,h.so,h.q.ha,h.q.hc,e6,e9,g1,ut,e7,W,hg];rcases hf with D|D;linarith only[h.so,S,e9,f0,h.q.hc,e6,e5,D,ut,e7,W,hg];obtain F|F:=h.byR74 562;linarith only[g1,S,e5,h.so,h.q.ha,e9,h.b0,D,F,hg];rcases h.vCases with I|⟨I,a2,b3,b1,b4,b6⟩;rcases h.bucket hg with Q|⟨Q,a5⟩|⟨Q,a5⟩|⟨Q,a5⟩;linarith only[cm,S,ie,ut,F,Q,e6,h.so,I,e7,W,e5];linarith only[g1,S,a5,h.q.ha,D,e5,e6,h.so,e9,ut,e7,W,Q];linarith only[a5,e9,h.so,h.q.ha,D,S,e6,e5,g1,ut,e7,W,Q];linarith only[S,e9,h.so,h.q.ha,a5,D,e6,e5,g1,ut,e7,W,Q];obtain Q|Q:=h.byR74 563;linarith only[hg,S,Q,b1,e5,D,a2];linarith only[cm,S,e9,a2,f0,h.so,e6,e5,D,ut,e7,W,Q];rcases id hp with D|⟨D,O⟩|D;linarith only[D,S];linarith only[h.so,ie,e5,her,gr,e6,cm,f0,ut,O,a3,S];linarith only[hw,ie,e5,her,gr,e6,cm,f0,ut,e7,a3,D];linarith only[hw,ie,e5,her,gr,e6,ut,cm,f0,e7,a3,S];linarith only[hw,ie,e5,her,gr,e6,cm,f0,ut,e7,W,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.he.2
  have e6:=h.bi
  have e7:=h.q.hv.2
  have e8:=h.so
  have f0:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,U⟩|⟨J,U,B,o⟩|⟨J,U,B,o⟩|⟨J,U,B⟩
   ·rcases nu with D|D;linarith only[hk,e7,e8,h.q.ha,D,h.q.hc,e6,e5,f0,ut,J,U,lmu,hg];linarith only[e8,hk,e7,h.q.hi,D,h.q.hc,e6,e5,ut,J,U,lmu,hg]
   ·rcases nu with D|D;linarith only[hk,e7,e8,h.q.ha,D,h.q.hc,e6,e5,f0,ut,o,J,hg,U];linarith only[e8,hk,e7,h.q.hi,D,h.q.hc,e6,e5,ut,o,J,hg,U]
   ·rcases nu with D|D;linarith only[hk,e7,e8,h.q.ha,J,h.q.hc,e6,e5,f0,ut,hg,D,lmu,o];linarith only[e8,hk,e7,h.q.hi,J,h.q.hc,e6,e5,ut,hg,D,lmu,o]
   ·rcases nu with D|D
    ·linarith only[hk,e7,e8,rv,D,K,e6,e5,av,h.pay.pole.1,un,re,cm,lmu,B]
    ·rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩
     ·rcases h.uCases with I|⟨I,a2,b3,b1,b4⟩;rcases uca nuq with Q|⟨Q,a5⟩;linarith only[e8,hk,e5,F,D,K,e6,e7,ut,cm,J,Q,B];obtain j|j:=step53 k (-1);linarith only[e7,re,f0,ie,h.b0,e8,hk,j];linarith only[re,F,e5,hk,K,e6,j,ut,cm,J,B];linarith only[uk,hk,e5,a2,K,e6,uv,e7,cm,J,ur,I,B]
     ·have vr:=hv F
      rcases uca nuq with I|⟨I,a2⟩;linarith only[e8,hk,e7,D,K,e6,h.q.hi,e5,ut,cm,J,I,B];obtain Q|Q:=h.byR74 0;linarith only[vr,e5,Q];linarith only[Q,ie,h.q.hi,e5,K,e6,e8,ut,cm,J,hk,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[hk,e7,e8,h.q.ha,D,f0,e6,e5,cm,ut,y,hL,lmu,K];linarith only[e8,hk,e7,D,e5,e6,cm,re,ut,y,rv,lmu,K]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.he.2
  have e6:=h.bi
  have e7:=h.q.hv.2
  have e8:=h.q.hv.1
  have e9:=h.q.hL
  have f0:=h.so
  have g0:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a4⟩|⟨K,a4⟩|⟨K,a4⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,U,B,o⟩|⟨J,U,B⟩|⟨J,U,B⟩|⟨J,U⟩|⟨J,U,B,o⟩|⟨J,U,B⟩|⟨J,U,B,_⟩|⟨J,U⟩
   ·linarith only[hw,high.eq,h.b0,e7,e8,f0,h.q.ha,J,hg]
   ·linarith only[e8,h.q.ha,e7,J,h.b0,hw,f0,high.eq,hg]
   ·linarith only[hw,f0,e8,la,e5,g0,ut,e7,hg,high.eq,U,B,J]
   ·rcases h.uCases with D|⟨D,O,V,a0,c2⟩;obtain F|F:=h.byR74 460;linarith only[F,high.eq,e5,e7,e8,g0,hg,la,ut,e9,U,J];linarith only[f0,high.eq,la,e5,e7,g0,e6,J,F,hg,ut,e9,U];linarith only[e5,high.eq,f0,V,e7,g0,hg,uv,O,e8,e9,U,e6,J]
   ·linarith only[e6,high.eq,f0,e7,la,g0,e5,hg,e8,ut,U,o,J]
   ·linarith only[f0,la,e7,high.eq,g0,e6,hg,e5,e8,ut,e9,B,J]
   ·rcases h.ubv high with ⟨D,O⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0,c2⟩|⟨D,O,V,a0,c2⟩;rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;rcases h.cash67 with I|⟨I,a2⟩;linarith only[D,I];obtain Q|Q:=h.byT74 0;linarith only[e7,cm,D,high.eq,K,e6,e5,av,uv,Q,U,B,lm,J];linarith only[cm,e5,Q,high.eq,e7,K,e6,F,high.w2,lm,U,B,J];linarith only[D,b5];obtain F|F:=h.byR74 340;linarith only[e8,e7,h.q.ha,lm,hg,e5,F];rcases h.vCases with I|⟨I,a2,b3,b1,b4,b6⟩;linarith only[e5,I,F,high.eq,K,e6,O,cm,ut,U,B,J];linarith only[e5,high.w2,I,high.eq,K,e6,e7,cm,ut,U,B,a2,J];rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;obtain I|I:=step53 b 0;linarith only[cm,h.q.ha,lm,K,I,e5,O,F,ut,U,B,high.eq,J];linarith only[e6,F,e5,O,I];linarith only[h.q.hi,V,high.w2,e5,F,a1];obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[e8,high.eq,lm,ie,O,ay,F];obtain I|I:=step53 k 852;linarith only[e8,high.eq,I,lm,K,e7,ie,J];linarith only[V,cm,O,ie,g0,e6,high.eq,I,ut,U,B,lm,J];obtain F|F:=ubS (ubj a) (by decide) 0;linarith only[O,ay,high.eq,e8,lm,ie,F];obtain I|I:=step53 k 852;linarith only[lm,e7,I,high.eq,K,e8,ie,J];linarith only[high.eq,ie,lm,J,g0,e6,O,V,ut,U,B,I,cm]
   ·rcases se K J with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lm,e7,high.eq,K,e6,e5,cm,high.w2,ut,e9,y7,high.w5,J]
    ·linarith only[ge8,lm,ut,e7,K,e6,e5,cm,high.w2,high.w5,high.eq,e9,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 K with D|⟨D,O⟩|D;linarith only[e8,high.eq,e7,a4,e6,D,la,e5,f0,ut,e9,y,K];linarith only[f0,la,a4,high.eq,e7,e6,K,e5,e8,ut,O,y,D];rcases h.ubv high with ⟨F,a1⟩|⟨F,a1,a9,b2⟩|⟨F,a1,a9,b2⟩|⟨F,a1,a9,b2,b5⟩|⟨F,a1,a9,b2,b5⟩;linarith only[a4,e7,high.w2,lm,av,e6,e5,K,high.eq,F,e9,y,uv,D];linarith only[a9,a4,e8,high.eq,e5,e6,K,ie,ut,e9,y,high.w2,D];rcases h.vCases with I|⟨I,a2,b3,b1,b4,b6⟩;linarith only[a4,K,h.q.ha,lm,e6,e5,a1,I,ut,e9,y,high.eq,D];linarith only[a9,h.q.hi,high.w2,e5,I,a2];linarith only[e5,a9,high.eq,lm,a1,e6,a4,K,ut,e9,y,ie,D];linarith only[a4,K,a1,high.eq,a9,e6,e5,lm,ut,e9,y,ie,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 K with D|⟨D,O,V⟩|D;linarith only[e8,a4,e7,D,e6,high.eq,la,e5,f0,ut,e9,y,K];linarith only[a4,la,e7,high.eq,e8,e6,e5,K,f0,ut,O,y,D];linarith only[D,K,lm,e5,high.eq,e6,high.w5,cm,high.w2,e7,ut,e9,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[high.eq,e7,high.w2,a4,lm,la,e5,f0,e6,ut,e9,y,K]
theorem uBRw:Rules53 .g 1024 ⟨2094931868703832064,2094931868703832064,-5898343508365637632,1294326688974542644,1654845065208276172,-2949171754182818816,-800605179729289420,0,54420533233798232,1353196581775112192,0,0,-874603765263881276,0,83740001551829165,0,59960417672951624⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨S,W,a3,a8⟩|⟨S,W⟩|⟨S,W⟩|⟨S,W⟩|⟨S,W⟩;linarith only[S,erz,ezr,h.q.hc,un,W,a8];linarith only[un,h.q.hc,erz,ezr,h.q.hL,W,S];linarith only[un,h.q.hc,erz,ezr,h.q.hL,W,S];linarith only[un,h.q.hc,erz,ezr,h.q.hL,W,S];linarith only[ez,kwz,h.q.hc,h.q.hi,kz,uk,h.q.hL,W,uv,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.he.2
  have e6:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨S,W⟩|⟨S,W⟩|⟨S,W,a3⟩|⟨S,W,a3⟩|⟨S,W⟩;rcases hf with D|D;linarith only[h.q.hi,D,e5,h.q.hK,h.so,h.q.hc,h.b0,h.q.hv.2,uv,e6,W,hg];linarith only[S,D,e5,h.so,h.q.hc,h.b0,h.q.hv.2,av,un,e6,W,hg];rcases hf with D|D;linarith only[h.so,S,h.q.hv.2,h.q.hi,h.q.hc,h.b0,e5,D,uv,e6,W,hg];linarith only[h.so,S,e5,h.q.hv.2,h.q.hc,h.b0,av,D,un,e6,W,hg];rcases id hp with D|⟨D,O⟩|D;linarith only[D,S];linarith only[h.so,ie,e5,her,gr,h.b0,cm,h.q.hi,uv,O,a3,S];linarith only[hw,ie,e5,her,gr,cm,h.q.hi,uv,e6,a3,D];linarith only[hw,ie,e5,her,gr,cm,uv,h.q.hi,e6,a3,S];linarith only[hw,ie,e5,her,gr,uv,cm,h.q.hi,e6,W,S]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.he.2
  have e6:=h.q.hv.2
  have e7:=h.so
  have e8:=h.b0
  have e9:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,U⟩|⟨J,U,B,o⟩|⟨J,U,B,o⟩|⟨J,U,B⟩
   ·rcases nu with D|D;linarith only[hk,e6,e7,D,h.q.hc,e8,e5,av,un,J,U,lmu,hg];linarith only[e7,hk,e6,e9,D,h.q.hc,e8,e5,uv,J,U,lmu,hg]
   ·rcases nu with D|D;linarith only[hk,e6,e7,D,h.q.hc,e8,e5,av,un,o,J,hg,U];linarith only[e7,hk,e6,e9,D,h.q.hc,e8,e5,uv,o,J,hg,U]
   ·rcases nu with D|D;linarith only[hk,e6,e7,J,h.q.hc,e8,e5,av,un,hg,D,lmu,o];linarith only[e7,hk,e6,e9,J,h.q.hc,e8,e5,uv,hg,D,lmu,o]
   ·rcases nu with D|D
    ·linarith only[hk,e6,e7,rv,D,K,e8,e5,av,un,cm,lmu,B]
    ·rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩
     ·rcases h.uCases with I|⟨I,a2,b3,b1,b4⟩;rcases uca nuq with Q|⟨Q,a5⟩;linarith only[e7,hk,e5,F,D,K,e8,e6,I,cm,J,Q,B];obtain j|j:=step53 k (-1);linarith only[e6,re,h.q.hv.1,ie,e8,e7,hk,j];obtain l|l:=step53 i 0;obtain s|s:=step53 k 0;linarith only[re,F,l,hk,K,e8,e7,I,s,cm,J,B];linarith only[hk,F,e5,K,e9,ue,cm,J,s,B];linarith only[re,j,I,ie,K,e5,hk,cm,J,l,B];linarith only[uk,hk,e5,K,uv,e6,cm,J,ur,I,B]
     ·have vr:=hv F
      rcases uca nuq with I|⟨I,a2⟩;linarith only[e7,hk,e6,D,K,e8,e9,e5,uv,cm,J,I,B];obtain Q|Q:=h.byR74 0;linarith only[vr,e5,Q];obtain j|j:=step53 k 2;linarith only[b2,Q,j,e9,F,ie,hk];linarith only[Q,e5,K,hk,F,uv,e9,cm,J,j,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[hk,e6,e7,D,av,e8,e5,cm,un,y,hL,lmu,K];linarith only[e7,hk,e6,D,e5,e8,cm,uv,y,rv,lmu,re,K]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.he.2
  have e6:=h.q.hv.2
  have e7:=h.q.hv.1
  have e8:=h.q.hL
  have e9:=h.b0
  have f0:=h.q.hi
  have g0:=h.so
  have g1:=h.q.ha
  have g2:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a4⟩|⟨K,a4⟩|⟨K,a4⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,U,B,o⟩|⟨J,U,B⟩|⟨J,U,B⟩|⟨J,U⟩|⟨J,U,B,o⟩|⟨J,U,B⟩|⟨J,U,B,_⟩|⟨J,U⟩
   ·linarith only[hw,high.eq,e9,e6,e7,g0,g1,J,hg]
   ·linarith only[e7,g1,e6,J,e9,hw,g0,high.eq,hg]
   ·linarith only[av,g0,la,e5,g2,e9,e6,hg,high.eq,U,B,J]
   ·linarith only[e5,high.eq,av,g0,e6,g2,e9,hg,un,e8,U,J]
   ·linarith only[e9,high.eq,g0,e6,g2,e5,hg,av,un,U,o,J]
   ·obtain D|D:=h.byR74 358;rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;obtain I|I:=h.byR74 357;linarith only[e6,e7,g0,e5,g1,high.eq,e9,hg,I,J];rcases h.uCases with Q|⟨Q,a5,c0,c1,c4⟩;obtain j|j:=step53 k 665;rcases h.ueM high with ⟨l,b9⟩|l|⟨l,b9,c3,c8⟩|⟨l,b9,c3,c8⟩;obtain s|s:=h.byT74 0;linarith only[s,Q,l];obtain a6|a6:=step53 k 664;linarith only[g0,I,e9,a6,e6,ie,e7,J];obtain a7|a7:=step53 i 0;linarith only[e7,a7,e9,D,high.eq,hg,la,j];linarith only[I,a7,cm,ie,K,a6,Q,e5,e8,B,J];obtain s|s:=step53 i 0;linarith only[high.eq,e7,s,j,e9,hg,D,la];linarith only[e5,I,ie,K,high.eq,cm,s,Q,e8,B,l,J];linarith only[g0,high.eq,e6,e9,hg,D,e5,b9,e7,J];linarith only[e5,high.eq,g0,D,e9,c3,hg,e7,J];linarith only[la,high.eq,f0,e5,I,g2,e9,j,av,F,e8,B,J];linarith only[high.eq,g0,hg,c0,e7,D,e6,e5,e9,J];linarith only[b2,a1,high.eq,e5,hg,D,J];rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;linarith only[um,K,D,e9,e5,cm,F,e8,B,g0,J];linarith only[high.eq,ie,K,D,F,uv,f0,cm,e8,B,a1,J]
   ·rcases h.ubv high with ⟨D,O⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0,c2⟩|⟨D,O,V,a0,c2⟩;rcases h.cash67 with F|⟨F,a1⟩;linarith only[D,F];rcases h.vCases with I|⟨I,a2,b3,b1,b4,b6⟩;obtain Q|Q:=h.byT74 0;obtain j|j:=h.byR74 341;linarith only[hg,e6,D,j,e7,lm,av,Q,e5];linarith only[cm,D,high.eq,K,j,high.w5,uv,Q,U,B,lm,J];obtain j|j:=h.byR74 340;linarith only[hg,g1,e6,e7,j,lm,e5];rcases h.uCases with l|⟨l,b9,c3,c8,d1⟩;obtain s|s:=step53 k 853;obtain a6|a6:=step53 i 0;linarith only[s,a6,high.eq,K,h.q.he.1,lm,J];obtain a7|a7:=step53 k 852;linarith only[lm,a7,high.eq,K,e7,ie,e6,J];linarith only[a7,a6,K,j,J,e5,l,U,B,I,cm];linarith only[s,J,g1,high.eq,g2,I,e5,l,U,B,f0,cm];obtain s|s:=h.byR74 341;linarith only[hg,c3,s,e6,lm,e5,e7];linarith only[cm,I,high.eq,K,s,lm,um,high.w5,U,B,J];linarith only[D,b4];rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;obtain I|I:=h.byR74 340;linarith only[e7,e6,g1,lm,hg,e5,I];obtain Q|Q:=step53 a 0;obtain j|j:=step53 k 853;obtain l|l:=step53 r 682;linarith only[g1,l,high.eq,O,hg,I];linarith only[l,Q,high.eq,K,j,J];linarith only[high.eq,f0,av,Q,cm,g2,e5,j,un,U,B,J];linarith only[Q,F,V,e5,high.eq,K,O,cm,D,ut,U,B,J];obtain I|I:=h.byR74 341;linarith only[F,e6,a1,high.eq,hg,high.w2,I,e5];linarith only[ie,e5,high.eq,K,f0,cm,I,uv,U,B,a1,J];rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;obtain I|I:=step53 i 0;obtain Q|Q:=step53 k 853;linarith only[I,Q,K,F,O,high.eq,lm,J];linarith only[f0,g1,J,g2,F,e5,high.eq,D,ut,U,B,Q,cm];linarith only[I,e5,O,F];linarith only[f0,V,high.w2,e5,F,a1];rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[e7,high.eq,lm,ie,O,ay,I];obtain Q|Q:=step53 k 852;linarith only[e7,high.eq,Q,lm,K,e6,ie,J];linarith only[V,cm,O,lm,K,high.eq,Q,D,ut,U,B,F,J];linarith only[F,O,high.w2,ie,a1];rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[O,ay,high.eq,e7,lm,ie,I];obtain Q|Q:=step53 k 852;linarith only[lm,e6,Q,high.eq,K,e7,ie,J];linarith only[high.eq,V,lm,J,K,O,F,D,ut,U,B,Q,cm];linarith only[O,F,high.w2,ie,a1]
   ·rcases se K J with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,O⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0,c2⟩|⟨D,O,V,a0,c2⟩;rcases h.cash67 with F|⟨F,a1⟩;linarith only[D,F];rcases h.vCases with I|⟨I,a2,b3,b1,b4,b6⟩;obtain Q|Q:=h.byT74 0;obtain j|j:=h.byR74 341;linarith only[hg,e6,D,j,e7,lm,av,Q,e5];linarith only[cm,D,high.eq,K,j,high.w5,uv,Q,e8,y7,lm,J];obtain j|j:=h.byR74 340;linarith only[hg,g1,e6,e7,j,lm,e5];rcases h.uCases with l|⟨l,b9,c3,c8,d1⟩;obtain s|s:=step53 k 1109;obtain a6|a6:=step53 i 0;linarith only[s,a6,high.eq,K,h.q.he.1,lm,J];obtain a7|a7:=step53 k 1108;linarith only[lm,a7,high.eq,K,e7,ie,e6,J];linarith only[a7,a6,K,j,eq7,e5,l,e8,y7,I,cm];linarith only[s,eq7,g1,high.eq,g2,I,e5,l,e8,y7,f0,cm];obtain s|s:=h.byR74 341;linarith only[hg,c3,s,e6,lm,e5,e7];linarith only[cm,I,high.eq,K,s,lm,um,high.w5,e8,y7,J];linarith only[D,b4];rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;obtain I|I:=h.byR74 340;linarith only[lm,e6,g1,e7,hg,e5,I];obtain Q|Q:=step53 a 0;obtain j|j:=step53 k 1109;obtain l|l:=step53 r 682;linarith only[O,g1,hg,l,high.eq,I];linarith only[j,l,Q,K,high.eq,J];linarith only[e5,f0,cm,Q,av,g2,j,high.eq,un,e8,y7,eq7];linarith only[O,F,cm,e5,V,K,Q,high.eq,D,ut,e8,y7,J];obtain I|I:=h.byR74 341;linarith only[high.eq,e6,a1,F,hg,high.w2,I,e5];linarith only[f0,cm,e5,K,ie,high.eq,I,uv,e8,y7,a1,J];rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;obtain I|I:=step53 i 0;obtain Q|Q:=step53 k 1109;linarith only[I,Q,K,F,O,high.eq,lm,J];linarith only[f0,g1,eq7,g2,F,e5,high.eq,D,ut,e8,y7,Q,cm];linarith only[I,e5,O,F];linarith only[f0,V,high.w2,e5,F,a1];rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[e7,high.eq,ay,lm,O,ie,I];obtain Q|Q:=step53 k 1108;linarith only[e7,high.eq,Q,lm,K,e6,ie,J];linarith only[V,cm,O,lm,K,high.eq,Q,D,ut,e8,y7,F,eq7];linarith only[F,O,high.w2,ie,a1];rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[e7,O,ay,high.eq,lm,ie,I];obtain Q|Q:=step53 k 1108;linarith only[e7,e6,Q,lm,K,high.eq,ie,J];linarith only[high.eq,O,V,lm,K,eq7,F,D,ut,e8,y7,Q,cm];linarith only[F,O,high.w2,ie,a1]
    ·linarith only[ge8,e6,f0,K,e5,cm,high.w2,high.w5,e8,U,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 K with D|⟨D,O⟩|D;linarith only[av,high.eq,e6,a4,D,e9,e5,g0,un,e8,y,K];linarith only[g0,av,a4,high.eq,e6,e9,K,e5,un,O,y,D];rcases h.ubv high with ⟨F,a1⟩|⟨F,a1,a9,b2⟩|⟨F,a1,a9,b2⟩|⟨F,a1,a9,b2,b5⟩|⟨F,a1,a9,b2,b5⟩;rcases h.cash67 with I|⟨I,a2⟩;linarith only[F,I];rcases h.vCases with Q|⟨Q,a5,c0,c1,c4,c9⟩;linarith only[e6,a4,av,Q,high.eq,K,e5,lm,un,e8,y,D];linarith only[F,c4];rcases h.vCases with I|⟨I,a2,b3,b1,b4,b6⟩;linarith only[e6,I,a4,lm,high.eq,g1,K,e5,F,ut,e8,y,D];linarith only[I,high.w2,a4,high.eq,f0,K,e5,uv,e8,y,a2,D];rcases h.vCases with I|⟨I,a2,b3,b1,b4,b6⟩;linarith only[a4,K,g1,lm,e5,a1,I,F,ut,e8,y,high.eq,D];linarith only[a9,f0,high.w2,e5,I,a2];linarith only[f0,a9,high.eq,lm,a1,a4,K,F,ut,e8,y,ie,D];linarith only[a4,K,a1,high.eq,a9,f0,lm,F,ut,e8,y,ie,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 K with D|⟨D,O,V⟩|D;linarith only[av,a4,e6,D,high.eq,e9,e5,g0,un,e8,y,K];rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;obtain I|I:=h.byR74 1023;linarith only[e5,e6,I,g1,lm,K,e7];linarith only[K,g0,F,e6,high.eq,I,e9,cm,av,O,y,e5,D];obtain I|I:=h.byR74 1024;linarith only[I,e6,a1,high.eq,F,e5,K,high.w2];linarith only[I,a4,e6,high.eq,K,ie,f0,uv,O,y,a1,D];linarith only[D,K,f0,e6,e5,high.w5,cm,high.w2,e8,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[av,high.eq,e6,high.w2,a4,e9,e5,g0,un,e8,y,K]
theorem uBR3:MixRules62 .skip 128 ⟨118392192,18188928,-291022848,65975904,79535520,-145511424,-52416288,0,8885753,97389952,0,13559616,-29729969,0,0,3732075,2061747⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.hc
  have e6:=h.bi
  have e8:=h.q.hv.1
  have e9:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨S,W,a3,a8⟩|⟨S,W⟩|⟨S,W⟩|⟨S,W⟩|⟨S,W⟩
  ·rcases h.ucJ with ⟨D,O⟩|⟨D,O⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩
   ·obtain F|F:=h.byT74 0
    ·linarith only[erz,h.so,e5,e6,e8,ezr,F,S,a3,a8,ez,D]
    ·obtain I|I:=step53 k (-1)
     ·linarith only[h.q.hs,e9,re,e5,h.so,e8,S,I,a3,a8,F]
     ·rcases h.vCases with Q|⟨Q,a5,c0,c1,c4,c9⟩
      ·linarith only[I,S,Q,erz,e5,e6,ez,re,a3,a8,F]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
       linarith only[c4,D]
   ·obtain F|F:=step53 k (-1)
    ·linarith only[h.q.hs,e9,re,e5,h.so,e8,S,ut,a3,a8,F]
    ·rcases h.vCases with I|⟨I,a2,b3,b1,b4,b6⟩
     ·obtain Q|Q:=step53 r 0;linarith only[S,I,erz,ezr,e5,e6,Q,F,h.pay.pole.1,re,a3,a8];obtain j|j:=ubS (ubj a) (by decide) 0;linarith only[O,S,j,I,e5,e6,ay,ez,ut,a3,a8,erz,Q];obtain l|l:=step53 e 0;linarith only[F,l,h.so,S,e5,e6,I,Q,ut,a3,a8];linarith only[S,erz,l,e5,e6,ez,e8,ut,a3,a8,h.oddLimit,j]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      linarith only[S,O,ez,vr,e9,e5,e6,h.q.hi,ut,a3,a8,a2]
   ·linarith only[h.so,O,ez,S,e5,e6,erz,V,h.pay.pole.1,ut,a3,a8,ezr]
   ·linarith only[V,ez,S,ut,e5,e6,erz,h.q.hi,h.so,a3,a8,O]
   ·linarith only[V,ez,S,ut,e5,e6,erz,h.q.hi,h.so,a3,a8,O]
   ·linarith only[V,ez,S,e5,e6,erz,h.q.he.1,ut,a3,a8,h.so,O]
   ·linarith only[V,ez,S,e5,h.q.he.1,h.so,e6,erz,ut,a3,a8,O]
  ·linarith only[ez,e8,e5,e6,erz,e9,h.q.hr,ut,h.q.hX,W,S]
  ·linarith only[ez,e8,e5,e6,erz,e9,h.q.hr,ut,h.q.hX,W,S]
  ·linarith only[ez,h.q.hr,e5,e6,erz,e9,ut,h.q.hX,W,e8,S]
  ·linarith only[h.q.he.2,ez,kwz,e5,e6,e8,kz,ut,h.q.hX,W,S]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨S,W⟩|⟨S,W⟩|⟨S,W,a3⟩|⟨S,W,a3⟩|⟨S,W⟩;rcases hf with D|D;linarith only[h.q.hK,D,e5,h.q.hi,h.so,h.q.hc,h.bi,h.q.hv.2,ut,h.q.hX,W,hg];linarith only[S,D,e5,h.so,h.q.ha,h.q.hc,h.bi,h.q.hv.2,h.q.hv.1,ut,h.q.hX,W,hg];linarith only[h.so,S,h.q.hv.2,h.q.hi,her,gr,h.bi,e5,ut,h.q.hX,W,cm];linarith only[h.so,ie,e5,her,gr,h.bi,cm,h.q.hi,ut,h.q.hX,a3,S];linarith only[hw,ie,e5,her,gr,h.bi,ut,cm,h.q.hi,h.q.hX,a3,S];linarith only[hw,ie,e5,her,gr,h.bi,cm,h.q.hi,ut,h.q.hX,W,S]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.bi
  have e6:=h.q.he.2
  have e7:=h.so
  have e8:=h.q.hv.2
  have e9:=h.q.hc
  have f0:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,U⟩|⟨J,U,B,o⟩|⟨J,U,B,o⟩|⟨J,U,B⟩
   ·rcases nu with D|D;linarith only[hk,e8,e7,h.q.ha,D,e9,e5,e6,f0,ut,J,hX,U,hg];linarith only[e7,hk,e8,h.q.hi,D,e9,e5,e6,ut,J,hX,U,hg]
   ·rcases nu with D|D;linarith only[hk,e8,e7,h.q.ha,D,e9,e5,e6,f0,ut,o,J,hg,xmu];linarith only[e7,hk,e8,h.q.hi,D,e9,e5,e6,ut,o,J,hg,xmu]
   ·rcases nu with D|D;linarith only[hk,e8,e7,h.q.ha,J,e9,e5,e6,f0,ut,hg,D,xmu,o];linarith only[e7,hk,e8,h.q.hi,J,e9,e5,e6,ut,hg,D,xmu,o]
   ·rcases nu with D|D
    ·linarith only[hk,e8,e7,rv,D,e9,e5,e6,av,h.pay.pole.1,un,re,hg,xmu,B]
    ·rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩
     ·rcases h.uCases with I|⟨I,a2,b3,b1,b4⟩;rcases uca nuq with Q|⟨Q,a5⟩;linarith only[e7,hk,e6,F,D,K,e5,e8,ut,U,cm,Q,B];obtain j|j:=step53 k (-1);linarith only[e8,re,f0,ie,h.b0,e7,hk,j];obtain l|l:=step53 b 0;linarith only[re,F,l,hk,K,e5,e7,j,ut,U,cm,B];linarith only[re,j,ie,K,e5,e6,hk,ut,U,cm,l,B];linarith only[uk,hk,e6,a2,K,e5,uv,e8,U,cm,ur,I,B]
     ·have vr:=hv F
      rcases uca nuq with I|⟨I,a2⟩;linarith only[e7,hk,e8,D,K,e5,h.q.hi,e6,ut,U,cm,I,B];obtain Q|Q:=h.byR74 0;linarith only[vr,e6,Q];linarith only[Q,ie,h.q.hi,e6,K,e5,e7,ut,U,cm,hk,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[hk,e8,e7,h.q.ha,D,f0,e5,e6,cm,ut,y,re,xmu,K];linarith only[e7,hk,e8,D,e6,e5,cm,re,ut,y,rv,xmu,K]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.he.2
  have e6:=h.q.hv.2
  have e7:=h.bi
  have e8:=h.q.hv.1
  have e9:=h.so
  have f0:=h.q.hX
  have g0:=h.q.ha
  have g1:=h.q.hi
  have g2:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a4⟩|⟨K,a4⟩|⟨K,a4⟩
  ·have extra:=mainY K
   simp only[Main,ubq,skipSpec] at extra
   specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,U,B,o⟩|⟨J,U,B⟩|⟨J,U,B⟩|⟨J,U⟩|⟨J,U,B,o⟩|⟨J,U,B⟩|⟨J,U,B,_⟩|⟨J,U⟩
   ·linarith only[hw,high.eq,h.b0,e6,e8,e9,g0,J,hg]
   ·linarith only[e8,g0,e6,J,h.b0,hw,e9,high.eq,hg]
   ·linarith only[hw,e9,e8,la,e5,g2,ut,e6,hg,high.eq,f0,B,J]
   ·rcases h.uCases with D|⟨D,O,V,a0,c2⟩;obtain F|F:=step53 r 115;obtain I|I:=step53 k 69;linarith only[I,high.eq,e6,e8,g0,e9,h.b0,hg,J];linarith only[e5,high.eq,av,I,g2,la,F,hg,ie,h.pay.pole.1,e8,f0,U,J];rcases h.vCases with I|⟨I,a2,b3,b1,b4,b6⟩;linarith only[F,e6,e5,K,e7,I,J,ut,f0,U,e9,cm];obtain Q|Q:=step53 r 116;linarith only[b1,Q,J,a2,hg,high.eq];linarith only[cm,Q,g1,e5,K,e7,J,high.eq,ut,f0,U,a2,ie];linarith only[e5,high.eq,e9,V,e6,g2,hg,uv,O,e8,f0,U,e7,J]
   ·rcases h.uCases with D|⟨D,O,V,a0,c2⟩;obtain F|F:=step53 r 102;obtain I|I:=h.byR74 50;linarith only[h.b0,high.eq,e6,e8,g0,e9,I,hg,e5,J];linarith only[F,I,high.eq,h.b0,g0,e8,e9,hg,ie,J];rcases h.vCases with I|⟨I,a2,b3,b1,b4,b6⟩;linarith only[e5,F,e9,K,e7,I,cm,ut,B,o,e6,J];obtain Q|Q:=h.byR74 51;linarith only[e5,a2,Q,b1,hg,high.eq,J];linarith only[high.eq,Q,e6,K,e7,g1,ie,cm,ut,B,o,a2,J];linarith only[e5,high.eq,uv,e9,V,g2,hg,e6,O,e8,B,o,e7,J]
   ·rcases h.uCases with D|⟨D,O,V,a0,c2⟩;obtain F|F:=h.byR74 44;linarith only[la,e6,e5,e8,high.eq,g2,h.b0,hg,F,ut,U,B,J];linarith only[hg,high.eq,e9,e5,F,e6,g2,la,e7,ut,U,B,J];linarith only[uv,e9,e6,V,high.eq,g2,hg,e5,O,e8,U,B,e7,J]
   ·clear * - J extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se K J with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,O⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0⟩|⟨D,O,V,a0,c2⟩|⟨D,O,V,a0,c2⟩;rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;linarith only[av,e6,high.w2,e5,K,e7,lm,cm,high.eq,D,F,f0,y7,J];linarith only[D,b5];linarith only[high.eq,e5,e8,V,K,e7,cm,ie,ut,f0,y7,high.w2,J];rcases h.vCases with F|⟨F,a1,a9,b2,b5,b8⟩;linarith only[cm,g0,lm,K,e7,e5,O,F,ut,f0,y7,high.eq,J];linarith only[g1,V,high.w2,e5,F,a1];linarith only[e5,V,high.eq,lm,K,e7,O,cm,ut,f0,y7,ie,J];linarith only[e5,cm,O,V,K,e7,high.eq,lm,ut,f0,y7,ie,J]
    ·linarith only[ge8,e5,g1,K,e7,high.w5,cm,high.w2,e6,ut,f0,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 K with D|⟨D,O⟩|D;linarith only[e8,high.eq,e6,a4,e7,D,la,e5,e9,ut,f0,y,K];linarith only[e9,la,a4,high.eq,e6,e7,K,e5,e8,ut,f0,y,D];linarith only[D,g1,a4,e5,e7,high.w5,K,high.w2,e6,ut,f0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 K with D|⟨D,O,V⟩|D;linarith only[e8,a4,e6,D,e7,high.eq,la,e5,e9,ut,f0,y,K];rcases h.uCases with F|⟨F,a1,a9,b2,b5⟩;rcases h.ubv high with ⟨I,a2⟩|⟨I,a2,b3,b1⟩|⟨I,a2,b3,b1⟩|⟨I,a2,b3,b1,b4⟩|⟨I,a2,b3,b1,b4⟩;obtain Q|Q:=h.byT74 0;linarith only[I,F,Q];obtain j|j:=h.byR74 127;linarith only[e8,g0,lm,e5,K,j,e6];rcases h.vCases with l|⟨l,b9,c3,c8,d1,e0⟩;linarith only[Q,cm,j,K,e7,ie,l,e5,V,y,e9,D];linarith only[d1,I];rcases h.vCases with Q|⟨Q,a5,c0,c1,c4,c9⟩;obtain j|j:=h.byR74 127;linarith only[e6,j,g0,e8,K,e5,lm];obtain l|l:=step53 r 256;linarith only[ie,cm,av,g0,j,high.eq,e7,e9,l,h.pay.pole.1,Q,V,y,D];linarith only[ie,K,e6,ut,high.eq,e7,cm,l,Q,V,y,b3,D];obtain j|j:=h.byR74 128;linarith only[Q,e6,a5,j,high.eq,K,e5,high.w2];linarith only[a4,e6,g1,K,j,high.eq,e7,ie,ut,V,y,a5,D];rcases h.vCases with Q|⟨Q,a5,c0,c1,c4,c9⟩;obtain j|j:=step53 w 512;obtain l|l:=h.byR74 127;linarith only[a2,l,high.eq,lm,g0,K,high.w2,e5];linarith only[a4,K,j,l,high.eq,b3,e7,g1,D,ut,V,y,Q];obtain l|l:=ubS (ubj a) (by decide) 0;linarith only[a2,j,ay,e5,high.eq,lm,Q,l,K];obtain s|s:=step53 b 0;linarith only[s,K,lm,high.eq,D,a2,e5,ya,cm,ut,V,y,Q,l];linarith only[e5,Q,e7,a2,s];linarith only[Q,e5,g1,high.w2,b3,a5];obtain Q|Q:=ubS (ubj a) (by decide) 0;linarith only[ie,lm,high.eq,Q,a2,ay,e8];obtain j|j:=step53 k 255;linarith only[lm,high.eq,e8,ie,e6,K,j,D];linarith only[e5,ie,e8,j,a4,e9,a2,high.eq,K,ut,V,y,D];obtain Q|Q:=ubS (ubj a) (by decide) 0;linarith only[ie,a2,high.eq,ay,lm,Q,e8];obtain j|j:=step53 k 255;linarith only[high.eq,K,ie,lm,e8,e6,j,D];linarith only[e5,e9,K,high.eq,a2,a4,j,e8,ie,ut,V,y,D];rcases h.cash67 with I|⟨I,a2⟩;linarith only[a1,I];obtain Q|Q:=step53 r 257;linarith only[lm,Q,e6,a9,e8,K,ie];linarith only[K,cm,a1,Q,e6,uv,e5,e7,e9,V,y,F,D];linarith only[D,K,g1,e5,e7,high.w5,cm,high.w2,e6,ut,f0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[high.eq,e6,high.w2,a4,lm,la,e5,e9,e7,ut,f0,y,cm]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
