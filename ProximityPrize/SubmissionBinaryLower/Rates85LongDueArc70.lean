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
theorem uBRx:Rules53 .g 128 ⟨192256,192256,-538624,119084,150228,-269312,-73172,0,6590,538624,0,0,-80920,0,7963,0,5452⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨V,W,a7,b2⟩|⟨V,W⟩|⟨V,W⟩|⟨V,W⟩|⟨V,W⟩;linarith only[V,erz,ezr,h.q.hc,un,W,b2];linarith only[un,h.q.hc,erz,ezr,h.q.hL,W,V];linarith only[un,h.q.hc,erz,ezr,h.q.hL,W,V];linarith only[un,h.q.hc,erz,ezr,h.q.hL,W,V];linarith only[ez,kwz,h.q.hc,h.q.hi,kz,uk,h.q.hL,W,uv,V]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.hL
  have e0:=h.q.hi
  have e3:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨V,W⟩|⟨V,W⟩|⟨V,W,a7⟩|⟨V,W,a7⟩|⟨V,W⟩;rcases hf with D|D;linarith only[e0,D,ie,h.q.he.2,h.so,h.q.hc,h.b0,uk,d9,W,h.q.hK,hg];linarith only[V,D,ie,h.so,h.q.ha,h.q.hc,h.b0,e3,e0,av,d9,W,hg];rcases hf with D|D;linarith only[h.so,V,e0,h.q.hc,h.b0,ie,D,uv,d9,W,e3,hg];obtain I|I:=h.byR74 70;obtain J|J:=step53 r 140;linarith only[h.q.hv.1,V,h.so,h.q.ha,h.q.hv.2,h.b0,D,J,hg];linarith only[hg,V,J,h.q.hv.2,h.so,h.q.hc,h.b0,av,D,un,d9,W,I];rcases h.bucket hg with J|⟨J,a1⟩|⟨J,a1⟩|⟨J,a1⟩;rcases h.uCases with N|⟨N,b6,c1,c5,c7⟩;linarith only[cm,V,h.so,ie,I,J,h.b0,e0,e3,d9,W,N];linarith only[hg,V,ie,c1,h.so,h.q.hc,h.b0,e3,D,uv,d9,W,N];linarith only[e0,V,a1,h.q.ha,D,ie,h.b0,h.so,e3,av,d9,W,J];linarith only[a1,e3,h.so,h.q.ha,D,V,h.b0,ie,e0,av,d9,W,J];linarith only[V,e3,h.so,h.q.ha,a1,D,h.b0,ie,e0,av,d9,W,J];rcases id hp with D|⟨D,S⟩|D;linarith only[D,V];linarith only[h.so,ie,her,gr,h.b0,e3,e0,h.q.hc,S,a7,um,V];linarith only[hw,ie,h.q.he.2,her,gr,cm,e0,uv,d9,a7,D];linarith only[hw,ie,h.q.he.2,her,gr,cm,uv,e0,d9,a7,V];linarith only[hw,ie,h.q.he.2,her,gr,uv,cm,e0,d9,W,V]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e1:=h.q.hi
  have e2:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,O⟩|⟨F,O,U,a5⟩|⟨F,O,U,a5⟩|⟨F,O,U⟩;rcases nu with D|D;linarith only[hk,e2,h.so,h.q.ha,D,h.q.hc,h.b0,ie,e1,av,F,O,lmu,hg];linarith only[h.so,hk,e1,D,h.q.hc,h.b0,ie,uv,F,O,lmu,e2,hg];rcases nu with D|D;linarith only[hk,e2,h.so,h.q.ha,D,h.q.hc,h.b0,ie,e1,av,a5,F,hg,O];linarith only[h.so,hk,e1,D,h.q.hc,h.b0,ie,uv,a5,F,hg,e2,O];rcases nu with D|D;linarith only[hk,e2,h.so,h.q.ha,F,h.q.hc,h.b0,ie,e1,av,hg,D,lmu,a5];linarith only[h.so,hk,e1,F,h.q.hc,h.b0,ie,uv,hg,D,lmu,e2,a5];linarith only[re,h.q.hr,h.b0,ur,ie,K,e1,h.so,hk,cm,F,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[hk,e2,h.so,h.q.ha,D,e1,h.b0,ie,cm,av,y,hL,lmu,K];linarith only[h.so,hk,e1,D,ie,h.b0,e2,cm,y,ue,lmu,h.q.hr,K]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.hL
  have e0:=h.q.hi
  have e1:=h.b0
  have e2:=h.so
  have e3:=h.q.hc
  have e4:=h.q.he.1
  have e5:=h.q.hv.1
  have e6:=h.q.ha
  have e7:=h.q.he.2
  have e8:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a2⟩|⟨K,a2⟩|⟨K,a2⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,O,U,a5⟩|⟨F,O,U⟩|⟨F,O,U⟩|⟨F,O⟩|⟨F,O,U,a5⟩|⟨F,O,U⟩|⟨F,O,U,_⟩|⟨F,O⟩
   ·linarith only[hw,high.eq,e1,e8,e5,e2,e6,F,hg]
   ·linarith only[e5,e6,e8,F,e1,hw,e2,high.eq,hg]
   ·linarith only[hw,av,un,ie,e2,e3,e1,e5,hg,high.eq,O,U,F]
   ·obtain D|D:=h.byR74 57;obtain I|I:=step53 k 69;linarith only[I,high.eq,e8,e5,e6,e2,e1,hg,F];linarith only[high.eq,la,av,e7,e3,e1,I,hg,D,un,d9,O,F];rcases h.uCases with I|⟨I,j,s,a0,a3⟩;rcases h.ueM high with ⟨J,a1⟩|J|⟨J,a1,b1,b3⟩|⟨J,a1,b1,b3⟩;obtain N|N:=h.byT74 0;linarith only[J,I,N];obtain Q|Q:=step53 k 70;linarith only[I,Q,D,K,cm,e2,e5,e1,d9,O,ie,F];rcases h.vCases with B|⟨B,b7,b5,c2,c3,d6⟩;linarith only[D,B,e0,K,cm,Q,I,d9,O,e4,F];linarith only[c3,J];linarith only[D,high.eq,e0,J,K,F,ie,e4,d9,O,I,cm];obtain N|N:=ubS (ubj a) (by decide) 0;linarith only[ay,a1,N];obtain Q|Q:=step53 r 116;linarith only[e2,F,a1,e5,ie,e1,high.eq,hg,D,Q];linarith only[Q,ie,I,e2,F,K,e1,high.eq,cm,d9,O,e0,a1];linarith only[e8,high.eq,e2,e7,hw,e1,b1,hg,e5,F];linarith only[hg,e2,high.eq,s,uv,e3,e1,F,e4,ie,I,d9,O]
   ·linarith only[e1,high.eq,e2,e4,e3,ie,hg,av,un,O,a5,F]
   ·obtain D|D:=step53 r 89;linarith only[e5,e2,D,e6,high.eq,e3,e1,hg,ie,av,d9,U,F];rcases h.uCases with I|⟨I,j,s,a0,a3⟩;rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;obtain N|N:=step53 k 83;obtain Q|Q:=step53 e 0;linarith only[Q,e1,ie,D,e5,N,e2,F];linarith only[Q,J,K,e1,cm,D,e2,I,d9,U,F];linarith only[e4,e0,D,I,K,J,cm,N,d9,U,F];linarith only[ie,high.eq,e0,e2,a1,e3,J,e1,hg,I,d9,U,F];obtain J|J:=step53 r 91;linarith only[high.eq,e2,s,e5,e3,J,ie,hg,e1,um,d9,U,F];linarith only[J,e2,uv,K,cm,e4,e1,I,d9,U,F]
   ·rcases h.ubv high with ⟨D,S⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6,b9⟩|⟨D,S,o,a6,b9⟩;rcases h.cash67 with I|⟨I,j⟩;linarith only[D,I];rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;obtain N|N:=h.byT74 0;obtain Q|Q:=h.byR74 43;linarith only[uv,cm,Q,ie,D,av,lm,high.eq,N,O,U,e3,F];linarith only[cm,uv,high.w5,K,ie,Q,e0,e4,O,U,F];obtain Q|Q:=h.byR74 42;linarith only[e3,e8,e6,hg,high.w2,lm,e5,Q,av,O,U,F];rcases h.uCases with B|⟨B,b7,b5,c2,c3⟩;obtain l|l:=step53 k 106;linarith only[l,cm,high.eq,ie,Q,K,lm,e5,B,O,U,F];linarith only[Q,e0,e4,F,cm,K,J,l,B,O,U];obtain l|l:=h.byR74 43;linarith only[J,cm,b5,ie,l,e3,high.eq,lm,um,O,U,F];linarith only[l,cm,high.w5,e0,K,ie,J,um,O,U,F];linarith only[a9,D];obtain I|I:=h.byR74 42;linarith only[av,e8,S,lm,e3,hg,e7,un,O,U,I,F];rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;linarith only[high.eq,J,e4,e0,K,S,cm,D,ut,O,U,I,F];linarith only[high.eq,high.w2,J,e0,K,ie,cm,uv,O,U,a1,F];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;linarith only[cm,e6,lm,K,e0,S,I,D,ut,O,U,high.eq,F];linarith only[e0,o,high.w2,e7,I,j];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[e5,high.eq,lm,S,J,ay,ie];obtain N|N:=step53 k 106;linarith only[e7,cm,ya,lm,N,K,J,high.eq,D,ut,O,U,ie,F];linarith only[e4,hg,S,I,e0,e3,high.eq,N,D,ut,O,U,F];linarith only[I,high.w2,S,ie,j];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[e5,S,ay,high.eq,lm,ie,J];obtain N|N:=step53 k 106;linarith only[e7,N,lm,high.eq,K,cm,ya,J,D,ut,O,U,ie,F];linarith only[N,high.eq,ie,S,F,e3,I,D,ut,O,U,e0,hg];linarith only[S,I,high.w2,ie,j]
   ·rcases se K F with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,S⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6,b9⟩|⟨D,S,o,a6,b9⟩;rcases h.cash67 with I|⟨I,j⟩;linarith only[D,I];rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;obtain N|N:=h.byT74 0;obtain Q|Q:=h.byR74 43;linarith only[uv,cm,Q,ie,D,av,lm,high.eq,N,d9,y7,e3,F];linarith only[cm,uv,high.w5,K,ie,Q,e0,e4,d9,y7,F];obtain Q|Q:=h.byR74 42;linarith only[e3,e8,e6,hg,high.w2,Q,lm,e5,av,d9,y7,F];rcases h.uCases with B|⟨B,b7,b5,c2,c3⟩;obtain l|l:=step53 k 138;linarith only[l,cm,high.eq,ie,Q,K,lm,e5,B,d9,y7,F];linarith only[l,e4,eq7,cm,K,J,Q,B,d9,y7,e0];obtain l|l:=h.byR74 43;linarith only[J,cm,b5,ie,l,e3,high.eq,lm,um,d9,y7,F];linarith only[l,cm,high.w5,e0,K,ie,J,um,d9,y7,F];linarith only[a9,D];obtain I|I:=h.byR74 42;linarith only[lm,e8,S,av,e3,hg,e7,un,d9,y7,I,F];rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;linarith only[S,J,cm,e4,K,e0,high.eq,D,ut,d9,y7,I,F];linarith only[ie,high.w2,cm,J,K,e0,high.eq,uv,d9,y7,a1,F];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;linarith only[cm,e6,lm,K,e0,S,I,D,ut,d9,y7,high.eq,F];linarith only[e0,o,high.w2,e7,I,j];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[e5,high.eq,lm,ie,S,ay,J];obtain N|N:=step53 k 138;linarith only[e7,ya,high.eq,lm,K,N,cm,J,D,ut,d9,y7,ie,F];linarith only[e4,hg,S,e0,e3,high.eq,N,D,ut,d9,y7,I,eq7];linarith only[I,S,high.w2,ie,j];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[e5,S,ay,high.eq,lm,ie,J];obtain N|N:=step53 k 138;linarith only[e7,cm,N,lm,K,high.eq,ya,J,D,ut,d9,y7,ie,F];linarith only[high.eq,ie,S,N,e3,eq7,I,D,ut,d9,y7,e0,hg];linarith only[I,S,high.w2,ie,j]
    ·linarith only[ge8,high.eq,lm,e0,ie,K,cm,high.w2,av,d9,O,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 K with D|⟨D,S⟩|D;linarith only[e0,high.eq,e4,a2,e6,D,e1,ie,e2,av,d9,y,K];linarith only[e2,av,a2,high.eq,e4,e1,K,ie,un,S,y,D];linarith only[D,e0,lm,a2,ie,high.eq,K,high.w2,av,d9,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 K with D|⟨D,S,o⟩|D;linarith only[e0,a2,e4,D,e6,high.eq,e1,ie,e2,av,d9,y,K];linarith only[a2,e0,av,e4,high.eq,high.w2,e1,ie,e6,e2,S,y,K];linarith only[D,K,e0,lm,high.eq,ie,cm,high.w2,av,d9,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[av,high.eq,e4,e0,a2,lm,e1,ie,e2,un,d9,y,K]
theorem uBR4:Rules53 .g 256 ⟨773120,773120,-2154496,479792,597456,-1077248,-293328,0,24290,2154496,0,0,-321098,0,30422,1349,21707⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨V,W,a7,b2⟩|⟨V,W⟩|⟨V,W⟩|⟨V,W⟩|⟨V,W⟩;linarith only[V,erz,ezr,h.q.hc,un,W,a7,b2];linarith only[un,h.q.hc,erz,ezr,h.q.hL,h.q.hX,W,V];linarith only[un,h.q.hc,erz,ezr,h.q.hL,h.q.hX,W,V];linarith only[un,h.q.hc,erz,ezr,h.q.hL,h.q.hX,W,V];linarith only[ez,kwz,h.q.hc,h.q.hi,kz,uk,h.q.hL,h.q.hX,W,uv,V]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.hL
  have e0:=h.so
  have e1:=h.b0
  have e2:=h.q.hi
  have e3:=h.q.hX
  have e4:=h.q.he.1
  have e5:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨V,W⟩|⟨V,W⟩|⟨V,W,a7⟩|⟨V,W,a7⟩|⟨V,W⟩;rcases hf with D|D;linarith only[e2,D,ie,h.q.he.2,e0,e5,e1,uk,d9,e3,W,h.q.hK,hg];linarith only[h.q.hK,D,ie,e0,h.q.ha,e5,e1,e4,e2,av,d9,e3,W,hg];rcases hf with D|D;linarith only[e0,V,e2,e5,e1,ie,D,uv,d9,e3,W,e4,hg];rcases h.far1 hg more V with I|I;obtain J|J:=step53 r 281;linarith only[h.q.hv.1,V,ie,e0,h.q.ha,e5,e1,av,D,J,d9,I,W,hg];rcases h.bucket hg with N|⟨N,b6⟩|⟨N,b6⟩|⟨N,b6⟩;rcases h.uCases with Q|⟨Q,c6,c4,c8,d0⟩;rcases h.vCases with B|⟨B,b7,b5,c2,c3,d6⟩;obtain l|l:=step53 k 115;obtain a4|a4:=step53 e 0;linarith only[ie,V,a4,l,e0,e1,h.q.hv.1,J];linarith only[a4,cm,e0,N,e1,B,Q,d9,I,W,V,J];linarith only[cm,V,B,e2,ie,J,N,l,Q,d9,I,W];linarith only[hg,V,B,e2,e0,e5,e1,b7,D,Q,d9,I,W,ie];obtain B|B:=step53 r 283;linarith only[hg,V,ie,c4,e0,e5,e1,h.q.hv.1,D,B,d9,I,W,um];linarith only[cm,V,e4,B,N,e1,uv,e0,d9,I,W,Q];linarith only[e2,V,b6,h.q.ha,D,ie,e1,e0,e4,av,d9,I,W,N];linarith only[b6,e4,e0,h.q.ha,D,V,e1,ie,e2,av,d9,I,W,N];linarith only[V,e4,e0,h.q.ha,b6,D,e1,ie,e2,av,d9,I,W,N];linarith only[e2,V,cm,ie,h.q.ha,D,e1,e0,e4,av,d9,e3,W,I];rcases id hp with D|⟨D,S⟩|D;linarith only[D,V];linarith only[e0,ie,her,gr,e1,e4,e2,e5,S,e3,a7,um,V];linarith only[hw,ie,h.q.he.2,her,gr,cm,e2,uv,d9,e3,a7,D];linarith only[hw,ie,h.q.he.2,her,gr,cm,uv,e2,d9,e3,a7,V];linarith only[hw,ie,h.q.he.2,her,gr,uv,cm,e2,d9,e3,W,V]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e1:=h.q.hi
  have e2:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,O⟩|⟨F,O,U,a5⟩|⟨F,O,U,a5⟩|⟨F,O,U⟩;rcases nu with D|D;linarith only[hk,e2,h.so,h.q.ha,D,h.q.hc,h.b0,ie,e1,av,F,hX,O,lmu,hg];linarith only[h.so,hk,e1,D,h.q.hc,h.b0,ie,uv,F,hX,O,lmu,e2,hg];rcases nu with D|D;linarith only[hk,e2,h.so,h.q.ha,D,h.q.hc,h.b0,ie,e1,av,a5,F,hg,xmu,O];linarith only[h.so,hk,e1,D,h.q.hc,h.b0,ie,uv,a5,F,hg,xmu,e2,O];rcases nu with D|D;linarith only[hk,e2,h.so,h.q.ha,F,h.q.hc,h.b0,ie,e1,av,hg,D,xmu,lmu,a5];linarith only[h.so,hk,e1,F,h.q.hc,h.b0,ie,uv,hg,D,xmu,lmu,e2,a5];linarith only[re,h.q.hr,h.b0,ur,ie,K,e1,h.so,hk,O,cm,F,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[hk,e2,h.so,h.q.ha,D,e1,h.b0,ie,cm,av,y,hX,hL,lmu,K];linarith only[h.so,hk,e1,D,ie,h.b0,e2,cm,y,ue,xmu,lmu,h.q.hr,K]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.hX
  have e0:=h.q.hL
  have e1:=h.q.hi
  have e2:=h.b0
  have e3:=h.q.hv.1
  have e4:=h.so
  have e5:=h.q.he.1
  have e6:=h.q.ha
  have e7:=h.q.hc
  have e8:=h.q.hv.2
  have e9:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a2⟩|⟨K,a2⟩|⟨K,a2⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,O,U,a5⟩|⟨F,O,U⟩|⟨F,O,U⟩|⟨F,O⟩|⟨F,O,U,a5⟩|⟨F,O,U⟩|⟨F,O,U,_⟩|⟨F,O⟩
   ·linarith only[hw,high.eq,e2,e8,e3,e4,e6,F,hg]
   ·linarith only[e3,e6,e8,F,e2,hw,e4,high.eq,hg]
   ·linarith only[hw,av,un,ie,e4,e7,e2,e3,hg,high.eq,O,d9,U,F]
   ·obtain D|D:=step53 r 230;obtain I|I:=h.byR74 114;linarith only[I,high.eq,e9,e3,e6,e4,e2,hg,e8,F];linarith only[I,high.eq,e4,e6,D,e2,F,hg,e3,ie];rcases h.uCases with I|⟨I,j,s,a0,a3⟩;rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;obtain N|N:=h.byR74 115;linarith only[N,I,D,F,K,e2,J,e4,cm,e0,d9,O];obtain Q|Q:=step53 k 141;linarith only[N,cm,I,Q,ie,K,e2,e4,e0,d9,O,e3,F];linarith only[e5,N,F,e1,K,J,I,cm,e0,d9,O,Q];obtain N|N:=h.byR74 115;linarith only[N,F,e9,b3,a1,hg,high.eq];linarith only[N,F,uv,J,e1,K,cm,high.eq,e0,d9,O,a1,ie];obtain J|J:=step53 k 141;obtain N|N:=step53 e 0;linarith only[e4,e3,ie,J,e2,hg,s,high.eq,N,F];linarith only[hg,uv,e8,e4,e7,e2,N,s,high.eq,I,e0,d9,O,F];rcases h.fix with N|⟨N,b6,c1⟩;linarith only[j,N];rcases h.cash67 with Q|⟨Q,c6⟩;linarith only[Q,j];obtain B|B:=step53 r 232;linarith only[B,s,J,hg,high.eq,F];linarith only[e1,J,uv,cm,K,e5,B,e0,d9,O,I,F]
   ·linarith only[e2,high.eq,e4,e5,e7,ie,hg,av,un,O,U,a5,F]
   ·obtain D|D:=h.byR74 89;obtain I|I:=step53 k 165;linarith only[high.eq,e3,e8,e6,e4,e2,hg,I,F];linarith only[la,e2,av,I,high.eq,e7,e9,hg,D,un,e0,O,U,F];rcases h.uCases with I|⟨I,j,s,a0,a3⟩;rcases h.ueM high with ⟨J,a1⟩|J|⟨J,a1,b1,b3⟩|⟨J,a1,b1,b3⟩;obtain N|N:=h.byT74 0;linarith only[J,I,N];obtain Q|Q:=step53 k 166;linarith only[I,e2,e4,D,K,cm,e3,Q,e0,O,U,ie,F];rcases h.vCases with B|⟨B,b7,b5,c2,c3,d6⟩;linarith only[D,cm,K,B,Q,I,e1,e0,O,U,e5,F];linarith only[c3,J];linarith only[ie,high.eq,D,J,cm,K,e5,e1,e0,O,U,I,F];obtain N|N:=ubS (ubj a) (by decide) 0;linarith only[N,ay,a1];obtain Q|Q:=step53 r 180;linarith only[high.eq,e4,e3,ie,e2,Q,hg,a1,D,F];linarith only[high.eq,I,e4,ie,K,e2,Q,cm,a1,e0,O,U,e1,F];linarith only[e9,high.eq,e4,e7,e2,b1,hg,I,e0,O,U,e3,F];linarith only[e2,high.eq,e4,s,ie,e7,e5,hg,I,e0,O,U,uv,F]
   ·rcases h.ubv high with ⟨D,S⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6,b9⟩|⟨D,S,o,a6,b9⟩;rcases h.cash67 with I|⟨I,j⟩;linarith only[D,I];rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;obtain N|N:=h.byT74 0;obtain Q|Q:=step53 k 213;obtain B|B:=step53 e 0;linarith only[e3,B,high.eq,K,ie,Q,lm,F];linarith only[high.eq,cm,D,lm,K,B,e8,av,N,O,d9,U,uv,F];obtain B|B:=step53 r 172;linarith only[e3,av,high.eq,B,F,D,Q,N,hg];linarith only[D,cm,e5,uv,e1,K,Q,N,O,d9,U,F,B];obtain Q|Q:=h.byR74 85;obtain B|B:=step53 r 170;linarith only[ie,hg,e6,e3,e8,lm,B];linarith only[high.eq,cm,J,B,Q,K,lm,av,O,d9,U,e8,F];rcases h.uCases with B|⟨B,b7,b5,c2,c3⟩;obtain l|l:=step53 k 213;linarith only[cm,high.eq,ie,K,Q,l,e3,B,O,d9,U,lm,F];linarith only[e5,e1,F,K,J,l,B,O,d9,U,Q,cm];obtain l|l:=step53 k 213;linarith only[ie,cm,high.eq,Q,lm,K,l,e3,um,O,d9,U,F];obtain a4|a4:=step53 r 172;linarith only[hg,l,b5,high.eq,a4,F];linarith only[e5,e1,F,a4,uv,l,K,B,O,d9,U,cm];linarith only[a9,D];obtain I|I:=h.byR74 85;obtain J|J:=step53 r 170;linarith only[e3,e8,S,J,lm,hg,high.eq,e6];linarith only[high.eq,J,o,cm,K,high.w2,D,ut,O,d9,U,I,F];rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;linarith only[high.eq,J,e5,e1,K,S,cm,D,ut,O,d9,U,I,F];linarith only[ie,J,high.eq,K,e1,cm,I,uv,O,d9,U,a1,F];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;linarith only[cm,e6,lm,K,e1,S,I,D,ut,O,d9,U,high.eq,F];linarith only[e1,o,high.w2,e9,I,j];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[e3,high.eq,lm,ie,S,ay,J];obtain N|N:=step53 k 213;linarith only[S,ya,high.eq,lm,K,N,cm,J,D,ut,O,d9,U,ie,F];linarith only[e5,hg,S,e1,e7,high.eq,N,D,ut,O,d9,U,I,F];linarith only[I,S,high.w2,ie,j];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[S,ay,high.eq,e3,lm,ie,J];obtain N|N:=step53 k 213;linarith only[cm,N,lm,high.eq,K,S,ya,J,D,ut,O,d9,U,ie,F];linarith only[N,high.eq,ie,S,F,e7,I,D,ut,O,d9,U,e1,hg];linarith only[S,I,high.w2,ie,j]
   ·rcases se K F with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,S⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6,b9⟩|⟨D,S,o,a6,b9⟩;rcases h.cash67 with I|⟨I,j⟩;linarith only[D,I];rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;obtain N|N:=h.byT74 0;obtain Q|Q:=step53 k 277;linarith only[cm,D,high.eq,K,ie,av,Q,N,e0,d9,y7,lm,F];linarith only[av,e5,high.eq,e7,uv,e1,D,Q,N,e0,d9,y7,eq7,cm];obtain Q|Q:=h.byR74 85;linarith only[high.eq,cm,e6,J,Q,e7,ie,lm,av,e0,d9,y7,F];rcases h.uCases with B|⟨B,b7,b5,c2,c3⟩;linarith only[cm,J,e5,high.eq,K,Q,B,e0,d9,y7,lm,F];obtain l|l:=step53 k 277;linarith only[ie,cm,e3,Q,high.eq,K,lm,l,um,e0,d9,y7,F];linarith only[e7,l,eq7,high.eq,J,e5,av,B,e0,d9,y7,e1,cm];linarith only[D,a9];obtain I|I:=h.byR74 85;linarith only[e6,high.w2,S,lm,e3,e7,cm,av,e0,d9,y7,I,F];linarith only[S,e1,cm,o,K,ie,high.eq,D,ut,e0,d9,y7,I,F];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;linarith only[cm,e6,lm,K,e1,S,I,D,ut,e0,d9,y7,high.eq,F];linarith only[e1,o,high.w2,e9,I,j];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;linarith only[e1,I,high.eq,lm,K,S,cm,D,ut,e0,d9,y7,ie,F];linarith only[I,S,high.w2,ie,j];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;linarith only[e1,cm,S,I,K,high.eq,lm,D,ut,e0,d9,y7,ie,F];linarith only[I,S,high.w2,ie,j]
    ·linarith only[ge8,lm,e1,av,K,high.eq,cm,high.w2,ie,e0,d9,O,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 K with D|⟨D,S⟩|D;linarith only[e1,high.eq,e5,a2,e6,D,e2,ie,e4,av,e0,d9,y,K];linarith only[e4,av,a2,high.eq,e5,e2,K,ie,un,S,d9,y,D];linarith only[D,e1,lm,a2,ie,high.eq,K,high.w2,av,e0,d9,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 K with D|⟨D,S,o⟩|D;linarith only[e1,a2,e5,D,e6,high.eq,e2,ie,e4,av,e0,d9,y,K];linarith only[a2,e1,av,e5,high.eq,high.w2,e2,ie,e6,e4,S,o,y,K];linarith only[D,K,e1,lm,high.eq,ie,cm,high.w2,av,e0,d9,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[av,high.eq,e5,e1,a2,lm,e2,ie,e4,un,e0,d9,y,K]
theorem uBR5:Rules53 .g 256 ⟨1546240,1546240,-4328448,953496,1210728,-2164224,-592744,0,49390,2782208,0,0,-641274,0,60996,1207,43741⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨V,W,a7,b2⟩|⟨V,W⟩|⟨V,W⟩|⟨V,W⟩|⟨V,W⟩;linarith only[V,erz,ezr,h.q.hc,un,W,a7,b2];linarith only[un,h.q.hc,erz,ezr,h.q.hL,h.q.hX,W,V];linarith only[un,h.q.hc,erz,ezr,h.q.hL,h.q.hX,W,V];linarith only[un,h.q.hc,erz,ezr,h.q.hL,h.q.hX,W,V];linarith only[ez,kwz,h.q.hc,h.q.hi,kz,uk,h.q.hL,h.q.hX,W,uv,V]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.hL
  have e0:=h.q.hX
  have e4:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨V,W⟩|⟨V,W⟩|⟨V,W,a7⟩|⟨V,W,a7⟩|⟨V,W⟩;rcases hf with D|D;linarith only[h.q.hi,D,ie,h.q.hK,h.so,h.q.hc,h.b0,e4,uv,d9,e0,W,hg];linarith only[V,D,ie,h.so,h.q.hc,h.b0,e4,av,un,d9,e0,W,hg];rcases hf with D|D;linarith only[h.so,V,e4,h.q.hi,h.q.hc,h.b0,ie,D,uv,d9,e0,W,hg];rcases h.far1 hg more V with I|I;linarith only[h.so,V,ie,e4,h.q.hc,h.b0,av,D,un,d9,I,W,hg];linarith only[av,V,cm,ie,D,h.b0,h.so,e4,un,d9,e0,W,I];rcases id hp with D|⟨D,S⟩|D;linarith only[D,V];linarith only[h.so,ie,h.q.he.2,her,gr,h.b0,cm,h.q.hi,uv,S,e0,a7,V];linarith only[hw,ie,h.q.he.2,her,gr,cm,h.q.hi,uv,d9,e0,a7,D];linarith only[hw,ie,h.q.he.2,her,gr,cm,uv,h.q.hi,d9,e0,a7,V];linarith only[hw,ie,h.q.he.2,her,gr,uv,cm,h.q.hi,d9,e0,W,V]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e1:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,O⟩|⟨F,O,U,a5⟩|⟨F,O,U,a5⟩|⟨F,O,U⟩;rcases nu with D|D;linarith only[hk,e1,h.so,D,h.q.hc,h.b0,ie,av,un,F,hX,O,lmu,hg];linarith only[h.so,hk,e1,h.q.hi,D,h.q.hc,h.b0,ie,uv,F,hX,O,lmu,hg];rcases nu with D|D;linarith only[hk,e1,h.so,D,h.q.hc,h.b0,ie,av,un,a5,F,hg,xmu,O];linarith only[h.so,hk,e1,h.q.hi,D,h.q.hc,h.b0,ie,uv,a5,F,hg,xmu,O];rcases nu with D|D;linarith only[hk,e1,h.so,F,h.q.hc,h.b0,ie,av,un,hg,D,xmu,lmu,a5];linarith only[h.so,hk,e1,h.q.hi,F,h.q.hc,h.b0,ie,uv,hg,D,xmu,lmu,a5];linarith only[ur,hk,h.b0,rv,ie,K,h.q.hi,h.so,O,cm,F,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[hk,e1,h.so,D,av,h.b0,ie,cm,un,y,hX,hL,lmu,K];linarith only[h.so,hk,h.q.hi,D,ie,h.b0,cm,uv,y,rv,xmu,lmu,ur,K]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.hv.1
  have e0:=h.q.hX
  have e1:=h.q.hL
  have e2:=h.q.hv.2
  have e3:=h.q.hi
  have e4:=h.b0
  have e5:=h.so
  have e6:=h.q.he.2
  have e7:=h.q.he.1
  have e8:=h.q.ha
  have e9:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a2⟩|⟨K,a2⟩|⟨K,a2⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,O,U,a5⟩|⟨F,O,U⟩|⟨F,O,U⟩|⟨F,O⟩|⟨F,O,U,a5⟩|⟨F,O,U⟩|⟨F,O,U,_⟩|⟨F,O⟩
   ·linarith only[hw,high.eq,e4,e2,d9,e5,e8,F,hg]
   ·linarith only[d9,e8,e2,F,e4,hw,e5,high.eq,hg]
   ·linarith only[av,un,ie,e5,e9,e4,e2,hg,high.eq,O,e0,U,F]
   ·obtain D|D:=h.byR74 115;rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=h.byR74 114;linarith only[J,high.eq,e6,d9,e8,e5,e4,hg,e2,F];obtain N|N:=step53 k 140;rcases h.uCases with Q|⟨Q,c6,c4,c8,d0⟩;linarith only[d9,e5,N,K,e4,J,cm,ie,Q,e1,e0,O,F];linarith only[e5,d9,high.eq,e6,c4,e2,e4,D,hg,F];obtain Q|Q:=step53 r 230;linarith only[high.eq,e8,F,N,Q,hg];rcases h.uCases with B|⟨B,b7,b5,c2,c3⟩;linarith only[D,B,Q,F,K,e4,I,e5,cm,e1,e0,O];linarith only[N,D,F,b5,hg,high.eq,e6];linarith only[D,high.eq,j,e6,a0,hg,F];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;rcases h.uCases with J|⟨J,a1,b1,b3,a9⟩;linarith only[e7,D,J,F,K,e4,I,e1,e0,O,e5,cm];linarith only[D,e5,high.eq,b1,F,e9,e4,I,hg,um,e1,e0,O,ie];linarith only[D,I,e3,F,K,cm,ie,uv,e1,e0,O,j,high.eq]
   ·linarith only[e4,high.eq,e5,e2,e9,ie,hg,av,un,O,U,a5,F]
   ·obtain D|D:=step53 r 180;rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=step53 r 178;linarith only[e4,d9,e2,e8,high.eq,e5,hg,J,F];obtain N|N:=h.byR74 89;rcases h.uCases with Q|⟨Q,c6,c4,c8,d0⟩;obtain B|B:=step53 k 165;linarith only[d9,e2,B,e4,J,e5,F];obtain l|l:=step53 i 0;linarith only[e6,high.eq,N,la,e8,l,e4,d9,hg,F];linarith only[cm,high.eq,l,B,ie,K,J,I,av,e1,O,U,F];linarith only[N,high.eq,d9,c4,e4,e2,e5,hg,e6,F];rcases h.uCases with Q|⟨Q,c6,c4,c8,d0⟩;rcases h.ueM high with ⟨B,b7⟩|B|⟨B,b7,b5,c2⟩|⟨B,b7,b5,c2⟩;obtain l|l:=h.byT74 0;linarith only[B,Q,l];obtain a4|a4:=step53 k 166;linarith only[e4,D,e5,N,d9,ie,a4,F];linarith only[I,N,K,Q,a4,cm,e7,e1,O,U,e3,F];linarith only[cm,high.eq,Q,e3,N,K,I,e7,e1,O,U,B,F];linarith only[high.eq,e5,ie,e4,D,hg,N,b7,d9,F];linarith only[d9,e6,D,e5,e4,b5,hg,high.eq,F];linarith only[ie,high.eq,e5,e4,N,d9,hg,c4,D,F];linarith only[j,high.eq,D,hg,a0,F];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;linarith only[e7,um,D,K,e4,I,cm,e1,O,U,e5,F];linarith only[ie,high.eq,e3,D,K,I,cm,uv,e1,O,U,j,F]
   ·rcases h.ubv high with ⟨D,S⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6,b9⟩|⟨D,S,o,a6,b9⟩
    ·rcases h.cash67 with I|⟨I,j⟩;linarith only[D,I];rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;obtain N|N:=h.byT74 0;obtain Q|Q:=step53 k 213;obtain B|B:=step53 e 0;linarith only[d9,B,high.eq,K,ie,Q,lm,F];obtain l|l:=h.byR74 85;linarith only[hg,l,e2,D,av,d9,lm,N,e6];linarith only[cm,um,high.w5,K,B,l,O,e0,U,J,F];obtain B|B:=step53 r 172;linarith only[d9,av,high.eq,B,F,D,Q,N,hg];linarith only[D,cm,e7,uv,e3,K,Q,N,O,e0,U,F,B];obtain Q|Q:=h.byR74 85;obtain B|B:=step53 r 170;linarith only[ie,hg,e8,d9,e2,lm,B];rcases h.uCases with l|⟨l,d1,c9,d2,d3⟩;obtain a4|a4:=step53 k 213;obtain b4|b4:=step53 i 0;linarith only[high.eq,b4,a4,Q,K,B,lm,F];obtain c0|c0:=step53 k 212;linarith only[c0,high.eq,ie,e2,K,lm,d9,F];linarith only[ie,K,F,cm,B,J,b4,c0,l,O,e0,U];linarith only[B,e8,Q,F,J,e9,e3,high.eq,a4,av,O,e0,U];linarith only[hg,c9,Q,e2,lm,e6,d9];rcases h.uCases with B|⟨B,b7,b5,c2,c3⟩;obtain l|l:=step53 k 213;obtain a4|a4:=ubS (ubj a) (by decide) 1;linarith only[ay,high.eq,ie,a4,K,Q,l,d9,lm,F];obtain b4|b4:=step53 r 172;linarith only[hg,ie,lm,b4,a4,d9,Q,ya];linarith only[b4,cm,high.w5,ie,K,J,B,O,e0,U,l,F];linarith only[e7,e3,F,K,J,l,B,O,e0,U,Q,cm];obtain l|l:=step53 k 213;obtain a4|a4:=ubS (ubj a) (by decide) 1;linarith only[ie,high.eq,Q,ay,lm,K,a4,l,d9,F];obtain b4|b4:=step53 r 172;linarith only[ie,lm,hg,b4,a4,Q,d9,ya];obtain c0|c0:=step53 e 0;linarith only[ie,high.w5,l,c0,K,b4,d9,F];linarith only[cm,high.w5,b4,K,c0,um,O,e0,U,J,F];obtain a4|a4:=step53 r 172;linarith only[hg,l,b5,high.eq,a4,F];linarith only[e7,e3,F,a4,uv,l,K,B,O,e0,U,cm];linarith only[a9,D]
    ·rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=h.byR74 85;obtain N|N:=step53 r 170;linarith only[d9,e2,S,N,lm,hg,high.eq,e8];linarith only[high.eq,I,o,N,cm,K,D,ut,O,e0,U,J,F];linarith only[high.eq,I,e7,e3,K,S,cm,D,ut,O,e0,U,J,F];obtain J|J:=h.byR74 85;linarith only[I,e2,j,high.eq,hg,high.w2,J,e6];linarith only[ie,I,high.eq,K,e3,cm,J,uv,O,e0,U,j,F]
    ·rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=step53 k 213;linarith only[lm,I,K,e6,S,J,high.eq,F];linarith only[high.eq,o,e6,hg,e9,J,I,D,ut,O,e0,U,e3,F];linarith only[e3,o,high.w2,e6,I,j]
    ·rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[d9,high.eq,lm,ie,S,ay,J];obtain N|N:=step53 k 213;obtain Q|Q:=h.byR74 85;linarith only[d9,Q,ya,lm,e2,hg,J,e6];obtain B|B:=ubS (ubj a) (by decide) 1;linarith only[d9,N,ay,Q,K,lm,high.eq,B,ie,F];obtain l|l:=step53 r 172;linarith only[Q,ya,l,hg,lm,d9,B,ie];linarith only[cm,N,high.w5,K,l,I,D,ut,O,e0,U,ie,F];linarith only[e7,hg,S,e3,e9,high.eq,N,D,ut,O,e0,U,I,F];linarith only[I,S,high.w2,ie,j]
    ·rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[S,ay,high.eq,d9,lm,ie,J];obtain N|N:=step53 k 213;obtain Q|Q:=h.byR74 85;linarith only[J,hg,e2,lm,d9,ya,e6,Q];obtain B|B:=ubS (ubj a) (by decide) 1;linarith only[high.eq,N,d9,ay,K,lm,B,ie,Q,F];obtain l|l:=step53 r 172;linarith only[ie,Q,l,hg,d9,ya,lm,B];linarith only[high.w5,l,cm,K,I,N,D,ut,O,e0,U,ie,F];linarith only[N,high.eq,ie,S,F,e9,I,D,ut,O,e0,U,e3,hg];linarith only[S,I,high.w2,ie,j]
   ·rcases se K F with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,S⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6,b9⟩|⟨D,S,o,a6,b9⟩;rcases h.cash67 with I|⟨I,j⟩;linarith only[D,I];rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;obtain N|N:=h.byT74 0;obtain Q|Q:=step53 k 277;obtain B|B:=step53 e 0;linarith only[d9,B,high.eq,K,ie,Q,lm,F];obtain l|l:=h.byR74 85;linarith only[hg,l,e2,D,av,d9,lm,N,e6];linarith only[cm,um,high.w5,K,B,l,e1,e0,y7,J,F];linarith only[av,e7,high.eq,e9,uv,e3,D,Q,N,e1,e0,y7,eq7,cm];obtain Q|Q:=h.byR74 85;obtain B|B:=step53 r 170;linarith only[ie,hg,e8,d9,e2,lm,B];rcases h.uCases with l|⟨l,d1,c9,d2,d3⟩;linarith only[high.eq,cm,J,B,Q,K,lm,l,e1,e0,y7,F];linarith only[hg,c9,Q,e2,lm,e6,d9];rcases h.uCases with B|⟨B,b7,b5,c2,c3⟩;obtain l|l:=step53 k 277;linarith only[cm,J,ie,high.eq,K,l,Q,B,e1,e0,y7,lm,F];linarith only[e7,l,eq7,K,J,Q,B,e1,e0,y7,e3,cm];obtain l|l:=step53 k 277;obtain a4|a4:=ubS (ubj a) (by decide) 1;linarith only[ie,d9,Q,ay,high.eq,K,lm,l,a4,F];obtain b4|b4:=step53 r 172;linarith only[ie,d9,hg,lm,b4,Q,a4,ya];linarith only[ie,cm,J,high.w5,l,K,b4,um,e1,e0,y7,F];linarith only[e9,l,eq7,high.eq,J,e7,av,B,e1,e0,y7,e3,cm];linarith only[D,a9];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=h.byR74 85;obtain N|N:=step53 r 170;linarith only[lm,e2,S,N,d9,hg,high.eq,e8];linarith only[I,high.eq,N,o,K,cm,D,ut,e1,e0,y7,J,F];linarith only[S,I,cm,e7,K,e3,high.eq,D,ut,e1,e0,y7,J,F];obtain J|J:=h.byR74 85;linarith only[high.eq,e2,j,I,hg,high.w2,J,e6];linarith only[e3,cm,I,K,ie,high.eq,J,uv,e1,e0,y7,j,F];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=step53 k 277;linarith only[lm,I,K,e6,S,J,high.eq,F];linarith only[high.eq,o,e6,hg,e9,J,I,D,ut,e1,e0,y7,e3,eq7];linarith only[e3,o,high.w2,e6,I,j];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[d9,high.eq,lm,ie,S,ay,J];obtain N|N:=step53 k 277;obtain Q|Q:=h.byR74 85;linarith only[d9,lm,ya,e6,e2,hg,J,Q];linarith only[lm,high.eq,Q,high.w5,K,cm,N,D,ut,e1,e0,y7,ie,F];linarith only[e7,hg,S,e3,e9,high.eq,N,D,ut,e1,e0,y7,I,eq7];linarith only[I,S,high.w2,ie,j];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[d9,S,ay,high.eq,lm,ie,J];obtain N|N:=step53 k 277;obtain Q|Q:=h.byR74 85;linarith only[d9,hg,e2,lm,J,ya,e6,Q];linarith only[N,lm,high.w5,Q,cm,K,high.eq,D,ut,e1,e0,y7,ie,F];linarith only[high.eq,I,ie,S,N,e9,eq7,D,ut,e1,e0,y7,e3,hg];linarith only[I,S,high.w2,ie,j]
    ·linarith only[ge8,lm,e3,high.w5,K,high.eq,cm,high.w2,ie,e1,e0,O,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 K with D|⟨D,S⟩|D;linarith only[av,high.eq,e2,a2,D,e4,ie,e5,un,e1,e0,y,K];linarith only[e5,av,a2,high.eq,e2,e4,K,ie,un,S,e0,y,D];linarith only[D,e3,lm,a2,ie,high.eq,K,high.w2,high.w5,e1,e0,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 K with D|⟨D,S,o⟩|D;linarith only[av,a2,e2,D,high.eq,e4,ie,e5,un,e1,e0,y,K];linarith only[K,e3,av,e7,high.eq,high.w2,e4,ie,cm,e5,S,o,y,e8];linarith only[D,K,e3,lm,high.eq,ie,cm,high.w2,high.w5,e1,e0,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[av,high.eq,e7,high.w2,a2,e4,ie,e5,un,e1,e0,y,K]
theorem uBR6:Rules53 .g 256 ⟨1731899392,300099584,-4801593344,1074685472,1326111200,-2400796672,-657213920,0,44119437,1548093440,0,276301824,-701898516,0,65159508,2704682,48127382⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.hc
  have e0:=h.bi
  have e2:=h.q.hv.1
  have e3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨V,W,a7,b2⟩|⟨V,W⟩|⟨V,W⟩|⟨V,W⟩|⟨V,W⟩
  ·rcases h.ucJ with ⟨D,S⟩|⟨D,S⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6⟩
   ·obtain I|I:=h.byT74 0;linarith only[erz,h.so,d9,e0,e2,ezr,I,h.q.he.2,W,a7,b2,ez,D];linarith only[ez,V,re,erz,ezr,d9,e0,h.so,un,W,a7,b2,I]
   ·obtain I|I:=step53 k (-1)
    ·linarith only[h.q.hs,e3,re,d9,h.so,e2,V,uk,ut,W,a7,b2,I]
    ·rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩
     ·obtain N|N:=step53 r 0;linarith only[V,J,erz,ezr,d9,e0,N,I,h.pay.pole.1,re,W,a7,b2];obtain Q|Q:=ubS (ubj a) (by decide) 0;linarith only[S,V,Q,J,d9,e0,ay,ez,D,ut,W,a7,b2,erz,N];obtain B|B:=step53 e 0;linarith only[I,B,h.so,V,d9,e0,J,N,D,ut,W,a7,b2];linarith only[V,erz,B,d9,e0,ez,e2,ue,ut,W,a7,b2,h.oddLimit,Q]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      linarith only[V,S,ez,vr,e3,d9,e0,h.q.hi,uv,ut,W,a7,b2,a1]
   ·linarith only[h.so,S,ez,V,d9,e0,erz,o,h.pay.pole.1,un,W,a7,b2,ezr]
   ·linarith only[o,ez,V,ut,d9,e0,av,h.q.hi,h.q.he.1,h.so,W,a7,b2,S]
   ·linarith only[o,ez,V,ut,d9,e0,av,h.q.hi,h.q.he.1,h.so,W,a7,b2,S]
   ·linarith only[o,ez,V,d9,e0,erz,h.q.he.1,D,ut,W,a7,b2,h.so,S]
   ·linarith only[o,ez,V,d9,h.q.he.1,h.so,e0,erz,D,ut,W,a7,b2,S]
  ·linarith only[ez,e2,ezr,d9,e0,erz,e3,h.q.hr,ut,h.q.hL,h.q.hX,W,V]
  ·linarith only[ez,h.q.hr,ezr,d9,e0,erz,e3,ut,h.q.hL,h.q.hX,W,e2,V]
  ·linarith only[ez,h.q.hr,ezr,d9,e0,erz,e3,ut,h.q.hL,h.q.hX,W,e2,V]
  ·linarith only[h.q.he.2,ez,kwz,d9,e0,e2,kz,uk,ut,h.q.hL,h.q.hX,W,V]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.he.2
  have e1:=h.q.hL
  have e3:=h.q.hX
  have e6:=h.q.hv.2
  have e8:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨V,W⟩|⟨V,W⟩|⟨V,W,a7⟩|⟨V,W,a7⟩|⟨V,W⟩;rcases hf with D|D;linarith only[h.q.hi,D,d9,h.q.hK,h.so,h.q.hc,h.bi,e6,uv,ut,e1,e3,W,hg];linarith only[V,D,d9,h.so,h.q.ha,h.q.hc,h.bi,e6,av,e8,h.q.hv.1,e1,e3,W,hg];rcases hf with D|D;linarith only[h.so,V,e6,h.q.hi,h.q.hc,h.bi,d9,D,uv,ut,e1,e3,W,hg];rcases h.far1 hg more V with I|I;obtain J|J:=step53 k 114;linarith only[e6,h.b0,J,d9,h.q.ha,h.so,h.q.hc,h.q.hv.1,D,av,ut,e1,I,W,hg];rcases h.vCases with N|⟨N,b6,c1,c5,c7,d4⟩;linarith only[h.so,V,d9,h.q.ha,J,h.q.hc,h.bi,av,D,e8,N,e1,I,W,hg];linarith only[h.so,V,d9,e6,av,h.q.hc,h.bi,b6,D,e8,ut,e1,I,W,hg];linarith only[av,V,cm,d9,h.q.ha,D,h.bi,h.so,e6,e8,h.q.hv.1,e1,e3,W,I];rcases id hp with D|⟨D,S⟩|D;linarith only[D,V];linarith only[h.so,ie,d9,her,gr,h.bi,cm,h.q.hi,uv,ut,S,e3,a7,V];linarith only[hw,ie,d9,her,gr,h.bi,cm,h.q.hi,uv,ut,e1,e3,a7,D];linarith only[hw,ie,d9,her,gr,h.bi,ut,cm,uv,h.q.hi,e1,e3,a7,V];linarith only[hw,ie,d9,her,gr,h.bi,uv,cm,h.q.hi,ut,e1,e3,W,V]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.bi
  have e0:=h.q.he.2
  have e1:=h.so
  have e2:=h.q.hv.2
  have e4:=h.pay.pole.1
  have e5:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,O⟩|⟨F,O,U,a5⟩|⟨F,O,U,a5⟩|⟨F,O,U⟩
   ·rcases nu with D|D;linarith only[hk,e2,e1,h.q.ha,D,h.q.hc,d9,e0,av,e4,e5,F,hX,O,lmu,hg];linarith only[e1,hk,e2,h.q.hi,D,h.q.hc,d9,e0,uv,ut,F,hX,O,lmu,hg]
   ·rcases nu with D|D;linarith only[hk,e2,e1,h.q.ha,D,h.q.hc,d9,e0,av,e4,e5,a5,F,hg,xmu,O];linarith only[e1,hk,e2,h.q.hi,D,h.q.hc,d9,e0,uv,ut,a5,F,hg,xmu,O]
   ·rcases nu with D|D;linarith only[hk,e2,e1,h.q.ha,F,h.q.hc,d9,e0,av,e4,e5,hg,D,xmu,lmu,a5];linarith only[e1,hk,e2,h.q.hi,F,h.q.hc,d9,e0,uv,ut,hg,D,xmu,lmu,a5]
   ·rcases nu with D|D
    ·linarith only[hk,e2,e1,rv,D,K,d9,e0,av,e4,un,re,cm,xmu,lmu,U]
    ·rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩
     ·rcases h.uCases with J|⟨J,a1,b1,b3,a9⟩;rcases uca nuq with N|⟨N,b6⟩;linarith only[e1,hk,e0,I,D,K,d9,e2,J,ut,O,cm,F,N,U];obtain Q|Q:=step53 k (-1);linarith only[e2,re,e5,ie,h.b0,e1,hk,Q];obtain B|B:=step53 b 0;linarith only[re,I,B,hk,K,d9,e1,Q,uk,ut,O,cm,F,U];linarith only[re,Q,J,ie,K,d9,e0,hk,ut,O,cm,F,B,U];linarith only[uk,hk,e0,a1,K,d9,uv,e2,O,cm,F,ur,J,U]
     ·have vr:=hv I
      rcases uca nuq with J|⟨J,a1⟩;linarith only[e1,hk,e2,D,K,d9,h.q.hi,e0,uv,ut,O,cm,F,J,U];obtain N|N:=h.byR74 0;linarith only[vr,e0,N];linarith only[N,ie,h.q.hi,e0,K,d9,e1,uv,ut,O,cm,F,hk,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[hk,e2,e1,h.q.ha,D,av,d9,e0,cm,e4,e5,y,hX,hL,lmu,K];linarith only[e1,hk,e2,D,e0,d9,cm,re,ut,y,rv,xmu,lmu,uv,K]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.he.2
  have e0:=h.q.hv.2
  have e1:=h.q.hX
  have e2:=h.bi
  have e3:=h.so
  have e4:=h.q.hv.1
  have e5:=h.q.hL
  have e7:=h.q.ha
  have e8:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a2⟩|⟨K,a2⟩|⟨K,a2⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,O,U,a5⟩|⟨F,O,U⟩|⟨F,O,U⟩|⟨F,O⟩|⟨F,O,U,a5⟩|⟨F,O,U⟩|⟨F,O,U,_⟩|⟨F,O⟩
   ·linarith only[hw,high.eq,h.b0,e0,e4,e3,e7,F,hg]
   ·linarith only[e4,e7,e0,F,h.b0,hw,e3,high.eq,hg]
   ·linarith only[av,e3,e8,la,d9,h.q.hc,ut,e0,hg,high.eq,O,e1,U,F]
   ·obtain D|D:=h.byR74 115;rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=h.byR74 114;linarith only[J,high.eq,d9,e4,e7,e3,h.b0,hg,e0,F];rcases h.uCases with N|⟨N,b6,c1,c5,c7⟩;rcases h.ueM high with ⟨Q,c6⟩|Q|⟨Q,c6,c4,c8⟩|⟨Q,c6,c4,c8⟩;obtain B|B:=h.byT74 0;linarith only[Q,N,B];linarith only[B,e3,d9,I,K,N,e2,cm,J,ie,e5,e1,O,F];obtain B|B:=step53 k 140;linarith only[e4,high.eq,e3,B,K,h.b0,J,ie,Q,F];linarith only[high.eq,B,d9,F,K,e2,I,la,cm,N,ut,e5,e1,O,J];linarith only[F,c6,e3,e0,h.q.hc,e4,high.eq,hg,d9,ut,e5,e1,O,N,D];linarith only[high.eq,e3,d9,D,h.b0,c4,hg,e4,F];linarith only[D,e3,high.eq,c1,F,h.b0,e4,hg,e0,d9];linarith only[D,high.eq,j,d9,a0,hg,F];linarith only[D,e3,h.q.hi,cm,K,e2,F,uv,ut,e5,e1,O,e0,ie]
   ·linarith only[high.eq,e3,e0,la,h.q.hc,d9,hg,av,e8,ut,O,U,a5,F]
   ·obtain D|D:=step53 r 180;rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=step53 r 178;linarith only[h.b0,e4,e0,e7,high.eq,e3,hg,J,F];rcases h.uCases with N|⟨N,b6,c1,c5,c7⟩;obtain Q|Q:=step53 k 165;linarith only[e4,e0,Q,h.b0,J,e3,F];linarith only[d9,high.eq,Q,e0,h.q.hc,e2,I,la,hg,av,ut,e5,O,U,F];linarith only[e0,high.eq,e3,c1,h.b0,e4,D,hg,F];linarith only[j,high.eq,D,hg,a0,F];linarith only[d9,e0,D,h.q.hi,K,e2,cm,uv,ut,e5,O,U,e3,F]
   ·rcases h.ubv high with ⟨D,S⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6,b9⟩|⟨D,S,o,a6,b9⟩;rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;rcases h.cash67 with J|⟨J,a1⟩;linarith only[D,J];obtain N|N:=h.byT74 0;obtain Q|Q:=h.byR74 85;linarith only[hg,e0,D,Q,e4,lm,av,N,d9];linarith only[ie,cm,D,K,e2,Q,high.w5,uv,N,O,e1,U,d9,F];linarith only[cm,e0,N,high.eq,I,K,e2,lm,high.w2,d9,av,O,e1,U,F];linarith only[D,a3];obtain I|I:=h.byR74 84;linarith only[e4,e0,e7,lm,hg,d9,I];rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;obtain N|N:=step53 a 0;obtain Q|Q:=step53 r 170;linarith only[e7,Q,high.eq,S,hg,I];linarith only[h.q.hi,Q,av,N,high.eq,K,e2,cm,I,e8,un,O,e1,U,F];linarith only[N,J,o,I,high.eq,K,e2,S,cm,D,ut,O,e1,U,F];linarith only[d9,high.w2,J,high.eq,K,e2,e0,cm,uv,ut,O,e1,U,a1,F];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=step53 b 0;linarith only[cm,e7,lm,K,J,d9,S,I,av,ut,O,e1,U,high.eq,F];linarith only[e2,I,d9,S,J];linarith only[h.q.hi,o,high.w2,d9,I,j];obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[e4,high.eq,lm,ie,S,ay,I];obtain J|J:=step53 k 212;linarith only[e4,high.eq,J,lm,K,e0,ie,F];linarith only[o,cm,S,ie,K,e2,high.eq,J,D,ut,O,e1,U,lm,F];obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[S,ay,high.eq,e4,lm,ie,I];obtain J|J:=step53 k 212;linarith only[lm,e0,J,high.eq,K,e4,ie,F];linarith only[high.eq,ie,lm,F,K,e2,S,o,D,ut,O,e1,U,J,cm]
   ·rcases se K F with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lm,e0,high.eq,K,e2,d9,cm,high.w2,uv,ut,e5,e1,y7,high.w5,F]
    ·linarith only[ge8,lm,ut,e0,K,e2,d9,cm,high.w2,high.w5,high.eq,e5,e1,O,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 K with D|⟨D,S⟩|D;linarith only[av,high.eq,e0,a2,ut,D,la,d9,e3,e8,e5,e1,y,K];linarith only[e3,la,av,a2,high.eq,e0,K,d9,e8,ut,S,e1,y,D];rcases h.ubv high with ⟨I,j⟩|⟨I,j,s,a0⟩|⟨I,j,s,a0⟩|⟨I,j,s,a0,a3⟩|⟨I,j,s,a0,a3⟩;rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;linarith only[a2,e0,high.w2,lm,av,e2,d9,K,high.eq,I,J,e5,e1,y,D];linarith only[I,a9];linarith only[s,a2,e4,high.eq,d9,e2,K,ie,av,ut,e5,e1,y,high.w2,D];rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;linarith only[a2,K,e7,lm,e2,d9,j,J,av,ut,e5,e1,y,high.eq,D];linarith only[s,h.q.hi,high.w2,d9,J,a1];linarith only[d9,K,high.eq,lm,j,s,e2,a2,I,ut,e5,e1,y,ie,D];linarith only[a2,d9,j,high.eq,s,e2,K,lm,I,ut,e5,e1,y,ie,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 K with D|⟨D,S,o⟩|D;linarith only[av,a2,e0,D,ut,high.eq,la,d9,e3,e8,e5,e1,y,K];linarith only[a2,la,av,e0,high.eq,high.w2,d9,K,e3,ut,S,o,y,D];linarith only[D,K,lm,d9,high.eq,e2,high.w5,cm,high.w2,e0,ut,e5,e1,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[av,high.eq,e0,high.w2,a2,lm,la,d9,e3,e2,ut,e5,e1,y,K]
theorem uBR7:Rules53 .g 256 ⟨149575262208,149575262208,-419873515520,92387985840,117548771920,-209936757760,-57187276368,0,4073727925,144985747456,0,0,-62133052084,0,5909514496,117893546,4237923718⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨V,W,a7,b2⟩|⟨V,W⟩|⟨V,W⟩|⟨V,W⟩|⟨V,W⟩;linarith only[V,erz,ezr,h.q.hc,un,W,a7,b2];linarith only[un,h.q.hc,erz,ezr,h.q.hL,h.q.hX,W,V];linarith only[un,h.q.hc,erz,ezr,h.q.hL,h.q.hX,W,V];linarith only[un,h.q.hc,erz,ezr,h.q.hL,h.q.hX,W,V];linarith only[ez,kwz,h.q.hc,h.q.hi,kz,uk,h.q.hL,h.q.hX,W,uv,V]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.he.2
  have e0:=h.q.hL
  have e1:=h.q.hX
  have e5:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨V,W⟩|⟨V,W⟩|⟨V,W,a7⟩|⟨V,W,a7⟩|⟨V,W⟩;rcases hf with D|D;linarith only[h.q.hi,D,d9,h.q.hK,h.so,h.q.hc,h.b0,e5,uv,e0,e1,W,hg];linarith only[V,D,d9,h.so,h.q.hc,h.b0,e5,av,un,e0,e1,W,hg];rcases hf with D|D;linarith only[h.so,V,e5,h.q.hi,h.q.hc,h.b0,d9,D,uv,e0,e1,W,hg];rcases h.far1 hg more V with I|I;linarith only[h.so,V,d9,e5,h.q.hc,h.b0,av,D,un,e0,I,W,hg];linarith only[av,V,cm,d9,D,h.b0,h.so,e5,un,e0,e1,W,I];rcases id hp with D|⟨D,S⟩|D;linarith only[D,V];linarith only[h.so,ie,d9,her,gr,h.b0,cm,h.q.hi,uv,S,e1,a7,V];linarith only[hw,ie,d9,her,gr,cm,h.q.hi,uv,e0,e1,a7,D];linarith only[hw,ie,d9,her,gr,cm,uv,h.q.hi,e0,e1,a7,V];linarith only[hw,ie,d9,her,gr,uv,cm,h.q.hi,e0,e1,W,V]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.so
  have e0:=h.b0
  have e1:=h.q.he.2
  have e2:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,O⟩|⟨F,O,U,a5⟩|⟨F,O,U,a5⟩|⟨F,O,U⟩
   ·rcases nu with D|D;linarith only[hk,e2,d9,D,h.q.hc,e0,e1,av,un,F,hX,O,lmu,hg];linarith only[d9,hk,e2,h.q.hi,D,h.q.hc,e0,e1,uv,F,hX,O,lmu,hg]
   ·rcases nu with D|D;linarith only[hk,e2,d9,D,h.q.hc,e0,e1,av,un,a5,F,hg,xmu,O];linarith only[d9,hk,e2,h.q.hi,D,h.q.hc,e0,e1,uv,a5,F,hg,xmu,O]
   ·rcases nu with D|D;linarith only[hk,e2,d9,F,h.q.hc,e0,e1,av,un,hg,D,xmu,lmu,a5];linarith only[d9,hk,e2,h.q.hi,F,h.q.hc,e0,e1,uv,hg,D,xmu,lmu,a5]
   ·rcases nu with D|D
    ·linarith only[hk,e2,d9,rv,D,K,e0,e1,av,un,cm,xmu,lmu,U]
    ·rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩
     ·linarith only[I,hk,d9,ue,K,e0,uk,ie,O,cm,F,re,U]
     ·have vr:=hv I
      rcases uca nuq with J|⟨J,a1⟩;linarith only[d9,hk,e2,D,K,e0,h.q.hi,e1,uv,O,cm,F,J,U];obtain N|N:=h.byR74 0;linarith only[vr,e1,N];linarith only[N,ie,h.q.hi,e1,K,e0,d9,uv,O,cm,F,hk,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[hk,e2,d9,D,av,e0,e1,cm,un,y,hX,hL,lmu,K];linarith only[d9,hk,e2,D,e1,e0,cm,uv,y,rv,xmu,lmu,re,K]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.he.2
  have e0:=h.q.hX
  have e1:=h.q.hv.2
  have e2:=h.q.hv.1
  have e3:=h.q.hL
  have e4:=h.b0
  have e5:=h.q.hi
  have e6:=h.q.ha
  have e7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a2⟩|⟨K,a2⟩|⟨K,a2⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,O,U,a5⟩|⟨F,O,U⟩|⟨F,O,U⟩|⟨F,O⟩|⟨F,O,U,a5⟩|⟨F,O,U⟩|⟨F,O,U,_⟩|⟨F,O⟩
   ·linarith only[hw,high.eq,e4,e1,e2,e7,e6,F,hg]
   ·linarith only[e2,e6,e1,F,e4,hw,e7,high.eq,hg]
   ·linarith only[av,e7,la,d9,h.q.hc,e4,e1,hg,high.eq,O,e0,U,F]
   ·obtain D|D:=h.byR74 115;rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=h.byR74 114;linarith only[J,high.eq,d9,e2,e6,e7,e4,hg,e1,F];rcases h.uCases with N|⟨N,b6,c1,c5,c7⟩;obtain Q|Q:=step53 k 140;linarith only[d9,e7,Q,K,e4,J,cm,ie,N,e3,e0,O,F];linarith only[high.eq,Q,N,F,h.q.hc,e4,I,la,e5,d9,e3,e0,O,J];linarith only[D,e7,high.eq,c1,F,e4,e2,hg,e1,d9];linarith only[D,high.eq,j,d9,a0,hg,F];linarith only[D,e7,e5,cm,K,e4,F,uv,e3,e0,O,e1,ie]
   ·linarith only[e4,high.eq,e7,e1,h.q.hc,d9,hg,av,un,O,U,a5,F]
   ·obtain D|D:=step53 r 180;rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=step53 r 178;linarith only[e4,e2,e1,e6,high.eq,e7,hg,J,F];rcases h.uCases with N|⟨N,b6,c1,c5,c7⟩;obtain Q|Q:=step53 k 165;linarith only[e2,e1,Q,e4,J,e7,F];obtain B|B:=step53 i 0;obtain l|l:=h.byR74 89;linarith only[d9,high.eq,l,la,e6,B,e4,e2,hg,F];linarith only[cm,N,l,K,e4,I,h.q.he.1,e3,O,U,e7,F];linarith only[cm,high.eq,B,Q,d9,K,J,I,av,e3,O,U,F];linarith only[e1,high.eq,e7,c1,e4,e2,D,hg,F];linarith only[j,high.eq,D,hg,a0,F];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;linarith only[d9,um,D,K,e4,I,cm,e3,O,U,e7,F];linarith only[d9,high.eq,e5,D,K,I,cm,uv,e3,O,U,j,F]
   ·rcases h.ubv high with ⟨D,S⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6,b9⟩|⟨D,S,o,a6,b9⟩
    ·rcases h.cash67 with I|⟨I,j⟩;linarith only[D,I];rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;obtain N|N:=h.byT74 0;obtain Q|Q:=h.byR74 85;linarith only[hg,e1,D,Q,e2,lm,av,N,d9];obtain B|B:=step53 k 213;obtain l|l:=ubS (ubj a) (by decide) 1;linarith only[e2,Q,ay,high.eq,K,ie,l,B,lm,F];obtain a4|a4:=step53 r 172;linarith only[e2,hg,Q,a4,lm,ie,l,ya];linarith only[uv,cm,high.w5,a4,K,d9,D,N,O,e0,U,F];linarith only[D,Q,K,uv,e5,d9,B,N,O,e0,U,F,cm];obtain Q|Q:=h.byR74 84;linarith only[hg,e6,e1,e2,lm,d9,Q];rcases h.uCases with B|⟨B,b7,b5,c2,c3⟩;obtain l|l:=step53 r 170;linarith only[ie,lm,hg,e2,e6,l,Q];obtain a4|a4:=step53 k 212;linarith only[high.eq,lm,ie,K,a4,e1,e2,F];obtain b4|b4:=step53 i 0;obtain c0|c0:=step53 k 213;linarith only[lm,ie,c0,b4,high.eq,K,e2,F];linarith only[d9,e5,F,e6,high.eq,h.q.hc,J,c0,B,O,e0,U,cm];linarith only[b4,cm,J,d9,Q,K,F,a4,B,O,e0,U];obtain l|l:=h.byR74 85;linarith only[hg,b5,l,e1,lm,d9,e2];obtain a4|a4:=step53 k 213;obtain b4|b4:=ubS (ubj a) (by decide) 1;linarith only[ie,high.eq,l,ay,lm,K,b4,a4,e2,F];obtain c0|c0:=step53 r 172;linarith only[ie,lm,hg,c0,b4,l,e2,ya];linarith only[d9,cm,high.w5,K,c0,J,um,O,e0,U,F];linarith only[cm,e5,F,K,uv,a4,d9,B,O,e0,U,l];linarith only[a9,D]
    ·rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=h.byR74 84;linarith only[e2,e1,e6,lm,hg,d9,J];obtain N|N:=step53 r 170;linarith only[e6,N,high.eq,S,hg,J];obtain Q|Q:=step53 e 0;obtain B|B:=h.byR74 85;linarith only[Q,N,B];linarith only[Q,e5,high.eq,K,S,cm,ie,D,ut,O,e0,U,B,F];linarith only[Q,I,o,J,high.eq,K,cm,D,ut,O,e0,U,F];obtain J|J:=h.byR74 85;linarith only[I,e1,j,high.eq,hg,high.w2,J,d9];linarith only[ie,d9,high.eq,K,e5,cm,J,uv,O,e0,U,j,F]
    ·rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=step53 i 0;obtain N|N:=step53 k 213;linarith only[I,lm,K,J,S,N,high.eq,F];linarith only[e5,high.eq,e6,N,h.q.hc,I,d9,D,ut,O,e0,U,cm,F];linarith only[J,d9,S,I];linarith only[e5,o,high.w2,d9,I,j]
    ·rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[e2,high.eq,lm,ie,S,ay,J];obtain N|N:=step53 k 212;linarith only[e2,high.eq,N,lm,K,e1,ie,F];obtain Q|Q:=h.byR74 85;linarith only[hg,high.eq,S,Q,N,F];linarith only[I,h.q.he.1,F,K,high.eq,lm,D,ut,O,e0,U,Q,cm];linarith only[I,S,high.w2,ie,j]
    ·rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[S,ay,high.eq,e2,lm,ie,J];obtain N|N:=step53 k 212;linarith only[lm,e1,N,high.eq,K,e2,ie,F];obtain Q|Q:=h.byR74 85;linarith only[F,N,Q,high.eq,hg,S];linarith only[high.eq,I,ie,Q,e5,K,lm,D,ut,O,e0,U,cm,F];linarith only[S,I,high.w2,ie,j]
   ·rcases se K F with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,S⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6,b9⟩|⟨D,S,o,a6,b9⟩;rcases h.cash67 with I|⟨I,j⟩;linarith only[D,I];rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;obtain N|N:=h.byT74 0;linarith only[e1,cm,D,high.eq,K,d9,av,uv,N,e3,e0,y7,lm,F];obtain Q|Q:=h.byR74 84;linarith only[hg,e6,e1,e2,Q,lm,d9];rcases h.uCases with B|⟨B,b7,b5,c2,c3⟩;obtain l|l:=step53 r 170;linarith only[ie,lm,Q,hg,e2,l,e6];linarith only[l,cm,J,high.eq,K,lm,B,e3,e0,y7,d9,F];linarith only[ie,cm,J,high.eq,K,d9,lm,b5,um,e3,e0,y7,F];linarith only[D,a9];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=h.byR74 84;linarith only[lm,e1,e6,e2,hg,d9,J];obtain N|N:=step53 r 170;linarith only[S,e6,hg,N,high.eq,J];linarith only[I,cm,lm,o,K,N,high.eq,D,ut,e3,e0,y7,F];obtain J|J:=h.byR74 85;linarith only[high.eq,e1,j,I,hg,high.w2,J,d9];linarith only[e5,cm,d9,K,ie,high.eq,J,uv,e3,e0,y7,j,F];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=step53 i 0;linarith only[J,cm,e6,lm,K,I,d9,D,ut,e3,e0,y7,high.eq,F];linarith only[J,d9,S,I];linarith only[e5,o,high.w2,d9,I,j];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;linarith only[d9,I,high.eq,lm,K,S,cm,D,ut,e3,e0,y7,ie,F];linarith only[I,S,high.w2,ie,j];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;linarith only[d9,cm,S,I,K,high.eq,lm,D,ut,e3,e0,y7,ie,F];linarith only[I,S,high.w2,ie,j]
    ·linarith only[ge8,e1,e5,K,d9,cm,high.w2,high.w5,e3,e0,O,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 K with D|⟨D,S⟩|D;linarith only[av,high.eq,e1,a2,D,e4,d9,e7,un,e3,e0,y,K];linarith only[e7,av,a2,high.eq,e1,e4,K,d9,un,S,e0,y,D];rcases h.ubv high with ⟨I,j⟩|⟨I,j,s,a0⟩|⟨I,j,s,a0⟩|⟨I,j,s,a0,a3⟩|⟨I,j,s,a0,a3⟩;rcases h.cash67 with J|⟨J,a1⟩;linarith only[I,J];rcases h.vCases with N|⟨N,b6,c1,c5,c7,d4⟩;linarith only[e1,a2,high.eq,N,K,lm,d9,un,av,e3,e0,y,D];linarith only[c7,I];rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;linarith only[e1,J,a2,lm,high.eq,d9,K,e6,I,ut,e3,e0,y,D];linarith only[J,high.w2,a2,high.eq,e5,K,d9,uv,e3,e0,y,a1,D];rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;linarith only[a2,K,e6,lm,d9,j,J,I,ut,e3,e0,y,high.eq,D];linarith only[s,e5,high.w2,d9,J,a1];linarith only[e5,K,high.eq,lm,j,s,a2,I,ut,e3,e0,y,ie,D];linarith only[a2,e5,j,high.eq,s,K,lm,I,ut,e3,e0,y,ie,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 K with D|⟨D,S,o⟩|D;linarith only[av,a2,e1,D,high.eq,e4,d9,e7,un,e3,e0,y,K];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=h.byR74 255;linarith only[d9,e1,J,e6,lm,K,e2];linarith only[K,e7,I,ie,high.eq,J,e4,cm,av,S,o,y,d9,D];obtain J|J:=h.byR74 256;linarith only[J,e1,j,high.eq,I,d9,K,high.w2];linarith only[J,a2,e1,high.eq,K,ie,e5,uv,S,o,y,j,D];linarith only[D,K,e5,e1,d9,high.w5,cm,high.w2,e3,e0,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[av,high.eq,e1,high.w2,a2,e4,d9,e7,un,e3,e0,y,K]
theorem uBR8:Rules53 .g 512 ⟨1042786304,1042786304,-2930854912,645485036,819942420,-1465427456,-397301268,0,28936558,1872544768,0,0,-436678088,0,42053003,0,29829564⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨V,W,a7,b2⟩|⟨V,W⟩|⟨V,W⟩|⟨V,W⟩|⟨V,W⟩;linarith only[V,erz,ezr,h.q.hc,un,W,b2];linarith only[un,h.q.hc,erz,ezr,h.q.hL,W,V];linarith only[un,h.q.hc,erz,ezr,h.q.hL,W,V];linarith only[un,h.q.hc,erz,ezr,h.q.hL,W,V];linarith only[ez,kwz,h.q.hc,h.q.hi,kz,uk,h.q.hL,W,uv,V]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.so
  have e0:=h.b0
  have e1:=h.q.hL
  have e2:=h.q.hv.2
  have e3:=h.q.hi
  have e4:=h.q.he.2
  have e5:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨V,W⟩|⟨V,W⟩|⟨V,W,a7⟩|⟨V,W,a7⟩|⟨V,W⟩;rcases hf with D|D;linarith only[e3,D,ie,h.q.hK,d9,h.q.hc,e0,e2,uv,e1,W,hg];linarith only[h.q.hK,D,ie,d9,e3,h.q.hc,e0,e2,av,un,e1,W,hg];rcases hf with D|D;linarith only[d9,V,e2,e3,h.q.hc,e0,ie,D,uv,e1,W,hg];obtain I|I:=step53 r 564;rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;obtain N|N:=step53 r 562;linarith only[d9,V,h.q.ha,e2,e0,N,D,e5,hg];obtain Q|Q:=h.byR74 281;rcases h.bucket hg with B|⟨B,b7⟩|⟨B,b7⟩|⟨B,b7⟩;rcases h.uCases with l|⟨l,d1,c9,d2,d3⟩;obtain a4|a4:=step53 i 0;linarith only[hg,V,e4,a4,h.q.ha,d9,e0,e5,D,Q];obtain b4|b4:=step53 k 229;linarith only[e2,V,b4,d9,e0,e5,N];linarith only[cm,V,ie,a4,b4,B,e2,D,av,e1,W,N];linarith only[hg,V,c9,e5,e0,e4,D,d9,e2,Q];linarith only[gr,I,B];linarith only[gr,I,B];linarith only[I,gr,B];rcases h.bucket hg with B|⟨B,b7⟩|⟨B,b7⟩|⟨B,b7⟩;rcases h.uCases with l|⟨l,d1,c9,d2,d3⟩;obtain a4|a4:=step53 k 230;linarith only[ie,V,a4,e5,d9,e0,I,Q];linarith only[cm,V,e3,h.q.he.1,B,l,J,e1,W,a4,Q];linarith only[hg,V,c9,d9,e0,D,e5,ie,I,Q];linarith only[gr,I,B];linarith only[gr,I,B];linarith only[gr,I,B];linarith only[V,I,a1,D,b3,hg];rcases h.bucket hg with J|⟨J,a1⟩|⟨J,a1⟩|⟨J,a1⟩;rcases h.vCases with N|⟨N,b6,c1,c5,c7,d4⟩;linarith only[cm,um,N,J,e0,V,h.q.he.1,e1,W,d9,I];obtain Q|Q:=step53 k 232;linarith only[V,Q,c5,I];linarith only[cm,V,e3,e4,ie,I,J,Q,uv,e1,W];linarith only[av,V,a1,D,ie,e0,d9,e2,un,e1,W,J];linarith only[a1,e2,d9,D,V,e0,ie,av,un,e1,W,J];linarith only[V,e2,d9,a1,D,e0,ie,av,un,e1,W,J];rcases id hp with D|⟨D,S⟩|D;linarith only[D,V];linarith only[d9,ie,e4,her,gr,e0,cm,e3,uv,S,a7,V];linarith only[hw,ie,e4,her,gr,cm,e3,uv,e1,a7,D];linarith only[hw,ie,e4,her,gr,cm,uv,e3,e1,a7,V];linarith only[hw,ie,e4,her,gr,uv,cm,e3,e1,W,V]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e1:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,O⟩|⟨F,O,U,a5⟩|⟨F,O,U,a5⟩|⟨F,O,U⟩
   ·rcases nu with D|D;linarith only[hk,e1,h.so,D,h.q.hc,h.b0,ie,av,un,F,O,lmu,hg];linarith only[h.so,hk,e1,h.q.hi,D,h.q.hc,h.b0,ie,uv,F,O,lmu,hg]
   ·rcases nu with D|D;linarith only[hk,e1,h.so,D,h.q.hc,h.b0,ie,av,un,a5,F,hg,O];linarith only[h.so,hk,e1,h.q.hi,D,h.q.hc,h.b0,ie,uv,a5,F,hg,O]
   ·rcases nu with D|D;linarith only[hk,e1,h.so,F,h.q.hc,h.b0,ie,av,un,hg,D,lmu,a5];linarith only[h.so,hk,e1,h.q.hi,F,h.q.hc,h.b0,ie,uv,hg,D,lmu,a5]
   ·rcases nu with D|D
    ·linarith only[hk,h.q.he.1,h.so,rv,D,K,h.b0,ie,av,un,cm,lmu,U]
    ·rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩
     ·linarith only[ie,h.q.hs,h.q.he.1,I,K,hk,ur,cm,F,h.q.hr,U]
     ·have vr:=hv I
      linarith only[h.so,hk,uv,K,h.b0,h.q.hi,ie,I,cm,F,rv,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[hk,e1,h.so,D,av,h.b0,ie,cm,un,y,hL,lmu,K];linarith only[h.so,hk,h.q.hi,D,ie,h.b0,cm,uv,y,rv,lmu,ur,K]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.hL
  have e0:=h.b0
  have e1:=h.so
  have e2:=h.q.he.2
  have e3:=h.q.hi
  have e4:=h.q.hv.1
  have e5:=h.q.hv.2
  have e6:=h.q.hc
  have e7:=h.q.he.1
  have e8:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a2⟩|⟨K,a2⟩|⟨K,a2⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,O,U,a5⟩|⟨F,O,U⟩|⟨F,O,U⟩|⟨F,O⟩|⟨F,O,U,a5⟩|⟨F,O,U⟩|⟨F,O,U,_⟩|⟨F,O⟩
   ·linarith only[hw,high.eq,e0,e5,e4,e1,e8,F,hg]
   ·linarith only[e4,e8,e5,F,e0,hw,e1,high.eq,hg]
   ·linarith only[av,un,ie,e1,e6,e0,e5,hg,high.eq,O,U,F]
   ·obtain D|D:=h.byR74 230;rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=h.byR74 229;linarith only[J,high.eq,e2,e4,e8,e1,e0,hg,e5,F];obtain N|N:=step53 r 460;linarith only[hg,e4,high.eq,e8,F,e1,J,N,e0,ie];rcases h.uCases with Q|⟨Q,c6,c4,c8,d0⟩;obtain B|B:=step53 k 281;obtain l|l:=step53 i 0;linarith only[l,e4,e1,B,N,e0,F];rcases h.ueM high with ⟨a4,d5⟩|a4|⟨a4,d5,d7,d8⟩|⟨a4,d5,d7,d8⟩;obtain b4|b4:=h.byT74 0;linarith only[b4,a4,Q];obtain c0|c0:=step53 k 280;linarith only[c0,N,e1,e4,e0,e5,F];linarith only[Q,l,cm,ie,K,N,e5,d9,O,c0,F];linarith only[e5,l,Q,cm,N,K,ie,high.eq,d9,O,a4,F];linarith only[e4,e2,e1,d5,e5,e0,high.eq,hg,D,F];linarith only[e2,high.eq,e1,e4,e0,d7,hg,D,F];linarith only[D,av,la,F,e6,e0,I,B,e3,high.eq,d9,O,N];linarith only[e5,e1,D,e4,F,e0,c4,hg,high.eq,e2];linarith only[high.eq,D,j,a0,e2,hg,F];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;rcases h.uCases with J|⟨J,a1,b1,b3,a9⟩;linarith only[e7,D,J,F,K,e0,I,d9,O,e1,cm];linarith only[D,e1,high.eq,b1,F,e6,e0,I,hg,um,d9,O,ie];linarith only[av,D,high.eq,e3,F,K,ie,I,d9,O,j,cm]
   ·linarith only[e0,high.eq,e1,e5,e6,ie,hg,av,un,O,a5,F]
   ·obtain D|D:=h.byR74 179;rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=h.byR74 178;linarith only[e5,e4,e1,e2,e8,high.eq,e0,hg,J,F];obtain N|N:=step53 k 332;rcases h.uCases with Q|⟨Q,c6,c4,c8,d0⟩;linarith only[e4,e1,ie,K,e0,N,cm,J,Q,d9,U,F];linarith only[high.eq,D,e4,c4,hg,e1,e0,e2,e5,F];obtain Q|Q:=step53 r 358;linarith only[hg,high.eq,Q,e8,N,F];rcases h.uCases with B|⟨B,b7,b5,c2,c3⟩;linarith only[e1,Q,K,e0,I,cm,D,B,d9,U,F];linarith only[high.eq,e2,b5,D,hg,N,F];linarith only[j,high.eq,a0,e2,hg,D,F];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;rcases h.uCases with J|⟨J,a1,b1,b3,a9⟩;linarith only[D,I,J,K,e7,e0,cm,d9,U,e1,F];linarith only[high.eq,e1,b1,e0,e6,D,um,ie,I,d9,U,hg,F];linarith only[ie,cm,K,D,e3,I,av,high.eq,d9,U,j,F]
   ·rcases h.ubv high with ⟨D,S⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6,b9⟩|⟨D,S,o,a6,b9⟩;rcases h.cash67 with I|⟨I,j⟩;linarith only[D,I];rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;obtain N|N:=h.byT74 0;obtain Q|Q:=h.byR74 171;obtain B|B:=step53 r 342;linarith only[hg,e5,ie,D,av,B,lm,e4,N];linarith only[cm,Q,high.w5,B,K,um,O,U,J,F];linarith only[cm,uv,high.w5,K,e7,Q,D,N,O,U,F];obtain Q|Q:=h.byR74 170;linarith only[e6,e5,e8,e4,high.w2,Q,lm,e2,av,O,U,F];rcases h.uCases with B|⟨B,b7,b5,c2,c3⟩;obtain l|l:=step53 k 426;linarith only[l,cm,ie,high.eq,K,Q,e2,lm,B,O,U,F];linarith only[l,e7,F,cm,K,J,Q,B,O,U,e3];obtain l|l:=h.byR74 171;obtain a4|a4:=step53 r 342;linarith only[hg,b5,Q,e4,ie,lm,a4];linarith only[J,cm,a4,l,K,high.eq,lm,um,O,U,F];linarith only[l,cm,J,high.w5,K,e3,ie,um,O,U,F];linarith only[D,a9];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=h.byR74 170;linarith only[av,e5,S,lm,e6,hg,e2,un,O,U,J,F];linarith only[e3,I,e7,high.eq,K,S,cm,D,ut,O,U,J,F];linarith only[I,high.w2,e3,high.eq,K,cm,ie,uv,O,U,j,F];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=h.byR74 170;linarith only[hg,lm,I,e2,S,e8,J];linarith only[high.eq,J,cm,K,e3,S,I,D,ut,O,U,lm,F];linarith only[e3,o,high.w2,e2,I,j];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[e4,high.eq,lm,ie,S,ay,J];obtain N|N:=step53 k 426;linarith only[e2,ya,high.eq,lm,K,N,cm,J,D,ut,O,U,ie,F];linarith only[e7,hg,S,e3,e6,high.eq,N,D,ut,O,U,I,F];linarith only[I,S,high.w2,ie,j];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[S,ay,high.eq,e4,lm,ie,J];obtain N|N:=step53 k 426;linarith only[cm,N,lm,high.eq,K,e2,ya,J,D,ut,O,U,ie,F];linarith only[N,high.eq,ie,S,F,e6,I,D,ut,O,U,e3,hg];linarith only[S,I,high.w2,ie,j]
   ·rcases se K F with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,S⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6,b9⟩|⟨D,S,o,a6,b9⟩;rcases h.cash67 with I|⟨I,j⟩;linarith only[D,I];rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;obtain N|N:=h.byT74 0;obtain Q|Q:=h.byR74 171;obtain B|B:=step53 r 342;linarith only[hg,e5,ie,D,av,B,lm,e4,N];linarith only[cm,Q,high.w5,B,K,um,d9,y7,J,F];linarith only[cm,uv,high.w5,K,e7,Q,D,N,d9,y7,F];obtain Q|Q:=h.byR74 170;linarith only[e6,e5,e8,e4,high.w2,Q,lm,av,e2,d9,y7,F];rcases h.uCases with B|⟨B,b7,b5,c2,c3⟩;obtain l|l:=step53 k 554;linarith only[l,cm,ie,high.eq,K,Q,e2,B,lm,d9,y7,F];linarith only[l,e7,eq7,cm,K,J,Q,B,d9,y7,e3];obtain l|l:=h.byR74 171;obtain a4|a4:=step53 r 342;linarith only[hg,b5,Q,e4,ie,lm,a4];linarith only[J,cm,a4,l,K,high.eq,lm,um,d9,y7,F];linarith only[l,cm,J,high.w5,K,e3,um,ie,d9,y7,F];linarith only[D,a9];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=h.byR74 170;linarith only[lm,e5,S,av,e6,hg,e2,un,d9,y7,J,F];linarith only[S,I,cm,e7,K,e3,high.eq,D,ut,d9,y7,J,F];linarith only[high.eq,high.w2,e3,I,K,cm,ie,uv,d9,y7,j,F];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=h.byR74 170;linarith only[hg,lm,I,e2,S,e8,J];linarith only[high.eq,J,cm,K,e3,S,I,D,ut,d9,y7,lm,F];linarith only[e3,o,high.w2,e2,I,j];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[e4,high.eq,lm,ie,S,ay,J];obtain N|N:=step53 k 554;linarith only[e2,ya,high.eq,lm,K,N,cm,J,D,ut,d9,y7,ie,F];linarith only[e7,hg,S,e3,e6,high.eq,N,D,ut,d9,y7,I,eq7];linarith only[I,S,high.w2,ie,j];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[e4,S,ay,high.eq,lm,ie,J];obtain N|N:=step53 k 554;linarith only[e2,cm,N,lm,K,high.eq,ya,J,D,ut,d9,y7,ie,F];linarith only[high.eq,ie,S,N,e6,eq7,I,D,ut,d9,y7,e3,hg];linarith only[I,S,high.w2,ie,j]
    ·linarith only[ge8,lm,e3,high.w5,K,high.eq,cm,high.w2,ie,d9,O,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 K with D|⟨D,S⟩|D;linarith only[av,high.eq,e5,a2,D,e0,ie,e1,un,d9,y,K];linarith only[e1,av,a2,high.eq,e5,e0,K,ie,un,S,y,D];linarith only[D,e3,lm,a2,ie,high.eq,K,high.w2,high.w5,d9,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 K with D|⟨D,S,o⟩|D;linarith only[av,a2,e5,D,high.eq,e0,ie,e1,un,d9,y,K];linarith only[K,e3,av,e7,high.eq,high.w2,e0,ie,cm,e1,S,y,e8];linarith only[D,K,e3,lm,high.eq,ie,cm,high.w2,high.w5,d9,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[av,high.eq,e7,high.w2,a2,e0,ie,e1,un,d9,y,K]
theorem uBR9:Rules53 .g 512 ⟨107527772848230400,0,-301280646565324800,66558962283745800,84081360998916600,-150640323282662400,-40968810564484600,0,2699205161424491,74777351141520384,0,21556275217216000,-44477084255235782,0,4328095883456650,0,3025407376533900⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.hc
  have e0:=h.bi
  have e2:=h.q.hv.1
  have e3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨V,W,a7,b2⟩|⟨V,W⟩|⟨V,W⟩|⟨V,W⟩|⟨V,W⟩
  ·rcases h.ucJ with ⟨D,S⟩|⟨D,S⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6⟩
   ·obtain I|I:=h.byT74 0;linarith only[h.so,d9,e0,e2,ezr,I,V,W,b2,ez,D];linarith only[V,ez,re,ezr,d9,e0,h.so,un,W,b2,I]
   ·obtain I|I:=step53 k (-1)
    ·linarith only[e3,re,d9,h.so,e2,V,ut,W,b2,I]
    ·rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩
     ·obtain N|N:=step53 r 0;linarith only[V,J,ezr,d9,e0,N,I,h.pay.pole.1,re,W,b2];obtain Q|Q:=ubS (ubj a) (by decide) 0;linarith only[S,V,Q,J,d9,e0,ay,ez,ut,W,b2,erz,N];obtain B|B:=step53 e 0;linarith only[I,B,V,d9,e0,J,N,ut,W,b2];linarith only[V,erz,B,d9,e0,ez,e2,ut,W,b2,h.oddLimit,Q]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      linarith only[V,S,ez,vr,e3,d9,e0,h.q.hi,ut,W,b2,a1]
   ·linarith only[h.so,S,ez,V,d9,e0,h.q.hi,o,h.pay.pole.1,ut,W,b2,ezr]
   ·linarith only[o,ez,V,ut,d9,e0,h.q.hi,h.q.he.1,h.so,W,b2,S]
   ·linarith only[o,ez,V,ut,d9,e0,h.q.hi,h.q.he.1,h.so,W,b2,S]
   ·linarith only[o,ez,V,d9,e0,erz,h.q.he.1,ut,W,b2,h.so,S]
   ·linarith only[o,ez,V,d9,e0,h.so,h.q.he.1,erz,ut,W,b2,S]
  ·linarith only[ez,h.q.hr,d9,e0,erz,e3,ut,h.q.hL,W,e2,V]
  ·linarith only[ez,h.q.hr,d9,e0,erz,e3,ut,h.q.hL,W,e2,V]
  ·linarith only[ez,h.q.hr,d9,e0,erz,e3,ut,h.q.hL,W,e2,V]
  ·linarith only[e2,ez,kwz,d9,e0,kz,ut,h.q.hL,W,V]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.he.2
  have e1:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨V,W⟩|⟨V,W⟩|⟨V,W,a7⟩|⟨V,W,a7⟩|⟨V,W⟩;rcases hf with D|D;linarith only[h.q.hi,D,d9,h.q.hK,h.so,h.q.hc,h.bi,h.q.hv.2,ut,e1,W,hg];linarith only[V,D,d9,h.so,h.q.ha,h.q.hc,h.bi,h.q.hv.2,h.q.hv.1,ut,e1,W,hg];rcases hf with D|D;linarith only[h.so,V,h.q.hv.2,h.q.hi,h.q.hc,h.bi,d9,D,ut,e1,W,hg];linarith only[h.so,V,d9,h.q.hv.2,h.q.hv.1,h.q.hc,h.bi,av,D,h.pay.pole.1,un,e1,W,hg];rcases id hp with D|⟨D,S⟩|D;linarith only[D,V];linarith only[h.so,ie,d9,her,gr,h.bi,cm,h.q.hi,ut,S,a7,V];linarith only[hw,ie,d9,her,gr,h.bi,cm,h.q.hi,ut,e1,a7,D];linarith only[hw,ie,d9,her,gr,h.bi,ut,cm,h.q.hi,e1,a7,V];linarith only[hw,ie,d9,her,gr,h.bi,cm,h.q.hi,ut,e1,W,V]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.he.2
  have e0:=h.bi
  have e1:=h.q.hv.2
  have e2:=h.so
  have e4:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,O⟩|⟨F,O,U,a5⟩|⟨F,O,U,a5⟩|⟨F,O,U⟩
   ·rcases nu with D|D;linarith only[hk,e1,e2,h.q.ha,D,h.q.hc,e0,d9,e4,ut,F,O,lmu,hg];linarith only[e2,hk,e1,h.q.hi,D,h.q.hc,e0,d9,ut,F,O,lmu,hg]
   ·rcases nu with D|D;linarith only[hk,e1,e2,h.q.ha,D,h.q.hc,e0,d9,e4,ut,a5,F,hg,O];linarith only[e2,hk,e1,h.q.hi,D,h.q.hc,e0,d9,ut,a5,F,hg,O]
   ·rcases nu with D|D;linarith only[hk,e1,e2,h.q.ha,F,h.q.hc,e0,d9,e4,ut,hg,D,lmu,a5];linarith only[e2,hk,e1,h.q.hi,F,h.q.hc,e0,d9,ut,hg,D,lmu,a5]
   ·rcases nu with D|D
    ·linarith only[hk,e1,e2,rv,D,K,e0,d9,av,h.pay.pole.1,un,re,cm,lmu,U]
    ·rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩
     ·rcases h.uCases with J|⟨J,a1,b1,b3,a9⟩;rcases uca nuq with N|⟨N,b6⟩;linarith only[e2,hk,d9,I,D,K,e0,e1,ut,cm,F,N,U];obtain Q|Q:=step53 k (-1);linarith only[e1,re,e4,ie,h.b0,e2,hk,Q];linarith only[re,I,d9,hk,K,e0,Q,ut,cm,F,U];linarith only[uk,hk,d9,a1,K,e0,uv,e1,cm,F,ur,J,U]
     ·have vr:=hv I
      rcases uca nuq with J|⟨J,a1⟩;linarith only[e2,hk,e1,D,K,e0,h.q.hi,d9,ut,cm,F,J,U];obtain N|N:=h.byR74 0;linarith only[vr,d9,N];linarith only[N,ie,h.q.hi,d9,K,e0,e2,ut,cm,F,hk,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[hk,e1,e2,h.q.ha,D,e4,e0,d9,cm,ut,y,hL,lmu,K];linarith only[e2,hk,e1,D,d9,e0,cm,re,ut,y,rv,lmu,K]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d9:=h.q.he.2
  have e0:=h.bi
  have e1:=h.q.hv.2
  have e2:=h.q.hL
  have e3:=h.q.hv.1
  have e4:=h.so
  have e5:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a2⟩|⟨K,a2⟩|⟨K,a2⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,O,U,a5⟩|⟨F,O,U⟩|⟨F,O,U⟩|⟨F,O⟩|⟨F,O,U,a5⟩|⟨F,O,U⟩|⟨F,O,U,_⟩|⟨F,O⟩
   ·linarith only[hw,high.eq,h.b0,e1,e3,e4,e5,F,hg]
   ·linarith only[e3,e5,e1,F,h.b0,hw,e4,high.eq,hg]
   ·linarith only[hw,e4,e3,la,d9,h.q.hc,ut,e1,hg,high.eq,O,U,F]
   ·linarith only[d9,high.eq,e4,e1,la,h.q.hc,e0,hg,e3,ut,e2,O,F]
   ·linarith only[e0,high.eq,e4,e1,la,h.q.hc,d9,hg,e3,ut,O,a5,F]
   ·rcases h.uCases with D|⟨D,S,o,a6,b9⟩;obtain I|I:=step53 r 358;obtain J|J:=h.byR74 178;linarith only[e1,e3,e4,d9,e5,high.eq,h.b0,hg,J,F];linarith only[e3,high.eq,J,hg,e5,e4,I,ie,h.b0,F];rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;rcases h.ueM high with ⟨N,b6⟩|N|⟨N,b6,c1,c5⟩|⟨N,b6,c1,c5⟩;obtain Q|Q:=h.byT74 0;linarith only[N,Q,D];linarith only[I,Q,e4,J,K,e0,d9,cm,e2,U,e1,F];linarith only[d9,high.eq,I,K,e0,J,cm,ut,e2,U,N,F];obtain Q|Q:=ubS (ubj a) (by decide) 0;linarith only[Q,ay,b6];obtain B|B:=step53 k 332;linarith only[high.eq,e1,B,b6,h.q.hc,d9,I,e3,ut,e2,U,e4,hg];linarith only[ut,high.eq,d9,B,h.q.hc,e0,J,cm,b6,e2,U,F];linarith only[e4,d9,h.b0,h.q.hc,e3,c1,hg,ut,e2,U,high.eq,F];obtain N|N:=h.byR74 179;linarith only[d9,high.eq,a1,N,b3,hg,F];linarith only[high.eq,N,e1,K,e0,h.q.hi,ie,cm,ut,e2,U,a1,F];rcases h.cash67 with I|⟨I,j⟩;linarith only[S,I];obtain J|J:=h.byR74 179;linarith only[e4,hg,J,high.eq,o,d9,e1,e3,h.b0,F];linarith only[J,e4,cm,S,K,e0,uv,d9,D,ie,e2,U,F]
   ·rcases h.ubv high with ⟨D,S⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6⟩|⟨D,S,o,a6,b9⟩|⟨D,S,o,a6,b9⟩;linarith only[av,e1,high.w2,lm,K,e0,d9,cm,high.eq,D,O,U,uv,F];linarith only[o,d9,e3,high.eq,K,e0,cm,ie,ut,O,U,high.w2,F];rcases h.vCases with I|⟨I,j,s,a0,a3,a8⟩;linarith only[cm,e5,lm,K,e0,d9,S,I,ut,O,U,high.eq,F];linarith only[h.q.hi,o,high.w2,d9,I,j];linarith only[d9,o,high.eq,lm,K,e0,S,cm,ut,O,U,ie,F];linarith only[o,cm,S,high.eq,K,e0,d9,lm,ut,O,U,ie,F]
   ·rcases se K F with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lm,e1,high.eq,K,e0,d9,cm,high.w2,ut,e2,y7,high.w5,F]
    ·linarith only[ge8,lm,ut,e1,K,e0,d9,cm,high.w2,high.w5,high.eq,e2,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 K with D|⟨D,S⟩|D;linarith only[e3,high.eq,e1,a2,e0,D,la,d9,e4,ut,e2,y,K];linarith only[e4,la,a2,high.eq,e1,e0,K,d9,e3,ut,S,y,D];rcases h.ubv high with ⟨I,j⟩|⟨I,j,s,a0⟩|⟨I,j,s,a0⟩|⟨I,j,s,a0,a3⟩|⟨I,j,s,a0,a3⟩;rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;rcases h.cash67 with N|⟨N,b6⟩;linarith only[I,N];obtain Q|Q:=h.byT74 0;linarith only[e1,a2,I,high.eq,K,e0,d9,av,uv,Q,e2,y,lm,D];linarith only[a2,e1,Q,high.eq,J,K,e0,lm,high.w2,d9,e2,y,D];linarith only[I,a9];obtain J|J:=h.byR74 340;linarith only[e3,e1,e5,lm,K,d9,J];rcases h.vCases with N|⟨N,b6,c1,c5,c7,d4⟩;linarith only[d9,N,a2,J,high.eq,e0,j,K,ut,e2,y,D];linarith only[d9,high.w2,a2,high.eq,N,e0,e1,K,ut,e2,y,b6,D];rcases h.vCases with J|⟨J,a1,b1,b3,a9,b8⟩;obtain N|N:=step53 b 0;linarith only[a2,K,e5,lm,N,d9,j,J,ut,e2,y,high.eq,D];linarith only[e0,J,d9,j,N];linarith only[s,h.q.hi,high.w2,d9,J,a1];obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[e3,high.eq,lm,ie,j,ay,J];obtain N|N:=step53 k 724;linarith only[e3,high.eq,N,lm,e1,K,ie,D];linarith only[N,K,s,high.eq,ie,lm,e0,a2,ut,e2,y,j,d9];obtain J|J:=ubS (ubj a) (by decide) 0;linarith only[j,ay,high.eq,e3,lm,ie,J];obtain N|N:=step53 k 724;linarith only[K,e1,N,high.eq,lm,e3,ie,D];linarith only[a2,high.eq,d9,lm,ie,e0,j,s,ut,e2,y,N,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 K with D|⟨D,S,o⟩|D;linarith only[e3,a2,e1,D,e0,high.eq,la,d9,e4,ut,e2,y,K];linarith only[a2,la,e1,high.eq,e3,e0,d9,K,e4,ut,S,y,D];linarith only[D,K,lm,d9,high.eq,e0,high.w5,cm,high.w2,e1,ut,e2,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[high.eq,e1,high.w2,a2,lm,la,d9,e4,e0,ut,e2,y,K]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
