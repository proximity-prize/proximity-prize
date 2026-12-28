import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uiD
section ProofsCompactGate64b71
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
theorem uCgT:MixRules62 .skip 64 ⟨65139364,63775727,-61212909,13077904,36938096,-50000000,-16088039,0,5399506,66301602,909591,60427028,-13928056,100,0,1513831,1043618⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.q.hc
  have c0:=h.bi
  have c1:=h.cz
  have c2:=h.q.hX
  have c3:=h.pay.pole.1
  have c4:=h.q.hi
  have c5:=h.q.hv.1
  have c6:=h.q.he.1
  have c7:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨J,K,a5,b2⟩|⟨J,K⟩|⟨J,K⟩|⟨J,K⟩|⟨J,K⟩;linarith only[b9,c4,c0,c1,h.pay.pos,c3,un,ue,ezr,erz,kwz,J,a5,b2];rcases h.noGPay with D|⟨D,S⟩|D;linarith only[b9,c2,c6,c5,c0,c1,h.pay.pos,c3,ut,ez,erz,az,J,K,D];linarith only[b9,c2,c6,c5,h.q.hv.2,h.q.ha,c0,c1,av,ezr,erz,J,K,D,S];rcases h.ucJ with ⟨N,j⟩|⟨N,j⟩|⟨N,j,a1,o⟩|⟨N,j,a1,o⟩|⟨N,j,a1,o⟩|⟨N,j,a1,o⟩|⟨N,j,a1,o⟩;linarith only[b9,c2,c6,c5,h.q.ha,c0,c1,av,ez,ezr,erz,J,K,N,j];linarith only[b9,c2,c4,c0,c1,h.limit,c3,un,uv,ez,ezr,J,K,D,j];linarith only[b9,c2,c6,c4,c5,c7,c0,c1,h.limit,c3,ut,erz,J,K,o];rcases h.zero66 with F|F|F|F;linarith only[N,F];linarith only[j,F];rcases h.zero67 with I|I|I|⟨I,a2⟩|I|I|I;linarith only[N,I];linarith only[j,I];linarith only[b9,c2,c6,c4,c7,c0,c1,h.limit,c3,ut,erz,hz.hw,J,K,I];linarith only[b9,c2,c6,c4,c5,c7,c0,c1,h.limit,c3,ut,erz,J,K,a2];linarith only[b9,c2,c6,c4,c5,c7,c0,c1,c3,ut,erz,J,K,o,I];linarith only[b9,c2,c6,c4,c5,c7,c0,c1,h.limit,c3,ut,erz,J,K,I];linarith only[b9,c2,c6,c4,c5,c7,c0,c1,h.limit,c3,ut,erz,J,K,I];rcases h.zero67 with I|I|I|⟨I,a2⟩|I|I|I;linarith only[N,I];linarith only[j,I];linarith only[b9,c2,c6,c4,c5,c7,c0,c1,c3,ut,erz,J,K,F,I];linarith only[b9,c2,c6,c4,c5,c7,c0,c1,c3,ut,erz,J,K,F,a2];linarith only[b9,c2,c6,c4,c5,c7,c0,c1,c3,ut,erz,J,K,o,I];linarith only[b9,c2,c6,c4,c5,c7,c0,c1,c3,ut,erz,J,K,F,I];linarith only[b9,c2,c6,c4,c5,c7,c0,c1,c3,ut,erz,J,K,F,I];linarith only[b9,c2,c5,h.q.ha,c0,c1,c3,re,ut,ue,erz,J,K,a1,o];rcases h.zero67 with F|F|F|⟨F,l⟩|F|F|F;linarith only[N,F];linarith only[j,F];linarith only[b9,c2,c6,c4,c5,c7,c0,c1,h.limit,c3,ut,erz,J,K,F];linarith only[b9,c2,c6,c4,c5,c7,c0,c1,h.limit,c3,ut,erz,J,K,l];linarith only[b9,c2,c6,c4,c5,c7,c0,c1,c3,ut,erz,J,K,o,F];linarith only[b9,c2,c6,c4,c5,c7,c0,c1,h.limit,c3,ut,erz,J,K,F];linarith only[b9,c2,c6,c4,c5,c7,c0,c1,h.limit,c3,ut,erz,J,K,F];rcases h.zero67 with F|F|F|⟨F,l⟩|F|F|F;linarith only[N,F];linarith only[j,F];linarith only[b9,c2,c6,c4,c5,c7,c0,c1,h.limit,c3,ut,erz,J,K,F];linarith only[b9,c2,c6,c4,c5,c7,c0,c1,h.limit,c3,ut,erz,J,K,l];linarith only[b9,c2,c6,c4,c5,c7,c0,c1,c3,ut,erz,J,K,o,F];linarith only[b9,c2,c6,c4,c5,c7,c0,c1,h.limit,c3,ut,erz,J,K,F];linarith only[b9,c2,c6,c4,c5,c7,c0,c1,h.limit,c3,ut,erz,J,K,F];rcases h.ucJ with ⟨D,S⟩|⟨D,S⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩;linarith only[b9,c2,c6,c5,h.q.hv.2,h.q.ha,c0,c1,av,ezr,erz,J,K,D,S];linarith only[b9,c2,c4,c0,c1,h.limit,c3,ut,uv,rb,ez,ezr,J,K,S];linarith only[b9,c2,c6,c4,c5,c7,c0,c1,h.limit,c3,ut,erz,J,K,U];linarith only[b9,c2,h.q.he.2,c4,c5,c0,c1,h.limit,c3,un,ezr,erz,J,K,U];linarith only[b9,c2,c5,h.q.ha,c0,c1,c3,re,ut,ue,erz,J,K,B,U];linarith only[b9,c2,h.q.he.2,c4,c0,c1,h.limit,c3,un,ez,ezr,erz,J,K,U];linarith only[b9,c2,h.q.he.2,c4,c0,c1,h.limit,c3,un,ez,ezr,erz,J,K,U];linarith only[b9,c2,c6,c5,c7,c0,c1,c3,ut,rb,ez,erz,J,K];linarith only[b9,c2,h.q.he.2,c4,c0,c1,h.pay.pos,c3,ut,ez,kz,kwz,J,K]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.q.hi
  have c1:=h.pay.pole.1
  have c4:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨J,K⟩|⟨J,K⟩|⟨J,K,a5⟩|⟨J,K,a5⟩|⟨J,K⟩;rcases hf with D|D;linarith only[h.q.hX,b9,h.q.hv.2,h.b0,h.so,h.cz,c4,c1,ut,uk,cm,hg,ie,K,D];linarith only[h.q.hX,h.q.he.1,b9,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,c4,c1,ut,cm,hg,J,K,D];rcases h.far1 hg more J with D|D;linarith only[b9,h.b0,h.so,h.cz,c4,c1,ut,cm,hg,ie,gr,her,J,K,D];linarith only[h.q.hX,b9,h.q.hv.2,h.b0,h.so,h.cz,c4,c1,ut,cm,ie,gr,J,K,D];linarith only[h.q.hX,b9,h.b0,h.cz,c4,c1,ut,cm,hg,ie,ef,gr,her,J,a5];linarith only[h.q.hX,b9,h.q.hv.2,h.bi,h.cz,c1,h.pay.floor,ut,av,cm,ie,gr,her,hw,J,a5];linarith only[h.q.hX,b9,h.q.hv.2,h.bi,h.cz,c1,h.pay.floor,ut,av,cm,ie,gr,her,hw,J,K]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.q.hi
  have c1:=h.pay.pos
  have c2:=h.pay.pole.1
  have c5:=h.q.hc
  have c6:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain O|O:=h.step hg
  ·specialize eqn O
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨Q,V⟩|⟨Q,V,W,a0⟩|⟨Q,V,W,a0⟩|⟨Q,V,W⟩;rcases nu with D|D;linarith only[c5,c6,b9,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,c1,c2,ut,hg,hs,hX,Q,V,D];linarith only[c5,b9,h.q.hv.2,h.b0,h.so,h.cz,c1,c2,ut,hg,ie,hs,hX,Q,V,D];rcases nu with D|D;linarith only[c5,c6,b9,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,c1,c2,av,hg,hs,Q,W,a0,D];linarith only[c5,b9,h.q.hv.2,h.b0,h.so,h.cz,c1,c2,ut,hg,ie,hs,Q,W,a0,D];rcases nu with D|D;linarith only[c5,c6,b9,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,c1,c2,av,hg,hs,Q,W,a0,D];linarith only[c5,b9,h.q.hv.2,h.b0,h.so,h.cz,c1,c2,ut,hg,ie,hs,Q,W,a0,D];linarith only[c5,c6,b9,h.q.hr,h.q.hs,h.bi,h.cz,c1,c2,ut,hs,rv,O,V,W]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[c6,b9,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,c1,c2,ut,cm,hs,hX,xmu,O,y,D];linarith only[c6,b9,h.q.hs,h.b0,h.so,h.cz,c1,c2,ut,cm,hs,rv,xmu,O,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have b9:=h.cz
  have c0:=h.q.hc
  have c1:=h.pay.pole.1
  have c2:=h.q.hi
  have c3:=h.q.hX
  have c4:=h.b0
  have c5:=h.q.he.1
  have c6:=h.q.hv.1
  have c7:=h.so
  have c8:=h.bi
  have c9:=h.pay.pos
  have d0:=h.q.ha
  have d1:=h.q.hv.2
  have d2:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with O|⟨O,s⟩|⟨O,s⟩|⟨O,s⟩
  ·have extra:=mainY O
   simp only[Main,ubq,skipSpec] at extra
   specialize one O
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨Q,V,W,a0⟩|⟨Q,V,W⟩|⟨Q,V,W⟩|⟨Q,V⟩|⟨Q,V,W,a0⟩|⟨Q,V,W⟩|⟨Q,V,W,_⟩|⟨Q,V⟩
   ·linarith only[c6,d1,d0,c4,c7,hg,hw,high.eq,Q]
   ·linarith only[c6,d1,d0,c4,c7,hg,hw,high.eq,Q]
   ·linarith only[c0,c3,c6,d0,c4,c7,b9,c9,c1,av,hg,ie,hw,high.eq,Q,W]
   ·obtain D|D:=step53 r 57;linarith only[c0,c3,c6,d0,c4,c7,b9,c9,c1,ut,hg,ie,high.eq,Q,V,D];rcases h.vCases with N|⟨N,j,a1,o,b6,b3⟩;obtain F|F:=step53 k 35;obtain I|I:=step53 e 0;linarith only[c6,c4,c7,ie,Q,D,F,I];linarith only[c0,c3,c6,c4,c7,b9,c9,un,ut,O,Q,V,D,F,I];linarith only[c0,c3,c5,c2,c8,b9,c9,c1,ut,O,Q,V,D,N,F];linarith only[c0,c3,c2,c4,c7,b9,c9,c1,hg,ie,high.eq,Q,V,N,j,b3]
   ·obtain D|D:=h.byR74 25;obtain N|N:=step53 k 37;linarith only[c6,d1,d0,c4,c7,hg,high.eq,Q,N];linarith only[c0,c6,c4,b9,c9,c1,un,av,hg,la,high.eq,Q,W,a0,D,N];rcases h.ueM high with ⟨N,j⟩|N|⟨N,j,a1,o⟩|⟨N,j,a1,o⟩;linarith only[c0,c5,c2,c4,c7,b9,c9,av,ie,high.eq,O,Q,W,a0,D,N];linarith only[c0,c5,c2,c8,b9,c9,c1,ut,ie,high.eq,O,Q,W,a0,D,N];linarith only[c0,c5,c2,c6,c4,c7,b9,c9,c1,ut,hg,high.eq,Q,W,a0,j];linarith only[c0,d2,c6,d1,c4,c7,b9,c1,h.pay.floor,ut,hg,high.eq,Q,W,a0,a1]
   ·obtain D|D:=h.byR74 22;obtain N|N:=step53 r 44;linarith only[c6,d1,d0,c4,c7,hg,high.eq,Q,N];linarith only[c0,c2,c4,b9,c9,un,ut,yn,ya,hg,la,high.eq,Q,V,W,D,N];linarith only[c0,c5,c2,c4,c7,b9,c9,c1,ut,ie,O,Q,V,W,D]
   ·clear * - Q extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se O Q with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,S⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩|⟨D,S,B,U,a6⟩|⟨D,S,B,U,a6⟩;linarith only[c0,c3,c5,c2,c8,b9,av,ie,lm,high.eq,high.w2,O,Q,y7,D,S];obtain N|N:=h.byR74 21;obtain F|F:=step53 r 42;linarith only[c6,d1,d0,hg,lm,high.eq,S,F];rcases h.vCases with I|⟨I,a2,b4,b1,b7,b8⟩;linarith only[c0,c3,c8,b9,c1,ut,av,high.eq,O,Q,y7,B,U,N,F,I];linarith only[d2,d1,hg,high.eq,high.w2,N,I,a2];rcases h.vCases with F|⟨F,l,a7,a3,a8,b5⟩;rcases h.ueM high with ⟨I,a2⟩|I|⟨I,a2,b4,b1⟩|⟨I,a2,b4,b1⟩;linarith only[D,I];linarith only[c0,c3,c5,c2,c8,b9,c1,ut,high.eq,O,Q,y7,U,N,F,I];linarith only[c0,c3,c2,c8,b9,c1,ut,high.eq,O,Q,y7,S,N,F,a2,b1];linarith only[c0,c3,c2,c8,b9,c1,ut,high.eq,O,Q,y7,S,N,F,b4,b1];linarith only[c0,c3,c2,c8,b9,c1,ie,high.eq,O,Q,y7,U,N,F,l,b5];rcases h.vCases with N|⟨N,j,a1,o,b6,b3⟩;obtain F|F:=step53 k 69;linarith only[d2,lm,high.eq,O,Q,S,N,F];linarith only[c0,c3,d2,c2,d0,c8,b9,c1,ut,high.eq,O,eq7,y7,U,N,F];linarith only[d2,c2,high.w2,B,N,j];linarith only[c0,c3,c5,c2,c8,b9,c1,ut,ie,lm,high.eq,O,Q,y7,S,U];linarith only[c0,c3,c5,c2,c8,b9,c1,ut,ie,lm,high.eq,O,Q,y7,S,U]
    ·rcases h.ubv high with ⟨D,S⟩|⟨D,S,B,U⟩|⟨D,S,B,U⟩|⟨D,S,B,U,a6⟩|⟨D,S,B,U,a6⟩;linarith only[c0,c3,c5,c2,c8,b9,av,ie,lm,high.eq,high.w2,O,V,ge8,D,S];linarith only[c0,c3,c5,c2,c6,c8,b9,c1,ut,high.eq,high.w2,O,V,ge8,S,U];linarith only[c0,c3,c2,c8,b9,c1,ut,uv,ie,high.eq,high.w2,high.w5,O,V,ge8,U];linarith only[c0,c3,c5,c2,c8,b9,c1,ut,ie,lm,high.eq,O,V,ge8,S,U];linarith only[c0,c3,c5,c2,c8,b9,c1,ut,ie,lm,high.eq,O,V,ge8,S,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[c3,c5,c2,c6,d0,c4,c7,b9,c9,c1,av,lm,high.w2,O,s,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 O with D|⟨D,S,B⟩|D;linarith only[c3,c5,c2,c6,d0,c4,c7,b9,c9,c1,ut,high.eq,O,s,y,D];linarith only[c5,c2,c4,c7,b9,c9,c1,un,av,ie,lm,O,s,y,D,B];linarith only[c3,c5,c6,c8,b9,c1,h.pay.floor,ut,ie,lm,high.eq,high.w2,O,s,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[c3,c5,c2,c6,d0,c4,c7,b9,c9,c1,ut,cm,lm,high.w2,s,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsCompactGate64b71
