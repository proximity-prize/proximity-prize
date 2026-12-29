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
theorem uBRz:MixRules62 .psi 128 ⟨96128,0,-261760,59208,71672,-130880,-36920,0,3632,261760,0,0,-37822,0,3547,0,2626⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c7:=h.q.hc
  have c8:=h.bi
  have d0:=h.q.hv.1
  have d1:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨K,O,a6,l⟩|⟨K,O⟩|⟨K,O⟩|⟨K,O⟩|⟨K,O⟩
  ·rcases h.ucJ with ⟨D,V⟩|⟨D,V⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2⟩
   ·obtain F|F:=h.byT74 0
    ·linarith only[h.so,c7,c8,d0,ezr,F,K,O,l,ez,D]
    ·obtain I|I:=step53 k (-1)
     ·linarith only[d1,re,uk,c7,h.so,d0,K,I,O,l]
     ·rcases h.vCases with Q|⟨Q,b4,b5,b6,b7,c4⟩
      ·obtain S|S:=step53 r 0;linarith only[K,Q,I,ezr,c7,c8,S,re,O,l];rcases h.uCases with B|⟨B,b8,a7,b9,a9⟩;obtain s|s:=step53 e 0;linarith only[K,s,Q,c7,c8,I,B,S,O,l];linarith only[s,K,erz,ez,c7,c8,d0,ue,O,l];linarith only[K,ezr,ez,c7,c8,d0,h.so,B,O,l]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
       linarith only[b7,D]
   ·obtain F|F:=step53 k (-1)
    ·linarith only[d1,re,c7,h.so,d0,K,uk,O,l,F]
    ·rcases h.vCases with I|⟨I,j,a4,a8,b1,c0⟩
     ·obtain Q|Q:=step53 r 0;linarith only[K,I,ezr,c7,c8,Q,F,re,O,l];obtain S|S:=ubS (ubj a) (by decide) 0;linarith only[V,K,S,I,c7,c8,ay,ez,D,ut,O,l,erz,Q];obtain B|B:=step53 e 0;linarith only[F,B,K,c7,c8,I,Q,D,ut,O,l];linarith only[K,erz,B,c7,c8,ez,d0,ue,O,l]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      linarith only[K,V,ez,vr,d1,c7,c8,h.q.hi,uv,O,l,j]
   ·linarith only[h.so,V,ez,K,c7,c8,D,o,ut,O,l,erz,ezr]
   ·linarith only[o,ez,K,ut,c7,c8,erz,D,h.so,O,l,ezr,V]
   ·linarith only[o,ez,K,ut,c7,c8,erz,D,h.so,O,l,ezr,V]
   ·linarith only[o,ez,K,c7,c8,erz,h.q.he.1,D,ut,O,l,h.so,V]
   ·linarith only[o,ez,K,c7,c8,h.so,h.q.he.1,erz,D,ut,O,l,V]
  ·linarith only[ez,d0,c7,c8,erz,d1,h.q.hr,ezr,h.q.hL,O,K]
  ·linarith only[ez,d0,c7,c8,erz,d1,h.q.hr,ezr,h.q.hL,O,K]
  ·linarith only[ez,h.q.hr,c7,c8,erz,d1,ezr,h.q.hL,O,d0,K]
  ·linarith only[ez,kwz,c7,c8,kz,uk,h.q.hL,O,uv,K]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c7:=h.bi
  have c8:=h.so
  have c9:=h.q.hL
  have d0:=h.q.hv.1
  have d1:=h.q.he.2
  have d2:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨K,O⟩|⟨K,O⟩|⟨K,O,a6⟩|⟨K,O,a6⟩|⟨K,O⟩;rcases hf with D|D;linarith only[uk,D,ie,h.q.hi,c8,h.q.hc,c7,h.q.hv.2,c9,O,h.q.hK,hg];linarith only[K,D,ie,c8,h.q.ha,h.q.hc,c7,d2,d0,av,c9,O,hg];rcases hf with D|D;linarith only[c8,K,h.q.hc,c7,ie,D,uv,c9,O,d0,hg];obtain F|F:=h.byR74 70;obtain I|I:=step53 r 140;linarith only[d0,K,c8,h.q.ha,h.q.hv.2,h.b0,D,I,hg];rcases h.vCases with Q|⟨Q,b4,b5,b6,b7,c4⟩;rcases h.bucket hg with S|⟨S,c2⟩|⟨S,c2⟩|⟨S,c2⟩;rcases h.uCases with B|⟨B,b8,a7,b9,a9⟩;linarith only[cm,K,I,h.q.hv.2,Q,S,c7,c8,B,c9,O,F];linarith only[hg,K,h.q.hv.2,a7,c8,h.b0,d0,D,d1,F];linarith only[gr,F,d1,S];linarith only[gr,d1,F,S];linarith only[gr,d1,F,S];linarith only[hg,K,d1,F,b6,b4,D];rcases h.bucket hg with I|⟨I,j⟩|⟨I,j⟩|⟨I,j⟩;rcases h.uCases with Q|⟨Q,b4,b5,b6,b7⟩;linarith only[cm,K,c8,ie,F,I,c7,h.q.hi,d2,c9,O,Q];linarith only[hg,K,ie,b5,c8,h.q.hc,c7,d2,D,uv,c9,O,d0];linarith only[d0,K,j,h.q.ha,D,ie,c7,c8,d2,av,c9,O,I];linarith only[j,d2,c8,h.q.ha,D,K,c7,ie,d0,av,c9,O,I];linarith only[K,d2,c8,h.q.ha,j,D,c7,ie,d0,av,c9,O,I];rcases id hp with D|⟨D,V⟩|D;linarith only[D,K];linarith only[c8,ie,her,gr,c7,d2,h.q.hi,h.q.hc,V,a6,um,K];linarith only[hw,ie,d1,her,gr,c7,cm,h.q.hi,uv,c9,a6,D];linarith only[hw,ie,d1,her,gr,c7,cm,uv,h.q.hi,c9,a6,K];linarith only[hw,ie,d1,her,gr,c7,uv,cm,h.q.hi,c9,O,K]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c7:=h.so
  have c8:=h.bi
  have c9:=h.q.hv.1
  have d0:=h.q.he.1
  have d1:=h.q.hc
  have d2:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain N|N:=h.step hg
  ·specialize eqn2 N
   simp only[ubq,psiSpec] at eqn2
   specialize eqn N
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,U⟩|⟨J,U,W,a0⟩|⟨J,U,W,a0⟩|⟨J,U,W⟩;obtain D|D:=nu2;rcases nu with F|F;linarith only[hk,d0,c7,d2,D,d1,c8,ie,c9,av,J,U,lmu2,F,hg];linarith only[hk,c9,F,d1,c8,ie,uv,J,U,lmu,c7,hg];rcases uca nuq2 with F|⟨F,a1⟩;rcases nu with I|I;linarith only[c7,hk,D,d2,I,d1,c8,c9,ie,d0,U,J,lmu2,av,hg];linarith only[c7,hk,D,d1,c8,ie,uv,J,U,lmu2,I,c9,hg];rcases nu with I|I;linarith only[F,d0,c7,d2,I,d1,c8,c9,av,ie,U,J,hk,hg];linarith only[c7,F,hk,d1,c8,uv,ie,U,J,I,c9,hg];obtain D|D:=nu2;rcases nu with F|F;linarith only[hk,d0,c7,d2,d1,c8,ie,c9,av,a0,J,hg,F,U];linarith only[c7,hk,um,F,d1,c8,ie,uv,a0,J,hg,U];rcases uca nuq2 with F|⟨F,a1⟩;linarith only[c7,hk,D,N,c8,ie,uv,a0,lmu2,cm,c9,F];rcases nu with I|I;linarith only[d0,F,d2,I,d1,c8,c9,av,a0,ie,hg,J,hk,c7];linarith only[c7,hk,d1,c8,ie,uv,a0,J,hg,F,I,c9];obtain D|D:=nu2;linarith only[hk,d0,c7,d2,h.q.hr,N,c8,ie,h.q.hi,av,cm,D,lmu2,a0];rcases uca nuq2 with F|⟨F,a1⟩;linarith only[c7,hk,F,N,c8,ie,uv,cm,D,lmu2,c9,a0];linarith only[h.q.hr,re,ur,ie,N,c8,c7,h.q.hi,hk,cm,F,a0];linarith only[c8,h.q.hr,re,ur,ie,N,h.q.hi,c7,hk,cm,J,W]
  ·have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain D|D:=nu2;rcases nu with F|F;linarith only[hk,d0,c7,d2,D,c9,c8,ie,cm,av,hL,y,lmu2,F,N];linarith only[cm,hk,F,d2,D,c7,c8,h.q.hi,ie,d0,y,h.q.hr,lmu2,av,N];rcases nu with F|F;linarith only[cm,hk,D,d2,F,c7,c8,c9,ie,d0,lmu,y,lmu2,av,N];linarith only[c7,hk,ue,D,ie,c8,d0,cm,h.q.hr,y,lmu2,F,h.q.hi,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c7:=h.bi
  have c8:=h.q.hv.1
  have c9:=h.so
  have d0:=h.q.hL
  have d1:=h.q.he.1
  have d2:=h.q.hi
  have d3:=h.q.hv.2
  have d4:=h.q.hc
  have d5:=h.q.ha
  have d6:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with N|⟨N,a3⟩|⟨N,a3⟩|⟨N,a3⟩
  ·have extra:=mainY N
   simp only[Main,ubq,psiSpec] at extra
   specialize one N
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,U,W,a0⟩|⟨J,U,W⟩|⟨J,U,W⟩|⟨J,U⟩|⟨J,U,W,a0⟩|⟨J,U,W⟩|⟨J,U,W,_⟩|⟨J,U⟩
   ·linarith only[hw,high.eq,h.b0,d3,c8,c9,d5,J,hg]
   ·linarith only[c8,d5,d3,J,h.b0,hw,c9,high.eq,hg]
   ·linarith only[hw,av,un,la,c9,d4,ie,c8,hg,high.eq,U,W,J]
   ·obtain D|D:=h.byR74 57;obtain F|F:=step53 k 69;linarith only[F,high.eq,d3,c8,d5,c9,h.b0,hg,J];linarith only[high.eq,la,av,c8,d4,d3,F,hg,D,un,d0,U,J];rcases h.uCases with F|⟨F,a1,a5,b2,b3⟩;rcases h.ueM high with ⟨I,j⟩|I|⟨I,j,a4,a8⟩|⟨I,j,a4,a8⟩;obtain Q|Q:=h.byT74 0;linarith only[I,F,Q];obtain S|S:=step53 k 70;linarith only[F,S,D,N,cm,c9,c8,h.b0,d0,U,ie,J];rcases h.vCases with B|⟨B,b8,a7,b9,a9,c6⟩;linarith only[D,B,c7,N,cm,S,F,d0,U,d1,J];linarith only[a9,I];linarith only[D,high.eq,d2,I,N,c7,J,ie,d1,d0,U,F,cm];obtain Q|Q:=ubS (ubj a) (by decide) 0;linarith only[ay,j,Q];obtain S|S:=step53 r 116;linarith only[c9,J,j,c8,ie,h.b0,high.eq,hg,D,S];linarith only[S,ie,F,c9,J,N,c7,high.eq,cm,d0,U,d2,j];linarith only[d3,high.eq,c9,d6,hw,h.b0,a4,hg,c8,J];linarith only[hg,c9,high.eq,a5,uv,d4,c7,J,d1,ie,c8,d0,U]
   ·linarith only[c7,high.eq,c9,d1,c8,d4,ie,hg,av,un,U,a0,J]
   ·obtain D|D:=step53 r 89;linarith only[c8,c9,D,d5,high.eq,d4,d6,hg,ie,av,d0,W,J];rcases h.uCases with F|⟨F,a1,a5,b2,b3⟩;rcases h.vCases with I|⟨I,j,a4,a8,b1,c0⟩;obtain Q|Q:=step53 k 83;obtain S|S:=step53 e 0;linarith only[S,h.b0,ie,D,c8,Q,c9,J];linarith only[S,I,N,c7,cm,D,c9,F,d0,W,d3,J];linarith only[d1,D,F,N,c7,I,cm,Q,d0,W,J];linarith only[ie,high.eq,d2,c9,j,d4,I,c7,hg,F,d0,W,J];obtain I|I:=step53 r 91;linarith only[high.eq,c9,a5,c8,d4,I,ie,hg,c7,um,d0,W,J];linarith only[I,c9,uv,N,cm,ie,d1,c7,F,d0,W,J]
   ·rcases h.ubv high with ⟨D,V⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2,c5⟩|⟨D,V,o,a2,c5⟩;rcases h.cash67 with F|⟨F,a1⟩;linarith only[D,F];rcases h.vCases with I|⟨I,j,a4,a8,b1,c0⟩;obtain Q|Q:=h.byT74 0;obtain S|S:=h.byR74 43;obtain B|B:=step53 r 86;linarith only[hg,d3,ie,D,av,B,lm,c8,Q];linarith only[d3,cm,S,high.w5,B,N,c7,um,U,W,I,J];linarith only[cm,uv,high.w5,N,c7,ie,D,S,d2,Q,U,W,J];obtain S|S:=h.byR74 42;linarith only[d4,d3,d5,hg,high.w2,lm,c7,c8,S,av,U,W,J];rcases h.uCases with B|⟨B,b8,a7,b9,a9⟩;obtain s|s:=step53 k 106;linarith only[s,cm,high.eq,ie,S,N,c7,lm,d6,B,U,W,J];linarith only[S,d1,J,cm,N,c7,I,s,B,U,W];obtain s|s:=h.byR74 43;obtain c1|c1:=step53 r 86;linarith only[hg,a7,S,c8,ie,lm,c1];linarith only[I,cm,d3,c1,s,N,c7,high.eq,lm,um,U,W,J];linarith only[s,cm,high.w5,d2,N,c7,ie,I,um,U,W,J];linarith only[b1,D];obtain F|F:=h.byR74 42;linarith only[av,d3,V,lm,d4,c7,hg,d6,un,U,W,F,J];rcases h.vCases with I|⟨I,j,a4,a8,b1,c0⟩;linarith only[high.eq,I,d1,N,c7,V,cm,D,ut,U,W,F,J];linarith only[high.eq,high.w2,I,d2,N,c7,ie,cm,uv,U,W,j,J];rcases h.vCases with F|⟨F,a1,a5,b2,b3,c3⟩;linarith only[cm,d5,lm,N,c7,d6,V,F,D,ut,U,W,high.eq,J];linarith only[d2,o,high.w2,d6,F,a1];rcases h.vCases with F|⟨F,a1,a5,b2,b3,c3⟩;obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[c8,high.eq,lm,V,I,ay,ie];obtain Q|Q:=step53 k 106;linarith only[d6,cm,ya,lm,Q,N,c7,I,high.eq,D,ut,U,W,ie,J];linarith only[d1,hg,V,F,d4,c7,high.eq,Q,D,ut,U,W,J];linarith only[F,high.w2,V,ie,a1];rcases h.vCases with F|⟨F,a1,a5,b2,b3,c3⟩;obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[c8,V,ay,high.eq,lm,ie,I];obtain Q|Q:=step53 k 106;linarith only[d6,Q,lm,high.eq,N,c7,cm,ya,I,D,ut,U,W,ie,J];linarith only[Q,high.eq,ie,V,J,d4,c7,F,D,ut,U,W,d2,hg];linarith only[V,F,high.w2,ie,a1]
   ·rcases se N J with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[d2,lm,ie,high.eq,N,c7,cm,high.w2,av,d0,y7,uv,J]
    ·linarith only[ge8,ie,lm,d2,high.eq,N,c7,cm,high.w2,av,d0,U,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 N with D|⟨D,V⟩|D;linarith only[c8,high.eq,d1,a3,d5,D,c7,ie,c9,av,d0,y,N];linarith only[c9,c8,av,a3,high.eq,d1,c7,N,ie,un,V,y,D];linarith only[D,d2,lm,a3,high.eq,ie,c7,N,high.w2,av,d0,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 N with D|⟨D,V,o⟩|D;linarith only[c8,a3,d1,D,d5,high.eq,c7,ie,c9,av,d0,y,N];linarith only[a3,c8,av,d1,high.eq,high.w2,c7,ie,d5,c9,V,y,N];linarith only[D,N,d2,lm,ie,high.eq,c7,cm,high.w2,av,d0,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[d2,high.eq,d1,d5,a3,lm,c7,ie,c9,av,d0,y,N]
theorem uBR0:MixRules62 .skip 128 ⟨192256,0,-520704,116764,143588,-260352,-75492,0,8688,520704,0,0,-73362,0,6321,0,5342⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c7:=h.q.hc
  have c8:=h.bi
  have d0:=h.q.hv.1
  have d1:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨K,O,a6,l⟩|⟨K,O⟩|⟨K,O⟩|⟨K,O⟩|⟨K,O⟩
  ·rcases h.ucJ with ⟨D,V⟩|⟨D,V⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2⟩
   ·obtain F|F:=h.byT74 0
    ·linarith only[h.so,c7,c8,d0,ezr,F,K,O,l,ez,D]
    ·obtain I|I:=step53 k (-1)
     ·linarith only[d1,re,uk,c7,h.so,d0,K,I,O,l]
     ·rcases h.vCases with Q|⟨Q,b4,b5,b6,b7,c4⟩
      ·obtain S|S:=step53 r 0;linarith only[K,Q,I,ezr,c7,c8,S,re,O,l];rcases h.uCases with B|⟨B,b8,a7,b9,a9⟩;obtain s|s:=step53 e 0;linarith only[K,s,Q,c7,c8,I,B,S,O,l];linarith only[s,K,erz,ez,c7,c8,d0,ue,O,l];linarith only[K,ezr,ez,c7,c8,d0,h.so,B,O,l]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
       linarith only[b7,D]
   ·obtain F|F:=step53 k (-1)
    ·linarith only[d1,re,c7,h.so,d0,K,uk,O,l,F]
    ·rcases h.vCases with I|⟨I,j,a4,a8,b1,c0⟩
     ·obtain Q|Q:=step53 r 0;linarith only[K,I,ezr,c7,c8,Q,F,re,O,l];obtain S|S:=ubS (ubj a) (by decide) 0;linarith only[V,K,S,I,c7,c8,ay,ez,D,ut,O,l,erz,Q];obtain B|B:=step53 e 0;linarith only[F,B,K,c7,c8,I,Q,D,ut,O,l];linarith only[K,erz,B,c7,c8,ez,d0,ue,O,l]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
      linarith only[K,V,ez,vr,d1,c7,c8,h.q.hi,uv,O,l,j]
   ·linarith only[h.so,V,ez,K,c7,c8,D,o,ut,O,l,erz,ezr]
   ·linarith only[o,ez,K,ut,c7,c8,erz,D,h.so,O,l,ezr,V]
   ·linarith only[o,ez,K,ut,c7,c8,erz,D,h.so,O,l,ezr,V]
   ·linarith only[o,ez,K,c7,c8,erz,h.q.he.1,D,ut,O,l,h.so,V]
   ·linarith only[o,ez,K,c7,c8,h.so,h.q.he.1,erz,D,ut,O,l,V]
  ·linarith only[ez,d0,c7,c8,erz,d1,h.q.hr,ezr,h.q.hL,O,K]
  ·linarith only[ez,d0,c7,c8,erz,d1,h.q.hr,ezr,h.q.hL,O,K]
  ·linarith only[ez,h.q.hr,c7,c8,erz,d1,ezr,h.q.hL,O,d0,K]
  ·linarith only[ez,kwz,c7,c8,kz,uk,h.q.hL,O,uv,K]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c7:=h.bi
  have c8:=h.so
  have c9:=h.q.hL
  have d0:=h.q.hv.1
  have d1:=h.q.he.2
  have d2:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨K,O⟩|⟨K,O⟩|⟨K,O,a6⟩|⟨K,O,a6⟩|⟨K,O⟩;rcases hf with D|D;linarith only[uk,D,ie,h.q.hi,c8,h.q.hc,c7,h.q.hv.2,c9,O,h.q.hK,hg];linarith only[K,D,ie,c8,h.q.ha,h.q.hc,c7,d2,d0,av,c9,O,hg];rcases hf with D|D;linarith only[c8,K,h.q.hc,c7,ie,D,uv,c9,O,d0,hg];obtain F|F:=h.byR74 70;obtain I|I:=step53 r 140;linarith only[d0,K,c8,h.q.ha,h.q.hv.2,h.b0,D,I,hg];rcases h.vCases with Q|⟨Q,b4,b5,b6,b7,c4⟩;rcases h.bucket hg with S|⟨S,c2⟩|⟨S,c2⟩|⟨S,c2⟩;rcases h.uCases with B|⟨B,b8,a7,b9,a9⟩;linarith only[cm,K,I,h.q.hv.2,Q,S,c7,c8,B,c9,O,F];linarith only[hg,K,h.q.hv.2,a7,c8,h.b0,d0,D,d1,F];linarith only[gr,F,d1,S];linarith only[gr,d1,F,S];linarith only[gr,d1,F,S];linarith only[hg,K,d1,F,b6,b4,D];rcases h.bucket hg with I|⟨I,j⟩|⟨I,j⟩|⟨I,j⟩;rcases h.uCases with Q|⟨Q,b4,b5,b6,b7⟩;linarith only[cm,K,c8,ie,F,I,c7,h.q.hi,d2,c9,O,Q];linarith only[hg,K,ie,b5,c8,h.q.hc,c7,d2,D,uv,c9,O,d0];linarith only[d0,K,j,h.q.ha,D,ie,c7,c8,d2,av,c9,O,I];linarith only[j,d2,c8,h.q.ha,D,K,c7,ie,d0,av,c9,O,I];linarith only[K,d2,c8,h.q.ha,j,D,c7,ie,d0,av,c9,O,I];rcases id hp with D|⟨D,V⟩|D;linarith only[D,K];linarith only[c8,ie,her,gr,c7,d2,h.q.hi,h.q.hc,V,a6,um,K];linarith only[hw,ie,d1,her,gr,c7,cm,h.q.hi,uv,c9,a6,D];linarith only[hw,ie,d1,her,gr,c7,cm,uv,h.q.hi,c9,a6,K];linarith only[hw,ie,d1,her,gr,c7,uv,cm,h.q.hi,c9,O,K]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c9:=h.q.hv.1
  have d1:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain N|N:=h.step hg
  ·specialize eqn N
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,U⟩|⟨J,U,W,a0⟩|⟨J,U,W,a0⟩|⟨J,U,W⟩;rcases nu with D|D;linarith only[hk,d1,h.so,h.q.ha,D,h.q.hc,h.bi,ie,c9,av,J,U,lmu,hg];linarith only[h.so,hk,D,h.q.hc,h.bi,ie,uv,J,U,lmu,c9,hg];rcases nu with D|D;linarith only[hk,d1,h.so,h.q.ha,D,h.q.hc,h.bi,ie,c9,av,a0,J,hg,U];linarith only[h.so,hk,D,h.q.hc,h.bi,ie,uv,a0,J,hg,c9,U];rcases nu with D|D;linarith only[hk,d1,h.so,h.q.ha,J,h.q.hc,h.bi,ie,c9,av,hg,D,lmu,a0];linarith only[h.so,hk,J,h.q.hc,h.bi,ie,uv,hg,D,lmu,c9,a0];linarith only[h.bi,h.q.hr,re,ur,ie,N,h.q.hi,h.so,hk,cm,J,W]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[hk,d1,h.so,h.q.ha,D,c9,h.bi,ie,cm,av,y,hL,lmu,N];linarith only[h.so,hk,ue,D,ie,h.bi,d1,cm,y,h.q.hr,lmu,h.q.hi,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have c7:=h.q.hL
  have c8:=h.bi
  have c9:=h.q.hv.1
  have d0:=h.so
  have d1:=h.q.he.1
  have d2:=h.q.hi
  have d3:=h.q.hv.2
  have d4:=h.q.hc
  have d5:=h.q.ha
  have d6:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with N|⟨N,a3⟩|⟨N,a3⟩|⟨N,a3⟩
  ·have extra:=mainY N
   simp only[Main,ubq,skipSpec] at extra
   specialize one N
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,U,W,a0⟩|⟨J,U,W⟩|⟨J,U,W⟩|⟨J,U⟩|⟨J,U,W,a0⟩|⟨J,U,W⟩|⟨J,U,W,_⟩|⟨J,U⟩
   ·linarith only[hw,high.eq,h.b0,d3,c9,d0,d5,J,hg]
   ·linarith only[c9,d5,d3,J,h.b0,hw,d0,high.eq,hg]
   ·linarith only[hw,av,un,la,d0,d4,ie,c9,hg,high.eq,U,W,J]
   ·obtain D|D:=h.byR74 57;obtain F|F:=step53 k 69;linarith only[F,high.eq,d3,c9,d5,d0,h.b0,hg,J];linarith only[high.eq,la,av,c9,d4,d3,F,hg,D,un,c7,U,J];rcases h.uCases with F|⟨F,a1,a5,b2,b3⟩;rcases h.ueM high with ⟨I,j⟩|I|⟨I,j,a4,a8⟩|⟨I,j,a4,a8⟩;obtain Q|Q:=h.byT74 0;linarith only[I,F,Q];obtain S|S:=step53 k 70;linarith only[F,S,D,N,cm,d0,c9,h.b0,c7,U,ie,J];rcases h.vCases with B|⟨B,b8,a7,b9,a9,c6⟩;linarith only[D,B,c8,N,cm,S,F,c7,U,d1,J];linarith only[a9,I];linarith only[D,high.eq,d2,I,N,c8,J,ie,d1,c7,U,F,cm];obtain Q|Q:=ubS (ubj a) (by decide) 0;linarith only[ay,j,Q];obtain S|S:=step53 r 116;linarith only[d0,J,j,c9,ie,h.b0,high.eq,hg,D,S];linarith only[S,ie,F,d0,J,N,c8,high.eq,cm,c7,U,d2,j];linarith only[d3,high.eq,d0,d6,hw,h.b0,a4,hg,c9,J];linarith only[hg,d0,high.eq,a5,uv,d4,c8,J,d1,ie,c9,c7,U]
   ·linarith only[c8,high.eq,d0,d1,c9,d4,ie,hg,av,un,U,a0,J]
   ·obtain D|D:=step53 r 89;linarith only[c9,d0,D,d5,high.eq,d4,d6,hg,ie,av,c7,W,J];rcases h.uCases with F|⟨F,a1,a5,b2,b3⟩;rcases h.vCases with I|⟨I,j,a4,a8,b1,c0⟩;obtain Q|Q:=step53 k 83;obtain S|S:=step53 e 0;linarith only[S,h.b0,ie,D,c9,Q,d0,J];linarith only[S,I,N,c8,cm,D,d0,F,c7,W,d3,J];linarith only[d1,D,F,N,c8,I,cm,Q,c7,W,J];linarith only[ie,high.eq,d2,d0,j,d4,I,c8,hg,F,c7,W,J];obtain I|I:=step53 r 91;linarith only[high.eq,d0,a5,c9,d4,I,ie,hg,c8,um,c7,W,J];linarith only[I,d0,uv,N,cm,ie,d1,c8,F,c7,W,J]
   ·clear * - J extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se N J with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,V⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2⟩|⟨D,V,o,a2,c5⟩|⟨D,V,o,a2,c5⟩;rcases h.cash67 with F|⟨F,a1⟩;linarith only[D,F];rcases h.vCases with I|⟨I,j,a4,a8,b1,c0⟩;obtain Q|Q:=h.byT74 0;obtain S|S:=h.byR74 43;obtain B|B:=step53 r 86;linarith only[hg,d3,ie,D,av,B,lm,c9,Q];linarith only[d3,cm,S,high.w5,B,N,c8,um,c7,y7,I,J];linarith only[cm,uv,high.w5,N,c8,ie,D,S,d2,Q,c7,y7,J];obtain S|S:=h.byR74 42;linarith only[d4,d3,d5,hg,high.w2,S,c8,lm,c9,av,c7,y7,J];rcases h.uCases with B|⟨B,b8,a7,b9,a9⟩;obtain s|s:=step53 k 138;linarith only[s,cm,high.eq,ie,S,N,c8,lm,d6,B,c7,y7,J];linarith only[s,d1,eq7,cm,N,c8,I,S,B,c7,y7];obtain s|s:=h.byR74 43;obtain c1|c1:=step53 r 86;linarith only[hg,a7,S,c9,ie,lm,c1];linarith only[I,cm,d3,c1,s,N,c8,high.eq,lm,um,c7,y7,J];linarith only[s,cm,high.w5,d2,N,c8,ie,I,um,c7,y7,J];linarith only[b1,D];obtain F|F:=h.byR74 42;linarith only[lm,d3,V,av,d4,c8,hg,d6,un,c7,y7,F,J];rcases h.vCases with I|⟨I,j,a4,a8,b1,c0⟩;linarith only[V,I,cm,d1,N,c8,high.eq,D,ut,c7,y7,F,J];linarith only[ie,high.w2,cm,I,N,c8,d2,high.eq,uv,c7,y7,j,J];rcases h.vCases with F|⟨F,a1,a5,b2,b3,c3⟩;linarith only[cm,d5,lm,N,c8,d6,V,F,D,ut,c7,y7,high.eq,J];linarith only[d2,o,high.w2,d6,F,a1];rcases h.vCases with F|⟨F,a1,a5,b2,b3,c3⟩;obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[c9,high.eq,lm,ie,V,ay,I];obtain Q|Q:=step53 k 138;linarith only[d6,ya,high.eq,lm,N,c8,Q,cm,I,D,ut,c7,y7,ie,J];linarith only[d1,hg,V,d4,c8,high.eq,Q,D,ut,c7,y7,F,eq7];linarith only[F,V,high.w2,ie,a1];rcases h.vCases with F|⟨F,a1,a5,b2,b3,c3⟩;obtain I|I:=ubS (ubj a) (by decide) 0;linarith only[c9,V,ay,high.eq,lm,ie,I];obtain Q|Q:=step53 k 138;linarith only[d6,cm,Q,lm,N,c8,high.eq,ya,I,D,ut,c7,y7,ie,J];linarith only[high.eq,ie,V,Q,d4,c8,eq7,F,D,ut,c7,y7,d2,hg];linarith only[F,V,high.w2,ie,a1]
    ·linarith only[ge8,ie,lm,d2,high.eq,N,c8,cm,high.w2,av,c7,U,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 N with D|⟨D,V⟩|D;linarith only[c9,high.eq,d1,a3,d5,D,c8,ie,d0,av,c7,y,N];linarith only[d0,c9,av,a3,high.eq,d1,c8,N,ie,un,V,y,D];linarith only[D,d2,lm,a3,high.eq,ie,c8,N,high.w2,av,c7,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 N with D|⟨D,V,o⟩|D;linarith only[c9,a3,d1,D,d5,high.eq,c8,ie,d0,av,c7,y,N];linarith only[a3,c9,av,d1,high.eq,high.w2,c8,ie,d5,d0,V,y,N];linarith only[D,N,d2,lm,ie,high.eq,c8,cm,high.w2,av,c7,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[av,high.eq,d1,d2,a3,lm,c8,ie,d0,un,c7,y,cm]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
