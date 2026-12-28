import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TLongNarrow68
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
theorem uDyk:MixRules62 .aux 32 ⟨2495732048,2495732048,-6722017600,1800908220,1560100580,-3361008800,-694823828,0,157869042,2947171680,0,0,-1228346944,134703474,105031525,68781715,29457446⟩ 22450579:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.hc
  have e9:=h.q.hL
  have f0:=h.cz
  have g1:=h.q.he.2
  have g2:=h.q.hX
  have g3:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨V,a1,a6,b9⟩|⟨V,a1⟩|⟨V,a1⟩|⟨V,a1⟩|⟨V,a1⟩
  ·rcases (ujz.zero0 mix V (by decide)) with ⟨I,O,Q,l⟩|⟨I,O,Q,l,c9⟩;linarith only[V,erz,ezr,e8,un,f0,a1,a6,b9,l];linarith only[V,erz,ezr,e8,un,a1,a6,b9,c9,l]
  ·rcases (ujz.zero1 mix V (by decide)) with ⟨I,O⟩|⟨I,O,Q⟩;linarith only[erz,e8,ezr,un,f0,e9,g2,a1,O,V];linarith only[O,erz,e8,ezr,un,e9,g2,a1,Q,V]
  ·rcases (ujz.zero2 mix V (by decide)) with ⟨I,O⟩
   ·linarith only[un,e8,erz,ezr,f0,e9,g2,a1,O,V]
  ·rcases (ujz.zero3 mix V (by decide)) with ⟨I,O⟩
   ·linarith only[un,e8,erz,ezr,f0,e9,g2,a1,O,V]
  ·rcases (ujz.zero4 mix V (by decide)) with ⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩
   ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩
    ·obtain F|F:=h.byR74 3;linarith only[F,h.q.hv.1,kwz,ez,V];rcases h.uCases with J|⟨J,a5,b3,b1,b8⟩;rcases h.ucJ with ⟨j,b4⟩|⟨j,b4⟩|⟨j,b4,c2,c8⟩|⟨j,b4,c2,c8⟩|⟨j,b4,c2,c8⟩|⟨j,b4,c2,c8⟩|⟨j,b4,c2,c8⟩;obtain a2|a2:=h.byT74 0;linarith only[a2,J,j];obtain a3|a3:=step53 k 0;obtain a8|a8:=step53 r 8;linarith only[F,kz,e8,D,uk,a8,f0,e9,O,a1,Q,V];linarith only[J,h.so,ez,a8,e8,h.b0,h.q.hv.1,a3,f0,e9,O,a1,Q,I];linarith only[g3,g1,F,e8,D,J,a3,f0,e9,O,a1,Q,V];obtain a2|a2:=ubS (ubj a) (by decide) 0;linarith only[h.so,ay,F,D,e8,h.b0,g3,J,b4,f0,e9,O,a1,Q,a2,I];obtain a3|a3:=step53 k 0;obtain a8|a8:=step53 r 8;linarith only[F,a8,e8,D,uk,f0,e9,O,a1,Q,kz,V];linarith only[h.q.hv.1,h.so,ez,a8,e8,h.b0,a3,J,f0,e9,O,a1,Q,I];linarith only[g3,F,e8,a3,D,J,f0,e9,O,a1,Q,ez,V];linarith only[g1,b4,e8,h.b0,c2,h.so,J,f0,e9,O,a1,Q,D,V];linarith only[b4,g1,h.so,e8,h.b0,c2,J,f0,e9,O,a1,Q,D,V];linarith only[g1,b4,e8,h.b0,c2,h.so,J,f0,e9,O,a1,Q,D,V];linarith only[g1,h.so,b4,e8,h.b0,c2,J,f0,e9,O,a1,Q,D,V];linarith only[g1,h.so,b4,e8,h.b0,c2,J,f0,e9,O,a1,Q,D,V];linarith only[g1,F,e8,b8,D,f0,e9,O,a1,Q,um,V]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
     rcases h.neg hz with F|⟨F,a4⟩;linarith only[F,h.so,ez,g3,e8,h.b0,uv,D,f0,e9,O,a1,Q,V];linarith only[kz,ez,a4,g3,e8,uv,D,f0,e9,O,a1,Q,V]
   ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩
    ·obtain F|F:=h.byR74 3;linarith only[h.q.hv.1,kwz,ez,F,V];rcases h.uCases with J|⟨J,a5,b3,b1,b8⟩;linarith only[O,h.so,F,D,e8,h.b0,J,e9,g2,a1,Q,g1,I];linarith only[O,g1,F,e8,b8,D,e9,g2,a1,Q,um,V]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
     linarith only[O,kz,ez,g3,e8,uv,kwz,D,e9,g2,a1,Q,V]
   ·linarith only[ez,kwz,e8,g3,kz,uk,f0,e9,g2,a1,O,uv,I]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.b0
  have e9:=h.cz
  have f0:=h.q.he.2
  have f4:=h.q.hX
  have g0:=h.so
  have g1:=h.q.hv.2
  have g2:=h.q.hL
  have g3:=h.q.hi
  have g4:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨V,a1⟩|⟨V,a1⟩|⟨V,a1,a6⟩|⟨V,a1,a6⟩|⟨V,a1⟩;rcases ucN mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;rcases hf with D|D;linarith only[h.q.hK,D,f0,g3,g0,g4,e8,g1,e9,g2,f4,a1,O,uv,hg];linarith only[V,D,f0,g0,g4,e8,g1,av,un,e9,g2,f4,a1,O,hg];rcases hf with D|D;linarith only[g0,I,f0,g3,g1,g4,e8,D,uv,e9,g2,f4,a1,Q,hg];linarith only[g0,V,f0,g1,g4,e8,av,D,un,e9,g2,f4,a1,Q,hg];linarith only[V,I];linarith only[V,I];rcases ucN mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;linarith only[V,I];rcases h.far1 hg more V with D|D;rcases hf with F|F;linarith only[g0,V,g1,g3,g4,e8,f0,F,uv,e9,g2,D,a1,Q,hg];linarith only[g0,V,f0,g1,g4,e8,av,F,un,e9,g2,D,a1,Q,hg];linarith only[g0,V,g1,g3,gr,f0,e8,cm,uv,e9,g2,f4,a1,Q,D];linarith only[V,I];linarith only[V,I];rcases ucN mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;linarith only[I,V];linarith only[O,V];rcases hf with D|D;linarith only[g0,D,f0,g3,g4,e8,hg,g1,uv,e9,O,f4,a6,Q,V];obtain F|F:=step53 r 33;rcases h.vCases with J|⟨J,a5,b3,b1,b8,c3⟩;linarith only[D,ie,cm,V,g0,e8,J,her,ef,av,e9,O,f4,a6,Q,h.q.ha];linarith only[b1,D,a5,I,hg,F];rcases h.bucket hg with J|⟨J,a5⟩|⟨J,a5⟩|⟨J,a5⟩;rcases h.vCases with j|⟨j,b4,c2,c8,d4,d5⟩;linarith only[cm,g0,j,J,e8,ef,F,e9,O,f4,a6,Q,um,V];obtain a2|a2:=h.byR74 16;linarith only[a2,f0,F];linarith only[f0,cm,ie,g3,g0,J,e8,a2,uv,e9,O,f4,a6,Q,V];linarith only[J,g0,av,a5,g1,e8,f0,D,un,e9,O,f4,a6,Q,I];linarith only[D,a5,g1,I,g0,e8,av,f0,un,e9,O,f4,a6,Q,J];linarith only[av,I,f0,a5,D,e8,g0,g1,un,e9,O,f4,a6,Q,J];linarith only[hw,ef,ie,f0,gr,e8,cm,g3,uv,e9,g2,f4,a6,O,I];rcases ucN mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;linarith only[I,V];linarith only[O,V];linarith only[I,V];linarith only[hw,ef,ie,f0,gr,e8,cm,uv,g3,e9,g2,f4,a6,O,V];rcases ucN mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;linarith only[I,V];linarith only[O,V];linarith only[I,V];linarith only[hw,ef,ie,f0,gr,e8,uv,cm,g3,e9,g2,f4,a1,O,V]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.he.2
  have e9:=h.cz
  have f0:=h.so
  have f4:=h.b0
  have g0:=h.q.hv.2
  have g1:=h.q.hc
  have g2:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain B|B:=h.step hg
  ·specialize eqn2 B
   simp only[ubq,auxSpec] at eqn2
   specialize eqn B
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨K,S⟩|⟨K,S,a0,o⟩|⟨K,S,a0,o⟩|⟨K,S,a0⟩
   ·rcases eqn2 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩;obtain D|D:=nu2;linarith only[hk,g0,f0,D,g1,f4,e8,av,un,e9,I,hX,S,O,lmu2,hg];linarith only[f0,hk,g0,g2,D,g1,f4,e8,uv,e9,I,hX,S,O,lmu2,hg];obtain D|D:=nu2;linarith only[hk,g0,f0,D,g1,f4,e8,av,un,e9,hg,I,S,l,xmu2,O];linarith only[f0,hk,g0,g2,D,g1,f4,e8,uv,e9,hg,I,S,l,xmu2,O];obtain D|D:=nu2;linarith only[hk,g0,f0,I,g1,f4,e8,av,un,e9,hg,D,S,xmu2,lmu2,l];rcases nu with F|F;linarith only[f0,hk,g0,Q,g1,f4,av,e8,un,e9,hg,F,S,O,K,l];linarith only[f0,hk,g0,g2,Q,g1,f4,e8,uv,e9,hg,S,O,K,F,l];obtain D|D:=nu2;linarith only[hk,g0,f0,rv,D,g1,f4,e8,av,un,e9,hg,S,xmu2,lmu2,Q];rcases nu with F|F;linarith only[f0,hk,g0,F,g1,f4,av,e8,un,e9,O,hg,S,I,K,Q];linarith only[f0,hk,g0,g2,g1,f4,e8,uv,e9,O,hg,S,I,K,F,Q]
   ·rcases eqn2 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩;obtain D|D:=nu2;linarith only[hk,g0,f0,D,g1,f4,e8,av,un,e9,o,a0,hg,O,I,S];linarith only[f0,hk,g0,g2,D,g1,f4,e8,uv,e9,o,a0,hg,O,I,S];obtain D|D:=nu2;linarith only[hk,g0,f0,D,g1,f4,e8,av,un,e9,o,I,hg,l,xmu2,S];linarith only[f0,hk,g0,g2,D,g1,f4,e8,uv,e9,o,I,hg,l,xmu2,S];obtain D|D:=nu2;linarith only[hk,g0,f0,I,g1,f4,e8,av,un,e9,o,D,hg,xmu2,lmu2,l];rcases nu with F|F;linarith only[f0,hk,g0,Q,g1,f4,av,e8,un,e9,o,F,hg,S,K,l];linarith only[f0,hk,g0,g2,Q,g1,f4,e8,uv,e9,o,hg,S,K,F,l];obtain D|D:=nu2;linarith only[hk,g0,f0,rv,D,g1,f4,e8,av,un,e9,o,hg,xmu2,lmu2,Q];rcases nu with F|F;linarith only[f0,hk,g0,F,g1,f4,av,e8,un,e9,O,o,hg,I,K,Q];linarith only[f0,hk,g0,g2,g1,f4,e8,uv,e9,O,o,hg,I,K,F,Q]
   ·rcases eqn2 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩;obtain D|D:=nu2;linarith only[hk,g0,f0,a0,g1,f4,e8,av,un,e9,hg,D,S,O,I,o];linarith only[f0,hk,g0,g2,a0,g1,f4,e8,uv,e9,hg,D,S,O,I,o];obtain D|D:=nu2;linarith only[hk,g0,f0,a0,g1,f4,e8,av,un,e9,hg,D,S,l,I,o];linarith only[f0,hk,g0,g2,a0,g1,f4,e8,uv,e9,hg,D,S,l,I,o];obtain D|D:=nu2;linarith only[hk,g0,f0,I,g1,f4,e8,av,un,e9,hg,D,l,xmu2,lmu2,o];linarith only[f0,hk,g0,g2,I,g1,f4,e8,uv,e9,hg,D,l,xmu2,lmu2,o];obtain D|D:=nu2;linarith only[hk,g0,f0,rv,D,g1,f4,e8,av,un,e9,hg,xmu2,o,lmu2,Q];rcases nu with F|F;linarith only[f0,hk,g0,F,g1,f4,av,e8,un,e9,O,hg,I,o,K,Q];linarith only[f0,hk,g0,g2,g1,f4,e8,uv,e9,O,hg,I,o,K,F,Q]
   ·rcases eqn2 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩
    ·obtain D|D:=nu2;linarith only[hk,g0,f0,D,g1,f4,e8,av,un,e9,S,hg,K,O,I,a0];linarith only[f0,hk,g0,g2,D,g1,f4,e8,uv,e9,S,hg,K,O,I,a0]
    ·obtain D|D:=nu2;linarith only[hk,g0,f0,D,g1,f4,e8,av,un,e9,S,hg,K,l,I,a0];linarith only[f0,hk,g0,g2,D,g1,f4,e8,uv,e9,S,hg,K,l,I,a0]
    ·obtain D|D:=nu2;linarith only[hk,g0,f0,D,g1,f4,e8,av,un,e9,S,l,K,hg,I,a0];linarith only[f0,hk,g0,g2,D,g1,f4,e8,uv,e9,S,l,K,hg,I,a0]
    ·obtain D|D:=nu2
     ·linarith only[hk,g0,f0,rv,D,g1,f4,e8,av,un,e9,hg,xmu2,a0,lmu2,Q]
     ·rcases nu with F|F
      ·linarith only[f0,hk,g0,F,g1,f4,av,e8,un,e9,rv,hg,xmu,a0,lmu,Q]
      ·rcases h.vCases with J|⟨J,a5,b3,b1,b8,c3⟩
       ·linarith only[ie,h.q.hs,re,J,B,uk,ur,e9,S,cm,K,a0,h.q.hr,Q]
       ·have vr:=hv J
        rcases uca nuq2 with j|⟨j,b4⟩;linarith only[f0,hk,g0,D,B,f4,g2,e8,uv,e9,S,cm,K,a0,j,Q];rcases uca nuq with a2|⟨a2,c0⟩;linarith only[f0,g0,hk,B,f4,g2,e8,uv,e9,S,cm,K,a0,a2,F,Q];obtain a3|a3:=h.byR74 0;linarith only[vr,e8,a3];linarith only[a3,ie,g2,B,f4,f0,uv,e9,S,cm,K,a0,hk,e8,Q]
  ·have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain I|I:=nu2
   ·rcases nu with D|D;linarith only[hk,g0,f0,I,av,f4,e8,cm,un,e9,y,hX,xmu2,y2,lmu2,D,B];linarith only[cm,hk,g0,D,I,f0,f4,g2,e8,un,e9,y,rv,lmu2,xmu2,y2,av,B]
   ·rcases nu with D|D
    ·linarith only[cm,hk,g0,I,D,f0,f4,g2,e8,un,e9,xmu2,y2,lmu,y,xmu,av,B]
    ·rcases h.bucket hg with F|⟨F,a4⟩|⟨F,a4⟩|⟨F,a4⟩
     ·linarith only[F,B]
     ·rcases uca nuq2 with J|⟨J,a5⟩
      ·linarith only[f0,hk,g0,g2,I,e8,f4,a4,uv,e9,y,y2,xmu2,J,lmu2,D,B]
      ·rcases h.vCases with j|⟨j,b4,c2,c8,d4,d5⟩
       ·linarith only[ur,J,j,y2,h.q.hs,f4,re,uk,e9,a5,a4,f0,xmu2,y,D,ie,B]
       ·have vr:=hv j
        rcases uca nuq with a2|⟨a2,c0⟩;linarith only[f0,J,g0,y2,hk,f4,g2,e8,uv,e9,a5,a4,a2,xmu2,y,D,B];obtain a3|a3:=h.byR74 0;linarith only[vr,e8,a3];linarith only[J,a3,ie,g2,c0,hk,f4,f0,uv,e9,a5,a4,y2,xmu2,y,e8,B]
     ·rcases uca nuq2 with J|⟨J,a5⟩
      ·linarith only[f0,a4,g0,g2,I,hk,f4,e8,uv,e9,y,y2,xmu2,J,lmu2,D,F]
      ·rcases h.vCases with j|⟨j,b4,c2,c8,d4,d5⟩
       ·linarith only[ur,J,j,a4,y2,f4,re,uk,e9,a5,h.q.hs,f0,xmu2,y,D,ie,F]
       ·have vr:=hv j
        rcases uca nuq with a2|⟨a2,c0⟩;linarith only[f0,J,g0,a4,y2,f4,g2,e8,uv,e9,a5,hk,a2,xmu2,y,D,F];obtain a3|a3:=h.byR74 0;linarith only[vr,e8,a3];linarith only[J,a3,ie,g2,c0,y2,f4,f0,uv,e9,a5,hk,a4,xmu2,y,e8,F]
     ·linarith only[f0,hk,g0,a4,I,f4,e8,uv,e9,y,y2,xmu2,rv,lmu2,D,re]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.b0
  have e9:=h.cz
  have f0:=h.so
  have f4:=h.q.he.2
  have g0:=h.q.hv.2
  have g1:=h.q.hX
  have g2:=h.q.hv.1
  have g3:=h.q.hL
  have g4:=h.q.hi
  have g5:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,a7⟩|⟨B,a7⟩|⟨B,a7⟩
  ·have extra:=mainY B
   simp only[Main,ubq,auxSpec] at extra
   specialize one B
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨K,S,a0,o⟩|⟨K,S,a0⟩|⟨K,S,a0⟩|⟨K,S⟩|⟨K,S,a0,o⟩|⟨K,S,a0⟩|⟨K,S,a0,_⟩|⟨K,S⟩
   ·linarith only[hw,high.eq,e8,g0,g2,f0,g5,K,hg]
   ·linarith only[g2,hw,g0,g5,f0,e8,K,high.eq,hg]
   ·rcases (ujz.main2 extra K (by decide)) with ⟨I,O,Q⟩
    ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩;obtain F|F:=step53 r 31;linarith only[f0,high.eq,g2,g5,e8,hg,F,g0,K];rcases h.uCases with J|⟨J,a5,b3,b1,b8⟩;obtain j|j:=h.byR74 15;linarith only[j,f4,F];linarith only[g2,f0,ie,e8,j,hw,g0,K];linarith only[f0,e8,g0,b3,high.eq,hg,g2,hw,K];linarith only[s,high.eq,U,hg,hw,K]
   ·rcases (ujz.main3 extra K (by decide)) with ⟨I,O⟩
    ·obtain D|D:=h.byR74 14;rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩;obtain J|J:=h.byR74 13;linarith only[J,high.eq,g0,g2,g5,f0,e8,f4,hg,K];obtain j|j:=step53 r 28;linarith only[g2,high.eq,J,g5,ie,f0,hg,j,e8,K];rcases h.uCases with a2|⟨a2,c0,d1,d8,d9⟩;obtain a3|a3:=step53 k 17;obtain a8|a8:=step53 i 0;linarith only[a8,g2,f0,a3,j,e8,K];rcases h.ueM high with ⟨b5,c4⟩|b5|⟨b5,c4,d0,d6⟩|⟨b5,c4,d0,d6⟩;obtain c7|c7:=h.byT74 0;linarith only[c7,a2,b5];obtain e0|e0:=step53 k 16;linarith only[g0,e0,g2,e8,j,f0,K];linarith only[a8,e0,cm,B,g0,j,a2,J,e9,g3,g1,S,O,K];linarith only[g0,a8,a2,cm,j,B,J,high.eq,e9,g3,g1,S,O,b5,K];linarith only[g2,high.eq,f4,c4,g0,e8,f0,hg,D,K];linarith only[g2,high.eq,f0,f4,e8,d0,hg,D,K];linarith only[g4,h.q.hc,av,D,la,e8,F,a3,K,high.eq,e9,g3,g1,S,O,f4];linarith only[D,f0,K,g0,e8,g2,d1,hg,high.eq,f4];linarith only[high.eq,a4,a9,D,hg,f4,K];rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩;linarith only[D,h.q.he.1,high.eq,ie,K,B,e8,F,av,e9,g3,g1,S,O,f0,cm];linarith only[F,ie,high.eq,g4,D,B,K,uv,e9,g3,g1,S,O,a4,cm]
   ·rcases (ujz.main4 extra K (by decide)) with ⟨I,O,Q,l⟩
    ·linarith only[av,high.eq,e8,f0,g0,h.q.hc,f4,l,un,e9,S,a0,o,hg,K]
   ·rcases (ujz.main5 extra K (by decide)) with ⟨I,O,Q⟩
    ·obtain D|D:=h.byR74 11;rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩;obtain J|J:=h.byR74 10;linarith only[g0,g2,J,g5,high.eq,f4,e8,hg,f0,K];obtain j|j:=step53 k 20;rcases h.uCases with a2|⟨a2,c0,d1,d8,d9⟩;linarith only[ie,g2,j,e8,B,f0,cm,J,a2,e9,g3,S,a0,Q,K];linarith only[f0,high.eq,D,d1,g0,e8,hg,f4,g2,K];rcases h.uCases with a2|⟨a2,c0,d1,d8,d9⟩;obtain a3|a3:=step53 r 22;linarith only[hg,high.eq,j,g5,a3,K];linarith only[K,f0,a3,B,e8,F,cm,J,a2,e9,g3,S,a0,Q];linarith only[D,high.eq,f4,d1,hg,j,K];linarith only[D,a4,high.eq,a9,f4,hg,K];linarith only[D,f0,g4,g0,B,e8,ie,cm,uv,e9,g3,S,a0,Q,K]
   ·rcases (ujz.main6 extra K (by decide)) with ⟨I,O,Q,_⟩
    ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩;rcases h.ubv high with ⟨F,a4⟩|⟨F,a4,b2,a9⟩|⟨F,a4,b2,a9⟩|⟨F,a4,b2,a9,b7⟩|⟨F,a4,b2,a9,b7⟩;rcases h.cash67 with J|⟨J,a5⟩;linarith only[F,J];obtain j|j:=h.byT74 0;linarith only[cm,F,high.eq,B,ie,h.q.he.1,av,D,j,e9,S,g1,a0,Q,lm,K];obtain a2|a2:=h.byR74 10;linarith only[h.q.hc,av,high.w2,g2,g0,lm,g5,a2,f4,e9,S,g1,a0,Q,K];linarith only[a2,av,D,ie,high.eq,B,lm,g4,cm,e9,S,g1,a0,Q,K];obtain J|J:=h.byR74 10;linarith only[av,g0,a4,J,lm,h.q.hc,hg,f4,un,e9,S,g1,a0,Q,K];linarith only[high.eq,h.q.he.1,D,J,B,cm,g4,F,ut,e9,S,g1,a0,Q,a4,K];linarith only[high.eq,cm,g5,B,f4,a4,lm,F,ut,e9,S,g1,a0,Q,D,K];linarith only[g4,a4,high.eq,ie,B,lm,cm,D,F,ut,e9,S,g1,a0,Q,K];linarith only[g4,cm,D,high.eq,B,ie,a4,lm,F,ut,e9,S,g1,a0,Q,K];linarith only[D,g4,high.eq,B,f4,cm,high.w2,uv,e9,S,g1,a0,Q,U,K]
   ·rcases se B K with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨I,O,Q,l⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩|⟨I,O,Q,_⟩|⟨I,O⟩;linarith only[I,K];linarith only[I,K];linarith only[I,K];linarith only[I,K];linarith only[I,K];linarith only[I,K];linarith only[I,K];linarith only[g4,f4,ie,B,cm,high.w2,uv,e9,g3,g1,y7,O,high.w5,K]
    ·rcases (ujz.main7 extra K (by decide)) with ⟨I,O⟩
     ·linarith only[ge8,f4,g4,ie,B,cm,high.w2,uv,e9,g3,g1,S,O,high.w5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[av,high.eq,g0,a7,high.w2,e8,f4,f0,un,e9,g3,g1,y,y2,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[av,a7,g0,high.w2,high.eq,e8,f4,f0,un,e9,g3,g1,y,y2,B]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[av,high.eq,g0,high.w2,a7,e8,f4,f0,un,e9,g3,g1,y,y2,B]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
