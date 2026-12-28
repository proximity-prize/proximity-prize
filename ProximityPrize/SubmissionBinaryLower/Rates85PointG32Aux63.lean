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
theorem uBRy:MixRules62 .aux 128 ⟨21293781504,3481619456,-55705911296,14748901168,13104054480,-25078588928,-3770513616,0,5534756257,15037795328,0,3279587072,-12010397648,2915577000,724568288,136729678,156999218⟩ 485929500:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e7:=h.q.hc
  have e8:=h.bi
  have e9:=h.cz
  have f0:=h.so
  have g0:=h.q.hL
  have g1:=h.q.hi
  have g2:=h.q.hv.2
  have g3:=h.q.hv.1
  have g4:=h.pay.pole.1
  have g5:=h.q.he.2
  have g8:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨N,U,a0,a9⟩|⟨N,U⟩|⟨N,U⟩|⟨N,U⟩|⟨N,U⟩
  ·rcases (ujz.zero0 mix N (by decide)) with ⟨D,I,J,V⟩|⟨D,I,J,V,b8⟩
   ·rcases h.ucJ with ⟨F,a1⟩|⟨F,a1⟩|⟨F,a1,a7,b2⟩|⟨F,a1,a7,b2⟩|⟨F,a1,a7,b2⟩|⟨F,a1,a7,b2⟩|⟨F,a1,a7,b2⟩
    ·obtain K|K:=h.byT74 0;linarith only[N,f0,e7,e8,g3,ezr,K,g5,e9,U,a0,a9,V,ez,F];linarith only[ez,N,re,erz,ezr,e7,e8,f0,un,e9,U,a0,a9,V,K]
    ·obtain K|K:=step53 k (-1)
     ·linarith only[g2,h.q.hr,re,e7,f0,g3,N,uk,ut,e9,U,a0,a9,V,K]
     ·rcases h.vCases with Q|⟨Q,a2,c7,c2,c5,c8⟩
      ·obtain W|W:=step53 r 0;linarith only[N,Q,erz,ezr,e7,e8,W,K,g4,re,e9,U,a0,a9,V];obtain l|l:=ubS (ubj a) (by decide) 0;linarith only[a1,N,l,Q,e7,e8,ay,ez,F,ut,e9,U,a0,a9,V,erz,W];obtain o|o:=step53 e 0;linarith only[K,o,f0,N,e7,e8,Q,W,F,ut,e9,U,a0,a9,V];linarith only[N,erz,o,e7,e8,ez,g3,ue,ut,e9,U,a0,a9,V,h.oddLimit,l]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
       linarith only[N,a1,ez,vr,g2,e7,e8,g1,uv,ut,e9,U,a0,a9,V,a2]
    ·linarith only[f0,a1,ez,N,e7,e8,erz,a7,g4,un,e9,U,a0,a9,V,ezr]
    ·linarith only[a7,ez,N,ut,e7,e8,av,g1,g4,f0,e9,U,a0,a9,V,a1]
    ·linarith only[a7,ez,N,ut,e7,e8,av,g1,g4,f0,e9,U,a0,a9,V,a1]
    ·linarith only[a7,ez,N,e7,e8,g2,g1,F,ut,e9,U,a0,a9,V,f0,a1]
    ·linarith only[a7,ez,N,e7,e8,g1,g8,erz,F,ut,e9,U,a0,a9,V,a1]
   ·rcases h.ucJ with ⟨F,a1⟩|⟨F,a1⟩|⟨F,a1,a7,b2⟩|⟨F,a1,a7,b2⟩|⟨F,a1,a7,b2⟩|⟨F,a1,a7,b2⟩|⟨F,a1,a7,b2⟩
    ·obtain K|K:=h.byT74 0;linarith only[N,f0,e7,e8,g3,ezr,K,g5,F,U,a0,a9,b8,ez,V];linarith only[ez,N,re,erz,ezr,e7,e8,f0,un,K,U,a0,a9,b8,V]
    ·obtain K|K:=step53 k (-1)
     ·linarith only[g2,h.q.hr,re,e7,f0,g3,N,uk,ut,K,U,a0,a9,b8,V]
     ·rcases h.vCases with Q|⟨Q,a2,c7,c2,c5,c8⟩
      ·obtain W|W:=step53 r 0;linarith only[N,Q,erz,ezr,e7,e8,W,K,g4,re,U,a0,a9,b8,V];obtain l|l:=ubS (ubj a) (by decide) 0;linarith only[a1,N,l,Q,e7,e8,ay,ez,F,ut,W,U,a0,a9,b8,erz,V];obtain o|o:=step53 e 0;linarith only[K,o,f0,N,e7,e8,Q,W,F,ut,U,a0,a9,b8,V];linarith only[N,erz,o,e7,e8,ez,g3,ue,ut,l,U,a0,a9,b8,h.oddLimit,V]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
       linarith only[N,a1,ez,vr,g2,e7,e8,g1,uv,ut,U,a0,a9,b8,a2,V]
    ·linarith only[f0,a1,ez,N,e7,e8,erz,a7,g4,un,ezr,U,a0,a9,b8,V]
    ·linarith only[a7,ez,N,ut,e7,e8,av,g1,g4,f0,a1,U,a0,a9,b8,V]
    ·linarith only[a7,ez,N,ut,e7,e8,av,g1,g4,f0,a1,U,a0,a9,b8,V]
    ·linarith only[a7,ez,N,e7,e8,g2,g1,F,ut,a1,U,a0,a9,b8,f0,V]
    ·linarith only[a7,ez,N,e7,e8,g1,g8,erz,F,ut,a1,U,a0,a9,b8,V]
  ·rcases (ujz.zero1 mix N (by decide)) with ⟨D,I⟩|⟨D,I,J⟩;linarith only[ez,g4,ut,e7,e8,erz,g2,h.q.hr,ezr,e9,g0,h.q.hX,U,I,N];linarith only[I,ez,g4,ut,e7,e8,erz,g2,h.q.hr,ezr,g0,h.q.hX,U,J,N]
  ·rcases (ujz.zero2 mix N (by decide)) with ⟨D,I⟩
   ·linarith only[ez,g4,ut,e7,e8,erz,g2,h.q.hr,ezr,e9,g0,h.q.hX,U,I,N]
  ·rcases (ujz.zero3 mix N (by decide)) with ⟨D,I⟩
   ·linarith only[ez,h.q.hr,g4,ut,e7,e8,erz,g2,ezr,e9,g0,h.q.hX,U,I,N]
  ·rcases (ujz.zero4 mix N (by decide)) with ⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩
   ·obtain F|F:=h.byR74 15
    ·linarith only[kwz,F,g3,ez,N]
    ·rcases h.neg hz with K|⟨K,a5⟩
     ·rcases h.vCases with Q|⟨Q,a2,c7,c2,c5,c8⟩
      ·rcases h.uCases with W|⟨W,a3,b6,b7,c3⟩;rcases h.ucJ with ⟨l,a6⟩|⟨l,a6⟩|⟨l,a6,b1,b3⟩|⟨l,a6,b1,b3⟩|⟨l,a6,b1,b3⟩|⟨l,a6,b1,b3⟩|⟨l,a6,b1,b3⟩;obtain o|o:=h.byT74 0;linarith only[l,W,o];linarith only[o,f0,F,Q,e7,e8,W,ez,e9,g0,I,U,J,g5,D];obtain o|o:=ubS (ubj a) (by decide) 0;obtain a4|a4:=step53 k (-1);linarith only[a4,f0,g8,F,e7,g3,g2,uk,ut,e9,g0,I,U,J,D];obtain a8|a8:=step53 r 32;linarith only[W,a8,F,Q,e7,e8,f0,a4,ut,e9,g0,I,U,J,N];linarith only[Q,g5,a8,ay,e7,e8,a6,g1,W,ut,e9,g0,I,U,J,o,D];obtain a4|a4:=step53 k 0;obtain a8|a8:=step53 r 32;obtain b4|b4:=step53 k (-1);linarith only[f0,F,b4,e7,g3,g2,g8,uk,ut,e9,g0,I,U,J,D];linarith only[f0,F,a8,e7,e8,b4,Q,uk,ut,e9,g0,I,U,J,N];obtain b4|b4:=step53 e 0;linarith only[a8,f0,b4,Q,e7,e8,W,ut,e9,g0,I,U,J,g2,D];linarith only[a4,f0,g3,a8,b4,h.b0,ez,D];linarith only[Q,ez,F,g1,e7,e8,a4,W,ut,e9,g0,I,U,J,N];linarith only[ez,g1,f0,a6,e7,e8,b1,Q,W,ut,e9,g0,I,U,J,N];linarith only[ez,f0,a6,e7,e8,b1,g5,W,ut,e9,g0,I,U,J,Q,N];linarith only[ez,g1,f0,a6,e7,e8,b1,Q,W,ut,e9,g0,I,U,J,N];linarith only[ez,Q,f0,a6,e7,e8,b1,W,ut,e9,g0,I,U,J,g5,N];linarith only[g5,Q,f0,a6,e7,e8,b1,W,ut,e9,g0,I,U,J,ez,N];linarith only[g5,F,a3,e7,e8,c3,Q,ez,e9,g0,I,U,J,um,N]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
       linarith only[K,ut,g1,e7,e8,f0,Q,ez,e9,g0,I,U,J,uv,N]
     ·rcases h.vCases with Q|⟨Q,a2,c7,c2,c5,c8⟩
      ·linarith only[K,a5,F,e7,e8,g1,ut,Q,e9,g0,I,U,J,um,D]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
       obtain W|W:=h.byR74 16;linarith only[Q,ve,a5,W,N];linarith only[g8,ut,W,g1,e7,e8,K,Q,uv,e9,g0,I,U,J,D]
   ·linarith only[I,ez,kwz,e7,e8,g3,kz,uk,ut,g5,g0,h.q.hX,U,J,N]
   ·linarith only[g5,ez,kwz,e7,e8,g3,kz,uk,ut,e9,g0,h.q.hX,U,I,D]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e7:=h.q.he.2
  have e8:=h.bi
  have e9:=h.cz
  have f0:=h.so
  have g0:=h.q.hv.2
  have g1:=h.q.hL
  have g2:=h.q.hX
  have g3:=h.q.hi
  have g4:=h.q.hc
  have g5:=h.q.hv.1
  have g6:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨N,U⟩|⟨N,U⟩|⟨N,U,a0⟩|⟨N,U,a0⟩|⟨N,U⟩;rcases ucN mix hp with ⟨D,I⟩|⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩;rcases hf with F|F;linarith only[h.q.hK,F,e7,g3,f0,g4,e8,g0,uv,ut,e9,g1,g2,U,I,hg];linarith only[N,F,e7,f0,g5,g4,e8,g0,av,g6,un,e9,g1,g2,U,I,hg];rcases hf with F|F;linarith only[f0,D,e7,g3,g0,g4,e8,F,uv,ut,e9,g1,g2,U,J,hg];linarith only[f0,N,e7,g0,g5,g4,e8,av,F,g6,un,e9,g1,g2,U,J,hg];linarith only[N,D];linarith only[N,D];rcases ucN mix hp with ⟨D,I⟩|⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩;linarith only[N,D];rcases hf with F|F;linarith only[f0,N,g0,g3,g4,e8,e7,F,uv,ut,e9,g1,g2,U,J,hg];rcases h.far1 hg more N with K|K;obtain Q|Q:=step53 r 140;linarith only[g5,N,f0,h.q.ha,g0,h.b0,F,Q,hg];rcases h.vCases with W|⟨W,a3,b6,b7,c3,d0⟩;rcases h.bucket hg with l|⟨l,a6⟩|⟨l,a6⟩|⟨l,a6⟩;rcases h.uCases with o|⟨o,c6,d4,d7,d8⟩;linarith only[cm,N,W,g0,e7,Q,l,e8,f0,o,ut,e9,g1,K,U,J];linarith only[hg,N,e7,d4,c6,f0,g4,e8,W,F,g0,e9,g1,K,U,J,um];linarith only[av,N,a6,g5,F,e7,e8,f0,g0,g6,un,e9,g1,K,U,J,l];linarith only[a6,g0,f0,g5,F,N,e8,e7,av,g6,un,e9,g1,K,U,J,l];linarith only[N,g0,f0,g5,a6,F,e8,e7,av,g6,un,e9,g1,K,U,J,l];obtain l|l:=h.byR74 70;linarith only[hg,N,e7,l,b7,a3,F];linarith only[g3,N,g0,a3,cm,f0,e8,ie,F,uv,ut,e9,g1,K,U,J,l];linarith only[av,N,cm,e7,g5,F,e8,f0,g0,g6,un,e9,g1,g2,U,J,K];linarith only[N,D];linarith only[N,D];rcases ucN mix hp with ⟨D,I⟩|⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩;linarith only[D,N];linarith only[I,N];rcases hf with F|F;linarith only[f0,F,e7,g3,g4,e8,hg,g0,uv,ut,e9,I,g2,a0,J,N];rcases h.vCases with K|⟨K,a5,c0,c1,b9,c4⟩;linarith only[her,F,K,e7,gr,ef,e8,hw,cm,av,ut,e9,I,g2,a0,J,N];obtain Q|Q:=step53 r 129;linarith only[F,c1,a5,hg,Q,D];rcases h.bucket hg with W|⟨W,a3⟩|⟨W,a3⟩|⟨W,a3⟩;linarith only[e7,cm,f0,ie,Q,W,e8,g3,uv,ut,e9,I,g2,a0,J,N];linarith only[W,f0,K,g0,a3,e7,a5,e8,F,uv,ut,e9,I,g2,a0,J,D];linarith only[F,a3,g0,a5,D,f0,e8,g3,e7,uv,ut,e9,I,g2,a0,J,W];linarith only[D,f0,e7,g0,a3,F,e8,av,a5,g6,K,e9,I,g2,a0,J,W];linarith only[hw,ie,e7,her,gr,e8,cm,g3,uv,ut,e9,g1,g2,a0,I,D];rcases ucN mix hp with ⟨D,I⟩|⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩;linarith only[D,N];linarith only[I,N];linarith only[D,N];linarith only[hw,ie,e7,her,gr,e8,ut,cm,uv,g3,e9,g1,g2,a0,I,N];rcases ucN mix hp with ⟨D,I⟩|⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩;linarith only[D,N];linarith only[I,N];linarith only[D,N];linarith only[hw,ie,e7,her,gr,e8,uv,cm,g3,ut,e9,g1,g2,U,I,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e7:=h.cz
  have e8:=h.q.he.2
  have e9:=h.so
  have f0:=h.bi
  have g0:=h.q.hv.2
  have g1:=h.q.hc
  have g2:=h.pay.pole.1
  have g3:=h.q.hv.1
  have g4:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain j|j:=h.step hg
  ·specialize eqn2 j
   simp only[ubq,auxSpec] at eqn2
   specialize eqn j
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨O,S⟩|⟨O,S,B,s⟩|⟨O,S,B,s⟩|⟨O,S,B⟩
   ·rcases eqn2 with ⟨D,I⟩|⟨D,I,J,V⟩|⟨D,I,J,V⟩|⟨D,I,J⟩;obtain F|F:=nu2;linarith only[hk,g0,e9,g3,F,g1,f0,e8,av,g2,un,e7,D,hX,S,I,lmu2,hg];linarith only[e9,hk,g0,g4,F,g1,f0,e8,uv,ut,e7,D,hX,S,I,lmu2,hg];obtain F|F:=nu2;linarith only[hk,g0,e9,g3,F,g1,f0,e8,av,g2,un,e7,hg,D,S,V,xmu2,I];linarith only[e9,hk,g0,g4,F,g1,f0,e8,uv,ut,e7,hg,D,S,V,xmu2,I];obtain F|F:=nu2;linarith only[hk,g0,e9,g3,D,g1,f0,e8,av,g2,un,e7,hg,F,S,xmu2,lmu2,V];rcases nu with K|K;linarith only[e9,hk,g0,g3,J,g1,f0,e8,g2,un,e7,hg,K,S,I,O,av,V];linarith only[e9,hk,g0,g4,J,g1,f0,e8,uv,ut,e7,hg,S,I,O,K,V];obtain F|F:=nu2;linarith only[hk,g0,e9,rv,F,g1,f0,e8,av,g2,un,e7,re,cm,S,xmu2,lmu2,J];rcases nu with K|K;linarith only[e9,hk,g0,g3,K,g1,f0,e8,g2,un,e7,I,hg,S,D,O,av,J];linarith only[e9,hk,g0,g4,g1,f0,e8,uv,ut,e7,I,hg,S,D,O,K,J]
   ·rcases eqn2 with ⟨D,I⟩|⟨D,I,J,V⟩|⟨D,I,J,V⟩|⟨D,I,J⟩;obtain F|F:=nu2;linarith only[hk,g0,e9,g3,F,g1,f0,e8,av,g2,un,e7,s,B,hg,I,D,S];linarith only[e9,hk,g0,g4,F,g1,f0,e8,uv,ut,e7,s,B,hg,I,D,S];obtain F|F:=nu2;linarith only[hk,g0,e9,g3,F,g1,f0,e8,av,g2,un,e7,s,D,hg,V,xmu2,S];linarith only[e9,hk,g0,g4,F,g1,f0,e8,uv,ut,e7,s,D,hg,V,xmu2,S];obtain F|F:=nu2;linarith only[hk,g0,e9,g3,D,g1,f0,e8,av,g2,un,e7,s,F,hg,xmu2,lmu2,V];rcases nu with K|K;linarith only[e9,hk,g0,g3,J,g1,f0,e8,g2,un,e7,s,K,hg,S,O,av,V];linarith only[e9,hk,g0,g4,J,g1,f0,e8,uv,ut,e7,s,hg,S,O,K,V];obtain F|F:=nu2;linarith only[hk,g0,e9,rv,F,g1,f0,e8,av,g2,un,e7,re,s,cm,xmu2,lmu2,J];rcases nu with K|K;linarith only[e9,hk,g0,g3,K,g1,f0,e8,g2,un,e7,I,s,hg,D,O,av,J];linarith only[e9,hk,g0,g4,g1,f0,e8,uv,ut,e7,I,s,hg,D,O,K,J]
   ·rcases eqn2 with ⟨D,I⟩|⟨D,I,J,V⟩|⟨D,I,J,V⟩|⟨D,I,J⟩;obtain F|F:=nu2;linarith only[hk,g0,e9,g3,B,g1,f0,e8,av,g2,un,e7,hg,F,S,I,D,s];linarith only[e9,hk,g0,g4,B,g1,f0,e8,uv,ut,e7,hg,F,S,I,D,s];obtain F|F:=nu2;linarith only[hk,g0,e9,g3,B,g1,f0,e8,av,g2,un,e7,hg,F,S,V,D,s];linarith only[e9,hk,g0,g4,B,g1,f0,e8,uv,ut,e7,hg,F,S,V,D,s];obtain F|F:=nu2;linarith only[hk,g0,e9,g3,D,g1,f0,e8,av,g2,un,e7,hg,F,V,xmu2,lmu2,s];rcases nu with K|K;linarith only[e9,hk,g0,g3,O,g1,f0,e8,g2,un,e7,hg,K,V,xmu,lmu,av,s];obtain Q|Q:=h.byR74 31;rcases h.cash67 with W|⟨W,a3⟩;obtain l|l:=step53 k 20;linarith only[hk,l,e8,O,g1,g3,lmu2,W,ut,e7,hg,F,V,xmu2,e9,K,g0,s];linarith only[l,hk,e8,lmu2,O,g1,f0,Q,W,ut,e7,hg,F,V,xmu2,g0,K,s];obtain l|l:=step53 k 20;linarith only[hk,e8,lmu2,O,g1,g3,e9,g0,l,e7,hg,F,V,xmu2,um,K,ut,s];linarith only[hk,e8,Q,g0,O,g1,f0,l,lmu2,W,e7,hg,F,V,xmu2,K,um,s];linarith only[e9,hk,g0,g4,B,j,f0,ie,uv,ut,e7,cm,V,S,Q,s];obtain F|F:=nu2;linarith only[hk,g0,e9,rv,F,g1,f0,e8,av,g2,un,e7,re,cm,xmu2,s,lmu2,J];rcases nu with K|K;linarith only[e9,hk,g0,g3,K,g1,f0,e8,g2,un,e7,I,hg,D,s,O,av,J];linarith only[e9,hk,g0,g4,g1,f0,e8,uv,ut,e7,I,hg,D,s,O,K,J]
   ·rcases eqn2 with ⟨D,I⟩|⟨D,I,J,V⟩|⟨D,I,J,V⟩|⟨D,I,J⟩
    ·obtain F|F:=nu2;linarith only[hk,g0,e9,g3,F,g1,f0,e8,av,g2,un,e7,S,hg,O,I,D,B];linarith only[e9,hk,g0,g4,F,g1,f0,e8,uv,ut,e7,S,hg,O,I,D,B]
    ·obtain F|F:=nu2;linarith only[hk,g0,e9,g3,F,g1,f0,e8,av,g2,un,e7,S,hg,O,V,D,B];linarith only[e9,hk,g0,g4,F,g1,f0,e8,uv,ut,e7,S,hg,O,V,D,B]
    ·obtain F|F:=nu2;linarith only[hk,g0,e9,g3,F,g1,f0,e8,av,g2,un,e7,S,V,O,hg,D,B];linarith only[e9,hk,g0,g4,F,g1,f0,e8,uv,ut,e7,S,V,O,hg,D,B]
    ·obtain F|F:=nu2
     ·linarith only[hk,g0,e9,rv,F,g1,f0,e8,av,g2,un,e7,re,cm,xmu2,B,lmu2,J]
     ·rcases nu with K|K
      ·linarith only[e9,hk,g0,rv,K,g1,f0,e8,g2,un,e7,re,cm,xmu,B,lmu,av,J]
      ·rcases h.vCases with Q|⟨Q,a2,c7,c2,c5,c8⟩
       ·rcases h.uCases with W|⟨W,a3,b6,b7,c3⟩;rcases uca nuq2 with l|⟨l,a6⟩;linarith only[e9,hk,e8,Q,F,j,f0,g0,W,ut,e7,S,cm,O,B,l,J];rcases uca nuq with o|⟨o,c6⟩;linarith only[e9,e8,Q,hk,j,f0,g0,W,ut,e7,S,cm,O,B,o,K,J];obtain a4|a4:=step53 k (-1);linarith only[g0,re,g3,ie,h.b0,e9,a4,hk];linarith only[re,W,Q,a4,j,f0,e9,uk,ut,e7,S,cm,O,B,hk,J];linarith only[uk,hk,e8,a3,j,f0,uv,g0,e7,S,cm,O,B,ur,W,J]
       ·have vr:=hv Q
        rcases uca nuq2 with W|⟨W,a3⟩;linarith only[e9,hk,g0,F,j,f0,g4,e8,uv,ut,e7,S,cm,O,B,W,J];rcases uca nuq with l|⟨l,a6⟩;linarith only[e9,g0,hk,j,f0,g4,e8,uv,ut,e7,S,cm,O,B,l,K,J];obtain o|o:=h.byR74 0;linarith only[vr,e8,o];linarith only[o,ie,g4,j,f0,e9,uv,ut,e7,S,cm,O,B,hk,e8,J]
  ·have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain D|D:=nu2
   ·rcases nu with F|F;linarith only[hk,g0,e9,g3,D,av,f0,e8,cm,g2,un,e7,y,re,xmu2,y2,lmu2,F,j];linarith only[cm,hk,g0,F,g3,D,e9,f0,e8,g2,un,e7,y,re,lmu2,xmu2,y2,av,j]
   ·rcases nu with F|F
    ·linarith only[cm,hk,g0,D,rv,F,e9,f0,e8,g2,un,e7,re,y2,lmu,y,xmu,av,j]
    ·rcases uca nuq2 with K|⟨K,a5⟩
     ·linarith only[e9,hk,g0,g4,D,e8,f0,cm,uv,ut,e7,y,y2,xmu2,K,lmu2,F,j]
     ·rcases h.bucket hg with Q|⟨Q,a2⟩|⟨Q,a2⟩|⟨Q,a2⟩
      ·linarith only[Q,j]
      ·linarith only[e9,K,g0,y2,hk,f0,e8,re,ut,e7,a5,a2,rv,xmu2,y,F,uv,j]
      ·rcases h.vCases with W|⟨W,a3,b6,b7,c3,d0⟩
       ·rcases h.uCases with l|⟨l,a6,b1,b3,d2⟩;rcases uca nuq with o|⟨o,c6⟩;linarith only[e9,K,e8,W,a2,y2,f0,g0,l,ut,e7,a5,hk,o,xmu2,y,F,Q];obtain a4|a4:=step53 k (-1);linarith only[g0,re,g3,h.b0,e9,hk,a4,ie];linarith only[K,re,l,W,c6,y2,f0,e9,a4,uk,ut,e7,a5,a2,xmu2,y,hk,Q];rcases uca nuq with o|⟨o,c6⟩;linarith only[e9,K,e8,a6,a2,y2,f0,uv,g0,e7,a5,hk,o,xmu2,y,F,g3,Q];linarith only[l,K,e8,uk,a6,c6,y2,f0,uv,ie,b3,e7,a5,a2,xmu2,y,hk,Q]
       ·have vr:=hv W
        rcases uca nuq with l|⟨l,a6⟩;linarith only[e9,K,g0,a2,y2,f0,g4,e8,uv,ut,e7,a5,hk,l,xmu2,y,F,Q];obtain o|o:=h.byR74 0;linarith only[vr,e8,o];linarith only[K,o,ie,g4,a6,y2,f0,e9,uv,ut,e7,a5,hk,a2,xmu2,y,e8,Q]
      ·linarith only[e9,K,g0,a2,y2,f0,e8,re,ut,e7,a5,hk,rv,xmu2,y,F,uv,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e7:=h.q.he.2
  have e8:=h.q.hv.2
  have e9:=h.cz
  have f0:=h.bi
  have g0:=h.q.hX
  have g2:=h.q.hL
  have g3:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j|⟨j,b5⟩|⟨j,b5⟩|⟨j,b5⟩
  ·have extra:=mainY j
   simp only[Main,ubq,auxSpec] at extra
   specialize one j
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨O,S,B,s⟩|⟨O,S,B⟩|⟨O,S,B⟩|⟨O,S⟩|⟨O,S,B,s⟩|⟨O,S,B⟩|⟨O,S,B,_⟩|⟨O,S⟩
   ·linarith only[hw,high.eq,h.b0,e8,g3,h.so,h.q.ha,O,hg]
   ·linarith only[g3,h.q.ha,e8,O,h.b0,hw,h.so,high.eq,hg]
   ·rcases (ujz.main2 extra O (by decide)) with ⟨D,I,J⟩
    ·rcases h.vCases with F|⟨F,a1,a7,b2,c9,d6⟩;rcases h.uCases with K|⟨K,a5,c0,c1,b9⟩;obtain Q|Q:=step53 r 127;linarith only[h.so,g3,e8,h.b0,h.q.ha,hg,Q,high.eq,O];linarith only[g3,h.so,ut,cm,Q,j,e7,e8,K,hw,e9,S,g0,B,J,O];linarith only[h.b0,g3,h.so,c0,hg,e8,high.eq,hw,O];linarith only[b2,a1,hg,high.eq,hw,O]
   ·rcases (ujz.main3 extra O (by decide)) with ⟨D,I⟩
    ·linarith only[e7,high.eq,h.so,e8,la,h.q.hc,f0,av,hg,h.pay.pole.1,un,e9,g2,g0,S,I,O]
   ·rcases (ujz.main4 extra O (by decide)) with ⟨D,I,J,V⟩
    ·linarith only[f0,high.eq,h.so,e8,la,h.q.hc,e7,V,av,h.pay.pole.1,un,e9,S,B,s,hg,O]
   ·rcases (ujz.main5 extra O (by decide)) with ⟨D,I,J⟩
    ·linarith only[h.so,la,av,e8,high.eq,h.q.hc,f0,hg,e7,h.pay.pole.1,un,e9,g2,S,B,J,O]
   ·rcases (ujz.main6 extra O (by decide)) with ⟨D,I,J,_⟩
    ·rcases h.ubv high with ⟨F,a1⟩|⟨F,a1,a7,b2⟩|⟨F,a1,a7,b2⟩|⟨F,a1,a7,b2,c9⟩|⟨F,a1,a7,b2,c9⟩;rcases h.vCases with K|⟨K,a5,c0,c1,b9,c4⟩;linarith only[av,e8,high.w2,lm,j,f0,e7,cm,high.eq,F,K,e9,S,g0,B,J,O];linarith only[F,b9];linarith only[a7,e7,g3,high.eq,j,f0,cm,ie,av,ut,e9,S,g0,B,J,high.w2,O];rcases h.vCases with K|⟨K,a5,c0,c1,b9,c4⟩;linarith only[cm,h.q.ha,lm,j,f0,e7,a1,K,F,ut,e9,S,g0,B,J,high.eq,O];linarith only[h.q.hi,a7,high.w2,e7,K,a5];linarith only[e7,cm,high.eq,lm,a1,j,f0,a7,F,ut,e9,S,g0,B,J,ie,O];linarith only[a7,e7,a1,high.eq,j,f0,cm,lm,F,ut,e9,S,g0,B,J,ie,O]
   ·rcases se j O with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨D,I,J,V⟩|⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩|⟨D,I,J,V⟩|⟨D,I,J⟩|⟨D,I,J,_⟩|⟨D,I⟩;linarith only[D,O];linarith only[D,O];linarith only[D,O];linarith only[D,O];linarith only[D,O];linarith only[D,O];linarith only[D,O];linarith only[lm,e8,high.eq,j,f0,e7,cm,high.w2,high.w5,ut,e9,g2,g0,y7,I,uv,O]
    ·rcases (ujz.main7 extra O (by decide)) with ⟨D,I⟩
     ·linarith only[ge8,e7,lm,high.eq,j,f0,high.w5,cm,high.w2,e8,ut,e9,g2,g0,S,I,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[av,high.eq,e8,b5,high.w2,lm,la,e7,h.so,f0,ut,e9,g2,g0,y,y2,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[av,b5,e8,high.w2,lm,high.eq,la,e7,h.so,f0,ut,e9,g2,g0,y,y2,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[av,high.eq,e8,high.w2,b5,lm,la,e7,h.so,f0,ut,e9,g2,g0,y,y2,j]
theorem uBR1:MixRules62 .aux 128 ⟨577280,577280,-1786880,461260,432180,-893440,-116020,0,187225,1786880,0,158080,-398276,97812,25235,2104,5166⟩ 16302:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e7:=h.q.hc
  have e8:=h.q.hL
  have e9:=h.cz
  have g1:=h.q.hi
  have g2:=h.q.he.2
  have g3:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨N,U,a0,a9⟩|⟨N,U⟩|⟨N,U⟩|⟨N,U⟩|⟨N,U⟩
  ·rcases (ujz.zero0 mix N (by decide)) with ⟨D,I,J,V⟩|⟨D,I,J,V,b8⟩;linarith only[N,erz,ezr,e7,g3,un,e9,U,a0,a9,V];linarith only[N,erz,ezr,e7,g3,un,U,a0,a9,b8,V]
  ·rcases (ujz.zero1 mix N (by decide)) with ⟨D,I⟩|⟨D,I,J⟩;linarith only[g3,ezr,e7,erz,un,e9,e8,h.q.hX,U,I,N];linarith only[I,g3,ezr,e7,erz,un,e8,h.q.hX,U,J,N]
  ·rcases (ujz.zero2 mix N (by decide)) with ⟨D,I⟩
   ·linarith only[g3,ezr,e7,erz,un,e9,e8,h.q.hX,U,I,N]
  ·rcases (ujz.zero3 mix N (by decide)) with ⟨D,I⟩
   ·linarith only[g3,ezr,e7,erz,un,e9,e8,h.q.hX,U,I,N]
  ·rcases (ujz.zero4 mix N (by decide)) with ⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩
   ·obtain F|F:=h.byR74 15
    ·linarith only[kwz,F,h.q.hv.1,ez,N]
    ·rcases h.neg hz with K|⟨K,a5⟩
     ·rcases h.vCases with Q|⟨Q,a2,c7,c2,c5,c8⟩
      ·rcases h.uCases with W|⟨W,a3,b6,b7,c3⟩;rcases h.ucJ with ⟨l,a6⟩|⟨l,a6⟩|⟨l,a6,b1,b3⟩|⟨l,a6,b1,b3⟩|⟨l,a6,b1,b3⟩|⟨l,a6,b1,b3⟩|⟨l,a6,b1,b3⟩;obtain o|o:=h.byT74 0;linarith only[l,W,o];linarith only[o,h.so,F,Q,e7,h.b0,e9,e8,I,U,J,g2,D];obtain o|o:=ubS (ubj a) (by decide) 0;obtain a4|a4:=step53 r 32;linarith only[a4,F,Q,e7,h.q.hK,ut,e9,e8,I,U,J,N];linarith only[Q,g2,a4,ay,e7,a6,g1,ut,e9,e8,I,U,J,o,D];obtain a4|a4:=step53 k 0;obtain a8|a8:=step53 r 32;linarith only[F,a8,e7,kz,Q,ut,e9,e8,I,U,J,N];obtain b4|b4:=step53 e 0;linarith only[h.so,b4,a8,Q,e7,h.b0,ut,e9,e8,I,U,J,D];linarith only[a4,h.so,h.q.hv.1,a8,b4,h.b0,ez,D];linarith only[Q,ez,F,g1,e7,a4,ut,e9,e8,I,U,J,N];linarith only[ez,g1,h.so,a6,e7,h.b0,b1,Q,ut,e9,e8,I,U,J,N];linarith only[h.so,a6,e7,h.b0,b1,g2,ut,e9,e8,I,U,J,Q,N];linarith only[ez,g1,h.so,a6,e7,h.b0,b1,Q,ut,e9,e8,I,U,J,N];linarith only[g2,Q,h.so,a6,e7,h.b0,b1,ut,e9,e8,I,U,J,N];linarith only[g2,Q,h.so,a6,e7,h.b0,b1,ut,e9,e8,I,U,J,N];linarith only[g2,F,a3,e7,c3,Q,e9,e8,I,U,J,um,N]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
       linarith only[K,ut,g1,e7,h.b0,h.so,Q,ez,e9,e8,I,U,J,N]
     ·rcases h.vCases with Q|⟨Q,a2,c7,c2,c5,c8⟩
      ·linarith only[K,F,e7,g1,ut,Q,e9,e8,I,U,J,D]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv Q
       obtain W|W:=h.byR74 16;linarith only[Q,ve,a5,W,N];linarith only[ut,W,g1,e7,K,Q,e9,e8,I,U,J,D]
   ·linarith only[I,ez,kwz,e7,g1,kz,ut,g2,e8,h.q.hX,U,J,N]
   ·linarith only[g2,ez,kwz,e7,g1,kz,ut,e9,e8,h.q.hX,U,I,D]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e7:=h.cz
  have e8:=h.q.hL
  have e9:=h.q.hi
  have f0:=h.so
  have g0:=h.b0
  have g1:=h.q.hX
  have g2:=h.q.ha
  have g3:=h.q.he.1
  have g5:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨N,U⟩|⟨N,U⟩|⟨N,U,a0⟩|⟨N,U,a0⟩|⟨N,U⟩;rcases ucN mix hp with ⟨D,I⟩|⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩;rcases hf with F|F;linarith only[h.q.hK,F,ie,e9,f0,h.q.hc,g0,g5,ut,e7,e8,g1,U,I,hg];linarith only[N,F,ie,f0,g2,h.q.hc,g0,g3,e9,ut,e7,e8,g1,U,I,hg];rcases hf with F|F;linarith only[f0,D,ie,e9,h.q.hv.2,h.q.hc,g0,F,ut,e7,e8,g1,U,J,hg];linarith only[f0,N,ie,g3,h.q.hc,g0,av,F,h.pay.pole.1,un,e7,e8,g1,U,J,hg];linarith only[N,D];linarith only[N,D];rcases ucN mix hp with ⟨D,I⟩|⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩;linarith only[N,D];rcases hf with F|F;linarith only[f0,N,h.q.hv.2,e9,h.q.hc,g0,ie,F,ut,e7,e8,g1,U,J,hg];rcases h.far1 hg more N with K|K;obtain Q|Q:=h.byR74 70;obtain W|W:=step53 r 140;linarith only[h.q.hv.1,N,f0,g2,h.q.hv.2,g0,F,W,hg];rcases h.vCases with l|⟨l,a6,b1,b3,d2,d3⟩;linarith only[cm,N,W,h.q.hv.2,l,f0,g0,F,g2,ut,e7,e8,K,U,J,Q];linarith only[hg,N,g5,Q,b3,a6,F];rcases h.bucket hg with W|⟨W,a3⟩|⟨W,a3⟩|⟨W,a3⟩;linarith only[cm,N,ie,Q,W,g0,e9,g3,ut,e7,e8,K,U,J,f0];linarith only[e9,N,a3,g2,F,ie,g0,f0,g3,ut,e7,e8,K,U,J,W];linarith only[a3,g3,f0,g2,F,N,g0,ie,e9,ut,e7,e8,K,U,J,W];linarith only[N,g3,f0,g2,a3,F,g0,ie,e9,ut,e7,e8,K,U,J,W];linarith only[e9,N,cm,ie,g2,F,g0,f0,g3,ut,e7,e8,g1,U,J,K];linarith only[N,D];linarith only[N,D];rcases ucN mix hp with ⟨D,I⟩|⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩;linarith only[D,N];linarith only[I,N];linarith only[f0,ie,her,gr,g0,cm,e9,h.q.hc,ut,e7,I,g1,a0,J,N];linarith only[hw,ie,g5,her,gr,cm,e9,ut,e7,e8,g1,a0,I,D];rcases ucN mix hp with ⟨D,I⟩|⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩;linarith only[D,N];linarith only[I,N];linarith only[D,N];linarith only[hw,ie,g5,her,gr,ut,cm,e9,e7,e8,g1,a0,I,N];rcases ucN mix hp with ⟨D,I⟩|⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩;linarith only[D,N];linarith only[I,N];linarith only[D,N];linarith only[hw,ie,g5,her,gr,cm,e9,ut,e7,e8,g1,U,I,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e7:=h.so
  have e8:=h.b0
  have e9:=h.q.hi
  have f0:=h.cz
  have g0:=h.q.hc
  have g1:=h.q.he.1
  have g2:=h.q.ha
  have g3:=h.q.hv.2
  have g4:=h.q.hr
  have g5:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain j|j:=h.step hg
  ·specialize eqn2 j
   simp only[ubq,auxSpec] at eqn2
   specialize eqn j
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨O,S⟩|⟨O,S,B,s⟩|⟨O,S,B,s⟩|⟨O,S,B⟩;rcases eqn2 with ⟨D,I⟩|⟨D,I,J,V⟩|⟨D,I,J,V⟩|⟨D,I,J⟩;obtain F|F:=nu2;linarith only[hk,g1,e7,g2,F,g0,e8,ie,e9,ut,f0,D,hX,S,I,lmu2,hg];linarith only[e7,hk,g3,e9,F,g0,e8,ie,ut,f0,D,hX,S,I,lmu2,hg];obtain F|F:=nu2;linarith only[hk,g1,e7,g2,F,g0,e8,ie,e9,ut,f0,hg,D,S,V,xmu2,I];linarith only[e7,hk,g3,e9,F,g0,e8,ie,ut,f0,hg,D,S,V,xmu2,I];obtain F|F:=nu2;linarith only[hk,g1,e7,g2,D,g0,e8,ie,e9,ut,f0,hg,F,S,xmu2,lmu2,V];rcases nu with K|K;linarith only[e7,hk,g1,J,g0,e8,e9,ie,g5,g2,f0,hg,K,S,I,O,av,V];linarith only[e7,hk,g3,e9,J,g0,e8,ie,ut,f0,hg,S,I,O,K,V];obtain F|F:=nu2;linarith only[h.q.hK,g1,e7,g2,F,g0,e8,ie,e9,ut,f0,g4,cm,S,xmu2,lmu2,J];rcases nu with K|K;linarith only[e7,hk,g1,K,g0,e8,e9,ie,g5,g2,f0,I,hg,S,D,O,av,J];linarith only[e7,hk,g3,e9,g0,e8,ie,ut,f0,I,hg,S,D,O,K,J];rcases eqn2 with ⟨D,I⟩|⟨D,I,J,V⟩|⟨D,I,J,V⟩|⟨D,I,J⟩;obtain F|F:=nu2;linarith only[hk,g1,e7,g2,F,g0,e8,ie,e9,ut,f0,s,B,hg,I,D,S];linarith only[e7,hk,g3,e9,F,g0,e8,ie,ut,f0,s,B,hg,I,D,S];obtain F|F:=nu2;linarith only[hk,g1,e7,g2,F,g0,e8,ie,e9,ut,f0,s,D,hg,V,xmu2,S];linarith only[e7,hk,g3,e9,F,g0,e8,ie,ut,f0,s,D,hg,V,xmu2,S];obtain F|F:=nu2;linarith only[hk,g1,e7,g2,D,g0,e8,ie,e9,ut,f0,s,F,hg,xmu2,lmu2,V];rcases nu with K|K;linarith only[e7,hk,g1,J,g0,e8,e9,ie,g5,g2,f0,s,K,hg,S,O,av,V];linarith only[e7,hk,g3,e9,J,g0,e8,ie,ut,f0,s,hg,S,O,K,V];obtain F|F:=nu2;linarith only[h.q.hK,g1,e7,g2,F,g0,e8,ie,e9,ut,f0,g4,s,cm,xmu2,lmu2,J];rcases nu with K|K;linarith only[e7,hk,g1,K,g0,e8,e9,ie,g5,g2,f0,I,s,hg,D,O,av,J];linarith only[e7,hk,g3,e9,g0,e8,ie,ut,f0,I,s,hg,D,O,K,J];rcases eqn2 with ⟨D,I⟩|⟨D,I,J,V⟩|⟨D,I,J,V⟩|⟨D,I,J⟩;obtain F|F:=nu2;linarith only[hk,g1,e7,g2,B,g0,e8,ie,e9,ut,f0,hg,F,S,I,D,s];linarith only[e7,hk,g3,e9,B,g0,e8,ie,ut,f0,hg,F,S,I,D,s];obtain F|F:=nu2;linarith only[hk,g1,e7,g2,B,g0,e8,ie,e9,ut,f0,hg,F,S,V,D,s];linarith only[e7,hk,g3,e9,B,g0,e8,ie,ut,f0,hg,F,S,V,D,s];obtain F|F:=nu2;linarith only[hk,g1,e7,g2,D,g0,e8,ie,e9,ut,f0,hg,F,V,xmu2,lmu2,s];linarith only[e7,hk,g3,e9,D,g0,e8,ie,ut,f0,hg,F,V,xmu2,lmu2,s];linarith only[h.q.hK,g4,e8,re,ie,j,e9,e7,ut,f0,I,cm,D,s,J];rcases eqn2 with ⟨D,I⟩|⟨D,I,J,V⟩|⟨D,I,J,V⟩|⟨D,I,J⟩;obtain F|F:=nu2;linarith only[hk,g1,e7,g2,F,g0,e8,ie,e9,ut,f0,S,hg,O,I,D,B];linarith only[e7,hk,g3,e9,F,g0,e8,ie,ut,f0,S,hg,O,I,D,B];obtain F|F:=nu2;linarith only[hk,g1,e7,g2,F,g0,e8,ie,e9,ut,f0,S,hg,O,V,D,B];linarith only[e7,hk,g3,e9,F,g0,e8,ie,ut,f0,S,hg,O,V,D,B];obtain F|F:=nu2;linarith only[hk,g1,e7,g2,F,g0,e8,ie,e9,ut,f0,S,V,O,hg,D,B];linarith only[e7,hk,g3,e9,F,g0,e8,ie,ut,f0,S,V,O,hg,D,B];linarith only[h.q.hK,g4,e8,re,ie,j,e9,e7,ut,f0,S,cm,O,B,J]
  ·have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain D|D:=nu2;rcases nu with F|F;linarith only[hk,g1,e7,g2,D,e9,e8,ie,cm,ut,f0,y,g4,xmu2,y2,lmu2,F,j];linarith only[cm,hk,F,g1,D,e7,e8,e9,ie,g5,g2,f0,y,g4,lmu2,xmu2,y2,av,j];rcases nu with F|F;linarith only[cm,hk,D,g1,F,e7,e8,e9,ie,g5,g2,f0,g4,y2,lmu,y,xmu,av,j];rcases uca nuq2 with K|⟨K,a5⟩;linarith only[e7,hk,g3,e9,D,ie,e8,cm,ut,f0,y,y2,xmu2,K,lmu2,F,j];rcases h.bucket hg with Q|⟨Q,a2⟩|⟨Q,a2⟩|⟨Q,a2⟩;linarith only[Q,j];linarith only[e7,K,e9,y2,hk,e8,h.q.hs,ie,ut,f0,a5,a2,rv,xmu2,y,F,j];linarith only[e7,K,e9,a2,y2,e8,h.q.hs,ie,ut,f0,a5,hk,rv,xmu2,y,F,Q];linarith only[e7,K,e9,a2,y2,e8,h.q.hs,ie,ut,f0,a5,hk,rv,xmu2,y,F,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e7:=h.cz
  have e8:=h.q.hX
  have e9:=h.q.hi
  have f0:=h.b0
  have g0:=h.so
  have g1:=h.q.he.1
  have g2:=h.q.hL
  have g3:=h.q.hc
  have g4:=h.q.hv.1
  have g5:=h.q.ha
  have g6:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j|⟨j,b5⟩|⟨j,b5⟩|⟨j,b5⟩
  ·have extra:=mainY j
   simp only[Main,ubq,auxSpec] at extra
   specialize one j
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨O,S,B,s⟩|⟨O,S,B⟩|⟨O,S,B⟩|⟨O,S⟩|⟨O,S,B,s⟩|⟨O,S,B⟩|⟨O,S,B,_⟩|⟨O,S⟩
   ·linarith only[hw,high.eq,f0,h.q.hv.2,g4,g0,g5,O,hg]
   ·linarith only[g4,g5,h.q.hv.2,O,f0,hw,g0,high.eq,hg]
   ·rcases (ujz.main2 extra O (by decide)) with ⟨D,I,J⟩
    ·linarith only[hw,av,un,g6,ie,g0,g3,f0,g4,hg,high.eq,e7,S,e8,B,J,O]
   ·rcases (ujz.main3 extra O (by decide)) with ⟨D,I⟩
    ·linarith only[ie,high.eq,g0,g1,g3,f0,av,hg,g6,un,e7,g2,e8,S,I,O]
   ·rcases (ujz.main4 extra O (by decide)) with ⟨D,I,J,V⟩
    ·linarith only[f0,high.eq,g0,g1,g3,ie,V,av,g6,un,e7,S,B,s,hg,O]
   ·rcases (ujz.main5 extra O (by decide)) with ⟨D,I,J⟩
    ·obtain F|F:=step53 r 89;linarith only[g4,g0,F,g5,high.eq,g3,f0,hg,ie,ut,e7,g2,S,B,J,O];rcases h.vCases with K|⟨K,a5,c0,c1,b9,c4⟩;obtain Q|Q:=step53 k 83;obtain W|W:=step53 e 0;linarith only[W,f0,ie,F,g4,Q,g0,O];linarith only[W,K,j,f0,cm,F,g0,ut,e7,g2,S,B,J,O];linarith only[g1,e9,F,Q,j,K,cm,ut,e7,g2,S,B,J,O];linarith only[ie,high.eq,e9,g0,a5,g3,K,f0,hg,ut,e7,g2,S,B,J,O]
   ·rcases (ujz.main6 extra O (by decide)) with ⟨D,I,J,_⟩
    ·rcases h.ubv high with ⟨F,a1⟩|⟨F,a1,a7,b2⟩|⟨F,a1,a7,b2⟩|⟨F,a1,a7,b2,c9⟩|⟨F,a1,a7,b2,c9⟩;rcases h.vCases with K|⟨K,a5,c0,c1,b9,c4⟩;obtain Q|Q:=h.byT74 0;linarith only[uv,g1,high.eq,j,ie,cm,lm,Q,av,e7,S,e8,B,J,F,O];linarith only[g1,high.w2,lm,j,ie,cm,high.eq,Q,e9,e7,S,e8,B,J,O];linarith only[F,b9];obtain K|K:=h.byR74 42;linarith only[av,h.q.hv.2,a1,lm,g3,hg,h.q.he.2,g6,un,e7,S,e8,B,J,K,O];rcases h.vCases with Q|⟨Q,a2,c7,c2,c5,c8⟩;linarith only[high.eq,Q,g1,e9,j,a1,cm,ut,e7,S,e8,B,J,K,O];linarith only[high.eq,high.w2,Q,e9,j,ie,cm,ut,e7,S,e8,B,J,a2,O];rcases h.vCases with K|⟨K,a5,c0,c1,b9,c4⟩;linarith only[cm,g5,lm,j,e9,a1,K,ut,e7,S,e8,B,J,high.eq,O];linarith only[e9,a7,high.w2,h.q.he.2,K,a5];rcases h.vCases with K|⟨K,a5,c0,c1,b9,c4⟩;obtain Q|Q:=ubS (ubj a) (by decide) 0;linarith only[g4,high.eq,lm,a1,Q,ay,ie];obtain W|W:=step53 k 106;linarith only[h.q.he.2,cm,ya,lm,W,j,Q,high.eq,ut,e7,S,e8,B,J,ie,O];linarith only[g1,hg,a1,K,e9,g3,high.eq,W,ut,e7,S,e8,B,J,O];linarith only[K,high.w2,a1,ie,a5];rcases h.vCases with K|⟨K,a5,c0,c1,b9,c4⟩;obtain Q|Q:=ubS (ubj a) (by decide) 0;linarith only[g4,a1,ay,high.eq,lm,ie,Q];obtain W|W:=step53 k 106;linarith only[h.q.he.2,W,lm,high.eq,j,cm,ya,Q,ut,e7,S,e8,B,J,ie,O];linarith only[W,high.eq,ie,a1,O,g3,K,ut,e7,S,e8,B,J,e9,hg];linarith only[a1,K,high.w2,ie,a5]
   ·rcases se j O with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨D,I,J,V⟩|⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩|⟨D,I,J,V⟩|⟨D,I,J⟩|⟨D,I,J,_⟩|⟨D,I⟩;linarith only[D,O];linarith only[D,O];linarith only[D,O];linarith only[D,O];linarith only[D,O];linarith only[D,O];linarith only[D,O];linarith only[e9,lm,high.eq,ie,j,g1,cm,high.w2,ut,e7,g2,e8,y7,I,O]
    ·rcases (ujz.main7 extra O (by decide)) with ⟨D,I⟩
     ·linarith only[ge8,high.eq,lm,e9,ie,j,g1,cm,high.w2,ut,e7,g2,e8,S,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[e9,high.eq,g1,b5,g5,lm,f0,ie,g0,ut,e7,g2,e8,y,y2,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[e9,b5,g1,g5,lm,high.eq,f0,ie,g0,ut,e7,g2,e8,y,y2,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[e9,high.eq,g1,g5,b5,lm,f0,ie,g0,ut,e7,g2,e8,y,y2,j]
theorem uBR2:MixRules62 .aux 128 ⟨618240,618240,-1851520,490580,435180,-925760,-127660,0,160995,0,0,153760,-394472,87924,24125,7748,6102⟩ 14654:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e7:=h.q.hc
  have e8:=h.q.hL
  have e9:=h.cz
  have g1:=h.q.he.2
  have g2:=h.q.hi
  have g3:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨N,U,a0,a9⟩|⟨N,U⟩|⟨N,U⟩|⟨N,U⟩|⟨N,U⟩
  ·rcases (ujz.zero0 mix N (by decide)) with ⟨D,I,J,V⟩|⟨D,I,J,V,b8⟩;linarith only[N,erz,ezr,e7,g3,un,e9,U,a0,a9,V];linarith only[N,erz,ezr,e7,g3,un,U,a0,a9,b8,V]
  ·rcases (ujz.zero1 mix N (by decide)) with ⟨D,I⟩|⟨D,I,J⟩;linarith only[g3,ezr,e7,erz,un,e9,e8,h.q.hX,U,I,N];linarith only[I,g3,ezr,e7,erz,un,e8,h.q.hX,U,J,N]
  ·rcases (ujz.zero2 mix N (by decide)) with ⟨D,I⟩
   ·linarith only[g3,ezr,e7,erz,un,e9,e8,h.q.hX,U,I,N]
  ·rcases (ujz.zero3 mix N (by decide)) with ⟨D,I⟩
   ·linarith only[g3,ezr,e7,erz,un,e9,e8,h.q.hX,U,I,N]
  ·rcases (ujz.zero4 mix N (by decide)) with ⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩
   ·obtain F|F:=h.byR74 15
    ·linarith only[kwz,F,h.q.hv.1,ez,N]
    ·rcases h.vCases with K|⟨K,a5,c0,c1,b9,c4⟩
     ·rcases h.uCases with Q|⟨Q,a2,c7,c2,c5⟩;rcases h.ucJ with ⟨W,a3⟩|⟨W,a3⟩|⟨W,a3,b6,b7⟩|⟨W,a3,b6,b7⟩|⟨W,a3,b6,b7⟩|⟨W,a3,b6,b7⟩|⟨W,a3,b6,b7⟩;obtain l|l:=h.byT74 0;linarith only[W,Q,l];linarith only[l,h.so,F,K,e7,h.b0,e9,e8,I,U,J,g1,D];obtain l|l:=ubS (ubj a) (by decide) 0;obtain o|o:=step53 r 32;linarith only[o,F,K,e7,h.q.hK,ut,e9,e8,I,U,J,N];linarith only[K,g1,o,ay,e7,a3,g2,ut,e9,e8,I,U,J,l,D];obtain o|o:=step53 k 0;obtain a4|a4:=step53 r 32;linarith only[F,a4,e7,kz,K,ut,e9,e8,I,U,J,N];obtain a8|a8:=step53 e 0;linarith only[h.so,a8,a4,K,e7,h.b0,ut,e9,e8,I,U,J,D];linarith only[o,h.so,h.q.hv.1,a4,a8,h.b0,ez,D];linarith only[K,ez,F,g2,e7,o,ut,e9,e8,I,U,J,N];linarith only[ez,g2,h.so,a3,e7,h.b0,b6,K,ut,e9,e8,I,U,J,N];linarith only[h.so,a3,e7,h.b0,b6,g1,ut,e9,e8,I,U,J,K,N];linarith only[ez,g2,h.so,a3,e7,h.b0,b6,K,ut,e9,e8,I,U,J,N];linarith only[g1,K,h.so,a3,e7,h.b0,b6,ut,e9,e8,I,U,J,N];linarith only[g1,K,h.so,a3,e7,h.b0,b6,ut,e9,e8,I,U,J,N];linarith only[g1,F,a2,e7,c5,K,e9,e8,I,U,J,um,N]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv K
      rcases h.neg hz with Q|⟨Q,a2⟩;linarith only[Q,ut,g2,e7,h.b0,h.so,K,ez,e9,e8,I,U,J,N];obtain W|W:=h.byR74 16;linarith only[K,ve,a2,W,N];linarith only[ut,W,g2,e7,Q,K,e9,e8,I,U,J,D]
   ·linarith only[I,ez,kwz,e7,g2,kz,ut,g1,e8,h.q.hX,U,J,N]
   ·linarith only[g1,ez,kwz,e7,g2,kz,ut,e9,e8,h.q.hX,U,I,D]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e7:=h.q.he.2
  have e8:=h.cz
  have e9:=h.b0
  have f0:=h.so
  have g0:=h.q.hX
  have g1:=h.q.hv.2
  have g2:=h.q.hL
  have g3:=h.q.hi
  have g4:=h.pay.pole.1
  have g6:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨N,U⟩|⟨N,U⟩|⟨N,U,a0⟩|⟨N,U,a0⟩|⟨N,U⟩
  ·rcases ucN mix hp with ⟨D,I⟩|⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩;rcases hf with F|F;linarith only[h.q.hK,F,e7,g3,f0,h.q.hc,e9,g1,ut,e8,g2,g0,U,I,hg];linarith only[N,F,e7,f0,h.q.hc,e9,g1,av,g4,un,e8,g2,g0,U,I,hg];rcases hf with F|F;linarith only[f0,D,e7,g3,g1,h.q.hc,e9,F,ut,e8,g2,g0,U,J,hg];linarith only[f0,N,e7,g1,h.q.hc,e9,av,F,g4,un,e8,g2,g0,U,J,hg];linarith only[N,D];linarith only[N,D]
  ·rcases ucN mix hp with ⟨D,I⟩|⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩;linarith only[N,D];rcases hf with F|F;linarith only[f0,N,g1,g3,h.q.hc,e9,e7,F,ut,e8,g2,g0,U,J,hg];rcases h.far1 hg more N with K|K;obtain Q|Q:=h.byR74 70;rcases h.vCases with W|⟨W,a3,b6,b7,c3,d0⟩;obtain l|l:=h.byR74 69;linarith only[f0,N,e7,h.q.ha,g1,e9,l,F,g6,hg];rcases h.bucket hg with o|⟨o,c6⟩|⟨o,c6⟩|⟨o,c6⟩;rcases h.uCases with a4|⟨a4,e4,e0,e5,e6⟩;obtain a8|a8:=step53 k 57;obtain b4|b4:=step53 k 56;linarith only[N,b4,f0,g6,e9,ie,g1,l];obtain d1|d1:=step53 i 0;linarith only[hg,N,a8,d1,h.q.ha,f0,e9,g6,F];linarith only[cm,N,d1,ie,o,e7,ut,e8,g2,K,U,J,b4,l];linarith only[cm,N,g3,e7,ut,o,a8,W,e8,g2,K,U,J,l];linarith only[hg,N,e0,g6,f0,e9,e7,F,Q,g1];linarith only[gr,Q,e7,o];linarith only[gr,e7,Q,o];linarith only[gr,e7,Q,o];linarith only[b7,N,e7,a3,F,Q,hg];rcases h.bucket hg with W|⟨W,a3⟩|⟨W,a3⟩|⟨W,a3⟩;rcases h.vCases with l|⟨l,a6,b1,b3,d2,d3⟩;linarith only[cm,N,e7,ut,W,e9,f0,l,e8,g2,K,U,J,Q];obtain o|o:=step53 k 59;linarith only[b3,N,o,l,g3,ie,Q];linarith only[g3,N,g1,cm,W,e7,o,ut,e8,g2,K,U,J,Q];linarith only[av,N,a3,F,e7,e9,f0,g1,g4,un,e8,g2,K,U,J,W];linarith only[a3,g1,f0,F,N,e9,e7,av,g4,un,e8,g2,K,U,J,W];linarith only[N,g1,f0,a3,F,e9,e7,av,g4,un,e8,g2,K,U,J,W];linarith only[av,N,cm,e7,F,e9,f0,g1,g4,un,e8,g2,g0,U,J,K];linarith only[N,D];linarith only[N,D]
  ·rcases ucN mix hp with ⟨D,I⟩|⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩;linarith only[D,N];linarith only[I,N];rcases hf with F|F;linarith only[f0,F,e7,g3,h.q.hc,e9,hg,g1,ut,e8,I,g0,a0,J,N];obtain K|K:=step53 r 129;rcases h.vCases with Q|⟨Q,a2,c7,c2,c5,c8⟩;rcases h.bucket hg with W|⟨W,a3⟩|⟨W,a3⟩|⟨W,a3⟩;obtain l|l:=step53 k 64;rcases h.uCases with o|⟨o,c6,d4,d7,d8⟩;obtain a4|a4:=ubS (ubj a) (by decide) 0;obtain a8|a8:=step53 i 0;linarith only[her,e9,ef,a8,W,cm,Q,l,ut,e8,I,g0,a0,J,N];linarith only[e7,Q,hw,her,a8,W,cm,ut,e8,I,g0,a0,J,N];obtain a8|a8:=step53 i 0;linarith only[a4,g6,F,a8,l,e9,hg,f0,ya,N];linarith only[cm,Q,her,a8,W,hw,ut,e8,I,g0,a0,J,e7,N];linarith only[F,d4,hw,hg,K];linarith only[Q,her,g3,W,e7,cm,l,ut,e8,I,g0,a0,J,D];linarith only[W,gr,K];linarith only[gr,K,W];linarith only[gr,K,W];linarith only[F,c2,a2,hg,K,D];rcases h.bucket hg with Q|⟨Q,a2⟩|⟨Q,a2⟩|⟨Q,a2⟩;rcases h.vCases with W|⟨W,a3,b6,b7,c3,d0⟩;linarith only[cm,e7,W,Q,e9,ef,K,ut,e8,I,g0,a0,J,N];obtain l|l:=h.byR74 64;linarith only[l,e7,K];obtain o|o:=step53 k 66;linarith only[ie,g3,o,b7,l,W,N];linarith only[e7,cm,ie,o,Q,l,g3,ut,e8,I,g0,a0,J,D];linarith only[Q,f0,av,a2,g1,e9,e7,F,g4,un,e8,I,g0,a0,J,D];linarith only[F,a2,g1,D,f0,e9,av,e7,g4,un,e8,I,g0,a0,J,Q];linarith only[av,D,e7,a2,F,e9,f0,g1,g4,un,e8,I,g0,a0,J,Q];linarith only[hw,ie,e7,her,gr,cm,g3,ut,e8,g2,g0,a0,I,D]
  ·rcases ucN mix hp with ⟨D,I⟩|⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩;linarith only[D,N];linarith only[I,N];linarith only[D,N];linarith only[hw,ie,e7,her,gr,ut,cm,g3,e8,g2,g0,a0,I,N]
  ·rcases ucN mix hp with ⟨D,I⟩|⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩;linarith only[D,N];linarith only[I,N];linarith only[D,N];linarith only[hw,ie,e7,her,gr,cm,g3,ut,e8,g2,g0,U,I,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e7:=h.q.he.2
  have e8:=h.cz
  have e9:=h.so
  have f0:=h.b0
  have g0:=h.q.hv.2
  have g1:=h.q.hc
  have g2:=h.q.hi
  have g3:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain j|j:=h.step hg
  ·specialize eqn2 j
   simp only[ubq,auxSpec] at eqn2
   specialize eqn j
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨O,S⟩|⟨O,S,B,s⟩|⟨O,S,B,s⟩|⟨O,S,B⟩
   ·rcases eqn2 with ⟨D,I⟩|⟨D,I,J,V⟩|⟨D,I,J,V⟩|⟨D,I,J⟩;obtain F|F:=nu2;linarith only[hk,g0,e9,F,g1,f0,e7,av,g3,un,e8,D,hX,S,I,lmu2,hg];linarith only[e9,hk,g0,g2,F,g1,f0,e7,ut,e8,D,hX,S,I,lmu2,hg];obtain F|F:=nu2;linarith only[hk,g0,e9,F,g1,f0,e7,av,g3,un,e8,hg,D,S,V,xmu2,I];linarith only[e9,hk,g0,g2,F,g1,f0,e7,ut,e8,hg,D,S,V,xmu2,I];obtain F|F:=nu2;linarith only[hk,g0,e9,D,g1,f0,e7,av,g3,un,e8,hg,F,S,xmu2,lmu2,V];rcases nu with K|K;linarith only[e9,hk,g0,J,g1,f0,e7,g3,un,e8,hg,K,S,I,O,av,V];linarith only[e9,hk,g0,g2,J,g1,f0,e7,ut,e8,hg,S,I,O,K,V];obtain F|F:=nu2;linarith only[hk,g0,e9,rv,F,g1,f0,e7,av,g3,un,e8,cm,S,xmu2,lmu2,J];rcases nu with K|K;linarith only[e9,hk,g0,K,g1,f0,e7,g3,un,e8,I,hg,S,D,O,av,J];linarith only[e9,hk,g0,g2,g1,f0,e7,ut,e8,I,hg,S,D,O,K,J]
   ·rcases eqn2 with ⟨D,I⟩|⟨D,I,J,V⟩|⟨D,I,J,V⟩|⟨D,I,J⟩;obtain F|F:=nu2;linarith only[hk,g0,e9,F,g1,f0,e7,av,g3,un,e8,s,B,hg,I,D,S];linarith only[e9,hk,g0,g2,F,g1,f0,e7,ut,e8,s,B,hg,I,D,S];obtain F|F:=nu2;linarith only[hk,g0,e9,F,g1,f0,e7,av,g3,un,e8,s,D,hg,V,xmu2,S];linarith only[e9,hk,g0,g2,F,g1,f0,e7,ut,e8,s,D,hg,V,xmu2,S];obtain F|F:=nu2;linarith only[hk,g0,e9,D,g1,f0,e7,av,g3,un,e8,s,F,hg,xmu2,lmu2,V];rcases nu with K|K;linarith only[e9,hk,g0,J,g1,f0,e7,g3,un,e8,s,K,hg,S,O,av,V];linarith only[e9,hk,g0,g2,J,g1,f0,e7,ut,e8,s,hg,S,O,K,V];obtain F|F:=nu2;linarith only[hk,g0,e9,rv,F,g1,f0,e7,av,g3,un,e8,s,cm,xmu2,lmu2,J];rcases nu with K|K;linarith only[e9,hk,g0,K,g1,f0,e7,g3,un,e8,I,s,hg,D,O,av,J];linarith only[e9,hk,g0,g2,g1,f0,e7,ut,e8,I,s,hg,D,O,K,J]
   ·rcases eqn2 with ⟨D,I⟩|⟨D,I,J,V⟩|⟨D,I,J,V⟩|⟨D,I,J⟩;obtain F|F:=nu2;linarith only[hk,g0,e9,B,g1,f0,e7,av,g3,un,e8,hg,F,S,I,D,s];linarith only[e9,hk,g0,g2,B,g1,f0,e7,ut,e8,hg,F,S,I,D,s];obtain F|F:=nu2;linarith only[hk,g0,e9,B,g1,f0,e7,av,g3,un,e8,hg,F,S,V,D,s];linarith only[e9,hk,g0,g2,B,g1,f0,e7,ut,e8,hg,F,S,V,D,s];obtain F|F:=nu2;linarith only[hk,g0,e9,D,g1,f0,e7,av,g3,un,e8,hg,F,V,xmu2,lmu2,s];linarith only[e9,hk,g0,g2,D,g1,f0,e7,ut,e8,hg,F,V,xmu2,lmu2,s];obtain F|F:=nu2;linarith only[hk,g0,e9,rv,F,g1,f0,e7,av,g3,un,e8,cm,xmu2,s,lmu2,J];rcases nu with K|K;linarith only[e9,hk,g0,K,g1,f0,e7,g3,un,e8,I,hg,D,s,O,av,J];linarith only[e9,hk,g0,g2,g1,f0,e7,ut,e8,I,hg,D,s,O,K,J]
   ·rcases eqn2 with ⟨D,I⟩|⟨D,I,J,V⟩|⟨D,I,J,V⟩|⟨D,I,J⟩
    ·obtain F|F:=nu2;linarith only[hk,g0,e9,F,g1,f0,e7,av,g3,un,e8,S,hg,O,I,D,B];linarith only[e9,hk,g0,g2,F,g1,f0,e7,ut,e8,S,hg,O,I,D,B]
    ·obtain F|F:=nu2;linarith only[hk,g0,e9,F,g1,f0,e7,av,g3,un,e8,S,hg,O,V,D,B];linarith only[e9,hk,g0,g2,F,g1,f0,e7,ut,e8,S,hg,O,V,D,B]
    ·obtain F|F:=nu2;linarith only[hk,g0,e9,F,g1,f0,e7,av,g3,un,e8,S,V,O,hg,D,B];linarith only[e9,hk,g0,g2,F,g1,f0,e7,ut,e8,S,V,O,hg,D,B]
    ·obtain F|F:=nu2
     ·linarith only[hk,g0,e9,rv,F,g1,f0,e7,av,g3,un,e8,cm,xmu2,B,lmu2,J]
     ·rcases nu with K|K
      ·linarith only[e9,hk,g0,K,g1,f0,e7,g3,un,e8,rv,cm,xmu,B,lmu,av,J]
      ·rcases uca nuq2 with Q|⟨Q,a2⟩
       ·linarith only[e9,hk,g0,g2,F,j,f0,e7,ut,e8,S,cm,O,B,Q,J]
       ·rcases h.vCases with W|⟨W,a3,b6,b7,c3,d0⟩
        ·rcases uca nuq with l|⟨l,a6⟩;linarith only[e9,g0,W,hk,j,f0,e7,ut,e8,S,cm,O,B,l,K,J];obtain o|o:=step53 k 0;obtain a4|a4:=step53 i 0;linarith only[re,h.q.hv.1,a4,hk,j,f0,e9,ut,e8,S,cm,O,B,o,J];obtain a8|a8:=step53 k (-1);linarith only[hk,re,g0,ie,f0,a8,e9,h.q.hv.1];linarith only[a8,re,ie,j,hk,ut,e8,S,cm,O,B,a4,e7,J];linarith only[hk,re,W,j,g2,ut,e8,S,cm,O,B,o,e7,J]
        ·have vr:=hv W
         rcases uca nuq with l|⟨l,a6⟩;linarith only[e9,g0,hk,j,f0,g2,e7,ut,e8,S,cm,O,B,l,K,J];obtain o|o:=h.byR74 0;linarith only[vr,e7,o];obtain a4|a4:=step53 k 2;linarith only[b7,o,a4,g2,ie,hk,W];linarith only[o,e7,j,hk,W,g2,e8,S,cm,O,B,a4,ut,J]
  ·have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain D|D:=nu2
   ·rcases nu with F|F;linarith only[hk,g0,e9,D,av,f0,e7,cm,g3,un,e8,y,hX,xmu2,y2,lmu2,F,j];linarith only[cm,hk,g0,F,D,e9,f0,g2,e7,g3,un,e8,y,rv,lmu2,xmu2,y2,av,j]
   ·rcases nu with F|F
    ·linarith only[cm,hk,g0,D,F,e9,f0,g2,e7,g3,un,e8,rv,y2,lmu,y,xmu,av,j]
    ·rcases uca nuq2 with K|⟨K,a5⟩
     ·linarith only[e9,hk,g0,g2,D,e7,f0,cm,ut,e8,y,y2,xmu2,K,lmu2,F,j]
     ·rcases h.bucket hg with Q|⟨Q,a2⟩|⟨Q,a2⟩|⟨Q,a2⟩
      ·linarith only[Q,j]
      ·linarith only[e9,K,g0,g2,y2,hk,f0,e7,ut,e8,a5,a2,rv,xmu2,y,F,j]
      ·rcases uca nuq with W|⟨W,a3⟩
       ·linarith only[e9,K,g0,g2,a2,y2,f0,e7,ut,e8,a5,hk,W,xmu2,y,F,Q]
       ·rcases h.vCases with l|⟨l,a6,b1,b3,d2,d3⟩
        ·obtain o|o:=step53 k (-1);linarith only[g0,re,h.q.hv.1,f0,e9,hk,o,ie];obtain a4|a4:=step53 i 0;obtain a8|a8:=step53 k 0;linarith only[K,re,h.q.hv.1,a4,a3,y2,f0,e9,a8,ut,e8,a5,a2,xmu2,y,hk,Q];linarith only[hk,K,re,l,a3,y2,g2,ut,e8,a5,a8,a2,xmu2,y,e7,Q];linarith only[K,re,o,a3,y2,e7,hk,ut,e8,a5,a4,a2,xmu2,y,ie,Q]
        ·have vr:=hv l
         obtain o|o:=h.byR74 0;linarith only[vr,e7,o];obtain a4|a4:=step53 k 2;linarith only[b3,o,a4,g2,ie,hk,l];linarith only[K,o,e7,a3,y2,hk,l,g2,e8,a5,a4,a2,xmu2,y,ut,Q]
      ·linarith only[e9,K,g0,g2,a2,y2,f0,e7,ut,e8,a5,hk,rv,xmu2,y,F,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e7:=h.q.he.2
  have e8:=h.q.hv.2
  have e9:=h.cz
  have f0:=h.q.hX
  have g2:=h.q.hL
  have g3:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j|⟨j,b5⟩|⟨j,b5⟩|⟨j,b5⟩
  ·have extra:=mainY j
   simp only[Main,ubq,auxSpec] at extra
   specialize one j
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨O,S,B,s⟩|⟨O,S,B⟩|⟨O,S,B⟩|⟨O,S⟩|⟨O,S,B,s⟩|⟨O,S,B⟩|⟨O,S,B,_⟩|⟨O,S⟩
   ·linarith only[hw,high.eq,h.b0,e8,h.q.hv.1,h.so,h.q.ha,O,hg]
   ·linarith only[h.q.hv.1,h.q.ha,e8,O,h.b0,hw,h.so,high.eq,hg]
   ·rcases (ujz.main2 extra O (by decide)) with ⟨D,I,J⟩
    ·rcases h.vCases with F|⟨F,a1,a7,b2,c9,d6⟩;obtain K|K:=step53 r 127;linarith only[h.so,h.q.hv.1,e8,h.b0,h.q.ha,hg,K,high.eq,O];obtain Q|Q:=h.byR74 63;linarith only[Q,e7,K];linarith only[h.q.hv.1,h.so,ie,h.b0,Q,hw,e8,O];linarith only[b2,a1,hg,high.eq,hw,O]
   ·rcases (ujz.main3 extra O (by decide)) with ⟨D,I⟩
    ·linarith only[e7,high.eq,h.so,e8,h.q.hc,h.b0,av,hg,g3,un,e9,g2,f0,S,I,O]
   ·rcases (ujz.main4 extra O (by decide)) with ⟨D,I,J,V⟩
    ·linarith only[h.b0,high.eq,h.so,e8,h.q.hc,e7,V,av,g3,un,e9,S,B,s,hg,O]
   ·rcases (ujz.main5 extra O (by decide)) with ⟨D,I,J⟩
    ·linarith only[h.so,av,e8,high.eq,h.q.hc,h.b0,hg,e7,g3,un,e9,g2,S,B,J,O]
   ·rcases (ujz.main6 extra O (by decide)) with ⟨D,I,J,_⟩
    ·rcases h.ubv high with ⟨F,a1⟩|⟨F,a1,a7,b2⟩|⟨F,a1,a7,b2⟩|⟨F,a1,a7,b2,c9⟩|⟨F,a1,a7,b2,c9⟩;rcases h.vCases with K|⟨K,a5,c0,c1,b9,c4⟩;linarith only[av,e8,high.w2,lm,j,e7,cm,high.eq,F,K,e9,S,f0,B,J,O];linarith only[F,b9];rcases h.vCases with K|⟨K,a5,c0,c1,b9,c4⟩;linarith only[e8,K,h.q.ha,lm,high.eq,j,cm,e7,ut,e9,S,f0,B,J,O];linarith only[K,high.w2,h.q.hi,high.eq,j,cm,e7,ut,e9,S,f0,B,J,a5,O];rcases h.vCases with K|⟨K,a5,c0,c1,b9,c4⟩;linarith only[cm,h.q.ha,lm,j,e7,a1,K,ut,e9,S,f0,B,J,high.eq,O];linarith only[h.q.hi,a7,high.w2,e7,K,a5];linarith only[e7,cm,high.eq,lm,a1,j,a7,ut,e9,S,f0,B,J,ie,O];linarith only[a7,e7,a1,high.eq,j,cm,lm,ut,e9,S,f0,B,J,ie,O]
   ·rcases se j O with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨D,I,J,V⟩|⟨D,I,J⟩|⟨D,I,J⟩|⟨D,I⟩|⟨D,I,J,V⟩|⟨D,I,J⟩|⟨D,I,J,_⟩|⟨D,I⟩;linarith only[D,O];linarith only[D,O];linarith only[D,O];linarith only[D,O];linarith only[D,O];linarith only[D,O];linarith only[D,O];linarith only[h.q.hi,e8,e7,j,high.w5,cm,high.w2,ut,e9,g2,f0,y7,I,O]
    ·rcases (ujz.main7 extra O (by decide)) with ⟨D,I⟩
     ·linarith only[ge8,e7,e8,h.q.hi,j,high.w5,cm,high.w2,ut,e9,g2,f0,S,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[av,high.eq,e8,b5,high.w2,h.b0,e7,h.so,g3,un,e9,g2,f0,y,y2,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[av,b5,e8,high.w2,high.eq,h.b0,e7,h.so,g3,un,e9,g2,f0,y,y2,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[av,high.eq,e8,high.w2,b5,h.b0,e7,h.so,g3,un,e9,g2,f0,y,y2,j]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
