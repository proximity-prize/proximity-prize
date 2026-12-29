import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85AlignCore85
import ProximityPrize.SubmissionBinaryLower.Rates85CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uiD
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem uBX0:MixRules62 .aux 256 ⟨358362232,250819430,-349537901,114112800,172759064,-286855864,-17355980,0,37665050,5000,5835646,14378479,-152724508,23005404,11664559,11847343,1446332⟩ 3834217:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d6:=h.q.hc
  have d7:=h.q.hL
  have d8:=h.bi
  have d9:=h.cz
  have e0:=h.q.hX
  have e1:=h.q.hv.1
  have e2:=h.q.hr
  have e3:=h.q.hv.2
  have e4:=h.pay.pole.1
  have e5:=h.q.hi
  have e6:=h.q.he.1
  have e7:=h.q.he.2
  have e8:=h.so
  have e9:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨F,Q,a9,c4⟩|⟨F,Q⟩|⟨F,Q⟩|⟨F,Q⟩|⟨F,Q⟩
  ·rcases uqn (mix) F (by decide) with ⟨K,V,a0,a5⟩|⟨K,V,a0,a5,b7⟩;linarith only[d6,e5,d8,e8,d9,e9,e4,un,ue,ezr,erz,F,Q,a9,c4,a5];linarith only[d6,e5,d8,e8,e9,e4,un,ue,ezr,erz,F,Q,a9,c4,a5,b7]
  ·rcases h.noGPay with K|⟨K,V⟩|K
   ·linarith only[e6,e1,e3,h.b0,e8,az,hz.hw,F,K]
   ·rcases h.cash67 with D|⟨D,S⟩;linarith only[K,D];rcases uhz (mix) F (by decide) with ⟨J,N⟩|⟨J,N,a3⟩;linarith only[d6,d7,e0,e1,e3,e2,d8,d9,h.pay.floor,ezr,erz,az,hz.hw,F,Q,S,N];linarith only[d6,d7,e0,e1,e3,e2,d8,h.pay.floor,ezr,erz,az,hz.hw,F,Q,S,N,a3]
   ·rcases h.ucJ with ⟨D,S⟩|⟨D,S⟩|⟨D,S,l,o⟩|⟨D,S,l,o⟩|⟨D,S,l,o⟩|⟨D,S,l,o⟩|⟨D,S,l,o⟩;rcases h.cash67 with J|⟨J,N⟩;linarith only[D,J];rcases uhz (mix) F (by decide) with ⟨I,W⟩|⟨I,W,a6⟩;linarith only[d6,d7,e0,e1,e3,e2,d8,d9,ezr,erz,az,hz.hw,F,Q,K,N,W];linarith only[d6,d7,e0,e1,e3,e2,d8,ezr,erz,az,hz.hw,F,Q,K,N,W,a6];rcases uhz (mix) F (by decide) with ⟨J,N⟩|⟨J,N,a3⟩;linarith only[d6,d7,e0,e7,e5,d8,d9,h.limit,e4,un,ez,ezr,F,Q,K,S,N];linarith only[d6,d7,e0,e7,e5,d8,h.limit,e4,un,ez,ezr,F,Q,K,S,N,a3];rcases uhz (mix) F (by decide) with ⟨J,N⟩|⟨J,N,a3⟩;rcases h.ucM with I|I|I|I|⟨I,W⟩|I|I|I;linarith only[D,I];linarith only[S,I];linarith only[d6,d7,e0,e1,e2,d8,d9,ut,ez,erz,F,Q,D,l,o,N,I];linarith only[d6,d7,e0,e6,e1,e3,e2,d8,d9,h.limit,ut,erz,F,Q,D,N,I];linarith only[d6,d7,e0,e1,e3,d8,d9,h.limit,e4,un,ezr,erz,hz.hw,F,Q,N,W];linarith only[d6,d7,e0,e6,e1,e3,e2,d8,d9,ut,erz,F,Q,D,l,N,I];linarith only[d6,d7,e0,e6,e1,e3,e2,d8,d9,h.limit,ut,erz,F,Q,D,N,I];linarith only[d6,d7,e0,e6,e1,e3,e2,d8,d9,h.limit,ut,erz,F,Q,D,N,I];linarith only[d6,d7,e0,e6,e1,e3,e2,d8,h.limit,ut,erz,F,Q,D,o,N,a3];rcases uhz (mix) F (by decide) with ⟨J,N⟩|⟨J,N,a3⟩;rcases h.zero66 with I|I|I|I;linarith only[D,I];linarith only[S,I];rcases h.ucM with O|O|O|O|⟨O,a4⟩|O|O|O;linarith only[D,O];linarith only[S,O];linarith only[d6,d7,e0,e5,e2,d8,d9,e4,un,ezr,erz,F,Q,o,N,I,O];linarith only[d6,d7,e0,e6,e3,d8,d9,h.limit,ut,ezr,erz,hz.hw,F,Q,D,N,O];linarith only[d6,d7,e0,e3,e2,d8,d9,h.limit,e4,un,ezr,erz,F,Q,N,I,O];linarith only[d6,d7,e0,e1,e3,e2,d8,d9,ut,erz,F,Q,D,o,N,I,O];linarith only[d6,d7,e0,e6,e1,e3,e2,d8,d9,h.limit,ut,erz,F,Q,D,N,O];linarith only[d6,d7,e0,e6,e1,e3,e2,d8,d9,h.limit,ut,erz,F,Q,D,N,O];linarith only[d6,d7,e0,e7,e5,e1,d8,d9,e4,un,ezr,erz,F,Q,o,N,I];linarith only[d6,d7,e0,e7,e1,d8,h.limit,e4,un,ez,ezr,erz,F,Q,o,N,a3];rcases uhz (mix) F (by decide) with ⟨J,N⟩|⟨J,N,a3⟩;linarith only[d6,d7,e0,e1,e3,e2,d8,d9,ut,ez,erz,F,Q,D,l,o,N];linarith only[d6,d7,e0,e1,e3,e2,d8,ut,ez,erz,F,Q,D,l,o,N,a3];rcases uhz (mix) F (by decide) with ⟨J,N⟩|⟨J,N,a3⟩;rcases h.ufO D S with ⟨I,alignedPay⟩|⟨⟨I,W⟩,alignedPay⟩|⟨I,alignedPay⟩|⟨I,alignedPay⟩|⟨I,alignedPay⟩;rcases alignedPay with O|O;linarith only[d6,d7,e0,e6,e1,e2,d8,d9,ut,erz,F,Q,D,o,N,I,O];linarith only[d6,d7,e0,e6,e1,e2,d8,d9,h.limit,ut,ez,erz,F,Q,D,N,O];rcases alignedPay with O|⟨O,a4⟩;linarith only[d6,d7,e0,e2,d8,d9,re,ut,ezr,erz,F,Q,D,o,N,W,O];linarith only[d6,d7,e0,e1,e3,e2,d8,d9,h.limit,ut,ez,erz,F,Q,D,N,a4];linarith only[d6,d7,e0,e6,e1,e3,e2,d8,d9,ut,erz,F,Q,D,o,N,I];rcases alignedPay with O|O;linarith only[d6,d7,e0,e2,d8,d9,re,ut,ezr,erz,F,Q,D,o,N,I,O];linarith only[d6,d7,e0,e6,e1,e3,e2,d8,d9,h.limit,ut,erz,F,Q,D,N,O];rcases alignedPay with O|O;linarith only[d6,d7,e0,e2,d8,d9,re,ut,ezr,erz,F,Q,D,o,N,I,O];linarith only[d6,d7,e0,e6,e1,e3,e2,d8,d9,h.limit,ut,erz,F,Q,D,N,O];linarith only[d6,d7,e0,e7,e5,d8,h.limit,e4,un,ez,ezr,F,Q,K,o,N,a3];rcases uhz (mix) F (by decide) with ⟨J,N⟩|⟨J,N,a3⟩;rcases h.ufO D S with ⟨I,alignedPay⟩|⟨⟨I,W⟩,alignedPay⟩|⟨I,alignedPay⟩|⟨I,alignedPay⟩|⟨I,alignedPay⟩;rcases alignedPay with O|O;linarith only[d6,d7,e0,e6,e1,e2,d8,d9,ut,erz,F,Q,D,o,N,I,O];linarith only[d6,d7,e0,e6,e1,e2,d8,d9,h.limit,ut,ez,erz,F,Q,D,N,O];rcases alignedPay with O|⟨O,a4⟩;linarith only[d6,d7,e0,e2,d8,d9,re,ut,ezr,erz,F,Q,D,o,N,W,O];linarith only[d6,d7,e0,e1,e3,e2,d8,d9,h.limit,ut,ez,erz,F,Q,D,N,a4];linarith only[d6,d7,e0,e6,e1,e3,e2,d8,d9,ut,erz,F,Q,D,o,N,I];rcases alignedPay with O|O;linarith only[d6,d7,e0,e2,d8,d9,re,ut,ezr,erz,F,Q,D,o,N,I,O];linarith only[d6,d7,e0,e6,e1,e3,e2,d8,d9,h.limit,ut,erz,F,Q,D,N,O];rcases alignedPay with O|O;linarith only[d6,d7,e0,e2,d8,d9,re,ut,ezr,erz,F,Q,D,o,N,I,O];linarith only[d6,d7,e0,e6,e1,e3,e2,d8,d9,h.limit,ut,erz,F,Q,D,N,O];linarith only[d6,d7,e0,e7,e5,d8,h.limit,e4,un,ez,ezr,erz,F,Q,o,N,a3]
  ·rcases h.noGPay with K|⟨K,V⟩|K
   ·linarith only[e6,e1,e3,h.b0,e8,az,hz.hw,F,K]
   ·rcases h.cash67 with D|⟨D,S⟩
    ·linarith only[K,D]
    ·obtain ⟨J,N⟩:=ugc (mix) F (by decide)
     linarith only[d6,d7,e0,e1,e3,e2,d8,d9,h.pay.floor,ezr,erz,az,hz.hw,F,Q,S,N]
   ·rcases h.ucJ with ⟨D,S⟩|⟨D,S⟩|⟨D,S,l,o⟩|⟨D,S,l,o⟩|⟨D,S,l,o⟩|⟨D,S,l,o⟩|⟨D,S,l,o⟩
    ·rcases h.cash67 with J|⟨J,N⟩
     ·linarith only[D,J]
     ·obtain ⟨I,W⟩:=ugc (mix) F (by decide)
      linarith only[d6,d7,e0,e1,e3,e2,d8,d9,ezr,erz,az,hz.hw,F,Q,K,N,W]
    ·obtain ⟨J,N⟩:=ugc (mix) F (by decide)
     linarith only[d6,d7,e0,e7,e5,d8,d9,h.limit,e4,un,ez,ezr,F,Q,K,S,N]
    ·obtain ⟨J,N⟩:=ugc (mix) F (by decide)
     linarith only[d6,d7,e0,e6,e1,e3,e2,d8,d9,h.limit,ut,erz,F,Q,D,o,N]
    ·obtain ⟨J,N⟩:=ugc (mix) F (by decide)
     linarith only[d6,d7,e0,e7,e1,d8,d9,h.limit,e4,un,ez,ezr,erz,F,Q,o,N]
    ·obtain ⟨J,N⟩:=ugc (mix) F (by decide)
     linarith only[d6,d7,e0,e1,e3,e2,d8,d9,ut,ez,erz,F,Q,D,l,o,N]
    ·obtain ⟨J,N⟩:=ugc (mix) F (by decide)
     linarith only[d6,d7,e0,e7,e5,d8,d9,h.limit,e4,un,ez,ezr,F,Q,K,o,N]
    ·obtain ⟨J,N⟩:=ugc (mix) F (by decide)
     linarith only[d6,d7,e0,e7,e5,d8,d9,h.limit,e4,un,ez,ezr,erz,F,Q,o,N]
  ·rcases h.noGPay with K|⟨K,V⟩|K
   ·linarith only[e6,e1,e3,h.b0,e8,az,hz.hw,F,K]
   ·rcases h.cash67 with D|⟨D,S⟩
    ·linarith only[K,D]
    ·obtain ⟨J,N⟩:=ugT (mix) F (by decide)
     linarith only[d6,d7,e0,e1,e3,e2,d8,d9,h.pay.floor,ezr,erz,az,hz.hw,F,Q,S,N]
   ·rcases h.ucJ with ⟨D,S⟩|⟨D,S⟩|⟨D,S,l,o⟩|⟨D,S,l,o⟩|⟨D,S,l,o⟩|⟨D,S,l,o⟩|⟨D,S,l,o⟩
    ·rcases h.cash67 with J|⟨J,N⟩
     ·linarith only[D,J]
     ·obtain ⟨I,W⟩:=ugT (mix) F (by decide)
      linarith only[d6,d7,e0,e1,e3,e2,d8,d9,ezr,erz,az,hz.hw,F,Q,K,N,W]
    ·obtain ⟨J,N⟩:=ugT (mix) F (by decide)
     linarith only[d6,d7,e0,e7,e5,d8,d9,h.limit,e4,un,ez,ezr,F,Q,K,S,N]
    ·obtain ⟨J,N⟩:=ugT (mix) F (by decide)
     linarith only[d6,d7,e0,e6,e1,e3,e2,d8,d9,h.limit,ut,erz,F,Q,D,o,N]
    ·obtain ⟨J,N⟩:=ugT (mix) F (by decide)
     linarith only[d6,d7,e0,e7,e1,d8,d9,h.limit,e4,un,ez,ezr,erz,F,Q,o,N]
    ·obtain ⟨J,N⟩:=ugT (mix) F (by decide)
     linarith only[d6,d7,e0,e1,e3,e2,d8,d9,ut,ez,erz,F,Q,D,l,o,N]
    ·obtain ⟨J,N⟩:=ugT (mix) F (by decide)
     linarith only[d6,d7,e0,e7,e5,d8,d9,h.limit,e4,un,ez,ezr,F,Q,K,o,N]
    ·obtain ⟨J,N⟩:=ugT (mix) F (by decide)
     linarith only[d6,d7,e0,e7,e5,d8,d9,h.limit,e4,un,ez,ezr,erz,F,Q,o,N]
  ·rcases uqo (mix) F (by decide) with ⟨K,V,a0⟩|⟨K,V,a0⟩|⟨K,V⟩
   ·rcases h.vCases with D|⟨D,S,l,o,c5,c6⟩
    ·obtain J|J:=h.byR74 31;linarith only[e1,ez,kwz,F,J];rcases h.uCases with I|⟨I,W,a6,a7,c0⟩;rcases h.ucJ with ⟨O,a4⟩|⟨O,a4⟩|⟨O,a4,b1,b5⟩|⟨O,a4,b1,b5⟩|⟨O,a4,b1,b5⟩|⟨O,a4,b1,b5⟩|⟨O,a4,b1,b5⟩;obtain s|s:=h.byT74 0;linarith only[I,O,s];obtain a1|a1:=step53 w 0;linarith only[d6,d7,e5,h.q.hK,d8,d9,e9,Q,K,V,a0,D,J,I,s,a1];linarith only[d6,d7,e7,e1,h.b0,e8,d9,e9,ez,F,Q,V,a0,I,s,a1];obtain s|s:=ubS (ubj a) (by decide) 0;obtain a1|a1:=step53 w 0;linarith only[d6,d7,e5,h.q.hK,d8,d9,e9,e4,Q,K,V,a0,D,J,I,a1];linarith only[d6,d7,e1,h.b0,e8,d9,e9,e4,ay,ez,Q,V,a0,J,I,a4,s,a1];obtain a1|a1:=step53 w 0;linarith only[d6,d7,e5,h.q.hK,d8,d9,e9,e4,Q,K,V,a0,D,J,I,a1];linarith only[d6,d7,e7,e1,h.b0,e8,d9,e9,e4,ez,F,Q,V,a0,I,a1];linarith only[d6,d7,e7,d8,e8,d9,e4,h.pay.floor,ez,F,Q,V,a0,D,I,a4,b1];linarith only[d6,d7,e7,e5,d8,e8,d9,e4,F,Q,V,a0,D,I,a4,b1,b5];linarith only[d6,d7,e7,d8,e8,d9,e4,h.pay.floor,ez,F,Q,V,a0,D,I,a4,b1];linarith only[d6,d7,e7,e5,d8,e8,d9,e4,F,Q,V,a0,D,I,a4,b1,b5];linarith only[d6,d7,e7,d8,e8,d9,e4,ez,F,Q,V,a0,D,I,a4,b1,b5];rcases h.fix with O|⟨O,a4,b1⟩;linarith only[W,O];rcases h.cash67 with s|⟨s,a8⟩;linarith only[W,s];obtain a1|a1:=step53 T 10;linarith only[d6,d7,e7,e5,d8,d9,uk,F,Q,V,a0,D,J,I,a6,a8,a1];linarith only[d6,d7,e7,e5,d8,d9,e9,um,uk,Q,K,V,a0,D,J,a1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
     rcases h.neg hz with J|⟨J,N⟩;linarith only[d6,d7,e5,d8,d9,e9,e4,F,Q,V,a0,D,o,c6,ve,J];linarith only[d6,d7,e5,d8,d9,e9,e4,kz,F,Q,V,a0,D,c6,ve,N]
   ·linarith only[d6,d7,e0,e5,d8,e9,ut,uv,uk,ez,kz,kwz,F,Q,V,a0]
   ·linarith only[d6,d7,e0,e5,d8,d9,e9,ut,uv,uk,ez,kz,kwz,Q,K,V]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d6:=h.q.he.2
  have d7:=h.cz
  have d8:=h.q.hi
  have d9:=h.bi
  have e0:=h.q.hX
  have e1:=h.pay.pos
  have e2:=h.so
  have e3:=h.q.hL
  have e4:=h.pay.pole.1
  have e5:=h.q.hv.2
  have e6:=h.q.hv.1
  have e7:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨F,Q⟩|⟨F,Q⟩|⟨F,Q,a9⟩|⟨F,Q,a9⟩|⟨F,Q⟩
  ·rcases hf with K|K;rcases ulh (ucN mix hp) F (by decide) with ⟨D,S⟩|⟨D,S,l⟩;linarith only[e3,e0,d6,d8,e5,d9,d7,e1,e4,h.pay.floor,ut,av,uk,cm,hg,Q,K,S];linarith only[e3,e0,d6,d8,e5,d9,e2,d7,e1,ut,uv,cm,hg,Q,K,D,l];rcases ulh (ucN mix hp) F (by decide) with ⟨D,S⟩|⟨D,S,l⟩;linarith only[e3,e0,d6,d8,e6,d9,e2,d7,e1,e4,un,av,cm,hg,F,Q,K,S];linarith only[e3,e0,d6,d8,e6,d9,e2,d7,e1,e4,un,av,cm,hg,F,Q,K,l]
  ·rcases hf with K|K
   ·rcases h.far1 hg more F with D|D
    ·obtain ⟨J,N,a3⟩:=uet (ucN mix hp) F (by decide)
     linarith only[e3,d6,d8,e5,d9,e2,d7,e1,ut,uv,cm,hg,F,Q,K,D,a3]
    ·rcases h.bucket hg with J|⟨J,N⟩|⟨J,N⟩|⟨J,N⟩
     ·linarith only[D,J]
     ·obtain ⟨I,W,a6⟩:=uet (ucN mix hp) F (by decide)
      linarith only[e3,e0,d6,d8,e5,d9,e2,d7,e1,ut,uv,F,Q,K,D,N,a6]
     ·obtain ⟨I,W,a6⟩:=uet (ucN mix hp) F (by decide)
      linarith only[e3,e0,d6,d8,e5,d9,e2,d7,e1,ut,uv,F,Q,K,J,N,a6]
     ·obtain ⟨I,W,a6⟩:=uet (ucN mix hp) F (by decide)
      linarith only[e3,e0,d6,d8,e5,d9,e2,d7,e1,ut,uv,F,Q,K,J,N,a6]
   ·rcases h.far1 hg more F with D|D
    ·obtain ⟨J,N,a3⟩:=uet (ucN mix hp) F (by decide)
     linarith only[e3,d6,d8,e6,e7,d9,e2,d7,e1,e4,av,cm,hg,F,Q,K,D,a3]
    ·rcases h.bucket hg with J|⟨J,N⟩|⟨J,N⟩|⟨J,N⟩
     ·linarith only[D,J]
     ·obtain ⟨I,W,a6⟩:=uet (ucN mix hp) F (by decide)
      linarith only[e3,e0,d6,d8,e6,e7,d9,e2,d7,e1,e4,av,F,Q,K,D,N,a6]
     ·obtain ⟨I,W,a6⟩:=uet (ucN mix hp) F (by decide)
      linarith only[e3,e0,d6,d8,e6,e7,d9,e2,d7,e1,e4,av,F,Q,K,J,N,a6]
     ·obtain ⟨I,W,a6⟩:=uet (ucN mix hp) F (by decide)
      linarith only[e3,e0,d6,d8,e6,e7,d9,e2,d7,e1,e4,av,F,Q,K,J,N,a6]
  ·rcases id hp with K|⟨K,V⟩|K;linarith only[F,K];rcases umh (ucN mix hp) F (by decide) with ⟨D,S,l⟩|⟨D,S⟩;rcases hf with J|J;linarith only[e0,d6,d8,e5,d9,e2,d7,e1,ut,uv,cm,hg,F,a9,V,l,J];rcases h.vCases with I|⟨I,W,a6,a7,c0,b4⟩;rcases h.bucket hg with O|⟨O,a4⟩|⟨O,a4⟩|⟨O,a4⟩;rcases h.uCases with s|⟨s,a8,c8,d1,d2⟩;obtain a1|a1:=step53 k 128;linarith only[h.q.hc,e0,e6,h.b0,e2,d7,e1,e4,ef,her,F,a9,V,l,O,s,a1];linarith only[h.q.hc,e0,d6,d8,d9,d7,e1,e4,her,F,a9,V,l,I,O,s,a1];obtain a1|a1:=h.byR74 128;linarith only[d6,hg,hw,J,c8,a1];linarith only[h.q.hc,e0,d6,d8,d9,e2,d7,e1,um,F,a9,V,l,I,O,a8,a1];linarith only[e0,d6,d8,e6,e7,d9,e2,d7,e1,ut,av,a9,K,V,l,J,O,a4];linarith only[e0,d6,d8,e6,e7,d9,e2,d7,e1,ut,av,a9,K,V,l,J,O,a4];linarith only[e0,d6,d8,e6,e7,d9,e2,d7,e1,ut,av,a9,K,V,l,J,O,a4];obtain O|O:=step53 r 257;linarith only[hg,K,J,W,a7,O];rcases h.bucket hg with s|⟨s,a8⟩|⟨s,a8⟩|⟨s,a8⟩;obtain a1|a1:=h.byR74 128;linarith only[d6,O,a1];linarith only[h.q.hc,e0,d6,d8,d9,e2,d7,e1,e4,F,a9,V,l,I,b4,s,a1];linarith only[e0,d6,d8,d9,e2,d7,e1,e4,a9,K,V,l,J,I,W,b4,s,a8];linarith only[e0,d6,d8,d9,e2,d7,e1,e4,a9,K,V,l,J,I,W,b4,s,a8];linarith only[e0,d6,d8,d9,e2,d7,e1,e4,a9,K,V,l,J,I,W,b4,s,a8];linarith only[K,D];rcases umh (ucN mix hp) F (by decide) with ⟨D,S,l⟩|⟨D,S⟩;linarith only[K,D];linarith only[e3,e0,d6,d8,e5,d9,d7,h.pay.floor,ut,uv,av,cm,gr,her,hw,a9,K,S]
  ·obtain ⟨K,V⟩:=uqh (ucN mix hp) F (by decide)
   linarith only[e3,e0,d6,d8,e5,d9,d7,h.pay.floor,ut,uv,av,cm,gr,her,hw,F,a9,V]
  ·obtain ⟨K,V⟩:=uqi (ucN mix hp) F (by decide)
   linarith only[e3,e0,d6,d8,e5,d9,d7,h.pay.floor,ut,uv,av,cm,gr,her,hw,F,Q,V]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d6:=h.q.he.2
  have d7:=h.bi
  have d8:=h.cz
  have d9:=h.pay.pos
  have e0:=h.so
  have e1:=h.pay.pole.1
  have e2:=h.q.hc
  have e3:=h.q.hi
  have e4:=h.q.ha
  have e5:=h.q.hv.1
  have e6:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain B|B:=h.step hg
  ·specialize eqn2 B
   simp only[ubq,auxSpec] at eqn2
   specialize eqn B
   simp only[Mode53.spec,ubL,ubM] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨U,j⟩,eqn2⟩|⟨⟨U,j,a2,b3⟩,eqn2⟩|⟨⟨U,j,a2,b3⟩,eqn2⟩|⟨⟨U,j,a2⟩,eqn2⟩
   ·obtain K|K:=nu2
    ·rcases nu with D|D
     ·obtain ⟨J,N⟩:=eqn2
      linarith only[e2,d6,e3,e5,e4,d7,e0,d8,d9,e1,av,hg,hk,hL,hX,j,K,J,N]
     ·obtain ⟨J,N⟩:=eqn2
      linarith only[e2,d6,d7,e0,d8,d9,e1,ut,uv,hg,ie,hk,hL,hX,U,j,D,N]
    ·rcases uca nuq2 with D|⟨D,S⟩
     ·rcases nu with J|J
      ·obtain ⟨I,W⟩:=eqn2
       linarith only[e2,d6,d7,e0,d8,d9,e1,ut,uv,hg,ie,hk,hL,hX,j,K,I,W]
      ·obtain ⟨I,W⟩:=eqn2
       linarith only[e2,d6,d7,e0,d8,d9,e1,ut,uv,hg,ie,hk,hL,hX,j,K,I,W]
     ·rcases nu with J|J
      ·obtain ⟨I,W⟩:=eqn2
       linarith only[hg,S,I]
      ·obtain ⟨I,W⟩:=eqn2
       linarith only[hg,S,I]
   ·obtain K|K:=nu2
    ·rcases nu with D|D
     ·obtain ⟨J,N,a3,b8⟩:=eqn2
      linarith only[e2,d6,e3,e5,e4,d7,e0,d8,d9,e1,av,hg,hk,j,a2,b3,K,J,b8]
     ·obtain ⟨J,N,a3,b8⟩:=eqn2
      linarith only[e2,d6,d7,e0,d8,d9,e1,ut,uv,hg,ie,hk,U,j,a2,b3,D,b8]
    ·rcases uca nuq2 with D|⟨D,S⟩
     ·rcases nu with J|J
      ·obtain ⟨I,W,a6,a7⟩:=eqn2
       linarith only[e2,d6,d7,e0,d8,d9,e1,ut,uv,hg,ie,hk,j,a2,b3,K,I,a7]
      ·obtain ⟨I,W,a6,a7⟩:=eqn2
       linarith only[e2,d6,d7,e0,d8,d9,e1,ut,uv,hg,ie,hk,j,a2,b3,K,I,a7]
     ·rcases nu with J|J
      ·obtain ⟨I,W,a6,a7⟩:=eqn2
       linarith only[hg,S,I]
      ·obtain ⟨I,W,a6,a7⟩:=eqn2
       linarith only[hg,S,I]
   ·obtain K|K:=nu2
    ·rcases nu with D|D
     ·obtain ⟨J,N,a3,b8⟩:=eqn2
      linarith only[e2,d6,e3,e5,e4,d7,e0,d8,d9,e1,av,hg,hk,j,a2,b3,K,J,b8]
     ·rcases uca nuq2 with J|⟨J,N⟩
      ·obtain ⟨I,W,a6,a7⟩:=eqn2
       linarith only[e2,d6,e3,e5,e4,d7,e0,d8,d9,e1,av,hk,B,j,a2,b3,K,J,a7]
      ·obtain ⟨I,W,a6,a7⟩:=eqn2
       linarith only[hg,N,I]
    ·rcases uca nuq2 with D|⟨D,S⟩
     ·rcases nu with J|J
      ·obtain ⟨I,W,a6,a7⟩:=eqn2
       linarith only[e2,d6,e3,e5,e4,d7,e0,d8,d9,e1,av,hg,hk,U,j,a2,b3,J,a7]
      ·obtain ⟨I,W,a6,a7⟩:=eqn2
       linarith only[e2,d6,d7,e0,d8,d9,e1,ut,uv,ie,hk,B,j,a2,b3,K,D,a7]
     ·rcases nu with J|J
      ·obtain ⟨I,W,a6,a7⟩:=eqn2
       linarith only[hg,S,I]
      ·obtain ⟨I,W,a6,a7⟩:=eqn2
       linarith only[hg,S,I]
   ·obtain K|K:=nu2
    ·rcases nu with D|D
     ·obtain ⟨J,N,a3⟩:=eqn2
      linarith only[e2,d6,e3,e4,d7,e0,d8,d9,e1,un,av,ue,hg,hk,lmu2,xmu2,a2,K,a3]
     ·obtain ⟨J,N,a3⟩:=eqn2
      linarith only[e2,d6,e3,e4,d7,e0,d8,d9,e1,un,av,ue,hg,hk,lmu2,xmu2,a2,K,a3]
    ·rcases nu with D|D
     ·obtain ⟨J,N,a3⟩:=eqn2
      linarith only[e2,d6,e3,e4,d7,e0,d8,d9,e1,un,av,ue,hg,hk,lmu,xmu,a2,D,a3]
     ·obtain ⟨J,N,a3⟩:=eqn2
      rcases h.vCases with I|⟨I,W,a6,a7,c0,b4⟩
      ·rcases uca nuq2 with O|⟨O,a4⟩;linarith only[e2,d6,e6,d7,e0,d8,d9,um,ut,hk,B,U,j,a2,K,a3,I,O];rcases uca nuq with s|⟨s,a8⟩;linarith only[e2,d6,e6,d7,e0,d8,d9,um,ut,hk,B,U,j,a2,D,a3,I,s];obtain a1|a1:=step53 w 0;linarith only[e2,e3,d7,e0,d8,d9,e1,re,ue,hk,B,U,j,a2,a3,I,a1];rcases h.uCases with b6|⟨b6,c1,c2,c9,d0⟩;obtain b2|b2:=step53 i 0;linarith only[e2,d6,e5,d7,e0,d8,d9,e1,hs,B,U,j,a2,a3,a1,b6,b2];linarith only[e2,d6,d7,e0,d8,d9,e1,re,hk,B,U,j,a2,a3,I,b6,b2];rcases h.cash67 with b2|⟨b2,c3⟩;linarith only[c1,b2];linarith only[e2,d6,e6,d7,d8,d9,uk,ur,hk,B,U,j,a2,a3,I,b6,c2,c3]
      ·have vr:=hv I
       rcases uca nuq2 with O|⟨O,a4⟩;linarith only[e2,d6,e6,d7,e0,d8,d9,e1,hk,B,U,j,a2,K,a3,I,b4,O];rcases uca nuq with s|⟨s,a8⟩;linarith only[e2,d6,e6,d7,e0,d8,d9,e1,hk,B,U,j,a2,D,a3,I,b4,s];obtain a1|a1:=h.byR74 0;linarith only[d6,vr,a1];linarith only[e2,d6,e3,d7,e0,d8,d9,e1,hk,B,U,j,a2,a3,I,b4,a1]
  ·have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain K|K:=nu2
   ·rcases nu with D|D;linarith only[d6,e3,e5,e4,d7,e0,d8,d9,e1,av,cm,hs,hX,lmu2,xmu2,B,y2,y,K,D];linarith only[d6,e3,e5,e4,d7,e0,d8,d9,e1,av,cm,hk,lmu2,xmu2,lmu,B,y2,y,K,D]
   ·rcases uca nuq2 with D|⟨D,S⟩
    ·rcases nu with J|J;linarith only[d6,e3,e5,e4,d7,e0,d8,d9,e1,av,cm,hs,xmu2,lmu,xmu,B,y2,y,K,J];linarith only[d6,e6,d7,e0,d8,d9,e1,ut,uv,cm,hk,lmu2,xmu2,B,y2,y,K,D,J]
    ·rcases nu with J|J
     ·linarith only[d6,e3,e5,e4,d7,e0,d8,d9,e1,av,ue,cm,hk,lmu,xmu,B,y2,y,S,J]
     ·rcases h.bucket hg with I|⟨I,W⟩|⟨I,W⟩|⟨I,W⟩
      ·linarith only[B,I]
      ·linarith only[d6,e3,d7,e0,d8,d9,ut,uv,ue,hk,rv,xmu2,B,y2,y,D,S,J,W]
      ·rcases h.vCases with O|⟨O,a4,b1,b5,d3,c7⟩
       ·rcases uca nuq with s|⟨s,a8⟩;linarith only[d6,e6,d7,e0,d8,d9,um,ut,hk,xmu2,y2,y,D,S,J,I,W,O,s];obtain a1|a1:=step53 w 0;linarith only[e3,d7,e0,d8,d9,e1,re,ue,hk,xmu,y2,y,S,I,W,O,s,a8,a1];rcases h.uCases with b6|⟨b6,c1,c2,c9,d0⟩;obtain b2|b2:=step53 i 0;linarith only[d6,e5,d7,e0,d8,d9,e1,hs,xmu,y2,y,S,I,W,s,a8,a1,b6,b2];linarith only[d6,d7,e0,d8,d9,e1,re,hk,xmu,y2,y,S,I,W,O,s,a8,b6,b2];rcases h.cash67 with b2|⟨b2,c3⟩;linarith only[c1,b2];linarith only[d6,e6,d7,d8,d9,uk,ur,hk,xmu,y2,y,S,I,W,O,s,a8,b6,c2,c3]
       ·have vr:=hv O
        rcases uca nuq with s|⟨s,a8⟩;linarith only[d6,e6,d7,e0,d8,d9,e1,hk,xmu2,y2,y,D,S,J,I,W,O,c7,s];obtain a1|a1:=h.byR74 0;linarith only[d6,vr,a1];linarith only[d6,e3,d7,e0,d8,d9,e1,hk,xmu,y2,y,S,I,W,O,c7,s,a8,a1]
      ·linarith only[d6,e3,d7,e0,d8,d9,ut,uv,ue,cm,hk,rv,xmu2,y2,y,D,S,J,W]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d6:=h.q.he.2
  have d7:=h.cz
  have d8:=h.q.hc
  have d9:=h.bi
  have e0:=h.q.hL
  have e1:=h.q.hv.1
  have e2:=h.q.hX
  have e3:=h.q.hv.2
  have e4:=h.so
  have e5:=h.b0
  have e6:=h.q.hi
  have e7:=h.pay.pos
  have e8:=h.q.ha
  have e9:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,b9⟩|⟨B,b9⟩|⟨B,b9⟩
  ·have extra:=mainY B
   simp only[Main,ubq,auxSpec] at extra
   specialize one B
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨U,j,a2,b3⟩|⟨U,j,a2⟩|⟨U,j,a2⟩|⟨U,j⟩|⟨U,j,a2,b3⟩|⟨U,j,a2⟩|⟨U,j,a2,_⟩|⟨U,j⟩
   ·linarith only[e1,e3,e8,e5,e4,hg,hw,high.eq,U]
   ·linarith only[e1,e3,e8,e5,e4,hg,hw,high.eq,U]
   ·obtain ⟨K,V,a0⟩:=uqj (extra) U (by decide)
    rcases h.uCases with D|⟨D,S,l,o,c5⟩;obtain J|J:=step53 r 255;linarith only[e1,e3,e8,e5,e4,hg,high.eq,U,J];obtain I|I:=h.byR74 127;linarith only[d6,J,I];linarith only[e1,e3,e5,e4,ie,hw,U,I];linarith only[e1,e3,e5,e4,hg,hw,high.eq,U,l]
   ·obtain ⟨K,V⟩:=uqk (extra) U (by decide)
    linarith only[d8,e0,e2,d6,e6,e1,e5,e4,d7,e7,ut,av,hg,la,high.eq,U,j,V]
   ·obtain ⟨K,V,a0,a5⟩:=uql (extra) U (by decide)
    linarith only[d8,d6,e6,e1,e5,e4,d7,e7,ut,av,hg,la,high.eq,U,j,a2,b3,a5]
   ·obtain ⟨K,V,a0⟩:=uqm (extra) U (by decide)
    rcases h.uCases with D|⟨D,S,l,o,c5⟩;obtain J|J:=step53 r 179;obtain I|I:=step53 i 0;linarith only[e1,e8,e5,e4,hg,high.eq,U,J,I];obtain O|O:=step53 r 178;linarith only[e1,e3,e8,e5,e4,hg,high.eq,U,O];obtain s|s:=step53 w 333;linarith only[d8,e0,d6,e3,d9,d7,e7,e9,B,j,a2,K,a0,D,I,O,s];linarith only[e1,e3,e5,e4,U,J,s];rcases h.vCases with I|⟨I,W,a6,a7,c0,b4⟩;rcases h.ueM high with ⟨O,a4⟩|O|⟨O,a4,b1,b5⟩|⟨O,a4,b1,b5⟩;linarith only[d8,e0,d6,e6,d9,e4,d7,e7,B,U,j,a2,a0,D,J,I,O];linarith only[d8,e0,d6,e6,d9,d7,e7,e9,high.eq,B,U,j,a2,a0,D,J,I,O];linarith only[d8,e0,d6,e6,d9,e4,d7,e7,e9,hg,high.eq,U,j,a2,a0,D,I,a4];linarith only[d8,e0,d6,e1,e3,e5,e4,d7,e9,h.pay.floor,hg,high.eq,U,j,a2,a0,D,b1];obtain O|O:=step53 r 180;linarith only[hg,high.eq,U,W,a7,O];linarith only[d8,e0,d6,e6,d9,d7,e7,e9,high.eq,B,U,j,a2,a0,D,I,W,O];linarith only[d8,e0,d6,e6,d9,e4,d7,e7,um,uv,hg,high.eq,U,j,a2,a0,S,l]
   ·rcases h.ubv high with ⟨K,V⟩|⟨K,V,a0,a5⟩|⟨K,V,a0,a5⟩|⟨K,V,a0,a5,b7⟩|⟨K,V,a0,a5,b7⟩
    ·rcases h.cash67 with D|⟨D,S⟩
     ·linarith only[K,D]
     ·obtain ⟨J,N,a3,_⟩:=uiO (extra) U (by decide)
      linarith only[d8,e2,d6,e3,d9,d7,h.pay.floor,uv,av,lm,high.eq,high.w2,B,U,j,a2,S,a3]
    ·obtain ⟨D,S,l,_⟩:=uiO (extra) U (by decide)
     obtain J|J:=h.byR74 84;linarith only[d6,e1,e3,e8,hg,lm,J];rcases h.vCases with I|⟨I,W,a6,a7,c0,b4⟩;linarith only[d8,e2,d9,d7,ut,lm,high.eq,B,U,j,a2,K,V,a0,a5,l,J,I];linarith only[d8,e2,d6,e3,d9,d7,e9,high.eq,high.w2,B,U,j,a2,a5,l,I,W,b4]
    ·obtain ⟨D,S,l,_⟩:=uiO (extra) U (by decide)
     rcases h.vCases with J|⟨J,N,a3,b8,d4,d5⟩;obtain I|I:=step53 b 0;obtain O|O:=step53 i 0;obtain s|s:=step53 k 213;linarith only[lm,high.eq,B,U,V,J,O,s];linarith only[d8,e2,d6,e6,e8,d7,ut,high.eq,B,U,j,a2,K,a5,l,J,I,s];linarith only[d6,V,J,O];linarith only[d6,d9,V,J,I];linarith only[d6,e6,high.w2,a0,J,N]
    ·obtain ⟨D,S,l,_⟩:=uiO (extra) U (by decide)
     linarith only[d8,e2,d6,e1,d9,d7,ut,ie,lm,high.eq,B,U,j,a2,K,V,a5,l]
    ·obtain ⟨D,S,l,_⟩:=uiO (extra) U (by decide)
     linarith only[d8,e2,d6,e1,d9,d7,ut,ie,lm,high.eq,B,U,j,a2,K,V,a5,l]
   ·rcases se B U with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨K,V⟩|⟨K,V,a0,a5⟩|⟨K,V,a0,a5⟩|⟨K,V,a0,a5,b7⟩|⟨K,V,a0,a5,b7⟩
     ·rcases h.cash67 with D|⟨D,S⟩
      ·linarith only[K,D]
      ·obtain ⟨J,N⟩:=ued (extra) U (by decide)
       linarith only[d8,e0,e2,d6,e3,d9,d7,h.pay.floor,uv,av,lm,high.eq,high.w2,B,U,y7,S,N]
     ·obtain ⟨D,S⟩:=ued (extra) U (by decide)
      linarith only[d8,e0,e2,d6,e1,e3,d9,d7,ut,high.eq,high.w2,B,U,y7,K,a0,a5,S]
     ·obtain ⟨D,S⟩:=ued (extra) U (by decide)
      linarith only[d8,e0,e2,d6,d9,d7,ut,ie,lm,high.eq,high.w2,high.w5,B,U,y7,K,a5,S]
     ·obtain ⟨D,S⟩:=ued (extra) U (by decide)
      linarith only[d8,e0,e2,d6,e1,d9,d7,ut,ie,lm,high.eq,B,U,y7,K,V,a5,S]
     ·obtain ⟨D,S⟩:=ued (extra) U (by decide)
      linarith only[d8,e0,e2,e1,e3,d9,d7,ut,ie,lm,high.eq,B,U,y7,K,V,a5,S]
    ·rcases h.ubv high with ⟨K,V⟩|⟨K,V,a0,a5⟩|⟨K,V,a0,a5⟩|⟨K,V,a0,a5,b7⟩|⟨K,V,a0,a5,b7⟩
     ·rcases h.cash67 with D|⟨D,S⟩
      ·linarith only[K,D]
      ·obtain ⟨J,N⟩:=ued (extra) U (by decide)
       linarith only[d8,e0,e2,d6,e3,d9,d7,h.pay.floor,uv,av,lm,high.eq,high.w2,B,j,ge8,S,N]
     ·obtain ⟨D,S⟩:=ued (extra) U (by decide)
      linarith only[d8,e0,e2,d6,e1,e3,d9,d7,ut,high.eq,high.w2,B,j,ge8,K,a0,a5,S]
     ·obtain ⟨D,S⟩:=ued (extra) U (by decide)
      linarith only[d8,e0,e2,d6,d9,d7,ut,ie,lm,high.eq,high.w2,high.w5,B,j,ge8,K,a5,S]
     ·obtain ⟨D,S⟩:=ued (extra) U (by decide)
      linarith only[d8,e0,e2,d6,e1,d9,d7,ut,ie,lm,high.eq,B,j,ge8,K,V,a5,S]
     ·obtain ⟨D,S⟩:=ued (extra) U (by decide)
      linarith only[d8,e0,e2,d6,e1,d9,d7,ut,ie,lm,high.eq,B,j,ge8,K,V,a5,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[e0,e2,d6,e6,e5,e4,d7,e7,ut,av,lm,la,high.eq,high.w2,B,b9,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[e0,e2,d6,e6,e5,e4,d7,e7,ut,av,lm,la,high.eq,high.w2,B,b9,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[e0,e2,d6,e6,e5,e4,d7,e7,ut,av,lm,la,high.eq,high.w2,B,b9,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
