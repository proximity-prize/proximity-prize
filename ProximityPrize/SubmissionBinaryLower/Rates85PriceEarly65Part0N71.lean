import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85LocalWide71PriceProofP6463x341r1gen71
import ProximityPrize.SubmissionBinaryLower.Rates85OuterBand72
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
theorem uCgq:MixRules62 .aux 16 ⟨5000003000,4415238867,-4173774655,1772579655,1676839366,-3449403021,-502399959,0,657929541,2483575175,0,587221704,-1565568141,339949090,137976121,8603078,15331994⟩ 56658165:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d0:=h.q.hc
  have d1:=h.q.hL
  have d2:=h.q.hi
  have d3:=h.cz
  have d4:=h.bi
  have d5:=h.q.hv.1
  have d7:=h.pay.pole.1
  have d8:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨J,S,a3,b4⟩|⟨J,S⟩|⟨J,S⟩|⟨J,S⟩|⟨J,S⟩
  ·have mixZ:=uo5 (by decide) J mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨D,N,U,a7⟩|⟨D,N,U,a7,c1⟩;linarith only[d0,d2,d5,d4,h.so,d3,un,ut,ezr,erz,J,S,a3,b4,a7];linarith only[d0,d2,d5,d4,h.so,un,ut,ezr,erz,J,S,a3,b4,a7,c1]
  ·have mixZ:=ukU (by decide) J mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨D,N⟩|⟨D,N,U⟩;linarith only[d0,d1,h.q.hX,h.q.he.1,d2,d5,d4,d3,un,ut,ezr,erz,J,S,N];linarith only[d0,d1,h.q.hX,h.q.he.1,d2,d5,d4,un,ut,ezr,erz,J,S,N,U]
  ·have mixZ:=uih (by decide) J mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨D,N⟩
   ·linarith only[d0,d1,h.q.hX,d2,d5,h.q.hr,d4,d3,re,un,ut,erz,J,S,N]
  ·have mixZ:=uiS (by decide) J mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨D,N⟩
   ·linarith only[d0,d1,h.q.hX,d2,d5,h.q.hr,d4,d3,re,un,ut,erz,J,S,N]
  ·have mixZ:=ums (by decide) J mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨D,N,U⟩|⟨D,N,U⟩|⟨D,N⟩
   ·obtain F|F:=h.byR74 1
    ·linarith only[d5,ez,kwz,J,F]
    ·rcases h.ucJ with ⟨I,Q⟩|⟨I,Q⟩|⟨I,Q,l,s⟩|⟨I,Q,l,s⟩|⟨I,Q,l,s⟩|⟨I,Q,l,s⟩|⟨I,Q,l,s⟩
     ·rcases h.vCases with O|⟨O,a4,a5,a9,b5,b1⟩
      ·rcases h.uCases with K|⟨K,a0,b2,b6,b7⟩;obtain o|o:=h.byT74 0;linarith only[I,K,o];linarith only[d0,d1,d8,d2,h.b0,h.so,d3,un,S,D,N,U,F,O,o];linarith only[d0,d1,d8,d2,d4,d3,uk,J,S,N,U,F,I,O,K]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv O
       linarith only[I,b5]
     ·obtain O|O:=ubS (ubj a) (by decide) 0
      ·rcases h.vCases with K|⟨K,a0,b2,b6,b7,c2⟩
       ·obtain o|o:=step53 w 0;linarith only[d0,d1,d2,h.q.hK,d4,d3,d7,ut,S,D,N,U,F,K,o];linarith only[d0,d1,d5,h.q.hK,h.so,d3,d7,ut,ay,ez,S,N,U,F,Q,O,o]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv K
        linarith only[d0,d1,d2,d4,d3,d7,kz,J,S,N,U,F,K,c2,ve]
      ·obtain K|K:=step53 w 0
       ·rcases h.vCases with o|⟨o,b8,c3,c4,c5,b9⟩
        ·linarith only[d0,d1,d2,d4,d3,d7,ut,kwz,S,D,N,U,F,K,o]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o
         linarith only[ya,O,b8]
       ·obtain o|o:=step53 k 0;linarith only[d0,d1,d5,h.b0,h.so,d3,d7,ut,ez,J,S,N,U,K,o];linarith only[d0,d1,h.b0,d4,h.so,d3,d7,ut,ez,J,S,N,U,K,o]
     ·linarith only[d0,d1,d8,d2,h.b0,h.so,d3,d7,ut,ez,J,S,N,U,Q,l]
     ·linarith only[d0,d1,d8,d2,h.b0,h.so,d3,d7,ut,ez,J,S,N,U,Q,l]
     ·linarith only[d0,d1,d8,d2,h.b0,h.so,d3,d7,ut,ez,J,S,N,U,Q,l]
     ·linarith only[d0,d1,d8,d2,h.b0,h.so,d3,d7,ut,ez,J,S,N,U,Q,l]
     ·linarith only[d0,d1,d8,d2,h.b0,h.so,d3,d7,ut,ez,J,S,N,U,Q,l]
   ·linarith only[d0,d1,h.q.hX,d8,d2,d5,d4,un,ut,kz,kwz,J,S,N,U]
   ·linarith only[d0,d1,h.q.hX,d8,d2,d5,d4,d3,un,ut,kz,kwz,S,D,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d0:=h.cz
  have d1:=h.q.he.2
  have d2:=h.q.hi
  have d3:=h.q.hL
  have d4:=h.so
  have d5:=h.b0
  have d6:=h.q.hX
  have d7:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨J,S⟩|⟨J,S⟩|⟨J,S,a3⟩|⟨J,S,a3⟩|⟨J,S⟩
  ·obtain ⟨D,N⟩:=ust mix J
   rcases hf with F|F;linarith only[d3,d6,d1,d2,h.q.hK,h.bi,d4,d0,un,ut,uv,cm,hg,S,N,F];linarith only[d3,d6,d1,d2,d7,h.q.ha,d5,d4,d0,un,ut,cm,hg,J,S,N,F]
  ·rcases h.far1 hg more J with D|D
   ·obtain ⟨F,a2,a6⟩:=uip mix J (by decide)
    rcases hf with I|I;linarith only[d3,d1,d2,d5,d4,d0,un,ut,uv,cm,hg,J,S,D,a6,I];obtain O|O:=step53 w 14;linarith only[d3,d1,d2,h.bi,d4,d0,un,ut,av,cm,hg,J,S,D,a6,I,O];rcases h.bucket hg with K|⟨K,a0⟩|⟨K,a0⟩|⟨K,a0⟩;linarith only[h.q.hc,d3,d1,d7,d5,d4,d0,un,ut,her,J,S,D,a6,O,K];linarith only[d3,d1,d2,d7,h.q.ha,d5,d4,d0,un,ut,J,S,D,a6,I,K,a0];linarith only[d3,d1,d2,d7,h.q.ha,d5,d4,d0,un,ut,J,S,D,a6,I,K,a0];linarith only[d3,d1,d2,d7,h.q.ha,d5,d4,d0,un,ut,J,S,D,a6,I,K,a0]
   ·rcases h.bucket hg with F|⟨F,a2⟩|⟨F,a2⟩|⟨F,a2⟩
    ·linarith only[D,F]
    ·obtain ⟨I,Q,l⟩:=uip mix J (by decide)
     linarith only[d3,d6,d1,d2,d5,d4,d0,un,ut,uv,gr,J,S,D,a2,l]
    ·obtain ⟨I,Q,l⟩:=uip mix J (by decide)
     linarith only[d3,d6,d1,d2,d5,d4,d0,un,ut,uv,gr,J,S,F,a2,l]
    ·rcases hf with I|I
     ·obtain ⟨O,a4,a5⟩:=uip mix J (by decide)
      linarith only[d3,d6,d1,d2,d5,d4,d0,un,ut,uv,J,S,F,a2,I,a5]
     ·obtain ⟨O,a4,a5⟩:=uip mix J (by decide)
      linarith only[d3,d6,d1,d2,d7,h.q.ha,d5,d4,d0,un,ut,J,S,F,a2,I,a5]
  ·rcases usu mix J hp (by decide) with ⟨D,N,U⟩|⟨D,N⟩;rcases hf with F|F;linarith only[d6,d1,d2,d5,d4,d0,un,ut,uv,cm,hg,J,a3,N,U,F];linarith only[d6,d2,d5,d4,d0,un,ut,av,cm,hg,ef,her,J,a3,N,U,F];linarith only[d3,d6,d1,d2,h.bi,d0,un,ut,uv,cm,gr,her,hw,a3,D,N]
  ·obtain ⟨D,N⟩:=uoU mix J (by decide) (by decide)
   linarith only[d3,d6,d1,d2,h.bi,d0,un,ut,uv,cm,gr,her,hw,J,a3,N]
  ·obtain ⟨D,N⟩:=uoU mix J (by decide) (by decide)
   linarith only[d3,d6,d1,d2,h.bi,d0,un,ut,uv,cm,gr,her,hw,J,S,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d0:=h.cz
  have d1:=h.q.hi
  have d2:=h.q.he.2
  have d3:=h.so
  have d4:=h.b0
  have d5:=h.q.hc
  have d6:=h.q.hv.1
  have d7:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain V|V:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=unO (by decide) V cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,ubL,ubM,ubq,auxSpec] at paired
   rcases paired with ⟨⟨B,W⟩,mixCell,_⟩|⟨⟨B,W,j,a1⟩,mixCell,_⟩|⟨⟨B,W,j,a1⟩,mixCell,_⟩|⟨⟨B,W,j⟩,mixCell,_⟩
   ·rcases nu with D|D
    ·have F:=D
     obtain ⟨I,Q⟩:=mixCell
     linarith only[d5,d2,d1,d6,d7,d4,d3,d0,un,ut,hg,hk,hL,hX,W,D,I,Q]
    ·have F:=D
     obtain ⟨I,Q⟩:=mixCell
     linarith only[d5,d2,d1,d4,d3,d0,un,ut,uv,hg,hk,hL,hX,W,D,I,Q]
   ·rcases nu with D|D
    ·have F:=D
     obtain ⟨I,Q,l,s⟩:=mixCell
     linarith only[d5,d2,d1,d6,d7,d4,d3,d0,un,ut,hg,hk,W,j,a1,D,I,s]
    ·have F:=D
     obtain ⟨I,Q,l,s⟩:=mixCell
     linarith only[d5,d2,d1,d4,d3,d0,un,ut,uv,hg,hk,W,j,a1,D,I,s]
   ·rcases nu with D|D
    ·have F:=D
     obtain ⟨I,Q,l,s⟩:=mixCell
     linarith only[d5,d2,d1,d6,d7,d4,d3,d0,un,ut,hg,hk,W,j,a1,D,I,s]
    ·have F:=D
     obtain ⟨I,Q,l,s⟩:=mixCell
     obtain O|O:=h.byR74 3
     ·obtain K|K:=step53 w 5;linarith only[d5,d2,h.bi,d0,un,ut,hg,ie,hk,W,j,a1,D,I,s,O,K];linarith only[d2,d6,h.q.hv.2,hs,O,K]
     ·obtain K|K:=step53 w 4
      ·linarith only[d5,d1,h.bi,d0,un,ut,uv,ie,hk,V,W,j,a1,s,O,K]
      ·rcases h.vCases with o|⟨o,b8,c3,c4,c5,b9⟩
       ·obtain b3|b3:=step53 k 2;linarith only[d5,d6,d3,d0,un,ut,ie,hk,hs,V,W,j,a1,s,O,b3];linarith only[d5,h.q.he.1,d1,h.bi,d0,un,ut,hk,V,W,j,a1,s,O,o,b3]
       ·have vr:=hv o
        linarith only[d5,d2,h.q.hv.2,d4,d3,d0,h.pay.pole.1,hk,V,W,j,a1,s,K,o,b9]
   ·rcases nu with D|D
    ·have F:=D
     obtain ⟨I,Q,l⟩:=mixCell
     linarith only[d5,d2,d1,d7,d4,d3,d0,un,ut,av,ue,hk,lmu,xmu,V,j,D,l]
    ·have F:=D
     obtain ⟨I,Q,l⟩:=mixCell
     linarith only[d5,d1,h.q.hs,d4,d3,d0,re,un,ut,hk,rv,V,B,W,j,l]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain D|D:=nu2
   ·rcases nu with F|F;linarith only[d2,d1,d6,d7,d4,d3,d0,un,ut,cm,hk,hL,hX,lmu2,V,y2,y,D,F];linarith only[d2,d1,d6,d7,d4,d3,d0,re,un,ut,cm,hk,lmu2,xmu2,V,y2,y,D,F]
   ·rcases nu with F|F
    ·linarith only[d2,d1,d7,d4,d3,d0,re,un,ut,av,cm,hk,lmu,xmu,V,y2,y,D,F]
    ·rcases h.bucket hg with I|⟨I,Q⟩|⟨I,Q⟩|⟨I,Q⟩
     ·linarith only[V,I]
     ·linarith only[d2,d1,d4,d3,d0,re,un,ut,hk,rv,lmu2,xmu2,V,y2,y,D,F,Q]
     ·rcases h.vCases with O|⟨O,a4,a5,a9,b5,b1⟩
      ·rcases uca nuq2 with K|⟨K,a0⟩;linarith only[d2,d1,d4,d3,d0,un,ut,hk,lmu2,xmu2,y2,y,D,F,I,Q,O,K];linarith only[d1,h.q.hr,h.q.hs,h.bi,d0,re,un,ut,hk,xmu2,y2,y,F,I,Q,O,K,a0]
      ·have vr:=hv O
       rcases uca nuq2 with K|⟨K,a0⟩;linarith only[d2,d1,d4,d3,d0,h.pay.pole.1,hk,lmu2,xmu2,y2,y,D,F,I,Q,O,b1,K];linarith only[d2,d1,d4,d3,d0,h.pay.pole.1,hk,xmu2,y2,y,F,I,Q,O,b1,vr,K,a0]
     ·linarith only[d2,d1,d4,d3,d0,re,un,ut,cm,hk,rv,lmu2,xmu2,y2,y,D,F,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d0:=h.cz
  have d1:=h.q.hc
  have d2:=h.q.hi
  have d3:=h.b0
  have d4:=h.q.hX
  have d5:=h.q.hv.1
  have d6:=h.q.ha
  have d7:=h.so
  have d8:=h.q.hL
  have d9:=h.bi
  have e0:=h.q.he.2
  have e1:=h.pay.pole.1
  have e2:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with V|⟨V,a8⟩|⟨V,a8⟩|⟨V,a8⟩
  ·have paired:=unV (by decide) (one V) (mainY V) (mainY V)
   simp only[Mode53.spec,ubL,ubM,ubq,auxSpec] at paired
   rcases paired with ⟨⟨B,W,j,a1⟩,mixCell,_⟩|⟨⟨B,W,j⟩,mixCell,_⟩|⟨⟨B,W,j⟩,mixCell,_⟩|⟨⟨B,W⟩,mixCell,_⟩|⟨⟨B,W,j,a1⟩,mixCell,_⟩|⟨⟨B,W,j⟩,mixCell,_⟩|⟨⟨B,W,j,_⟩,mixCell,_⟩|⟨⟨B,W⟩,mixCell,_⟩
   ·linarith only[d5,e2,d6,d3,d7,hg,hw,high.eq,B]
   ·linarith only[d5,e2,d6,d3,d7,hg,hw,high.eq,B]
   ·obtain ⟨D,N,U⟩:=mixCell
    linarith only[d1,d4,d5,d6,d3,d7,d0,un,ut,hg,la,hw,high.eq,B,W,j,U]
   ·obtain ⟨D,N⟩:=mixCell
    linarith only[d1,d8,d4,d2,d5,d6,d3,d7,d0,un,ut,hg,la,high.eq,B,W,N]
   ·obtain ⟨D,N,U,a7⟩:=mixCell
    linarith only[d1,d2,d5,d6,d3,d7,d0,un,ut,hg,la,high.eq,B,W,j,a1,a7]
   ·obtain ⟨D,N,U⟩:=mixCell
    obtain F|F:=h.byR74 5;obtain I|I:=step53 i 0;linarith only[e0,d5,d6,d3,hg,la,high.eq,B,F,I];obtain O|O:=step53 r 10;linarith only[d5,e2,d6,d3,d7,hg,high.eq,B,O];obtain K|K:=step53 k 9;linarith only[d5,e2,d3,d7,B,O,K];linarith only[d1,d8,e0,e2,d9,d0,un,ut,V,W,j,D,U,I,O,K];rcases h.vCases with I|⟨I,Q,l,s,c0,c6⟩;rcases h.ueM high with ⟨O,a4⟩|O|⟨O,a4,a5,a9⟩|⟨O,a4,a5,a9⟩;rcases h.uCases with K|⟨K,a0,b2,b6,b7⟩;linarith only[d1,d8,h.q.he.1,d2,d3,d7,d0,V,B,W,j,U,F,I,O,K];linarith only[d1,d8,e0,d2,d5,d3,d7,d0,um,hg,high.eq,B,W,j,U,O,b2];linarith only[d1,d8,h.q.he.1,d2,d9,d0,un,ut,high.eq,V,B,W,j,U,F,I,O];obtain K|K:=ubS (ubj a) (by decide) 0;linarith only[ay,a4,K];obtain o|o:=step53 r 12;linarith only[d5,d3,d7,hg,ie,high.eq,B,F,a4,o];linarith only[d1,d8,e0,d2,d3,d7,d0,e1,ut,V,B,W,j,U,I,o];linarith only[d1,d8,d2,d3,d7,d0,e1,ut,high.eq,V,B,W,j,U,F,I,a5];linarith only[d1,d8,d2,d9,d0,e1,ie,high.eq,V,B,W,j,U,F,I,Q,c6]
   ·obtain ⟨D,N,U,_⟩:=mixCell
    rcases h.vCases with F|⟨F,a2,a6,c8,c9,c7⟩;rcases h.ubv high with ⟨I,Q⟩|⟨I,Q,l,s⟩|⟨I,Q,l,s⟩|⟨I,Q,l,s,c0⟩|⟨I,Q,l,s,c0⟩;linarith only[d1,d4,e0,d2,d6,d9,d0,av,lm,high.eq,V,B,W,j,U,F,I];obtain O|O:=step53 k 13;obtain K|K:=step53 r 10;linarith only[d5,e2,d6,hg,lm,high.eq,Q,K];linarith only[d1,d4,d9,d0,e1,ut,high.eq,V,B,W,j,U,F,Q,l,O,K];linarith only[d1,d4,e0,d2,d6,d9,d0,e1,ut,high.eq,V,B,W,j,U,F,O];obtain O|O:=step53 k 13;linarith only[e0,lm,high.eq,V,B,F,Q,O];linarith only[d1,d4,e0,d2,d6,d9,d0,e1,ut,high.eq,V,B,W,j,U,F,O];linarith only[d1,d4,h.q.he.1,d9,d0,e1,ut,ie,lm,high.eq,V,B,W,j,U,F,Q];linarith only[d1,d4,h.q.he.1,d9,d0,e1,ut,ie,lm,high.eq,V,B,W,j,U,F,Q];linarith only[d1,d4,e0,d2,d9,d0,e1,high.eq,high.w2,V,B,W,j,U,F,a2,c7]
   ·rcases se V B with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨D,N⟩:=mixCell
     linarith only[d1,d8,d4,e0,d2,d9,d0,un,ut,av,lm,high.eq,high.w2,V,B,y7,N]
    ·obtain ⟨D,N⟩:=mixCell
     linarith only[d1,d8,d4,e0,d2,d9,d0,un,ut,av,lm,high.eq,high.w2,V,W,ge8,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[d8,d4,d2,d5,d6,d3,d0,un,ut,lm,la,high.eq,high.w2,V,a8,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[d8,d4,d2,d5,d6,d3,d0,un,ut,lm,la,high.eq,high.w2,V,a8,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[d8,d4,d2,d3,d7,d0,un,ut,av,lm,la,high.eq,high.w2,V,a8,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
