import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85AlignCore85
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalWide71PriceProofP6463x341r1gen71
import ProximityPrize.SubmissionBinaryLower.Rates85OuterBand72
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uvB
namespace ProximityPrize.SubmissionBinaryLower.uAoW
noncomputable section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower.uAoW
open ProximityPrize.SubmissionBinaryLower.uAoW
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2 → q2
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → q3
open ProximityPrize.SubmissionBinaryLower.FQ renaming f4 → q4
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → q6
open ProximityPrize.SubmissionBinaryLower.FQ renaming f7 → q7
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8 → q8
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9 → q9


section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBRm:MixRules62 .aux 64 ⟨351421925962677513622203242999396598848,351421925962677513622203242999396598848,-504995637974850924960315395794441008448,85536851493377993244059939293229243468,228438679035900041090188639170128064692,-313975530529278034334248578463357308160,10051822236107772325841085279683152332,0,102336495606992044503218396440750646621,552466031801285847750278302913168525184,8443098114895627523117787107796363392,12297555949956674870628081222225137984,-204026596065463531211889619968017545830,52998871417132332735975898406987618316,11823989496632938320438924557281956357,0,2692606615122327343354908413491186068⟩ 8833145236188722122662649734497936386:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.q.hL
  have d:=h.q.hr
  have u3:=h.q.he.1
  have u4:=h.q.hi
  have u5:=h.q.hv.1
  have u6:=h.q.hv.2
  have u7:=h.limit
  have u9:=h.pay.pole.1
  have v1:=h.pay.pos
  have v2:=hz.hw
  have v8:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨o,f0,s0,b1⟩|⟨o,f0⟩|⟨o,f0⟩|⟨o,f0⟩|⟨o,f0⟩
  ·have mixZ:=uo5 (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨s,m,h0,n0⟩|⟨s,m,h0,n0,i1⟩;linarith only[J,o,re,erz,ezr,n,u4,v1,u9,un,h.cz,f0,b1,n0];linarith only[J,o,re,erz,ezr,n,u4,v1,u9,un,f0,b1,i1,n0]
  ·have mixZ:=ukU (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨s,m⟩|⟨s,m,h0⟩
   ·rcases h.fix with j|⟨j,j0,o0⟩
    ·rcases h.noGPay with l|⟨l,i0⟩|l
     ·linarith only[J,u5,ez,az,v2,n,l,u6,v1,j,ut,h.cz,t,f0,m,o]
     ·exact q1 Afw 0 l j
     ·rcases h.ucJ with ⟨c0,k0⟩|⟨c0,k0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩
      ·exact q1 Afw 0 c0 j
      ·linarith only[J,l,u7,ez,ezr,u6,n,k0,u9,un,h.cz,t,f0,m,u4,o]
      ·rcases h.ucM with x|x|x|x|⟨x,p0⟩|x|x|x;exact q1 Afw 0 x j;exact q3 AfA 1 x k0;linarith only[J,r0,ezr,u3,erz,n,v2,u4,u9,un,h.cz,t,f0,m,x,o];linarith only[J,x,erz,u6,n,v2,d,u3,j,ut,h.cz,t,f0,m,u7,o];linarith only[J,x,u9,erz,n,d,u7,p0,ezr,un,h.cz,t,f0,m,u3,o];linarith only[J,x,j,u5,ezr,t0,n,erz,u3,ut,h.cz,t,f0,m,u6,o];linarith only[J,x,u6,u9,n,u3,erz,u5,ezr,un,h.cz,t,f0,m,u7,o];linarith only[J,x,u6,u7,erz,u5,n,u3,u9,d,h.cz,t,f0,m,ezr,o]
      ·rcases h.ufO c0 k0 with ⟨x,alignedPay⟩|⟨⟨x,p0⟩,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩;rcases alignedPay with y|y;linarith only[J,u4,d,u3,erz,n,ezr,x,u9,u5,h.cz,t,f0,m,y,o];linarith only[J,y,erz,d,ez,n,u5,u7,j,ut,h.cz,t,f0,m,u3,o];rcases alignedPay with y|⟨y,a1⟩;linarith only[J,u4,p0,u3,d,n,ezr,erz,u9,u5,h.cz,t,f0,m,y,o];linarith only[J,u7,a1,d,u3,n,ezr,erz,j,ut,h.cz,t,f0,m,ez,o];linarith only[J,r0,x,u3,u4,n,j,erz,ezr,ut,h.cz,t,f0,m,d,o];rcases alignedPay with y|y;linarith only[J,x,d,u3,erz,n,ezr,u4,u9,u5,h.cz,t,f0,m,y,o];linarith only[J,y,erz,u6,n,u5,u7,u3,ezr,ut,h.cz,t,f0,m,d,o];linarith only[J,x,erz,u7,u3,n,j,u6,ezr,ut,h.cz,t,f0,m,d,o]
      ·linarith only[J,r0,j,ez,ezr,t0,n,erz,u5,ut,h.cz,t,f0,m,u3,o]
      ·rcases h.vCases with x|⟨x,p0,x0,y0,f1,m1⟩
       ·rcases h.neg hz with y|⟨y,a1⟩;rcases h.ufO c0 k0 with ⟨g0,alignedPay⟩|⟨⟨g0,g1⟩,alignedPay⟩|⟨g0,alignedPay⟩|⟨g0,alignedPay⟩|⟨g0,alignedPay⟩;rcases alignedPay with m0|m0;linarith only[J,u4,v2,ut,u3,n,g0,d,j,erz,h.cz,t,f0,m,m0,o];linarith only[J,u7,m0,u5,d,n,u3,u6,j,ut,h.cz,t,f0,m,erz,o];rcases alignedPay with m0|⟨m0,u1⟩;linarith only[J,g1,d,u4,u3,n,ezr,erz,u9,u5,h.cz,t,f0,m,m0,o];linarith only[J,u1,u7,d,u3,n,ezr,erz,u9,u5,h.cz,t,f0,m,u6,o];linarith only[J,r0,g0,u3,ezr,n,erz,d,j,ut,h.cz,t,f0,m,u6,o];rcases alignedPay with m0|m0;linarith only[J,g0,d,u3,erz,n,ezr,u4,u9,u5,h.cz,t,f0,m,m0,o];linarith only[J,m0,ezr,u3,d,n,erz,u7,j,ut,h.cz,t,f0,m,u6,o];linarith only[J,g0,ezr,u3,d,n,erz,u7,j,ut,h.cz,t,f0,m,u6,o];rcases h.zero67 with g0|g0|g0|⟨g0,g1⟩|g0|g0|g0;exact q1 Afw 1 j g0;exact q3 AfA 1 g0 k0;linarith only[J,u7,j,u4,re,ut,n,x,g0,d,y,h.cz,t,f0,m,o];linarith only[J,re,g1,u3,u7,n,y,u4,x,ur,ut,h.cz,t,f0,m,o];linarith only[J,d,g0,re,y,n,av,u4,x,u9,un,h.cz,t,f0,m,o];linarith only[J,g0,u3,u4,y,n,u7,re,x,ur,ut,h.cz,t,f0,m,o];linarith only[J,g0,u3,u4,y,n,u7,re,x,ur,ut,h.cz,t,f0,m,o]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
        linarith only[J,r0,l,ez,av,n,u4,vr,uv,ut,h.cz,t,f0,m,p0,o]
      ·rcases h.vCases with x|⟨x,p0,x0,y0,f1,m1⟩
       ·rcases h.ufO c0 k0 with ⟨y,alignedPay⟩|⟨⟨y,a1⟩,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩;rcases alignedPay with g0|g0;linarith only[J,u4,erz,ut,d,n,y,v2,j,u3,h.cz,t,f0,m,g0,o];linarith only[J,u7,g0,u5,d,n,u3,u6,j,ut,h.cz,t,f0,m,erz,o];rcases alignedPay with g0|⟨g0,g1⟩;linarith only[J,u4,a1,d,u3,n,ezr,erz,u9,u5,h.cz,t,f0,m,g0,o];linarith only[J,g1,u7,d,u3,n,ezr,erz,u9,u5,h.cz,t,f0,m,u6,o];linarith only[J,r0,y,u3,ezr,n,erz,d,j,ut,h.cz,t,f0,m,u6,o];rcases alignedPay with g0|g0;linarith only[J,y,erz,u3,d,n,ezr,u4,u9,u5,h.cz,t,f0,m,g0,o];linarith only[J,g0,d,re,x,n,erz,u7,j,ut,h.cz,t,f0,m,u6,o];linarith only[J,y,d,u6,ezr,n,erz,u7,j,ut,h.cz,t,f0,m,u3,o]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
        linarith only[J,r0,l,ez,av,n,u4,vr,uv,ut,h.cz,t,f0,m,p0,o]
    ·rcases h.cash67 with l|⟨l,i0⟩;exact q1 Afw 0 j l;linarith only[J,v8,u5,ezr,ur,n,erz,i0,av,v2,h.cz,t,f0,m,d,o]
   ·linarith only[J,m,v2,ez,az,v8,n,erz,u6,d,ezr,rb,t,f0,h0,o]
  ·have mixZ:=uih (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨s,m⟩
   ·rcases h.fix with j|⟨j,j0,o0⟩;linarith only[J,rb,v2,ez,n,erz,u6,d,j,ut,h.cz,t,f0,m,o];rcases h.cash67 with l|⟨l,i0⟩;exact q1 Afw 0 j l;linarith only[J,v8,v2,d,ur,ezr,n,erz,i0,u5,av,h.cz,t,f0,m,o]
  ·have mixZ:=uiS (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨s,m⟩
   ·linarith only[J,rb,v2,ez,az,v8,n,erz,u6,d,ezr,h.cz,t,f0,m,o]
  ·have mixZ:=ums (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨s,m,h0⟩|⟨s,m,h0⟩|⟨s,m⟩
   ·rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩
    ·rcases h.fix with l|⟨l,i0,u0⟩;obtain c0|c0:=h.byR74 7;linarith only[kwz,c0,u5,ez,o];linarith only[J,l,c0,j,n,h.b0,h.so,u4,v1,ut,h.cz,t,f0,h0,h.q.he.2,s];rcases h.cash67 with c0|⟨c0,k0⟩;exact q1 Afw 1 c0 l;rcases h.uCases with x|⟨x,p0,x0,y0,f1⟩;obtain y|y:=h.byR74 7;linarith only[kwz,u5,ez,y,o];linarith only[J,l,x,y,j,n,h.b0,h.so,u4,v1,h.cz,t,f0,h0,h.q.he.2,s];obtain y|y:=h.byR74 7;linarith only[kwz,u5,ez,y,o];linarith only[J,h.q.he.2,k0,y,u4,n,f1,v1,av,j,h.cz,t,f0,h0,um,o]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
     rcases h.neg hz with l|⟨l,i0⟩;linarith only[J,l,ez,ut,u4,n,h.b0,h.so,v1,uv,h.cz,t,f0,h0,j,o];linarith only[J,uv,ez,u4,n,kz,i0,v1,j,ut,h.cz,t,f0,h0,o]
   ·linarith only[J,m,ez,kwz,n,u4,uk,v1,uv,ut,t,f0,h0,kz,o]
   ·linarith only[J,ez,kwz,n,u4,uk,v1,uv,ut,h.cz,t,f0,m,kz,s]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hL
  have x:=h.q.hi
  have d:=h.q.hc
  have u1:=h.pay.pos
  have u3:=h.pay.floor
  have u5:=h.q.he.1
  have u6:=h.q.he.2
  have u7:=h.q.hv.2
  have u9:=h.q.hK
  have v0:=h.q.hv.1
  have v1:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨o,f0⟩|⟨o,f0⟩|⟨o,f0,s0⟩|⟨o,f0,s0⟩|⟨o,f0⟩
  ·obtain ⟨s,m⟩:=ust mix o
   rcases h.cash67 with j|⟨j,j0⟩;rcases hf with l|l;obtain c0|c0:=h.byR74 63;obtain y|y:=step53 p 2509;obtain t|t:=ubV hb0 (by decide) (-49);exact q8 AfM 4 u3 u6 u9 h.q.ha v0 c0 u7 y t;linarith only[J,u9,l,v0,u3,c0,d,av,u7,t,j,ut,h.cz,n,f0,m,hg];obtain t|t:=step53 w (-646);obtain g0|g0:=ubV hb0 (by decide) (-49);linarith only[J,lf,ie,u7,ut,c0,d,l,hg,j,uk,h.cz,n,f0,m,g0];linarith only[J,c0,l,ie,lf,ut,u7,d,g0,hg,t,j,h.cz,n,f0,m];obtain g0|g0:=ubV hb0 (by decide) (-49);exact q6 AfG 22 u6 v0 c0 t u9 u7 g0;linarith only[J,u9,l,u6,g0,c0,d,u7,hg,j,ut,h.cz,n,f0,m,y];rcases h.bucket hg with y|⟨y,p0⟩|⟨y,p0⟩|⟨y,p0⟩;obtain t|t:=ubV hb0 (by decide) (-49);linarith only[J,cm,c0,u6,j,ie,y,lf,x,uk,ut,h.cz,n,f0,m,t];linarith only[J,av,cm,uv,y,ie,u6,u3,x,t,uk,ut,h.cz,n,f0,m,c0];linarith only[J,u9,y,p0,x,u3,l,ie,av,u7,lf,j,ut,h.cz,n,f0,m];linarith only[J,x,p0,uv,u6,ie,l,u3,av,lf,uk,j,h.cz,n,f0,m,y];linarith only[J,x,uv,u6,ie,p0,l,u3,av,lf,uk,j,h.cz,n,f0,m,y];linarith only[J,o,l,ie,h.so,x,d,h.b0,u5,av,u1,v1,un,h.cz,n,f0,m,hg];rcases hf with l|l;linarith only[J,ie,l,j0,h.so,u6,d,h.b0,av,u1,x,u9,h.cz,n,f0,m,uk,hg];linarith only[J,ie,l,u5,o,h.so,j,d,h.b0,av,u1,x,un,h.cz,n,f0,m,hg]
  ·obtain ⟨s,m,h0⟩:=uip mix o (by decide)
   rcases hf with j|j;linarith only[J,h.so,o,x,d,h.b0,ie,j,u1,uv,ut,h.cz,n,f0,h0,u5,hg];obtain l|l:=step53 r 70;linarith only[J,v0,o,ie,h.so,h.q.ha,d,h.b0,av,j,u1,v1,l,h.cz,n,f0,h0,hg];rcases h.uCases with c0|⟨c0,k0,t0,r0,j1⟩;rcases h.vCases with y|⟨y,p0,x0,y0,f1,m1⟩;rcases h.bucket hg with t|⟨t,a1⟩|⟨t,a1⟩|⟨t,a1⟩;linarith only[J,cm,o,y,x,ie,l,t,h.b0,h.so,u1,c0,ut,h.cz,n,f0,h0];linarith only[J,av,o,a1,x,j,ie,h.b0,h.so,u5,u1,v1,un,h.cz,n,f0,h0,t];linarith only[J,a1,u5,h.so,h.q.ha,j,o,h.b0,ie,x,u1,av,ut,h.cz,n,f0,h0,t];linarith only[J,o,u5,h.so,h.q.ha,a1,j,h.b0,ie,x,u1,av,ut,h.cz,n,f0,h0,t];linarith only[J,hg,o,y,x,h.so,d,h.b0,p0,j,u1,c0,ut,h.cz,n,f0,h0,ie];linarith only[J,hg,o,u5,t0,k0,h.so,d,h.b0,uv,j,u1,x,h.cz,n,f0,h0,v0]
  ·rcases usu mix o hp (by decide) with ⟨s,m,h0⟩|⟨s,m⟩;rcases hf with j|j;linarith only[J,u1,h.so,j,ie,x,d,h.b0,hg,uv,ut,h.cz,m,s0,h0,u5,o];linarith only[J,u1,h.so,j,ie,u5,x,d,h.b0,av,hg,v1,un,h.cz,m,s0,h0,s];linarith only[J,hw,u3,ie,her,gr,av,cm,x,uv,ut,h.cz,n,s0,m,d,s]
  ·obtain ⟨s,m⟩:=uoU mix o (by decide) (by decide)
   linarith only[J,hw,u3,ie,av,her,gr,ut,cm,uv,x,h.cz,n,s0,m,d,o]
  ·obtain ⟨s,m⟩:=uoU mix o (by decide) (by decide)
   linarith only[J,hw,u3,ie,av,her,gr,uv,cm,x,ut,h.cz,n,f0,m,d,o]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hi
  have n:=h.pay.pos
  have o:=h.q.he.1
  have u0:=h.q.hc
  have u3:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,ubL,ubM,ubq,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·obtain ⟨s,a0⟩:=mixCell
    rcases nu with j|j;linarith only[J,hk,o,h.so,u3,j,u0,h.b0,ie,m,n,av,ut,h.cz,s,wax1,a0,lmu,hg];linarith only[J,h.so,hk,m,j,u0,h.b0,ie,n,uv,ut,h.cz,s,wax1,a0,lmu,o,hg]
   ·obtain ⟨s,a0,h0,n0⟩:=mixCell
    rcases nu with j|j;linarith only[J,hk,o,h.so,u3,j,u0,h.b0,ie,m,n,av,ut,h.cz,wax3,s,hg,n0,wax1];linarith only[J,h.so,hk,m,j,u0,h.b0,ie,n,uv,ut,h.cz,wax3,s,hg,n0,o,wax1]
   ·obtain ⟨s,a0,h0,n0⟩:=mixCell
    rcases nu with j|j
    ·linarith only[J,hk,o,h.so,u3,s,u0,h.b0,ie,m,n,av,ut,h.cz,hg,j,n0,lmu,wax3]
    ·have l:=j
     obtain x|x:=step53 k 10
     ·linarith only[J,hk,ie,h.so,wax0,u0,h.b0,lmu,x,n,uv,ut,h.cz,hg,j,n0,h.q.hv.1,wax3]
     ·rcases h.vCases with d0|⟨d0,p0,x0,y0,f1,m1⟩
      ·rcases h.fix with d|⟨d,a1,l1⟩;linarith only[J,x,hk,o,d0,wax0,u0,m,n,d,ut,h.cz,hg,j,n0,lmu,wax3];rcases h.cash67 with g0|⟨g0,g1⟩;exact q1 Afw 0 d g0;obtain m0|m0:=h.byT74 0;linarith only[J,l1,hk,o,d,wax0,u0,uv,m,lmu,m0,av,h.cz,cm,j,n0,x,wax3];linarith only[J,hk,d0,m0,ie,wax0,u0,x,m,n,h.cz,hg,j,n0,lmu,um,wax3]
      ·have vr:=hv d0
       obtain d|d:=h.byR74 15;linarith only[h.q.he.2,wax0,d0,d,hg,h.q.hv.2,l];linarith only[J,h.so,hk,g0x0,h.b0,m,ie,n,uv,ut,h.cz,cm,n0,wax1,d,d0,wax3]
   ·obtain ⟨s,a0,h0⟩:=mixCell
    linarith only[J,hk,re,ue,ie,g0x0,h.q.hs,h.so,m,n,h.b0,ut,h.cz,cm,wax0,wax2,h0]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain s|s:=nu2;rcases nu with j|j;linarith only[J,hk,o,h.so,u3,s,m,h.b0,ie,cm,n,av,ut,h.cz,y,h.q.hr,y2,lmu2,j,g0x0];linarith only[J,cm,hk,j,o,s,h.so,h.b0,h.pay.pole.1,ie,h.q.hr,u3,h.cz,y,m,n,lmu2,y2,av,g0x0];rcases nu with j|j;linarith only[J,cm,hk,m,s,o,j,h.so,h.b0,h.q.hr,ie,h.pay.pole.1,u3,h.cz,n,y2,lmu,y,av,g0x0];rcases uca nuq2 with l|⟨l,i0⟩;linarith only[J,h.so,hk,m,s,ie,h.b0,cm,n,uv,ut,h.cz,y,y2,l,lmu2,j,o,g0x0];rcases h.bucket hg with x|⟨x,k0⟩|⟨x,k0⟩|⟨x,k0⟩;linarith only[x,g0x0];linarith only[J,h.so,l,m,y2,hk,h.b0,h.q.hs,ie,n,ur,ut,h.cz,i0,k0,rv,y,j,g0x0];linarith only[J,h.so,l,m,k0,y2,h.b0,h.q.hs,ie,n,ur,ut,h.cz,i0,hk,rv,y,j,x];linarith only[J,h.so,l,m,k0,y2,h.b0,h.q.hs,ie,n,ur,ut,h.cz,i0,hk,rv,y,j,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have u2:=h.q.hi
  have u3:=h.q.hv.1
  have u5:=h.q.he.1
  have u8:=h.q.hL
  have u9:=h.q.hv.2
  have v1:=h.pay.floor
  have v2:=h.pay.pos
  have v3:=h.q.he.2
  have v5:=h.q.ha
  have v6:=h.q.hc
  have v7:=high.w2
  have v8:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have paired:=unV (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,ubL,ubM,ubq,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact q8 AfK 13 hw m h.b0 u9 u3 h.so v5 wax0 hg
   ·exact q8 AfK 14 u3 v5 u9 wax0 h.b0 hw h.so m hg
   ·obtain ⟨s,a0,t⟩:=mixCell
    linarith only[J,hw,u3,ut,av,ie,h.so,v6,h.b0,v5,hg,m,v2,h.cz,wax1,wax2,t,wax0]
   ·obtain ⟨s,a0⟩:=mixCell
    linarith only[J,ie,m,h.so,u5,u2,v6,h.b0,av,hg,v2,v8,un,h.cz,u8,wax1,a0,wax0]
   ·obtain ⟨s,a0,t,n0⟩:=mixCell
    linarith only[J,ie,m,h.b0,h.so,u5,u2,v6,av,v2,n0,v8,un,h.cz,wax1,wax3,hg,wax0]
   ·obtain ⟨s,a0,t⟩:=mixCell
    obtain j|j:=h.byR74 22;obtain l|l:=step53 r 44;exact q8 AfK 15 u9 u3 h.so l v5 m h.b0 hg wax0;rcases h.vCases with n|⟨n,k0,t0,r0,j1,n1⟩;linarith only[J,l,m,v2,v5,la,v6,h.b0,n,j,hg,av,ut,h.cz,u8,wax2,t,wax0];linarith only[v3,m,k0,r0,hg,j,wax0];rcases h.uCases with l|⟨l,i0,u0,q0,z0⟩;linarith only[J,j,ie,g0x0,cm,h.b0,v2,l,u2,u5,ut,h.cz,u8,wax2,t,h.so,wax0];obtain n|n:=step53 r 46;linarith only[h.b0,m,h.so,u0,ie,n,j,u3,hg,wax0];linarith only[J,n,v2,i0,h.so,u5,g0x0,uv,cm,u2,h.b0,l,h.cz,u8,wax2,t,wax0]
   ·obtain ⟨s,a0,t,_⟩:=mixCell
    rcases h.ubv high with ⟨j,j0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0,c1⟩|⟨j,j0,o0,l0,c1⟩
    ·rcases h.cash67 with l|⟨l,i0⟩;exact q1 Afw 0 j l;obtain n|n:=h.byR74 21;obtain o|o:=h.byT74 23;obtain x|x:=step53 r 42;exact q6 AfG 14 ie hg v5 u3 lm x u9;rcases h.vCases with d|⟨d,g1,w1,x1,r1,y1⟩;rcases h.uCases with m0|⟨m0,u1,o1,z1,a2⟩;obtain v0|v0:=h.byT74 22;linarith only[J,v0,cm,d,x,lm,g0x0,u2,i0,m,n,m0,h.cz,wax1,wax2,t,wax0];obtain w0|w0:=step53 k 53;linarith only[J,w0,o,cm,n,m,lm,g0x0,d,i0,m0,h.cz,wax1,wax2,t,x,wax0];linarith only[J,w0,o,v3,m,u2,v6,av,i0,hg,un,h.cz,wax1,wax2,t,n,wax0];exact q6 AfG 15 u9 hg n lm u3 o1 v3;exact q1 Afw 0 j r1;obtain x|x:=step53 r 42;exact q6 AfG 16 u3 v5 x hg lm u9 ie;rcases h.vCases with d|⟨d,g1,w1,x1,r1,y1⟩;rcases h.uCases with m0|⟨m0,u1,o1,z1,a2⟩;obtain v0|v0:=step53 p 30;obtain w0|w0:=step53 i 0;linarith only[m,w0,v0,lm,g0x0,x,n,v1,wax0];obtain d1|d1:=step53 T 99;obtain e1|e1:=step53 k 52;linarith only[e1,ie,m,lm,g0x0,u3,u9,wax0];linarith only[v3,d1,e1,w0,g0x0,i0,m,v0,un,n,wax0];obtain e1|e1:=step53 k 52;exact q8 AfK 16 u9 ie lm g0x0 u3 e1 m wax0;linarith only[J,w0,cm,ie,m,e1,d,g0x0,wax0,i0,v1,x,h.cz,wax1,wax2,t,m0];obtain w0|w0:=step53 i 0;linarith only[J,cm,o,x,m,w0,d,g0x0,m0,n,v1,lm,h.cz,wax1,wax2,t,wax0];linarith only[J,v0,o,ie,w0,g0x0,u9,lm,x,m,m0,h.cz,wax1,wax2,t,cm,wax0];exact q6 AfG 17 o1 hg v3 lm u9 n u3;exact q2 Afy 16 r1 o un;rcases h.uCases with o|⟨o,p0,x0,y0,f1⟩;obtain x|x:=step53 k 53;linarith only[J,u3,cm,v1,m,g0x0,n,i0,ie,x,o,h.cz,wax1,wax2,t,lm,wax0];rcases h.vCases with d|⟨d,g1,w1,x1,r1,y1⟩;obtain m0|m0:=ubS (ubj a) (by decide) 0;linarith only[J,v1,u2,m0,u5,ay,m,g0x0,ie,i0,wax0,o,h.cz,wax1,wax2,t,n,cm];obtain v0|v0:=step53 T 91;linarith only[J,v0,u2,wax0,ya,m,g0x0,d,i0,m0,x,o,h.cz,wax1,wax2,t,u5,cm];linarith only[J,x,v0,n,u2,o,m,g0x0,u5,v1,d,h.cz,wax1,wax2,t,cm,wax0];exact q1 Afw 1 r1 j;obtain x|x:=step53 k 53;obtain d|d:=ubS (ubj a) (by decide) 1;linarith only[u3,n,lm,m,g0x0,ay,d,x,ie,wax0];obtain m0|m0:=step53 r 44;linarith only[u3,ie,d,lm,ya,m0,n,hg];linarith only[J,u3,cm,high.w5,m,g0x0,v1,i0,ie,x,um,h.cz,wax1,wax2,t,m0,wax0];obtain d|d:=step53 r 44;linarith only[wax0,x0,m,d,x,hg];obtain m0|m0:=h.byR74 22;linarith only[J,v1,u2,wax0,cm,g0x0,uv,i0,m0,x,o,h.cz,wax1,wax2,t,d,m];linarith only[J,v1,u2,wax0,u5,m,m0,uv,i0,x,g0x0,o,h.cz,wax1,wax2,t,cm]
    ·obtain l|l:=h.byR74 21;obtain n|n:=step53 r 42;exact q7 AfI 1 u3 u9 j0 n lm hg m v5;rcases h.vCases with o|⟨o,p0,x0,y0,f1,m1⟩;linarith only[J,l0,m,n,o0,ie,cm,g0x0,o,j,ut,h.cz,wax1,wax2,t,l,wax0];exact q7 AfI 2 m o l v7 hg u9 p0 v3;rcases h.vCases with n|⟨n,k0,t0,r0,j1,n1⟩;rcases h.ueM high with ⟨o,p0⟩|o|⟨o,p0,x0,y0⟩|⟨o,p0,x0,y0⟩;exact q1 Afw 0 o j;linarith only[J,l0,u5,u2,l,g0x0,cm,m,ie,j,ut,h.cz,wax1,wax2,t,o,wax0];obtain x|x:=ubS (ubj a) (by decide) 0;linarith only[p0,x,ay];obtain d|d:=step53 p 189;linarith only[J,y0,j0,n,d,ie,g0x0,cm,l,j,ut,h.cz,wax1,wax2,t,m,wax0];linarith only[J,j0,m,n,u5,v6,p0,d,u2,j,ut,h.cz,wax1,wax2,t,cm,wax0];linarith only[J,y0,cm,j0,m,l,g0x0,n,x0,j,ut,h.cz,wax1,wax2,t,u2,wax0];linarith only[J,l0,m,n,l,g0x0,u2,cm,ie,uv,ut,h.cz,wax1,wax2,t,k0,wax0]
    ·rcases h.vCases with l|⟨l,i0,u0,q0,z0,k1⟩;obtain n|n:=step53 k 53;linarith only[lm,n,g0x0,v3,j0,l,m,wax0];linarith only[J,l0,hg,o0,v3,u2,v6,n,l,j,ut,h.cz,wax1,wax2,t,m,wax0];exact q6 AfG 13 u2 l o0 v3 v7 i0
    ·linarith only[J,l0,lm,u3,m,j0,g0x0,cm,ie,u5,j,ut,h.cz,wax1,wax2,t,wax0]
    ·linarith only[J,l0,cm,u5,j0,ie,m,g0x0,u3,lm,j,ut,h.cz,wax1,wax2,t,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨s,a0⟩:=mixCell
     rcases h.ubv high with ⟨j,j0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0,c1⟩|⟨j,j0,o0,l0,c1⟩;linarith only[J,j0,av,u5,v7,ie,g0x0,lm,cm,m,v1,u2,h.cz,u8,y7,a0,wax0];linarith only[J,l0,m,u2,j0,u5,g0x0,cm,u3,j,ut,h.cz,u8,y7,a0,v7,wax0];linarith only[J,l0,u2,cm,high.w5,v7,g0x0,ie,j,lm,ut,h.cz,u8,y7,a0,m,wax0];linarith only[J,l0,u3,cm,m,j0,g0x0,u5,lm,j,ut,h.cz,u8,y7,a0,ie,wax0];linarith only[J,l0,u5,cm,j0,m,g0x0,u3,lm,j,ut,h.cz,u8,y7,a0,ie,wax0]
    ·obtain ⟨s,a0⟩:=mixCell
     linarith only[J,ge8,v1,ie,lm,u3,m,g0x0,u5,cm,v7,av,ut,h.cz,u8,wax1,a0]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[J,av,m,u5,g0x1,u2,lm,h.b0,ie,h.so,v2,v8,un,h.cz,u8,y,y2,g0x0]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[J,av,g0x1,u5,u2,lm,m,h.b0,ie,h.so,v2,v8,un,h.cz,u8,y,y2,g0x0]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[J,av,m,u5,u2,g0x1,lm,h.b0,ie,h.so,v2,v8,un,h.cz,u8,y,y2,g0x0]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBRn:MixRules62 .aux 64 ⟨180480,90240,-137088,66416,47248,-113664,-23824,0,9187,137088,0,11712,-41232,6650,3186,4851,0⟩ 929:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hc
  have x:=h.q.hL
  have u1:=h.q.hi
  have u2:=h.q.hX
  have u5:=h.q.he.2
  have u6:=h.q.hv.1
  have u7:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨o,f0,s0,b1⟩|⟨o,f0⟩|⟨o,f0⟩|⟨o,f0⟩|⟨o,f0⟩
  ·have mixZ:=uo5 (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨s,m,n,n0⟩|⟨s,m,n,n0,i1⟩;linarith only[J,o,re,erz,ezr,t,h.bi,u7,u6,h.cz,f0,s0,n0];linarith only[J,o,re,erz,ezr,t,h.bi,u7,u6,f0,s0,i1,n0]
  ·have mixZ:=ukU (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨s,m⟩|⟨s,m,n⟩;linarith only[J,u6,u7,t,h.bi,erz,ezr,re,h.cz,x,u2,m,o];linarith only[J,m,u6,u7,t,h.bi,erz,ezr,re,x,u2,n,o]
  ·have mixZ:=uih (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨s,m⟩
   ·linarith only[J,u6,u7,ezr,t,h.bi,erz,re,h.cz,x,u2,m,o]
  ·have mixZ:=uiS (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨s,m⟩
   ·linarith only[J,u6,u7,ezr,t,h.bi,erz,re,h.cz,x,u2,m,o]
  ·have mixZ:=ums (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨s,m,n⟩|⟨s,m,n⟩|⟨s,m⟩
   ·obtain j|j:=h.byR74 7
    ·linarith only[kwz,j,u6,ez,o]
    ·rcases h.uCases with l|⟨l,i0,u0,q0,z0⟩
     ·rcases h.ucJ with ⟨c0,k0⟩|⟨c0,k0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩
      ·obtain d0|d0:=h.byT74 0;exact q2 Afy 2 c0 l d0;obtain y|y:=step53 k 0;linarith only[J,h.so,j,y,t,h.bi,d0,ez,u6,h.cz,x,m,n,s];linarith only[J,kz,j,u1,t,h.bi,y,d0,ez,h.cz,x,m,n,o]
      ·obtain d0|d0:=ubS (ubj a) (by decide) 0
       ·rcases h.vCases with y|⟨y,a1,l1,t1,p1,b2⟩
        ·obtain d|d:=step53 r 16;linarith only[J,y,ut,j,h.q.hK,t,h.bi,h.so,u1,d,h.cz,x,m,n];linarith only[J,ay,u5,d,k0,t,h.bi,y,u1,ut,h.cz,x,m,n,d0,s]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
         linarith only[J,ut,ez,j,u1,t,h.bi,kz,y,h.cz,x,m,n,o]
       ·obtain y|y:=step53 k 0
        ·obtain d|d:=step53 r 16;linarith only[J,h.so,j,d,t,kz,h.bi,u1,ut,h.cz,x,m,n,o];linarith only[J,h.so,ez,d,t,h.b0,y,ut,h.cz,x,m,n,u6,s]
        ·rcases h.vCases with d|⟨d,g1,w1,x1,r1,y1⟩
         ·linarith only[J,ez,j,u1,t,h.bi,y,d,ut,h.cz,x,m,n,o]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
          linarith only[d0,g1,ya]
      ·linarith only[J,u1,h.so,ez,k0,t,h.bi,t0,u5,ut,h.cz,x,m,n,o]
      ·linarith only[J,h.so,ez,k0,t,h.bi,t0,u5,ut,h.cz,x,m,n,u1,o]
      ·linarith only[J,u1,h.so,ez,k0,t,h.bi,t0,u5,ut,h.cz,x,m,n,o]
      ·linarith only[J,u5,h.so,k0,t,t0,u1,h.bi,ut,h.cz,x,m,n,ez,o]
      ·linarith only[J,u1,h.so,t0,k0,t,h.bi,ez,ut,h.cz,x,m,n,u5,o]
     ·linarith only[J,u5,j,i0,t,h.bi,z0,uv,h.cz,x,m,n,l,o]
   ·obtain j|j:=h.byR74 7
    ·linarith only[kwz,j,u6,ez,o]
    ·rcases h.uCases with l|⟨l,i0,u0,q0,z0⟩
     ·rcases h.ucJ with ⟨c0,k0⟩|⟨c0,k0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩
      ·obtain d0|d0:=h.byT74 0;exact q2 Afy 4 l d0 c0;obtain y|y:=step53 k 0;linarith only[J,m,h.so,j,y,t,h.bi,d0,ez,u6,x,u2,n,s];linarith only[J,m,j,u1,t,h.bi,y,d0,ez,kz,x,u2,n,o]
      ·obtain d0|d0:=ubS (ubj a) (by decide) 0
       ·rcases h.vCases with y|⟨y,a1,l1,t1,p1,b2⟩
        ·obtain d|d:=step53 r 16;linarith only[J,m,y,ut,j,h.q.hK,t,h.bi,h.so,u1,d,x,u2,n];linarith only[J,m,u5,d,k0,t,h.bi,y,u1,ut,ay,x,u2,n,d0,s]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
         linarith only[J,m,ez,j,u1,t,h.bi,kz,y,ut,x,u2,n,o]
       ·obtain y|y:=step53 k 0
        ·obtain d|d:=step53 r 16;linarith only[J,m,h.so,j,d,t,kz,h.bi,u1,ut,x,u2,n,o];linarith only[J,m,h.so,ez,d,t,h.b0,y,ut,x,u2,n,u6,s]
        ·rcases h.vCases with d|⟨d,g1,w1,x1,r1,y1⟩
         ·linarith only[J,m,j,u1,t,h.bi,y,d,ut,ez,x,u2,n,o]
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
          exact q2 Afy 21 g1 d0 ya
      ·linarith only[J,m,h.so,ez,k0,t,h.bi,t0,u5,ut,u1,x,u2,n,o]
      ·linarith only[J,m,h.so,ez,k0,t,h.bi,t0,u5,ut,x,u2,n,u1,o]
      ·linarith only[J,m,h.so,ez,k0,t,h.bi,t0,u5,ut,u1,x,u2,n,o]
      ·linarith only[J,m,h.so,k0,t,t0,u1,h.bi,ut,u5,x,u2,n,ez,o]
      ·linarith only[J,m,h.so,t0,k0,t,h.bi,ez,ut,u1,x,u2,n,u5,o]
     ·linarith only[J,m,u5,j,i0,t,h.bi,z0,uv,x,u2,n,l,o]
   ·linarith only[J,u5,ez,kwz,t,h.bi,u6,kz,ut,h.cz,x,u2,m,s]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hi
  have n:=h.q.hL
  have t:=h.q.hX
  have y:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨o,f0⟩|⟨o,f0⟩|⟨o,f0,s0⟩|⟨o,f0,s0⟩|⟨o,f0⟩
  ·obtain ⟨s,l⟩:=ust mix o
   rcases hf with j|j;linarith only[J,m,j,ie,h.q.hK,h.so,h.q.hc,h.bi,h.q.hv.2,ut,h.cz,n,t,l,hg];linarith only[J,o,j,y,h.so,h.q.ha,h.q.hc,h.bi,m,h.q.hv.1,ut,h.cz,n,t,l,hg]
  ·obtain ⟨s,l,x⟩:=uip mix o (by decide)
   rcases h.far1 hg more o with j|j;linarith only[J,h.so,o,m,her,gr,h.bi,ie,h.q.hc,ut,h.cz,n,j,x,y];linarith only[J,h.so,o,m,gr,ie,h.bi,cm,y,ut,h.cz,n,t,x,j]
  ·rcases usu mix o hp (by decide) with ⟨s,l,x⟩|⟨s,l⟩;linarith only[J,h.so,ie,her,gr,h.bi,y,m,h.q.hc,ut,h.cz,l,t,x,o];linarith only[J,hw,ef,ie,h.q.he.2,gr,h.bi,cm,m,ut,h.cz,n,t,l,s]
  ·obtain ⟨s,l⟩:=uoU mix o (by decide) (by decide)
   linarith only[J,hw,ef,ie,h.q.he.2,gr,h.bi,ut,cm,m,h.cz,n,t,l,o]
  ·obtain ⟨s,l⟩:=uoU mix o (by decide) (by decide)
   linarith only[J,hw,ef,ie,h.q.he.2,gr,h.bi,cm,m,ut,h.cz,n,t,l,o]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hv.1
  have n:=h.q.hi
  have o:=h.q.he.1
  have u0:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,ubL,ubM,ubq,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·obtain ⟨s,a0⟩:=mixCell
    rcases nu with j|j;linarith only[J,hk,o,h.so,h.q.ha,j,u0,h.bi,n,m,ut,h.cz,xmu,hX,a0,lmu,hg];linarith only[J,h.so,hk,j,u0,h.bi,ie,m,ut,h.cz,s,hX,a0,lmu,hg]
   ·obtain ⟨s,a0,h0,n0⟩:=mixCell
    rcases nu with j|j;linarith only[J,hk,o,h.so,h.q.ha,j,u0,h.bi,n,m,ut,h.cz,s,hg,n0,xmu,wax1];linarith only[J,h.so,hk,j,u0,h.bi,ie,m,ut,h.cz,s,hg,n0,xmu,wax1]
   ·obtain ⟨s,a0,h0,n0⟩:=mixCell
    rcases nu with j|j
    ·linarith only[J,hk,o,h.so,h.q.ha,wax2,u0,h.bi,n,m,ut,h.cz,hg,j,n0,xmu,lmu]
    ·have l:=j
     rcases h.uCases with x|⟨x,k0,t0,r0,j1⟩
     ·obtain d0|d0:=step53 k 9
      ·linarith only[h.q.hv.2,hk,h.so,wax0,d0,hg,h.b0,l,m]
      ·obtain d|d:=h.byR74 15
       ·linarith only[J,d0,hk,h.q.he.2,lmu,wax0,u0,h.bi,d,ut,h.cz,hg,j,n0,xmu,h.q.hv.2]
       ·obtain g0|g0:=step53 k 10
        ·linarith only[J,hk,wax2,h.so,cm,g0x0,h.b0,d,g0,ut,h.cz,ie,n0,wax1,m]
        ·rcases h.vCases with m0|⟨m0,u1,o1,z1,a2,d2⟩
         ·linarith only[J,g0,hk,o,m0,wax0,u0,h.bi,n,ut,h.cz,hg,j,n0,xmu,lmu]
         ·have vr:=hv m0
          linarith only[J,h.so,hk,m0,wax2,g0x0,h.bi,n,ie,ut,h.cz,cm,n0,wax1,d]
     ·obtain d0|d0:=step53 k 10;obtain d|d:=h.byR74 15;rcases h.cash67 with g0|⟨g0,g1⟩;exact q1 Afw 0 k0 g0;obtain m0|m0:=step53 k 9;linarith only[hk,wax0,h.b0,m,h.q.hv.2,m0,hg,h.so,l];linarith only[J,hk,h.q.he.2,d,h.bi,wax0,u0,lmu,m0,uv,ut,h.cz,hg,j,n0,xmu,x];linarith only[J,m,hk,wax2,h.so,k0,cm,g0x0,h.b0,d0,wax1,d,h.cz,ie,n0,um];linarith only[J,d0,hk,o,k0,wax0,u0,h.bi,uv,n,h.cz,hg,j,n0,xmu,lmu,x]
   ·obtain ⟨s,a0,h0⟩:=mixCell
    linarith only[J,h.bi,h.q.hr,re,h.q.hK,ie,g0x0,h.so,n,ut,h.cz,wax1,cm,wax0,h0]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain s|s:=nu2;linarith only[J,hk,o,h.so,h.q.ha,s,m,h.bi,n,cm,ut,h.cz,xmu2,hX,y2,lmu2,g0x0];rcases uca nuq2 with j|⟨j,j0⟩;linarith only[J,h.so,hk,s,ie,h.bi,cm,m,ut,h.cz,xmu2,y2,j,lmu2,g0x0];rcases nu with l|l;linarith only[J,j,o,y2,h.q.ha,l,m,h.bi,n,cm,ut,h.cz,j0,h.so,xmu,lmu,hk,g0x0];rcases h.bucket hg with x|⟨x,k0⟩|⟨x,k0⟩|⟨x,k0⟩;linarith only[x,g0x0];linarith only[J,h.so,j,n,y2,hk,h.bi,o,m,ut,h.cz,j0,k0,rv,xmu2,g0x0];linarith only[J,h.so,j,n,k0,y2,h.bi,o,m,ut,h.cz,j0,hk,rv,xmu2,x];linarith only[J,h.so,j,n,k0,y2,h.bi,o,m,ut,h.cz,j0,hk,rv,xmu2,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=high.eq
  have x:=h.q.hX
  have d:=h.q.hv.1
  have u3:=h.q.hi
  have u6:=h.q.hL
  have u7:=h.q.he.1
  have u8:=h.q.ha
  have v0:=h.q.hv.2
  have v1:=h.q.hc
  have v2:=h.q.he.2
  have v3:=h.q.hp
  have v4:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have paired:=unV (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,ubL,ubM,ubq,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact q8 AfK 13 hw n h.b0 v0 d h.so u8 wax0 hg
   ·exact q8 AfK 14 d u8 v0 wax0 h.b0 hw h.so n hg
   ·obtain ⟨s,a0,h0⟩:=mixCell
    linarith only[J,hw,d,ut,la,h.so,v1,ie,u8,hg,n,h.cz,wax1,x,h0,wax0]
   ·obtain ⟨s,a0⟩:=mixCell
    obtain j|j:=step53 r 57;linarith only[J,ie,n,d,u8,h.so,v1,v2,j,hg,ut,h.cz,u6,x,a0,wax0];rcases h.uCases with l|⟨l,i0,u0,q0,z0⟩;obtain m|m:=step53 k 35;obtain t|t:=step53 e 0;linarith only[h.so,m,j,h.b0,t,d,ie,wax0];obtain o|o:=ubS v3 (by decide) 28;linarith only[o,v2,j];linarith only[J,o,cm,m,g0x0,h.bi,t,h.so,d,ut,h.cz,u6,x,a0,wax0];rcases h.vCases with t|⟨t,p0,x0,y0,f1,m1⟩;linarith only[J,cm,j,u3,g0x0,h.bi,m,t,wax0,ut,h.cz,u6,x,a0,ie];linarith only[J,t,h.so,hg,u3,v1,h.bi,p0,wax0,n,ut,h.cz,u6,x,a0,ie];linarith only[J,h.so,i0,u7,u3,v1,h.bi,wax0,u0,hg,n,d,h.cz,u6,x,a0,uv]
   ·obtain ⟨s,a0,h0,n0⟩:=mixCell
    linarith only[J,d,n,h.bi,h.so,u7,u3,v1,av,n0,h.pay.pole.1,un,h.cz,wax1,wax2,hg,wax0]
   ·obtain ⟨s,a0,h0⟩:=mixCell
    obtain j|j:=ubS v3 (by decide) 22;obtain l|l:=step53 r 44;exact q8 AfK 15 v0 d h.so l u8 n h.b0 hg wax0;linarith only[J,la,n,l,j,v1,ut,hg,d,h.cz,u6,wax1,h0,wax0];linarith only[J,j,ie,g0x0,cm,h.bi,u3,u7,ut,h.cz,u6,wax1,h0,h.so,wax0]
   ·obtain ⟨s,a0,h0,_⟩:=mixCell
    rcases h.ubv high with ⟨j,j0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0,c1⟩|⟨j,j0,o0,l0,c1⟩;rcases h.vCases with l|⟨l,i0,u0,q0,z0,k1⟩;obtain m|m:=h.byT74 0;obtain t|t:=step53 k 53;rcases h.cash67 with o|⟨o,a1⟩;exact q1 Afw 0 j o;obtain g0|g0:=step53 e 0;linarith only[d,g0,n,g0x0,ie,t,lm,wax0];obtain m0|m0:=ubS v3 (by decide) 21;linarith only[hg,m0,v0,av,d,lm,j,m,v2];linarith only[J,cm,high.w5,m0,g0x0,h.bi,g0,j,um,h.cz,wax1,x,h0,l,wax0];linarith only[J,m,av,j,n,g0x0,u7,uv,t,u3,cm,h.cz,wax1,x,h0,h.bi,wax0];rcases h.cash67 with t|⟨t,p0⟩;exact q1 Afw 1 t j;obtain o|o:=ubS v3 (by decide) 21;obtain g0|g0:=step53 r 42;linarith only[ie,u8,hg,d,lm,v0,g0];linarith only[J,n,cm,l,g0,lm,g0x0,h.bi,m,o,h.cz,wax1,x,h0,wax0];obtain g0|g0:=step53 k 53;linarith only[J,cm,ie,m,n,g0x0,h.bi,o,g0,l,h.cz,wax1,x,h0,lm,wax0];linarith only[J,u7,u3,wax0,g0x0,h.bi,l,m,g0,h.cz,wax1,x,h0,o,cm];exact q1 Afw 0 j z0;obtain l|l:=ubS v3 (by decide) 21;obtain m|m:=step53 r 42;exact q7 AfI 1 d v0 j0 m lm hg n u8;rcases h.vCases with t|⟨t,p0,x0,y0,f1,m1⟩;linarith only[J,n,m,o0,cm,g0x0,h.bi,t,ut,h.cz,wax1,x,h0,l,wax0];exact q7 AfI 2 n t l v4 hg v0 p0 v2;rcases h.vCases with m|⟨m,k0,t0,r0,j1,n1⟩;linarith only[J,j0,m,u7,l,g0x0,h.bi,cm,n,ut,h.cz,wax1,x,h0,u3,wax0];linarith only[J,n,m,l,g0x0,h.bi,u3,cm,ie,ut,h.cz,wax1,x,h0,k0,wax0];rcases h.vCases with l|⟨l,i0,u0,q0,z0,k1⟩;obtain m|m:=step53 k 53;linarith only[lm,m,g0x0,v2,j0,l,n,wax0];linarith only[J,u8,o0,v2,u3,v1,h.bi,m,l,ut,h.cz,wax1,x,h0,n,wax0];exact q6 AfG 13 u3 l o0 v2 v4 i0;rcases h.vCases with l|⟨l,i0,u0,q0,z0,k1⟩;obtain m|m:=ubS (ubj a) (by decide) 0;linarith only[lm,d,n,ay,j0,ie,m];obtain t|t:=step53 k 53;obtain o|o:=ubS v3 (by decide) 21;linarith only[lm,d,ya,v0,hg,m,o,v2];obtain g0|g0:=ubS (ubj a) (by decide) 1;linarith only[ie,lm,o,n,t,g0x0,g0,d,ay,wax0];obtain m0|m0:=step53 r 44;linarith only[ie,lm,m0,d,hg,g0,o,ya];linarith only[J,ie,t,cm,m0,g0x0,h.bi,high.w5,ut,h.cz,wax1,x,h0,l,wax0];linarith only[J,u7,t,j0,u3,v1,h.bi,l,hg,ut,h.cz,wax1,x,h0,wax0,n];linarith only[l,v4,ie,j0,i0];rcases h.vCases with l|⟨l,i0,u0,q0,z0,k1⟩;obtain m|m:=ubS (ubj a) (by decide) 0;linarith only[j0,ie,n,d,lm,ay,m];obtain t|t:=step53 k 53;obtain o|o:=ubS v3 (by decide) 21;linarith only[hg,o,v0,v2,lm,m,ya,d];obtain g0|g0:=ubS (ubj a) (by decide) 1;linarith only[n,d,g0,t,g0x0,ie,o,ay,lm,wax0];obtain m0|m0:=step53 r 44;linarith only[lm,hg,d,o,g0,m0,ya,ie];linarith only[J,m0,high.w5,l,cm,g0x0,h.bi,t,ut,h.cz,wax1,x,h0,ie,wax0];linarith only[J,n,t,ie,l,wax0,v1,h.bi,j0,ut,h.cz,wax1,x,h0,u3,hg];linarith only[j0,ie,l,v4,i0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨s,a0⟩:=mixCell
     linarith only[J,u3,lm,n,ie,g0x0,h.bi,u7,cm,v4,ut,h.cz,u6,x,a0,wax0]
    ·obtain ⟨s,a0⟩:=mixCell
     linarith only[J,ge8,n,lm,u3,ie,g0x0,h.bi,u7,cm,v4,ut,h.cz,u6,x,a0]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[J,u3,n,u7,g0x1,u8,lm,h.bi,ie,h.so,ut,h.cz,u6,x,y2,g0x0]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[J,u3,g0x1,u7,u8,lm,n,h.bi,ie,h.so,ut,h.cz,u6,x,y2,g0x0]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[J,u3,n,u7,u8,g0x1,lm,h.bi,ie,h.so,ut,h.cz,u6,x,y2,g0x0]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBRo:MixRules62 .psi 64 ⟨40238834918133632,36755116199082240,-52259985089446144,11699148438212280,24490552836044200,-36189701274256480,-8420269020854536,0,1461076413078462,52259985089446144,536635443226304,781621189047008,-12983973540585944,0,1244574383026055,0,0⟩ 1334279334746954:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.q.hL
  have y:=h.q.hv.1
  have u1:=h.q.hr
  have u2:=h.q.he.1
  have u4:=h.limit
  have u5:=h.pay.pole.1
  have u6:=h.q.hv.2
  have u8:=h.q.hi
  have u9:=hz.hw
  have v3:=h.pay.pos
  have v6:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨o,f0,s0,b1⟩|⟨o,f0⟩|⟨o,f0⟩|⟨o,f0⟩|⟨o,f0⟩
  ·have mixZ:=uAHp (by decide) o mix (by decide)
   obtain ⟨s,m,h0,n0⟩:=mixZ
   linarith only[J,o,re,erz,ezr,n,h.bi,u8,v3,u5,y,f0,n0]
  ·have mixZ:=uuq (by decide) o mix (by decide)
   try simp only[ubq,psiSpec] at mixZ
   obtain ⟨s,m⟩:=mixZ
   rcases h.fix with j|⟨j,j0,o0⟩
   ·rcases h.noGPay with l|⟨l,i0⟩|l
    ·linarith only[J,y,ez,az,u9,n,h.bi,l,u6,v3,j,ut,t,m,o]
    ·exact q1 Afw 0 l j
    ·rcases h.ucJ with ⟨c0,k0⟩|⟨c0,k0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩
     ·exact q1 Afw 0 c0 j
     ·linarith only[J,l,u4,ez,ezr,u6,n,h.bi,k0,u5,un,t,m,u8,o]
     ·rcases h.ucM with d|d|d|d|⟨d,p0⟩|d|d|d;exact q1 Afw 0 d j;exact q3 AfA 1 d k0;linarith only[J,r0,ezr,y,erz,n,h.bi,u9,u1,ut,t,m,d,o];linarith only[J,d,erz,u4,n,h.bi,u9,u6,u2,j,ut,t,m,u1,o];linarith only[J,d,y,erz,n,h.bi,u5,u4,p0,ezr,u1,t,m,u2,o];linarith only[J,d,j,y,ezr,t0,n,h.bi,erz,u2,ut,t,m,u6,o];linarith only[J,d,u6,u5,n,h.bi,u2,erz,y,ezr,un,t,m,u4,o];linarith only[J,d,u5,u6,u4,ezr,n,h.bi,u2,erz,un,t,m,y,o]
     ·rcases h.zero66 with d|d|d|d;exact q1 Afw 0 d j;exact q3 AfA 0 k0 d;rcases h.ufO c0 k0 with ⟨x,alignedPay⟩|⟨⟨x,a1⟩,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩;rcases alignedPay with g0|g0;linarith only[J,ut,u2,erz,n,h.bi,ezr,x,u1,y,t,m,g0,o];linarith only[J,g0,erz,u1,ez,n,h.bi,u2,j,y,ut,t,m,u4,o];rcases alignedPay with g0|⟨g0,g1⟩;linarith only[J,a1,u2,u1,n,h.bi,ezr,erz,u5,y,t,m,g0,o];linarith only[J,u4,g1,j,u1,n,h.bi,u2,erz,y,ut,t,m,ez,o];linarith only[J,r0,x,y,n,h.bi,j,erz,ezr,ut,t,m,u1,o];rcases alignedPay with g0|g0;linarith only[J,x,u1,u2,erz,n,h.bi,ezr,r0,u5,y,t,m,g0,o];linarith only[J,g0,erz,u6,n,h.bi,y,u4,u2,ezr,ut,t,m,u1,o];rcases alignedPay with g0|g0;linarith only[J,x,u1,r0,u2,n,h.bi,ezr,erz,u5,y,t,m,g0,o];linarith only[J,g0,u2,u4,erz,n,h.bi,j,u6,y,ut,t,m,u1,o];rcases h.zero67 with x|x|x|⟨x,a1⟩|x|x|x;exact q1 Afw 0 x j;exact q3 AfA 0 k0 x;linarith only[J,u1,erz,u2,t0,u8,n,h.bi,d,x,j,ut,t,m,o];linarith only[J,a1,d,y,u1,n,h.bi,u2,ezr,ut,t,m,erz,o];linarith only[J,r0,x,u1,n,h.bi,u2,y,ezr,ut,t,m,erz,o];linarith only[J,x,d,ezr,y,n,h.bi,r0,u2,u5,re,t,m,erz,o];linarith only[J,x,d,u8,y,t0,n,h.bi,j,ezr,ut,t,m,erz,o]
     ·linarith only[J,r0,j,ez,u1,erz,n,h.bi,t0,y,re,ut,t,m,o]
     ·rcases h.vCases with d|⟨d,p0,x0,y0,f1,m1⟩
      ·rcases h.ufO c0 k0 with ⟨x,alignedPay⟩|⟨⟨x,a1⟩,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩;rcases alignedPay with g0|g0;linarith only[J,u9,ut,u2,n,h.bi,x,u1,j,erz,t,m,g0,o];linarith only[J,u4,g0,y,u1,n,h.bi,u2,u6,j,ut,t,m,erz,o];rcases alignedPay with g0|⟨g0,g1⟩;linarith only[J,a1,u1,u2,n,h.bi,ezr,erz,u5,y,t,m,g0,o];linarith only[J,g1,u1,u4,u2,n,h.bi,ezr,erz,u5,y,t,m,u6,o];linarith only[J,r0,x,y,u9,n,h.bi,erz,u1,j,ut,t,m,u6,o];rcases alignedPay with g0|g0;linarith only[J,x,u1,u2,erz,n,h.bi,ezr,r0,u5,y,t,m,g0,o];linarith only[J,g0,re,y,u1,n,h.bi,erz,u4,j,ut,t,m,u6,o];rcases alignedPay with g0|g0;linarith only[J,x,u1,u2,erz,n,h.bi,ezr,r0,u5,y,t,m,g0,o];linarith only[J,g0,u9,y,u1,n,h.bi,erz,u4,j,ut,t,m,u6,o]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
       linarith only[J,r0,erz,ez,av,n,h.bi,u8,vr,uv,ut,t,m,p0,o]
     ·rcases h.ufO c0 k0 with ⟨d,alignedPay⟩|⟨⟨d,p0⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with x|x;linarith only[J,ut,u2,n,h.bi,u1,d,u9,j,erz,t,m,x,o];linarith only[J,u4,x,erz,ez,n,h.bi,y,u1,j,ut,t,m,u2,o];rcases alignedPay with x|⟨x,a1⟩;linarith only[J,p0,u1,u2,n,h.bi,ezr,erz,u5,y,t,m,x,o];linarith only[J,a1,u1,u4,u2,n,h.bi,ezr,erz,u5,y,t,m,u6,o];linarith only[J,r0,d,y,u9,n,h.bi,erz,u1,j,ut,t,m,u6,o];rcases alignedPay with x|x;linarith only[J,d,erz,u2,u1,n,h.bi,ezr,r0,u5,y,t,m,x,o];linarith only[J,x,u1,y,re,n,h.bi,erz,u4,j,ut,t,m,u6,o];rcases alignedPay with x|x;linarith only[J,d,erz,u2,u1,n,h.bi,ezr,r0,u5,y,t,m,x,o];linarith only[J,x,u1,u6,u9,n,h.bi,erz,u4,j,ut,t,m,y,o]
   ·rcases h.cash67 with l|⟨l,i0⟩;exact q1 Afw 0 j l;linarith only[J,v6,y,ezr,u6,n,h.bi,erz,i0,av,u9,t,m,u1,o]
  ·have mixZ:=uih (by decide) o mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨s,m⟩
   ·rcases h.fix with j|⟨j,j0,o0⟩;rcases h.ucJ with ⟨l,i0⟩|⟨l,i0⟩|⟨l,i0,u0,q0⟩|⟨l,i0,u0,q0⟩|⟨l,i0,u0,q0⟩|⟨l,i0,u0,q0⟩|⟨l,i0,u0,q0⟩;exact q1 Afw 0 l j;linarith only[J,rb,u4,ez,ezr,j,n,h.bi,i0,uv,u2,t,m,u8,o];linarith only[J,q0,erz,y,u6,n,h.bi,u9,u1,j,ut,t,m,u4,o];linarith only[J,q0,ezr,y,erz,n,h.bi,u8,h.q.he.2,u5,un,t,m,u4,o];linarith only[J,q0,j,ez,u1,erz,n,h.bi,u0,y,re,ut,t,m,o];linarith only[J,q0,erz,ez,ezr,u2,n,h.bi,u4,u5,un,t,m,u8,o];linarith only[J,q0,erz,ez,ezr,h.q.he.2,n,h.bi,u4,u5,un,t,m,u8,o];rcases h.cash67 with l|⟨l,i0⟩;exact q1 Afw 0 j l;linarith only[J,v6,u9,u1,u6,ezr,n,h.bi,erz,i0,y,av,t,m,o]
  ·have mixZ:=uiS (by decide) o mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨s,m⟩
   ·linarith only[J,rb,u9,ez,az,v6,n,h.bi,erz,y,u1,ezr,t,m,o]
  ·have mixZ:=ums (by decide) o mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨s,m,h0⟩|⟨s,m,h0⟩|⟨s,m⟩
   ·linarith only[J,ez,kwz,n,h.bi,u8,uk,v3,uv,ut,t,h0,kz,o]
   ·linarith only[J,ez,kwz,n,h.bi,u8,uk,v3,uv,ut,t,h0,kz,o]
   ·rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩
    ·obtain l|l:=h.byR74 15;linarith only[kwz,l,y,ez,s];linarith only[J,l,j,n,h.bi,h.so,u8,v3,uk,ut,t,m,h.q.he.2,s]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
     linarith only[J,ut,ez,kwz,u8,n,h.bi,kz,v3,uv,t,m,j,s]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hi
  have n:=h.q.hL
  have x:=h.pay.pos
  have y:=h.q.he.2
  have d:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨o,f0⟩|⟨o,f0⟩|⟨o,f0,s0⟩|⟨o,f0,s0⟩|⟨o,f0⟩
  ·obtain ⟨s,l⟩:=ust mix o
   rcases hf with j|j;linarith only[J,m,j,ie,uk,h.so,h.q.hc,h.bi,x,uv,ut,n,l,y,hg];linarith only[J,o,j,ie,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.1,m,x,av,ut,n,l,hg]
  ·obtain ⟨s,l,t⟩:=uip mix o (by decide)
   rcases hf with j|j;linarith only[J,h.so,o,m,h.q.hc,h.b0,ie,j,x,uv,ut,n,t,h.q.he.1,hg];linarith only[J,h.so,o,h.q.hv.1,h.q.he.1,m,h.q.hc,h.b0,av,j,x,h.pay.pole.1,un,n,t,hg]
  ·rcases usu mix o hp (by decide) with ⟨s,l,t⟩|⟨s,l⟩;linarith only[J,x,h.so,ie,her,gr,h.b0,uv,m,h.q.hc,ut,l,t,um,ef];linarith only[J,hw,d,ie,y,her,gr,h.bi,av,cm,m,uv,ut,n,l,s]
  ·obtain ⟨s,l⟩:=uoU mix o (by decide) (by decide)
   linarith only[J,hw,d,ie,av,y,her,gr,h.bi,ut,cm,uv,m,n,l,o]
  ·obtain ⟨s,l⟩:=uoU mix o (by decide) (by decide)
   linarith only[J,hw,d,ie,av,y,her,gr,h.bi,uv,cm,m,ut,n,l,o]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.pay.pos
  have n:=h.q.he.1
  have o:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,ubL,ubM,ubq,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·obtain ⟨s,x⟩:=mixCell
    rcases nu with j|j;linarith only[J,hk,n,h.so,h.q.ha,j,o,h.b0,ie,l,m,av,ut,s,x,lmu,hg];linarith only[J,h.so,hk,l,j,o,h.b0,ie,m,uv,ut,s,x,lmu,n,hg]
   ·obtain ⟨s,x,d,n0⟩:=mixCell
    rcases nu with j|j;linarith only[J,hk,n,h.so,h.q.ha,j,o,h.b0,ie,l,m,av,ut,s,hg,n0,wax1];linarith only[J,h.so,hk,l,j,o,h.b0,ie,m,uv,ut,s,hg,n0,n,wax1]
   ·obtain ⟨s,x,d,n0⟩:=mixCell
    rcases nu with j|j;linarith only[J,hk,n,h.so,h.q.ha,s,o,h.b0,ie,l,m,av,ut,hg,j,n0,lmu];linarith only[J,h.so,hk,l,s,o,h.b0,ie,m,uv,ut,hg,j,n0,lmu,n]
   ·obtain ⟨s,x,d⟩:=mixCell
    linarith only[J,ur,re,h.q.hs,ie,g0x0,h.b0,h.so,l,m,hk,ut,cm,d,wax0]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain s|s:=nu2;linarith only[J,hk,n,h.so,h.q.ha,s,l,h.b0,ie,cm,m,av,ut,y2,hL,lmu2,g0x0];linarith only[J,h.so,hk,l,s,ie,h.b0,n,cm,m,ut,y2,rv,lmu2,ur,g0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have o:=h.q.hi
  have u3:=h.q.hv.1
  have u5:=h.q.hL
  have u7:=h.q.he.1
  have u8:=h.q.hv.2
  have v1:=h.pay.floor
  have v2:=h.q.ha
  have v5:=h.pay.pos
  have v6:=h.q.he.2
  have v7:=high.w2
  have v8:=h.q.hc
  have v9:=h.q.hp
  have y4:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have paired:=unV (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,ubL,ubM,ubq,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact q8 AfK 13 hw m h.b0 u8 u3 h.so v2 wax0 hg
   ·exact q8 AfK 14 u3 v2 u8 wax0 h.b0 hw h.so m hg
   ·obtain ⟨s,a0,d⟩:=mixCell
    linarith only[J,hw,u3,ut,av,ie,h.so,v8,h.b0,v2,hg,m,v5,wax1,d,wax0]
   ·obtain ⟨s,a0⟩:=mixCell
    obtain j|j:=step53 r 57;linarith only[J,ie,m,u3,v2,h.so,v8,h.b0,j,hg,v5,av,ut,u5,a0,wax0];rcases h.uCases with l|⟨l,x,u0,q0,z0⟩;rcases h.vCases with c0|⟨c0,k0,t0,r0,j1,n1⟩;obtain t|t:=step53 k 35;obtain e0|e0:=step53 e 0;linarith only[h.so,t,j,h.b0,e0,u3,ie,wax0];linarith only[J,v5,u3,h.so,l,t,j,g0x0,h.b0,e0,cm,ut,u5,a0,wax0];linarith only[J,cm,j,o,l,v5,g0x0,h.bi,t,c0,wax0,ut,u5,a0,ie];linarith only[J,c0,h.so,hg,l,o,v5,v8,h.b0,k0,wax0,m,ut,u5,a0,ie];linarith only[J,v5,h.so,x,u7,o,v8,h.b0,wax0,u0,hg,m,u3,u5,a0,uv]
   ·obtain ⟨s,a0,d,n0⟩:=mixCell
    linarith only[J,u3,m,h.b0,h.so,u7,o,v8,av,v5,hg,y4,un,wax1,n0,wax0]
   ·obtain ⟨s,a0,d⟩:=mixCell
    obtain j|j:=ubS v9 (by decide) 22;obtain l|l:=step53 r 44;exact q8 AfK 15 u8 u3 h.so l v2 m h.b0 hg wax0;rcases h.vCases with c0|⟨c0,k0,t0,r0,j1,n1⟩;rcases h.uCases with t|⟨t,p0,x0,y0,f1⟩;linarith only[J,l,m,v5,t,la,v8,h.b0,c0,j,hg,ut,u5,d,wax0];linarith only[v6,m,h.so,x0,u3,h.b0,hg,j,u8,wax0];linarith only[v6,m,k0,r0,hg,j,wax0];rcases h.uCases with l|⟨l,x,u0,q0,z0⟩;linarith only[J,j,ie,g0x0,cm,h.b0,v5,u7,o,h.so,ut,u5,d,l,wax0];obtain c0|c0:=step53 r 46;linarith only[h.b0,m,h.so,u0,ie,c0,j,u3,hg,wax0];linarith only[J,c0,v5,x,h.so,u7,g0x0,uv,cm,o,h.b0,l,u5,d,wax0]
   ·obtain ⟨s,a0,d,_⟩:=mixCell
    rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩
    ·rcases h.ubv high with ⟨l,x⟩|⟨l,x,u0,q0⟩|⟨l,x,u0,q0⟩|⟨l,x,u0,q0,z0⟩|⟨l,x,u0,q0,z0⟩
     ·rcases h.cash67 with c0|⟨c0,k0⟩
      ·exact q1 Afw 0 l c0
      ·obtain t|t:=ubS v9 (by decide) 21
       ·obtain e0|e0:=h.byT74 23;obtain n|n:=step53 r 42;exact q6 AfG 14 ie hg v2 u3 lm n u8;rcases h.uCases with m0|⟨m0,u1,o1,z1,a2⟩;obtain v0|v0:=h.byT74 22;obtain w0|w0:=step53 k 53;linarith only[J,j,cm,w0,n,lm,g0x0,h.bi,v0,k0,m,t,m0,wax1,d,wax0];linarith only[J,v0,o,t,wax0,j,v8,h.bi,v2,k0,m,w0,av,wax1,d,n];obtain w0|w0:=step53 k 53;obtain d1|d1:=step53 b 0;linarith only[J,w0,e0,cm,t,m,lm,g0x0,d1,j,k0,m0,wax1,d,n,wax0];linarith only[J,n,e0,d1,j,m,lm,g0x0,cm,h.bi,k0,ie,m0,wax1,d,wax0];linarith only[J,w0,e0,v6,m,o,v8,h.bi,av,k0,hg,un,wax1,d,t,wax0];exact q6 AfG 15 u8 hg t lm u3 o1 v6;obtain n|n:=step53 r 42;exact q6 AfG 16 u3 v2 n hg lm u8 ie;rcases h.uCases with m0|⟨m0,u1,o1,z1,a2⟩;obtain v0|v0:=step53 p 30;obtain w0|w0:=step53 b 0;obtain d1|d1:=step53 i 0;linarith only[m,d1,v0,lm,g0x0,n,t,v1,wax0];obtain e1|e1:=step53 T 99;obtain s1|s1:=step53 k 52;linarith only[s1,ie,m,lm,g0x0,u3,u8,wax0];linarith only[v6,e1,s1,d1,g0x0,k0,m,v0,un,t,wax0];obtain s1|s1:=step53 k 52;exact q8 AfK 16 u8 ie lm g0x0 u3 s1 m wax0;linarith only[J,d1,cm,ie,m,s1,j,g0x0,w0,wax0,k0,v1,n,wax1,d,m0];obtain d1|d1:=step53 T 99;obtain e1|e1:=step53 k 52;linarith only[e1,m,lm,g0x0,ie,u3,u8,wax0];linarith only[v6,d1,e1,h.bi,g0x0,wax0,k0,m,v0,un,t,w0];obtain e1|e1:=step53 k 52;exact q8 AfK 16 u8 ie lm g0x0 u3 e1 m wax0;linarith only[J,u8,cm,ie,m,e1,h.bi,g0x0,wax0,w0,k0,v1,n,wax1,d,m0];obtain w0|w0:=step53 b 0;obtain d1|d1:=step53 i 0;obtain e1|e1:=step53 k 53;exact q7 AfI 7 m t e1 d1 lm g0x0 n wax0;linarith only[J,cm,e0,m,o,j,g0x0,h.bi,m0,n,v1,e1,wax1,d,t,wax0];linarith only[J,v0,e0,ie,d1,g0x0,w0,u8,lm,n,m,m0,wax1,d,cm,wax0];obtain d1|d1:=step53 k 52;exact q8 AfM 5 u8 lm g0x0 d1 u3 m ie wax0;linarith only[J,v0,w0,h.bi,m,cm,g0x0,wax0,u8,k0,ie,d1,m0,wax1,d,n];exact q6 AfG 17 o1 hg v6 lm u8 t u3
       ·rcases h.uCases with e0|⟨e0,a1,l1,t1,p1⟩;obtain n|n:=step53 k 53;obtain m0|m0:=ubS (ubj a) (by decide) 1;linarith only[u3,n,ie,ay,m,g0x0,t,m0,lm,wax0];obtain v0|v0:=h.byT74 22;linarith only[J,u3,cm,m0,high.w5,ie,lm,g0x0,h.bi,ya,k0,v0,e0,wax1,d,n,wax0];obtain w0|w0:=step53 r 44;linarith only[m0,w0,ya,ie,lm,u3,hg,t];linarith only[J,w0,m,high.w5,cm,n,g0x0,h.bi,u3,k0,v1,e0,wax1,d,ie,wax0];obtain m0|m0:=ubS (ubj a) (by decide) 0;linarith only[J,v1,o,m0,u7,ay,m,g0x0,h.bi,ie,k0,wax0,e0,wax1,d,t,cm];obtain v0|v0:=step53 T 91;linarith only[J,v0,o,wax0,ya,m,g0x0,h.bi,j,k0,m0,n,e0,wax1,d,u7,cm];linarith only[J,n,v0,o,t,e0,m,g0x0,h.bi,u7,v1,j,wax1,d,cm,wax0];obtain n|n:=step53 k 53;obtain m0|m0:=ubS (ubj a) (by decide) 1;exact q9 AfO 8 u3 n lm m g0x0 ay m0 t ie wax0;obtain v0|v0:=step53 r 44;exact q7 AfI 8 u3 ie m0 lm ya v0 hg t;obtain w0|w0:=step53 e 0;linarith only[u3,high.w5,g0x0,n,ie,w0,v0,wax0];linarith only[J,m,cm,high.w5,v1,v0,g0x0,h.bi,w0,k0,j,um,wax1,d,n,wax0];obtain m0|m0:=step53 r 44;linarith only[wax0,l1,m,m0,n,hg];obtain v0|v0:=ubS v9 (by decide) 22;linarith only[J,v1,o,wax0,cm,g0x0,h.bi,uv,k0,v0,n,e0,wax1,d,m0,m];linarith only[J,v1,o,wax0,u7,m,v0,h.bi,uv,k0,n,g0x0,e0,wax1,d,cm]
     ·obtain c0|c0:=ubS v9 (by decide) 21;obtain t|t:=step53 r 42;exact q7 AfI 1 u3 u8 x t lm hg m v2;obtain e0|e0:=step53 p 158;exact q9 AfO 9 q0 m u8 u3 g0x0 x v6 e0 c0 wax0;obtain n|n:=step53 k 53;linarith only[J,m,c0,n,u8,t,g0x0,h.bi,cm,e0,u0,l,ut,wax1,d,wax0];linarith only[J,q0,c0,o,av,v6,hg,v8,h.bi,n,m,y4,un,wax1,d,wax0];rcases h.ueM high with ⟨t,p0⟩|t|⟨t,p0,x0,y0⟩|⟨t,p0,x0,y0⟩;exact q1 Afw 0 t l;linarith only[J,q0,u7,o,c0,g0x0,h.bi,cm,m,ie,l,ut,wax1,d,t,wax0];obtain e0|e0:=ubS (ubj a) (by decide) 0;linarith only[p0,e0,ay];obtain n|n:=step53 p 189;linarith only[J,y0,x,n,j,ie,g0x0,h.bi,cm,c0,l,ut,wax1,d,m,wax0];linarith only[J,x,m,j,c0,g0x0,h.bi,p0,n,o,l,ut,wax1,d,cm,wax0];linarith only[J,y0,cm,x,m,c0,g0x0,h.bi,j,x0,l,ut,wax1,d,o,wax0]
     ·obtain c0|c0:=step53 k 53;linarith only[lm,c0,g0x0,v6,x,j,m,wax0];linarith only[J,q0,hg,u0,v6,o,v8,h.bi,c0,j,l,ut,wax1,d,m,wax0]
     ·linarith only[J,q0,lm,o,m,x,g0x0,h.bi,cm,ie,u7,l,ut,wax1,d,wax0]
     ·linarith only[J,q0,cm,u7,x,ie,m,g0x0,h.bi,o,lm,l,ut,wax1,d,wax0]
    ·rcases h.ubv high with ⟨l,x⟩|⟨l,x,u0,q0⟩|⟨l,x,u0,q0⟩|⟨l,x,u0,q0,z0⟩|⟨l,x,u0,q0,z0⟩;exact q1 Afw 0 l c1;linarith only[J,q0,j,v7,o,ie,m,g0x0,h.bi,cm,uv,ut,wax1,d,j0,wax0];exact q6 AfG 13 o j u0 v6 v7 j0;linarith only[j,v7,ie,x,j0];linarith only[x,ie,j,v7,j0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨s,a0⟩:=mixCell
     rcases h.ubv high with ⟨j,j0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0,c1⟩|⟨j,j0,o0,l0,c1⟩;rcases h.cash67 with l|⟨l,x⟩;exact q1 Afw 0 j l;rcases h.vCases with c0|⟨c0,k0,t0,r0,j1,n1⟩;obtain t|t:=ubS v9 (by decide) 21;obtain e0|e0:=h.byT74 55;obtain n|n:=step53 r 42;linarith only[ie,hg,v2,u3,u8,lm,n];linarith only[J,v1,cm,c0,n,t,g0x0,h.bi,e0,x,lm,m,av,u5,a0,wax0];obtain n|n:=step53 r 42;linarith only[lm,n,u3,u8,v2,ie,hg];linarith only[J,lm,n,c0,v1,g0x0,h.bi,t,x,cm,av,m,u5,a0,u8,wax0];rcases h.uCases with e0|⟨e0,a1,l1,t1,p1⟩;obtain n|n:=step53 k 69;linarith only[J,u3,cm,m,ie,v1,g0x0,h.bi,t,x,n,e0,u5,a0,lm,wax0];linarith only[J,v1,o,eq7,m,g0x0,h.bi,c0,x,u7,n,e0,u5,a0,t,cm];obtain n|n:=step53 k 69;linarith only[J,u3,cm,m,v1,lm,g0x0,h.bi,x,n,t,um,u5,a0,ie,wax0];linarith only[J,v1,o,eq7,m,g0x0,h.bi,uv,x,n,av,e0,u5,a0,u7,cm];exact q1 Afw 1 j1 j;obtain l|l:=ubS v9 (by decide) 21;obtain c0|c0:=step53 r 42;linarith only[lm,u8,j0,c0,u3,hg,m,v2];linarith only[J,l0,v7,c0,m,ie,o0,g0x0,h.bi,cm,j,ut,u5,a0,l,wax0];linarith only[J,l0,j0,o,ie,o0,g0x0,h.bi,cm,m,j,ut,u5,a0,l,wax0];rcases h.vCases with l|⟨l,x,u0,q0,z0,k1⟩;linarith only[J,l0,cm,v2,lm,g0x0,h.bi,o,j0,l,j,ut,u5,a0,m,wax0];exact q6 AfG 1 o o0 v7 v6 l x;linarith only[J,l0,o,cm,m,j0,g0x0,h.bi,u7,lm,j,ut,u5,a0,ie,wax0];linarith only[J,l0,u7,cm,j0,m,g0x0,h.bi,o,lm,j,ut,u5,a0,ie,wax0]
    ·obtain ⟨s,a0⟩:=mixCell
     linarith only[J,ge8,v1,m,lm,o,ie,g0x0,h.bi,cm,v7,av,ut,u5,a0,uv]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 g0x0 with s|⟨s,a0⟩|s;linarith only[J,o,m,u7,g0x1,v2,s,h.b0,ie,h.so,v5,av,ut,u5,y2,g0x0];linarith only[J,h.so,o,av,g0x1,m,u7,h.b0,v5,g0x0,u3,y4,un,a0,y2,s];rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩;rcases h.ubv high with ⟨l,x⟩|⟨l,x,u0,q0⟩|⟨l,x,u0,q0⟩|⟨l,x,u0,q0,z0⟩|⟨l,x,u0,q0,z0⟩;linarith only[J,x,g0x1,v1,j,lm,v7,h.bi,ie,m,u7,g0x0,av,u5,y2,s];linarith only[J,q0,j,u7,g0x1,lm,m,x,h.bi,g0x0,v2,l,ut,u5,y2,s];linarith only[J,q0,g0x1,g0x0,v2,m,h.bi,o,x,lm,l,ut,u5,y2,j,s];linarith only[J,q0,lm,o,m,ie,x,h.bi,g0x1,g0x0,u7,l,ut,u5,y2,s];linarith only[J,q0,g0x1,g0x0,u7,m,o,h.bi,ie,x,lm,l,ut,u5,y2,s];linarith only[J,s,v1,o,g0x1,m,h.bi,ie,g0x0,v7,uv,ut,u5,y2,j0,j]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 g0x0 with s|⟨s,a0,d⟩|s;linarith only[J,o,g0x1,u7,s,v2,m,h.b0,ie,h.so,v5,av,ut,u5,y2,g0x0];linarith only[J,v5,g0x1,o,av,u7,m,v7,h.b0,u3,v2,y4,h.so,a0,y2,g0x0];linarith only[J,s,g0x0,o,lm,m,ie,v1,h.bi,cm,v7,av,ut,u5,y2,uv]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,psiSpec] at y2
   linarith only[J,av,m,u7,o,g0x1,lm,h.b0,ie,h.so,v5,y4,un,u5,y2,cm]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uD1j:Rules53 .p 64 ⟨7284744809,3000,-13145795054,2862786722,3876555665,-6739341987,-2124628569,169855725,230870481,120,52013241,200,-1620938111,19207723139,44860150,66241922,220116717⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have t:=h.q.hX
  have y:=h.q.hv.1
  have d:=h.q.hr
  have u1:=h.pay.pos
  have u2:=h.q.hv.2
  have u4:=h.pay.pole.1
  have u9:=h.q.he.1
  have v2:=h.limit
  have v5:=h.q.he.2
  have v6:=h.q.hi
  have v7:=hz.hw
  have v8:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases cost with ⟨o,f0,s0,b1⟩|⟨o,f0,s0,b1,c2⟩|⟨o,f0⟩|⟨o,f0,s0⟩|⟨o,f0⟩|⟨o,f0,s0⟩|⟨o,f0,s0⟩|⟨o,f0⟩
  ·rcases h.ucJ with ⟨s,a0⟩|⟨s,a0⟩|⟨s,a0,h0,n0⟩|⟨s,a0,h0,n0⟩|⟨s,a0,h0,n0⟩|⟨s,a0,h0,n0⟩|⟨s,a0,h0,n0⟩
   ·obtain j|j:=h.byT74 0
    ·linarith only[J,m,y,h.bi,h.so,h.cz,u1,av,ay,ez,ezr,az,o,f0,s0,b1,s,j]
    ·obtain l|l:=step53 r 0
     ·obtain x|x:=step53 k (-1);linarith only[J,m,u9,y,d,h.so,h.cz,u1,yn,ez,ezr,o,f0,s0,b1,j,x];linarith only[J,m,v6,h.bi,h.cz,u1,re,un,yn,ezr,o,f0,s0,b1,j,l,x]
     ·rcases h.uCases with x|⟨x,k0,t0,r0,j1⟩
      ·rcases h.vCases with d0|⟨d0,p0,x0,y0,f1,m1⟩
       ·obtain e0|e0:=step53 e 0;linarith only[J,m,u2,h.bi,h.so,h.cz,u1,yn,o,f0,s0,b1,j,l,x,d0,e0];linarith only[J,m,y,h.bi,h.cz,u1,yn,ez,erz,o,f0,s0,b1,j,l,x,e0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0
        exact q1 Afw 0 s f1
      ·linarith only[J,m,y,h.bi,h.so,h.cz,u1,ay,ez,ezr,az,o,f0,s0,b1,j,x,t0]
   ·obtain j|j:=step53 r 0
    ·obtain l|l:=step53 k (-1);linarith only[J,m,u9,y,d,h.so,h.cz,u1,ut,ay,ez,o,f0,s0,b1,s,a0,l];linarith only[J,m,v6,h.bi,h.cz,u1,u4,re,un,yn,ezr,o,f0,s0,b1,j,l]
    ·rcases h.vCases with l|⟨l,i0,u0,q0,z0,k1⟩
     ·obtain x|x:=ubS (ubj a) (by decide) 0;linarith only[J,m,v5,h.bi,h.cz,u1,ut,ay,erz,o,f0,s0,b1,s,a0,j,l,x];obtain d0|d0:=step53 e 0;linarith only[J,m,u2,h.bi,h.so,h.cz,u1,ut,o,f0,s0,b1,s,j,l,x,d0];linarith only[J,m,y,h.bi,h.cz,u1,ut,ez,erz,o,f0,s0,b1,s,j,x,d0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
      linarith only[J,m,v6,h.bi,h.cz,u1,u4,yn,o,f0,s0,b1,a0,l,i0,k1,ve,vr]
   ·linarith only[J,m,h.bi,h.so,h.cz,u1,ut,yn,ez,erz,kz,o,f0,s0,b1,s,a0,h0]
   ·linarith only[J,m,u2,h.bi,h.so,h.cz,u1,ut,yn,ez,erz,o,f0,s0,b1,s,a0,h0]
   ·linarith only[J,m,u2,h.bi,h.so,h.cz,u1,ut,yn,ez,erz,o,f0,s0,b1,s,a0,h0]
   ·linarith only[J,m,h.bi,h.so,h.cz,u1,ut,ay,ez,erz,o,f0,s0,b1,s,a0,h0,n0]
   ·linarith only[J,m,y,h.bi,h.so,h.cz,ut,ay,ez,erz,o,f0,s0,b1,s,a0,h0,n0]
  ·linarith only[J,m,h.bi,h.so,u1,u4,re,un,yn,ez,ezr,erz,o,f0,s0,b1,c2]
  ·rcases h.noGPay with s|⟨s,a0⟩|s;linarith only[J,m,n,t,y,u2,h.bi,h.cz,u1,um,ut,ay,ez,az,v7,o,f0,s];rcases h.cash67 with j|⟨j,j0⟩;exact q1 Afw 0 s j;linarith only[J,m,n,t,u9,d,h.bi,h.cz,av,yn,ez,ezr,erz,v7,o,f0,s,j0];rcases h.ucJ with ⟨j,j0⟩|⟨j,j0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩;linarith only[J,m,n,t,y,u2,d,h.bi,h.cz,av,yn,ezr,erz,v7,o,f0,s,j0];linarith only[J,m,n,t,u2,h.bi,h.cz,v2,u4,un,uv,ay,ez,ezr,o,f0,s,j0];rcases h.ucM with l|l|l|l|⟨l,i0⟩|l|l|l;exact q1 Afw 1 j l;exact q3 AfA 0 j0 l;linarith only[J,m,n,t,u9,y,d,h.bi,h.cz,ut,yn,ez,erz,o,f0,j,l0,l];linarith only[J,m,n,t,u9,y,u2,d,h.bi,h.cz,v2,ut,ay,erz,o,f0,j,l];linarith only[J,m,n,t,y,u2,d,h.bi,h.cz,v2,ut,ay,ez,erz,o,f0,j,l];linarith only[J,m,n,t,u9,y,d,h.bi,h.cz,ut,yn,ez,erz,o,f0,j,o0,l];linarith only[J,m,n,t,u9,y,d,h.bi,h.cz,v2,ut,ay,ez,erz,o,f0,j,l];linarith only[J,m,n,t,u9,y,d,h.bi,h.cz,ut,yn,ay,ez,erz,o,f0,j,l];rcases h.ucM with l|l|l|l|⟨l,i0⟩|l|l|l;exact q1 Afw 1 j l;exact q3 AfA 0 j0 l;linarith only[J,m,n,t,y,u2,d,h.bi,h.cz,ut,yn,ez,erz,o,f0,j,l0,l];linarith only[J,m,n,t,u9,d,h.bi,h.cz,v2,ut,ay,ez,erz,v7,o,f0,j,l];linarith only[J,m,n,t,y,u2,d,h.bi,h.cz,v2,ut,ay,ez,erz,o,f0,j,i0];linarith only[J,m,n,t,y,u2,d,h.bi,h.cz,ut,ay,ez,erz,o,f0,j,l0,l];linarith only[J,m,n,t,y,u2,d,h.bi,h.cz,v2,ut,ay,ez,erz,o,f0,j,l];linarith only[J,m,n,t,y,u2,d,h.bi,h.cz,ut,ay,ez,erz,o,f0,j,l0,l];linarith only[J,m,n,t,y,u2,d,h.bi,h.cz,ut,yn,ez,erz,o,f0,j,o0,l0];rcases h.ufO j j0 with ⟨l,alignedPay⟩|⟨⟨l,i0⟩,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩;rcases alignedPay with x|x;linarith only[J,m,n,t,u9,d,h.bi,h.cz,u4,ut,yn,ez,ezr,erz,o,f0,l0,x];linarith only[J,m,n,t,u9,y,u2,d,h.bi,h.cz,v2,ut,ay,erz,o,f0,j,x];rcases alignedPay with x|⟨x,k0⟩;linarith only[J,m,n,t,u2,d,h.bi,h.cz,u4,ut,yn,ez,ezr,erz,o,f0,l0,x];linarith only[J,m,n,t,y,u2,d,h.bi,h.cz,v2,ut,ay,ez,erz,o,f0,j,x];linarith only[J,m,n,t,y,u2,d,h.bi,h.cz,ut,ay,ez,erz,o,f0,j,l0,l];rcases alignedPay with x|x;linarith only[J,m,n,t,u2,d,h.bi,h.cz,u4,ut,yn,ez,ezr,erz,o,f0,l0,x];linarith only[J,m,n,t,y,u2,d,h.bi,h.cz,v2,ut,ay,ez,erz,o,f0,j,x];linarith only[J,m,n,t,y,u2,h.bi,h.cz,u4,un,ay,ezr,erz,v7,o,f0,l0,l];rcases h.ufO j j0 with ⟨l,alignedPay⟩|⟨⟨l,i0⟩,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩;rcases alignedPay with x|x;linarith only[J,m,n,t,u9,d,h.bi,h.cz,u4,un,yn,ez,ezr,o,f0,o0,l0,x];linarith only[J,m,n,t,u9,y,d,h.bi,h.cz,v2,ut,ay,ez,erz,o,f0,j,x];rcases alignedPay with x|⟨x,k0⟩;linarith only[J,m,n,t,u2,d,h.bi,h.cz,ut,yn,ez,ezr,erz,o,f0,j,l0,x];linarith only[J,m,n,t,y,u2,d,h.bi,h.cz,v2,ut,ay,ez,erz,o,f0,j,x];linarith only[J,m,n,t,y,u2,d,h.bi,h.cz,ut,ay,ez,erz,o,f0,j,l0,l];rcases alignedPay with x|x;linarith only[J,m,n,t,u2,d,h.bi,h.cz,ut,yn,ez,ezr,erz,o,f0,j,l0,x];linarith only[J,m,n,t,y,u2,d,h.bi,h.cz,v2,ut,ay,ez,erz,o,f0,j,x];linarith only[J,m,n,t,y,u2,d,h.bi,h.cz,ut,ay,ezr,erz,o,f0,j,l0,l]
  ·linarith only[J,m,n,t,u9,h.bi,v8,yn,ay,rb,ez,ezr,erz,az,v7,o,f0,s0]
  ·linarith only[J,m,n,t,u9,h.bi,h.cz,v8,yn,ay,rb,ez,ezr,erz,az,v7,o,f0]
  ·linarith only[J,m,n,v6,h.bi,h.so,h.cz,u1,ut,uk,yn,ez,kz,kwz,o,f0,s0]
  ·linarith only[J,m,n,t,v6,h.bi,h.so,u1,ut,uk,yn,ez,kz,kwz,o,f0,s0]
  ·obtain s|s:=h.byR74 15
   ·exact q6 AfG 5 y ez kwz o s
   ·rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩
    ·rcases h.uCases with l|⟨l,i0,u0,q0,z0⟩;obtain x|x:=ubV hb0 (by decide) (-3);linarith only[J,m,n,t,v5,y,h.bi,h.so,h.cz,u1,u4,yn,ez,kwz,f0,l,x];rcases h.ucJ with ⟨d0,p0⟩|⟨d0,p0⟩|⟨d0,p0,x0,y0⟩|⟨d0,p0,x0,y0⟩|⟨d0,p0,x0,y0⟩|⟨d0,p0,x0,y0⟩|⟨d0,p0,x0,y0⟩;obtain e0|e0:=h.byT74 0;exact q2 Afy 0 l d0 e0;obtain g0|g0:=step53 w 0;linarith only[J,m,n,t,v6,h.q.hK,h.bi,h.cz,u1,yn,f0,s,j,l,x,e0,g0];obtain m0|m0:=step53 e 0;obtain v0|v0:=step53 k (-1);linarith only[J,m,n,t,y,u2,h.so,h.cz,u1,yn,f0,s,l,e0,g0,m0,v0];linarith only[J,m,n,t,h.bi,h.so,h.cz,u1,yn,o,f0,j,l,e0,g0,m0,v0];obtain v0|v0:=ubS (ubj a) (by decide) 0;linarith only[y,ay,ez,az,g0,m0,v0];linarith only[J,m,n,t,v5,y,h.bi,h.so,h.cz,u1,ez,o,f0,l,e0,g0,v0];obtain e0|e0:=step53 w 0;linarith only[J,m,n,t,v6,h.q.hK,h.bi,h.cz,u1,u4,yn,f0,s,j,l,x,e0];obtain g0|g0:=step53 k (-1);linarith only[J,m,n,t,y,u2,h.so,h.cz,u1,u4,ay,ez,f0,s,l,p0,e0,g0];obtain m0|m0:=ubS (ubj a) (by decide) 0;linarith only[ay,p0,e0,g0,m0];obtain v0|v0:=step53 k 0;obtain w0|w0:=step53 e 0;linarith only[J,m,n,t,h.bi,h.so,h.cz,u1,u4,o,f0,j,l,e0,g0,m0,w0];linarith only[y,h.b0,h.so,ez,e0,v0,w0];linarith only[J,m,n,t,v5,v6,h.bi,h.cz,u1,u4,o,f0,j,l,e0,m0,v0];linarith only[J,m,n,t,v5,h.bi,h.so,h.cz,u4,v8,ay,ez,o,f0,j,l,p0,x0];linarith only[J,m,n,t,v5,h.bi,h.so,h.cz,u4,ay,ez,o,f0,j,l,p0,x0,y0];linarith only[J,m,n,t,v5,h.bi,h.so,h.cz,u4,v8,ay,ez,o,f0,j,l,p0,x0];linarith only[J,m,n,t,v5,h.bi,h.so,h.cz,u4,ay,ez,o,f0,j,l,p0,x0,y0];linarith only[J,m,n,t,v5,h.bi,h.so,h.cz,u4,ay,ez,o,f0,j,l,p0,x0,y0];rcases h.fix with x|⟨x,k0,t0⟩;exact q1 Afw 0 i0 x;rcases h.cash67 with d0|⟨d0,p0⟩;exact q1 Afw 0 i0 d0;linarith only[J,m,n,t,v5,h.bi,h.cz,uk,ay,ez,o,f0,s,j,l,i0,u0,p0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
     rcases h.neg hz with l|⟨l,i0⟩;linarith only[J,m,n,t,v6,h.bi,h.cz,u1,u4,yn,o,f0,j,l0,h1,ve,l];obtain x|x:=h.byR74 16;linarith only[o,j,ve,i0,x];linarith only[J,m,n,t,u2,h.bi,h.cz,u1,u4,yn,kz,f0,j,h1,ve,l,x]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hX
  have n:=h.q.he.2
  have t:=h.pay.pos
  have y:=h.q.hv.2
  have d:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases ucN cost hp with ⟨o,f0⟩|⟨o,f0,s0⟩|⟨o,f0,s0⟩|⟨o,f0⟩;rcases hf with s|s;linarith only[J,h.q.hL,m,n,y,h.q.hK,h.bi,h.so,h.cz,t,d,uv,uk,yn,cm,hg,f0,s];linarith only[J,h.q.hL,m,n,h.q.hv.1,y,h.q.ha,h.bi,h.so,h.cz,t,d,av,yn,cm,hg,o,f0,s];linarith only[J,h.q.hL,m,n,h.q.hi,y,h.bi,h.so,h.cz,t,d,uv,yn,cm,gr,her,f0,s0];rcases hf with s|s;linarith only[J,m,n,h.q.hv.1,h.bi,h.so,h.cz,t,um,ut,av,ay,cm,hg,ie,o,f0,s0,s];rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩;linarith only[J,m,n,h.q.ha,h.bi,h.cz,t,ut,av,yn,cm,ef,her,hw,o,f0,s0,s,j];obtain l|l:=step53 r 65;linarith only[hg,o,s,j0,l0,l];rcases h.bucket hg with x|⟨x,k0⟩|⟨x,k0⟩|⟨x,k0⟩;linarith only[J,h.q.hc,m,n,y,h.bi,h.so,h.cz,t,d,yn,o,f0,s0,j,h1,l,x];linarith only[J,m,n,y,h.bi,h.so,h.cz,t,d,yn,o,f0,s0,s,j,j0,h1,x,k0];linarith only[J,m,n,y,h.bi,h.so,h.cz,t,d,yn,o,f0,s0,s,j,j0,h1,x,k0];linarith only[J,m,n,y,h.bi,h.so,h.cz,t,d,yn,o,f0,s0,s,j,j0,h1,x,k0];linarith only[J,h.q.hL,m,n,h.q.hi,y,h.bi,h.cz,d,h.pay.floor,uv,av,yn,cm,gr,her,hw,o,f0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.pay.pos
  have x:=h.q.hc
  have o:=h.q.hv.1
  have d:=h.pay.pole.1
  have u1:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with s|s;linarith only[J,x,m,o,h.bi,h.so,h.cz,n,d,un,av,yn,hg,ie,hk,hL,hX,wax0,wax1,s];linarith only[J,x,m,o,h.bi,h.so,h.cz,n,um,ut,av,ay,hg,ie,hk,hL,hX,wax0,wax1,s]
   ·rcases nu with s|s;linarith only[J,x,m,o,h.bi,h.so,h.cz,n,d,un,av,yn,hg,ie,hk,wax0,wax1,wax2,wax3,s];linarith only[J,x,m,o,h.bi,h.so,h.cz,n,um,ut,av,ay,hg,ie,hk,wax0,wax1,wax2,wax3,s]
   ·rcases nu with s|s;linarith only[J,x,m,o,h.bi,h.so,h.cz,n,d,un,av,yn,hg,ie,hk,wax0,wax1,wax2,wax3,s];linarith only[J,x,m,o,h.bi,h.so,h.cz,n,um,ut,av,ay,hg,ie,hk,wax0,wax1,wax2,wax3,s]
   ·rcases h.vCases with s|⟨s,a0,h0,n0,i1,v1⟩
    ·rcases h.uCases with j|⟨j,j0,o0,l0,c1⟩;obtain l|l:=step53 w 1;linarith only[J,x,m,h.bi,h.so,h.cz,n,d,re,yn,hk,g0x0,wax0,wax1,wax2,s,j,l];linarith only[J,x,m,o,u1,h.bi,h.so,h.cz,n,d,yn,hk,g0x0,wax0,wax1,wax2,j,l];rcases h.cash67 with l|⟨l,i0⟩;exact q1 Afw 0 j0 l;linarith only[J,x,m,u1,h.bi,h.cz,uk,ur,ay,hk,g0x0,wax0,wax1,wax2,s,j,j0,o0,i0]
    ·have vr:=hv s
     obtain j|j:=h.byR74 0;exact q2 Afy 1 m vr j;linarith only[J,x,m,u1,h.bi,h.so,h.cz,n,d,yn,hs,g0x0,wax0,wax1,wax2,s,v1,j]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s|s;linarith only[J,m,o,u1,h.q.ha,h.bi,h.so,h.cz,n,d,av,yn,cm,hk,hX,lmu,xmu,g0x0,y,s];linarith only[J,m,h.bi,h.so,h.cz,n,re,ut,uv,av,ay,cm,ie,hk,rv,lmu,xmu,g0x0,y,s]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.hv.2
  have t:=h.q.he.2
  have u1:=h.q.hv.1
  have u2:=h.q.hX
  have u3:=h.q.hL
  have u4:=h.pay.pos
  have u7:=h.q.hc
  have u8:=h.pay.pole.1
  have v0:=high.w2
  have v3:=h.q.ha
  have v6:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact q8 AfK 7 u1 n v3 h.b0 h.so hg hw m wax0
   ·exact q8 AfK 6 u1 n v3 h.b0 h.so hg hw m wax0
   ·rcases h.uCases with s|⟨s,x,o,n0,i1⟩;obtain j|j:=h.byR74 31;linarith only[t,u1,n,v3,h.b0,h.so,hg,m,wax0,j];linarith only[u1,n,h.b0,h.so,ie,hw,wax0,j];linarith only[u1,n,h.b0,h.so,hg,hw,m,wax0,o]
   ·linarith only[J,u7,u3,u2,t,u1,n,h.bi,h.so,h.cz,u4,ut,av,yn,hg,la,m,wax0,wax1]
   ·rcases h.uCases with s|⟨s,x,o,n0,i1⟩;obtain j|j:=step53 w 77;linarith only[J,u7,t,u1,n,h.bi,h.cz,u4,u8,yn,hg,la,m,wax0,wax1,wax2,wax3,s,j];linarith only[J,u7,t,u1,n,h.bi,h.so,h.cz,u4,u8,ay,m,g0x0,wax0,wax1,wax2,wax3,s,j];linarith only[J,u7,t,u1,n,h.bi,h.so,h.cz,u4,um,ay,hg,m,wax0,wax1,wax2,wax3,x,o]
   ·rcases h.uCases with s|⟨s,x,o,n0,i1⟩;linarith only[J,u7,u3,t,u1,n,h.bi,h.so,h.cz,u4,u8,yn,hg,la,m,wax0,wax1,wax2,s];linarith only[J,u7,u3,t,u1,n,h.bi,h.so,h.cz,u4,um,ay,hg,m,wax0,wax1,wax2,x,o]
   ·linarith only[J,u7,u2,t,n,h.bi,h.cz,v6,ut,uv,av,ay,lm,m,v0,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨s,x⟩|⟨s,x,o,n0⟩|⟨s,x,o,n0⟩|⟨s,x,o,n0,i1⟩|⟨s,x,o,n0,i1⟩;rcases h.cash67 with j|⟨j,j0⟩;exact q1 Afw 0 s j;linarith only[J,u7,u3,u2,t,n,h.bi,h.cz,uv,ay,lm,m,v0,high.w5,g0x0,wax0,wax1,s,j0];obtain j|j:=h.byR74 20;exact q6 AfG 11 t u1 n v3 hg lm j;rcases h.vCases with l|⟨l,d,u0,q0,z0,k1⟩;linarith only[J,u7,u3,u2,t,n,h.bi,h.cz,ut,yn,m,g0x0,wax0,wax1,s,x,n0,j,l];linarith only[J,u7,u3,u2,t,n,h.bi,h.cz,u8,yn,m,v0,g0x0,wax0,wax1,n0,l,d,k1];rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩;linarith only[J,u7,u3,u2,t,v3,h.bi,h.cz,ut,yn,lm,m,g0x0,wax0,wax1,s,x,n0,j];exact q6 AfG 0 t h.q.hi v0 o j j0;linarith only[J,u7,u3,u2,n,h.bi,h.cz,ut,ay,ie,lm,m,g0x0,wax0,wax1,s,x,o,n0];linarith only[J,u7,u3,u2,n,h.bi,h.cz,ut,ay,ie,lm,m,g0x0,wax0,wax1,s,x,o,n0]
    ·linarith only[J,u7,u3,u2,t,n,h.bi,h.cz,v6,ut,uv,av,ay,lm,m,v0,g0x0,wax1,ge8]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with s|⟨s,x,o,n0,i1,v1⟩;rcases hb2 g0x0 with j|⟨j,j0⟩|j;linarith only[J,u3,u2,t,u1,n,h.bi,h.so,h.cz,u4,ut,av,yn,la,m,g0x0,g0x1,y,j];linarith only[J,u2,t,u1,n,h.bi,h.so,h.cz,u4,ut,av,yn,la,m,g0x0,g0x1,y,j,j0];rcases h.ubv high with ⟨l,d⟩|⟨l,d,u0,q0⟩|⟨l,d,u0,q0⟩|⟨l,d,u0,q0,z0⟩|⟨l,d,u0,q0,z0⟩;linarith only[J,u3,u2,t,n,h.bi,h.cz,u4,av,yn,lm,m,v0,g0x0,g0x1,y,s,j,d];linarith only[J,u3,u2,t,u1,n,h.bi,h.cz,ut,yn,m,v0,g0x0,g0x1,y,j,l,u0,q0];linarith only[J,u3,u2,t,v3,h.bi,h.cz,ut,yn,lm,m,g0x0,g0x1,y,s,j,l,d,q0];linarith only[J,u3,u2,n,h.bi,h.cz,ut,ay,ie,lm,m,g0x0,g0x1,y,s,j,l,d,q0];linarith only[J,u3,u2,n,h.bi,h.cz,ut,ay,ie,lm,m,g0x0,g0x1,y,s,j,l,d,q0];rcases hb2 g0x0 with j|⟨j,j0⟩|j;linarith only[J,u3,u2,t,n,h.bi,h.so,h.cz,u4,u8,yn,m,g0x0,g0x1,y,s,x,v1,j];linarith only[J,u2,t,n,h.bi,h.so,h.cz,u4,u8,yn,m,g0x0,g0x1,y,s,x,v1,j,j0];linarith only[J,u3,u2,t,n,h.bi,h.cz,u8,v6,yn,m,v0,g0x0,g0x1,y,s,x,v1,j]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with s|⟨s,x,o⟩|s;linarith only[J,u3,u2,t,u1,n,h.bi,h.so,h.cz,u4,ut,av,yn,la,m,g0x0,g0x1,y,s];rcases h.uCases with j|⟨j,j0,o0,l0,c1⟩;rcases h.ubv high with ⟨l,d⟩|⟨l,d,u0,q0⟩|⟨l,d,u0,q0⟩|⟨l,d,u0,q0,z0⟩|⟨l,d,u0,q0,z0⟩;obtain c0|c0:=h.byT74 0;exact q2 Afy 0 j l c0;obtain d0|d0:=h.byR74 63;linarith only[t,u1,n,v3,lm,g0x0,d0];rcases h.vCases with e0|⟨e0,a1,l1,t1,p1,b2⟩;obtain g0|g0:=ubS (ubj a) (by decide) 0;linarith only[J,h.bi,h.so,h.cz,u4,ay,ie,m,g0x0,g0x1,y,s,x,o,j,c0,d0,e0,g0];obtain m0|m0:=step53 w 257;linarith only[J,t,h.bi,h.so,h.cz,u4,g0x0,g0x1,y,s,x,o,j,c0,d0,e0,g0,m0];linarith only[J,t,u1,n,h.bi,h.so,h.cz,u4,ay,m,g0x0,g0x1,y,s,x,o,j,c0,m0];exact q1 Afw 0 l p1;obtain c0|c0:=h.byR74 63;linarith only[t,u1,n,v3,lm,g0x0,c0];rcases h.vCases with d0|⟨d0,p0,x0,y0,f1,m1⟩;obtain e0|e0:=ubS (ubj a) (by decide) 0;linarith only[J,h.bi,h.so,h.cz,u4,u8,ay,m,g0x0,g0x1,y,s,x,o,j,d,c0,d0,e0];linarith only[J,n,h.bi,h.cz,u4,u8,m,g0x0,g0x1,y,s,x,o,j,d,u0,c0,d0,e0];obtain e0|e0:=h.byR74 64;linarith only[t,n,m,v0,g0x0,d0,p0,e0];linarith only[J,h.q.hi,h.bi,h.cz,u8,yn,ie,m,g0x0,g0x1,y,s,x,o,j,q0,d0,p0,e0];rcases h.vCases with c0|⟨c0,k0,t0,r0,j1,n1⟩;obtain d0|d0:=step53 b 0;linarith only[J,t,v3,h.cz,u4,u8,yn,lm,la,m,g0x0,g0x1,y,s,x,o,j,c0,d0];exact q4 AfC 0 t h.bi d c0 d0;exact q6 AfG 0 t h.q.hi v0 u0 c0 k0;linarith only[J,u1,n,h.so,h.cz,u4,u8,ay,ie,lm,m,g0x0,g0x1,y,s,x,o,j,d];linarith only[J,u1,n,h.so,h.cz,u4,u8,ay,ie,lm,m,g0x0,g0x1,y,s,x,o,j,d];rcases h.cash67 with l|⟨l,d⟩;exact q1 Afw 0 j0 l;obtain c0|c0:=step53 r 129;linarith only[u1,n,ie,lm,g0x0,o0,c0];linarith only[J,t,n,h.bi,h.so,h.cz,um,uv,ay,m,g0x0,g0x1,y,s,x,o,j0,d,c0];linarith only[J,u3,u2,t,n,h.bi,h.cz,v6,ut,uv,av,ay,lm,m,v0,g0x0,g0x1,y,s]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,u3,u2,t,n,h.bi,h.so,h.cz,u4,ut,av,yn,lm,la,m,v0,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
