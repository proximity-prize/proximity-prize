import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalWide71PriceProofP6463x341r1gen71
import ProximityPrize.SubmissionBinaryLower.Rates85OuterBand72
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uvB
namespace ProximityPrize.SubmissionBinaryLower.uAoc
noncomputable section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower.uAoc
open ProximityPrize.SubmissionBinaryLower.uAoc
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2 → q2
open ProximityPrize.SubmissionBinaryLower.FQ renaming f5 → q5
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → q6
open ProximityPrize.SubmissionBinaryLower.FQ renaming f7 → q7
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8 → q8
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9 → q9

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uB7v:MixRules62 .psi 16 ⟨1261226765088,1261226765088,-1186755644160,415232635932,567549738372,-982782374304,-260005554148,69611097696,10368723011,0,0,0,-286442990784,0,39413336409,0,0⟩ 21464940858:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have t:=h.q.hi
  have y:=h.q.hL
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨l,n,p0,a1⟩|⟨l,n⟩|⟨l,n⟩|⟨l,n⟩|⟨l,n⟩
  ·have mixZ:=uAHp (by decide) l mix (by decide)
   obtain ⟨j,m,x,u0⟩:=mixZ
   linarith only[J,s,t,d,un,ut,ue,yn,erz,l,n,u0]
  ·have mixZ:=uuq (by decide) l mix (by decide)
   try simp only[ubq,psiSpec] at mixZ
   obtain ⟨j,m⟩:=mixZ
   linarith only[J,s,y,t,d,un,ut,ue,yn,erz,l,m]
  ·have mixZ:=uih (by decide) l mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨j,m⟩
   ·linarith only[J,s,y,t,d,un,ut,ue,yn,erz,l,m]
  ·have mixZ:=uiS (by decide) l mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨j,m⟩
   ·linarith only[J,s,y,t,d,un,ut,ue,yn,erz,l,m]
  ·have mixZ:=ums (by decide) l mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨j,m,x⟩|⟨j,m,x⟩|⟨j,m⟩;obtain o|o:=h.byR74 1;exact q6 AfG 4 d ez kwz l o;linarith only[J,s,y,t,h.b0,h.so,ut,av,uk,ay,ez,az,l,x,o];linarith only[J,s,y,h.q.he.2,t,ut,uk,yn,ez,kz,kwz,l,x];linarith only[J,s,y,h.q.he.2,t,ut,uk,yn,ez,kz,kwz,j,m]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.he.2
  have x:=h.q.hi
  have y:=h.q.hL
  have u2:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨m,c0⟩|⟨m,c0⟩|⟨m,c0,p0⟩|⟨m,c0,p0⟩|⟨m,c0⟩
  ·obtain ⟨j,n⟩:=ust mix m
   rcases hf with o|o;linarith only[J,y,t,x,u2,h.q.hK,h.b0,h.so,ut,uv,yn,cm,hg,n,o];linarith only[J,y,t,x,h.q.hv.1,h.q.ha,h.b0,h.so,ut,av,yn,cm,hg,m,n,o]
  ·rcases h.far1 hg more m with j|j
   ·obtain ⟨o,d,l0⟩:=uip mix m (by decide)
    linarith only[J,y,t,x,h.b0,h.so,ut,uv,yn,cm,ie,gr,her,m,l0]
   ·rcases h.bucket hg with o|⟨o,d⟩|⟨o,d⟩|⟨o,d⟩
    ·exact q1 Afw 2 j o
    ·obtain ⟨l,g0,i0⟩:=uip mix m (by decide)
     linarith only[J,y,t,x,u2,h.b0,h.so,ut,uv,yn,gr,m,j,d,i0]
    ·obtain ⟨l,g0,i0⟩:=uip mix m (by decide)
     linarith only[J,y,t,x,u2,h.b0,h.so,ut,uv,yn,gr,m,o,d,i0]
    ·rcases hf with l|l
     ·obtain ⟨s,m0,r0⟩:=uip mix m (by decide)
      linarith only[J,y,t,x,u2,h.b0,h.so,ut,uv,yn,m,o,d,l,r0]
     ·obtain ⟨s,m0,r0⟩:=uip mix m (by decide)
      linarith only[J,y,t,x,h.q.hv.1,h.q.ha,h.b0,h.so,ut,av,yn,m,o,d,l,r0]
  ·rcases usu mix m hp (by decide) with ⟨j,n,h0⟩|⟨j,n⟩;linarith only[J,t,x,h.b0,h.so,ut,uv,yn,cm,ie,gr,her,j,n,h0];linarith only[J,y,t,x,ut,uv,yn,cm,ie,gr,her,hw,j,n]
  ·obtain ⟨j,n⟩:=uoU mix m (by decide) (by decide)
   linarith only[J,y,t,x,ut,uv,yn,cm,ie,gr,her,hw,m,n]
  ·obtain ⟨j,n⟩:=uoU mix m (by decide) (by decide)
   linarith only[J,y,t,x,ut,uv,yn,cm,ie,gr,her,hw,m,n]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.q.hi
  have x:=h.q.hc
  have u3:=h.pay.pole.1
  have u4:=h.q.hv.1
  have u6:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,ubL,ubM,ubq,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with j|j
    ·have o:=j
     obtain ⟨l,g0⟩:=mixCell
     linarith only[J,x,m,n,u4,h.q.ha,h.b0,h.so,ut,av,yn,hg,hk,hL,j,l,g0]
    ·have o:=j
     obtain ⟨l,g0⟩:=mixCell
     linarith only[J,x,m,n,u6,h.b0,h.so,ut,uv,yn,hg,hk,hL,j,l,g0]
   ·rcases nu with j|j
    ·have o:=j
     obtain ⟨l,g0,d,j0⟩:=mixCell
     linarith only[J,x,m,n,u4,h.q.ha,h.b0,h.so,ut,av,yn,hg,hk,wax1,j,l,j0]
    ·have o:=j
     obtain ⟨l,g0,d,j0⟩:=mixCell
     linarith only[J,x,m,n,u6,h.b0,h.so,ut,uv,yn,hg,hk,wax1,j,l,j0]
   ·rcases nu with j|j
    ·have o:=j
     obtain ⟨l,g0,d,j0⟩:=mixCell
     linarith only[J,x,m,n,u4,h.q.ha,h.b0,h.so,ut,av,yn,hg,hk,wax1,j,l,j0]
    ·have o:=j
     obtain ⟨l,g0,d,j0⟩:=mixCell
     obtain s|s:=h.byR74 3;rcases h.uCases with f0|⟨f0,n0,t0,s0,s1⟩;linarith only[J,x,m,u6,h.b0,h.so,u3,yn,hg,hk,wax1,j,l,j0,s,f0];obtain k0|k0:=step53 k 1;linarith only[u4,u6,h.b0,h.so,hg,hk,j,l,k0];linarith only[J,x,m,uv,ay,hg,hk,wax0,wax1,o,j0,s,f0,n0,t0,k0];linarith only[J,x,m,n,h.b0,h.so,ut,uv,yn,ie,hk,g0x0,wax1,j0,s]
   ·rcases nu with j|j
    ·have o:=j
     obtain ⟨l,g0,d⟩:=mixCell
     linarith only[J,x,m,n,u4,h.b0,h.so,un,ut,av,ue,yn,hg,hk,lmu,j,d]
    ·have o:=j
     obtain ⟨l,g0,d⟩:=mixCell
     rcases h.vCases with s|⟨s,m0,r0,x0,b1,z0⟩
     ·obtain f0|f0:=step53 w 0;linarith only[J,x,n,un,ut,ue,yn,hk,g0x0,wax0,d,s,f0];rcases h.uCases with k0|⟨k0,c1,h1,i1,m1⟩;obtain q0|q0:=step53 i 0;rcases uca nuq with n1|⟨n1,t1⟩;linarith only[J,x,m,n,h.b0,h.so,u3,yn,hk,g0x0,wax0,j,d,s,k0,n1];obtain j1|j1:=step53 k 0;exact q5 AfE 2 u4 h.b0 h.so f0 q0 j1;linarith only[J,x,m,n,u3,yn,hk,g0x0,wax0,d,s,f0,k0,j1];linarith only[J,x,m,h.b0,h.so,u3,re,yn,hk,g0x0,wax0,d,s,k0,q0];linarith only[J,x,m,n,uk,ur,ay,hk,g0x0,wax0,d,s,k0,c1,h1]
     ·have vr:=hv s
      rcases uca nuq with f0|⟨f0,n0⟩;linarith only[J,x,m,n,h.b0,h.so,u3,yn,hk,g0x0,wax0,j,d,s,z0,f0];obtain k0|k0:=h.byR74 0;exact q2 Afy 1 m vr k0;linarith only[J,x,m,n,h.b0,h.so,u3,yn,hk,g0x0,wax0,d,s,z0,k0]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain j|j:=nu2
   ·linarith only[J,m,n,u4,h.q.ha,h.b0,h.so,ut,av,yn,cm,hk,hL,lmu2,g0x0,y2,j]
   ·rcases h.bucket hg with o|⟨o,e0⟩|⟨o,e0⟩|⟨o,e0⟩
    ·exact q1 Afw 2 g0x0 o
    ·rcases h.vCases with l|⟨l,g0,d,j0,w0,y0⟩
     ·rcases uca nuq2 with s|⟨s,m0⟩;linarith only[J,m,n,h.b0,h.so,ut,av,yn,ay,hs,lmu2,g0x0,y2,j,e0,l,s];linarith only[J,m,n,h.b0,h.so,un,ut,ue,yn,hk,g0x0,y2,e0,l,s,m0]
     ·have vr:=hv l
      rcases uca nuq2 with s|⟨s,m0⟩;linarith only[J,m,n,h.b0,h.so,u3,yn,hk,lmu2,g0x0,y2,j,e0,l,y0,s];linarith only[J,m,n,h.b0,h.so,u3,yn,hk,g0x0,y2,e0,l,y0,vr,s,m0]
    ·linarith only[J,m,n,h.b0,h.so,un,ut,ue,yn,hk,rv,lmu2,y2,j,o,e0]
    ·linarith only[J,m,n,h.b0,h.so,re,ut,ue,yn,hk,rv,lmu2,y2,j,o,e0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.he.2
  have t:=h.q.hL
  have x:=h.q.hi
  have u1:=h.q.hc
  have u3:=h.q.hv.1
  have u6:=h.pay.pole.1
  have u7:=h.q.ha
  have u8:=h.q.hv.2
  have v2:=high.w2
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
   ·exact q8 AfK 2 u3 u8 u7 h.b0 h.so hg hw m wax0
   ·exact q8 AfK 3 u3 u8 u7 h.b0 h.so hg hw m wax0
   ·obtain ⟨j,d,h0⟩:=mixCell
    linarith only[J,u1,n,u3,h.b0,h.so,ut,av,yn,hg,la,hw,m,wax0,wax1,h0]
   ·obtain ⟨j,d⟩:=mixCell
    rcases h.uCases with o|⟨o,e0,l0,o0,v0⟩;obtain l|l:=h.byR74 6;exact q9 AfO 4 n u3 u8 u7 h.b0 h.so hg m wax0 l;linarith only[J,u1,t,n,u3,h.b0,h.so,u6,yn,hg,la,m,wax0,d,o,l];linarith only[J,u1,t,n,x,u3,h.b0,h.so,um,ay,hg,m,wax0,d,e0,l0]
   ·obtain ⟨j,d,h0,u0⟩:=mixCell
    linarith only[J,u1,n,x,u3,h.b0,h.so,ut,av,yn,hg,la,m,wax0,wax1,u0]
   ·obtain ⟨j,d,h0⟩:=mixCell
    rcases h.uCases with o|⟨o,e0,l0,o0,v0⟩;obtain l|l:=step53 r 10;exact q8 AfK 24 u3 u8 u7 h.b0 h.so hg m wax0 l;obtain s|s:=step53 w 21;obtain f0|f0:=step53 i 0;obtain k0|k0:=h.byR74 5;exact q9 AfO 14 n u3 u7 h.b0 hg la m wax0 f0 k0;rcases h.vCases with q0|⟨q0,k1,o1,g1,p1,r1⟩;linarith only[J,u1,t,x,u6,yn,g0x0,wax0,h0,o,s,k0,q0];linarith only[J,u1,t,x,u6,yn,ie,m,g0x0,wax0,h0,o,k0,q0,k1];linarith only[J,u1,t,n,u8,u6,yn,g0x0,wax0,h0,o,l,s,f0];rcases h.ueM high with ⟨f0,n0⟩|f0|⟨f0,n0,t0,s0⟩|⟨f0,n0,t0,s0⟩;linarith only[J,u1,t,n,u3,u8,h.b0,h.so,ay,m,g0x0,wax0,h0,o,s,f0];exact q8 AfM 8 u3 u8 h.b0 h.so m g0x0 wax0 s f0;obtain k0|k0:=h.byR74 5;exact q7 AfI 12 n u3 u8 hg m n0 t0 k0;linarith only[J,u1,t,n,u3,h.b0,h.so,u6,ay,m,g0x0,wax0,h0,o,s,k0];linarith only[J,u1,t,n,u3,h.b0,h.so,u6,ay,hg,m,wax0,h0,o,s,t0];linarith only[J,u1,t,n,x,u3,h.b0,h.so,um,ay,hg,m,wax0,h0,e0,l0]
   ·obtain ⟨j,d,h0,_⟩:=mixCell
    rcases h.vCases with o|⟨o,e0,l0,o0,v0,d1⟩;rcases h.ubv high with ⟨l,g0⟩|⟨l,g0,i0,j0⟩|⟨l,g0,i0,j0⟩|⟨l,g0,i0,j0,w0⟩|⟨l,g0,i0,j0,w0⟩;linarith only[J,u1,n,x,u7,av,yn,lm,m,g0x0,wax0,wax1,h0,o,l];obtain s|s:=step53 k 13;linarith only[J,u1,u7,ut,yn,lm,m,g0x0,wax0,wax1,h0,o,l,i0,s];linarith only[J,u1,n,x,u7,ut,yn,hg,m,wax0,wax1,h0,o,l,s];obtain s|s:=step53 k 13;exact q8 AfK 4 n lm m g0x0 wax0 o g0 s;linarith only[J,u1,n,x,u7,ut,yn,hg,m,wax0,wax1,h0,o,l,s];linarith only[J,u1,n,u8,ut,ay,lm,m,g0x0,wax0,wax1,h0,o,l,g0];linarith only[J,u1,n,u8,ut,ay,lm,m,g0x0,wax0,wax1,h0,o,l,g0];linarith only[J,u1,n,x,u6,yn,m,v2,g0x0,wax0,wax1,h0,o,e0,d1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨j,d⟩:=mixCell
     rcases h.vCases with o|⟨o,e0,l0,o0,v0,d1⟩;rcases h.ubv high with ⟨l,g0⟩|⟨l,g0,i0,j0⟩|⟨l,g0,i0,j0⟩|⟨l,g0,i0,j0,w0⟩|⟨l,g0,i0,j0,w0⟩;linarith only[J,u1,t,n,x,u7,av,yn,lm,m,g0x0,wax0,d,o,l];obtain s|s:=step53 k 17;linarith only[J,u1,t,u7,ut,yn,lm,m,g0x0,wax0,d,o,l,i0,s];linarith only[J,u1,t,n,x,u7,ut,yn,hg,m,eq7,d,o,l,s];obtain s|s:=step53 k 17;exact q8 AfM 9 n lm m g0x0 wax0 o g0 s;linarith only[J,u1,t,n,x,u7,ut,yn,hg,m,eq7,d,o,l,s];linarith only[J,u1,t,n,u8,ut,ay,lm,m,g0x0,wax0,d,o,l,g0];linarith only[J,u1,t,n,u8,ut,ay,lm,m,g0x0,wax0,d,o,l,g0];linarith only[J,u1,t,n,x,u6,yn,m,v2,g0x0,wax0,d,o,e0,d1]
    ·obtain ⟨j,d⟩:=mixCell
     linarith only[J,u1,t,n,x,ut,av,yn,ay,lm,m,v2,g0x0,ge8,d]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,psiSpec] at y2
   rcases h.vCases with j|⟨j,d,h0,u0,e1,f1⟩;rcases h.uCases with o|⟨o,e0,l0,o0,v0⟩;rcases hb2 g0x0 with l|⟨l,g0⟩|l;linarith only[J,t,n,u3,u8,h.b0,h.so,u6,yn,la,m,g0x0,g0x1,y2,o,l];linarith only[J,n,u3,u8,h.b0,h.so,u6,yn,la,m,g0x0,g0x1,y2,o,l,g0];obtain s|s:=step53 r 21;linarith only[J,t,n,u3,u7,u6,yn,lm,v2,g0x0,g0x1,y2,o,l,s];obtain f0|f0:=h.byR74 10;exact q2 Afy 19 n s f0;linarith only[J,t,n,x,u6,ay,m,high.w5,g0x0,g0x1,y2,j,o,l,f0];rcases hb2 g0x0 with l|⟨l,g0⟩|l;linarith only[J,t,n,x,u3,h.b0,h.so,um,ay,m,g0x0,g0x1,y2,e0,l0,l];linarith only[J,n,x,u3,h.b0,h.so,um,ay,m,g0x0,g0x1,y2,e0,l0,l,g0];linarith only[J,t,n,x,um,ay,lm,high.w5,g0x0,g0x1,y2,j,e0,l0,l];rcases hb2 g0x0 with o|⟨o,e0⟩|o;linarith only[J,t,n,x,h.b0,h.so,u6,yn,m,g0x0,g0x1,y2,j,d,f1,o];linarith only[J,n,x,h.b0,h.so,u6,yn,m,g0x0,g0x1,y2,j,d,f1,o,e0];linarith only[J,t,n,x,u6,yn,m,v2,g0x0,g0x1,y2,j,d,f1,o]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,psiSpec] at y2
   rcases h.vCases with j|⟨j,d,h0,u0,e1,f1⟩;rcases hb3 g0x0 with o|⟨o,e0,l0⟩|o;linarith only[J,t,n,x,u3,h.b0,h.so,ut,av,yn,la,m,g0x0,g0x1,y2,o];linarith only[J,n,x,h.b0,ut,av,yn,lm,la,m,g0x0,g0x1,y2,j,o,e0];linarith only[J,t,n,x,u7,ut,av,yn,lm,m,g0x0,g0x1,y2,j,o];rcases hb3 g0x0 with o|⟨o,e0,l0⟩|o;linarith only[J,t,n,x,h.b0,h.so,u6,yn,m,g0x0,g0x1,y2,j,d,f1,o];linarith only[J,n,x,u6,yn,m,v2,g0x0,g0x1,y2,j,d,f1,o,e0];linarith only[J,t,n,x,u6,yn,m,v2,g0x0,g0x1,y2,j,d,f1,o]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,psiSpec] at y2
   linarith only[J,t,n,x,h.b0,h.so,ut,av,yn,lm,la,m,v2,g0x0,g0x1,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
