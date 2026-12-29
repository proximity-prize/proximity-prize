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
namespace ProximityPrize.SubmissionBinaryLower.uAoT
noncomputable section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower.uAoT
open ProximityPrize.SubmissionBinaryLower.uAoT
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → q3
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → q6
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8 → q8


section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uChR:MixRules62 .psi 256 ⟨8658779960,9789476684,-12777894290,2058638848,5660659798,-7719298246,-1524769892,0,197588616,9194488871,140982461,40000000200,-3040205477,10,299493573,0,49435939⟩ 232884655:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hc
  have x:=h.q.hL
  have y:=h.pay.pole.1
  have u1:=h.q.hi
  have u4:=h.q.hr
  have u5:=h.limit
  have u6:=h.q.he.1
  have u8:=h.q.hv.1
  have v3:=hz.hv
  have v4:=h.q.he.2
  have v5:=h.pay.pos
  have v6:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine Int.not_lt.mp ?_
  intro payContra73
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨o,m,v0,d2⟩|⟨o,m⟩|⟨o,m⟩|⟨o,m⟩|⟨o,m⟩
  ·have mixZ:=uAHp (by decide) o mix (by decide)
   obtain ⟨l,f0,k0,g0⟩:=mixZ
   linarith only[payContra73,t,u1,h.b0,h.cz,v5,y,un,ue,ezr,erz,kwz,o,m,d2,g0]
  ·rcases h.ucJ with ⟨l,f0⟩|⟨l,f0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩
   ·have mixZ:=uuq (by decide) o mix (by decide)
    try simp only[ubq,psiSpec] at mixZ
    obtain ⟨j,n⟩:=mixZ
    linarith only[payContra73,t,x,u6,u8,v6,u4,h.b0,h.cz,av,ezr,erz,o,m,l,f0,n]
   ·rcases h.vCases with j|⟨j,n,j0,h0,d1,c1⟩
    ·have mixZ:=uuq (by decide) o mix (by decide)
     try simp only[ubq,psiSpec] at mixZ
     obtain ⟨a0,d⟩:=mixZ
     linarith only[payContra73,t,x,v4,h.b0,h.cz,u5,y,re,ut,rb,ez,o,m,f0,j,d]
    ·obtain ⟨ve,vr,vw,_⟩:=v3 j
     have mixZ:=uuq (by decide) o mix (by decide)
     try simp only[ubq,psiSpec] at mixZ
     obtain ⟨a0,d⟩:=mixZ
     linarith only[payContra73,t,x,u1,h.b0,h.cz,y,rb,o,m,f0,j,n,c1,ve,vr,d]
   ·have mixZ:=uuq (by decide) o mix (by decide)
    try simp only[ubq,psiSpec] at mixZ
    obtain ⟨j,n⟩:=mixZ
    linarith only[payContra73,t,x,u6,u1,u8,u4,h.b0,h.cz,u5,y,ut,erz,o,m,g0,n]
   ·have mixZ:=uuq (by decide) o mix (by decide)
    try simp only[ubq,psiSpec] at mixZ
    obtain ⟨j,n⟩:=mixZ
    rcases h.zero66 with a0|a0|a0|a0
    ·exact q1 Afw 1 l a0
    ·exact q3 AfA 0 f0 a0
    ·rcases h.vCases with s|⟨s,m0,q0,t0,i2,a2⟩
     ·rcases h.zero67 with e0|e0|e0|⟨e0,y0⟩|e0|e0|e0;exact q1 Afw 1 l e0;exact q3 AfA 0 f0 e0;linarith only[payContra73,t,x,u6,u1,u8,u4,h.b0,h.cz,u5,y,ut,erz,o,m,n,e0];linarith only[payContra73,t,x,u1,u4,h.b0,h.cz,u5,y,ut,erz,o,m,n,a0,s,y0];linarith only[payContra73,t,x,u1,u4,h.b0,h.cz,y,ut,erz,o,m,g0,n,a0,s,e0];linarith only[payContra73,t,x,u1,u4,h.b0,h.cz,u5,y,ut,erz,o,m,n,a0,s,e0];linarith only[payContra73,t,x,u6,u1,u4,h.b0,h.cz,u5,y,ut,erz,o,m,n,s,e0]
     ·obtain ⟨ve,vr,vw,_⟩:=v3 s
      linarith only[payContra73,t,x,u1,h.b0,h.cz,y,o,m,g0,n,a0,s,m0,a2,vr,vw]
    ·rcases h.zero67 with s|s|s|⟨s,m0⟩|s|s|s;exact q1 Afw 1 l s;exact q3 AfA 0 f0 s;linarith only[payContra73,t,x,u6,u1,u8,u4,h.b0,h.cz,y,ut,erz,o,m,n,a0,s];linarith only[payContra73,t,x,u6,u1,u8,h.b0,h.cz,y,un,ezr,erz,o,m,n,a0,m0];linarith only[payContra73,t,x,u6,u4,h.q.ha,h.b0,h.cz,y,ut,ezr,erz,o,m,g0,n,s];linarith only[payContra73,t,x,u6,u1,u4,h.b0,h.cz,y,ut,ezr,erz,o,m,n,a0,s];linarith only[payContra73,t,x,u6,u1,u4,h.b0,h.cz,y,ut,ezr,erz,o,m,n,a0,s]
   ·have mixZ:=uuq (by decide) o mix (by decide)
    try simp only[ubq,psiSpec] at mixZ
    obtain ⟨j,n⟩:=mixZ
    linarith only[payContra73,t,x,u1,h.q.ha,h.b0,h.cz,y,re,ut,ezr,erz,o,m,k0,g0,n]
   ·rcases h.vCases with j|⟨j,n,j0,h0,d1,c1⟩
    ·have mixZ:=uuq (by decide) o mix (by decide)
     try simp only[ubq,psiSpec] at mixZ
     obtain ⟨a0,d⟩:=mixZ
     rcases h.noGPay with s|⟨s,m0⟩|s;exact q8 AfK 8 u6 u8 v6 h.b0 h.so az hz.hw o s;exact q1 Afw 1 l s;rcases h.zero67 with e0|e0|e0|⟨e0,y0⟩|e0|e0|e0;exact q1 Afw 1 l e0;exact q3 AfA 0 f0 e0;linarith only[payContra73,t,x,u4,h.b0,h.cz,u5,y,ut,ue,erz,hz.hw,o,m,j,d,e0];linarith only[payContra73,t,x,u4,h.b0,h.cz,u5,y,h.oddLimit,re,ut,ay,erz,o,m,j,d,y0];linarith only[payContra73,t,x,u6,u1,u4,h.b0,h.cz,y,ut,erz,o,m,g0,j,d,e0];linarith only[payContra73,t,x,u4,h.b0,h.cz,u5,y,re,ut,ue,erz,o,m,j,d,e0];linarith only[payContra73,t,x,u6,u1,u4,h.b0,h.cz,u5,y,ut,erz,o,m,j,d,e0]
    ·obtain ⟨ve,vr,vw,_⟩:=v3 j
     have mixZ:=uuq (by decide) o mix (by decide)
     try simp only[ubq,psiSpec] at mixZ
     obtain ⟨a0,d⟩:=mixZ
     linarith only[payContra73,t,x,u1,h.b0,h.cz,y,rb,o,m,g0,j,n,c1,ve,vr,d]
   ·rcases h.vCases with j|⟨j,n,j0,h0,d1,c1⟩
    ·have mixZ:=uuq (by decide) o mix (by decide)
     try simp only[ubq,psiSpec] at mixZ
     obtain ⟨a0,d⟩:=mixZ
     rcases h.zero67 with s|s|s|⟨s,m0⟩|s|s|s;exact q1 Afw 1 l s;exact q3 AfA 0 f0 s;linarith only[payContra73,t,x,u6,u1,u8,u4,h.b0,h.cz,u5,y,ut,erz,o,m,d,s];linarith only[payContra73,t,x,u4,h.b0,h.cz,u5,y,re,ut,ue,erz,o,m,j,d,m0];linarith only[payContra73,t,x,u6,u1,u4,h.b0,h.cz,y,ut,erz,o,m,g0,j,d,s];linarith only[payContra73,t,x,u4,h.b0,h.cz,u5,y,re,ut,ue,erz,o,m,j,d,s];linarith only[payContra73,t,x,u6,u1,u4,h.b0,h.cz,u5,y,ut,erz,o,m,j,d,s]
    ·obtain ⟨ve,vr,vw,_⟩:=v3 j
     have mixZ:=uuq (by decide) o mix (by decide)
     try simp only[ubq,psiSpec] at mixZ
     obtain ⟨a0,d⟩:=mixZ
     linarith only[payContra73,t,x,u1,h.b0,h.cz,y,o,m,g0,j,n,c1,ve,vr,vw,d]
  ·rcases h.ucJ with ⟨l,f0⟩|⟨l,f0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩
   ·have mixZ:=uih (by decide) o mix
    try simp only[ubq,psiSpec] at mixZ
    rcases mixZ with ⟨j,n⟩
    ·linarith only[payContra73,t,x,u6,u8,v6,u4,h.b0,h.cz,av,ezr,erz,o,m,l,f0,n]
   ·rcases h.vCases with j|⟨j,n,j0,h0,d1,c1⟩
    ·have mixZ:=uih (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·linarith only[payContra73,t,x,v4,h.b0,h.cz,u5,y,re,ut,rb,ez,o,m,f0,j,d]
    ·obtain ⟨ve,vr,vw,_⟩:=v3 j
     have mixZ:=uih (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·linarith only[payContra73,t,x,u1,h.b0,h.cz,y,rb,o,m,f0,j,n,c1,ve,vr,d]
   ·have mixZ:=uih (by decide) o mix
    try simp only[ubq,psiSpec] at mixZ
    rcases mixZ with ⟨j,n⟩
    ·linarith only[payContra73,t,x,u6,u1,u8,u4,h.b0,h.cz,u5,y,ut,erz,o,m,g0,n]
   ·have mixZ:=uih (by decide) o mix
    try simp only[ubq,psiSpec] at mixZ
    rcases mixZ with ⟨j,n⟩
    ·linarith only[payContra73,t,x,v4,u1,h.b0,h.cz,u5,y,un,ez,ezr,erz,o,m,g0,n]
   ·have mixZ:=uih (by decide) o mix
    try simp only[ubq,psiSpec] at mixZ
    rcases mixZ with ⟨j,n⟩
    ·linarith only[payContra73,t,x,u1,h.q.ha,h.b0,h.cz,y,re,ut,ezr,erz,o,m,k0,g0,n]
   ·rcases h.vCases with j|⟨j,n,j0,h0,d1,c1⟩
    ·have mixZ:=uih (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·linarith only[payContra73,t,x,v4,u1,h.b0,h.cz,u5,y,re,ut,rb,o,m,g0,j,d]
    ·obtain ⟨ve,vr,vw,_⟩:=v3 j
     have mixZ:=uih (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·linarith only[payContra73,t,x,u1,h.b0,h.cz,y,rb,o,m,g0,j,n,c1,ve,vr,d]
   ·rcases h.vCases with j|⟨j,n,j0,h0,d1,c1⟩
    ·have mixZ:=uih (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·linarith only[payContra73,t,x,v4,h.b0,h.cz,u5,y,ut,ue,ez,erz,o,m,g0,j,d]
    ·obtain ⟨ve,vr,vw,_⟩:=v3 j
     have mixZ:=uih (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·linarith only[payContra73,t,x,u1,h.b0,h.cz,y,o,m,g0,j,n,c1,ve,vr,vw,d]
  ·rcases h.ucJ with ⟨l,f0⟩|⟨l,f0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩
   ·have mixZ:=uiS (by decide) o mix
    try simp only[ubq,psiSpec] at mixZ
    rcases mixZ with ⟨j,n⟩
    ·linarith only[payContra73,t,x,u6,u8,v6,u4,h.b0,h.cz,av,ezr,erz,o,m,l,f0,n]
   ·rcases h.vCases with j|⟨j,n,j0,h0,d1,c1⟩
    ·have mixZ:=uiS (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·linarith only[payContra73,t,x,v4,h.b0,h.cz,u5,y,re,ut,rb,ez,o,m,f0,j,d]
    ·obtain ⟨ve,vr,vw,_⟩:=v3 j
     have mixZ:=uiS (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·linarith only[payContra73,t,x,u1,h.b0,h.cz,y,rb,o,m,f0,j,n,c1,ve,vr,d]
   ·have mixZ:=uiS (by decide) o mix
    try simp only[ubq,psiSpec] at mixZ
    rcases mixZ with ⟨j,n⟩
    ·linarith only[payContra73,t,x,u6,u1,u8,h.b0,h.cz,u5,y,ut,ezr,erz,o,m,g0,n]
   ·have mixZ:=uiS (by decide) o mix
    try simp only[ubq,psiSpec] at mixZ
    rcases mixZ with ⟨j,n⟩
    ·linarith only[payContra73,t,x,v4,u1,h.b0,h.cz,u5,y,un,ez,ezr,erz,o,m,g0,n]
   ·have mixZ:=uiS (by decide) o mix
    try simp only[ubq,psiSpec] at mixZ
    rcases mixZ with ⟨j,n⟩
    ·linarith only[payContra73,t,x,u1,h.q.ha,h.b0,h.cz,y,re,ut,ezr,erz,o,m,k0,g0,n]
   ·rcases h.vCases with j|⟨j,n,j0,h0,d1,c1⟩
    ·have mixZ:=uiS (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·linarith only[payContra73,t,x,v4,u1,h.b0,h.cz,u5,y,re,ut,rb,o,m,g0,j,d]
    ·obtain ⟨ve,vr,vw,_⟩:=v3 j
     have mixZ:=uiS (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·linarith only[payContra73,t,x,u1,h.b0,h.cz,y,rb,o,m,g0,j,n,c1,ve,vr,d]
   ·rcases h.vCases with j|⟨j,n,j0,h0,d1,c1⟩
    ·have mixZ:=uiS (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·linarith only[payContra73,t,x,v4,h.b0,h.cz,u5,y,ut,ue,ez,erz,o,m,g0,j,d]
    ·obtain ⟨ve,vr,vw,_⟩:=v3 j
     have mixZ:=uiS (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·linarith only[payContra73,t,x,u1,h.b0,h.cz,y,o,m,g0,j,n,c1,ve,vr,vw,d]
  ·have mixZ:=ums (by decide) o mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨l,f0,k0⟩|⟨l,f0,k0⟩|⟨l,f0⟩;linarith only[payContra73,t,x,u1,h.b0,h.so,h.cz,v5,y,ut,ez,kz,kwz,o,m,k0];linarith only[payContra73,t,x,u1,h.b0,h.so,v5,y,ut,ez,kz,kwz,o,m,f0,k0];linarith only[payContra73,t,x,u1,h.b0,h.so,h.cz,v5,y,ut,ez,kz,kwz,m,l,f0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hi
  have x:=h.pay.pole.1
  have d:=h.q.hL
  have u0:=h.pay.pos
  have u2:=h.q.hv.2
  have u3:=h.q.he.1
  have u4:=h.pay.floor
  have u5:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine Int.not_lt.mp ?_
  intro payContra73
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o,m⟩|⟨o,m⟩|⟨o,m,v0⟩|⟨o,m,v0⟩|⟨o,m⟩
  ·rcases hf with l|l
   ·obtain ⟨j,c0⟩:=ust mix o
    by_cases neg:k-r+w<0
    ·rcases more.2 neg with aa|aa <;> linarith only[payContra73,h.bi,h.q.hK,h.q.ha,h.q.hc,h.q.hv.1,u3,u5,h.q.hr,h.so,h.q.hs,hw,un,um,uv,ur,ue,gr,re,her,ef,lf,rb,o,d,t,u2,h.b0,h.cz,u0,x,u4,ut,av,uk,cm,hg,ie,m,l,c0,neg,aa]
    ·linarith only[payContra73,h.bi,h.q.hK,h.q.ha,h.q.hc,h.q.hv.1,u3,u5,h.q.hr,h.so,h.q.hs,hw,un,um,uv,ur,ue,gr,re,her,ef,lf,rb,o,d,t,u2,h.b0,h.cz,u0,x,u4,ut,av,uk,cm,hg,ie,m,l,c0,neg]
   ·obtain ⟨j,c0⟩:=ust mix o
    linarith only[payContra73,d,u3,t,h.b0,h.so,h.cz,u0,x,un,av,cm,hg,ie,o,m,l,c0]
  ·rcases hf with l|l
   ·rcases h.far1 hg more o with j|j
    ·obtain ⟨n,y,p0⟩:=uip mix o (by decide)
     linarith only[payContra73,d,u5,t,h.b0,h.so,h.cz,u0,x,ut,cm,hg,ie,o,m,l,p0]
    ·rcases h.bucket hg with n|⟨n,y⟩|⟨n,y⟩|⟨n,y⟩
     ·exact q1 Afw 5 j n
     ·obtain ⟨s,m0,q0⟩:=uip mix o (by decide)
      linarith only[payContra73,d,t,u2,h.b0,h.so,h.cz,u0,x,ut,ie,o,m,l,j,y,q0]
     ·obtain ⟨s,m0,q0⟩:=uip mix o (by decide)
      linarith only[payContra73,d,t,u2,h.b0,h.so,h.cz,u0,x,ut,ie,o,m,l,n,y,q0]
     ·obtain ⟨s,m0,q0⟩:=uip mix o (by decide)
      linarith only[payContra73,d,u5,t,h.b0,h.so,h.cz,u0,x,ut,ie,o,m,l,n,y,q0]
   ·rcases h.far1 hg more o with j|j
    ·obtain ⟨n,y,p0⟩:=uip mix o (by decide)
     linarith only[payContra73,d,u3,t,h.b0,h.so,h.cz,u0,x,un,av,cm,hg,ie,o,m,l,p0]
    ·rcases h.bucket hg with n|⟨n,y⟩|⟨n,y⟩|⟨n,y⟩
     ·exact q1 Afw 5 j n
     ·obtain ⟨s,m0,q0⟩:=uip mix o (by decide)
      linarith only[payContra73,d,u3,t,h.b0,h.so,h.cz,u0,x,un,av,ie,o,m,l,j,y,q0]
     ·obtain ⟨s,m0,q0⟩:=uip mix o (by decide)
      linarith only[payContra73,d,u3,t,h.b0,h.so,h.cz,u0,x,un,av,ie,o,m,l,n,y,q0]
     ·obtain ⟨s,m0,q0⟩:=uip mix o (by decide)
      linarith only[payContra73,d,u3,t,h.b0,h.so,h.cz,u0,x,un,av,ie,o,m,l,n,y,q0]
  ·rcases id hp with l|⟨l,f0⟩|l;linarith only[o,l];rcases usu mix o hp (by decide) with ⟨j,c0,j0⟩|⟨j,c0⟩;linarith only[payContra73,t,u2,h.b0,h.so,h.cz,u0,x,ut,cm,ie,gr,her,o,v0,f0,j0];linarith only[l,j];rcases usu mix o hp (by decide) with ⟨j,c0,j0⟩|⟨j,c0⟩;linarith only[l,j];linarith only[payContra73,d,t,u2,h.b0,h.cz,x,u4,ut,av,cm,ie,gr,her,hw,v0,l,c0]
  ·obtain ⟨l,f0⟩:=uoU mix o (by decide) (by decide)
   linarith only[payContra73,d,t,u2,h.b0,h.cz,x,u4,ut,av,cm,ie,gr,her,hw,o,v0,f0]
  ·obtain ⟨l,f0⟩:=uoU mix o (by decide) (by decide)
   linarith only[payContra73,d,t,u2,h.b0,h.cz,x,u4,ut,av,cm,ie,gr,her,hw,o,m,f0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hi
  have x:=h.pay.pos
  have o:=h.pay.pole.1
  have u0:=h.q.hc
  have u2:=h.q.he.1
  have u3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine Int.not_lt.mp ?_
  intro payContra73
  have rv:2*v≤r:=h.twoV73 hv
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,ubL,ubM,ubq,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with l|l
    ·have j:=l
     obtain ⟨m,d0⟩:=mixCell
     linarith only[payContra73,u0,u2,n,h.b0,h.so,h.cz,x,o,un,av,hg,ie,hs,hL,wax1,l,m,d0]
    ·rcases uca nuq with j|⟨j,d⟩
     ·have m:=l
      obtain ⟨s,m0⟩:=mixCell
      linarith only[payContra73,u0,n,u3,h.b0,h.so,h.cz,x,o,ut,hg,ie,hs,hL,wax1,l,s,m0]
     ·have m:=l
      obtain ⟨s,m0⟩:=mixCell
      linarith only[hg,d,s]
   ·rcases nu with l|l
    ·have j:=l
     obtain ⟨m,d0,p0,x0⟩:=mixCell
     linarith only[payContra73,u0,u2,n,h.b0,h.so,h.cz,x,o,un,av,hg,ie,hs,wax1,wax3,l,m,x0]
    ·rcases uca nuq with j|⟨j,d⟩
     ·have m:=l
      obtain ⟨s,m0,q0,t0⟩:=mixCell
      linarith only[payContra73,u0,n,u3,h.b0,h.so,h.cz,x,o,ut,hg,ie,hs,wax1,wax3,l,s,t0]
     ·have m:=l
      obtain ⟨s,m0,q0,t0⟩:=mixCell
      linarith only[hg,d,s]
   ·rcases nu with l|l
    ·have j:=l
     obtain ⟨m,d0,p0,x0⟩:=mixCell
     linarith only[payContra73,u0,u2,n,h.b0,h.so,h.cz,x,o,un,av,hg,ie,hs,wax1,wax3,l,m,x0]
    ·rcases uca nuq with j|⟨j,d⟩
     ·have m:=l
      obtain ⟨s,m0,q0,t0⟩:=mixCell
      linarith only[payContra73,u0,n,u3,h.b0,h.so,h.cz,x,o,ut,ie,hs,g0x0,wax1,wax3,l,j,t0]
     ·have m:=l
      obtain ⟨s,m0,q0,t0⟩:=mixCell
      linarith only[hg,d,s]
   ·rcases nu with l|l
    ·have j:=l
     obtain ⟨m,d0,p0⟩:=mixCell
     linarith only[payContra73,u0,n,h.b0,h.so,h.cz,x,o,un,av,ur,ie,hs,rv,lmu,g0x0,wax2,l,p0]
    ·have j:=l
     obtain ⟨m,d0,p0⟩:=mixCell
     linarith only[payContra73,u0,n,h.b0,h.so,h.cz,x,o,un,ue,ie,hs,rv,g0x0,wax0,wax2,p0]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain l|l:=nu2;rcases nu with j|j;linarith only[payContra73,u2,n,h.b0,h.so,h.cz,x,o,un,av,cm,ie,hs,hL,lmu2,g0x0,y2,y,l,j];linarith only[payContra73,u2,n,h.b0,h.so,h.cz,x,o,un,av,cm,ie,hs,lmu2,lmu,g0x0,y2,y,l,j];rcases uca nuq2 with j|⟨j,d⟩;rcases nu with m|m;linarith only[payContra73,n,h.b0,h.so,h.cz,x,o,un,uv,av,cm,ie,hs,lmu,g0x0,y2,y,l,j,m];linarith only[payContra73,n,u3,h.b0,h.so,h.cz,x,o,ut,cm,ie,hs,lmu2,g0x0,y2,y,l,j,m];rcases nu with m|m;linarith only[payContra73,n,h.q.ha,h.b0,h.so,h.cz,x,o,ut,cm,ie,hs,rv,lmu,g0x0,y2,y,l,d,m];linarith only[payContra73,u2,n,h.q.hs,h.b0,h.so,h.cz,x,o,ut,cm,hs,rv,g0x0,y2,y,l,j,m]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.hi
  have x:=h.pay.pole.1
  have u0:=h.q.hc
  have u1:=h.q.hL
  have u2:=h.q.he.1
  have u4:=h.q.ha
  have u5:=high.w2
  have u6:=h.q.hv.1
  have u7:=h.pay.pos
  have u8:=h.q.he.2
  have v2:=h.q.hv.2
  have v3:=h.q.hp
  have v7:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine Int.not_lt.mp ?_
  intro payContra73
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have paired:=unV (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,ubL,ubM,ubq,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact q8 AfK 9 u6 v2 u4 h.b0 h.so hg hw m wax0
   ·exact q8 AfK 5 u6 v2 u4 h.b0 h.so hg hw m wax0
   ·obtain ⟨l,f0,k0⟩:=mixCell
    linarith only[payContra73,u0,u6,h.b0,h.so,h.cz,u7,x,un,av,hg,ie,hw,m,wax0,wax1,wax2,k0]
   ·obtain ⟨l,f0⟩:=mixCell
    obtain j|j:=step53 r 230;obtain o|o:=ubS v3 (by decide) 114;linarith only[u8,u6,v2,u4,h.b0,h.so,hg,m,wax0,o];linarith only[u6,u4,h.b0,h.so,hg,ie,m,wax0,j,o];rcases h.vCases with o|⟨o,d0,p0,x0,i1,k1⟩;obtain s|s:=ubS v3 (by decide) 115;linarith only[payContra73,u0,u1,n,h.b0,h.so,h.cz,u7,un,ut,g0x0,wax0,wax1,f0,j,o,s];linarith only[payContra73,u0,u1,u2,n,h.b0,h.so,h.cz,u7,x,ut,g0x0,wax0,wax1,f0,o,s];obtain s|s:=ubS v3 (by decide) 115;exact q6 AfG 20 u8 hg m wax0 d0 x0 s;linarith only[payContra73,u0,u1,n,h.b0,h.cz,x,v7,ie,m,g0x0,wax0,wax1,f0,o,d0,k1,s]
   ·obtain ⟨l,f0,k0,d⟩:=mixCell
    linarith only[payContra73,u0,u2,n,h.b0,h.so,h.cz,u7,x,un,av,hg,ie,m,wax0,wax1,wax3,d]
   ·obtain ⟨l,f0,k0⟩:=mixCell
    obtain j|j:=ubS v3 (by decide) 89;obtain o|o:=step53 k 165;exact q8 AfK 19 u6 v2 u4 h.b0 h.so hg m wax0 o;obtain s|s:=step53 i 0;linarith only[u8,u6,u4,h.b0,hg,la,m,wax0,j,s];linarith only[payContra73,u0,u1,v2,u4,h.b0,h.cz,u7,un,ut,hg,ie,m,wax0,wax2,k0,o,s];rcases h.vCases with o|⟨o,d0,p0,x0,i1,k1⟩;rcases h.ueM high with ⟨s,m0⟩|s|⟨s,m0,q0,t0⟩|⟨s,m0,q0,t0⟩;linarith only[payContra73,u0,u1,u2,n,h.b0,h.so,h.cz,u7,av,m,g0x0,wax0,wax2,k0,j,o,s];linarith only[payContra73,u0,u1,u2,n,h.b0,h.cz,u7,x,ut,m,g0x0,wax0,wax2,k0,j,o,s];linarith only[payContra73,u0,u1,u2,n,h.b0,h.so,h.cz,u7,x,ut,hg,m,wax0,wax2,k0,o,m0];linarith only[payContra73,u0,u1,u8,u6,v2,h.b0,h.so,h.cz,x,v7,ut,hg,m,wax0,wax2,k0,q0];linarith only[payContra73,u0,u1,n,h.b0,h.cz,u7,x,ie,m,g0x0,wax0,wax2,k0,j,o,d0,k1]
   ·rcases h.ubv high with ⟨l,f0⟩|⟨l,f0,k0,d⟩|⟨l,f0,k0,d⟩|⟨l,f0,k0,d,w0⟩|⟨l,f0,k0,d,w0⟩
    ·obtain ⟨j,t,j0,_⟩:=mixCell
     linarith only[payContra73,u0,n,h.b0,h.cz,uv,av,ie,lm,m,u5,g0x0,wax0,wax1,wax2,l,f0,j0]
    ·obtain ⟨j,t,j0,_⟩:=mixCell
     obtain o|o:=ubS v3 (by decide) 85;obtain s|s:=step53 r 170;linarith only[u6,v2,u4,hg,lm,m,f0,s];rcases h.vCases with e0|⟨e0,y0,f1,x1,e2,p2⟩;obtain l0|l0:=step53 p 834;obtain n0|n0:=step53 k 213;obtain o0|o0:=step53 p 798;linarith only[u8,u6,v2,m,g0x0,wax0,f0,d,o,o0];linarith only[payContra73,u0,h.b0,h.cz,x,ut,m,g0x0,wax0,wax1,wax2,k0,j0,o,s,e0,n0,o0];linarith only[payContra73,u0,u8,u4,h.b0,h.cz,x,ut,g0x0,wax1,wax2,d,j,j0,o,e0,l0,n0];linarith only[payContra73,u4,h.b0,h.cz,x,ut,cm,m,g0x0,wax0,wax1,wax2,k0,j0,o,s,e0,l0];linarith only[u8,v2,hg,m,u5,o,e0,y0];rcases h.vCases with s|⟨s,m0,q0,t0,i2,a2⟩;linarith only[payContra73,u0,u2,n,h.b0,h.cz,x,ut,m,g0x0,wax0,wax1,wax2,f0,d,j0,o,s];linarith only[payContra73,u0,n,h.b0,h.cz,x,ie,m,g0x0,wax0,wax1,wax2,d,j0,o,s,m0,a2]
    ·rcases h.vCases with j|⟨j,t,j0,h0,d1,c1⟩
     ·obtain ⟨o,d0,p0,_⟩:=mixCell
      obtain s|s:=step53 k 213;linarith only[u8,lm,m,g0x0,wax0,f0,j,s];obtain e0|e0:=step53 p 834;obtain l0|l0:=step53 a 0;linarith only[u8,m,g0x0,wax0,k0,d,j,s,e0,l0];linarith only[payContra73,u0,u8,n,h.b0,h.cz,x,ut,m,g0x0,wax0,wax1,wax2,d,j,p0,s,l0];linarith only[payContra73,u0,n,u4,h.b0,h.cz,x,ut,hg,m,wax0,wax1,wax2,k0,j,p0,s,e0]
     ·exact q6 AfG 0 u8 n u5 k0 j t
    ·obtain ⟨j,t,j0,_⟩:=mixCell
     linarith only[payContra73,u0,u2,n,h.b0,h.cz,x,ut,ie,lm,m,g0x0,wax0,wax1,wax2,f0,d,j0]
    ·obtain ⟨j,t,j0,_⟩:=mixCell
     linarith only[payContra73,u0,u2,n,h.b0,h.cz,x,ut,ie,lm,m,g0x0,wax0,wax1,wax2,f0,d,j0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨l,f0⟩|⟨l,f0,k0,d⟩|⟨l,f0,k0,d⟩|⟨l,f0,k0,d,w0⟩|⟨l,f0,k0,d,w0⟩
     ·obtain ⟨j,t⟩:=mixCell
      linarith only[payContra73,u0,u1,n,h.b0,h.cz,uv,av,ie,lm,m,u5,g0x0,wax0,y7,l,f0,t]
     ·obtain ⟨j,t⟩:=mixCell
      obtain o|o:=ubS v3 (by decide) 85;linarith only[payContra73,u0,u1,u6,u4,h.b0,h.cz,x,ut,lm,m,u5,g0x0,wax0,y7,d,t,o];linarith only[payContra73,u0,u1,n,h.b0,h.cz,x,ut,ie,m,g0x0,wax0,y7,f0,k0,d,t,o]
     ·rcases h.vCases with j|⟨j,t,j0,h0,d1,c1⟩
      ·obtain ⟨o,d0⟩:=mixCell
       linarith only[payContra73,u0,u1,n,u4,h.b0,h.cz,x,ut,lm,m,g0x0,wax0,y7,f0,d,j,d0]
      ·exact q6 AfG 0 u8 n u5 k0 j t
     ·obtain ⟨j,t⟩:=mixCell
      linarith only[payContra73,u0,u1,u2,n,h.b0,h.cz,x,ut,ie,lm,m,g0x0,wax0,y7,f0,d,t]
     ·obtain ⟨j,t⟩:=mixCell
      linarith only[payContra73,u0,u1,u2,n,h.b0,h.cz,x,ut,ie,lm,m,g0x0,wax0,y7,f0,d,t]
    ·rcases h.ubv high with ⟨l,f0⟩|⟨l,f0,k0,d⟩|⟨l,f0,k0,d⟩|⟨l,f0,k0,d,w0⟩|⟨l,f0,k0,d,w0⟩
     ·obtain ⟨j,t⟩:=mixCell
      linarith only[payContra73,u0,u1,n,h.b0,h.cz,uv,av,ie,lm,m,u5,g0x0,wax1,ge8,l,f0,t]
     ·obtain ⟨j,t⟩:=mixCell
      linarith only[payContra73,u0,u1,u2,n,u6,h.b0,h.cz,x,ut,m,u5,g0x0,wax1,ge8,f0,d,t]
     ·rcases h.vCases with j|⟨j,t,j0,h0,d1,c1⟩
      ·obtain ⟨o,d0⟩:=mixCell
       linarith only[payContra73,u0,u1,n,u4,h.b0,h.cz,x,ut,lm,m,g0x0,wax1,ge8,f0,d,j,d0]
      ·exact q6 AfG 0 u8 n u5 k0 j t
     ·obtain ⟨j,t⟩:=mixCell
      linarith only[payContra73,u0,u1,u2,n,h.b0,h.cz,x,ut,ie,lm,m,g0x0,wax1,ge8,f0,d,t]
     ·obtain ⟨j,t⟩:=mixCell
      linarith only[payContra73,u0,u1,u2,n,h.b0,h.cz,x,ut,ie,lm,m,g0x0,wax1,ge8,f0,d,t]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 g0x0 with l|⟨l,f0⟩|l;linarith only[payContra73,u1,u2,n,h.b0,h.so,h.cz,u7,x,un,av,ie,m,g0x0,g0x1,y,y2,l];linarith only[payContra73,u2,n,h.b0,h.so,h.cz,u7,x,un,av,ie,m,g0x0,g0x1,y,y2,l,f0];rcases h.ubv high with ⟨j,t⟩|⟨j,t,j0,h0⟩|⟨j,t,j0,h0⟩|⟨j,t,j0,h0,d1⟩|⟨j,t,j0,h0,d1⟩;linarith only[payContra73,u1,n,h.b0,h.cz,uv,av,ie,lm,m,u5,g0x0,g0x1,y,y2,l,j,t];linarith only[payContra73,u1,u2,n,u6,h.b0,h.cz,x,ut,m,u5,g0x0,g0x1,y,y2,l,t,h0];linarith only[payContra73,u1,n,h.b0,h.cz,x,ut,uv,ie,m,u5,high.w5,g0x0,g0x1,y,y2,l,h0];linarith only[payContra73,u1,u2,n,h.b0,h.cz,x,ut,ie,lm,m,g0x0,g0x1,y,y2,l,t,h0];linarith only[payContra73,u1,u2,n,h.b0,h.cz,x,ut,ie,lm,m,g0x0,g0x1,y,y2,l,t,h0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 g0x0 with l|⟨l,f0,k0⟩|l;linarith only[payContra73,u1,u2,n,h.b0,h.so,h.cz,u7,x,un,av,ie,m,g0x0,g0x1,y,y2,l];linarith only[payContra73,u2,n,u4,h.b0,h.so,h.cz,u7,x,ut,lm,u5,g0x0,g0x1,y,y2,l,f0];linarith only[payContra73,u1,u2,u6,h.b0,h.cz,x,v7,ut,ie,lm,m,u5,g0x0,g0x1,y,y2,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[payContra73,u1,u2,n,u4,h.b0,h.cz,u7,x,ut,av,la,m,u5,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
