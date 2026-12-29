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
namespace ProximityPrize.SubmissionBinaryLower.uAoa
noncomputable section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower.uAoa
open ProximityPrize.SubmissionBinaryLower.uAoa
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2 → q2
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → q3
open ProximityPrize.SubmissionBinaryLower.FQ renaming f5 → q5
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → q6
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8 → q8
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9 → q9


section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uChP:MixRules62 .aux 512 ⟨28483374605,24370909273,-39999997000,8705776228,15698283608,-24404059436,-648720163,0,40000000000,40000000120,598568751,1385242775,-14010769711,40000000010,1061478717,1133473909,54060014⟩ 391859546:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.q.hL
  have y:=h.q.hX
  have u3:=h.q.hr
  have u5:=h.q.hi
  have u6:=h.limit
  have u8:=h.pay.pole.1
  have u9:=h.q.he.1
  have v1:=h.q.hv.1
  have v4:=h.q.hv.2
  have v5:=h.q.he.2
  have v6:=h.pay.pos
  have v7:=hz.hw
  have v8:=hz.hv
  have y1:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨o,m,a1,n1⟩|⟨o,m⟩|⟨o,m⟩|⟨o,m⟩|⟨o,m⟩
  ·have mixZ:=uo5 (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨l,c0,j0,l0⟩|⟨l,c0,j0,l0,y0⟩;linarith only[J,n,u5,h.q.hs,h.bi,h.cz,v6,u8,un,ue,ezr,erz,o,m,a1,n1,l0];linarith only[J,n,u5,h.q.hs,h.bi,v6,u8,un,ue,ezr,erz,o,m,a1,n1,l0,y0]
  ·rcases h.noGPay with l|⟨l,c0⟩|l
   ·exact q8 AfK 18 u9 v1 v4 h.b0 h.so az v7 o l
   ·rcases h.cash67 with j|⟨j,a0⟩
    ·exact q1 Afw 0 l j
    ·have mixZ:=ukU (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,x⟩|⟨s,x,n0⟩;linarith only[J,n,t,y,u3,h.bi,h.cz,y1,re,ur,ezr,erz,az,v7,o,m,a0,x];linarith only[J,n,t,y,u3,h.bi,y1,re,ur,ezr,erz,az,v7,o,m,a0,x,n0]
   ·rcases h.ucJ with ⟨j,a0⟩|⟨j,a0⟩|⟨j,a0,m0,p0⟩|⟨j,a0,m0,p0⟩|⟨j,a0,m0,p0⟩|⟨j,a0,m0,p0⟩|⟨j,a0,m0,p0⟩
    ·rcases h.cash67 with s|⟨s,x⟩
     ·exact q1 Afw 0 j s
     ·have mixZ:=ukU (by decide) o mix
      try simp only[ubq,auxSpec] at mixZ
      rcases mixZ with ⟨d0,d⟩|⟨d0,d,o0⟩;linarith only[J,n,t,y,v4,u3,h.bi,h.cz,re,ezr,erz,az,v7,o,m,l,x,d];linarith only[J,n,t,y,v4,u3,h.bi,re,ezr,erz,az,v7,o,m,l,x,d,o0]
    ·rcases h.vCases with s|⟨s,x,n0,r0,e1,b1⟩
     ·have mixZ:=ukU (by decide) o mix
      try simp only[ubq,auxSpec] at mixZ
      rcases mixZ with ⟨d0,d⟩|⟨d0,d,o0⟩;linarith only[J,n,t,y,v5,h.bi,h.cz,u6,re,ut,ez,o,m,l,j,a0,s,d];linarith only[J,n,t,y,v5,h.bi,u6,re,ut,ez,o,m,l,j,a0,s,d,o0]
     ·obtain ⟨ve,vr,vw,_⟩:=v8 s
      have mixZ:=ukU (by decide) o mix
      try simp only[ubq,auxSpec] at mixZ
      rcases mixZ with ⟨d0,d⟩|⟨d0,d,o0⟩;linarith only[J,n,t,y,h.b0,h.bi,h.cz,u8,o,m,l,a0,s,x,b1,ve,vr,d];linarith only[J,n,t,y,u5,h.bi,u8,o,m,l,a0,s,x,b1,ve,vr,d,o0]
    ·have mixZ:=ukU (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,x⟩|⟨s,x,n0⟩;rcases h.ucM with d0|d0|d0|d0|⟨d0,d⟩|d0|d0|d0;exact q1 Afw 1 j d0;exact q3 AfA 0 a0 d0;linarith only[J,n,t,y,u9,v1,u3,h.bi,h.cz,ut,erz,o,m,j,m0,p0,x,d0];linarith only[J,n,t,y,u9,v1,u3,h.bi,h.cz,u6,ut,ez,erz,o,m,j,x,d0];linarith only[J,n,t,y,u9,u3,h.bi,h.cz,u6,ut,ez,ezr,erz,o,m,j,x,d];linarith only[J,n,t,y,u9,v1,u3,h.bi,h.cz,ut,ez,erz,o,m,j,m0,x,d0];linarith only[J,n,t,y,u9,u3,h.bi,h.cz,u6,ut,ez,ezr,erz,o,m,j,x,d0];linarith only[J,n,t,y,u9,v1,u3,h.bi,h.cz,u6,ut,ez,erz,o,m,j,x,d0];linarith only[J,n,t,y,u9,v1,u3,h.bi,u6,ut,ez,erz,o,m,j,p0,x,n0]
    ·have mixZ:=ukU (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,x⟩|⟨s,x,n0⟩
     ·rcases h.zero66 with d0|d0|d0|d0
      ·exact q1 Afw 1 j d0
      ·exact q3 AfA 0 a0 d0
      ·rcases h.vCases with f0|⟨f0,s0,v0,w0,o1,s1⟩
       ·rcases h.ucM with g0|g0|g0|g0|⟨g0,u0⟩|g0|g0|g0;exact q1 Afw 1 j g0;exact q3 AfA 0 a0 g0;rcases h.zero67 with k0|k0|k0|⟨k0,f1⟩|k0|k0|k0;exact q1 Afw 1 j k0;exact q3 AfA 0 a0 k0;linarith only[J,n,t,y,u9,u3,h.bi,h.cz,ut,erz,o,m,j,p0,x,f0,g0,k0];linarith only[J,n,t,y,u3,h.bi,h.cz,ut,erz,o,m,j,p0,x,d0,f0,g0,f1];linarith only[J,n,t,y,u3,h.bi,h.cz,ut,erz,o,m,j,p0,x,d0,f0,g0,k0];linarith only[J,n,t,y,u3,h.bi,h.cz,ut,erz,o,m,j,p0,x,d0,f0,g0,k0];linarith only[J,n,t,y,u3,h.bi,h.cz,ut,erz,o,m,j,p0,x,d0,f0,g0,k0];linarith only[J,n,t,y,u9,v1,u3,h.bi,h.cz,u6,ut,ez,erz,o,m,j,x,g0];linarith only[J,n,t,y,u9,u3,h.bi,h.cz,u6,ut,ez,erz,o,m,j,x,f0,u0];linarith only[J,n,t,y,u9,u3,h.bi,h.cz,ut,ez,erz,o,m,j,p0,x,f0,g0];linarith only[J,n,t,y,u9,u3,h.bi,h.cz,u6,ut,ez,erz,o,m,j,x,f0,g0];linarith only[J,n,t,y,u9,v1,u3,h.bi,h.cz,u6,ut,ez,erz,o,m,j,x,g0]
       ·obtain ⟨ve,vr,vw,_⟩:=v8 f0
        linarith only[J,n,t,y,u5,h.bi,h.cz,u8,o,m,p0,x,d0,f0,s0,s1,vr,vw]
      ·linarith only[J,n,t,y,v5,u5,h.bi,h.cz,u8,un,ez,ezr,erz,o,m,p0,x,d0]
     ·linarith only[J,n,t,y,v5,u5,h.bi,u6,u8,un,ez,ezr,erz,o,m,p0,x,n0]
    ·have mixZ:=ukU (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,x⟩|⟨s,x,n0⟩;linarith only[J,n,t,y,v1,v4,u3,h.bi,h.cz,ut,ez,erz,o,m,j,m0,p0,x];linarith only[J,n,t,y,v1,v4,u3,h.bi,ut,ez,erz,o,m,j,m0,p0,x,n0]
    ·rcases h.vCases with s|⟨s,x,n0,r0,e1,b1⟩
     ·have mixZ:=ukU (by decide) o mix
      try simp only[ubq,auxSpec] at mixZ
      rcases mixZ with ⟨d0,d⟩|⟨d0,d,o0⟩;rcases h.ufO j a0 with ⟨f0,alignedPay⟩|⟨⟨f0,s0⟩,alignedPay⟩|⟨f0,alignedPay⟩|⟨f0,alignedPay⟩|⟨f0,alignedPay⟩;rcases alignedPay with g0|g0;linarith only[J,n,t,y,u9,u3,h.bi,h.cz,ut,erz,o,m,j,p0,s,d,f0,g0];linarith only[J,n,t,y,u9,v1,v4,u3,h.bi,h.cz,u6,ut,erz,o,m,j,d,g0];rcases alignedPay with g0|⟨g0,u0⟩;linarith only[J,n,t,y,u3,h.bi,h.cz,re,ut,erz,o,m,j,p0,s,d,s0,g0];linarith only[J,n,t,y,v4,u3,h.bi,h.cz,u6,ut,ez,erz,o,m,j,s,d,u0];linarith only[J,n,t,y,u9,v1,v4,u3,h.bi,h.cz,ut,erz,o,m,j,p0,d,f0];rcases alignedPay with g0|g0;linarith only[J,n,t,y,u3,h.bi,h.cz,re,ut,erz,o,m,j,p0,s,d,f0,g0];linarith only[J,n,t,y,u9,v4,u3,h.bi,h.cz,u6,ut,erz,o,m,j,s,d,g0];rcases alignedPay with g0|g0;linarith only[J,n,t,y,u3,h.bi,h.cz,re,ut,erz,o,m,j,p0,s,d,f0,g0];linarith only[J,n,t,y,u9,v1,v4,u3,h.bi,h.cz,u6,ut,erz,o,m,j,d,g0];linarith only[J,n,t,y,h.bi,u6,re,ut,ue,ez,o,m,l,j,p0,s,d,o0]
     ·obtain ⟨ve,vr,vw,_⟩:=v8 s
      have mixZ:=ukU (by decide) o mix
      try simp only[ubq,auxSpec] at mixZ
      rcases mixZ with ⟨d0,d⟩|⟨d0,d,o0⟩;rcases h.zero67 with f0|f0|f0|⟨f0,s0⟩|f0|f0|f0;exact q1 Afw 1 j f0;exact q3 AfA 0 a0 f0;linarith only[J,n,t,y,u5,h.bi,h.cz,u8,o,m,p0,s,x,b1,ve,vr,d,f0];linarith only[J,n,t,y,u5,h.bi,h.cz,u8,o,m,p0,s,x,b1,ve,vr,d,s0];linarith only[J,n,t,y,u5,h.bi,h.cz,u8,o,m,p0,s,x,b1,ve,vr,d,f0];linarith only[J,n,t,y,u5,h.bi,h.cz,u8,o,m,p0,s,x,b1,ve,vr,d,f0];linarith only[J,n,t,y,u5,h.bi,h.cz,u8,o,m,p0,s,x,b1,ve,vr,d,f0];linarith only[J,n,t,y,u5,h.bi,u8,o,m,l,p0,s,x,b1,ve,vr,d,o0]
    ·rcases h.vCases with s|⟨s,x,n0,r0,e1,b1⟩
     ·have mixZ:=ukU (by decide) o mix
      try simp only[ubq,auxSpec] at mixZ
      rcases mixZ with ⟨d0,d⟩|⟨d0,d,o0⟩;rcases h.ufO j a0 with ⟨f0,alignedPay⟩|⟨⟨f0,s0⟩,alignedPay⟩|⟨f0,alignedPay⟩|⟨f0,alignedPay⟩|⟨f0,alignedPay⟩;rcases alignedPay with g0|g0;linarith only[J,n,t,y,u3,h.bi,h.cz,ut,erz,v7,o,m,j,p0,s,d,f0,g0];linarith only[J,n,t,y,u9,v1,u3,h.bi,h.cz,u6,ut,ez,erz,o,m,j,d,g0];rcases alignedPay with g0|⟨g0,u0⟩;linarith only[J,n,t,y,u3,h.bi,h.cz,re,ut,erz,o,m,j,p0,s,d,s0,g0];linarith only[J,n,t,y,v4,u3,h.bi,h.cz,u6,ut,ez,erz,o,m,j,s,d,u0];linarith only[J,n,t,y,u9,v1,v4,u3,h.bi,h.cz,ut,erz,o,m,j,p0,d,f0];rcases alignedPay with g0|g0;linarith only[J,n,t,y,u3,h.bi,h.cz,re,ut,erz,o,m,j,p0,s,d,f0,g0];linarith only[J,n,t,y,u9,v4,u3,h.bi,h.cz,u6,ut,erz,o,m,j,s,d,g0];rcases alignedPay with g0|g0;linarith only[J,n,t,y,u3,h.bi,h.cz,re,ut,erz,o,m,j,p0,s,d,f0,g0];linarith only[J,n,t,y,u9,v1,v4,u3,h.bi,h.cz,u6,ut,erz,o,m,j,d,g0];linarith only[J,n,t,y,h.bi,u6,re,ut,ue,ez,o,m,l,j,p0,s,d,o0]
     ·obtain ⟨ve,vr,vw,_⟩:=v8 s
      have mixZ:=ukU (by decide) o mix
      try simp only[ubq,auxSpec] at mixZ
      rcases mixZ with ⟨d0,d⟩|⟨d0,d,o0⟩;rcases h.zero67 with f0|f0|f0|⟨f0,s0⟩|f0|f0|f0;exact q1 Afw 1 j f0;exact q3 AfA 0 a0 f0;linarith only[J,n,t,y,u5,h.bi,h.cz,u8,o,m,p0,s,x,b1,ve,vr,d,f0];linarith only[J,n,t,y,u5,h.bi,h.cz,u8,o,m,p0,s,x,b1,ve,vr,d,s0];linarith only[J,n,t,y,u5,h.bi,h.cz,u8,o,m,p0,s,x,b1,ve,vr,d,f0];linarith only[J,n,t,y,u5,h.bi,h.cz,u8,o,m,p0,s,x,b1,ve,vr,d,f0];linarith only[J,n,t,y,u5,h.bi,h.cz,u8,o,m,p0,s,x,b1,ve,vr,d,f0];linarith only[J,n,t,y,u5,h.bi,u8,o,m,l,p0,s,x,b1,ve,vr,d,o0]
  ·rcases h.noGPay with l|⟨l,c0⟩|l
   ·exact q8 AfK 28 u9 v1 v4 h.b0 h.so az v7 o l
   ·rcases h.cash67 with j|⟨j,a0⟩
    ·exact q1 Afw 0 l j
    ·have mixZ:=uih (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,x⟩
     ·linarith only[J,n,t,y,u3,h.bi,h.cz,y1,re,ur,ezr,erz,az,v7,o,m,a0,x]
   ·rcases h.ucJ with ⟨j,a0⟩|⟨j,a0⟩|⟨j,a0,m0,p0⟩|⟨j,a0,m0,p0⟩|⟨j,a0,m0,p0⟩|⟨j,a0,m0,p0⟩|⟨j,a0,m0,p0⟩
    ·rcases h.cash67 with s|⟨s,x⟩
     ·exact q1 Afw 0 j s
     ·have mixZ:=uih (by decide) o mix
      try simp only[ubq,auxSpec] at mixZ
      rcases mixZ with ⟨d0,d⟩
      ·linarith only[J,n,t,y,v4,u3,h.bi,h.cz,re,ezr,erz,az,v7,o,m,l,x,d]
    ·rcases h.vCases with s|⟨s,x,n0,r0,e1,b1⟩
     ·have mixZ:=uih (by decide) o mix
      try simp only[ubq,auxSpec] at mixZ
      rcases mixZ with ⟨d0,d⟩
      ·linarith only[J,n,t,y,v5,h.bi,h.cz,u6,re,ut,ez,o,m,l,j,a0,s,d]
     ·obtain ⟨ve,vr,vw,_⟩:=v8 s
      have mixZ:=uih (by decide) o mix
      try simp only[ubq,auxSpec] at mixZ
      rcases mixZ with ⟨d0,d⟩
      ·linarith only[J,n,t,y,u5,h.bi,h.cz,u8,o,m,l,a0,s,x,b1,ve,vr,d]
    ·have mixZ:=uih (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,x⟩
     ·linarith only[J,n,t,y,u9,v1,u3,h.bi,h.cz,u6,ut,ez,erz,o,m,j,p0,x]
    ·have mixZ:=uih (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,x⟩
     ·linarith only[J,n,t,y,v5,u5,h.bi,h.cz,u6,u8,un,ez,ezr,erz,o,m,p0,x]
    ·have mixZ:=uih (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,x⟩
     ·linarith only[J,n,t,y,v1,v4,u3,h.bi,h.cz,ut,ez,erz,o,m,j,m0,p0,x]
    ·rcases h.vCases with s|⟨s,x,n0,r0,e1,b1⟩
     ·have mixZ:=uih (by decide) o mix
      try simp only[ubq,auxSpec] at mixZ
      rcases mixZ with ⟨d0,d⟩
      ·linarith only[J,n,t,y,h.bi,h.cz,u6,re,ut,ue,ez,o,m,l,j,p0,s,d]
     ·obtain ⟨ve,vr,vw,_⟩:=v8 s
      have mixZ:=uih (by decide) o mix
      try simp only[ubq,auxSpec] at mixZ
      rcases mixZ with ⟨d0,d⟩
      ·linarith only[J,n,t,y,u5,h.bi,h.cz,u8,o,m,l,p0,s,x,b1,ve,vr,d]
    ·rcases h.vCases with s|⟨s,x,n0,r0,e1,b1⟩
     ·have mixZ:=uih (by decide) o mix
      try simp only[ubq,auxSpec] at mixZ
      rcases mixZ with ⟨d0,d⟩
      ·linarith only[J,n,t,y,h.bi,h.cz,u6,re,ut,ue,ez,o,m,l,j,p0,s,d]
     ·obtain ⟨ve,vr,vw,_⟩:=v8 s
      have mixZ:=uih (by decide) o mix
      try simp only[ubq,auxSpec] at mixZ
      rcases mixZ with ⟨d0,d⟩
      ·linarith only[J,n,t,y,u5,h.bi,h.cz,u8,o,m,l,p0,s,x,b1,ve,vr,d]
  ·rcases h.noGPay with l|⟨l,c0⟩|l
   ·exact q8 AfK 29 u9 v1 v4 h.b0 h.so az v7 o l
   ·rcases h.cash67 with j|⟨j,a0⟩
    ·exact q1 Afw 0 l j
    ·have mixZ:=uiS (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,x⟩
     ·linarith only[J,n,t,y,u3,h.bi,h.cz,y1,re,ur,ezr,erz,az,v7,o,m,a0,x]
   ·rcases h.ucJ with ⟨j,a0⟩|⟨j,a0⟩|⟨j,a0,m0,p0⟩|⟨j,a0,m0,p0⟩|⟨j,a0,m0,p0⟩|⟨j,a0,m0,p0⟩|⟨j,a0,m0,p0⟩
    ·rcases h.cash67 with s|⟨s,x⟩
     ·exact q1 Afw 0 j s
     ·have mixZ:=uiS (by decide) o mix
      try simp only[ubq,auxSpec] at mixZ
      rcases mixZ with ⟨d0,d⟩
      ·linarith only[J,n,t,y,v4,u3,h.bi,h.cz,re,ezr,erz,az,v7,o,m,l,x,d]
    ·rcases h.vCases with s|⟨s,x,n0,r0,e1,b1⟩
     ·have mixZ:=uiS (by decide) o mix
      try simp only[ubq,auxSpec] at mixZ
      rcases mixZ with ⟨d0,d⟩
      ·linarith only[J,n,t,y,v5,h.bi,h.cz,u6,re,ut,ez,o,m,l,j,a0,s,d]
     ·obtain ⟨ve,vr,vw,_⟩:=v8 s
      have mixZ:=uiS (by decide) o mix
      try simp only[ubq,auxSpec] at mixZ
      rcases mixZ with ⟨d0,d⟩
      ·linarith only[J,n,t,y,u5,h.bi,h.cz,u8,o,m,l,a0,s,x,b1,ve,vr,d]
    ·have mixZ:=uiS (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,x⟩
     ·linarith only[J,n,t,y,u9,v1,u3,h.bi,h.cz,u6,ut,ez,erz,o,m,j,p0,x]
    ·have mixZ:=uiS (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,x⟩
     ·linarith only[J,n,t,y,v5,u5,h.bi,h.cz,u6,u8,un,ez,ezr,erz,o,m,p0,x]
    ·have mixZ:=uiS (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,x⟩
     ·linarith only[J,n,t,y,v1,v4,u3,h.bi,h.cz,ut,ez,erz,o,m,j,m0,p0,x]
    ·rcases h.vCases with s|⟨s,x,n0,r0,e1,b1⟩
     ·have mixZ:=uiS (by decide) o mix
      try simp only[ubq,auxSpec] at mixZ
      rcases mixZ with ⟨d0,d⟩
      ·linarith only[J,n,t,y,h.bi,h.cz,u6,re,ut,ue,ez,o,m,l,j,p0,s,d]
     ·obtain ⟨ve,vr,vw,_⟩:=v8 s
      have mixZ:=uiS (by decide) o mix
      try simp only[ubq,auxSpec] at mixZ
      rcases mixZ with ⟨d0,d⟩
      ·linarith only[J,n,t,y,u5,h.bi,h.cz,u8,o,m,l,p0,s,x,b1,ve,vr,d]
    ·rcases h.vCases with s|⟨s,x,n0,r0,e1,b1⟩
     ·have mixZ:=uiS (by decide) o mix
      try simp only[ubq,auxSpec] at mixZ
      rcases mixZ with ⟨d0,d⟩
      ·linarith only[J,n,t,y,h.bi,h.cz,u6,re,ut,ue,ez,o,m,l,j,p0,s,d]
     ·obtain ⟨ve,vr,vw,_⟩:=v8 s
      have mixZ:=uiS (by decide) o mix
      try simp only[ubq,auxSpec] at mixZ
      rcases mixZ with ⟨d0,d⟩
      ·linarith only[J,n,t,y,u5,h.bi,h.cz,u8,o,m,l,p0,s,x,b1,ve,vr,d]
  ·have mixZ:=ums (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨l,c0,j0⟩|⟨l,c0,j0⟩|⟨l,c0⟩
   ·rcases h.vCases with j|⟨j,a0,m0,p0,c1,d1⟩
    ·rcases h.fix with s|⟨s,x,n0⟩;obtain d0|d0:=h.byR74 63;linarith only[v1,ez,kwz,o,d0];rcases h.ucJ with ⟨f0,s0⟩|⟨f0,s0⟩|⟨f0,s0,v0,w0⟩|⟨f0,s0,v0,w0⟩|⟨f0,s0,v0,w0⟩|⟨f0,s0,v0,w0⟩|⟨f0,s0,v0,w0⟩;exact q1 Afw 1 s f0;obtain g0|g0:=ubS (ubj a) (by decide) 0;obtain k0|k0:=step53 r 128;linarith only[J,n,t,u5,h.bi,h.so,h.cz,v6,ut,m,l,c0,j0,j,s,d0,k0];linarith only[J,n,t,v5,u5,h.bi,h.cz,v6,ut,ay,m,l,c0,j0,j,s,s0,g0,k0];obtain k0|k0:=step53 w 0;linarith only[J,n,t,u5,h.q.hK,h.bi,h.cz,v6,ut,m,l,c0,j0,j,s,d0,k0];linarith only[J,n,t,v5,v1,h.b0,h.so,h.cz,v6,ut,ez,o,m,c0,j0,s,k0];linarith only[J,n,t,v5,h.b0,h.so,h.cz,y1,ut,ez,o,m,c0,j0,j,s,s0,v0];linarith only[J,n,t,v5,u5,h.b0,h.so,h.cz,ut,o,m,c0,j0,j,s,s0,v0,w0];linarith only[J,n,t,v5,h.b0,h.so,h.cz,y1,ut,ez,o,m,c0,j0,j,s,s0,v0];linarith only[J,n,t,v5,u5,h.b0,h.so,h.cz,ut,o,m,c0,j0,j,s,s0,v0,w0];linarith only[J,n,t,v5,h.b0,h.so,h.cz,ut,ez,o,m,c0,j0,j,s,s0,v0,w0];rcases h.uCases with d0|⟨d0,d,o0,q0,i1⟩;obtain f0|f0:=h.byR74 63;linarith only[v1,ez,kwz,o,f0];obtain g0|g0:=h.byT74 0;exact q2 Afy 2 s d0 g0;obtain k0|k0:=step53 w 0;linarith only[J,n,t,u5,h.bi,h.cz,v6,kwz,m,l,c0,j0,j,d0,f0,g0,k0];linarith only[J,n,t,v5,v1,h.b0,h.so,h.cz,v6,ez,o,m,c0,j0,d0,g0,k0];rcases h.cash67 with f0|⟨f0,s0⟩;exact q1 Afw 0 s f0;obtain g0|g0:=h.byR74 63;linarith only[v1,ez,kwz,o,g0];obtain k0|k0:=step53 T 10;linarith only[J,n,t,v5,u5,h.bi,h.cz,uk,o,m,c0,j0,j,d0,o0,s0,g0,k0];linarith only[J,n,t,v5,u5,h.bi,h.cz,v6,um,uk,m,l,c0,j0,j,g0,k0]
    ·obtain ⟨ve,vr,vw,_⟩:=v8 j
     rcases h.neg hz with s|⟨s,x⟩;linarith only[J,n,t,u5,h.bi,h.cz,v6,u8,o,m,c0,j0,j,p0,d1,ve,s];obtain d0|d0:=h.byR74 64;linarith only[o,j,ve,x,d0];linarith only[J,n,t,u9,u5,h.bi,h.cz,v6,u8,m,l,c0,j0,j,d1,s,d0]
   ·linarith only[J,n,t,y,u5,h.bi,v6,ut,uv,uk,ez,kz,kwz,o,m,c0,j0]
   ·linarith only[J,n,t,y,u5,h.bi,h.cz,v6,ut,uv,uk,ez,kz,kwz,m,l,c0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hi
  have x:=h.q.hL
  have y:=h.q.hX
  have d:=h.pay.pos
  have u1:=h.q.he.1
  have u6:=h.pay.pole.1
  have u7:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨o,m⟩|⟨o,m⟩|⟨o,m,a1⟩|⟨o,m,a1⟩|⟨o,m⟩
  ·rcases hf with l|l
   ·obtain ⟨j,a0⟩:=ust mix o
    linarith only[J,x,y,h.q.he.2,t,h.bi,h.cz,d,u7,ut,uv,av,uk,cm,hg,ie,m,l,a0]
   ·obtain ⟨j,a0⟩:=ust mix o
    linarith only[J,x,y,u1,t,h.q.ha,h.b0,h.so,h.cz,d,u6,av,cm,hg,ie,o,m,l,a0]
  ·rcases hf with l|l
   ·rcases h.far1 hg more o with j|j
    ·obtain ⟨s,n,n0⟩:=uip mix o (by decide)
     linarith only[J,x,u1,t,h.bi,h.so,h.cz,d,ut,uv,cm,hg,ie,o,m,l,j,n0]
    ·rcases h.bucket hg with s|⟨s,n⟩|⟨s,n⟩|⟨s,n⟩
     ·exact q1 Afw 4 j s
     ·obtain ⟨d0,i0,o0⟩:=uip mix o (by decide)
      linarith only[J,x,y,u1,t,h.bi,h.so,h.cz,d,ut,uv,ie,o,m,l,j,n,o0]
     ·obtain ⟨d0,i0,o0⟩:=uip mix o (by decide)
      linarith only[J,x,y,u1,t,h.bi,h.so,h.cz,d,ut,uv,ie,o,m,l,s,n,o0]
     ·obtain ⟨d0,i0,o0⟩:=uip mix o (by decide)
      linarith only[J,x,y,u1,t,h.bi,h.so,h.cz,d,ut,uv,ie,o,m,l,s,n,o0]
   ·rcases h.far1 hg more o with j|j
    ·obtain ⟨s,n,n0⟩:=uip mix o (by decide)
     linarith only[J,x,u1,t,h.b0,h.so,h.cz,d,u6,un,av,cm,hg,ie,o,m,l,j,n0]
    ·rcases h.bucket hg with s|⟨s,n⟩|⟨s,n⟩|⟨s,n⟩
     ·exact q1 Afw 4 j s
     ·obtain ⟨d0,i0,o0⟩:=uip mix o (by decide)
      linarith only[J,x,y,u1,t,h.b0,h.so,h.cz,d,u6,un,av,ie,o,m,l,j,n,o0]
     ·obtain ⟨d0,i0,o0⟩:=uip mix o (by decide)
      linarith only[J,x,y,u1,t,h.b0,h.so,h.cz,d,u6,un,av,ie,o,m,l,s,n,o0]
     ·obtain ⟨d0,i0,o0⟩:=uip mix o (by decide)
      linarith only[J,x,y,u1,t,h.b0,h.so,h.cz,d,u6,un,av,ie,o,m,l,s,n,o0]
  ·rcases id hp with l|⟨l,c0⟩|l;exact q3 AfA 7 o l;rcases usu mix o hp (by decide) with ⟨j,a0,m0⟩|⟨j,a0⟩;linarith only[J,y,t,h.bi,h.so,h.cz,d,um,ut,cm,hg,ie,gr,her,o,a1,c0,m0];exact q3 AfA 8 l j;rcases usu mix o hp (by decide) with ⟨j,a0,m0⟩|⟨j,a0⟩;exact q3 AfA 9 l j;linarith only[J,x,y,h.q.he.2,t,h.bi,h.cz,u7,ut,uv,av,cm,hg,ie,her,hw,a1,l,a0]
  ·obtain ⟨l,c0⟩:=uoU mix o (by decide) (by decide)
   linarith only[J,x,y,t,h.q.hv.2,h.bi,h.cz,u7,ut,uv,av,cm,hg,ie,her,hw,o,a1,c0]
  ·obtain ⟨l,c0⟩:=uoU mix o (by decide) (by decide)
   linarith only[J,x,y,t,h.q.hv.2,h.bi,h.cz,u7,ut,uv,av,cm,hg,ie,her,hw,o,m,c0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.pay.pos
  have n:=h.q.he.1
  have x:=h.q.hi
  have o:=h.q.hc
  have u3:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,ubL,ubM,ubq,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with l|l
    ·have j:=l
     obtain ⟨s,e0⟩:=mixCell
     linarith only[J,o,n,x,h.b0,h.so,h.cz,m,u3,un,av,hg,ie,hk,hL,hX,wax1,l,s,e0]
    ·rcases uca nuq with j|⟨j,a0⟩
     ·have s:=l
      obtain ⟨d0,i0⟩:=mixCell
      linarith only[J,o,n,x,h.bi,h.so,h.cz,m,ut,uv,hg,ie,hk,hL,hX,wax1,l,d0,i0]
     ·have s:=l
      obtain ⟨d0,i0⟩:=mixCell
      exact q2 Afy 9 hg a0 d0
   ·rcases nu with l|l
    ·have j:=l
     obtain ⟨s,e0,n0,r0⟩:=mixCell
     linarith only[J,o,n,x,h.b0,h.so,h.cz,m,u3,un,av,hg,ie,hk,wax1,wax2,wax3,l,s,r0]
    ·rcases uca nuq with j|⟨j,a0⟩
     ·have s:=l
      obtain ⟨d0,i0,o0,q0⟩:=mixCell
      linarith only[J,o,n,x,h.bi,h.so,h.cz,m,ut,uv,hg,ie,hk,wax1,wax2,wax3,l,d0,q0]
     ·have s:=l
      obtain ⟨d0,i0,o0,q0⟩:=mixCell
      exact q2 Afy 10 hg a0 d0
   ·rcases nu with l|l
    ·have j:=l
     obtain ⟨s,e0,n0,r0⟩:=mixCell
     linarith only[J,o,n,x,h.b0,h.so,h.cz,m,u3,un,av,hg,ie,hk,wax1,wax2,wax3,l,s,r0]
    ·rcases uca nuq with j|⟨j,a0⟩
     ·have s:=l
      obtain ⟨d0,i0,o0,q0⟩:=mixCell
      obtain f0|f0:=step53 w 170
      ·rcases h.vCases with d|⟨d,u0,j1,k1,t1,r1⟩
       ·rcases h.fix with k0|⟨k0,f1,y1⟩;linarith only[J,o,n,h.bi,h.cz,m,ut,ie,hk,g0x0,wax1,wax2,wax3,l,j,q0,f0,d,k0];rcases h.cash67 with t0|⟨t0,l1⟩;exact q1 Afw 0 k0 t0;obtain z0|z0:=step53 T 9;obtain x0|x0:=h.byT74 1;linarith only[J,o,n,x,h.bi,h.cz,um,av,hk,g0x0,wax1,wax2,wax3,l,j,q0,f0,d,l1,x0];linarith only[J,o,n,h.bi,h.cz,m,ie,hk,g0x0,wax1,wax2,wax3,l,j,q0,f0,d,z0,x0];linarith only[J,o,n,h.bi,h.cz,m,um,ie,hk,g0x0,wax1,wax2,wax3,l,j,q0,f0,d,z0]
       ·have vr:=hv d
        obtain k0|k0:=h.byR74 127;linarith only[h.q.he.2,h.q.hv.2,l,j,d,k0];linarith only[J,o,x,h.bi,h.cz,m,u3,ie,hk,g0x0,wax1,wax2,wax3,q0,f0,d,r1,k0]
      ·obtain d|d:=step53 k 85;obtain k0|k0:=step53 e 0;linarith only[h.q.hv.1,h.b0,h.so,ie,f0,d,k0];linarith only[J,o,h.q.hv.2,h.b0,h.so,h.cz,m,ut,uv,hk,g0x0,wax1,wax2,wax3,l,j,q0,f0,k0];linarith only[J,o,x,h.bi,h.so,h.cz,m,ut,uv,ie,hk,g0x0,wax1,wax2,wax3,q0,f0,d]
     ·have s:=l
      obtain ⟨d0,i0,o0,q0⟩:=mixCell
      exact q2 Afy 11 hg a0 d0
   ·rcases nu with l|l
    ·have j:=l
     obtain ⟨s,e0,n0⟩:=mixCell
     linarith only[J,o,n,x,h.q.hr,h.b0,h.so,h.cz,m,u3,un,av,hg,hk,rv,lmu,xmu,wax2,l,n0]
    ·have j:=l
     obtain ⟨s,e0,n0⟩:=mixCell
     linarith only[J,o,n,x,h.bi,h.so,h.cz,m,ut,ur,ie,hk,rv,g0x0,wax0,wax1,wax2,n0]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain l|l:=nu2;rcases nu with j|j;linarith only[J,n,x,h.q.ha,h.b0,h.so,h.cz,m,u3,av,cm,ie,hs,hX,lmu2,xmu2,g0x0,y2,y,l,j];linarith only[J,n,x,h.b0,h.so,h.cz,m,u3,un,av,cm,ie,hk,lmu2,xmu2,lmu,g0x0,y2,y,l,j];rcases uca nuq2 with j|⟨j,a0⟩;rcases nu with s|s;linarith only[J,n,x,h.b0,h.so,h.cz,m,u3,un,av,cm,ie,hs,lmu,xmu,g0x0,y2,y,l,j,s];linarith only[J,n,x,h.bi,h.so,h.cz,m,ut,uv,cm,ie,hk,lmu2,xmu2,g0x0,y2,y,l,j,s];rcases nu with s|s;linarith only[J,n,x,h.b0,h.so,h.cz,m,u3,un,av,cm,ie,hs,rv,lmu,xmu,g0x0,y2,y,a0,s];linarith only[J,n,x,h.bi,h.so,h.cz,m,ut,ur,cm,ie,hk,rv,xmu2,g0x0,y2,y,j,a0,s]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=high.eq
  have o:=h.q.hc
  have d:=h.q.hX
  have u0:=h.q.hi
  have u1:=h.q.hL
  have u2:=h.q.he.1
  have u4:=h.q.hv.1
  have u6:=high.w2
  have u7:=h.pay.pos
  have u8:=h.pay.pole.1
  have u9:=h.q.ha
  have v0:=h.q.he.2
  have v2:=h.q.hv.2
  have v3:=h.pay.floor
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
   ·exact q8 AfK 10 u4 v2 u9 h.b0 h.so hg hw n wax0
   ·exact q8 AfK 11 u4 v2 u9 h.b0 h.so hg hw n wax0
   ·obtain ⟨l,m,x⟩:=mixCell
    linarith only[J,o,d,u4,h.b0,h.so,h.cz,u7,u8,un,av,hg,ie,hw,n,wax0,wax1,wax2,x]
   ·obtain ⟨l,m⟩:=mixCell
    linarith only[J,o,u1,d,u2,u0,h.b0,h.so,h.cz,u7,u8,un,av,hg,ie,n,wax0,wax1,m]
   ·obtain ⟨l,m,x,l0⟩:=mixCell
    linarith only[J,o,u2,u0,h.b0,h.so,h.cz,u7,u8,un,av,hg,ie,n,wax0,wax1,wax2,wax3,l0]
   ·obtain ⟨l,m,x⟩:=mixCell
    obtain j|j:=step53 r 358;obtain s|s:=h.byR74 178;exact q9 AfO 1 v0 u4 v2 u9 h.b0 h.so hg n wax0 s;exact q9 AfO 2 u4 u9 h.b0 h.so hg ie n wax0 j s;rcases h.vCases with s|⟨s,e0,n0,r0,e1,b1⟩;rcases h.uCases with d0|⟨d0,i0,o0,q0,i1⟩;obtain f0|f0:=h.byR74 179;linarith only[J,o,u1,u0,h.b0,h.cz,u7,u8,la,n,g0x0,wax0,wax1,wax2,x,j,s,d0,f0];linarith only[J,o,u1,u2,u0,h.bi,h.so,h.cz,u7,u8,g0x0,wax0,wax1,wax2,x,s,d0,f0];obtain f0|f0:=step53 k 333;linarith only[J,o,u1,u4,h.b0,h.so,h.cz,u7,um,hg,ie,n,wax0,wax1,wax2,x,i0,o0,f0];linarith only[J,o,u1,u2,u0,h.bi,h.cz,u7,um,hg,n,wax0,wax1,wax2,x,s,i0,o0,f0];obtain d0|d0:=h.byR74 179;exact q6 AfG 12 v0 hg n wax0 e0 r0 d0;linarith only[J,o,u1,u0,h.bi,h.cz,u8,v3,ie,n,g0x0,wax0,wax1,wax2,x,s,e0,b1,d0]
   ·rcases h.ubv high with ⟨l,m⟩|⟨l,m,x,l0⟩|⟨l,m,x,l0⟩|⟨l,m,x,l0,y0⟩|⟨l,m,x,l0,y0⟩
    ·rcases h.cash67 with j|⟨j,t⟩
     ·exact q1 Afw 0 l j
     ·obtain ⟨s,e0,n0,_⟩:=mixCell
      linarith only[J,o,d,u2,u0,h.bi,h.cz,v3,av,ie,lm,n,u6,g0x0,wax0,wax1,wax2,t,n0]
    ·obtain ⟨j,t,m0,_⟩:=mixCell
     obtain s|s:=h.byR74 170;obtain d0|d0:=step53 p 1653;exact q9 AfO 5 v0 u4 v2 n g0x0 wax0 m l0 s d0;linarith only[J,o,d,u4,u9,h.bi,h.cz,ut,hg,n,u6,wax0,wax1,wax2,l,x,m0,s,d0];rcases h.vCases with d0|⟨d0,i0,o0,q0,i1,h1⟩;obtain f0|f0:=step53 p 1679;linarith only[J,o,d,h.bi,h.cz,ut,ie,n,g0x0,wax0,wax1,wax2,l,m,l0,m0,s,d0,f0];linarith only[J,o,d,u2,u0,h.bi,h.cz,ut,n,g0x0,wax0,wax1,wax2,l,m,m0,s,d0,f0];linarith only[J,o,d,u0,h.bi,h.cz,u8,ie,n,g0x0,wax0,wax1,wax2,l0,m0,s,d0,i0,h1]
    ·rcases h.vCases with j|⟨j,t,m0,p0,c1,d1⟩
     ·obtain ⟨s,e0,n0,_⟩:=mixCell
      linarith only[J,o,d,u0,u9,h.bi,h.cz,ut,lm,n,g0x0,wax0,wax1,wax2,l,m,l0,j,n0]
     ·exact q6 AfG 0 v0 u0 u6 x j t
    ·obtain ⟨j,t,m0,_⟩:=mixCell
     linarith only[J,o,d,u2,u4,h.bi,h.cz,ut,ie,lm,n,g0x0,wax0,wax1,wax2,l,m,l0,m0]
    ·obtain ⟨j,t,m0,_⟩:=mixCell
     linarith only[J,o,d,u2,u4,h.bi,h.cz,ut,ie,lm,n,g0x0,wax0,wax1,wax2,l,m,l0,m0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨l,m⟩|⟨l,m,x,l0⟩|⟨l,m,x,l0⟩|⟨l,m,x,l0,y0⟩|⟨l,m,x,l0,y0⟩
     ·rcases h.cash67 with j|⟨j,t⟩
      ·exact q1 Afw 0 l j
      ·obtain ⟨s,e0⟩:=mixCell
       linarith only[J,o,u1,d,u2,u0,h.bi,h.cz,v3,av,ie,lm,n,u6,g0x0,wax0,y7,t,e0]
     ·obtain ⟨j,t⟩:=mixCell
      linarith only[J,o,u1,d,u2,u4,h.bi,h.cz,ut,ie,n,u6,g0x0,wax0,y7,l,m,l0,t]
     ·rcases h.vCases with j|⟨j,t,m0,p0,c1,d1⟩
      ·obtain ⟨s,e0⟩:=mixCell
       linarith only[J,o,u1,d,u0,u9,h.bi,h.cz,ut,lm,n,g0x0,wax0,y7,l,m,l0,j,e0]
      ·exact q6 AfG 0 v0 u0 u6 x j t
     ·obtain ⟨j,t⟩:=mixCell
      linarith only[J,o,u1,d,u2,u4,h.bi,h.cz,ut,ie,lm,n,g0x0,wax0,y7,l,m,l0,t]
     ·obtain ⟨j,t⟩:=mixCell
      linarith only[J,o,u1,d,u2,u4,h.bi,h.cz,ut,ie,lm,n,g0x0,wax0,y7,l,m,l0,t]
    ·rcases h.ubv high with ⟨l,m⟩|⟨l,m,x,l0⟩|⟨l,m,x,l0⟩|⟨l,m,x,l0,y0⟩|⟨l,m,x,l0,y0⟩
     ·rcases h.cash67 with j|⟨j,t⟩
      ·exact q1 Afw 0 l j
      ·obtain ⟨s,e0⟩:=mixCell
       linarith only[J,o,u1,d,u2,u0,h.bi,h.cz,v3,av,ie,lm,n,u6,g0x0,wax1,ge8,t,e0]
     ·obtain ⟨j,t⟩:=mixCell
      linarith only[J,o,u1,d,u2,u4,h.bi,h.cz,ut,ie,n,u6,g0x0,wax1,ge8,l,m,l0,t]
     ·rcases h.vCases with j|⟨j,t,m0,p0,c1,d1⟩
      ·obtain ⟨s,e0⟩:=mixCell
       linarith only[J,o,u1,d,u0,u9,h.bi,h.cz,ut,lm,n,g0x0,wax1,ge8,l,m,l0,j,e0]
      ·exact q6 AfG 0 v0 u0 u6 x j t
     ·obtain ⟨j,t⟩:=mixCell
      linarith only[J,o,u1,d,u2,u4,h.bi,h.cz,ut,ie,lm,n,g0x0,wax1,ge8,l,m,l0,t]
     ·obtain ⟨j,t⟩:=mixCell
      linarith only[J,o,u1,d,u2,u4,h.bi,h.cz,ut,ie,lm,n,g0x0,wax1,ge8,l,m,l0,t]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[J,u1,d,u2,u0,h.b0,h.so,h.cz,u7,u8,un,av,lm,n,u6,g0x0,g0x1,y,y2]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[J,u1,d,u2,u0,h.b0,h.so,h.cz,u7,u8,un,av,lm,n,u6,g0x0,g0x1,y,y2]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[J,u1,d,u2,u0,h.b0,h.so,h.cz,u7,u8,un,av,lm,n,u6,g0x0,g0x1,y,y2]
theorem uChQ:MixRules62 .aux 512 ⟨34952697272,13779730243,-39999997000,10306600117,12536744275,-22843343992,-1687653692,0,5599945365,120,155490301,2781210362,-11570208831,2905037592,715289234,60291698,140637788⟩ 484172930:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.q.hL
  have y:=h.q.hX
  have u2:=h.pay.pole.1
  have u5:=h.q.hr
  have u6:=h.limit
  have u7:=h.q.hv.1
  have u8:=h.q.hi
  have u9:=h.q.hv.2
  have v1:=h.q.he.2
  have v2:=h.q.he.1
  have v4:=h.pay.pos
  have v7:=hz.hv
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨o,m,a1,n1⟩|⟨o,m⟩|⟨o,m⟩|⟨o,m⟩|⟨o,m⟩
  ·have mixZ:=uo5 (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨l,d,j0,l0⟩|⟨l,d,j0,l0,y0⟩;linarith only[J,n,u8,h.bi,h.cz,v4,u2,h.oddLimit,re,un,yn,ezr,erz,o,m,a1,n1,l0];linarith only[J,n,u8,h.bi,v4,u2,h.oddLimit,re,un,yn,ezr,erz,o,m,a1,n1,l0,y0]
  ·rcases h.ucJ with ⟨l,d⟩|⟨l,d⟩|⟨l,d,j0,l0⟩|⟨l,d,j0,l0⟩|⟨l,d,j0,l0⟩|⟨l,d,j0,l0⟩|⟨l,d,j0,l0⟩
   ·rcases h.cash67 with j|⟨j,x⟩
    ·exact q1 Afw 0 l j
    ·have mixZ:=ukU (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,e0⟩|⟨s,e0,n0⟩;linarith only[J,n,t,y,v2,u7,u9,u5,h.bi,h.cz,ezr,erz,az,o,m,l,x,e0];linarith only[J,n,t,y,v2,u7,u9,u5,h.bi,ezr,erz,az,o,m,l,x,e0,n0]
   ·rcases h.vCases with j|⟨j,x,m0,p0,c1,d1⟩
    ·have mixZ:=ukU (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,e0⟩|⟨s,e0,n0⟩;linarith only[J,n,t,y,v1,h.bi,h.cz,u6,re,ut,rb,ez,o,m,l,d,j,e0];linarith only[J,n,t,y,v1,h.bi,u6,re,ut,rb,ez,o,m,l,d,j,e0,n0]
    ·obtain ⟨ve,vr,vw,_⟩:=v7 j
     have mixZ:=ukU (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,e0⟩|⟨s,e0,n0⟩;linarith only[J,n,t,y,u8,h.bi,h.cz,u2,rb,o,m,d,j,x,d1,ve,vr,e0];linarith only[J,n,t,y,u8,h.bi,u2,rb,o,m,d,j,x,d1,ve,vr,e0,n0]
   ·have mixZ:=ukU (by decide) o mix
    try simp only[ubq,auxSpec] at mixZ
    rcases mixZ with ⟨j,x⟩|⟨j,x,m0⟩;rcases h.ucM with s|s|s|s|⟨s,e0⟩|s|s|s;exact q1 Afw 1 l s;exact q3 AfA 0 d s;linarith only[J,n,t,y,u7,u5,h.bi,h.cz,u2,un,ezr,erz,o,m,j0,l0,x,s];linarith only[J,n,t,y,v2,u5,h.bi,h.cz,u6,ut,ez,ezr,erz,o,m,l,x,s];linarith only[J,n,t,y,v2,u5,h.bi,h.cz,u6,u2,un,ez,ezr,erz,o,m,x,s];linarith only[J,n,t,y,v2,u5,h.bi,h.cz,u2,ut,ez,ezr,erz,o,m,j0,x,s];linarith only[J,n,t,y,v2,u5,h.bi,h.cz,u6,u2,ut,ez,ezr,erz,o,m,x,s];linarith only[J,n,t,y,v2,u5,h.bi,h.cz,u6,u2,ut,ez,ezr,erz,o,m,x,s];linarith only[J,n,t,y,v2,u5,h.bi,u6,ut,ez,ezr,erz,o,m,l,l0,x,m0]
   ·have mixZ:=ukU (by decide) o mix
    try simp only[ubq,auxSpec] at mixZ
    rcases mixZ with ⟨j,x⟩|⟨j,x,m0⟩;rcases h.ucM with s|s|s|s|⟨s,e0⟩|s|s|s;exact q1 Afw 1 l s;exact q3 AfA 0 d s;linarith only[J,n,t,y,u8,u7,u5,h.bi,h.cz,u2,un,ezr,erz,o,m,l0,x,s];linarith only[J,n,t,y,v2,u5,h.bi,h.cz,u6,ut,ez,ezr,erz,o,m,l,x,s];linarith only[J,n,t,y,u7,u9,u5,h.bi,h.cz,u6,u2,un,ezr,erz,o,m,x,s];linarith only[J,n,t,y,u7,u9,u5,h.bi,h.cz,u2,un,ezr,erz,o,m,l0,x,s];linarith only[J,n,t,y,u7,u9,u5,h.bi,h.cz,u6,u2,un,ezr,erz,o,m,x,s];linarith only[J,n,t,y,u7,u9,u5,h.bi,h.cz,u6,u2,un,ezr,erz,o,m,x,s];linarith only[J,n,t,y,u7,u9,h.bi,u6,u2,un,ez,ezr,erz,o,m,l0,x,m0]
   ·have mixZ:=ukU (by decide) o mix
    try simp only[ubq,auxSpec] at mixZ
    rcases mixZ with ⟨j,x⟩|⟨j,x,m0⟩;linarith only[J,n,t,y,u7,u9,u5,h.bi,h.cz,u2,un,ezr,erz,o,m,j0,l0,x];linarith only[J,n,t,y,u7,u9,u5,h.bi,u2,un,ezr,erz,o,m,j0,l0,x,m0]
   ·rcases h.vCases with j|⟨j,x,m0,p0,c1,d1⟩
    ·have mixZ:=ukU (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,e0⟩|⟨s,e0,n0⟩;rcases h.ufO l d with ⟨d0,alignedPay⟩|⟨⟨d0,i0⟩,alignedPay⟩|⟨d0,alignedPay⟩|⟨d0,alignedPay⟩|⟨d0,alignedPay⟩;rcases alignedPay with f0|f0;linarith only[J,n,t,y,u5,h.bi,h.cz,re,ut,erz,o,m,l,l0,j,e0,d0,f0];linarith only[J,n,t,y,v2,u5,h.bi,h.cz,u6,ut,ez,erz,o,m,l,j,e0,f0];rcases alignedPay with f0|⟨f0,s0⟩;linarith only[J,n,t,y,u5,h.bi,h.cz,re,ut,erz,o,m,l,j,e0,d0,i0,f0];linarith only[J,n,t,y,u9,u5,h.bi,h.cz,u6,re,ut,erz,o,m,l,j,e0,f0];linarith only[J,n,t,y,u9,u5,h.bi,h.cz,re,ut,erz,o,m,l,l0,j,e0,d0];rcases alignedPay with f0|f0;linarith only[J,n,t,y,u5,h.bi,h.cz,re,ut,erz,o,m,l,l0,j,e0,d0,f0];linarith only[J,n,t,y,u5,h.bi,h.cz,u6,re,ut,ez,erz,o,m,l,j,e0,f0];rcases alignedPay with f0|f0;linarith only[J,n,t,y,u5,h.bi,h.cz,re,ut,erz,o,m,l,l0,j,e0,d0,f0];linarith only[J,n,t,y,u5,h.bi,h.cz,u6,re,ut,ez,erz,o,m,l,j,e0,f0];linarith only[J,n,t,y,v1,h.bi,u6,re,ut,ez,erz,o,m,l,l0,j,e0,n0]
    ·obtain ⟨ve,vr,vw,_⟩:=v7 j
     have mixZ:=ukU (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,e0⟩|⟨s,e0,n0⟩;linarith only[J,n,t,y,u8,h.bi,h.cz,u2,o,m,l0,j,x,d1,ve,vr,vw,e0];linarith only[J,n,t,y,u8,h.bi,u2,o,m,l0,j,x,d1,ve,vr,vw,e0,n0]
   ·have mixZ:=ukU (by decide) o mix
    try simp only[ubq,auxSpec] at mixZ
    rcases mixZ with ⟨j,x⟩|⟨j,x,m0⟩;rcases h.ufO l d with ⟨s,alignedPay⟩|⟨⟨s,e0⟩,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩;rcases alignedPay with d0|d0;linarith only[J,n,t,y,u7,u5,h.bi,h.cz,u2,un,ezr,erz,o,m,l0,x,s,d0];linarith only[J,n,t,y,v2,u5,h.bi,h.cz,u6,ut,ez,ezr,erz,o,m,l,x,d0];rcases alignedPay with d0|⟨d0,i0⟩;linarith only[J,n,t,y,u7,u5,h.bi,h.cz,u2,un,ezr,erz,o,m,l0,x,e0,d0];linarith only[J,n,t,y,u7,u9,u5,h.bi,h.cz,u6,u2,un,ezr,erz,o,m,x,d0];linarith only[J,n,t,y,v2,u7,u9,h.bi,h.cz,u2,un,ezr,erz,o,m,l0,x,s];rcases alignedPay with d0|d0;linarith only[J,n,t,y,u7,u5,h.bi,h.cz,u2,un,ezr,erz,o,m,l0,x,s,d0];linarith only[J,n,t,y,v2,u7,u9,h.bi,h.cz,u6,u2,un,ezr,erz,o,m,x,d0];rcases alignedPay with d0|d0;linarith only[J,n,t,y,u5,h.bi,h.cz,u2,re,un,ezr,erz,o,m,l0,x,s,d0];linarith only[J,n,t,y,u7,u9,u5,h.bi,h.cz,u6,u2,un,ezr,erz,o,m,x,d0];linarith only[J,n,t,y,v1,u7,h.bi,u6,u2,un,ez,ezr,erz,o,m,l0,x,m0]
  ·rcases h.ucJ with ⟨l,d⟩|⟨l,d⟩|⟨l,d,j0,l0⟩|⟨l,d,j0,l0⟩|⟨l,d,j0,l0⟩|⟨l,d,j0,l0⟩|⟨l,d,j0,l0⟩
   ·rcases h.cash67 with j|⟨j,x⟩
    ·exact q1 Afw 0 l j
    ·have mixZ:=uih (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,e0⟩
     ·linarith only[J,n,t,y,v2,u7,u9,u5,h.bi,h.cz,ezr,erz,az,o,m,l,x,e0]
   ·rcases h.vCases with j|⟨j,x,m0,p0,c1,d1⟩
    ·have mixZ:=uih (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,e0⟩
     ·linarith only[J,n,t,y,v1,h.bi,h.cz,u6,re,ut,rb,ez,o,m,l,d,j,e0]
    ·obtain ⟨ve,vr,vw,_⟩:=v7 j
     have mixZ:=uih (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,e0⟩
     ·linarith only[J,n,t,y,u8,h.bi,h.cz,u2,rb,o,m,d,j,x,d1,ve,vr,e0]
   ·have mixZ:=uih (by decide) o mix
    try simp only[ubq,auxSpec] at mixZ
    rcases mixZ with ⟨j,x⟩
    ·linarith only[J,n,t,y,v2,u5,h.bi,h.cz,u6,ut,ez,ezr,erz,o,m,l,l0,x]
   ·have mixZ:=uih (by decide) o mix
    try simp only[ubq,auxSpec] at mixZ
    rcases mixZ with ⟨j,x⟩
    ·linarith only[J,n,t,y,u7,u9,h.bi,h.cz,u6,u2,un,ez,ezr,erz,o,m,l0,x]
   ·have mixZ:=uih (by decide) o mix
    try simp only[ubq,auxSpec] at mixZ
    rcases mixZ with ⟨j,x⟩
    ·linarith only[J,n,t,y,u7,u9,u5,h.bi,h.cz,u2,un,ezr,erz,o,m,j0,l0,x]
   ·rcases h.vCases with j|⟨j,x,m0,p0,c1,d1⟩
    ·have mixZ:=uih (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,e0⟩
     ·linarith only[J,n,t,y,v1,h.bi,h.cz,u6,re,ut,ez,erz,o,m,l,l0,j,e0]
    ·obtain ⟨ve,vr,vw,_⟩:=v7 j
     have mixZ:=uih (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,e0⟩
     ·linarith only[J,n,t,y,u8,h.bi,h.cz,u2,o,m,l0,j,x,d1,ve,vr,vw,e0]
   ·have mixZ:=uih (by decide) o mix
    try simp only[ubq,auxSpec] at mixZ
    rcases mixZ with ⟨j,x⟩
    ·linarith only[J,n,t,y,v1,u7,h.bi,h.cz,u6,u2,un,ez,ezr,erz,o,m,l0,x]
  ·rcases h.ucJ with ⟨l,d⟩|⟨l,d⟩|⟨l,d,j0,l0⟩|⟨l,d,j0,l0⟩|⟨l,d,j0,l0⟩|⟨l,d,j0,l0⟩|⟨l,d,j0,l0⟩
   ·rcases h.cash67 with j|⟨j,x⟩
    ·exact q1 Afw 0 l j
    ·have mixZ:=uiS (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,e0⟩
     ·linarith only[J,n,t,y,v2,u7,u9,u5,h.bi,h.cz,ezr,erz,az,o,m,l,x,e0]
   ·rcases h.vCases with j|⟨j,x,m0,p0,c1,d1⟩
    ·have mixZ:=uiS (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,e0⟩
     ·linarith only[J,n,t,y,v1,h.bi,h.cz,u6,re,ut,rb,ez,o,m,l,d,j,e0]
    ·obtain ⟨ve,vr,vw,_⟩:=v7 j
     have mixZ:=uiS (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,e0⟩
     ·linarith only[J,n,t,y,u8,h.bi,h.cz,u2,rb,o,m,d,j,x,d1,ve,vr,e0]
   ·have mixZ:=uiS (by decide) o mix
    try simp only[ubq,auxSpec] at mixZ
    rcases mixZ with ⟨j,x⟩
    ·linarith only[J,n,t,y,v2,u5,h.bi,h.cz,u6,ut,ez,ezr,erz,o,m,l,l0,x]
   ·have mixZ:=uiS (by decide) o mix
    try simp only[ubq,auxSpec] at mixZ
    rcases mixZ with ⟨j,x⟩
    ·linarith only[J,n,t,y,u7,u9,h.bi,h.cz,u6,u2,un,ez,ezr,erz,o,m,l0,x]
   ·have mixZ:=uiS (by decide) o mix
    try simp only[ubq,auxSpec] at mixZ
    rcases mixZ with ⟨j,x⟩
    ·linarith only[J,n,t,y,u7,u9,u5,h.bi,h.cz,u2,un,ezr,erz,o,m,j0,l0,x]
   ·rcases h.vCases with j|⟨j,x,m0,p0,c1,d1⟩
    ·have mixZ:=uiS (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,e0⟩
     ·linarith only[J,n,t,y,v1,h.bi,h.cz,u6,re,ut,ez,erz,o,m,l,l0,j,e0]
    ·obtain ⟨ve,vr,vw,_⟩:=v7 j
     have mixZ:=uiS (by decide) o mix
     try simp only[ubq,auxSpec] at mixZ
     rcases mixZ with ⟨s,e0⟩
     ·linarith only[J,n,t,y,u8,h.bi,h.cz,u2,o,m,l0,j,x,d1,ve,vr,vw,e0]
   ·have mixZ:=uiS (by decide) o mix
    try simp only[ubq,auxSpec] at mixZ
    rcases mixZ with ⟨j,x⟩
    ·linarith only[J,n,t,y,v1,u7,h.bi,h.cz,u6,u2,un,ez,ezr,erz,o,m,l0,x]
  ·have mixZ:=ums (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨l,d,j0⟩|⟨l,d,j0⟩|⟨l,d⟩
   ·rcases h.vCases with j|⟨j,x,m0,p0,c1,d1⟩
    ·obtain s|s:=h.byR74 63;linarith only[u7,ez,kwz,o,s];rcases h.uCases with d0|⟨d0,i0,o0,q0,i1⟩;rcases h.ucJ with ⟨f0,s0⟩|⟨f0,s0⟩|⟨f0,s0,v0,w0⟩|⟨f0,s0,v0,w0⟩|⟨f0,s0,v0,w0⟩|⟨f0,s0,v0,w0⟩|⟨f0,s0,v0,w0⟩;obtain g0|g0:=h.byT74 0;exact q2 Afy 0 d0 f0 g0;linarith only[J,n,t,v1,u8,h.bi,h.so,h.cz,v4,m,l,d,j0,j,s,d0,g0];obtain g0|g0:=ubS (ubj a) (by decide) 0;obtain k0|k0:=step53 r 128;linarith only[J,n,t,u8,h.q.hK,h.bi,h.cz,v4,u2,o,m,d,j0,j,s,d0,k0];linarith only[J,n,t,v1,u8,h.bi,h.cz,v4,u2,ay,m,l,d,j0,j,d0,s0,g0,k0];obtain k0|k0:=step53 w 0;linarith only[J,n,t,u8,h.q.hK,h.bi,h.cz,v4,u2,m,l,d,j0,j,s,d0,k0];obtain t0|t0:=step53 k 0;linarith only[J,n,t,u7,h.bi,h.so,h.cz,v4,u2,ez,o,m,d,j0,d0,k0,t0];linarith only[J,n,t,v1,u8,h.bi,h.cz,v4,u2,o,m,d,j0,j,d0,k0,t0];linarith only[J,n,t,v1,h.bi,h.so,h.cz,u2,h.pay.floor,ez,o,m,d,j0,j,d0,s0,v0];linarith only[J,n,t,v1,u8,h.bi,h.so,h.cz,u2,o,m,d,j0,j,d0,s0,v0,w0];linarith only[J,n,t,v1,h.bi,h.so,h.cz,u2,h.pay.floor,ez,o,m,d,j0,j,d0,s0,v0];linarith only[J,n,t,v1,u8,h.bi,h.so,h.cz,u2,o,m,d,j0,j,d0,s0,v0,w0];linarith only[J,n,t,v1,u8,h.bi,h.so,h.cz,u2,o,m,d,j0,j,d0,s0,v0,w0];rcases h.fix with f0|⟨f0,s0,v0⟩;exact q1 Afw 0 i0 f0;rcases h.cash67 with g0|⟨g0,u0⟩;exact q1 Afw 0 i0 g0;linarith only[J,n,t,v1,h.bi,h.cz,uk,ez,o,m,d,j0,j,s,d0,o0,v0,u0]
    ·obtain ⟨ve,vr,vw,_⟩:=v7 j
     rcases h.neg hz with s|⟨s,e0⟩;linarith only[J,n,t,u8,h.bi,h.cz,v4,u2,o,m,d,j0,j,p0,d1,ve,s];obtain d0|d0:=h.byR74 64;linarith only[o,j,ve,e0,d0];linarith only[J,n,t,v2,u8,h.bi,h.cz,v4,u2,m,l,d,j0,j,d1,s,d0]
   ·linarith only[J,n,t,y,u8,h.bi,v4,ut,uv,uk,ez,kz,kwz,o,m,d,j0]
   ·linarith only[J,n,t,y,u8,h.bi,h.cz,v4,ut,uv,uk,ez,kz,kwz,m,l,d]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.2
  have t:=h.q.hL
  have x:=h.q.hi
  have y:=h.q.hv.2
  have d:=h.pay.pos
  have u2:=h.q.hX
  have u4:=h.pay.pole.1
  have u9:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨o,m⟩|⟨o,m⟩|⟨o,m,a1⟩|⟨o,m,a1⟩|⟨o,m⟩
  ·rcases hf with l|l
   ·obtain ⟨j,a0⟩:=ust mix o
    linarith only[J,t,u2,n,x,y,h.bi,h.so,h.cz,d,u4,un,uk,cm,hg,m,l,a0]
   ·obtain ⟨j,a0⟩:=ust mix o
    linarith only[J,t,u2,n,x,y,h.bi,h.so,h.cz,d,u4,un,av,cm,hg,o,m,l,a0]
  ·rcases hf with l|l
   ·rcases h.far1 hg more o with j|j
    ·obtain ⟨s,e0,n0⟩:=uip mix o (by decide)
     linarith only[J,t,n,x,y,h.bi,h.so,h.cz,d,ut,uv,cm,hg,o,m,l,j,n0]
    ·rcases h.bucket hg with s|⟨s,e0⟩|⟨s,e0⟩|⟨s,e0⟩
     ·exact q1 Afw 4 j s
     ·obtain ⟨d0,i0,o0⟩:=uip mix o (by decide)
      linarith only[J,t,u2,n,x,y,h.bi,h.so,h.cz,d,ut,uv,o,m,l,j,e0,o0]
     ·obtain ⟨d0,i0,o0⟩:=uip mix o (by decide)
      linarith only[J,t,u2,n,x,y,h.bi,h.so,h.cz,d,ut,uv,o,m,l,s,e0,o0]
     ·obtain ⟨d0,i0,o0⟩:=uip mix o (by decide)
      linarith only[J,t,u2,n,x,y,h.bi,h.so,h.cz,d,ut,uv,o,m,l,s,e0,o0]
   ·rcases h.far1 hg more o with j|j
    ·obtain ⟨s,e0,n0⟩:=uip mix o (by decide)
     obtain d0|d0:=step53 r 564;rcases h.vCases with f0|⟨f0,s0,v0,w0,o1,s1⟩;obtain g0|g0:=step53 k 229;linarith only[h.q.hv.1,y,h.q.ha,h.b0,h.so,hg,o,l,g0];obtain k0|k0:=step53 b 0;obtain t0|t0:=step53 k 230;obtain z0|z0:=step53 i 0;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,o,l,t0,z0];linarith only[J,t,n,h.q.ha,h.cz,d,ut,av,cm,hg,o,m,l,j,n0,f0,g0,k0,z0];linarith only[J,t,n,x,h.q.ha,h.cz,d,ut,av,cm,hg,o,m,l,j,n0,f0,k0,t0];linarith only[J,t,n,h.q.ha,h.bi,h.cz,d,ut,av,cm,hg,o,m,l,j,n0,f0,g0,k0];linarith only[hg,o,l,d0,s0,w0];rcases h.bucket hg with f0|⟨f0,s0⟩|⟨f0,s0⟩|⟨f0,s0⟩;obtain g0|g0:=step53 k 232;rcases h.vCases with k0|⟨k0,f1,y1,z1,w1,c2⟩;linarith only[J,h.q.hc,t,n,x,h.bi,h.so,h.cz,d,um,ut,o,m,j,n0,d0,f0,k0];linarith only[o,d0,g0,z1];linarith only[J,h.q.hc,t,n,x,y,h.bi,h.cz,d,ut,av,o,m,l,j,n0,d0,f0,g0];linarith only[J,t,n,x,y,h.bi,h.so,h.cz,d,u4,un,av,o,m,l,j,n0,f0,s0];linarith only[J,t,n,x,y,h.bi,h.so,h.cz,d,u4,un,av,o,m,l,j,n0,f0,s0];linarith only[J,t,n,x,y,h.bi,h.so,h.cz,d,u4,un,av,o,m,l,j,n0,f0,s0]
    ·rcases h.bucket hg with s|⟨s,e0⟩|⟨s,e0⟩|⟨s,e0⟩
     ·exact q1 Afw 4 j s
     ·obtain ⟨d0,i0,o0⟩:=uip mix o (by decide)
      linarith only[J,t,u2,n,x,y,h.bi,h.so,h.cz,d,u4,un,av,o,m,l,j,e0,o0]
     ·obtain ⟨d0,i0,o0⟩:=uip mix o (by decide)
      linarith only[J,t,u2,n,x,y,h.bi,h.so,h.cz,d,u4,un,av,o,m,l,s,e0,o0]
     ·obtain ⟨d0,i0,o0⟩:=uip mix o (by decide)
      linarith only[J,t,u2,n,x,y,h.bi,h.so,h.cz,d,u4,un,av,o,m,l,s,e0,o0]
  ·rcases id hp with l|⟨l,c0⟩|l;exact q3 AfA 7 o l;rcases usu mix o hp (by decide) with ⟨j,a0,m0⟩|⟨j,a0⟩;linarith only[J,u2,n,x,y,h.bi,h.so,h.cz,d,u4,uv,cm,gr,her,o,a1,c0,m0];exact q3 AfA 8 l j;rcases usu mix o hp (by decide) with ⟨j,a0,m0⟩|⟨j,a0⟩;exact q3 AfA 9 l j;linarith only[J,t,u2,n,x,y,h.bi,h.cz,u4,u9,uv,av,cm,gr,her,hw,a1,l,a0]
  ·obtain ⟨l,c0⟩:=uoU mix o (by decide) (by decide)
   linarith only[J,t,u2,n,x,y,h.bi,h.cz,u9,ut,uv,av,cm,gr,her,hw,o,a1,c0]
  ·obtain ⟨l,c0⟩:=uoU mix o (by decide) (by decide)
   linarith only[J,t,u2,n,x,y,h.bi,h.cz,u9,ut,uv,av,cm,gr,her,hw,o,m,c0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.2
  have x:=h.pay.pos
  have d:=h.q.hi
  have u1:=h.q.hv.2
  have u2:=h.pay.pole.1
  have u5:=h.q.hc
  have u8:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,ubL,ubM,ubq,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with l|l
    ·have j:=l
     obtain ⟨s,e0⟩:=mixCell
     linarith only[J,u5,n,d,u1,h.bi,h.so,h.cz,x,u2,un,av,hg,hs,hL,hX,wax1,l,s,e0]
    ·rcases uca nuq with j|⟨j,a0⟩
     ·have s:=l
      obtain ⟨m,o⟩:=mixCell
      linarith only[J,u5,n,d,u1,h.bi,h.so,h.cz,x,ut,uv,hg,hk,hL,hX,wax1,l,m,o]
     ·have s:=l
      obtain ⟨m,o⟩:=mixCell
      exact q2 Afy 9 hg a0 m
   ·rcases nu with l|l
    ·have j:=l
     obtain ⟨s,e0,n0,r0⟩:=mixCell
     linarith only[J,u5,n,d,u1,h.bi,h.so,h.cz,x,u2,un,av,hg,hs,wax1,wax2,wax3,l,s,r0]
    ·rcases uca nuq with j|⟨j,a0⟩
     ·have s:=l
      obtain ⟨m,o,o0,q0⟩:=mixCell
      linarith only[J,u5,n,d,u1,h.bi,h.so,h.cz,x,ut,uv,hg,hk,wax1,wax2,wax3,l,m,q0]
     ·have s:=l
      obtain ⟨m,o,o0,q0⟩:=mixCell
      exact q2 Afy 10 hg a0 m
   ·rcases nu with l|l
    ·have j:=l
     obtain ⟨s,e0,n0,r0⟩:=mixCell
     linarith only[J,u5,n,d,u1,h.bi,h.so,h.cz,x,u2,un,av,hg,hs,wax1,wax2,wax3,l,s,r0]
    ·rcases uca nuq with j|⟨j,a0⟩
     ·have s:=l
      obtain ⟨m,o,o0,q0⟩:=mixCell
      obtain f0|f0:=h.byR74 127;rcases h.cash67 with g0|⟨g0,u0⟩;linarith only[J,u5,n,u1,h.bi,h.so,h.cz,x,ut,hk,g0x0,wax1,wax2,wax3,l,j,q0,f0,g0];obtain k0|k0:=step53 w 170;linarith only[J,u5,n,u1,h.bi,h.cz,um,av,hk,g0x0,wax1,wax2,wax3,l,j,q0,f0,g0,u0,k0];linarith only[J,u5,n,u8,u1,h.so,h.cz,x,um,hk,g0x0,wax1,wax2,wax3,q0,f0,g0,k0];linarith only[J,u5,n,d,u1,h.bi,h.so,h.cz,x,ut,uv,hk,g0x0,wax1,wax2,wax3,q0,f0]
     ·have s:=l
      obtain ⟨m,o,o0,q0⟩:=mixCell
      exact q2 Afy 11 hg a0 m
   ·rcases nu with l|l
    ·have j:=l
     obtain ⟨s,e0,n0⟩:=mixCell
     linarith only[J,u5,n,d,h.bi,h.so,h.cz,x,u2,ut,av,ue,hk,rv,lmu,xmu,g0x0,wax2,l,n0]
    ·have j:=l
     obtain ⟨s,e0,n0⟩:=mixCell
     rcases h.vCases with m|⟨m,o,o0,q0,i1,h1⟩
     ·rcases uca nuq with f0|⟨f0,s0⟩
      ·linarith only[J,u5,n,u1,h.bi,h.so,h.cz,x,um,ut,hk,g0x0,wax0,wax1,wax2,l,n0,m,f0]
      ·have g0:=f0
       have u0:=s0
       obtain k0|k0:=step53 w 0;linarith only[J,u5,d,h.bi,h.cz,x,h.oddLimit,re,ut,ue,yn,hk,g0x0,wax0,wax1,wax2,n0,m,k0];rcases h.uCases with t0|⟨t0,l1,v1,a2,x1⟩;obtain z0|z0:=step53 b 0;obtain x0|x0:=step53 k 0;obtain g1|g1:=step53 i 0;exact q5 AfE 0 u8 h.b0 h.so k0 x0 g1;linarith only[J,u5,n,h.so,h.cz,x,u2,re,hk,g0x0,wax0,wax1,wax2,n0,m,t0,z0,g1];linarith only[J,u5,n,d,h.cz,x,u2,hk,g0x0,wax0,wax1,wax2,n0,m,k0,t0,z0,x0];obtain x0|x0:=step53 w 1;linarith only[J,u5,h.bi,h.cz,x,u2,re,ie,hk,g0x0,wax0,wax1,wax2,n0,m,t0,z0,x0];linarith only[J,u5,n,u8,u1,h.bi,h.so,h.cz,x,u2,hk,g0x0,wax0,wax1,wax2,n0,t0,x0];rcases h.cash67 with z0|⟨z0,d2⟩;exact q1 Afw 0 l1 z0;linarith only[J,u5,n,u1,h.bi,h.cz,uk,ur,hk,g0x0,wax0,wax1,wax2,n0,m,t0,l1,v1,d2]
     ·have vr:=hv m
      rcases uca nuq with f0|⟨f0,s0⟩
      ·linarith only[J,u5,n,u1,h.bi,h.so,h.cz,x,u2,hk,g0x0,wax0,wax1,wax2,l,n0,m,h1,f0]
      ·have g0:=f0
       have u0:=s0
       obtain k0|k0:=h.byR74 0;exact q2 Afy 1 n vr k0;obtain t0|t0:=step53 k 2;exact q6 AfG 9 d ie hk m q0 k0 t0;linarith only[J,u5,n,d,h.bi,h.cz,x,u2,hk,g0x0,wax0,wax1,wax2,n0,m,h1,k0,t0]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain l|l:=nu2
   ·rcases nu with j|j;linarith only[J,n,d,u1,h.bi,h.so,h.cz,x,u2,un,av,cm,hk,rv,lmu2,xmu2,g0x0,y2,y,l,j];linarith only[J,n,d,u1,h.bi,h.so,h.cz,x,u2,un,av,cm,hk,rv,lmu2,xmu2,g0x0,y2,y,l,j]
   ·rcases uca nuq2 with j|⟨j,a0⟩
    ·rcases nu with s|s;linarith only[J,n,d,u1,h.bi,h.so,h.cz,x,u2,un,av,cm,hk,lmu,xmu,g0x0,y2,y,l,j,s];linarith only[J,n,d,u1,h.bi,h.so,h.cz,x,ut,uv,cm,hk,lmu2,xmu2,g0x0,y2,y,l,j,s]
    ·rcases nu with s|s
     ·linarith only[J,n,d,h.bi,h.so,h.cz,x,u2,un,av,ue,cm,hk,rv,lmu,xmu,g0x0,y2,y,a0,s]
     ·rcases h.bucket hg with m|⟨m,o⟩|⟨m,o⟩|⟨m,o⟩
      ·exact q1 Afw 4 g0x0 m
      ·linarith only[J,n,d,h.bi,h.so,h.cz,x,ut,uv,ue,hk,rv,xmu2,g0x0,y2,y,j,a0,s,o]
      ·rcases h.vCases with f0|⟨f0,s0,v0,w0,o1,s1⟩
       ·rcases h.uCases with g0|⟨g0,u0,j1,k1,t1⟩;rcases uca nuq with k0|⟨k0,f1⟩;linarith only[J,n,u1,h.bi,h.so,h.cz,x,u2,hk,xmu2,y2,y,j,a0,s,m,o,f0,g0,k0];obtain t0|t0:=step53 w 0;linarith only[J,d,h.bi,h.cz,x,u2,h.oddLimit,re,yn,hk,xmu,y2,y,a0,m,o,f0,g0,k0,f1,t0];obtain z0|z0:=step53 b 0;obtain x0|x0:=step53 k 0;obtain g1|g1:=step53 i 0;exact q5 AfE 0 u8 h.b0 h.so t0 x0 g1;linarith only[J,n,h.so,h.cz,x,u2,re,hk,xmu,y2,y,a0,m,o,f0,g0,k0,f1,z0,g1];linarith only[J,n,d,h.cz,x,u2,hk,xmu,y2,y,a0,m,o,f0,g0,k0,f1,t0,z0,x0];obtain x0|x0:=step53 w 1;linarith only[J,h.bi,h.cz,x,u2,re,ie,hk,xmu,y2,y,a0,m,o,f0,g0,k0,f1,z0,x0];linarith only[J,n,u8,u1,h.bi,h.so,h.cz,x,u2,hk,xmu,y2,y,a0,m,o,g0,k0,f1,x0];rcases uca nuq with k0|⟨k0,f1⟩;linarith only[J,n,u1,h.bi,h.so,h.cz,x,um,hk,xmu2,y2,y,j,a0,s,m,o,f0,u0,k0];rcases h.cash67 with t0|⟨t0,l1⟩;exact q1 Afw 0 u0 t0;linarith only[J,n,u1,h.bi,h.cz,uk,ur,hk,xmu,y2,y,a0,m,o,f0,g0,u0,j1,k0,f1,l1]
       ·have vr:=hv f0
        rcases uca nuq with g0|⟨g0,u0⟩;linarith only[J,n,u1,h.bi,h.so,h.cz,x,u2,hk,xmu2,y2,y,j,a0,s,m,o,f0,s1,g0];obtain k0|k0:=h.byR74 0;exact q2 Afy 1 n vr k0;obtain t0|t0:=step53 k 2;exact q6 AfG 9 d ie hk f0 w0 k0 t0;linarith only[J,n,d,h.bi,h.cz,x,u2,hk,xmu,y2,y,a0,m,o,f0,s1,g0,u0,k0,t0]
      ·linarith only[J,n,d,h.bi,h.so,h.cz,x,ut,uv,ue,cm,hk,rv,xmu2,y2,y,j,a0,s,o]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=high.eq
  have o:=h.q.he.2
  have d:=h.q.hc
  have u0:=h.q.hX
  have u1:=h.q.hv.2
  have u2:=h.q.hL
  have u3:=h.q.hi
  have u5:=high.w2
  have u6:=h.q.hv.1
  have u7:=h.pay.pos
  have u8:=h.q.ha
  have u9:=h.pay.pole.1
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
   ·exact q8 AfK 10 u6 u1 u8 h.b0 h.so hg hw x wax0
   ·exact q8 AfK 11 u6 u1 u8 h.b0 h.so hg hw x wax0
   ·obtain ⟨l,n,m⟩:=mixCell
    linarith only[J,d,u0,o,u6,u1,h.so,h.cz,u7,ut,av,hg,la,hw,x,wax0,wax1,wax2,m]
   ·obtain ⟨l,n⟩:=mixCell
    linarith only[J,d,u2,u0,o,u3,u1,h.bi,h.so,h.cz,u7,u9,un,av,hg,x,wax0,wax1,n]
   ·obtain ⟨l,n,m,l0⟩:=mixCell
    linarith only[J,d,o,u3,u1,h.bi,h.so,h.cz,u7,u9,un,av,hg,x,wax0,wax1,wax2,wax3,l0]
   ·obtain ⟨l,n,m⟩:=mixCell
    obtain j|j:=h.byR74 179;rcases h.vCases with s|⟨s,e0,n0,r0,e1,b1⟩;obtain d0|d0:=h.byR74 178;exact q9 AfO 1 o u6 u1 u8 h.b0 h.so hg x wax0 d0;rcases h.uCases with f0|⟨f0,s0,v0,w0,o1⟩;linarith only[J,d,u2,o,u3,h.bi,h.so,h.cz,u7,u9,g0x0,wax0,wax1,wax2,m,s,d0,f0];linarith only[o,u6,u1,h.b0,h.so,hg,x,wax0,j,v0];linarith only[o,hg,x,wax0,j,e0,r0];linarith only[J,d,u2,o,u3,u1,h.bi,h.so,h.cz,u7,ut,uv,g0x0,wax0,wax1,wax2,m,j]
   ·rcases h.ubv high with ⟨l,n⟩|⟨l,n,m,l0⟩|⟨l,n,m,l0⟩|⟨l,n,m,l0,y0⟩|⟨l,n,m,l0,y0⟩
    ·rcases h.cash67 with j|⟨j,t⟩
     ·exact q1 Afw 0 l j
     ·obtain ⟨s,e0,n0,_⟩:=mixCell
      linarith only[J,d,u0,o,u3,h.bi,h.cz,uv,av,lm,x,u5,g0x0,wax0,wax1,wax2,l,t,n0]
    ·obtain ⟨j,t,m0,_⟩:=mixCell
     obtain s|s:=step53 p 1653;linarith only[J,d,u0,u6,u1,h.bi,h.cz,ut,x,g0x0,wax0,wax1,wax2,l,n,m,l0,m0,s];linarith only[J,d,u0,o,u8,h.bi,h.cz,ut,av,x,u5,g0x0,wax0,wax1,wax2,l,m,m0,s]
    ·rcases h.vCases with j|⟨j,t,m0,p0,c1,d1⟩
     ·obtain ⟨s,e0,n0,_⟩:=mixCell
      linarith only[J,d,u0,o,u8,h.bi,h.cz,ut,lm,x,g0x0,wax0,wax1,wax2,l,n,l0,j,n0]
     ·exact q6 AfG 0 o u3 u5 m j t
    ·obtain ⟨j,t,m0,_⟩:=mixCell
     linarith only[J,d,u0,u1,h.bi,h.cz,ut,ie,lm,x,g0x0,wax0,wax1,wax2,l,n,m,l0,m0]
    ·obtain ⟨j,t,m0,_⟩:=mixCell
     linarith only[J,d,u0,o,h.bi,h.cz,ut,ie,lm,x,g0x0,wax0,wax1,wax2,l,n,m,l0,m0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨l,n⟩|⟨l,n,m,l0⟩|⟨l,n,m,l0⟩|⟨l,n,m,l0,y0⟩|⟨l,n,m,l0,y0⟩
     ·rcases h.cash67 with j|⟨j,t⟩
      ·exact q1 Afw 0 l j
      ·obtain ⟨s,e0⟩:=mixCell
       linarith only[J,d,u2,u0,o,u3,h.bi,h.cz,uv,av,lm,x,u5,g0x0,wax0,y7,l,t,e0]
     ·obtain ⟨j,t⟩:=mixCell
      linarith only[J,d,u2,u0,o,u6,u1,h.bi,h.cz,ut,x,u5,g0x0,wax0,y7,l,m,l0,t]
     ·rcases h.vCases with j|⟨j,t,m0,p0,c1,d1⟩
      ·obtain ⟨s,e0⟩:=mixCell
       linarith only[J,d,u2,u0,o,u8,h.bi,h.cz,ut,lm,x,g0x0,wax0,y7,l,n,l0,j,e0]
      ·exact q6 AfG 0 o u3 u5 m j t
     ·obtain ⟨j,t⟩:=mixCell
      linarith only[J,d,u2,u0,u1,h.bi,h.cz,ut,ie,lm,x,g0x0,wax0,y7,l,n,m,l0,t]
     ·obtain ⟨j,t⟩:=mixCell
      linarith only[J,d,u2,u0,o,h.bi,h.cz,ut,ie,lm,x,g0x0,wax0,y7,l,n,m,l0,t]
    ·rcases h.ubv high with ⟨l,n⟩|⟨l,n,m,l0⟩|⟨l,n,m,l0⟩|⟨l,n,m,l0,y0⟩|⟨l,n,m,l0,y0⟩
     ·rcases h.cash67 with j|⟨j,t⟩
      ·exact q1 Afw 0 l j
      ·obtain ⟨s,e0⟩:=mixCell
       linarith only[J,d,u2,u0,o,u3,h.bi,h.cz,uv,av,lm,x,u5,g0x0,wax1,ge8,l,t,e0]
     ·obtain ⟨j,t⟩:=mixCell
      linarith only[J,d,u2,u0,o,u6,u1,h.bi,h.cz,ut,x,u5,g0x0,wax1,ge8,l,m,l0,t]
     ·rcases h.vCases with j|⟨j,t,m0,p0,c1,d1⟩
      ·obtain ⟨s,e0⟩:=mixCell
       linarith only[J,d,u2,u0,o,u8,h.bi,h.cz,ut,lm,x,g0x0,wax1,ge8,l,n,l0,j,e0]
      ·exact q6 AfG 0 o u3 u5 m j t
     ·obtain ⟨j,t⟩:=mixCell
      linarith only[J,d,u2,u0,u1,h.bi,h.cz,ut,ie,lm,x,g0x0,wax1,ge8,l,n,m,l0,t]
     ·obtain ⟨j,t⟩:=mixCell
      linarith only[J,d,u2,u0,o,h.bi,h.cz,ut,ie,lm,x,g0x0,wax1,ge8,l,n,m,l0,t]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[J,u2,u0,o,u3,u1,h.bi,h.so,h.cz,u7,u9,un,av,x,u5,g0x0,g0x1,y,y2]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[J,u2,u0,o,u3,u1,h.bi,h.so,h.cz,u7,u9,un,av,x,u5,g0x0,g0x1,y,y2]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[J,u2,u0,o,u3,u1,h.bi,h.so,h.cz,u7,u9,un,av,x,u5,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
