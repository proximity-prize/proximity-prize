import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x236
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
noncomputable section
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → f0
open ProximityPrize.SubmissionBinaryLower.LPR



section ProofsLocalPay72PriceProofF3263x34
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
theorem uCg2:Rules53 .f 32 ⟨5364728585,4681786279,-4504698101,1631768072,2054794349,-1247173705,-681693506,81080829,638515140,5000,0,6000,-1418915692,100,88682448,0,35473063⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[ζ,h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.cz,un,ut,ue,yn,ezr,kwz,l0,y0]
  ·linarith only[ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ur,yn,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -32:=by clear ζ;omega
   rcases h.vCases with j|⟨j,n,s,t,x,m⟩
   ·obtain l|l:=h.byR74 3;linarith only[h.q.hv.1,ez,kwz,tf,l];linarith only[ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uk,yn,kz,kwz,y0,j,l]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
    linarith only[ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,kz,kwz,tf,y0,j,m,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,l⟩|⟨m,l⟩;rcases hf with n|n;rcases more (by clear ζ;omega) with j|j;linarith only[ζ,h.q.hL,s,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,yn,cm,hg,l,n,j];linarith only[ζ,h.q.hL,s,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,yn,cm,hg,m,l,j];rcases more (by clear ζ;omega) with j|j;linarith only[ζ,h.q.hL,s,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,cm,hg,m,l,j];linarith only[ζ,h.q.hL,s,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,yn,cm,hg,m,l,j];linarith only[ζ,h.q.hL,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,yn,cm,ie,gr,her,m,l]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have n:=h.q.he.2
  have s:=h.q.hc
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;linarith only[ζ,s,n,l,d,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,hg,hk,hL,wax0,wax1,j];linarith only[ζ,s,n,l,h.b0,h.so,h.cz,un,ut,uv,yn,hg,hk,hL,wax0,wax1,j];rcases nu with j|j;linarith only[ζ,s,n,l,d,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,hg,hk,wax0,wax1,wax3,j];linarith only[ζ,s,n,l,h.b0,h.so,h.cz,un,ut,uv,yn,hg,hk,wax0,wax1,wax3,j];rcases nu with j|j;linarith only[ζ,s,n,l,d,h.q.ha,h.b0,h.so,h.cz,ut,av,yn,hg,hk,wax0,wax1,wax3,j];obtain m|m:=h.byR74 7;linarith only[ζ,s,n,h.b0,h.so,h.cz,ut,uv,av,ay,hg,ie,hk,wax0,wax1,wax3,j,m];linarith only[ζ,s,l,h.b0,h.so,h.cz,um,ut,uv,av,ay,ie,hk,g0x0,wax1,wax3,m];linarith only[ζ,s,l,h.b0,h.so,h.cz,un,ut,ue,yn,ie,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[ζ,n,l,d,h.q.ha,h.b0,h.so,h.cz,ut,av,ue,yn,cm,hk,lmu,g0x0,y,j];rcases h.bucket hg with m|⟨m,x⟩|⟨m,x⟩|⟨m,x⟩;exact f0 Y6 0 g0x0 m;linarith only[ζ,n,l,h.b0,h.so,h.cz,ut,uv,av,ue,ay,hk,rv,lmu,g0x0,y,j,x];rcases uca nuq with o|⟨o,u0⟩;linarith only[ζ,n,l,h.b0,h.so,h.cz,un,ut,uv,yn,hk,lmu,y,j,m,x,o];linarith only[ζ,l,h.b0,h.so,h.cz,un,ut,ue,yn,ie,hk,rv,y,m,x,o,u0];linarith only[ζ,n,l,h.b0,h.so,h.cz,ut,uv,av,ue,ay,cm,hk,rv,lmu,y,j,x]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.hc
  have m:=h.q.he.2
  have t:=h.q.hi
  have d:=h.q.hL
  have u0:=h.q.hv.1
  have u2:=high.w2
  have u3:=h.q.ha
  have v2:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f8 Y2 0 u0 h.q.hv.2 u3 h.b0 h.so hg hw j wax0
   ·exact FQ.f8 Y2 1 u0 h.q.hv.2 u3 h.b0 h.so hg hw j wax0
   ·linarith only[ζ,l,m,u0,h.b0,h.so,h.cz,ut,av,yn,hg,la,hw,j,wax0,wax1,wax2]
   ·linarith only[ζ,l,d,m,t,u0,h.b0,h.so,h.cz,ut,av,yn,hg,la,j,wax0,wax1]
   ·linarith only[ζ,l,m,t,u0,h.b0,h.so,h.cz,ut,av,yn,hg,la,j,wax0,wax1,wax3]
   ·rcases h.uCases with n|⟨n,u4,u8,v0,v1⟩;obtain s|s:=step53 r 22;linarith only[ζ,l,d,u0,u3,h.b0,h.so,h.cz,v2,yn,hg,la,j,wax0,wax2,n,s];linarith only[ζ,l,d,m,t,h.b0,h.so,h.cz,v2,yn,hg,la,j,wax0,wax2,n,s];linarith only[ζ,l,d,m,t,u0,h.b0,h.so,h.cz,um,ay,hg,j,wax0,wax2,u4,u8]
   ·rcases h.vCases with n|⟨n,u4,u8,v0,v1,v3⟩;rcases h.ubv high with ⟨s,o⟩|⟨s,o,u5,u6⟩|⟨s,o,u5,u6⟩|⟨s,o,u5,u6,v4⟩|⟨s,o,u5,u6,v4⟩;obtain x|x:=h.byT74 0;linarith only[ζ,l,m,t,h.bi,h.cz,av,ay,lm,high.w5,g0x0,wax0,wax1,wax2,n,s,x];rcases h.cash67 with u1|⟨u1,v6⟩;exact f0 Y6 1 s u1;obtain u7|u7:=step53 r 21;linarith only[ζ,l,m,u0,u3,h.bi,h.cz,av,yn,hg,lm,u2,wax0,wax1,wax2,x,u7];rcases h.uCases with u9|⟨u9,v7,v5,v8,v9⟩;linarith only[ζ,l,m,t,h.bi,h.cz,yn,lm,j,g0x0,wax0,wax1,wax2,n,x,u7,u9];linarith only[ζ,l,m,t,h.bi,h.cz,um,ay,lm,high.w5,g0x0,wax0,wax1,wax2,n,x,v5];obtain x|x:=h.byR74 10;linarith only[ζ,l,m,u3,h.bi,h.cz,ut,yn,hg,lm,j,wax0,wax1,wax2,n,s,x];linarith only[ζ,l,h.q.he.1,t,h.bi,h.cz,ut,yn,j,g0x0,wax0,wax1,wax2,n,s,o,x];obtain x|x:=step53 r 21;linarith only[m,u3,hg,lm,n,o,x];obtain u1|u1:=h.byR74 10;exact FQ.f2 Y7 0 m x u1;linarith only[ζ,l,t,h.bi,h.cz,ut,ay,lm,j,g0x0,wax0,wax1,wax2,n,s,o,u1];linarith only[ζ,l,h.q.he.1,h.bi,h.cz,ut,ay,ie,lm,j,g0x0,wax0,wax1,wax2,n,s,o];linarith only[ζ,l,h.q.he.1,h.bi,h.cz,ut,ay,ie,lm,j,g0x0,wax0,wax1,wax2,n,s,o];linarith only[ζ,l,m,t,h.bi,h.cz,v2,yn,j,u2,g0x0,wax0,wax1,wax2,n,u4,v3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[ζ,l,d,m,t,h.bi,h.cz,ut,uv,av,ay,lm,j,u2,g0x0,wax0,y7]
    ·linarith only[ζ,l,d,m,t,h.bi,h.cz,ut,uv,av,ay,lm,j,u2,g0x0,wax1,ge8]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,d,m,t,h.b0,h.so,h.cz,ut,av,yn,lm,la,j,u2,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,d,m,t,h.b0,h.so,h.cz,ut,av,yn,lm,la,j,u2,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,d,m,t,h.b0,h.so,h.cz,ut,av,yn,lm,la,j,u2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofF3263x34
