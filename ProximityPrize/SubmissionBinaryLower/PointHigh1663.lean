import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.EDApplyFast47
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Point39
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false

theorem Point39.validHigh16_63:ValidED47 16 3 (dSpec47 3) ⟨3888,4545,2732,2254,2347,653,207,0,0,0,10134,10248,0,0,17⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  norm_num[Range43] at range
  have eh:H=16:=by clear * - range;omega
  subst H
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 q hw gap hn hv3
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0∨(v=1∧a=1∧w+4≤2*K∧1≤r):=by
   clear * - hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  norm_num[ZeroED47,oneED47] at cost
  have vw2:v-i≤K+w:=by
   clear * - hi hK hn hv0 hvi hv3 vk
   by_cases vv:v=1
   ·have:=hv3 vv
    by_cases neg:w<0
    ·have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e≤1:=by clear * - hi hv0 hvi hv3 src he0 he1u;omega
  rcases cost with ⟨zax0,zax1,zax2,zax3⟩|⟨zax0,zax1⟩|⟨zax0,zax1⟩|⟨zax0,zax1,zax2⟩|⟨zax0,zax1⟩|⟨zax0,zax1⟩
  ·linarith only[hc,he0,hi,hr,hK,vrw,vw2,zax1,zax3]
  ·linarith only[hc,hL,he0,hi,hr,vrw,hw,zax0,zax1]
  ·linarith only[hc,hL,he0,hi,hr,vrw,hw,zax0,zax1]
  ·linarith only[hc,hL,he1u,hi,hK,b0,so,vw2,zax0,zax2]
  ·linarith only[hc,hL,he1u,hi,hK,b0,so,vw2,zax0,zax1]
  ·linarith only[hc,hL,hi,hK,b0,so,vw2,vi0,zax0,zax1]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  norm_num[Range43] at range
  have eh:H=16:=by clear * - range;omega
  subst H
  obtain ⟨va,residual,rG,re⟩:=numFar50 q b0 bi so evenH hG hw hcase
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0∨(v=1∧a=1∧w+4≤2*K∧1≤r):=by
   clear * - hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  have ie:i+v≤e:=by
   clear * - hi hv0 hvi src he0 sv
   omega
  norm_num[FarED47] at hY
  rcases hY with ⟨zax0,zax1⟩|⟨zax0,zax1⟩
  ·rcases hfar (by clear * - zax0;omega) with d0x0|d0x0
   ·linarith only[hc,hL,he1u,hi,hv0,b0,so,va,hG,zax0,zax1,d0x0]
   ·linarith only[hc,hL,he1u,hi,hvi,b0,so,hG,zax0,zax1,d0x0]
  ·rcases parity with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases hcase with d1x0|d1x0
    ·linarith only[hc,hL,he1u,hi,hvi,b0,so,hG,zax1,d0x0,d1x0]
    ·linarith only[hc,hL,he1u,hi,hv0,b0,so,va,hG,zax1,d0x0,d1x0]
   ·rcases hcase with d1x0|d1x0
    ·linarith only[hc,he1u,hi,hvi,b0,so,hG,zax1,d0x0,d0x1,d1x0]
    ·linarith only[hc,hi,hv0,b0,va,residual,re,hG,zax1,d0x0,d0x1,d1x0]
   ·rcases hcase with d1x0|d1x0
    ·linarith only[hc,hL,he1u,hi,hvi,b0,so,residual,hG,zax1,d1x0]
    ·linarith only[hc,hL,he1u,hi,b0,va,residual,hw,ie,zax1,d0x0,d1x0]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  norm_num[Range43] at range
  have eh:H=16:=by clear * - range;omega
  subst H
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 q src hs3 hv3
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0∨(v=1∧a=1∧w+4≤2*K∧1≤r):=by
   clear * - hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  have ie:i+v≤e:=by
   clear * - hi hv0 hvi src he0 hv3
   omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=hN
  rcases hG with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize eqn g0x0
   simp only[dSpec47] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[hc,he1u,hi,hv0,ha,b0,so,hs3,hL0,g0x0,wax0,wax1,d0x0]
    ·linarith only[hc,he1u,hi,hvi,b0,so,hs3,hL0,g0x0,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hc,he1u,hi,hv0,ha,b0,so,hs3,g0x0,wax0,wax1,wax3,d0x0]
    ·linarith only[hc,he1u,hi,hvi,b0,so,hs3,g0x0,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hc,he1u,hi,hv0,ha,b0,so,hs3,g0x0,wax0,wax1,wax3,d0x0]
    ·linarith only[hc,he1u,hi,hvi,b0,so,hs3,g0x0,wax0,wax1,wax3,d0x0]
   ·linarith only[hc,hi,hr,b0,so,hre,hrv,hs3,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[dSpec47] at y
   rcases nu with d0x0|d0x0
   ·linarith only[he1u,hi,hv0,ha,b0,so,hs3,hL0,lmu,g0x0,g0x1,y,d0x0]
   ·linarith only[he1u,hi,b0,so,hre,hrv,hkw,lmu,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[dSpec47] at y
   rcases nu with d0x0|d0x0
   ·linarith only[he1u,hi,hv0,ha,b0,so,hs3,hL0,lmu,g0x0,g0x1,y,d0x0]
   ·linarith only[he1u,hi,b0,so,hre,hrv,hkw,lmu,g0x0,g0x1,y,d0x0]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  norm_num[Range43] at range
  have eh:H=16:=by clear * - range;omega
  subst H
  obtain ⟨_,hy,hy2,py,hy3,ext,va,sy,yi,ie⟩:=numMain50 q b0 bi so src sv hwr h2r h5 _ _ rfl rfl
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1u⟩,hi,⟨hv0,hvi⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  have vcase:v=0∨(v=1∧a=1∧w+4≤2*K∧1≤r):=by
   clear * - hv0 hvi hi hv1
   by_cases h:v=1
   ·exact .inr ⟨h,hv1 h⟩
   ·exact .inl (by omega)
  rcases hmc with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1,g0x2⟩
  ·specialize ht g0x0
   simp only[Main,dSpec47,oneED47] at ht
   rcases ht with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[hv0,hvi,ha,b0,so,hw,hwr,g0x0,wax0]
   ·linarith only[hv0,hvi,ha,b0,so,hw,hwr,g0x0,wax0]
   ·linarith only[hc,he1u,hv0,b0,so,ext,ie,hwr,g0x0,wax0,wax1,wax2]
   ·rcases splitGap53 hp (by decide) (6) with d0x0|d0x0
    ·linarith only[he1u,hv0,hvi,ha,b0,so,hwr,g0x0,wax0,d0x0]
    ·rcases step53 K (8) with d1x0|d1x0
     ·linarith only[hc,hL,hv0,b0,so,ie,g0x0,wax0,wax1,d0x0,d1x0]
     ·linarith only[hc,hL,he1u,hi,b0,so,ext,hwr,g0x0,wax0,wax1,d1x0]
   ·rcases splitGap53 hp (by decide) (5) with d0x0|d0x0
    ·linarith only[he1u,hv0,hvi,ha,b0,so,hwr,g0x0,wax0,d0x0]
    ·rcases step53 i (0) with d1x0|d1x0
     ·rcases splitGap53 hp (by decide) (6) with d2x0|d2x0
      ·linarith only[hc,he1u,hv0,b0,ext,hwr,g0x0,wax0,wax1,wax3,d1x0,d2x0]
      ·linarith only[hc,he0,hi,b0,so,ie,g0x0,wax0,wax1,wax3,d2x0]
     ·linarith only[hc,hv0,b0,so,ie,g0x0,wax0,wax1,wax3,d0x0,d1x0]
   ·rcases step53 r (10) with d0x0|d0x0
    ·linarith only[hv0,hvi,ha,b0,so,hwr,g0x0,wax0,d0x0]
    ·rcases step53 w (21) with d1x0|d1x0
     ·rcases splitGap53 hp (by decide) (5) with d2x0|d2x0
      ·rcases step53 i (0) with d3x0|d3x0
       ·linarith only[he1u,hv0,ha,b0,ext,hwr,g0x0,wax0,d2x0,d3x0]
       ·linarith only[hc,hL,he1u,hvi,g0x0,wax0,wax2,d0x0,d1x0,d3x0]
      ·rcases vcase with d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·linarith only[hc,hL,he0,hi,g0x0,wax0,wax2,d1x0,d2x0,d3x0]
       ·linarith only[hc,hL,hi,ie,hwr,g0x0,wax0,wax2,d2x0,d3x0,d3x1]
     ·rcases step53 (3*r-2*G) (2) with d2x0|d2x0
      ·linarith only[hv0,hvi,b0,so,g0x0,wax0,d1x0,d2x0]
      ·rcases splitGap53 hp (by decide) (5) with d3x0|d3x0
       ·linarith only[he1u,g0x0,d2x0,d3x0]
       ·linarith only[hc,hL,he1u,hv0,b0,so,g0x0,wax0,wax2,d1x0,d3x0]
   ·linarith only[hc,he1u,hi,hy3,hwr,h2r,h5,g0x0,wax0,wax1,wax2]
   ·rcases h7 g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·rcases vcase with d0x0|⟨d0x0,d0x1,d0x2,d0x3⟩
     ·linarith only[hc,hL,hi,ha,hy3,hwr,h2r,g0x0,wax0,y7,d0x0]
     ·linarith only[hc,hL,he1u,hi,hy,hwr,g0x0,wax0,y7,d0x0,d0x1]
    ·linarith only[hc,hL,he1u,hi,hy3,hwr,h2r,h5,g0x0,wax1,ge8]
  ·have y:=hmt (by omega)
   simp only[dSpec47] at y
   linarith only[hL,he1u,hi,b0,so,hy,hy3,ext,hwr,g0x0,g0x1,y]
  ·have y:=hmt (by omega)
   simp only[dSpec47] at y
   rcases hmt3 g0x0 with ⟨d0x0,_⟩|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[hL,hv0,hvi,b0,so,ext,ie,hwr,g0x0,g0x1,y,d0x0]
   ·linarith only[he1u,b0,so,hy,hy3,ext,hwr,g0x0,g0x1,y,d0x0,d0x1]
   ·linarith only[hL,he1u,hi,hy3,hwr,h2r,h5,g0x0,g0x1,y,d0x0]
  ·have y:=hmt (by omega)
   simp only[dSpec47] at y
   linarith only[hL,he1u,hi,b0,so,hy,hy3,ext,hwr,g0x1,g0x2,y]
