import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.EDApplyFast47
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Point39
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false

theorem Point39.validLower16_64:ValidED47 16 3 (dSpec47 3) ⟨15272,17768,10804,8839,10427,2768,803,0,0,0,39720,40000,0,3463,67⟩:=by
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
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·linarith
  ·rcases (show r-e≤6 ∨ 8≤r-e from by clear * - hp;omega) with gap0|gap0
   ·linarith only[gap0,hv0,vi0,vw,zax0]
   ·linarith only[b0,gap0,hL,hc,hi,hv0,so,vw2,zax0,zax1]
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
   ·linarith
   ·linarith
  ·rcases parity with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases hcase with d1x0|d1x0
    ·linarith
    ·linarith
   ·rcases hcase with d1x0|d1x0
    ·linarith
    ·linarith
   ·rcases hcase with d1x0|d1x0
    ·linarith
    ·linarith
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
    ·linarith
    ·linarith
   ·rcases nu with d0x0|d0x0
    ·linarith
    ·linarith
   ·rcases nu with d0x0|d0x0
    ·linarith
    ·linarith
   ·linarith
  ·have y:=rest (by omega)
   simp only[dSpec47] at y
   rcases nu with d0x0|d0x0
   ·linarith
   ·linarith
  ·have y:=rest (by omega)
   simp only[dSpec47] at y
   rcases nu with d0x0|d0x0
   ·linarith
   ·linarith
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
   ·linarith
   ·linarith
   ·rcases (show w≤16 ∨ 17≤w from by omega) with gap0|gap0
    ·linarith only[g0x0,gap0,ha,hw,hwr]
    ·linarith only[b0,g0x0,gap0,hc,he1u,hv0,hvi,so,wax0,wax1,wax2]
   ·rcases splitGap53 hp (by decide) (6) with d0x0|d0x0
    ·linarith
    ·rcases step53 K (8) with d1x0|d1x0
     ·linarith
     ·rcases (show w≤17 ∨ 18≤w from by omega) with gap0|gap0
      ·linarith only[b0,ext,g0x0,gap0,hL,ha,hc,hi,hwr,ie,wax0,wax1]
      ·linarith only[b0,d1x0,ext,g0x0,gap0,hL,hc,hi,hwr,so,wax0,wax1]
   ·rcases splitGap53 hp (by decide) (5) with d0x0|d0x0
    ·linarith
    ·rcases step53 i (0) with d1x0|d1x0
     ·rcases splitGap53 hp (by decide) (6) with d2x0|d2x0
      ·linarith
      ·linarith
     ·linarith
   ·rcases step53 r (10) with d0x0|d0x0
    ·linarith
    ·rcases step53 w (21) with d1x0|d1x0
     ·rcases splitGap53 hp (by decide) (5) with d2x0|d2x0
      ·rcases step53 i (0) with d3x0|d3x0
       ·linarith
       ·linarith
      ·rcases vcase with d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·linarith
       ·linarith
     ·rcases step53 (3*r-2*G) (2) with d2x0|d2x0
      ·linarith
      ·rcases splitGap53 hp (by decide) (5) with d3x0|d3x0
       ·linarith
       ·linarith
   ·linarith
   ·rcases h7 g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·rcases vcase with d0x0|⟨d0x0,d0x1,d0x2,d0x3⟩
     ·rcases (show w≤21 ∨ 22≤w from by omega) with gap0|gap0
      ·linarith only[d0x0,g0x0,gap0,hL,ha,hc,he1u,hi,hwr,wax0,y7]
      ·linarith only[d0x0,g0x0,gap0,hL,hc,he0,hi,hwr,hy3,wax0,y7]
     ·linarith
    ·linarith
  ·have y:=hmt (by omega)
   simp only[dSpec47] at y
   linarith
  ·have y:=hmt (by omega)
   simp only[dSpec47] at y
   rcases hmt3 g0x0 with ⟨d0x0,_⟩|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith
   ·linarith
   ·linarith
  ·have y:=hmt (by omega)
   simp only[dSpec47] at y
   linarith

theorem Point39.validUpper16_64:ValidED47 16 3 (dSpec47 3) ⟨35617,43779,23175,21120,79396,1570,2109,0,0,0,95461,100000,0,0,151⟩:=by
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
  ·linarith
  ·linarith
  ·linarith
  ·rcases (show r-e≤2 ∨ 4≤r-e from by clear * - hp;omega) with gap0|gap0
   ·linarith only[gap0,hv0,vi0,vw,zax0]
   ·linarith only[b0,gap0,hL,hc,he1u,hi,so,vi0,zax0,zax2]
  ·linarith
  ·rcases (show r-e≤6 ∨ 8≤r-e from by clear * - hp;omega) with gap0|gap0
   ·linarith only[gap0,hv0,vi0,vw,zax0]
   ·linarith only[b0,gap0,hL,hc,he1u,hi,so,vi0,vw2,zax1]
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
   ·linarith
   ·linarith
  ·rcases parity with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases hcase with d1x0|d1x0
    ·linarith
    ·linarith
   ·rcases hcase with d1x0|d1x0
    ·linarith
    ·linarith
   ·rcases hcase with d1x0|d1x0
    ·linarith
    ·linarith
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
    ·linarith
    ·linarith
   ·rcases nu with d0x0|d0x0
    ·linarith
    ·linarith
   ·rcases nu with d0x0|d0x0
    ·linarith
    ·linarith
   ·rcases (show v≤0 ∨ 1≤v from by omega) with gap0|gap0
    ·rcases (show w≤0 ∨ 1≤w from by omega) with gap1|gap1
     ·linarith only[g0x0,gap0,gap1,hc,hi,hkw,hre,wax0,wax2]
     ·rcases (show i≤0 ∨ 1≤ i from by omega) with gap2|gap2
      ·rcases (show r≤1 ∨ 2≤r from by omega) with gap3|gap3
       ·linarith only[gap1,gap2,gap3,hs3,hv0]
       ·linarith only[b0,g0x0,gap0,gap3,hc,he1u,hi,hs3,so,wax0,wax2]
      ·linarith only[b0,g0x0,gap0,gap2,hc,he1u,hir,hs3,so,wax0,wax2]
    ·obtain ⟨va64,vw64,vr64⟩:=hv1 (by clear * - hi hvi gap0;omega)
     rcases (show r-e≤0 ∨ 2≤r-e from by clear * - hp;omega) with gap1|gap1
     ·linarith only[gap0,gap1,he1u,hrv]
     ·linarith only[b0,g0x0,gap1,hc,he1u,hi,hs3,ie,so,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[dSpec47] at y
   rcases nu with d0x0|d0x0
   ·linarith
   ·linarith
  ·have y:=rest (by omega)
   simp only[dSpec47] at y
   rcases nu with d0x0|d0x0
   ·linarith
   ·linarith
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
   ·linarith
   ·linarith
   ·linarith
   ·rcases splitGap53 hp (by decide) (6) with d0x0|d0x0
    ·linarith
    ·rcases step53 K (8) with d1x0|d1x0
     ·linarith
     ·linarith
   ·rcases splitGap53 hp (by decide) (5) with d0x0|d0x0
    ·linarith
    ·rcases step53 i (0) with d1x0|d1x0
     ·rcases splitGap53 hp (by decide) (6) with d2x0|d2x0
      ·linarith
      ·linarith
     ·linarith
   ·rcases step53 r (10) with d0x0|d0x0
    ·linarith
    ·rcases step53 w (21) with d1x0|d1x0
     ·rcases splitGap53 hp (by decide) (5) with d2x0|d2x0
      ·rcases step53 i (0) with d3x0|d3x0
       ·linarith
       ·linarith
      ·rcases vcase with d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·linarith
       ·linarith
     ·rcases step53 (3*r-2*G) (2) with d2x0|d2x0
      ·linarith
      ·rcases splitGap53 hp (by decide) (5) with d3x0|d3x0
       ·linarith
       ·linarith
   ·linarith
   ·rcases h7 g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·rcases vcase with d0x0|⟨d0x0,d0x1,d0x2,d0x3⟩
     ·linarith
     ·linarith
    ·linarith
  ·have y:=hmt (by omega)
   simp only[dSpec47] at y
   rcases hmt2 g0x0 with mCase|⟨mCase,mZero⟩|mCase
   ·linarith only[b0,ext,g0x0,g0x1,hL,he1u,hv0,hvi,hwr,mCase,so,y]
   ·linarith only[b0,ext,g0x0,g0x1,he1u,hv0,hvi,hwr,mCase,mZero,so,y]
   ·rcases (show v≤0 ∨ 1≤v from by omega) with gap0|gap0
    ·rcases (show r-e≤20 ∨ 22≤r-e from by clear * - hp;omega) with gap1|gap1
     ·linarith only[g0x0,g0x1,gap1,h2r,hL,ha,he1u,hv0,hy,mCase,y]
     ·linarith only[g0x0,g0x1,gap0,gap1,h5,hL,he1u,hi,mCase,y]
    ·obtain ⟨va64,vw64,vr64⟩:=hv1 (by clear * - hi hvi gap0;omega)
     linarith only[g0x0,g0x1,gap0,hL,he1u,hi,hwr,hy,mCase,va64,y]
  ·have y:=hmt (by omega)
   simp only[dSpec47] at y
   rcases hmt3 g0x0 with ⟨d0x0,_⟩|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith
   ·rcases (show r-e≤30 ∨ 32≤r-e from by clear * - hp;omega) with gap0|gap0
    ·linarith only[g0x0,gap0,ha,he1u,hv0,hvi,hy3]
    ·rcases (show v≤0 ∨ 1≤v from by omega) with gap1|gap1
     ·rcases (show w≤64 ∨ 65≤w from by omega) with gap2|gap2
      ·linarith only[d0x0,d0x1,g0x0,g0x1,gap0,gap1,gap2,hi,y]
      ·linarith only[b0,d0x0,d0x1,g0x0,g0x1,gap0,gap2,he1u,hv0,so,y]
     ·obtain ⟨va64,vw64,vr64⟩:=hv1 (by clear * - hi hvi gap1;omega)
      linarith only[d0x0,d0x1,g0x0,g0x1,gap1,he1u,hi,hwr,hy,va64,y]
   ·linarith
  ·have y:=hmt (by omega)
   simp only[dSpec47] at y
   rcases (show v≤0 ∨ 1≤v from by omega) with gap0|gap0
   ·linarith only[b0,ext,g0x0,g0x1,gap0,hL,ha,he1u,hi,hwr,hy3,y]
   ·obtain ⟨va64,vw64,vr64⟩:=hv1 (by clear * - hi hvi gap0;omega)
    linarith only[b0,g0x0,g0x1,gap0,h2r,hL,he1u,hi,hy,so,va64,y]
