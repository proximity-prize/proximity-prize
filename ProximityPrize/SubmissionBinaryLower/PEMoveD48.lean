import ProximityPrize.SubmissionBinaryLower.EDApplyFast47
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
import ProximityPrize.SubmissionBinaryLower.PEMoveP48
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
private noncomputable def _fqr0:FQ.R:=.le (.sub (.v 0) (.v 1)) (.k 6)
private noncomputable def _fqr1:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def _fqr2:FQ.R:=.le (.add (.add (.v 3) (.v 2)) (.v 1)) (.k 1)
private noncomputable def _fqr3:FQ.R:=.le (.neg (.v 3)) (.add (.v 4) (.v 5))
private noncomputable def _fqr4:FQ.R:=.le (.mul 4 (.add (.sub (.v 4) (.v 0)) (.v 5))) (.neg (.k 32))
private noncomputable def _fqr5:FQ.R:=.eq (.v 0) (.k 16)
private noncomputable def _fqr6:FQ.R:=.le (.v 1) (.k 16)
private noncomputable def _fqr7:FQ.R:=.lt (.v 3) (.v 1)
private noncomputable def _fqr8:FQ.R:=.eq (.v 1) (.sub (.add (.mul 2 (.v 0)) (.v 2)) (.v 3))
private noncomputable def _fqr9:FQ.R:=.le (.sub (.v 0) (.v 1)) (.k 2)
private noncomputable def _fqr10:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 0)) (.v 5))) (.neg (.k 16))
private noncomputable def _fqr11:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def _fqr12:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def _fqr13:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def _fqr14:FQ.R:=.le (.mul 3 (.v 0)) (.sub (.add (.mul 2 (.v 2)) (.mul 3 (.v 1))) (.mul 4 (.v 3)))
private noncomputable def _fqr15:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def _fqr16:FQ.R:=.le (.sub (.v 1) (.v 2)) (.k 0)
private noncomputable def _fqr17:FQ.R:=.le (.mul 2 (.v 0)) (.v 1)
private noncomputable def _fqr18:FQ.R:=.eq (.v 0) (.mul 3 (.k 16))
private noncomputable def _fqr19:FQ.R:=.le (.sub (.v 1) (.v 2)) (.k 30)
private noncomputable def _fqr20:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def _fqr21:FQ.R:=.le (.add (.v 5) (.v 4)) (.k 1)
private noncomputable def _fqr22:FQ.R:=.le (.add (.mul 3 (.sub (.v 3) (.v 5))) (.v 2)) (.mul 2 (.sub (.mul 3 (.v 1)) (.mul 2 (.v 0))))
private noncomputable def _fqr23:FQ.R:=.lt (.add (.add (.mul 2 (.v 0)) (.v 1)) (.v 2)) (.mul 2 (.v 3))
private noncomputable def _fqr24:FQ.R:=.eq (.v 0) (.add (.v 4) (.v 3))
private noncomputable def _fqr25:FQ.R:=.le (.neg (.v 2)) (.v 5)
private noncomputable def _fqr26:FQ.R:=.eq (.v 5) (.add (.mul 2 (.v 4)) (.v 1))
private noncomputable def _fqr27:FQ.R:=.lt (.add (.mul 2 (.v 0)) (.mul 2 (.v 1))) (.sub (.add (.mul 2 (.v 2)) (.v 3)) (.v 4))
private noncomputable def _fqr28:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 3) (.v 4))
private noncomputable def _fqr29:FQ.R:=.le (.sub (.add (.v 2) (.v 6)) (.v 5)) (.add (.sub (.v 0) (.v 3)) (.v 1))
private noncomputable def _fqr30:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def _fqr31:FQ.R:=.lt (.add (.sub (.v 0) (.mul 2 (.v 1))) (.mul 2 (.add (.sub (.v 2) (.v 1)) (.v 3)))) (.add (.add (.sub (.v 4) (.mul 4 (.v 1))) (.mul 2 (.v 3))) (.mul 2 (.v 5)))
private noncomputable def _fqr32:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 5))) (.add (.v 0) (.mul 2 (.v 2)))
@[reducible] private noncomputable def _fqc0:List FQ.C:=[⟨[_fqr11,_fqr16,_fqr13,_fqr17],[2,1,1,1]⟩]
private theorem _fqk0:FQ.allOk 3 _fqc0=true:=by decide +kernel
@[reducible] private noncomputable def _fqc1:List FQ.C:=[⟨[_fqr5,_fqr6,_fqr1,_fqr7,_fqr8],[(-2),2,1,1,(-1)]⟩,⟨[_fqr11,_fqr12,_fqr13,_fqr14,_fqr15],[3,3,2,1,4]⟩]
private theorem _fqk1:FQ.allOk 4 _fqc1=true:=by decide +kernel
@[reducible] private noncomputable def _fqc2:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr4],[4,4,4,4,1]⟩,⟨[_fqr9,_fqr1,_fqr2,_fqr3,_fqr10],[4,4,4,4,1]⟩,⟨[_fqr18,_fqr19,_fqr15,_fqr13,_fqr20,_fqr21,_fqr22],[(-4),6,3,5,3,3,1]⟩,⟨[_fqr23,_fqr24,_fqr25,_fqr26],[1,(-2),1,1]⟩,⟨[_fqr31,_fqr32],[1,1]⟩]
private theorem _fqk2:FQ.allOk 6 _fqc2=true:=by decide +kernel
@[reducible] private noncomputable def _fqc3:List FQ.C:=[⟨[_fqr27,_fqr28,_fqr29,_fqr30],[1,1,2,2]⟩]
private theorem _fqk3:FQ.allOk 7 _fqc3=true:=by decide +kernel
end _FQCerts


set_option linter.all false

section UnitPointHigh1663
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
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk2 0 gap0 hv0 vi0 vw zax0)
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
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk1 0 g0x0 gap0 ha hw hwr)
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
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk2 1 gap0 hv0 vi0 vw zax0)
   ·linarith only[b0,gap0,hL,hc,he1u,hi,so,vi0,zax0,zax2]
  ·linarith
  ·rcases (show r-e≤6 ∨ 8≤r-e from by clear * - hp;omega) with gap0|gap0
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk2 0 gap0 hv0 vi0 vw zax0)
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
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk1 1 gap1 gap2 gap3 hs3 hv0)
       ·linarith only[b0,g0x0,gap0,gap3,hc,he1u,hi,hs3,so,wax0,wax2]
      ·linarith only[b0,g0x0,gap0,gap2,hc,he1u,hir,hs3,so,wax0,wax2]
    ·obtain ⟨va64,vw64,vr64⟩:=hv1 (by clear * - hi hvi gap0;omega)
     rcases (show r-e≤0 ∨ 2≤r-e from by clear * - hp;omega) with gap1|gap1
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk0 0 gap0 gap1 he1u hrv)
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
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk2 2 g0x0 gap0 ha he1u hv0 hvi hy3)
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
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitPointHigh1663

section UnitPEMoveD48
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private theorem charge4 {H G c:ℤ} (hH:16≤H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:4*H≤G):4*H≤c:=by
 obtain ⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:4≤m:=by by_contra! h;nlinarith only[h,hg,hH]
 have mm:4≤m-m%2:=by omega
 nlinarith only[mm,hH,hc]
private theorem bucket15 {H b t:ℤ} (hH:16≤H) (ht:H*b=4*t)
  (le:4*t≤15*H):4*t≤14*H∨4*t=15*H:=by
 by_cases hb:b≤14
 ·left;nlinarith only[hb,hH,ht]
 right
 nlinarith only[le,ht,hH,hb]
theorem MoveAt48.applyD48 {db dt:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (a48:MoveAt48 db dt kind n) (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4≤j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (a0:ℤ) (ra:Rate47 a0) (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0≤ Q) (val:ValidD50 t a0 (dSpec47 a0) P Q)
  (plus:0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B) (bcz:kind=.zero→bc=0)
  (range:Range43 t ((2^j:ℕ):ℤ)) (bc0:0≤bc) (bci:bc≤kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (hsp:t= -512→n.secondDenominator=0):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  (0< G→K-r+w<0→n.leading+2*G≤ K+2*w∨G+n.firstDenominator-n.crossPolynomial≤ K-r+w) →
  H∣G→H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  -H≤Λ→(b % 2=0→0≤Λ) →
  -2≤h→(G=0→4∣b→0≤h)→(4∣b → -1≤h) →
  (G=H→0<b→b % 4=1→0≤h) →
  (G=0→b= -1 → -1≤ h) →
  Blend47 a0 (G/H) n.secondDenominator b 0 S →
  (0<G→0<n.leading+2*G-w-r→0<G+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ ν:ℤ,0<ν ∧
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν % 2)≤Λ∧ν-2≤h∧(4≤ν→3≤h) ∧
    Blend47 a0 (G/H) n.secondDenominator b ν S) →
  ∀ρ:ℤ,0≤ρ→8*(K-2*db-dt)-4*(w+db)-34-31*δ≤ρ →
  5*(8*(K-2*db-dt)-4*(w+db)-34-31*δ)-40*(r-db-dt)+
  boost51 (8*(K-2*db-dt)-4*(w+db)-34-31*δ) dt≤3*ρ →
  0≤P.score (K-2*db-dt) (r-db-dt) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r₀ w₀ δ v G K₀ e hfar hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hhneg fresh hnear ρ qn qh bo
 rcases a48 with ⟨rfl,rfl⟩|⟨rfl,raw⟩|⟨rfl,d,B,m,htd,raw⟩
 ·simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
  have neg:0< G→K₀-r₀+w₀<0→n.leading+2*G≤ K₀+2*w₀∨2*G+r₀-δ≤2*K₀+2*w₀:=by
   intro gp neg
   rcases hfar gp neg with h|h
   ·exact Or.inl h
   right
   have low:2*n.crossPolynomial≤r₀+δ:=by
    unfold r₀ δ
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk2 3 ζ pr.D_eq pr.source_lower pr.second_factor)
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk3 0 ζ low h pr.first_denominator_nonneg)
  exact Point39.applyED47 pr j hj b Λ h c t bc V a0 ra S P pzero Q qp val range bc0 bci so hsp neg hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hhneg fresh hnear ρ qn ⟨qh,fun _ rise => by
   unfold boost51 at bo
   rw[if_pos (by omega)] at bo
   exact bo⟩
 ·obtain ⟨dK,dr,dw,de⟩:=raw.paid pr
  change K₀-2*db=_ at dK
  change r₀-db=_ at dr
  change w₀+db=_ at dw
  change e=0 at de
  have d0:δ=0:=raw.low
  have v0:v=0:=raw.three
  have g0:G=0:=raw.noG
  have i0:bc=0:=by change bc≤δ at bci;omega
  have h0:=hh0 g0
  rw[g0] at fresh hc
  rw[dK,dr,dw,g0,de,d0,v0,i0]
  have hzd:=pr.second_denominator_nonneg
  obtain ⟨hH,h16,_,_⟩:=H_properties j hj
  change 16≤ H at hH
  change 16∣H at h16
  have c0:c=0:=by simpa using hc
  have hX: -2*H≤ H*h:=by nlinarith only[hH,hh]
  have q:Point6435 0 0 0 0 0 0 0 H 0 c Λ (H*h):=
   ⟨hH,c0.ge,hL,hX,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide⟩
  have zz:=zeroED47 a0 (0-0+0) ra hH hzd hzdiv
   (by linarith only[hb,dK,dr,dw]) hL0 h0 (hhneg g0) fresh
  have v:=val.zero (b:=0) q range (by decide) (by decide) (by decide)
   (by decide) hzd hsp (Int.emod_eq_zero_of_dvd h16) (by decide) (by decide)
   (by decide) (by decide) zz 0 (by decide) (by norm_num)
  simp only[Weight.score,Weight.localPrice,pzero,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢
  linarith only[v,mul_nonneg qp qn]
 subst dt
 simp only[mul_zero,sub_zero,add_zero] at qh bo ⊢
 let r:=r₀-3*d+d%2
 let w:=w₀-d+d%2
 let K:=K₀-2*d
 let a:=n.leading-4*d+2*(d%2)
 have sh:=raw.normalize pr
 have v0:v=0:=raw.three
 have hb:H*b=4*(n.secondDenominator+K-r+w):=by
  unfold K r w
  linarith only[hb]
 obtain ⟨τρ,qn',qh',le⟩:=shiftPoint52 K r₀ w₀ δ d Q P.B P.C ρ
  (by have:=raw.pos;omega) plus.2.2 qn qh bo
 suffices hh:0≤P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)+Q*τρ by
  unfold Weight.score K r w at hh
  unfold Weight.score
  linarith only[le,hh]
 let spec:=dSpec47 a0
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ bc (if 0< G then e else 0):=by
  unfold Weight.score Weight.localPrice τ
  rw[pzero]
  ring
 rw[eq]
 obtain ⟨hH,h16,_,_⟩:=H_properties j hj
 obtain ⟨hc0,hGcase,hG2⟩:=charge_properties H G c hH pr.second_numerator_nonneg hGdiv hc
 have ⟨hr0,hK,hs⟩:=sh.basic pr.second_numerator_nonneg
 have he:e=0∨e=1:=pr.second_source_simple
 have hi:δ=0∨δ=1:=sh.low
 have hi':0≤δ:=by omega
 have hz:0≤n.secondDenominator:=pr.second_denominator_nonneg
 have hX: -2*H≤H*h:=by nlinarith only[hH,hh]
 have v1:v=1→False:=by omega
 have q:Point6435 K r w e v δ a H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,by clear * - he;omega,hi',by clear * - v0 hi;omega,hr0,sh.lead,hK,hs,
   fun h=> (v1 h).elim,fun _=> by have par:=sh.parity;clear * - par he hr0;omega,sh.parity⟩
 have so':4*v-3*δ+bc≤2*K-w:=raw.so pr bc bci bcz
 rcases hGcase with h0|hg
 ·obtain ⟨hw,gap,hn⟩:=sh.atZero h0
  rw[h0] at q fresh ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=zeroED47 a0 (K-r+w) ra hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) (hhneg h0) fresh
  have mod16:H%16=0:=Int.emod_eq_zero_of_dvd h16
  exact val.zero q range bc0 bci so' (sh.zero h0) hz hsp mod16 hw gap hn (fun h=> (v1 h).elim) zz τρ qn' qh'
 have gp:0<G:=by clear * - hH hg;omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear * - h gp<;>omega
 have hgh:H≤G:=by clear * - hH hg;omega
 have mg:1≤ G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul];exact hgh)
 have hm:=charge37 hH hGdiv hc hgh
 rw[ite_eq_left gp]
 have he':=sh.pos gp
 have ve44:v=1→e=1:=fun h=> (v1 h).elim
 have far:w≤ r→(2*G-δ≤ r∨2*G+a≤ w+r) →
   0≤P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e:=by
  intro hw ca
  have py:=far_parity6438 (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  have neg:K-r+w<0→a+2*G≤ K+2*w∨2*G+r-δ≤2*K+2*w:=by
   intro neg
   have eq:K-r+w=K₀-r₀+w₀:=by unfold K r w;ring
   rcases hfar gp (eq ▸ neg) with h|h
   ·left;unfold a K w;exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk2 4 ζ h)
   right
   linarith only[h,eq,sh.pay,sh.first,pr.first_denominator_nonneg]
  exact val.far q range bc0 bci so' he' ve44 hz h16 hgh hw ca py neg
   (farED47 ra hH (by linarith only[hb,zz]) fresh)
 by_cases hcG:n.secondNumerator≤n.crossPolynomial
 ·obtain ⟨h2g,hw⟩:=sh.atFar gp hcG
  exact add_nonneg (far hw (Or.inl h2g)) (mul_nonneg qp qn')
 have hLs:=(wall1_caseB_lt pr gp (lt_of_not_ge hcG)).2.2.2.1
 by_cases hLf:0<a+2*G-w-r
 ·have eq:n.leading+2*G-w₀-r₀=a+2*G-w-r:=by unfold a w r;ring
  rw[eq] at hnear
  obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have h3w:3*w≤2*r+3*δ-4*v:=by
   rw[v0,mul_zero,sub_zero]
   exact sh.atNear gp (lt_of_not_ge hcG) hkw
  have hwit:4*(a+2*G-w-r)≤H*ν∨4*G-2*(r+δ)≤H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=sh.first
   rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[sh.first,pr.first_denominator_nonneg,sh.pay,hMin]
  have hhL:0≤Λ:=hL0 (by rw[hb0];decide)
  have hhX: -H≤H*h:=by nlinarith only[hH,hh4 (by rw[hb0];exact dvd_zero 4)]
  have haG:G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   ·exact .inr (.inr ⟨by clear * - hs' hH;omega,by clear * - hs' hH;omega⟩)
  have nw:=nearCost hH hGdiv hg (edInfo47 ra mg (by omega) two) hb0 hν hwit hΛ hx hx4
  exact add_nonneg (val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h=> (v1 h).elim⟩ hhL hhX nw) (mul_nonneg qp qn')
 by_cases hw:w≤r
 ·exact add_nonneg (far hw (Or.inr (by clear * - hLf;omega))) (mul_nonneg qp qn')
 obtain ⟨hwr,h2r₀,h5⟩:=sh.atMain (hH.trans hgh) (lt_of_not_ge hcG) (le_of_not_gt hLf) (lt_of_not_ge hw)
 have h2r:w≤2*r+δ-4*v:=by rw[v0,mul_zero,sub_zero];exact h2r₀
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0≤K-r+w:=by clear * - hw' hK hi;omega
  have tm:=costMainMult37 hH ht hL0 hh4
  have bt:0≤b:=by by_contra! h';nlinarith only[ht,ht0,h',hH]
  have lp:=edInfo47 ra mg bt fresh
  have m2:2*H≤ G→spec.rest*H≤H*τ:=by
   intro mg
   have mt:2≤G/H:=(Int.le_ediv_iff_mul_le (by clear * - hH;omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H≤c:=by
   have m0:(G/H)%2≤1:=by clear * - hH;omega
   nlinarith only[hc,hH,m0]
  have hm':G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr (.inl hs'))
   ·exact .inr (.inr (.inr ⟨hs'.1,charge4 hH hGdiv hc hs'.1,ch⟩))
  refine val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _=> tm.1)
   (fun _=> tm.2.imp (fun le=> ⟨le,bucket15 hH ht le⟩) id)
   (fun hq=> mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) ?_ τρ qn' qh'.1
  intro hq seven
  have bg:7≤ b:=by by_contra! h';nlinarith only[ht,h',hH,seven]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=sevenED47 ra fresh hp b7.symm
   exact .inl ⟨by rw[←b7] at ht;omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8≤ b by omega])
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitPEMoveD48
