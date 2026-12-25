import ProximityPrize.SubmissionBinaryLower.Sphere51Row13
import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.G48128MidK2
import ProximityPrize.SubmissionBinaryLower.G48128MidK5
import ProximityPrize.SubmissionBinaryLower.G49128MidK5
import ProximityPrize.SubmissionBinaryLower.BlockG50128MidU0
set_option linter.all false






set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 11500000
section
set_option maxRecDepth 5000
open Point39
theorem Point39.validNet49128MidK0:Valid49 128 gSpec45 ⟨10445,14272,6542,7614,24700,596,742,0,0,0,29724,54278,23449,26066,518⟩ 117:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ n0 n1
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  unfold Point39.Zero45 at cost
  clear hsp
  have zlo:128≤H:=by clear * - range;omega
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
  clear qn50
  have pos:10445*(K-r+w)≤10445*K+14272*r-6542*w-24700*e-29724*v+54278*i-23449*b:=by
   linarith
  have neg: -14272*(K-r+w)-24700≤10445*K+14272*r-6542*w-24700*e-29724*v+54278*i-23449*b:=by
   by_cases vv:v=1
   ·have:=hv3 vv
    linarith
   by_cases ii:i=1
   ·have:=src ii
    linarith
   have ii0:=show i=0 by omega
   have vv0:=show v=0 by omega
   linarith
  rcases cost with h|h|h|h|h
  all_goals linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  unfold Point39.Far45 at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:128≤H:=by clear * - range;omega
  have hiH:H≤128:=by clear * - range;omega
  rcases hY with hY|hY|hY|hY|hY<;>rcases hcase with h|h
  ·first | linarith | omega
  ·first | linarith | omega
  ·first | linarith | omega
  ·have hR:11*H+6*v-6*i+2*b+8*v≤10*r:=by linarith
   have hW:6*w≤4*r+H+6*i-2*b-8*v:=by linarith
   have hvv:v+i≤ e:=by
    clear * - src sv hi he hv
    by_cases vv:v=1
    ·have:=sv vv;omega
    by_cases ii:i=1
    ·have:=src ii;omega
    omega
   have rd:141≤ r:=by omega
   rcases (show r=141∨r=142∨r=143∨144≤ r by omega) with rr|rr|rr|rr
   all_goals
    by_cases ii:i=1
    ·by_cases bb:b=1<;>omega
    by_cases vv:v=1
    ·omega
    by_cases ee:e=1
    all_goals
     first | linarith | omega
  ·first | linarith | omega
  ·rcases parity with pa|pa|pa<;>first | linarith | omega
  all_goals first | linarith | omega
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,gSpec45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:128≤H:=by clear * - range;omega
  have hiH:H≤128:=by clear * - range;omega
  have hf:0≤10445*K+14272*r-6542*w+1366*e-29724*v+54278*i-23449*b:=by
   clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r≤1
   ·by_cases rr:r=1
    ·have:=hw1 rr
     omega
    omega
   by_cases odd:e=1
   ·have ge:3≤ r:=by omega
    by_cases vv:v=1
    ·have nop:i=0∧b=0:=by omega
     by_cases sm3:r=3
     ·have wd:w≤0:=by omega
      linarith
     have ge5:5≤ r:=by omega
     linarith
    have vv0:v=0:=by omega
    linarith
   have even:e=0:=by omega
   first | linarith | omega
  rcases hG with h|h|h
  ·have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   ·rcases hM with hm|hm<;>first | linarith | omega
   ·rcases hM with hm|hm<;>first | linarith | omega
   ·have wr:3*w≤2*r+3*i-4*v-b:=by linarith
    have ve:i+v≤ e:=by
     have vp:=hv3.2
     clear * - hi hv he vp src
     by_cases h:v=1
     ·have:=vp h;omega
     by_cases h:i=1
     ·have:=src h;omega
     omega
    have rh:H≤2*(r+i):=by
     rcases hM with hm|hm
     ·linarith
     ·linarith
    have ev:H+2*e≤2*r+4*i:=by
     obtain ⟨l,hl⟩:=hv3.1
     clear * - hl hp rh he hi
     omega
    linarith
   ·linarith
  ·have hY:=hY0 (by clear * - h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    first | linarith | omega
   ·first | linarith | omega
   ·have hh:=hhi big
    first | linarith | omega
   ·first | linarith | omega
  ·have hY:=hY0 (by clear * - h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    first | linarith | omega
   ·first | linarith | omega
   ·have hh:=hhi big
    first | linarith | omega
   ·first | linarith | omega
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ n0 n1
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Main,gSpec45] at hmt ht
  have rlo:128≤ H:=by clear * - range;omega
  have rhi:H≤128:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤500448*s+482124*a+3720*H+81960*e+218352*v+1755336*i-906492*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-611532*a+500448*y+69525*H+49176*e-1070064*v+1954008*i-844164*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0≤-7917*a+31183*y+3920*H+8196*e-53004*v+231663*i-109359*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold y at cutY
  rcases hmc with h|h|h|h
  ·obtain u|u|u|u|u|u|u|u:=ht h
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+4-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM1:0≤500448*s+482124*a-3621*H+81960*e+218352*v+1755336*i-906492*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold s at cutUM1
    linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM3:0≤500448*s+482124*a-4239*H+81960*e+218352*v+1755336*i-906492*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold s at cutUM3
    linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM5:0≤500448*s+482124*a-4857*H+81960*e+218352*v+1755336*i-906492*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold s at cutUM5
    linarith
   ·have modH:(y+256)%3=0:=by clear * - yi h range;omega
    have slopeW: -432*a+240*y+48*H-1116*i-1224≤36*ρ:=by unfold y;linarith
    have cutWM1Z6:0≤-611532*a+500448*y-6834*H+49176*e-1070064*v+1954008*i-844164*b+4212*ρ:=by
     clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH slopeW n0 rlo rhi
     clear_value y
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold y at cutWM1Z6
    linarith
   ·rcases h7 h u.1 with h7|h7
    ·have modH:(y+256)%3=0:=by clear * - yi h range;omega
     have slopeW: -432*a+240*y+120*H-1116*i-1224≤36*ρ:=by unfold y;linarith
     have cutWM1Z7:0≤-611532*a+500448*y-14133*H+49176*e-1070064*v+1954008*i-844164*b+4212*ρ:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH slopeW n0 rlo rhi
      clear_value y
      rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
      ·omega
      all_goals
       rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
     unfold y at cutWM1Z7
     linarith
    ·have slopeW: -432*a+240*y+192*H-1116*i-1224≤36*ρ:=by unfold y;linarith
     have cutWZ8:0≤-611532*a+500448*y+5280*H+49176*e-1070064*v+1954008*i-844164*b+4212*ρ:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
      clear_value y
      rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
      ·omega
      all_goals
       rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
     unfold y at cutWZ8
     linarith
  ·have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   ·linarith
   ·linarith
   ·have slopeW: -432*a+240*y+24*H-1116*i-1224≤36*ρ:=by unfold y;linarith
    have cutWZ11:0≤-611532*a+500448*y+1767*H+49176*e-1070064*v+1954008*i-844164*b+4212*ρ:=by
     clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
     clear_value y
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold y at cutWZ11
    linarith
  ·have vm:=hmt (by linarith)
   rcases hmt3 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   by_cases lg:G≤5*H
   all_goals linarith
end
section
set_option maxRecDepth 7200
open Point39
theorem Point39.validSphere51row5:Valid51 128 gSpec45 ⟨282762403,401707232,171497953,222393622,649601432,14225785,23208024,1895596,0,0,823199105,1000000512,306588210,788331107,13763874⟩ 3786466:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
  obtain ⟨ui,ue⟩:=poleZero51 qn50 pd src hv3
  unfold Point39.Zero45 at cost
  rcases cost with ⟨tq,tl,tx,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,ty⟩
  ·linarith only[hc,hi,hv0,bi,so,rp,vre,vrw,tq,tl,tx,ty,ue]
  ·have rf0:=poleHeight51 qn50 pd hw tq (by clear * - hh;omega)
   have rf1:392-51*i≤ρ+20*w:=by clear * - hh hi hv0 hv1a rf0;omega
   linarith only[hh,hc,hL,hX,hv0,hr,bi,hw,vrw,tq,ty,ui,ue,rf1]
  ·linarith only[hh,hc,hL,hX,hv0,hr,bi,rb,hw,vrw,tq,ty,ui,ue]
  ·linarith only[hh,hc,hL,hX,hv0,hr,bi,rb,hw,vrw,tq,ty,ui,ue]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,uv,uk,vk,vw,tq,ty]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  obtain ⟨va,re,rG,rh⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  have iv:i+v≤e:=by clear * - src sv hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have rb2:=polePositive51 pd (by clear * - hH rh he0;omega)
  unfold Point39.Far45 at hY
  rcases hY with ⟨tq,ty⟩|⟨tq,ty⟩|⟨tq,tu,ty⟩|⟨tq,tu,ty⟩|⟨tq,ty⟩<;>rcases hcase with hcase|hcase
  ·linarith only[hh,hc,hL,hX,hi,bi,so,rp,uu,uv,uk,hG,iv,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he0,hi,hv0,bi,so,rp,hG,va,tq,ty,hcase,va0]
  ·linarith only[hh,hc,hL,hX,he0,hi,bi,so,rp,uv,hG,iv,tq,ty,hcase]
  ·have aux0:0≤K-2*v+i-u-58:=by clear * - b0 hv1a hv0 hp so hh ua um uv hG tq hcase iv he1a;first | omega | lia
   linarith only[hh,hc,hL,hX,he0,hi,hv0,bi,rp,uu,hG,tq,ty,hcase,va0,aux0]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,hi,bi,so,rp,um,uv,hG,iv,ty,hcase,px]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he0,hi,bi,so,rp,hG,hw,va,iv,hcase,va0,px]
  ·linarith only[hh,hc,hL,hX,hi,hv1a,bi,rf,uv,hG,hw,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,hi,hv1a,bi,rp,rf,uu,hw,iv,tq,ty,hcase,va0]
  ·linarith only[hh,hc,hL,hX,hi,hv1a,bi,rf,uv,hG,hw,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,hi,hv1a,bi,rp,rf,uu,hw,iv,tq,ty,hcase,va0]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  simp only[Near,gSpec45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨vre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  have iv:i+v≤e:=by have vx:=hv3.2;clear * - src vx hi hv0 hv1a he0;by_cases u0:i=1<;>by_cases v0:v=1<;>omega
  have ku:e+2*v≤K+i:=by clear * - hkw hs3 hp he0 he1a hv0 hi hv1a hrv hr;omega
  rcases hG with hg | ⟨hg,cg⟩ | ⟨hg,cg⟩
  ·rcases hY1 hg with ⟨tm,ty⟩|⟨tm,tl,tx,ty⟩|⟨tm,tl,tx,ty⟩|⟨tl,tx,ty⟩<;>rcases hM with hcase|hcase
   ·linarith only[hh,hc,he0,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hg,tm,ty,hcase,va0]
   ·linarith only[hh,hc,he0,hi,bi,so,rp,uv,hkw,iv,hL0,hX0,hg,tm,ty,hcase]
   ·linarith only[hh,hc,he0,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he0,hi,bi,so,rp,uv,hkw,iv,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he0,hi,hv0,bi,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he0,hi,bi,so,rp,uv,hkw,iv,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he0,hi,hv0,hr,bi,rp,uu,hs3,hML,hMX,hg,ty,hcase,ku,va0]
   ·linarith only[hh,hc,he0,hi,hr,bi,so,rp,ur,hkw,hrv,hg,tl,tx,ty]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he0,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he0,hi,hr,bi,so,rp,ur,hkw,hrv,hML,hMX,hg,cg,ty,hcase]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he0,hi,hv0,bi,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he0,hi,hr,bi,so,rp,ur,hkw,hrv,hML,hMX,hg,cg,ty,hcase]
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 u ρ paid
  have qn50:=q
  have pd:=paid
  obtain ⟨uu,um,uv,ua,uk,ur,va0,ue⟩:=poleFacts51 q paid
  rcases q with ⟨hH,hc,hL,hX,⟨he0,he1a⟩,hi,⟨hv0,hv1a⟩,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases paid with ⟨rp,rf,rb,rl,ru⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  have hh:=range
  simp only[Main,gSpec45] at hmt ht
  obtain ⟨hs0,hy,hya,py,hy3,ext,vv,sy,yi,iv⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 (2*K-w+3*i-4*v-b) (3*r-2*G) rfl rfl
  have va:v≤a:=by clear * - va0 uu;omega
  rcases hmc with hg|⟨hg,cg⟩|⟨hg,cg⟩|⟨hg,cg,cg2⟩
  ·rcases ht hg with ⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty⟩|⟨tq,ty⟩|⟨tq,tl,tx,ty⟩|⟨tq,tx,ty⟩|⟨tq,tl,ty,_⟩|⟨tq0,ty0⟩
   ·linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   ·linarith only[tq,hg,hH,ha,so,hwr,h2r,hw,hv0,hv1a,b0]
   ·linarith only[hh,hc,hX,hv0,b0,so,rp,ua,hw,hwr,ext,iv,hg,tq,ty,tl]
   ·have aux0:0≤K-2*v+i-71:=by clear * - he1a so iv tq hwr ext hg hh b0;first | omega | lia
    have aux1:0≤r-e+2*i-116:=by clear * - ua hg so b0 ha hwr hp uu hv0 tq hi he1a ext hh;first | omega | lia
    have aux2:0≤r+e-2*v-2*u-116:=by clear * - uv so b0 um iv hp ua tq hg hi he0 ext hh hwr;first | omega | lia
    linarith only[hh,hc,hL,hX,he0,hv0,bi,rp,iv,hg,tq,ty,aux0,aux1,aux2]
   ·linarith only[hh,hc,he0,hi,hv0,b0,so,rp,ua,hwr,ext,hg,tq,ty,tl,tx]
   ·have aux1:0≤r-w-v+2*i+76:=by clear * - b0 hv0 hi ext iv tq hwr so hg hh;first | omega | lia
    have aux2:0≤r+w-v-3*u-256:=by clear * - hwr va ua hg uv hh;first | omega | lia
    have aux3:0≤K-v+2*i-b-84:=by clear * - so bi tq hg hwr hv0 ha hi hh;first | omega | lia
    linarith only[hh,hc,hL,he0,ha,rp,hwr,iv,va,hg,tq,ty,tx,aux1,aux2,aux3]
   ·have aux0:0≤K-2*v+i-107:=by clear * - he1a hi hg hh h2r tq hv1 hwr hy3 iv;first | omega | lia
    have aux1:0≤r-e+2*i-86:=by clear * - ha hy3 hp hi he1a hh hg;first | omega | lia
    have aux2:0≤r+e-2*v-2*u-86:=by clear * - hp um hwr iv ha hi ru h2r ua h5 he0 hh uv hg hy3;first | omega | lia
    linarith only[hh,hc,hX,he0,hv0,bi,rf,uu,hg,tq,ty,tl,aux0,aux1,aux2]
   ·rcases h7 hg tq0 with ⟨tq,ty⟩|tq
    ·have aux0:0≤K-2*v+i-139:=by clear * - tq he1a iv hi hh h2r hwr hv1 hg hy3;first | omega | lia
     have aux1:0≤r-e+2*i-86:=by clear * - ha hg hy3 hi he1a hp hh;first | omega | lia
     have aux2:0≤r+e-2*v-2*u-86:=by clear * - um h2r uv hg hwr h5 iv ua ru ha hp hi hy3 he0 hh;first | omega | lia
     linarith only[hh,hc,hL,hX,he0,hv0,bi,rf,uu,hg,tq,ty,aux0,aux1,aux2]
    ·have ty:=ty0
     linarith only[hh,hc,hL,hX,hi,bi,rf,uv,hwr,h2r,hy3,iv,hg,tq,ty,va0]
  ·have ty:=hmt (by clear * - hg;omega)
   rcases hmt2 hg with limit|⟨limit,tl⟩|limit
   ·linarith only[hh,hL,hX,he0,hi,hv0,b0,so,rp,ua,hwr,ext,hg,cg,ty,limit]
   ·linarith only[hh,hX,he0,hi,hv0,b0,so,rp,ua,hwr,ext,hg,cg,ty,limit,tl]
   ·have aux1:0≤r+e-2*v-2*u-172:=by clear * - va hy3 ha hv0 ru hi h2r uv ua hwr h5 hg hp he1a iv um he0 hh;first | omega | lia
    have aux2:0≤r-w-3*v+i+170:=by clear * - hv1 hg hp hwr h2r hv1a h5 iv hi he1a hh hy3;first | omega | lia
    linarith only[hh,hL,hX,he1a,hi,hv0,bi,rf,uu,hg,cg,ty,limit,aux1,aux2]
  ·have ty:=hmt (by clear * - hH hg;omega)
   rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
   ·linarith only[hh,hL,hX,he0,hi,hv0,b0,so,rp,ua,hwr,ext,hg,cg,ty,limit]
   ·linarith only[hh,hL,hX,he0,hi,hv0,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,he0,hi,bi,so,rp,ua,hy,hy3,ext,hg,cg,ty,limit,tl,tx]
   ·linarith only[hh,hL,hX,hi,bi,rf,uv,hwr,h2r,hy3,iv,hg,cg,ty,va0,limit]
  ·have ty:=hmt (by clear * - hH hg;omega)
   linarith only[hh,hL,hX,he0,hi,hv0,bi,so,rp,ua,h2r,hy,ext,hg,cg,ty]
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
theorem branchNet49128Mid {db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hi:low≤nLow)
  (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
   Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back)
  (hx:4*xT≤8*zDen+degY)
  (guard: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
   Valid51 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (degU-db-dt-δ) (524288+zDen-degR+db-δ) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*(back+4*δ+8*dt))
  (minY:4*zDen+2*H≤ degY)
  (hh:H=128) (b1:degY≤4352) (cm:100*joint≤43000+59*degY) (newcm:2*joint≤680+degY):
  GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all 128 ⟨11032,13699,6800,7274,24700,556,742,0,0,0,29516,38505,20673,29517,481⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48128MidK2.fee49
 simp only[Weight.score] at paid0
 have paid1:=all 128 ⟨108893,138138,67659,72809,247000,5283,6618,0,0,0,494000,647170,323570,317463,5151⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG48128MidK5.fee49
 simp only[Weight.score] at paid1
 have paid2:=all 128 ⟨1089024,1380981,673286,738340,2470000,59232,71868,0,0,0,2965969,3736343,889691,2672516,50097⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG49128MidK5.fee49
 simp only[Weight.score] at paid2
 have paid3:=all 128 ⟨10445,14272,6542,7614,24700,596,742,0,0,0,29724,54278,23449,26066,518⟩ 117 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validNet49128MidK0
 simp only[Weight.score] at paid3
 have paid4:=all 128 ⟨104101,142900,65314,76370,247000,5961,7429,0,0,0,297211,461251,179414,260272,5184⟩ 1234 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG50128MidU0
 simp only[Weight.score] at paid4
 have paidS:=guard 128 ⟨282762403,401707232,171497953,222393622,649601432,14225785,23208024,1895596,0,0,823199105,1000000512,306588210,788331107,13763874⟩ 3786466 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row5
 simp only[Weight.score] at paidS
 have level:128≤ H:=by clear * - hh;omega
 have b0:4*zDen+256≤ degY:=by linarith only[minY,level]
 rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
 ·rw[max_eq_left cut] at hs41
  have q0:184155799450+85425*zDen+115518*degY+737900*nThree+516825*nOne≤137900*(degK-4*db-2*dt)+342475*(degU-db-dt)+170000*(degR-db)+962625*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:7351002479800+2701400*zDen+3133333*degY+49400000*nThree+32357000*nOne≤5444650*(degK-4*db-2*dt)+13813800*(degU-db-dt)+6765900*(degR-db)+64717000*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:73895858951200+30035700*zDen+61539831*degY+296596900*nThree+88969100*nOne≤54451200*(degK-4*db-2*dt)+138098100*(degU-db-dt)+67328600*(degR-db)+373634300*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  have q3:370535376200+134100*zDen+322628*degY+1486200*nThree+1172450*nOne≤261125*(degK-4*db-2*dt)+713600*(degU-db-dt)+327100*(degR-db)+2713900*nLow+5850*back:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level,cm]
  have q4:7417225494400+2685900*zDen+6473327*degY+29721100*nThree+17941400*nOne≤5205050*(degK-4*db-2*dt)+14290000*(degU-db-dt)+6531400*(degR-db)+46125100*nLow+123400*back:=by
   linarith only[hk,hc,hl,hi,paid4,hs41,level,cm]
  have qs:824990256497168+347332976*zDen+716580779*degY+4554919964*db+2616711628*dt+860253660*δ+3292796420*nThree+1226352840*nOne≤565524806*degK+1606828928*degU+685991812*degR+4000002048*nLow+15145864*back:=by
   linarith only[hk,hc,hl,hi,hx,paidS,hs41,level,newcm]
  exact .c5m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs)
 ·rw[max_eq_right cut] at hs41
  have q0:184155799450-203175*zDen+115518*degY+737900*nThree+516825*nOne≤210050*(degK-4*db-2*dt)+198175*(degU-db-dt)+25700*(degR-db)+962625*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level,cm]
  have q1:7351002479800-9661000*zDen+3133333*degY+49400000*nThree+32357000*nOne≤8535250*(degK-4*db-2*dt)+7632600*(degU-db-dt)+584700*(degR-db)+64717000*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level,cm]
  have q2:73895858951200-90197100*zDen+61539831*degY+296596900*nThree+88969100*nOne≤84509400*(degK-4*db-2*dt)+77981700*(degU-db-dt)+7212200*(degR-db)+373634300*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level,cm]
  have q3:370535376200-487500*zDen+322628*degY+1486200*nThree+1172450*nOne≤416525*(degK-4*db-2*dt)+402800*(degU-db-dt)+16300*(degR-db)+2713900*nLow+5850*back:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level,cm]
  have q4:7417225494400-9755700*zDen+6473327*degY+29721100*nThree+17941400*nOne≤8315450*(degK-4*db-2*dt)+8069200*(degU-db-dt)+310600*(degR-db)+46125100*nLow+123400*back:=by
   linarith only[hk,hc,hl,hi,paid4,hs41,level,cm]
  have qs:824990256497168-973998928*zDen+716580779*degY+4554919964*db+2616711628*dt+860253660*δ+3292796420*nThree+1226352840*nOne≤895857782*degK+946162976*degU+25325860*degR+4000002048*nLow+15145864*back:=by
   linarith only[hk,hc,hl,hi,hx,paidS,hs41,level,newcm]
  exact .c5m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs)
