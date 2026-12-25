import ProximityPrize.SubmissionBinaryLower.G49Envelope
import ProximityPrize.SubmissionBinaryLower.Sphere51Row11
import ProximityPrize.SubmissionBinaryLower.G45256Big
import ProximityPrize.SubmissionBinaryLower.GZ47256Big
import ProximityPrize.SubmissionBinaryLower.G49256BigK4
import ProximityPrize.SubmissionBinaryLower.BlockG50512BigU0
set_option linter.all false







set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 11500000
section
set_option maxRecDepth 5000
open Point39
theorem Point39.validNet49256BigK0:Valid49 256 gSpec45 ⟨10336,14381,6473,7595,24700,474,746,0,0,0,29724,54273,23444,0,514⟩ 117:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ n0 n1
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  unfold Point39.Zero45 at cost
  clear hsp
  have zlo:256≤H:=by clear * - range;omega
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
  clear qn50
  have pos:10336*(K-r+w)≤10336*K+14381*r-6473*w-24700*e-29724*v+54273*i-23444*b:=by
   linarith
  have neg: -14381*(K-r+w)-24700≤10336*K+14381*r-6473*w-24700*e-29724*v+54273*i-23444*b:=by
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
  clear hstep
  unfold Point39.Far45 at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:256≤H:=by clear * - range;omega
  have hiH:H≤256:=by clear * - range;omega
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
   first | linarith | (by_cases ee:e=1<;>by_cases ii:i=1<;>by_cases vv:v=1<;>omega)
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
  have lo:256≤H:=by clear * - range;omega
  have hiH:H≤256:=by clear * - range;omega
  have hf:0≤10336*K+14381*r-6473*w-24700*e-29724*v+54273*i-23444*b:=by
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
  have rlo:256≤ H:=by clear * - range;omega
  have rhi:H≤256:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤498312*s+486396*a+4944*H-1482000*e+209808*v+1761444*i-908328*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-605124*a+498312*y+72036*H-889200*e-1070064*v+1953828*i-843984*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
   ·omega
   all_goals
    rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
  unfold y at cutW
  have cutY:0≤-7830*a+31372*y+3704*H-148200*e-54312*v+232614*i-109656*b:=by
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
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM5:0≤498312*s+486396*a+1752*H-1482000*e+209808*v+1761444*i-908328*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA4 ha with av|av|av|av|av<;>omega
    unfold s at cutUM5
    linarith
   ·have slopeW: -432*a+240*y+48*H-1116*i-1224≤36*ρ:=by unfold y;linarith
    have cutWZ6:0≤-605124*a+498312*y-2916*H-889200*e-1070064*v+1953828*i-843984*b+4212*ρ:=by
     clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
     clear_value y
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold y at cutWZ6
    linarith
   ·rcases h7 h u.1 with h7|h7
    ·have slopeW: -432*a+240*y+120*H-1116*i-1224≤36*ρ:=by unfold y;linarith
     have cutWZ7:0≤-605124*a+498312*y-10764*H-889200*e-1070064*v+1953828*i-843984*b+4212*ρ:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
      clear_value y
      rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
      ·omega
      all_goals
       rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
     unfold y at cutWZ7
     linarith
    ·have slopeW: -432*a+240*y+192*H-1116*i-1224≤36*ρ:=by unfold y;linarith
     have cutWZ8:0≤-605124*a+498312*y+8244*H-889200*e-1070064*v+1953828*i-843984*b+4212*ρ:=by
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
    have cutWZ11:0≤-605124*a+498312*y+936*H-889200*e-1070064*v+1953828*i-843984*b+4212*ρ:=by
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
theorem Point39.validSphere51row12:Valid51 256 gSpec45 ⟨338889714,492585748,206606500,267837190,831475257,16229035,27658623,2705174,0,0,999999998,1000000512,150130293,0,16565256⟩ 4598615:=by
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
  ·linarith only[hc,hi,hv0,hs,bi,rp,uu,vrw,tq,tl,tx,ty,ue]
  ·have rf0:=poleHeight51 qn50 pd hw tq (by clear * - hh;omega)
   have rf1:819-52*i≤ρ+20*w:=by clear * - hh hi hv0 hv1a rf0;omega
   linarith only[hh,hc,hL,hX,hv0,hr,bi,vre,vrw,tq,ty,ui,ue,rf0]
  ·linarith only[hh,hc,hL,hX,hv0,hr,bi,rb,uu,vrw,tq,ty,ui,ue]
  ·linarith only[hh,hc,hL,hX,hv0,hr,bi,rb,uu,vrw,tq,ty,ui,ue]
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
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv1a,hK,bi,so,rp,uv,hG,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv0,b0,so,rp,uu,hG,tq,ty,hcase,va0]
  ·linarith only[hh,hc,hL,hX,he1a,b0,so,rp,um,uv,hG,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,hv0,b0,so,rp,hG,va,tq,ty,hcase,va0]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he1a,hv1a,b0,so,rp,um,uv,hG,ty,hcase,px]
  ·have px: -9*H≤yT+L:=by clear * - hH hL tq ty parity;omega
   linarith only[hh,hc,hL,hX,he1a,hi,b0,rp,uu,hw,re,rh,iv,hcase,va0,px]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,rf,uu,uv,hw,va,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hG,hw,iv,tq,ty,hcase]
  ·linarith only[hh,hc,hL,hX,he1a,hi,bi,rp,rf,uu,uv,hw,va,tq,ty,hcase]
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
   ·linarith only[hh,hc,he1a,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hg,tm,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,b0,so,rp,um,uv,hkw,iv,hL0,hX0,hg,tm,ty,hcase]
   ·linarith only[hh,hc,he1a,hi,hv0,b0,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,b0,so,rp,um,uv,hkw,iv,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he1a,hi,hv0,b0,so,rp,uu,hs3,hg,tm,tl,tx,ty,hcase,va0]
   ·linarith only[hh,hc,he1a,b0,so,rp,um,uv,hkw,iv,hg,tm,tl,tx,ty,hcase]
   ·linarith only[hh,hc,he1a,hi,hv0,bi,rp,uu,hkw,vre,hML,hMX,hg,ty,hcase,ku,va0]
   ·have aux0:0≤r-e-2*v+2*i-2*u:=by clear * - uv ur hi vre um hp hv1a he1a hrv;first | omega | lia
    linarith only[hh,hc,hi,hv0,hs,bi,rp,uu,hkw,hg,tl,tx,ty,ku,ue]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he1a,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he1a,hi,bi,rp,uv,uk,hkw,hML,hMX,hg,cg,ty,hcase,ku,ue]
  ·have ty:=hY0 (by clear * - hH hg;omega)
   rcases hM with hcase|hcase
   ·linarith only[hh,he1a,hi,hv0,b0,so,rp,uu,hs3,hL0,hX0,hML,hg,cg,ty,hcase,va0]
   ·linarith only[hh,he1a,hi,bi,rp,uv,uk,hkw,hML,hMX,hg,cg,ty,hcase,ku,ue]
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
   ·linarith only[hh,hc,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,tq,ty,tl,va0]
   ·have aux0:0≤K-4*v+i-u-141:=by clear * - iv hv1 hi hg b0 so hwr hh hv1a he1a sv uv hp tq ua;first | omega | lia
    have aux1:0≤r+e-2*v-2*u-232:=by clear * - so b0 tq ua uv iv ha hwr src hv1a hv0 hi he1a he0 hv1 um hh hg hp;first | omega | lia
    linarith only[hh,hc,hL,hX,he1a,hi,hv0,bi,rp,uu,hg,tq,ty,aux0,aux1]
   ·linarith only[hh,hc,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,tq,ty,tl,tx,va0]
   ·have aux0:0≤K-2*v+i-167:=by clear * - hwr hh he1a so ext tq hg b0 iv;first | omega | lia
    have aux1:0≤K+e-3*v+i-u-167:=by clear * - ext uv hp hv0 hi he0 um iv hwr tq b0 so hh ua hg;first | omega | lia
    have aux2:0≤r-e+2*i-180:=by clear * - hwr so ua b0 hg ha hp uu tq hv0 hi he1a ext hh;first | omega | lia
    have aux3:0≤r+e-2*v-2*u-180:=by clear * - so hp iv ua hwr hg ext b0 um hi uv he0 tq hh;first | omega | lia
    linarith only[hh,hc,hL,he1a,hv0,bi,rp,hg,tq,ty,tx,aux0,aux1,aux2,aux3]
   ·have aux0:0≤K-3*v+i-214:=by clear * - hg hwr hh h2r va hv1 he1a hi iv tq hy3;first | omega | lia
    have aux1:0≤r+e-2*v-2*u-172:=by clear * - ua hy3 h2r va ha hg ru iv hv0 hi hwr um he1a he0 uv hh hp;first | omega | lia
    linarith only[hh,hc,hX,he1a,hv0,bi,rf,uu,ua,hwr,hg,tq,ty,tl,aux0,aux1]
   ·rcases h7 hg tq0 with ⟨tq,ty⟩|tq
    ·have aux0:0≤K-3*v+i-278:=by clear * - hv1 va tq hwr h2r hi iv he1a hy3 hg hh;first | omega | lia
     have aux1:0≤r+e-2*v-2*u-172:=by clear * - hy3 ha uv ua hv0 hwr h2r hi iv va hg he1a he0 hp ru um hh;first | omega | lia
     linarith only[hh,hc,hL,hX,he1a,hv0,bi,rf,uu,ua,hwr,hg,tq,ty,aux0,aux1]
    ·have ty:=ty0
     linarith only[hh,hc,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,tq,ty,va0]
  ·have ty:=hmt (by clear * - hg;omega)
   rcases hmt2 hg with limit|⟨limit,tl⟩|limit
   ·linarith only[hh,hL,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit,tl]
   ·have aux0:0≤K-2*v+i-363:=by clear * - hy3 iv hwr uv h2r limit hg hv1 hi uu hh;first | omega | lia
    have aux1:0≤r+e-2*v-2*u-342:=by clear * - ru ha ua hy3 h2r uv h5 iv hi hwr um hp hg he0 hh;first | omega | lia
    linarith only[hh,hL,hX,he1a,hv0,ha,bi,rf,hwr,h2r,hy3,hg,cg,ty,va0,aux0]
  ·have ty:=hmt (by clear * - hH hg;omega)
   rcases hmt3 hg with ⟨_,limit|limit⟩|⟨limit,tl,tx⟩|limit
   ·linarith only[hh,hL,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,hL,hX,he1a,hv0,ha,b0,so,rp,hwr,ext,hg,cg,ty,va0,limit]
   ·linarith only[hh,he1a,hi,b0,so,rp,hwr,hy3,ext,hg,cg,ty,va0,limit,tl,tx]
   ·linarith only[hh,hL,hX,he1a,hi,bi,rf,uv,hwr,h2r,hy3,hg,cg,ty,va0,limit]
  ·have ty:=hmt (by clear * - hH hg;omega)
   linarith only[hh,hL,hX,he1a,hi,b0,so,rp,hwr,hy,hy3,ext,hg,cg,ty,va0]
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
theorem branchNet49256Big {db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ}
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
  (hh:H=256) (b1:3072≤ degY) (cm:3584≤degY∨joint≤1250):
  GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree:=by
 have paid0:=all 256 ⟨10811,13906,6694,7288,24700,444,698,0,0,0,47456,51814,32357,0,501⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG45256Big.fee49
 simp only[Weight.score] at paid0
 have paid1:=all 256 ⟨21628,27775,13355,14674,49400,891,1435,0,0,0,54850,119137,59572,0,993⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validGZ47256Big.fee49
 simp only[Weight.score] at paid1
 have paid2:=all 256 ⟨10813,13918,6698,7274,24700,443,695,0,0,0,29760,18050,-7696,0,502⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG49256BigK4.fee49
 simp only[Weight.score] at paid2
 have paid3:=all 256 ⟨10336,14381,6473,7595,24700,474,746,0,0,0,29724,54273,23444,0,514⟩ 117 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validNet49256BigK0
 simp only[Weight.score] at paid3
 have paid4:=all 256 ⟨10308,14409,6461,7610,24700,476,748,0,0,0,29723,44862,14109,0,515⟩ 124 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG50256BigU0
 simp only[Weight.score] at paid4
 have paidS:=guard 256 ⟨338889714,492585748,206606500,267837190,831475257,16229035,27658623,2705174,0,0,999999998,1000000512,150130293,0,16565256⟩ 4598615 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row12
 simp only[Weight.score] at paidS
 have level:256≤ H:=by clear * - hh;omega
 have b0:4*zDen+512≤ degY:=by linarith only[minY,level]
 rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
 ·rw[max_eq_left cut] at hs41
  have q0:29323094016+12068*zDen+87835*degY+189824*nThree+129428*nOne≤21622*(degK-4*db-2*dt)+55624*(degU-db-dt)+26776*(degR-db)+207256*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level]
  have q1:14695635712+6285*zDen+43964*degY+54850*nThree+59572*nOne≤10814*(degK-4*db-2*dt)+27775*(degU-db-dt)+13355*(degR-db)+119137*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level]
  have q2:29302119424+11948*zDen+87815*degY+119040*nThree-30784*nOne≤21626*(degK-4*db-2*dt)+55672*(degU-db-dt)+26792*(degR-db)+72200*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level]
  have q3:7375874560+2800*zDen+21883*degY+29724*nThree+23444*nOne≤5168*(degK-4*db-2*dt)+14381*(degU-db-dt)+6473*(degR-db)+54273*nLow+117*back:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level]
  have q4:29509791744+11120*zDen+87509*degY+118892*nThree+56436*nOne≤20616*(degK-4*db-2*dt)+57636*(degU-db-dt)+25844*(degR-db)+179448*nLow+496*back:=by
   linarith only[hk,hc,hl,hi,paid4,hs41,level]
  have qs:995008855800832+419735724*zDen+2959096443*degY+5507886704*db+3178746168*dt+1070339152*δ+3999999992*nThree+600521172*nOne≤677779428*degK+1970342992*degU+826426000*degR+4000002048*nLow+18394460*back:=by
   linarith only[hk,hc,hl,hi,hx,paidS,hs41,level]
  have sharp:3584≤degY∨249033182980402+105097989*zDen+739200043*degY+1379994603*db+794929900*dt+264696281*δ+999999998*nThree+150239231*nOne≤169875740*degK+491732476*degU+208759167*degR+1000000512*nLow+4569257*back:=by
   rcases cm with far|cm
   ·exact .inl far
   right
   have paid2S:=guard 256 ⟨339751480,491732476,208759167,268159257,831483752,17840543,27674715,2685599,0,0,999999998,1000000512,150239231,813206743,16600414⟩ 4569257 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row11
   simp only[Weight.score] at paid2S
   linarith only[hk,hc,hl,hi,hx,paid2S,hs41,level,cm]
  exact .c12m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs) (by exact_mod_cast sharp)
 ·rw[max_eq_right cut] at hs41
  have q0:29323094016-36028*zDen+87835*degY+189824*nThree+129428*nOne≤33646*(degK-4*db-2*dt)+31576*(degU-db-dt)+2728*(degR-db)+207256*nLow:=by
   linarith only[hk,hc,hl,hi,paid0,hs41,level]
  have q1:14695635712-17547*zDen+43964*degY+54850*nThree+59572*nOne≤16772*(degK-4*db-2*dt)+15859*(degU-db-dt)+1439*(degR-db)+119137*nLow:=by
   linarith only[hk,hc,hl,hi,paid1,hs41,level]
  have q2:29302119424-36244*zDen+87815*degY+119040*nThree-30784*nOne≤33674*(degK-4*db-2*dt)+31576*(degU-db-dt)+2696*(degR-db)+72200*nLow:=by
   linarith only[hk,hc,hl,hi,paid2,hs41,level]
  have q3:7375874560-9536*zDen+21883*degY+29724*nThree+23444*nOne≤8252*(degK-4*db-2*dt)+8213*(degU-db-dt)+305*(degR-db)+54273*nLow+117*back:=by
   linarith only[hk,hc,hl,hi,paid3,hs41,level]
  have q4:29509791744-38320*zDen+87509*degY+118892*nThree+56436*nOne≤32976*(degK-4*db-2*dt)+32916*(degU-db-dt)+1124*(degR-db)+179448*nLow+496*back:=by
   linarith only[hk,hc,hl,hi,paid4,hs41,level]
  have qs:995008855800832-1170528852*zDen+2959096443*degY+5507886704*db+3178746168*dt+1070339152*δ+3999999992*nThree+600521172*nOne≤1075345572*degK+1175210704*degU+31293712*degR+4000002048*nLow+18394460*back:=by
   linarith only[hk,hc,hl,hi,hx,paidS,hs41,level]
  have sharp:3584≤degY∨249033182980402-293311947*zDen+739200043*degY+1379994603*db+794929900*dt+264696281*δ+999999998*nThree+150239231*nOne≤269478224*degK+292527508*degU+9554199*degR+1000000512*nLow+4569257*back:=by
   rcases cm with far|cm
   ·exact .inl far
   right
   have paid2S:=guard 256 ⟨339751480,491732476,208759167,268159257,831483752,17840543,27674715,2685599,0,0,999999998,1000000512,150239231,813206743,16600414⟩ 4569257 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row11
   simp only[Weight.score] at paid2S
   linarith only[hk,hc,hl,hi,hx,paid2S,hs41,level,cm]
  exact .c12m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast cut) (by exact_mod_cast q0) (by exact_mod_cast q1) (by exact_mod_cast q2) (by exact_mod_cast q3) (by exact_mod_cast q4) (by exact_mod_cast qs) (by exact_mod_cast sharp)
