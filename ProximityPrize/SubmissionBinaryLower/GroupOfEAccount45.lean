import ProximityPrize.SubmissionBinaryLower.BlockQ50High64Big
import ProximityPrize.SubmissionBinaryLower.BlockQ50High256Big
import ProximityPrize.SubmissionBinaryLower.BlockQ50Aux512One
import ProximityPrize.SubmissionBinaryLower.GroupOfEBook45
import ProximityPrize.SubmissionBinaryLower.BlockPE50High256ThreeR0
import ProximityPrize.SubmissionBinaryLower.PE49High256FiveR1
import ProximityPrize.SubmissionBinaryLower.PE49Flat256FiveR0
import ProximityPrize.SubmissionBinaryLower.PE49High128BigR0
import ProximityPrize.SubmissionBinaryLower.BlockPE50Flat64BigR0
import ProximityPrize.SubmissionBinaryLower.BlockPE50Aux256BigR0
import ProximityPrize.SubmissionBinaryLower.PE49Aux64MidR0
import ProximityPrize.SubmissionBinaryLower.PE49Aux128MidR1
import ProximityPrize.SubmissionBinaryLower.PE49Aux256ThreeR0
import ProximityPrize.SubmissionBinaryLower.BlockPE50Flat512TwoR0
import ProximityPrize.SubmissionBinaryLower.PE49Flat256OneR0
set_option linter.all false

















set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open Point39
section
theorem Point39.validQ50High512One:ValidD50 (-512) 3 (dSpec47 3) ⟨110740,136741,70849,71150,247000,10675,4512,3836,0,0,91976,453655,116796,494000,499⟩ 3606:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  norm_num[ZeroED47,oneED47] at cost
  clear hsp
  have zlo:512≤H:=by clear * - range;omega
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
  clear qn50
  have repay:139588*(K-r+w)-122604≤110740*K+136741*r-70849*w-247000*e-91976*v+453655*i-116796*b+3606*ρ:=by
   linarith
  have pos:110740*(K-r+w)≤110740*K+136741*r-70849*w-247000*e-91976*v+453655*i-116796*b:=by
   linarith
  have neg: -136741*(K-r+w)-247000≤110740*K+136741*r-70849*w-247000*e-91976*v+453655*i-116796*b:=by
   linarith
  have negE:(K-r+w)%2=0 → -136741*(K-r+w)≤110740*K+136741*r-70849*w-247000*e-91976*v+453655*i-116796*b:=by
   intro tm
   have hk:e+2*v-i≤K:=by
    clear * - vk tm hi hv hp he so b0 hn hv3 src
    by_cases h:v=1
    ·have:=hv3 h;omega
    by_cases h:i=1
    ·have:=src h;omega
    omega
   have hu:e-i≤K+w:=by clear * - tm hp he vw src hi hv;omega
   linarith
  rcases cost with h|h|h|h|h|h
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·linarith
  ·linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·by_cases eq:4*(K-r+w)= -2*H
   ·have bg:=negE (by clear * - eq mod16;omega)
    linarith
   have more:4*(K-r+w)≤ -2*H-4:=by clear * - h eq mod16;omega
   linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  norm_num[FarED47] at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:512≤H:=by clear * - range;omega
  have hiH:H≤512:=by clear * - range;omega
  rcases hY with hY|hY
  ·have hq:=hfar (by clear * - hH hY;omega)
   rcases hq with xf|xf<;>rcases hcase with h|h <;>
    linarith
  rcases hcase with h|h
  ·linarith
  ·rcases parity with pa|pa|pa<;>linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,dSpec47] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:512≤H:=by clear * - range;omega
  have hiH:H≤512:=by clear * - range;omega
  have hf:0≤110740*K+136741*r-70849*w+247000*e-91976*v+453655*i-116796*b:=by
   clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r≤1
   ·by_cases rr:r=1
    ·have:=hw1 rr
     omega
    omega
   by_cases odd:e=1
   ·have ge:3≤ r:=by omega
    linarith
   have even:e=0:=by omega
   linarith
  rcases hG with h|h|h
  ·have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   ·rcases hM with hm|hm<;>linarith
   ·rcases hM with hm|hm<;>linarith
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
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
  ·have hY:=hY0 (by clear * - h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
  refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤3606) qn)
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Main,dSpec47] at hmt ht
  have rlo:512≤ H:=by clear * - range;omega
  have rhi:H≤512:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤5148840*s+4551180*a+15060*H+14820000*e+15076800*v+11772780*i-1858920*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-6537204*a+5148840*y+14244*H+8892000*e-3311136*v+16331580*i-4204656*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0≤-92874*a+304440*y+80424*H+1482000*e+777024*v+1725270*i-368556*b:=by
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
   ·have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM5:0≤5148840*s+4551180*a-3960*H+14820000*e+15076800*v+11772780*i-1858920*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>omega
     rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
    unfold s at cutUM5
    linarith
   ·linarith
   ·rcases h7 h u.1 with h7|h7
    ·linarith
    ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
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
theorem Point39.validQ50High512Two:ValidD50 (-512) 3 (dSpec47 3) ⟨55799,67812,38613,32390,123500,6916,1332,2550,0,0,82718,223281,63757,247000,232⟩ 1513:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  norm_num[ZeroED47,oneED47] at cost
  clear hsp
  have zlo:512≤H:=by clear * - range;omega
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
  clear qn50
  have repay:67903*(K-r+w)-51442≤55799*K+67812*r-38613*w-123500*e-82718*v+223281*i-63757*b+1513*ρ:=by
   linarith
  have pos:55799*(K-r+w)≤55799*K+67812*r-38613*w-123500*e-82718*v+223281*i-63757*b:=by
   linarith
  have neg: -67812*(K-r+w)-123500≤55799*K+67812*r-38613*w-123500*e-82718*v+223281*i-63757*b:=by
   linarith
  have negE:(K-r+w)%2=0 → -67812*(K-r+w)≤55799*K+67812*r-38613*w-123500*e-82718*v+223281*i-63757*b:=by
   intro tm
   have hk:e+2*v-i≤K:=by
    clear * - vk tm hi hv hp he so b0 hn hv3 src
    by_cases h:v=1
    ·have:=hv3 h;omega
    by_cases h:i=1
    ·have:=src h;omega
    omega
   have hu:e-i≤K+w:=by clear * - tm hp he vw src hi hv;omega
   linarith
  rcases cost with h|h|h|h|h|h
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·linarith
  ·linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·by_cases eq:4*(K-r+w)= -2*H
   ·have bg:=negE (by clear * - eq mod16;omega)
    linarith
   have more:4*(K-r+w)≤ -2*H-4:=by clear * - h eq mod16;omega
   linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  norm_num[FarED47] at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:512≤H:=by clear * - range;omega
  have hiH:H≤512:=by clear * - range;omega
  rcases hY with hY|hY
  ·have hq:=hfar (by clear * - hH hY;omega)
   rcases hq with xf|xf<;>rcases hcase with h|h <;>
    linarith
  rcases hcase with h|h
  ·linarith
  ·rcases parity with pa|pa|pa<;>linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,dSpec47] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:512≤H:=by clear * - range;omega
  have hiH:H≤512:=by clear * - range;omega
  have hf:0≤55799*K+67812*r-38613*w+123500*e-82718*v+223281*i-63757*b:=by
   clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r≤1
   ·by_cases rr:r=1
    ·have:=hw1 rr
     omega
    omega
   by_cases odd:e=1
   ·have ge:3≤ r:=by omega
    linarith
   have even:e=0:=by omega
   linarith
  rcases hG with h|h|h
  ·have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   ·rcases hM with hm|hm<;>linarith
   ·rcases hM with hm|hm<;>linarith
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
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
  ·have hY:=hY0 (by clear * - h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
  refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤1513) qn)
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Main,dSpec47] at hmt ht
  have rlo:512≤ H:=by clear * - range;omega
  have rhi:H≤512:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤2616276*s+2184108*a+7230*H+7410000*e+5502024*v+5548032*i-1209144*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-3398832*a+2616276*y+1401*H+4446000*e-2977848*v+8038116*i-2295252*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0≤-64281*a+157051*y+44416*H+741000*e+173280*v+837495*i-215145*b:=by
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
   ·have modL:(s+3*a-3*i+4*v+b+4-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM3:0≤2616276*s+2184108*a-963*H+7410000*e+5502024*v+5548032*i-1209144*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>omega
     rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
    unfold s at cutUM3
    linarith
   ·have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM4:0≤2616276*s+2184108*a-2556*H+7410000*e+5502024*v+5548032*i-1209144*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>omega
     rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
    unfold s at cutUM4
    linarith
   ·have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM5:0≤2616276*s+2184108*a-10869*H+7410000*e+5502024*v+5548032*i-1209144*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>omega
     rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
    unfold s at cutUM5
    linarith
   ·linarith
   ·rcases h7 h u.1 with h7|h7
    ·linarith
    ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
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
theorem Point39.validQ50High1024One:ValidD50 1024 3 (dSpec47 3) ⟨43911,79654,0,71677,123500,0,12658,506,0,0,0,332074,0,203122,233⟩ 6701:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  norm_num[ZeroED47,oneED47] at cost
  clear hsp
  have zlo:1024≤H:=by clear * - range;omega
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
  clear qn50
  have repay:97519*(K-r+w)-227834≤43911*K+79654*r-123500*e+332074*i+6701*ρ:=by
   linarith
  have pos:43911*(K-r+w)≤43911*K+79654*r-123500*e+332074*i:=by
   linarith
  have neg: -79654*(K-r+w)-123500≤43911*K+79654*r-123500*e+332074*i:=by
   linarith
  have negE:(K-r+w)%2=0 → -79654*(K-r+w)≤43911*K+79654*r-123500*e+332074*i:=by
   intro tm
   have hk:e+2*v-i≤K:=by
    clear * - vk tm hi hv hp he so b0 hn hv3 src
    by_cases h:v=1
    ·have:=hv3 h;omega
    by_cases h:i=1
    ·have:=src h;omega
    omega
   have hu:e-i≤K+w:=by clear * - tm hp he vw src hi hv;omega
   linarith
  rcases cost with h|h|h|h|h|h
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·linarith
  ·linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·by_cases eq:4*(K-r+w)= -2*H
   ·have bg:=negE (by clear * - eq mod16;omega)
    linarith
   have more:4*(K-r+w)≤ -2*H-4:=by clear * - h eq mod16;omega
   linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  norm_num[FarED47] at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:1024≤H:=by clear * - range;omega
  have hiH:H≤1024:=by clear * - range;omega
  rcases hY with hY|hY
  ·have hq:=hfar (by clear * - hH hY;omega)
   rcases hq with xf|xf<;>rcases hcase with h|h <;>
    linarith
  rcases hcase with h|h
  ·linarith
  ·rcases parity with pa|pa|pa<;>linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,dSpec47] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:1024≤H:=by clear * - range;omega
  have hiH:H≤1024:=by clear * - range;omega
  have hf:0≤43911*K+79654*r+79622*e+332074*i:=by
   clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r≤1
   ·by_cases rr:r=1
    ·have:=hw1 rr
     omega
    omega
   by_cases odd:e=1
   ·have ge:3≤ r:=by omega
    linarith
   have even:e=0:=by omega
   linarith
  rcases hG with h|h|h
  ·have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   ·rcases hM with hm|hm<;>linarith
   ·rcases hM with hm|hm<;>linarith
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
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
  ·have hY:=hY0 (by clear * - h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
  refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤6701) qn)
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Main,dSpec47] at hmt ht
  have rlo:1024≤ H:=by clear * - range;omega
  have rhi:H≤1024:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤2009712*s+3394476*a+459*H+4777320*e+8038848*v+13895304*i+2009712*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-1580796*a+2009712*y+175125*H+2866392*e+11954664*i:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0≤131733*a+115397*y+135628*H+477732*e+526932*v+1597245*i+131733*b:=by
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
   ·have modL:(s+3*a-3*i+4*v+b+4-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM5:0≤2009712*s+3394476*a-2103*H+4777320*e+8038848*v+13895304*i+2009712*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     by_cases vv:v=1
     ·have:=va vv
      omega
     by_cases ii:i=1
     ·by_cases bb:b=1<;>omega
     rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
    unfold s at cutUM5
    linarith
   ·linarith
   ·rcases h7 h u.1 with h7|h7
    ·have modH:(y+2048)%3=0:=by clear * - yi h range;omega
     have cutWM1:0≤-1580796*a+2009712*y-1875*H+2866392*e+11954664*i:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
      clear_value y
      by_cases vv:v=1
      ·have:=va vv
       omega
      by_cases ii:i=1
      ·by_cases bb:b=1<;>omega
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
     unfold y at cutWM1
     linarith
    ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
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
theorem Point39.validQ50High512Big:ValidD50 0 3 (dSpec47 3) ⟨11055,13710,7083,7044,24700,1000,420,403,0,0,13187,44828,10773,0,50⟩ 370:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  norm_num[ZeroED47,oneED47] at cost
  clear hsp
  have zlo:512≤H:=by clear * - range;omega
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
  clear qn50
  have repay:14015*(K-r+w)-12580≤11055*K+13710*r-7083*w-24700*e-13187*v+44828*i-10773*b+370*ρ:=by
   linarith
  have pos:11055*(K-r+w)≤11055*K+13710*r-7083*w-24700*e-13187*v+44828*i-10773*b:=by
   linarith
  have neg: -13710*(K-r+w)-24700≤11055*K+13710*r-7083*w-24700*e-13187*v+44828*i-10773*b:=by
   linarith
  have negE:(K-r+w)%2=0 → -13710*(K-r+w)≤11055*K+13710*r-7083*w-24700*e-13187*v+44828*i-10773*b:=by
   intro tm
   have hk:e+2*v-i≤K:=by
    clear * - vk tm hi hv hp he so b0 hn hv3 src
    by_cases h:v=1
    ·have:=hv3 h;omega
    by_cases h:i=1
    ·have:=src h;omega
    omega
   have hu:e-i≤K+w:=by clear * - tm hp he vw src hi hv;omega
   linarith
  rcases cost with h|h|h|h|h|h
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·linarith
  ·linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·by_cases eq:4*(K-r+w)= -2*H
   ·have bg:=negE (by clear * - eq mod16;omega)
    linarith
   have more:4*(K-r+w)≤ -2*H-4:=by clear * - h eq mod16;omega
   linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  norm_num[FarED47] at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:512≤H:=by clear * - range;omega
  rcases hY with hY|hY
  ·have hq:=hfar (by clear * - hH hY;omega)
   rcases hq with xf|xf<;>rcases hcase with h|h <;>
    linarith
  rcases hcase with h|h
  ·linarith
  ·rcases parity with pa|pa|pa<;>linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,dSpec47] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:512≤H:=by clear * - range;omega
  have hf:0≤11055*K+13710*r-7083*w-24700*e-13187*v+44828*i-10773*b:=by
   clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r≤1
   ·by_cases rr:r=1
    ·have:=hw1 rr
     omega
    omega
   by_cases odd:e=1
   ·have ge:3≤ r:=by omega
    linarith
   have even:e=0:=by omega
   linarith
  rcases hG with h|h|h
  ·have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   ·rcases hM with hm|hm<;>linarith
   ·rcases hM with hm|hm<;>linarith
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
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
  ·have hY:=hY0 (by clear * - h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
  refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤370) qn)
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Main,dSpec47] at hmt ht
  have rlo:512≤ H:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤514836*s+456228*a+6270*H-1482000*e+1268124*v+1145172*i-131544*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-652968*a+514836*y+3681*H-889200*e-474732*v+1613808*i-387828*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   rcases numA7 ha with av|av|av|av|av|av|av|av<;>by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0≤-9333*a+30531*y+8772*H-148200*e+53538*v+169473*i-31473*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo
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
   ·linarith
   ·linarith
   ·rcases h7 h u.1 with h7|h7
    ·linarith
    ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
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
theorem Point39.validQ50Aux512Two:ValidE50 (-512) auxSpecE45 ⟨4868,7513,0,7170,12350,3895,629,0,0,0,0,23831,4244,24700,312⟩ 342:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Point39.Zero,auxSpecE45,zero_mul] at cost
  have ze:z=0:=hsp (by decide)
  have zlo:512≤H:=by clear * - range;omega
  have vre:e+2*v≤r:=by clear * - hr hp he hv hv3 hi;by_cases h:v=1<;>omega
  have vrw:e+2*v-i≤r-w:=by clear * - hi hv hw hv3 gap he;by_cases h:v=1<;>omega
  have vk:2*v-i≤K:=by clear * - hi hK hv hv1 hv3;omega
  have vw:v-i≤K+w:=by
   clear * - hi hK hn hv hv3 vk
   by_cases vv:v=1
   ·have:=hv3 vv
    by_cases neg:w<0
    ·have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have repay:7604*(K-r+w)-11628≤4868*K+7513*r-12350*e+23831*i-4244*b+342*ρ:=by
   linarith
  have pos:4868*(K-r+w)≤4868*K+7513*r-12350*e+23831*i-4244*b:=by
   linarith
  have neg: -7513*(K-r+w)-12350≤4868*K+7513*r-12350*e+23831*i-4244*b:=by
   linarith
  have negE:(K-r+w)%2=0 → -7513*(K-r+w)≤4868*K+7513*r-12350*e+23831*i-4244*b:=by
   intro tm
   have hk:e+2*v-i≤K:=by
    clear * - vk tm hi hv hp he so b0 hn hv3 src
    by_cases h:v=1
    ·have:=hv3 h;omega
    by_cases h:i=1
    ·have:=src h;omega
    omega
   have hu:e+v-i≤K+w:=by
    clear * - tm hp he vw src hi hv hv3
    by_cases vv:v=1
    ·have:=(hv3 vv).1
     omega
    omega
   linarith
  rcases cost with h|h|h|h|h|h|h|h
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·linarith
  ·linarith
  ·linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·by_cases eq:4*(K-r+w)= -2*H
   ·have bg:=negE (by clear * - eq mod16;omega)
    linarith
   have more:4*(K-r+w)≤ -2*H-4:=by clear * - h eq mod16;omega
   linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[auxSpecE45,zero_mul,add_zero] at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:512≤H:=by clear * - range;omega
  have hiH:H≤512:=by clear * - range;omega
  rcases hcase with h|h
  ·linarith
  ·rcases parity with pa|pa|pa<;>linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,auxSpecE45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:512≤H:=by clear * - range;omega
  have hiH:H≤512:=by clear * - range;omega
  have hf:0≤4868*K+7513*r+12350*e+23831*i-4244*b:=by
   clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r≤1
   ·by_cases rr:r=1
    ·have:=hw1 rr
     omega
    omega
   by_cases odd:e=1
   ·have ge:3≤ r:=by omega
    linarith
   have even:e=0:=by omega
   linarith
  rcases hG with h|h|h
  ·have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   ·rcases hM with hm|hm<;>linarith
   ·rcases hM with hm|hm<;>linarith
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
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
  ·have hY:=hY0 (by clear * - h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht ρ qn qh
  refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤342) qn)
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Main,auxSpecE45] at hmt ht
  have rlo:512≤ H:=by clear * - range;omega
  have rhi:H≤512:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤206988*s+328884*a+18*H+741000*e+827952*v+808896*i-47652*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-175248*a+206988*y+840*H+444600*e+857916*i-152784*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0≤14604*a+10158*y+108234*H+74100*e+58416*v+99174*i-10860*b:=by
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
   ·linarith
   ·linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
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
theorem Point39.validQ50Aux1024One:ValidE50 1024 auxSpecE45 ⟨4881,7500,0,7155,12350,3932,614,0,0,1890,0,23869,4655,19835,315⟩ 333:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Point39.Zero,auxSpecE45,zero_mul] at cost
  clear hsp
  have zlo:1024≤H:=by clear * - range;omega
  have vre:e+2*v≤r:=by clear * - hr hp he hv hv3 hi;by_cases h:v=1<;>omega
  have vrw:e+2*v-i≤r-w:=by clear * - hi hv hw hv3 gap he;by_cases h:v=1<;>omega
  have vk:2*v-i≤K:=by clear * - hi hK hv hv1 hv3;omega
  have vw:v-i≤K+w:=by
   clear * - hi hK hn hv hv3 vk
   by_cases vv:v=1
   ·have:=hv3 vv
    by_cases neg:w<0
    ·have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have repay:7545*(K-r+w)-11322≤4881*K+7500*r-12350*e+23869*i-4655*b+333*ρ:=by
   linarith
  have pos:4881*(K-r+w)≤4881*K+7500*r-12350*e+23869*i-4655*b:=by
   linarith
  have neg: -7500*(K-r+w)-12350≤4881*K+7500*r-12350*e+23869*i-4655*b:=by
   linarith
  have negE:(K-r+w)%2=0 → -7500*(K-r+w)≤4881*K+7500*r-12350*e+23869*i-4655*b:=by
   intro tm
   have hk:e+2*v-i≤K:=by
    clear * - vk tm hi hv hp he so b0 hn hv3 src
    by_cases h:v=1
    ·have:=hv3 h;omega
    by_cases h:i=1
    ·have:=src h;omega
    omega
   have hu:e+v-i≤K+w:=by
    clear * - tm hp he vw src hi hv hv3
    by_cases vv:v=1
    ·have:=(hv3 vv).1
     omega
    omega
   linarith
  rcases cost with h|h|h|h|h|h|h|h
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·linarith
  ·linarith
  ·linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·by_cases eq:4*(K-r+w)= -2*H
   ·have bg:=negE (by clear * - eq mod16;omega)
    linarith
   have more:4*(K-r+w)≤ -2*H-4:=by clear * - h eq mod16;omega
   linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[auxSpecE45,zero_mul,add_zero] at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:1024≤H:=by clear * - range;omega
  have hiH:H≤1024:=by clear * - range;omega
  rcases hcase with h|h
  ·linarith
  ·rcases parity with pa|pa|pa<;>linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,auxSpecE45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:1024≤H:=by clear * - range;omega
  have hiH:H≤1024:=by clear * - range;omega
  have hf:0≤4881*K+7500*r+7485*e+23869*i-4655*b:=by
   clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r≤1
   ·by_cases rr:r=1
    ·have:=hw1 rr
     omega
    omega
   by_cases odd:e=1
   ·have ge:3≤ r:=by omega
    linarith
   have even:e=0:=by omega
   linarith
  rcases hG with h|h|h
  ·have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   ·rcases hM with hm|hm<;>linarith
   ·rcases hM with hm|hm<;>linarith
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
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
  ·have hY:=hY0 (by clear * - h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht ρ qn qh
  refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤333) qn)
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Main,auxSpecE45] at hmt ht
  have rlo:1024≤ H:=by clear * - range;omega
  have rhi:H≤1024:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤207144*s+328572*a+1419*H+449100*e+828576*v+810708*i-72156*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-175716*a+207144*y+810*H+269460*e+859284*i-167580*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold y at cutW
  have cutY:0≤14643*a+10119*y+109500*H+44910*e+58572*v+99285*i-13287*b:=by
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
   ·linarith
   ·linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt3 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   by_cases lg:G≤5*H
   all_goals linarith
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem checkedBookE45:PriceBookE45:=
 ⟨validPE50High32MidR0,
  validPE50High32BigR0,
  validPE50High64MidR0,
  validPE50High64BigR0,
  validPE49High128MidR0,
  validPE48High128MidR2,
  validPE49High128MidR2,
  validPE49High128BigR0,
  validPE48High128BigR0,
  validPE49High128BigR2,
  validPE50High256OneR0,
  validPE50High256TwoR0,
  validPE50High256ThreeR0,
  validPE50High256FourR0,
  validPE49High256FiveR0,
  validPE49High256FiveR1,
  validPE50High256BigR0,
  validPE50High512OneR0,
  validPE50High512TwoR0,
  validPE49High1024OneR0,
  validPE50High512BigR0,
  validPE50Aux32MidR0,
  validPE49Aux32BigR0,
  validPE49Aux64MidR0,
  validPE50Aux64BigR0,
  validPE49Aux128MidR0,
  validPE49Aux128MidR1,
  validPE50Aux128MidR2,
  validPE49Aux128BigR0,
  validPE50Aux128BigR1,
  validPE50Aux128BigR2,
  validPE49Aux256OneR0,
  validPE49Aux256TwoR0,
  validPE49Aux256ThreeR0,
  validPE49Aux256FourR0,
  validPE49Aux256FiveR0,
  validPE50Aux256BigR0,
  validPE49Aux512OneR0,
  validPE49Aux512TwoR0,
  validPE49Aux1024OneR0,
  validPE49Aux512BigR0,
  validPE50Flat64MidR0,
  validPE50Flat64BigR0,
  validPE50Flat128MidR0,
  validPE50Flat128BigR0,
  validPE49Flat256OneR0,
  validPE50Flat256TwoR0,
  validPE49Flat256ThreeR0,
  validPE49Flat256FourR0,
  validPE49Flat256FiveR0,
  validPE50Flat256BigR0,
  validPE49Flat512OneR0,
  validPE50Flat512TwoR0,
  validPE49Flat1024OneR0,
  validPE49Flat512BigR0,
  validQ50Flat128Mid,
  validQ50Flat128Big,
  validQ50Flat256Two,
  validQ50Flat512Big,
  validQ50High32Mid,
  validQ50High32Big,
  validQ50High64Mid,
  validQ50High64Big,
  validQ50High128Mid,
  validQ50High128Big,
  validQ50High256One,
  validQ50High256Two,
  validQ50High256Three,
  validQ50High256Four,
  validQ50High256Five,
  validQ50High256Big,
  validQ50High512One,
  validQ50High512Two,
  validQ50High1024One,
  validQ50High512Big,
  validQ50Aux32Big,
  validQ50Aux64Big,
  validQ50Aux128Mid,
  validQ50Aux128Big,
  validQ50Aux256One,
  validQ50Aux256Two,
  validQ50Aux256Five,
  validQ50Aux256Big,
  validQ50Aux512One,
  validQ50Aux512Two,
  validQ50Aux1024One⟩
