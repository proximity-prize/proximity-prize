import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.GroupOfP45256Two

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open Point39

theorem Point39.validPE49P128BigR0:ValidP45 128 pSpec45 ⟨33743,40418,12573,29372,74100,12932,1963,0,0,0,88979,105568,20783,0,719⟩:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo:128≤H:=by clear * - range;omega
    obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
    clear qn50
    have pos:33743*(K-r+w)≤33743*K+40418*r-12573*w-74100*e-88979*v+105568*i-20783*b:=by
      linarith
    have neg: -40418*(K-r+w)-74100≤33743*K+40418*r-12573*w-74100*e-88979*v+105568*i-20783*b:=by
      linarith
    rcases cost with h|h|h
    · linarith
    · linarith
    · rcases h with ⟨eq|le,hy⟩
      · by_cases ee:e=1
        · have vi:v=0∧i=0:=by
            clear * - hi hv hv3 src ee
            by_cases v1:v=1
            · have:=hv3 v1;omega
            by_cases i1:i=1
            · have:=src i1;omega
            omega
          have strong:1≤ K∧1≤ K+w:=by
            clear * - ee vi so hK hn eq hp mod16 b0
            by_cases wd:w<0
            · have:=hn wd;omega
            omega
          linarith
        have ez:e=0:=by clear * - ee he;omega
        linarith
      · linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.FarP45 at hY
    obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    clear qn50
    have lo:128≤H:=by clear * - range;omega
    have hiH:H≤128:=by clear * - range;omega
    rcases hY with hY|hY
    · have hq:=hfar (by clear * - hH hY;omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        first | linarith | omega
    rcases hcase with h|h
    · first | linarith | omega
    · rcases parity with pa|pa|pa <;> first | linarith | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,pSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    clear qn50
    have lo:128≤H:=by clear * - range;omega
    have hiH:H≤128:=by clear * - range;omega
    have hf:0≤33743*K+40418*r-12573*w-74100*e-88979*v+105568*i-20783*b:=by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm:r≤1
      · by_cases rr:r=1
        · have:=hw1 rr
          omega
        omega
      by_cases odd:e=1
      · have ge:3≤ r:=by omega
        first | linarith | omega
      have even:e=0:=by omega
      first | linarith | omega
    rcases hG with h|h|h
    · have hd:=hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith | omega
      · rcases hM with hm|hm <;> first | linarith | omega
      · have wr:3*w≤2*r+3*i-4*v-b:=by linarith
        have ve:i+v≤ e:=by
          have vp:=hv3.2
          clear * - hi hv he vp src
          by_cases h:v=1
          · have:=vp h;omega
          by_cases h:i=1
          · have:=src h;omega
          omega
        have rh:H≤2*(r+i):=by
          rcases hM with hm|hm
          · linarith
          · linarith
        have ev:H+2*e≤2*r+4*i:=by
          obtain ⟨l,hl⟩:=hv3.1
          clear * - hl hp rh he hi
          omega
        linarith
      · linarith
    · have hY:=hY0 (by clear * - h hH;omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big:4*G-H < M
      · have hh:=hhi big
        first | linarith | omega
      · first | linarith | omega
      · have hh:=hhi big
        first | linarith | omega
      · first | linarith | omega
    · have hY:=hY0 (by clear * - h hH;omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big:4*G-H < M
      · have hh:=hhi big
        first | linarith | omega
      · first | linarith | omega
      · have hh:=hhi big
        first | linarith | omega
      · first | linarith | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
    have rlo:128≤ H:=by clear * - range;omega
    have rhi:H≤128:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u:=ht h
      · have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut:0≤1445724*s+1558212*a+922704*H-4446000*e+444156*v+1996908*i+198744*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith
      · have modL:(s+3*a-3*i+4*v+b+4-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut:0≤1445724*s+1558212*a+890187*H-4446000*e+444156*v+1996908*i+198744*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith
      · have modL:(s+3*a-3*i+4*v+b+0-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut:0≤1445724*s+1558212*a+920670*H-4446000*e+444156*v+1996908*i+198744*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith
      · have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut:0≤1445724*s+1558212*a+25353*H-4446000*e+444156*v+1996908*i+198744*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            have e1:e=1:=by omega
            have i0:i=0:=by omega
            have b1:b=0:=by omega
            have sl:2≤ s:=by omega
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith
      · have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut:0≤1445724*s+1558212*a+400956*H-4446000*e+444156*v+1996908*i+198744*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith
      · have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut:0≤1445724*s+1558212*a+23319*H-4446000*e+444156*v+1996908*i+198744*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith
      · have modH:(y+256)%3=0:=by clear * - yi h range;omega
        have cut:0≤-1667376*a+1445724*y+10818*H-2667600*e-3203244*v+3800448*i-748188*b:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith
      · rcases h7 h u.1 with h7|h7
        · have modH:(y+256)%3=0:=by clear * - yi h range;omega
          have cut:0≤-1667376*a+1445724*y+321489*H-2667600*e-3203244*v+3800448*i-748188*b:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv:v=1
            · have:=va vv
              omega
            by_cases ii:i=1
            · by_cases bb:b=1 <;> omega
            by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith
        · have modH:(y+256)%3=0:=by clear * - yi h range;omega
          have cut:0≤-1667376*a+1445724*y+469872*H-2667600*e-3203244*v+3800448*i-748188*b:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv:v=1
            · have:=va vv
              omega
            by_cases ii:i=1
            · by_cases bb:b=1 <;> omega
            by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith
    · have vm:=hmt (by omega)
      rcases hmt2 h.1 with u|u|u
      · have cut:0≤1445724*s+1558212*a+1932975*H-4446000*e+444156*v+1996908*i+198744*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith
      · have cut:0≤1445724*s+1558212*a+1834038*H-4446000*e+444156*v+1996908*i+198744*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith
      · have modH:(y+512)%3=0:=by clear * - yi h range;omega
        have cut:0≤-1667376*a+1445724*y+1044297*H-2667600*e-3203244*v+3800448*i-748188*b:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith
    · have vm:=hmt (by omega)
      rcases hmt3 h.1 with u|u|u
      · have cut:0≤1445724*s+1558212*a+1986777*H-4446000*e+444156*v+1996908*i+198744*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith
      · have cut:0≤1445724*s+1558212*a+1887840*H-4446000*e+444156*v+1996908*i+198744*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith
      · have modH:(y+768)%3=0:=by clear * - yi h range;omega
        have cut:0≤-1667376*a+1445724*y+1365723*H-2667600*e-3203244*v+3800448*i-748188*b:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith
    · have vm:=hmt (by omega)
      by_cases lg:G≤5*H
      · have cut:0≤101229*s+25791*a+72239*y+352018*H-444600*e-128958*v+329721*i-23469*b:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith
      · have cut:0≤101229*s+25791*a+72239*y+371846*H-444600*e-128958*v+329721*i-23469*b:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
