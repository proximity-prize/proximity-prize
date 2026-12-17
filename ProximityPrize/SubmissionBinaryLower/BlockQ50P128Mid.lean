import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.GroupOfP45256Two
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open Point39

section
theorem Point39.validQ50P32Mid:ValidP50 32 pSpec45 ⟨3185,9276,0,7482,12350,2164,984,0,0,0,0,62049,0,18759,121⟩ 1368:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo:32≤H:=by clear * - range;omega
    have vre:e+2*v≤r:=by clear * - hr hp he hv hv3 hi;by_cases h:v=1 <;> omega
    have vrw:e+2*v-i≤r-w:=by clear * - hi hv hw hv3 gap he;by_cases h:v=1 <;> omega
    have vk:2*v-i≤K:=by clear * - hi hK hv hv1 hv3;omega
    have vw:v-i≤K+w:=by
      clear * - hi hK hn hv hv3 vk
      by_cases vv:v=1
      · have:=hv3 vv
        by_cases neg:w<0
        · have:=(hv3 vv).2.2.2 neg
          omega
        omega
      omega
    have repay:14129*(K-r+w)-46512≤3185*K+9276*r-12350*e+62049*i+1368*ρ:=by
      linarith
    have pos:3185*(K-r+w)≤3185*K+9276*r-12350*e+62049*i:=by
      linarith
    have neg: -9276*(K-r+w)-12350≤3185*K+9276*r-12350*e+62049*i:=by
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
    have lo:32≤H:=by clear * - range;omega
    have hiH:H≤32:=by clear * - range;omega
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
    have lo:32≤H:=by clear * - range;omega
    have hiH:H≤32:=by clear * - range;omega
    have hf:0≤3185*K+9276*r+6409*e+62049*i:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤1368) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
    have rlo:32≤ H:=by clear * - range;omega
    have rhi:H≤32:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u:=ht h
      · have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut:0≤187752*s+372156*a+222792*H+384540*e+751008*v+3159684*i+187752*b:=by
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
        have cut:0≤187752*s+372156*a+168471*H+384540*e+751008*v+3159684*i+187752*b:=by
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
        have cut:0≤187752*s+372156*a+203190*H+384540*e+751008*v+3159684*i+187752*b:=by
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
        have cut:0≤187752*s+372156*a+3669*H+384540*e+751008*v+3159684*i+187752*b:=by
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
        have cut:0≤187752*s+372156*a+96468*H+384540*e+751008*v+3159684*i+187752*b:=by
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
      · have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut:0≤187752*s+372156*a-15933*H+384540*e+751008*v+3159684*i+187752*b:=by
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
      · have modH:(y+64)%3=0:=by clear * - yi h range;omega
        have cut:0≤-114660*a+187752*y-3450*H+230724*e+2233764*i:=by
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
        · have modH:(y+64)%3=0:=by clear * - yi h range;omega
          have cut:0≤-114660*a+187752*y+2859*H+230724*e+2233764*i:=by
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
        · have modH:(y+64)%3=0:=by clear * - yi h range;omega
          have cut:0≤-114660*a+187752*y+5388*H+230724*e+2233764*i:=by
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
      · have cut:0≤187752*s+372156*a+332955*H+384540*e+751008*v+3159684*i+187752*b:=by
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
      · have cut:0≤187752*s+372156*a+345894*H+384540*e+751008*v+3159684*i+187752*b:=by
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
      · have modH:(y+128)%3=0:=by clear * - yi h range;omega
        have cut:0≤-114660*a+187752*y+163227*H+230724*e+2233764*i:=by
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
      · have cut:0≤187752*s+372156*a+351741*H+384540*e+751008*v+3159684*i+187752*b:=by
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
      · have cut:0≤187752*s+372156*a+364680*H+384540*e+751008*v+3159684*i+187752*b:=by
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
      · have modH:(y+192)%3=0:=by clear * - yi h range;omega
        have cut:0≤-114660*a+187752*y+212049*H+230724*e+2233764*i:=by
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
      · have cut:0≤9555*s+9555*a+15367*y+61484*H+38454*e+38220*v+343629*i+9555*b:=by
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
      · have cut:0≤9555*s+9555*a+15367*y+66436*H+38454*e+38220*v+343629*i+9555*b:=by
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

end
section
theorem Point39.validQ50P32Big:ValidP50 32 pSpec45 ⟨10174,14541,4232,9499,24700,4371,556,0,0,0,29175,34638,0,0,243⟩ 213:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo:32≤H:=by clear * - range;omega
    have vre:e+2*v≤r:=by clear * - hr hp he hv hv3 hi;by_cases h:v=1 <;> omega
    have vrw:e+2*v-i≤r-w:=by clear * - hi hv hw hv3 gap he;by_cases h:v=1 <;> omega
    have vk:2*v-i≤K:=by clear * - hi hK hv hv1 hv3;omega
    have vw:v-i≤K+w:=by
      clear * - hi hK hn hv hv3 vk
      by_cases vv:v=1
      · have:=hv3 vv
        by_cases neg:w<0
        · have:=(hv3 vv).2.2.2 neg
          omega
        omega
      omega
    have repay:11878*(K-r+w)-7242≤10174*K+14541*r-4232*w-24700*e-29175*v+34638*i+213*ρ:=by
      linarith
    have pos:10174*(K-r+w)≤10174*K+14541*r-4232*w-24700*e-29175*v+34638*i:=by
      linarith
    have neg: -14541*(K-r+w)-24700≤10174*K+14541*r-4232*w-24700*e-29175*v+34638*i:=by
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
    have lo:32≤H:=by clear * - range;omega
    have hiH:H≤32:=by clear * - range;omega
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
    have lo:32≤H:=by clear * - range;omega
    have hiH:H≤32:=by clear * - range;omega
    have hf:0≤10174*K+14541*r-4232*w-24700*e-29175*v+34638*i:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤213) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
    have rlo:32≤ H:=by clear * - range;omega
    have rhi:H≤32:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u:=ht h
      · have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut:0≤469452*s+543996*a+372252*H-1482000*e+127308*v+669924*i+469452*b:=by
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
        have cut:0≤469452*s+543996*a+358836*H-1482000*e+127308*v+669924*i+469452*b:=by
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
        have cut:0≤469452*s+543996*a+353820*H-1482000*e+127308*v+669924*i+469452*b:=by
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
        have cut:0≤469452*s+543996*a+48804*H-1482000*e+127308*v+669924*i+469452*b:=by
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
        have cut:0≤469452*s+543996*a+160428*H-1482000*e+127308*v+669924*i+469452*b:=by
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
      · have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut:0≤469452*s+543996*a+30372*H-1482000*e+127308*v+669924*i+469452*b:=by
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
      · have modH:(y+64)%3=0:=by clear * - yi h range;omega
        have cut:0≤-518616*a+469452*y+4128*H-889200*e-1050300*v+1246968*i:=by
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
        · have modH:(y+64)%3=0:=by clear * - yi h range;omega
          have cut:0≤-518616*a+469452*y+101922*H-889200*e-1050300*v+1246968*i:=by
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
        · have modH:(y+64)%3=0:=by clear * - yi h range;omega
          have cut:0≤-518616*a+469452*y+141000*H-889200*e-1050300*v+1246968*i:=by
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
      · have cut:0≤469452*s+543996*a+700740*H-1482000*e+127308*v+669924*i+469452*b:=by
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
      · have cut:0≤469452*s+543996*a+651984*H-1482000*e+127308*v+669924*i+469452*b:=by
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
      · have modH:(y+128)%3=0:=by clear * - yi h range;omega
        have cut:0≤-518616*a+469452*y+368850*H-889200*e-1050300*v+1246968*i:=by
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
      · have cut:0≤469452*s+543996*a+726096*H-1482000*e+127308*v+669924*i+469452*b:=by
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
      · have cut:0≤469452*s+543996*a+677340*H-1482000*e+127308*v+669924*i+469452*b:=by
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
      · have modH:(y+192)%3=0:=by clear * - yi h range;omega
        have cut:0≤-518616*a+469452*y+477954*H-889200*e-1050300*v+1246968*i:=by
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
      · have cut:0≤30522*s+5130*a+27372*y+124860*H-148200*e-52962*v+116262*i+30522*b:=by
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
      · have cut:0≤30522*s+5130*a+27372*y+132870*H-148200*e-52962*v+116262*i+30522*b:=by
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

end
section
theorem Point39.validQ50P64Mid:ValidP50 64 pSpec45 ⟨3168,9293,0,7359,12350,2344,877,0,0,0,0,40427,0,21588,131⟩ 866:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo:64≤H:=by clear * - range;omega
    have vre:e+2*v≤r:=by clear * - hr hp he hv hv3 hi;by_cases h:v=1 <;> omega
    have vrw:e+2*v-i≤r-w:=by clear * - hi hv hw hv3 gap he;by_cases h:v=1 <;> omega
    have vk:2*v-i≤K:=by clear * - hi hK hv hv1 hv3;omega
    have vw:v-i≤K+w:=by
      clear * - hi hK hn hv hv3 vk
      by_cases vv:v=1
      · have:=hv3 vv
        by_cases neg:w<0
        · have:=(hv3 vv).2.2.2 neg
          omega
        omega
      omega
    have repay:10096*(K-r+w)-29444≤3168*K+9293*r-12350*e+40427*i+866*ρ:=by
      linarith
    have pos:3168*(K-r+w)≤3168*K+9293*r-12350*e+40427*i:=by
      linarith
    have neg: -9293*(K-r+w)-12350≤3168*K+9293*r-12350*e+40427*i:=by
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
    have lo:64≤H:=by clear * - range;omega
    have hiH:H≤64:=by clear * - range;omega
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
    have lo:64≤H:=by clear * - range;omega
    have hiH:H≤64:=by clear * - range;omega
    have hf:0≤3168*K+9293*r+9238*e+40427*i:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤866) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
    have rlo:64≤ H:=by clear * - range;omega
    have rhi:H≤64:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u:=ht h
      · have modL:(s+3*a-3*i+4*v+b+4-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut:0≤187548*s+372564*a+224988*H+554280*e+750192*v+1862976*i+187548*b:=by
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
      · have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut:0≤187548*s+372564*a+181134*H+554280*e+750192*v+1862976*i+187548*b:=by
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
        have cut:0≤187548*s+372564*a+211080*H+554280*e+750192*v+1862976*i+187548*b:=by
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
        have cut:0≤187548*s+372564*a+10026*H+554280*e+750192*v+1862976*i+187548*b:=by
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
        have cut:0≤187548*s+372564*a+102852*H+554280*e+750192*v+1862976*i+187548*b:=by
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
        have cut:0≤187548*s+372564*a-3882*H+554280*e+750192*v+1862976*i+187548*b:=by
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
      · have modH:(y+128)%3=0:=by clear * - yi h range;omega
        have cut:0≤-114048*a+187548*y-3444*H+332568*e+1455372*i:=by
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
        · have modH:(y+128)%3=0:=by clear * - yi h range;omega
          have cut:0≤-114048*a+187548*y+7644*H+332568*e+1455372*i:=by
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
        · have modH:(y+128)%3=0:=by clear * - yi h range;omega
          have cut:0≤-114048*a+187548*y+7860*H+332568*e+1455372*i:=by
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
      · have cut:0≤187548*s+372564*a+372390*H+554280*e+750192*v+1862976*i+187548*b:=by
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
      · have cut:0≤187548*s+372564*a+378756*H+554280*e+750192*v+1862976*i+187548*b:=by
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
      · have modH:(y+256)%3=0:=by clear * - yi h range;omega
        have cut:0≤-114048*a+187548*y+186684*H+332568*e+1455372*i:=by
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
      · have cut:0≤187548*s+372564*a+398454*H+554280*e+750192*v+1862976*i+187548*b:=by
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
      · have cut:0≤187548*s+372564*a+404820*H+554280*e+750192*v+1862976*i+187548*b:=by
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
      · have modH:(y+384)%3=0:=by clear * - yi h range;omega
        have cut:0≤-114048*a+187548*y+239832*H+332568*e+1455372*i:=by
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
      · have cut:0≤9504*s+9504*a+15418*y+69038*H+55428*e+38016*v+214050*i+9504*b:=by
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
      · have cut:0≤9504*s+9504*a+15418*y+74728*H+55428*e+38016*v+214050*i+9504*b:=by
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

end
section
theorem Point39.validQ50P64Big:ValidP50 64 pSpec45 ⟨9138,15593,2036,12024,24700,4549,1115,0,0,0,0,43640,0,0,253⟩ 755:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo:64≤H:=by clear * - range;omega
    have vre:e+2*v≤r:=by clear * - hr hp he hv hv3 hi;by_cases h:v=1 <;> omega
    have vrw:e+2*v-i≤r-w:=by clear * - hi hv hw hv3 gap he;by_cases h:v=1 <;> omega
    have vk:2*v-i≤K:=by clear * - hi hK hv hv1 hv3;omega
    have vw:v-i≤K+w:=by
      clear * - hi hK hn hv hv3 vk
      by_cases vv:v=1
      · have:=hv3 vv
        by_cases neg:w<0
        · have:=(hv3 vv).2.2.2 neg
          omega
        omega
      omega
    have repay:15178*(K-r+w)-25670≤9138*K+15593*r-2036*w-24700*e+43640*i+755*ρ:=by
      linarith
    have pos:9138*(K-r+w)≤9138*K+15593*r-2036*w-24700*e+43640*i:=by
      linarith
    have neg: -15593*(K-r+w)-24700≤9138*K+15593*r-2036*w-24700*e+43640*i:=by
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
    have lo:64≤H:=by clear * - range;omega
    have hiH:H≤64:=by clear * - range;omega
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
    have lo:64≤H:=by clear * - range;omega
    have hiH:H≤64:=by clear * - range;omega
    have hf:0≤9138*K+15593*r-2036*w-24700*e+43640*i:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤755) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
    have rlo:64≤ H:=by clear * - range;omega
    have rhi:H≤64:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u:=ht h
      · have modL:(s+3*a-3*i+4*v+b+4-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut:0≤430860*s+622140*a+371040*H-1482000*e+1723440*v+1325820*i+430860*b:=by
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
      · have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut:0≤430860*s+622140*a+332040*H-1482000*e+1723440*v+1325820*i+430860*b:=by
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
        have cut:0≤430860*s+622140*a+366120*H-1482000*e+1723440*v+1325820*i+430860*b:=by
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
        have cut:0≤430860*s+622140*a+23520*H-1482000*e+1723440*v+1325820*i+430860*b:=by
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
        have cut:0≤430860*s+622140*a+179040*H-1482000*e+1723440*v+1325820*i+430860*b:=by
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
        have cut:0≤430860*s+622140*a+18600*H-1482000*e+1723440*v+1325820*i+430860*b:=by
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
      · have modH:(y+128)%3=0:=by clear * - yi h range;omega
        have cut:0≤-402264*a+430860*y+8484*H-889200*e+1571040*i:=by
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
        · have modH:(y+128)%3=0:=by clear * - yi h range;omega
          have cut:0≤-402264*a+430860*y+77910*H-889200*e+1571040*i:=by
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
        · have modH:(y+128)%3=0:=by clear * - yi h range;omega
          have cut:0≤-402264*a+430860*y+105504*H-889200*e+1571040*i:=by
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
      · have cut:0≤430860*s+622140*a+728340*H-1482000*e+1723440*v+1325820*i+430860*b:=by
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
      · have cut:0≤430860*s+622140*a+716880*H-1482000*e+1723440*v+1325820*i+430860*b:=by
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
      · have modH:(y+256)%3=0:=by clear * - yi h range;omega
        have cut:0≤-402264*a+430860*y+386058*H-889200*e+1571040*i:=by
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
      · have cut:0≤430860*s+622140*a+781020*H-1482000*e+1723440*v+1325820*i+430860*b:=by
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
      · have cut:0≤430860*s+622140*a+769560*H-1482000*e+1723440*v+1325820*i+430860*b:=by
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
      · have modH:(y+384)%3=0:=by clear * - yi h range;omega
        have cut:0≤-402264*a+430860*y+503838*H-889200*e+1571040*i:=by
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
      · have cut:0≤27414*s+15198*a+26120*y+135346*H-148200*e+109656*v+179598*i+27414*b:=by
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
      · have cut:0≤27414*s+15198*a+26120*y+145838*H-148200*e+109656*v+179598*i+27414*b:=by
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

end
section
theorem Point39.validQ50P128Mid:ValidP50 128 pSpec45 ⟨17163,32348,3521,25237,19927,9001,2573,0,0,0,29472,90067,0,0,501⟩ 1613:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo:128≤H:=by clear * - range;omega
    have vre:e+2*v≤r:=by clear * - hr hp he hv hv3 hi;by_cases h:v=1 <;> omega
    have vrw:e+2*v-i≤r-w:=by clear * - hi hv hw hv3 gap he;by_cases h:v=1 <;> omega
    have vk:2*v-i≤K:=by clear * - hi hK hv hv1 hv3;omega
    have vw:v-i≤K+w:=by
      clear * - hi hK hn hv hv3 vk
      by_cases vv:v=1
      · have:=hv3 vv
        by_cases neg:w<0
        · have:=(hv3 vv).2.2.2 neg
          omega
        omega
      omega
    have repay:30067*(K-r+w)-54842≤17163*K+32348*r-3521*w-19927*e-29472*v+90067*i+1613*ρ:=by
      linarith
    have pos:17163*(K-r+w)≤17163*K+32348*r-3521*w-19927*e-29472*v+90067*i:=by
      linarith
    have neg: -32348*(K-r+w)-19927≤17163*K+32348*r-3521*w-19927*e-29472*v+90067*i:=by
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
    have hf:0≤17163*K+32348*r-3521*w-19927*e-29472*v+90067*i:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤1613) qn)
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
        have cut:0≤842340*s+1285980*a+757140*H-1195620*e+1601040*v+2877000*i+842340*b:=by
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
        have cut:0≤842340*s+1285980*a+649455*H-1195620*e+1601040*v+2877000*i+842340*b:=by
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
        have cut:0≤842340*s+1285980*a+730290*H-1195620*e+1601040*v+2877000*i+842340*b:=by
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
        have cut:0≤842340*s+1285980*a+21405*H-1195620*e+1601040*v+2877000*i+842340*b:=by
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
        have cut:0≤842340*s+1285980*a+342720*H-1195620*e+1601040*v+2877000*i+842340*b:=by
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
        have cut:0≤842340*s+1285980*a-5445*H-1195620*e+1601040*v+2877000*i+842340*b:=by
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
        have cut:0≤-744624*a+842340*y-2730*H-717372*e-1060992*v+3242412*i:=by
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
          have cut:0≤-744624*a+842340*y+113217*H-717372*e-1060992*v+3242412*i:=by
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
          have cut:0≤-744624*a+842340*y+159468*H-717372*e-1060992*v+3242412*i:=by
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
      · have cut:0≤842340*s+1285980*a+1387335*H-1195620*e+1601040*v+2877000*i+842340*b:=by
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
      · have cut:0≤842340*s+1285980*a+1377990*H-1195620*e+1601040*v+2877000*i+842340*b:=by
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
        have cut:0≤-744624*a+842340*y+720165*H-717372*e-1060992*v+3242412*i:=by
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
      · have cut:0≤842340*s+1285980*a+1462725*H-1195620*e+1601040*v+2877000*i+842340*b:=by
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
      · have cut:0≤842340*s+1285980*a+1453380*H-1195620*e+1601040*v+2877000*i+842340*b:=by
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
        have cut:0≤-744624*a+842340*y+933867*H-717372*e-1060992*v+3242412*i:=by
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
      · have cut:0≤51489*s+30363*a+54575*y+256366*H-119562*e+29124*v+385935*i+51489*b:=by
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
      · have cut:0≤51489*s+30363*a+54575*y+274820*H-119562*e+29124*v+385935*i+51489*b:=by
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

end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
