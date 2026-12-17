import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validG48512OneK1:Valid45 (-512) gSpec45 ⟨108666,138351,66942,73811,247000,5080,7258,0,0,0,274251,595688,297861,494000,4977⟩:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.Zero45 at cost
    clear hsp

    have zlo:512≤H:=by clear * - range;omega
    obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
    clear qn50
    have pos:108666*(K-r+w)≤108666*K+138351*r-66942*w-247000*e-274251*v+595688*i-297861*b:=by
      linarith
    have neg: -138351*(K-r+w)-247000≤108666*K+138351*r-66942*w-247000*e-274251*v+595688*i-297861*b:=by
      by_cases vv:v=1
      · have:=hv3 vv
        linarith
      by_cases ii:i=1
      · have:=src ii
        linarith
      have ii0:=show i=0 by omega
      have vv0:=show v=0 by omega
      linarith
    rcases cost with h|h|h|h|h
    all_goals linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    clear hstep
    unfold Point39.Far45 at hY
    obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    clear qn50
    have lo:512≤H:=by clear * - range;omega
    have hiH:H≤512:=by clear * - range;omega
    rcases hY with hY|hY|hY|hY|hY <;> rcases hcase with h|h
    · first | linarith | omega
    · first | linarith | omega
    · first | linarith | omega
    · have hR:11*H+6*v-6*i+2*b+8*v≤10*r:=by linarith
      have hW:6*w≤4*r+H+6*i-2*b-8*v:=by linarith
      have hvv:v+i≤ e:=by
        clear * - src sv hi he hv
        by_cases vv:v=1
        · have:=sv vv;omega
        by_cases ii:i=1
        · have:=src ii;omega
        omega
      first | linarith | (by_cases ee:e=1 <;> by_cases ii:i=1 <;> by_cases vv:v=1 <;> omega)
    · first | linarith | omega
    · rcases parity with pa|pa|pa <;> first | linarith | omega
    all_goals first | linarith | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,gSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    clear qn50
    have lo:512≤H:=by clear * - range;omega
    have hiH:H≤512:=by clear * - range;omega
    have hf:0≤108666*K+138351*r-66942*w+247000*e-274251*v+595688*i-297861*b:=by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm:r≤1
      · by_cases rr:r=1
        · have:=hw1 rr
          omega
        omega
      by_cases odd:e=1
      · have ge:3≤ r:=by omega
        by_cases vv:v=1
        · have nop:i=0∧b=0:=by omega
          by_cases sm3:r=3
          · have wd:w≤0:=by omega
            linarith
          have ge5:5≤ r:=by omega
          linarith
        have vv0:v=0:=by omega
        linarith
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
    simp only [Main,gSpec45] at hmt ht
    have rlo:512≤ H:=by clear * - range;omega
    have rhi:H≤512:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤5071500*s+4678020*a+2700*H+14820000*e+3830940*v+20526780*i-12800160*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-6321888*a+5071500*y+8946*H+8892000*e-9873036*v+21444768*i-10722996*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤-75654*a+301920*y+27450*H+1482000*e-341514*v+2596134*i-1461168*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u:=ht h
      · linarith
      · linarith
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+4-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3:0≤5071500*s+4678020*a-17100*H+14820000*e+3830940*v+20526780*i-12800160*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold s at cutUM3
        linarith
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤5071500*s+4678020*a-36900*H+14820000*e+3830940*v+20526780*i-12800160*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith
      · have modH:(y+1024)%3=0:=by clear * - yi h range;omega
        have cutWM1:0≤-6321888*a+5071500*y-6696*H+8892000*e-9873036*v+21444768*i-10722996*b:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold y at cutWM1
        linarith
      · rcases h7 h u.1 with h7|h7
        · have modH:(y+1024)%3=0:=by clear * - yi h range;omega
          have cutWM1:0≤-6321888*a+5071500*y-6696*H+8892000*e-9873036*v+21444768*i-10722996*b:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
            clear_value y
            rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
            · omega
            all_goals
              rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
          unfold y at cutWM1
          linarith
        · linarith
    · have vm:=hmt (by linarith)
      rcases hmt2 h.1 with u|u|u
      · linarith
      · linarith
      · linarith
    · have vm:=hmt (by linarith)
      rcases hmt3 h.1 with u|u|u
      · linarith
      · linarith
      · linarith
    · have vm:=hmt (by linarith)
      by_cases lg:G≤5*H
      all_goals linarith

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
