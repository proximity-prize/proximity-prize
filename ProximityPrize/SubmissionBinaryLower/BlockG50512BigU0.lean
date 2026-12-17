import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

section
theorem Point39.validG50256BigU0:Valid49 256 gSpec45 ⟨10308,14409,6461,7610,24700,476,748,0,0,0,29723,44862,14109,0,515⟩ 124:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ n0 n1
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.Zero45 at cost
    clear hsp

    have zlo:256≤H:=by clear * - range;omega
    obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
    clear qn50
    have pos:10308*(K-r+w)≤10308*K+14409*r-6461*w-24700*e-29723*v+44862*i-14109*b:=by
      linarith
    have neg: -14409*(K-r+w)-24700≤10308*K+14409*r-6461*w-24700*e-29723*v+44862*i-14109*b:=by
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
    have lo:256≤H:=by clear * - range;omega
    have hiH:H≤256:=by clear * - range;omega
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
    have lo:256≤H:=by clear * - range;omega
    have hiH:H≤256:=by clear * - range;omega
    have hf:0≤10308*K+14409*r-6461*w-24700*e-29723*v+44862*i-14109*b:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ n0 n1
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,gSpec45] at hmt ht
    have rlo:256≤ H:=by clear * - range;omega
    have rhi:H≤256:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤497832*s+487356*a+4944*H-1482000*e+207948*v+1198224*i-348708*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-603684*a+497832*y+71856*H-889200*e-1070028*v+1615032*i-507924*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
      · omega
      all_goals
        rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
    unfold y at cutW
    have cutY:0≤-7842*a+31432*y+3746*H-148200*e-54642*v+176400*i-53730*b:=by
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
      · linarith
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤497832*s+487356*a+1752*H-1482000*e+207948*v+1198224*i-348708*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith
      · have slopeW: -432*a+240*y+48*H-1116*i-1224≤36*ρ:=by unfold y;linarith
        have cutWZ6:0≤-603684*a+497832*y-3192*H-889200*e-1070028*v+1615032*i-507924*b+4464*ρ:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
          clear_value y
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold y at cutWZ6
        linarith
      · rcases h7 h u.1 with h7|h7
        · have slopeW: -432*a+240*y+120*H-1116*i-1224≤36*ρ:=by unfold y;linarith
          have cutWZ7:0≤-603684*a+497832*y-11508*H-889200*e-1070028*v+1615032*i-507924*b+4464*ρ:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
            clear_value y
            rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
            · omega
            all_goals
              rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
          unfold y at cutWZ7
          linarith
        · have slopeW: -432*a+240*y+192*H-1116*i-1224≤36*ρ:=by unfold y;linarith
          have cutWZ8:0≤-603684*a+497832*y+7104*H-889200*e-1070028*v+1615032*i-507924*b+4464*ρ:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
            clear_value y
            rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
            · omega
            all_goals
              rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
          unfold y at cutWZ8
          linarith
    · have vm:=hmt (by linarith)
      rcases hmt2 h.1 with u|u|u
      · linarith
      · linarith
      · have slopeW: -432*a+240*y+24*H-1116*i-1224≤36*ρ:=by unfold y;linarith
        have cutWZ11:0≤-603684*a+497832*y+888*H-889200*e-1070028*v+1615032*i-507924*b+4464*ρ:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
          clear_value y
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold y at cutWZ11
        linarith
    · have vm:=hmt (by linarith)
      rcases hmt3 h.1 with u|u|u
      · linarith
      · linarith
      · linarith
    · have vm:=hmt (by linarith)
      by_cases lg:G≤5*H
      all_goals linarith

end
section
theorem Point39.validG50512OneU0:Valid49 (-512) gSpec45 ⟨31001,43130,19409,23001,74100,1573,2264,0,0,0,89149,146404,79904,148200,1552⟩ 374:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ n0 n1
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.Zero45 at cost
    clear hsp

    have zlo:512≤H:=by clear * - range;omega
    obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
    clear qn50
    have pos:31001*(K-r+w)≤31001*K+43130*r-19409*w-74100*e-89149*v+146404*i-79904*b:=by
      linarith
    have neg: -43130*(K-r+w)-74100≤31001*K+43130*r-19409*w-74100*e-89149*v+146404*i-79904*b:=by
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
    have hf:0≤31001*K+43130*r-19409*w+74100*e-89149*v+146404*i-79904*b:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ n0 n1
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
    have cutU:0≤1494492*s+1458876*a+2181*H+4446000*e+629028*v+4300764*i-3299748*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-1814760*a+1494492*y+201573*H+2667600*e-3209364*v+5270544*i-2876544*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤-23451*a+94077*y+9216*H+444600*e-162882*v+599415*i-386421*b:=by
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
        have cutUM3:0≤1494492*s+1458876*a-3561*H+4446000*e+629028*v+4300764*i-3299748*b:=by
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
        have cutUM5:0≤1494492*s+1458876*a-9303*H+4446000*e+629028*v+4300764*i-3299748*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith
      · have modH:(y+1024)%3=0:=by clear * - yi h range;omega
        have slopeW: -432*a+240*y+48*H-1116*i-1224≤36*ρ:=by unfold y;linarith
        have cutWM1Z6:0≤-1814760*a+1494492*y-18006*H+2667600*e-3209364*v+5270544*i-2876544*b+13464*ρ:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH slopeW n0 rlo rhi
          clear_value y
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold y at cutWM1Z6
        linarith
      · rcases h7 h u.1 with h7|h7
        · have modH:(y+1024)%3=0:=by clear * - yi h range;omega
          have slopeW: -432*a+240*y+120*H-1116*i-1224≤36*ρ:=by unfold y;linarith
          have cutWM1Z7:0≤-1814760*a+1494492*y-43989*H+2667600*e-3209364*v+5270544*i-2876544*b+13464*ρ:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH slopeW n0 rlo rhi
            clear_value y
            rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
            · omega
            all_goals
              rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
          unfold y at cutWM1Z7
          linarith
        · have slopeW: -432*a+240*y+192*H-1116*i-1224≤36*ρ:=by unfold y;linarith
          have cutWZ8:0≤-1814760*a+1494492*y+11532*H+2667600*e-3209364*v+5270544*i-2876544*b+13464*ρ:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
            clear_value y
            rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
            · omega
            all_goals
              rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
          unfold y at cutWZ8
          linarith
    · have vm:=hmt (by linarith)
      rcases hmt2 h.1 with u|u|u
      · linarith
      · linarith
      · have slopeW: -432*a+240*y+24*H-1116*i-1224≤36*ρ:=by unfold y;linarith
        have cutWZ11:0≤-1814760*a+1494492*y-3909*H+2667600*e-3209364*v+5270544*i-2876544*b+13464*ρ:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
          clear_value y
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold y at cutWZ11
        linarith
    · have vm:=hmt (by linarith)
      rcases hmt3 h.1 with u|u|u
      · linarith
      · linarith
      · linarith
    · have vm:=hmt (by linarith)
      by_cases lg:G≤5*H
      all_goals linarith

end
section
theorem Point39.validG50512TwoU0:Valid49 (-512) gSpec45 ⟨10344,14387,6469,7657,24700,525,755,0,0,0,29716,48822,26634,49400,518⟩ 125:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ n0 n1
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.Zero45 at cost
    clear hsp

    have zlo:512≤H:=by clear * - range;omega
    obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
    clear qn50
    have pos:10344*(K-r+w)≤10344*K+14387*r-6469*w-24700*e-29716*v+48822*i-26634*b:=by
      linarith
    have neg: -14387*(K-r+w)-24700≤10344*K+14387*r-6469*w-24700*e-29716*v+48822*i-26634*b:=by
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
    have hf:0≤10344*K+14387*r-6469*w+24700*e-29716*v+48822*i-26634*b:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ n0 n1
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
    have cutU:0≤498528*s+486804*a+96*H+1482000*e+211152*v+1433736*i-1099512*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-605268*a+498528*y+69912*H+889200*e-1069776*v+1757592*i-958824*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤-7782*a+31368*y+3666*H+148200*e-54168*v+199836*i-128772*b:=by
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
      · linarith
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤498528*s+486804*a-1632*H+1482000*e+211152*v+1433736*i-1099512*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith
      · have slopeW: -432*a+240*y+48*H-1116*i-1224≤36*ρ:=by unfold y;linarith
        have cutWZ6:0≤-605268*a+498528*y-5148*H+889200*e-1069776*v+1757592*i-958824*b+4500*ρ:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
          clear_value y
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold y at cutWZ6
        linarith
      · rcases h7 h u.1 with h7|h7
        · have slopeW: -432*a+240*y+120*H-1116*i-1224≤36*ρ:=by unfold y;linarith
          have cutWZ7:0≤-605268*a+498528*y-13824*H+889200*e-1069776*v+1757592*i-958824*b+4500*ρ:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
            clear_value y
            rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
            · omega
            all_goals
              rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
          unfold y at cutWZ7
          linarith
        · have slopeW: -432*a+240*y+192*H-1116*i-1224≤36*ρ:=by unfold y;linarith
          have cutWZ8:0≤-605268*a+498528*y+4680*H+889200*e-1069776*v+1757592*i-958824*b+4500*ρ:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
            clear_value y
            rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
            · omega
            all_goals
              rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
          unfold y at cutWZ8
          linarith
    · have vm:=hmt (by linarith)
      rcases hmt2 h.1 with u|u|u
      · linarith
      · linarith
      · have slopeW: -432*a+240*y+24*H-1116*i-1224≤36*ρ:=by unfold y;linarith
        have cutWZ11:0≤-605268*a+498528*y+468*H+889200*e-1069776*v+1757592*i-958824*b+4500*ρ:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
          clear_value y
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold y at cutWZ11
        linarith
    · have vm:=hmt (by linarith)
      rcases hmt3 h.1 with u|u|u
      · linarith
      · linarith
      · linarith
    · have vm:=hmt (by linarith)
      by_cases lg:G≤5*H
      all_goals linarith

end
section
theorem Point39.validG501024OneU0:Valid49 1024 gSpec45 ⟨10327,14390,6481,7625,24700,499,731,0,0,0,29716,48816,26642,33600,524⟩ 125:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ n0 n1
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.Zero45 at cost
    clear hsp

    have zlo:1024≤H:=by clear * - range;omega
    obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
    clear qn50
    have pos:10327*(K-r+w)≤10327*K+14390*r-6481*w-24700*e-29716*v+48816*i-26642*b:=by
      linarith
    have neg: -14390*(K-r+w)-24700≤10327*K+14390*r-6481*w-24700*e-29716*v+48816*i-26642*b:=by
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
    have lo:1024≤H:=by clear * - range;omega
    have hiH:H≤1024:=by clear * - range;omega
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
    have lo:1024≤H:=by clear * - range;omega
    have hiH:H≤1024:=by clear * - range;omega
    have hf:0≤10327*K+14390*r-6481*w+8900*e-29716*v+48816*i-26642*b:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ n0 n1
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,gSpec45] at hmt ht
    have rlo:1024≤ H:=by clear * - range;omega
    have rhi:H≤1024:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤498300*s+486420*a+105*H+534000*e+210240*v+1434060*i-1100220*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-605088*a+498300*y+68823*H+320400*e-1069776*v+1757376*i-959112*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤-7905*a+31415*y+3238*H+53400*e-54372*v+199953*i-128871*b:=by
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
      · have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM1:0≤498300*s+486420*a-45*H+534000*e+210240*v+1434060*i-1100220*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold s at cutUM1
        linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · have modH:(y+2048)%3=0:=by clear * - yi h range;omega
        have slopeW: -432*a+240*y+48*H-1116*i-1224≤36*ρ:=by unfold y;linarith
        have cutWM1Z6:0≤-605088*a+498300*y-5874*H+320400*e-1069776*v+1757376*i-959112*b+4500*ρ:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH slopeW n0 rlo rhi
          clear_value y
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold y at cutWM1Z6
        linarith
      · rcases h7 h u.1 with h7|h7
        · have slopeW: -432*a+240*y+120*H-1116*i-1224≤36*ρ:=by unfold y;linarith
          have cutWZ7:0≤-605088*a+498300*y-14703*H+320400*e-1069776*v+1757376*i-959112*b+4500*ρ:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
            clear_value y
            rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
            · omega
            all_goals
              rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
          unfold y at cutWZ7
          linarith
        · have slopeW: -432*a+240*y+192*H-1116*i-1224≤36*ρ:=by unfold y;linarith
          have cutWZ8:0≤-605088*a+498300*y+2784*H+320400*e-1069776*v+1757376*i-959112*b+4500*ρ:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
            clear_value y
            rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
            · omega
            all_goals
              rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
          unfold y at cutWZ8
          linarith
    · have vm:=hmt (by linarith)
      rcases hmt2 h.1 with u|u|u
      · linarith
      · linarith
      · have slopeW: -432*a+240*y+24*H-1116*i-1224≤36*ρ:=by unfold y;linarith
        have cutWZ11:0≤-605088*a+498300*y-759*H+320400*e-1069776*v+1757376*i-959112*b+4500*ρ:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
          clear_value y
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold y at cutWZ11
        linarith
    · have vm:=hmt (by linarith)
      rcases hmt3 h.1 with u|u|u
      · linarith
      · linarith
      · linarith
    · have vm:=hmt (by linarith)
      by_cases lg:G≤5*H
      all_goals linarith

end
section
theorem Point39.validG50512BigU0:Valid49 0 gSpec45 ⟨10325,14380,6458,7614,24700,454,729,0,0,0,29723,44855,14114,0,523⟩ 124:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ n0 n1
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.Zero45 at cost
    clear hsp

    have zlo:512≤H:=by clear * - range;omega
    obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
    clear qn50
    have pos:10325*(K-r+w)≤10325*K+14380*r-6458*w-24700*e-29723*v+44855*i-14114*b:=by
      linarith
    have neg: -14380*(K-r+w)-24700≤10325*K+14380*r-6458*w-24700*e-29723*v+44855*i-14114*b:=by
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
    have hf:0≤10325*K+14380*r-6458*w-24700*e-29723*v+44855*i-14114*b:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ n0 n1
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,gSpec45] at hmt ht
    have rlo:512≤ H:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤497856*s+486588*a+1983*H-1482000*e+208044*v+1197732*i-348984*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-604188*a+497856*y+69381*H-889200*e-1070028*v+1614780*i-508104*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo
      clear_value y
      rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
      · omega
      all_goals
        rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
    unfold y at cutW
    have cutY:0≤-7773*a+31351*y+2996*H-148200*e-54438*v+176205*i-53709*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo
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
      · linarith
      · linarith
      · linarith
      · have slopeW: -432*a+240*y+48*H-1116*i-1224≤36*ρ:=by unfold y;linarith
        have cutWZ6:0≤-604188*a+497856*y-4530*H-889200*e-1070028*v+1614780*i-508104*b+4464*ρ:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo
          clear_value y
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold y at cutWZ6
        linarith
      · rcases h7 h u.1 with h7|h7
        · have slopeW: -432*a+240*y+120*H-1116*i-1224≤36*ρ:=by unfold y;linarith
          have cutWZ7:0≤-604188*a+497856*y-13161*H-889200*e-1070028*v+1614780*i-508104*b+4464*ρ:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo
            clear_value y
            rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
            · omega
            all_goals
              rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
          unfold y at cutWZ7
          linarith
        · have slopeW: -432*a+240*y+192*H-1116*i-1224≤36*ρ:=by unfold y;linarith
          have cutWZ8:0≤-604188*a+497856*y+4452*H-889200*e-1070028*v+1614780*i-508104*b+4464*ρ:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo
            clear_value y
            rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
            · omega
            all_goals
              rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
          unfold y at cutWZ8
          linarith
    · have vm:=hmt (by linarith)
      rcases hmt2 h.1 with u|u|u
      · linarith
      · linarith
      · have slopeW: -432*a+240*y+24*H-1116*i-1224≤36*ρ:=by unfold y;linarith
        have cutWZ11:0≤-604188*a+497856*y-1401*H-889200*e-1070028*v+1614780*i-508104*b+4464*ρ:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo
          clear_value y
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold y at cutWZ11
        linarith
    · have vm:=hmt (by linarith)
      rcases hmt3 h.1 with u|u|u
      · linarith
      · linarith
      · linarith
    · have vm:=hmt (by linarith)
      by_cases lg:G≤5*H
      all_goals linarith

end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
