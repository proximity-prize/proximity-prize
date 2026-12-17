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
theorem Point39.validG50128BigU0:Valid49 128 gSpec45 ⟨103520,143489,64303,75802,247000,4129,7298,0,0,0,297238,448326,140960,0,5180⟩ 1233:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ n0 n1
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.Zero45 at cost
    clear hsp

    have zlo:128≤H:=by clear * - range;omega
    obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
    clear qn50
    have pos:103520*(K-r+w)≤103520*K+143489*r-64303*w-247000*e-297238*v+448326*i-140960*b:=by
      linarith
    have neg: -143489*(K-r+w)-247000≤103520*K+143489*r-64303*w-247000*e-297238*v+448326*i-140960*b:=by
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
    have lo:128≤H:=by clear * - range;omega
    have hiH:H≤128:=by clear * - range;omega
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
    have lo:128≤H:=by clear * - range;omega
    have hiH:H≤128:=by clear * - range;omega
    have hf:0≤103520*K+143489*r-64303*w-247000*e-297238*v+448326*i-140960*b:=by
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
    have rlo:128≤ H:=by clear * - range;omega
    have rhi:H≤128:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤4977984*s+4864572*a+127080*H-14820000*e+2077656*v+11965608*i-3479616*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-6041628*a+4977984*y+745200*H-8892000*e-10700568*v+16139736*i-5074560*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
      · omega
      all_goals
        rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
    unfold y at cutW
    have cutY:0≤-75258*a+312064*y+37268*H-1482000*e-541188*v+1758276*i-535200*b:=by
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
      · have modL:(s+3*a-3*i+4*v+b+4-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM1:0≤4977984*s+4864572*a+77352*H-14820000*e+2077656*v+11965608*i-3479616*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold s at cutUM1
        linarith
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3:0≤4977984*s+4864572*a+69768*H-14820000*e+2077656*v+11965608*i-3479616*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold s at cutUM3
        linarith
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤4977984*s+4864572*a+62184*H-14820000*e+2077656*v+11965608*i-3479616*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith
      · have slopeW: -432*a+240*y+48*H-1116*i-1224≤36*ρ:=by unfold y;linarith
        have cutWZ6:0≤-6041628*a+4977984*y-12000*H-8892000*e-10700568*v+16139736*i-5074560*b+44388*ρ:=by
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
          have cutWZ7:0≤-6041628*a+4977984*y-88968*H-8892000*e-10700568*v+16139736*i-5074560*b+44388*ρ:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
            clear_value y
            rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
            · omega
            all_goals
              rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
          unfold y at cutWZ7
          linarith
        · have slopeW: -432*a+240*y+192*H-1116*i-1224≤36*ρ:=by unfold y;linarith
          have cutWZ8:0≤-6041628*a+4977984*y+96792*H-8892000*e-10700568*v+16139736*i-5074560*b+44388*ρ:=by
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
      · have modH:(y+512)%3=0:=by clear * - yi h range;omega
        have slopeW: -432*a+240*y+24*H-1116*i-1224≤36*ρ:=by unfold y;linarith
        have cutWM2Z11:0≤-6041628*a+4977984*y+11280*H-8892000*e-10700568*v+16139736*i-5074560*b+44388*ρ:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH slopeW n0 rlo rhi
          clear_value y
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold y at cutWM2Z11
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
theorem Point39.validG50256OneU0:Valid49 256 gSpec45 ⟨10350,14351,6540,7610,24700,583,724,0,0,0,29716,48835,26595,33145,524⟩ 125:=by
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
    have pos:10350*(K-r+w)≤10350*K+14351*r-6540*w-24700*e-29716*v+48835*i-26595*b:=by
      linarith
    have neg: -14351*(K-r+w)-24700≤10350*K+14351*r-6540*w-24700*e-29716*v+48835*i-26595*b:=by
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
      have rd:281≤ r:=by omega
      rcases (show r=281∨r=282∨r=283∨284≤ r by omega) with rr|rr|rr|rr
      all_goals
        by_cases ii:i=1
        · by_cases bb:b=1 <;> omega
        by_cases vv:v=1
        · omega
        by_cases ee:e=1
        all_goals
          first | linarith | omega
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
    have hf:0≤10350*K+14351*r-6540*w+8445*e-29716*v+48835*i-26595*b:=by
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
    have cutU:0≤499092*s+483876*a+360*H+506700*e+213408*v+1432824*i-1096608*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-608040*a+499092*y+67302*H+304020*e-1069776*v+1758060*i-957420*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤-8190*a+31432*y+3512*H+50670*e-54096*v+199860*i-128520*b:=by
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
      · have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM1:0≤499092*s+483876*a-3864*H+506700*e+213408*v+1432824*i-1096608*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM1
        linarith
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3:0≤499092*s+483876*a-3816*H+506700*e+213408*v+1432824*i-1096608*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM3
        linarith
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤499092*s+483876*a-3768*H+506700*e+213408*v+1432824*i-1096608*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith
      · have modH:(y+512)%3=0:=by clear * - yi h range;omega
        have slopeW: -432*a+240*y+48*H-1116*i-1224≤36*ρ:=by unfold y;linarith
        have cutWM1Z6:0≤-608040*a+499092*y-8412*H+304020*e-1069776*v+1758060*i-957420*b+4500*ρ:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH slopeW n0 rlo rhi
          clear_value y
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold y at cutWM1Z6
        linarith
      · rcases h7 h u.1 with h7|h7
        · have modH:(y+512)%3=0:=by clear * - yi h range;omega
          have slopeW: -432*a+240*y+120*H-1116*i-1224≤36*ρ:=by unfold y;linarith
          have cutWM1Z7:0≤-608040*a+499092*y-16782*H+304020*e-1069776*v+1758060*i-957420*b+4500*ρ:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH slopeW n0 rlo rhi
            clear_value y
            rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
            · omega
            all_goals
              rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
          unfold y at cutWM1Z7
          linarith
        · have slopeW: -432*a+240*y+192*H-1116*i-1224≤36*ρ:=by unfold y;linarith
          have cutWZ8:0≤-608040*a+499092*y+912*H+304020*e-1069776*v+1758060*i-957420*b+4500*ρ:=by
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
        have cutWZ11:0≤-608040*a+499092*y+258*H+304020*e-1069776*v+1758060*i-957420*b+4500*ρ:=by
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
theorem Point39.validG50256TwoU0:Valid49 256 gSpec45 ⟨10350,14351,6540,7610,24700,583,724,0,0,0,29716,48835,26595,33145,524⟩ 125:=by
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
    have pos:10350*(K-r+w)≤10350*K+14351*r-6540*w-24700*e-29716*v+48835*i-26595*b:=by
      linarith
    have neg: -14351*(K-r+w)-24700≤10350*K+14351*r-6540*w-24700*e-29716*v+48835*i-26595*b:=by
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
      have rd:281≤ r:=by omega
      rcases (show r=281∨r=282∨r=283∨284≤ r by omega) with rr|rr|rr|rr
      all_goals
        by_cases ii:i=1
        · by_cases bb:b=1 <;> omega
        by_cases vv:v=1
        · omega
        by_cases ee:e=1
        all_goals
          first | linarith | omega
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
    have hf:0≤10350*K+14351*r-6540*w+8445*e-29716*v+48835*i-26595*b:=by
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
    have cutU:0≤499092*s+483876*a+360*H+506700*e+213408*v+1432824*i-1096608*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-608040*a+499092*y+67302*H+304020*e-1069776*v+1758060*i-957420*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤-8190*a+31432*y+3512*H+50670*e-54096*v+199860*i-128520*b:=by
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
      · have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM1:0≤499092*s+483876*a-3864*H+506700*e+213408*v+1432824*i-1096608*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM1
        linarith
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3:0≤499092*s+483876*a-3816*H+506700*e+213408*v+1432824*i-1096608*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM3
        linarith
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤499092*s+483876*a-3768*H+506700*e+213408*v+1432824*i-1096608*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith
      · have modH:(y+512)%3=0:=by clear * - yi h range;omega
        have slopeW: -432*a+240*y+48*H-1116*i-1224≤36*ρ:=by unfold y;linarith
        have cutWM1Z6:0≤-608040*a+499092*y-8412*H+304020*e-1069776*v+1758060*i-957420*b+4500*ρ:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH slopeW n0 rlo rhi
          clear_value y
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold y at cutWM1Z6
        linarith
      · rcases h7 h u.1 with h7|h7
        · have modH:(y+512)%3=0:=by clear * - yi h range;omega
          have slopeW: -432*a+240*y+120*H-1116*i-1224≤36*ρ:=by unfold y;linarith
          have cutWM1Z7:0≤-608040*a+499092*y-16782*H+304020*e-1069776*v+1758060*i-957420*b+4500*ρ:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH slopeW n0 rlo rhi
            clear_value y
            rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
            · omega
            all_goals
              rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
          unfold y at cutWM1Z7
          linarith
        · have slopeW: -432*a+240*y+192*H-1116*i-1224≤36*ρ:=by unfold y;linarith
          have cutWZ8:0≤-608040*a+499092*y+912*H+304020*e-1069776*v+1758060*i-957420*b+4500*ρ:=by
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
        have cutWZ11:0≤-608040*a+499092*y+258*H+304020*e-1069776*v+1758060*i-957420*b+4500*ρ:=by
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
theorem Point39.validG50256ThreeU0:Valid49 256 gSpec45 ⟨10336,14373,6529,7612,24700,565,733,0,0,0,29716,48837,26617,27189,521⟩ 125:=by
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
    have pos:10336*(K-r+w)≤10336*K+14373*r-6529*w-24700*e-29716*v+48837*i-26617*b:=by
      linarith
    have neg: -14373*(K-r+w)-24700≤10336*K+14373*r-6529*w-24700*e-29716*v+48837*i-26617*b:=by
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
    have hf:0≤10336*K+14373*r-6529*w+2489*e-29716*v+48837*i-26617*b:=by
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
    have cutU:0≤498888*s+484764*a+1980*H+149340*e+212592*v+1433556*i-1098132*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-607140*a+498888*y+67824*H+89604*e-1069776*v+1758132*i-958212*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤-8166*a+31468*y+3512*H+14934*e-54264*v+199998*i-128694*b:=by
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
      · have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM1:0≤498888*s+484764*a-696*H+149340*e+212592*v+1433556*i-1098132*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold s at cutUM1
        linarith
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3:0≤498888*s+484764*a-1944*H+149340*e+212592*v+1433556*i-1098132*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM3
        linarith
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤498888*s+484764*a-3192*H+149340*e+212592*v+1433556*i-1098132*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith
      · have modH:(y+512)%3=0:=by clear * - yi h range;omega
        have slopeW: -432*a+240*y+48*H-1116*i-1224≤36*ρ:=by unfold y;linarith
        have cutWM1Z6:0≤-607140*a+498888*y-7416*H+89604*e-1069776*v+1758132*i-958212*b+4500*ρ:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH slopeW n0 rlo rhi
          clear_value y
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold y at cutWM1Z6
        linarith
      · rcases h7 h u.1 with h7|h7
        · have modH:(y+512)%3=0:=by clear * - yi h range;omega
          have slopeW: -432*a+240*y+120*H-1116*i-1224≤36*ρ:=by unfold y;linarith
          have cutWM1Z7:0≤-607140*a+498888*y-15804*H+89604*e-1069776*v+1758132*i-958212*b+4500*ρ:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH slopeW n0 rlo rhi
            clear_value y
            rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
            · omega
            all_goals
              rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
          unfold y at cutWM1Z7
          linarith
        · have slopeW: -432*a+240*y+192*H-1116*i-1224≤36*ρ:=by unfold y;linarith
          have cutWZ8:0≤-607140*a+498888*y+2196*H+89604*e-1069776*v+1758132*i-958212*b+4500*ρ:=by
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
        have cutWZ11:0≤-607140*a+498888*y+216*H+89604*e-1069776*v+1758132*i-958212*b+4500*ρ:=by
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
theorem Point39.validG50256FourU0:Valid49 256 gSpec45 ⟨30953,43156,19524,22883,74100,1600,2245,0,0,0,89170,134707,42484,55987,1546⟩ 370:=by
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
    have pos:30953*(K-r+w)≤30953*K+43156*r-19524*w-74100*e-89170*v+134707*i-42484*b:=by
      linarith
    have neg: -43156*(K-r+w)-74100≤30953*K+43156*r-19524*w-74100*e-89170*v+134707*i-42484*b:=by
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
    have hf:0≤30953*K+43156*r-19524*w-18113*e-89170*v+134707*i-42484*b:=by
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
    have cutU:0≤1495032*s+1456476*a+2100*H-1086780*e+629928*v+3597324*i-1054008*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-1817172*a+1495032*y+199017*H-652068*e-3210120*v+4849452*i-1529424*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
      · omega
      all_goals
        rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
    unfold y at cutW
    have cutY:0≤-24285*a+94407*y+8886*H-108678*e-163584*v+529665*i-162045*b:=by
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
      · have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3:0≤1495032*s+1456476*a-951*H-1086780*e+629928*v+3597324*i-1054008*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold s at cutUM3
        linarith
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤1495032*s+1456476*a-10833*H-1086780*e+629928*v+3597324*i-1054008*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith
      · have modH:(y+512)%3=0:=by clear * - yi h range;omega
        have slopeW: -432*a+240*y+48*H-1116*i-1224≤36*ρ:=by unfold y;linarith
        have cutWM1Z6:0≤-1817172*a+1495032*y-19230*H-652068*e-3210120*v+4849452*i-1529424*b+13320*ρ:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH slopeW n0 rlo rhi
          clear_value y
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold y at cutWM1Z6
        linarith
      · rcases h7 h u.1 with h7|h7
        · have modH:(y+512)%3=0:=by clear * - yi h range;omega
          have slopeW: -432*a+240*y+120*H-1116*i-1224≤36*ρ:=by unfold y;linarith
          have cutWM1Z7:0≤-1817172*a+1495032*y-44097*H-652068*e-3210120*v+4849452*i-1529424*b+13320*ρ:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH slopeW n0 rlo rhi
            clear_value y
            rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
            · omega
            all_goals
              rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
          unfold y at cutWM1Z7
          linarith
        · have slopeW: -432*a+240*y+192*H-1116*i-1224≤36*ρ:=by unfold y;linarith
          have cutWZ8:0≤-1817172*a+1495032*y+11856*H-652068*e-3210120*v+4849452*i-1529424*b+13320*ρ:=by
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
        have cutWZ11:0≤-1817172*a+1495032*y-4377*H-652068*e-3210120*v+4849452*i-1529424*b+13320*ρ:=by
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
theorem Point39.validG50256FiveU0:Valid49 256 gSpec45 ⟨10312,14389,6494,7626,24700,502,748,0,0,0,29723,44885,14146,13332,515⟩ 124:=by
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
    have pos:10312*(K-r+w)≤10312*K+14389*r-6494*w-24700*e-29723*v+44885*i-14146*b:=by
      linarith
    have neg: -14389*(K-r+w)-24700≤10312*K+14389*r-6494*w-24700*e-29723*v+44885*i-14146*b:=by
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
    have hf:0≤10312*K+14389*r-6494*w-11368*e-29723*v+44885*i-14146*b:=by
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
    have cutU:0≤498084*s+485892*a+858*H-682080*e+208956*v+1198848*i-350676*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-605016*a+498084*y+66132*H-409248*e-1070028*v+1615860*i-509256*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
      · omega
      all_goals
        rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
    unfold y at cutW
    have cutY:0≤-8028*a+31454*y+2674*H-68208*e-54594*v+176502*i-53940*b:=by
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
        have cutUM5:0≤498084*s+485892*a-2466*H-682080*e+208956*v+1198848*i-350676*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith
      · have modH:(y+512)%3=0:=by clear * - yi h range;omega
        have slopeW: -432*a+240*y+48*H-1116*i-1224≤36*ρ:=by unfold y;linarith
        have cutWM1Z6:0≤-605016*a+498084*y-5712*H-409248*e-1070028*v+1615860*i-509256*b+4464*ρ:=by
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
          have cutWZ7:0≤-605016*a+498084*y-13992*H-409248*e-1070028*v+1615860*i-509256*b+4464*ρ:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py slopeW n0 rlo rhi
            clear_value y
            rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
            · omega
            all_goals
              rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
          unfold y at cutWZ7
          linarith
        · have slopeW: -432*a+240*y+192*H-1116*i-1224≤36*ρ:=by unfold y;linarith
          have cutWZ8:0≤-605016*a+498084*y+4656*H-409248*e-1070028*v+1615860*i-509256*b+4464*ρ:=by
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
        have cutWZ11:0≤-605016*a+498084*y-2316*H-409248*e-1070028*v+1615860*i-509256*b+4464*ρ:=by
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
      · have modL:(s+3*a-3*i+4*v+b+0-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM16:0≤498084*s+485892*a+420*H-682080*e+208956*v+1198848*i-350676*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega
        unfold s at cutUM16
        linarith
      · linarith
    · have vm:=hmt (by linarith)
      by_cases lg:G≤5*H
      all_goals linarith

end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
