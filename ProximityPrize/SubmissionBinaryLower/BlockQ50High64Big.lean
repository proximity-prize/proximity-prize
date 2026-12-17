import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.EDApplyFast47
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open Point39

section
theorem Point39.validQ50Flat128Mid:ValidD50 128 0 (dSpec47 0) ⟨276691,341290,96801,258761,186766,5343,36681,7931,0,0,430733,1178000,373252,0,1054⟩ 7453:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [ZeroED47,oneED47] at cost
    clear hsp

    have zlo:128≤H:=by clear * - range;omega
    obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
    clear qn50
    have repay:336315*(K-r+w)-253402≤276691*K+341290*r-96801*w-186766*e-430733*v+1178000*i-373252*b+7453*ρ:=by
      linarith
    have pos:276691*(K-r+w)≤276691*K+341290*r-96801*w-186766*e-430733*v+1178000*i-373252*b:=by
      linarith
    have neg: -341290*(K-r+w)-186766≤276691*K+341290*r-96801*w-186766*e-430733*v+1178000*i-373252*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -341290*(K-r+w)≤276691*K+341290*r-96801*w-186766*e-430733*v+1178000*i-373252*b:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e-i≤K+w:=by clear * - tm hp he vw src hi hv;omega
      linarith
    rcases cost with h|h|h|h|h|h
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · linarith
    · linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · by_cases eq:4*(K-r+w)= -2*H
      · have bg:=negE (by clear * - eq mod16;omega)
        linarith
      have more:4*(K-r+w)≤ -2*H-4:=by clear * - h eq mod16;omega
      linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [FarED47] at hY
    obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    clear qn50
    have lo:128≤H:=by clear * - range;omega
    have hiH:H≤128:=by clear * - range;omega
    rcases hY with hY|hY
    · have hq:=hfar (by clear * - hH hY;omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        linarith
    rcases hcase with h|h
    · linarith
    · rcases parity with pa|pa|pa <;> linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,dSpec47] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    clear qn50
    have lo:128≤H:=by clear * - range;omega
    have hiH:H≤128:=by clear * - range;omega
    have hf:0≤276691*K+341290*r-96801*w-186766*e-430733*v+1178000*i-373252*b:=by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm:r≤1
      · by_cases rr:r=1
        · have:=hw1 rr
          omega
        omega
      by_cases odd:e=1
      · have ge:3≤ r:=by omega
        linarith
      have even:e=0:=by omega
      linarith
    rcases hG with h|h|h
    · have hd:=hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith
      · rcases hM with hm|hm <;> linarith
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
        linarith
      · linarith
      · have hh:=hhi big
        linarith
      · linarith
    · have hY:=hY0 (by clear * - h hH;omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big:4*G-H < M
      · have hh:=hhi big
        linarith
      · linarith
      · have hh:=hhi big
        linarith
      · linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤7453) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,dSpec47] at hmt ht
    have rlo:128≤ H:=by clear * - range;omega
    have rhi:H≤128:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤11897676*s+13283508*a+1180530*H-11205960*e+21746724*v+34986972*i-10497444*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-13445712*a+11897676*y+189*H-6723576*e-15506388*v+42408000*i-13437072*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤249267*a+599491*y+215702*H-1120596*e+735894*v+4577781*i-1409439*b:=by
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
      · have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3:0≤11897676*s+13283508*a-162723*H-11205960*e+21746724*v+34986972*i-10497444*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM3
        linarith
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤11897676*s+13283508*a-151869*H-11205960*e+21746724*v+34986972*i-10497444*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith
      · linarith
      · rcases h7 h u.1 with h7|h7
        · have modH:(y+256)%3=0:=by clear * - yi h range;omega
          have cutWM1:0≤-13445712*a+11897676*y-58779*H-6723576*e-15506388*v+42408000*i-13437072*b:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
            clear_value y
            by_cases vv:v=1
            · have:=va vv
              omega
            by_cases ii:i=1
            · by_cases bb:b=1 <;> omega
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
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

end
section
theorem Point39.validQ50Flat128Big:ValidD50 128 0 (dSpec47 0) ⟨8913,16028,0,14184,24700,0,2582,698,0,0,0,73350,4634,0,23⟩ 1388:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [ZeroED47,oneED47] at cost
    clear hsp

    have zlo:128≤H:=by clear * - range;omega
    obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
    clear qn50
    have repay:20017*(K-r+w)-47192≤8913*K+16028*r-24700*e+73350*i-4634*b+1388*ρ:=by
      linarith
    have pos:8913*(K-r+w)≤8913*K+16028*r-24700*e+73350*i-4634*b:=by
      linarith
    have neg: -16028*(K-r+w)-24700≤8913*K+16028*r-24700*e+73350*i-4634*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -16028*(K-r+w)≤8913*K+16028*r-24700*e+73350*i-4634*b:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e-i≤K+w:=by clear * - tm hp he vw src hi hv;omega
      linarith
    rcases cost with h|h|h|h|h|h
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · linarith
    · linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · by_cases eq:4*(K-r+w)= -2*H
      · have bg:=negE (by clear * - eq mod16;omega)
        linarith
      have more:4*(K-r+w)≤ -2*H-4:=by clear * - h eq mod16;omega
      linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [FarED47] at hY
    obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    clear qn50
    have lo:128≤H:=by clear * - range;omega
    have hiH:H≤128:=by clear * - range;omega
    rcases hY with hY|hY
    · have hq:=hfar (by clear * - hH hY;omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        linarith
    rcases hcase with h|h
    · linarith
    · rcases parity with pa|pa|pa <;> linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,dSpec47] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    clear qn50
    have lo:128≤H:=by clear * - range;omega
    have hiH:H≤128:=by clear * - range;omega
    have hf:0≤8913*K+16028*r-24700*e+73350*i-4634*b:=by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm:r≤1
      · by_cases rr:r=1
        · have:=hw1 rr
          omega
        omega
      by_cases odd:e=1
      · have ge:3≤ r:=by omega
        linarith
      have even:e=0:=by omega
      linarith
    rcases hG with h|h|h
    · have hd:=hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith
      · rcases hM with hm|hm <;> linarith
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
        linarith
      · linarith
      · have hh:=hhi big
        linarith
      · linarith
    · have hY:=hY0 (by clear * - h hH;omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big:4*G-H < M
      · have hh:=hhi big
        linarith
      · linarith
      · have hh:=hhi big
        linarith
      · linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤1388) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,dSpec47] at hmt ht
    have rlo:128≤ H:=by clear * - range;omega
    have rhi:H≤128:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤406248*s+683964*a+11961*H-1482000*e+1624992*v+3182256*i+128208*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-320868*a+406248*y+8895*H-889200*e+2640600*i-166824*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤26739*a+23143*y+30908*H-148200*e+106956*v+359883*i-1065*b:=by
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
      · linarith
      · linarith
      · rcases h7 h u.1 with h7|h7
        · linarith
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

end
section
theorem Point39.validQ50Flat256Two:ValidD50 256 0 (dSpec47 0) ⟨114262,132979,51211,90450,247000,4667,10690,4273,0,0,297282,449203,201962,494000,417⟩ 1267:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [ZeroED47,oneED47] at cost
    clear hsp

    have zlo:256≤H:=by clear * - range;omega
    obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
    clear qn50
    have repay:124398*(K-r+w)-43078≤114262*K+132979*r-51211*w-247000*e-297282*v+449203*i-201962*b+1267*ρ:=by
      linarith
    have pos:114262*(K-r+w)≤114262*K+132979*r-51211*w-247000*e-297282*v+449203*i-201962*b:=by
      linarith
    have neg: -132979*(K-r+w)-247000≤114262*K+132979*r-51211*w-247000*e-297282*v+449203*i-201962*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -132979*(K-r+w)≤114262*K+132979*r-51211*w-247000*e-297282*v+449203*i-201962*b:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e-i≤K+w:=by clear * - tm hp he vw src hi hv;omega
      linarith
    rcases cost with h|h|h|h|h|h
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · linarith
    · linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · by_cases eq:4*(K-r+w)= -2*H
      · have bg:=negE (by clear * - eq mod16;omega)
        linarith
      have more:4*(K-r+w)≤ -2*H-4:=by clear * - h eq mod16;omega
      linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [FarED47] at hY
    obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    clear qn50
    have lo:256≤H:=by clear * - range;omega
    have hiH:H≤256:=by clear * - range;omega
    rcases hY with hY|hY
    · have hq:=hfar (by clear * - hH hY;omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        linarith
    rcases hcase with h|h
    · linarith
    · rcases parity with pa|pa|pa <;> linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,dSpec47] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    clear qn50
    have lo:256≤H:=by clear * - range;omega
    have hiH:H≤256:=by clear * - range;omega
    have hf:0≤114262*K+132979*r-51211*w+247000*e-297282*v+449203*i-201962*b:=by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm:r≤1
      · by_cases rr:r=1
        · have:=hw1 rr
          omega
        omega
      by_cases odd:e=1
      · have ge:3≤ r:=by omega
        linarith
      have even:e=0:=by omega
      linarith
    rcases hG with h|h|h
    · have hd:=hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith
      · rcases hM with hm|hm <;> linarith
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
        linarith
      · linarith
      · have hh:=hhi big
        linarith
      · linarith
    · have hY:=hY0 (by clear * - h hH;omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big:4*G-H < M
      · have hh:=hhi big
        linarith
      · linarith
      · have hh:=hhi big
        linarith
      · linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤1267) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,dSpec47] at hmt ht
    have rlo:256≤ H:=by clear * - range;omega
    have rhi:H≤256:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤4952568*s+4929324*a+292500*H+14820000*e+1973352*v+12094476*i-7165152*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-5957028*a+4952568*y+4890*H+8892000*e-10702152*v+16171308*i-7270632*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤35520*a+254118*y+72840*H+1482000*e-412548*v+1666860*i-868986*b:=by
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
        have cutUM3:0≤4952568*s+4929324*a-60414*H+14820000*e+1973352*v+12094476*i-7165152*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
        unfold s at cutUM3
        linarith
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤4952568*s+4929324*a-21522*H+14820000*e+1973352*v+12094476*i-7165152*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
        unfold s at cutUM5
        linarith
      · linarith
      · rcases h7 h u.1 with h7|h7
        · have modH:(y+512)%3=0:=by clear * - yi h range;omega
          have cutWM1:0≤-5957028*a+4952568*y-20118*H+8892000*e-10702152*v+16171308*i-7270632*b:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
            clear_value y
            by_cases vv:v=1
            · have:=va vv
              omega
            by_cases ii:i=1
            · by_cases bb:b=1 <;> omega
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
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

end
section
theorem Point39.validQ50Flat512Big:ValidD50 0 0 (dSpec47 0) ⟨4375,8040,0,7091,12350,0,1287,358,0,0,0,31483,0,0,11⟩ 630:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [ZeroED47,oneED47] at cost
    clear hsp

    have zlo:512≤H:=by clear * - range;omega
    obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
    clear qn50
    have repay:9415*(K-r+w)-21420≤4375*K+8040*r-12350*e+31483*i+630*ρ:=by
      linarith
    have pos:4375*(K-r+w)≤4375*K+8040*r-12350*e+31483*i:=by
      linarith
    have neg: -8040*(K-r+w)-12350≤4375*K+8040*r-12350*e+31483*i:=by
      linarith
    have negE:(K-r+w)%2=0 → -8040*(K-r+w)≤4375*K+8040*r-12350*e+31483*i:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e-i≤K+w:=by clear * - tm hp he vw src hi hv;omega
      linarith
    rcases cost with h|h|h|h|h|h
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · linarith
    · linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · by_cases eq:4*(K-r+w)= -2*H
      · have bg:=negE (by clear * - eq mod16;omega)
        linarith
      have more:4*(K-r+w)≤ -2*H-4:=by clear * - h eq mod16;omega
      linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [FarED47] at hY
    obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    clear qn50
    have lo:512≤H:=by clear * - range;omega
    rcases hY with hY|hY
    · have hq:=hfar (by clear * - hH hY;omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        linarith
    rcases hcase with h|h
    · linarith
    · rcases parity with pa|pa|pa <;> linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,dSpec47] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    clear qn50
    have lo:512≤H:=by clear * - range;omega
    have hf:0≤4375*K+8040*r-12350*e+31483*i:=by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm:r≤1
      · by_cases rr:r=1
        · have:=hw1 rr
          omega
        omega
      by_cases odd:e=1
      · have ge:3≤ r:=by omega
        linarith
      have even:e=0:=by omega
      linarith
    rcases hG with h|h|h
    · have hd:=hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith
      · rcases hM with hm|hm <;> linarith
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
        linarith
      · linarith
      · have hh:=hhi big
        linarith
      · linarith
    · have hY:=hY0 (by clear * - h hH;omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big:4*G-H < M
      · have hh:=hhi big
        linarith
      · linarith
      · have hh:=hhi big
        linarith
      · linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤630) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,dSpec47] at hmt ht
    have rlo:512≤ H:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤201480*s+341940*a+5175*H-741000*e+805920*v+1284540*i+201480*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-157500*a+201480*y+2937*H-444600*e+1133388*i:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤13125*a+11705*y+14590*H-74100*e+52500*v+149523*i+13125*b:=by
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
      · linarith
      · rcases h7 h u.1 with h7|h7
        · linarith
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

end
section
theorem Point39.validQ50High32Mid:ValidD50 32 3 (dSpec47 3) ⟨57005,66736,44003,29571,111798,12911,1624,1834,0,0,148633,222881,96530,235299,211⟩ 587:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [ZeroED47,oneED47] at cost
    clear hsp

    have zlo:32≤H:=by clear * - range;omega
    obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
    clear qn50
    have repay:61701*(K-r+w)-19958≤57005*K+66736*r-44003*w-111798*e-148633*v+222881*i-96530*b+587*ρ:=by
      linarith
    have pos:57005*(K-r+w)≤57005*K+66736*r-44003*w-111798*e-148633*v+222881*i-96530*b:=by
      linarith
    have neg: -66736*(K-r+w)-111798≤57005*K+66736*r-44003*w-111798*e-148633*v+222881*i-96530*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -66736*(K-r+w)≤57005*K+66736*r-44003*w-111798*e-148633*v+222881*i-96530*b:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e-i≤K+w:=by clear * - tm hp he vw src hi hv;omega
      linarith
    rcases cost with h|h|h|h|h|h
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · linarith
    · linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · by_cases eq:4*(K-r+w)= -2*H
      · have bg:=negE (by clear * - eq mod16;omega)
        linarith
      have more:4*(K-r+w)≤ -2*H-4:=by clear * - h eq mod16;omega
      linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [FarED47] at hY
    obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    clear qn50
    have lo:32≤H:=by clear * - range;omega
    have hiH:H≤32:=by clear * - range;omega
    rcases hY with hY|hY
    · have hq:=hfar (by clear * - hH hY;omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        linarith
    rcases hcase with h|h
    · linarith
    · rcases parity with pa|pa|pa <;> linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,dSpec47] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    clear qn50
    have lo:32≤H:=by clear * - range;omega
    have hiH:H≤32:=by clear * - range;omega
    have hf:0≤57005*K+66736*r-44003*w+123501*e-148633*v+222881*i-96530*b:=by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm:r≤1
      · by_cases rr:r=1
        · have:=hw1 rr
          omega
        omega
      by_cases odd:e=1
      · have ge:3≤ r:=by omega
        linarith
      have even:e=0:=by omega
      linarith
    rcases hG with h|h|h
    · have hd:=hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith
      · rcases hM with hm|hm <;> linarith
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
        linarith
      · linarith
      · have hh:=hhi big
        linarith
      · linarith
    · have hY:=hY0 (by clear * - h hH;omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big:4*G-H < M
      · have hh:=hhi big
        linarith
      · linarith
      · have hh:=hhi big
        linarith
      · linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤587) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,dSpec47] at hmt ht
    have rlo:32≤ H:=by clear * - range;omega
    have rhi:H≤32:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤2696988*s+2030484*a+16350*H+7410060*e+1869972*v+5281896*i-3094812*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-3636288*a+2696988*y+3066*H+4446036*e-5350788*v+8023716*i-3475080*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤-93003*a+164473*y+70234*H+741006*e-207738*v+824241*i-408165*b:=by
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
        have cutUM3:0≤2696988*s+2030484*a-80769*H+7410060*e+1869972*v+5281896*i-3094812*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
        unfold s at cutUM3
        linarith
      · have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM4:0≤2696988*s+2030484*a-151488*H+7410060*e+1869972*v+5281896*i-3094812*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
        unfold s at cutUM4
        linarith
      · have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤2696988*s+2030484*a-277827*H+7410060*e+1869972*v+5281896*i-3094812*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
        unfold s at cutUM5
        linarith
      · linarith
      · rcases h7 h u.1 with h7|h7
        · have modH:(y+64)%3=0:=by clear * - yi h range;omega
          have cutWM1:0≤-3636288*a+2696988*y-43689*H+4446036*e-5350788*v+8023716*i-3475080*b:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
            clear_value y
            by_cases vv:v=1
            · have:=va vv
              omega
            by_cases ii:i=1
            · by_cases bb:b=1 <;> omega
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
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

end
section
theorem Point39.validQ50High32Big:ValidD50 32 3 (dSpec47 3) ⟨296867,321114,207187,133818,617500,21930,0,14918,0,0,682293,1206489,540703,0,1064⟩ 3756:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [ZeroED47,oneED47] at cost
    clear hsp

    have zlo:32≤H:=by clear * - range;omega
    obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
    clear qn50
    have repay:326915*(K-r+w)-127704≤296867*K+321114*r-207187*w-617500*e-682293*v+1206489*i-540703*b+3756*ρ:=by
      linarith
    have pos:296867*(K-r+w)≤296867*K+321114*r-207187*w-617500*e-682293*v+1206489*i-540703*b:=by
      linarith
    have neg: -321114*(K-r+w)-617500≤296867*K+321114*r-207187*w-617500*e-682293*v+1206489*i-540703*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -321114*(K-r+w)≤296867*K+321114*r-207187*w-617500*e-682293*v+1206489*i-540703*b:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e-i≤K+w:=by clear * - tm hp he vw src hi hv;omega
      linarith
    rcases cost with h|h|h|h|h|h
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · linarith
    · linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · by_cases eq:4*(K-r+w)= -2*H
      · have bg:=negE (by clear * - eq mod16;omega)
        linarith
      have more:4*(K-r+w)≤ -2*H-4:=by clear * - h eq mod16;omega
      linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [FarED47] at hY
    obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    clear qn50
    have lo:32≤H:=by clear * - range;omega
    have hiH:H≤32:=by clear * - range;omega
    rcases hY with hY|hY
    · have hq:=hfar (by clear * - hH hY;omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        linarith
    rcases hcase with h|h
    · linarith
    · rcases parity with pa|pa|pa
      · have gap:e+v-i≤r-w:=by
          clear * - re hi hv he bi b0 hw so pa hH
          omega
        linarith
      · have gap:e+v-i≤r-w:=by
          clear * - re hi hv he bi b0 hw so pa hH
          omega
        linarith
      · linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,dSpec47] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    clear qn50
    have lo:32≤H:=by clear * - range;omega
    have hiH:H≤32:=by clear * - range;omega
    have hf:0≤296867*K+321114*r-207187*w-617500*e-682293*v+1206489*i-540703*b:=by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm:r≤1
      · by_cases rr:r=1
        · have:=hw1 rr
          omega
        omega
      by_cases odd:e=1
      · have ge:3≤ r:=by omega
        linarith
      have even:e=0:=by omega
      linarith
    rcases hG with h|h|h
    · have hd:=hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith
      · rcases hM with hm|hm <;> linarith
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
        linarith
      · linarith
      · have hh:=hhi big
        linarith
      · linarith
    · have hY:=hY0 (by clear * - h hH;omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big:4*G-H < M
      · have hh:=hhi big
        linarith
      · linarith
      · have hh:=hhi big
        linarith
      · linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤3756) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,dSpec47] at hmt ht
    have rlo:32≤ H:=by clear * - range;omega
    have rhi:H≤32:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤13464420*s+10150020*a+874935*H-37050000*e+12920100*v+31996080*i-18977760*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-18145944*a+13464420*y+461193*H-22230000*e-24562548*v+43433604*i-19465308*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤-352521*a+759735*y+214632*H-3705000*e-531354*v+4567131*i-2353617*b:=by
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
      · have modL:(s+3*a-3*i+4*v+b+0-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM2:0≤13464420*s+10150020*a+559830*H-37050000*e+12920100*v+31996080*i-18977760*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM2
        linarith
      · have modL:(s+3*a-3*i+4*v+b+4-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3:0≤13464420*s+10150020*a+770385*H-37050000*e+12920100*v+31996080*i-18977760*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
        unfold s at cutUM3
        linarith
      · have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM4:0≤13464420*s+10150020*a+471540*H-37050000*e+12920100*v+31996080*i-18977760*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM4
        linarith
      · linarith
      · linarith
      · rcases h7 h u.1 with h7|h7
        · linarith
        · linarith
    · have vm:=hmt (by linarith)
      rcases hmt2 h.1 with u|u|u
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+4-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM10:0≤13464420*s+10150020*a+803790*H-37050000*e+12920100*v+31996080*i-18977760*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
        unfold s at cutUM10
        linarith
      · linarith
    · have vm:=hmt (by linarith)
      rcases hmt3 h.1 with u|u|u
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+0-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM16:0≤13464420*s+10150020*a+294600*H-37050000*e+12920100*v+31996080*i-18977760*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM16
        linarith
      · linarith
    · have vm:=hmt (by linarith)
      by_cases lg:G≤5*H
      all_goals linarith

end
section
theorem Point39.validQ50High64Mid:ValidD50 64 2 (dSpec47 2) ⟨282303,335438,219015,137083,596143,48184,1531,10892,0,0,742994,1238100,610341,712446,1172⟩ 2938:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [ZeroED47,oneED47] at cost
    clear hsp

    have zlo:64≤H:=by clear * - range;omega
    obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
    clear qn50
    have repay:305807*(K-r+w)-99892≤282303*K+335438*r-219015*w-596143*e-742994*v+1238100*i-610341*b+2938*ρ:=by
      linarith
    have pos:282303*(K-r+w)≤282303*K+335438*r-219015*w-596143*e-742994*v+1238100*i-610341*b:=by
      linarith
    have neg: -335438*(K-r+w)-596143≤282303*K+335438*r-219015*w-596143*e-742994*v+1238100*i-610341*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -335438*(K-r+w)≤282303*K+335438*r-219015*w-596143*e-742994*v+1238100*i-610341*b:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e-i≤K+w:=by clear * - tm hp he vw src hi hv;omega
      linarith
    rcases cost with h|h|h|h|h|h
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · linarith
    · linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · by_cases eq:4*(K-r+w)= -2*H
      · have bg:=negE (by clear * - eq mod16;omega)
        linarith
      have more:4*(K-r+w)≤ -2*H-4:=by clear * - h eq mod16;omega
      linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [FarED47] at hY
    obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    clear qn50
    have lo:64≤H:=by clear * - range;omega
    have hiH:H≤64:=by clear * - range;omega
    rcases hY with hY|hY
    · have hq:=hfar (by clear * - hH hY;omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        linarith
    rcases hcase with h|h
    · linarith
    · rcases parity with pa|pa|pa <;> linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,dSpec47] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    clear qn50
    have lo:64≤H:=by clear * - range;omega
    have hiH:H≤64:=by clear * - range;omega
    have hf:0≤282303*K+335438*r-219015*w+116303*e-742994*v+1238100*i-610341*b:=by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm:r≤1
      · by_cases rr:r=1
        · have:=hw1 rr
          omega
        omega
      by_cases odd:e=1
      · have ge:3≤ r:=by omega
        linarith
      have even:e=0:=by omega
      linarith
    rcases hG with h|h|h
    · have hd:=hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith
      · rcases hM with hm|hm <;> linarith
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
        linarith
      · linarith
      · have hh:=hhi big
        linarith
      · linarith
    · have hY:=hY0 (by clear * - h hH;omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big:4*G-H < M
      · have hh:=hhi big
        linarith
      · linarith
      · have hh:=hhi big
        linarith
      · linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤2938) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,dSpec47] at hmt ht
    have rlo:64≤ H:=by clear * - range;omega
    have rhi:H≤64:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤13428708*s+10207044*a+15570*H+6978180*e+9135192*v+33999876*i-23191752*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-18047448*a+13428708*y+287670*H+4186908*e-26747784*v+44571600*i-21972276*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤-467181*a+826603*y+301360*H+697818*e-1070328*v+4887873*i-2815137*b:=by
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
      · have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM4:0≤13428708*s+10207044*a-352608*H+6978180*e+9135192*v+33999876*i-23191752*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM4
        linarith
      · have modL:(s+3*a-3*i+4*v+b+4-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤13428708*s+10207044*a-301797*H+6978180*e+9135192*v+33999876*i-23191752*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith
      · linarith
      · rcases h7 h u.1 with h7|h7
        · have modH:(y+128)%3=0:=by clear * - yi h range;omega
          have cutWM1:0≤-18047448*a+13428708*y-264543*H+4186908*e-26747784*v+44571600*i-21972276*b:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
            clear_value y
            by_cases vv:v=1
            · have:=va vv
              omega
            by_cases ii:i=1
            · by_cases bb:b=1 <;> omega
            rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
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

end
section
theorem Point39.validQ50High64Big:ValidD50 64 2 (dSpec47 2) ⟨44143,79598,0,70583,123500,0,12139,3865,0,0,0,533793,68194,0,126⟩ 9799:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [ZeroED47,oneED47] at cost
    clear hsp

    have zlo:64≤H:=by clear * - range;omega
    obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
    clear qn50
    have repay:122535*(K-r+w)-333166≤44143*K+79598*r-123500*e+533793*i-68194*b+9799*ρ:=by
      linarith
    have pos:44143*(K-r+w)≤44143*K+79598*r-123500*e+533793*i-68194*b:=by
      linarith
    have neg: -79598*(K-r+w)-123500≤44143*K+79598*r-123500*e+533793*i-68194*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -79598*(K-r+w)≤44143*K+79598*r-123500*e+533793*i-68194*b:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e-i≤K+w:=by clear * - tm hp he vw src hi hv;omega
      linarith
    rcases cost with h|h|h|h|h|h
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · linarith
    · linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · by_cases eq:4*(K-r+w)= -2*H
      · have bg:=negE (by clear * - eq mod16;omega)
        linarith
      have more:4*(K-r+w)≤ -2*H-4:=by clear * - h eq mod16;omega
      linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [FarED47] at hY
    obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    clear qn50
    have lo:64≤H:=by clear * - range;omega
    have hiH:H≤64:=by clear * - range;omega
    rcases hY with hY|hY
    · have hq:=hfar (by clear * - hH hY;omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        linarith
    rcases hcase with h|h
    · linarith
    · rcases parity with pa|pa|pa <;> linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,dSpec47] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    clear qn50
    have lo:64≤H:=by clear * - range;omega
    have hiH:H≤64:=by clear * - range;omega
    have hf:0≤44143*K+79598*r-123500*e+533793*i-68194*b:=by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm:r≤1
      · by_cases rr:r=1
        · have:=hw1 rr
          omega
        omega
      by_cases odd:e=1
      · have ge:3≤ r:=by omega
        linarith
      have even:e=0:=by omega
      linarith
    rcases hG with h|h|h
    · have hd:=hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith
      · rcases hM with hm|hm <;> linarith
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
        linarith
      · linarith
      · have hh:=hhi big
        linarith
      · linarith
    · have hY:=hY0 (by clear * - h hH;omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big:4*G-H < M
      · have hh:=hhi big
        linarith
      · linarith
      · have hh:=hhi big
        linarith
      · linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ qn qh
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤9799) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,dSpec47] at hmt ht
    have rlo:64≤ H:=by clear * - range;omega
    have rhi:H≤64:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤2014608*s+3395244*a+101373*H-7410000*e+8058432*v+25983756*i-2077032*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-1589148*a+2014608*y+49065*H-4446000*e+19216548*i-2454984*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤132429*a+115053*y+145482*H-741000*e+529716*v+2805471*i-276735*b:=by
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
      · have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3:0≤2014608*s+3395244*a-4749*H-7410000*e+8058432*v+25983756*i-2077032*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
        unfold s at cutUM3
        linarith
      · linarith
      · linarith
      · linarith
      · rcases h7 h u.1 with h7|h7
        · linarith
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

end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
