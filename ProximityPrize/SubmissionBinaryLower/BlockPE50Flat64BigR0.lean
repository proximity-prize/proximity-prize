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
theorem Point39.validPE50High256FourR0:ValidED47 256 3 (dSpec47 3) ⟨1099608,1370693,895693,514529,2470000,178449,1107,1037,0,0,3948465,4392436,1922135,2470001,6038⟩:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [ZeroED47,oneED47] at cost
    clear hsp

    have zlo:256≤H:=by clear * - range;omega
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
    have vi0:i+v+e≤1:=by
      clear * - hi hv hv3 src he
      by_cases vv:v=1
      · have:=hv3 vv;omega
      by_cases ii:i=1
      · have:=src ii;omega
      omega
    have pos:1099608*(K-r+w)≤1099608*K+1370693*r-895693*w-2470000*e-3948465*v+4392436*i-1922135*b:=by
      linarith
    have neg: -1370693*(K-r+w)-2470000≤1099608*K+1370693*r-895693*w-2470000*e-3948465*v+4392436*i-1922135*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -1370693*(K-r+w)≤1099608*K+1370693*r-895693*w-2470000*e-3948465*v+4392436*i-1922135*b:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e+2*v≤K+w:=by
        clear * - tm hp he vw vi0 hi hv
        omega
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
    have hf:0≤1099608*K+1370693*r-895693*w+1*e-3948465*v+4392436*i-1922135*b:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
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
    have cutU:0≤53587224*s+41043612*a+60540*H+60*e-22559004*v+102784488*i-61740876*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-71830836*a+53587224*y+4293900*H+36*e-142144740*v+158127696*i-69196860*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤-2075334*a+3433164*y+1391736*H+6*e-10495494*v+16458144*i-8233986*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u:=ht h
      · linarith
      · linarith
      · linarith
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+4-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM4:0≤53587224*s+41043612*a-188544*H+60*e-22559004*v+102784488*i-61740876*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM4
        linarith
      · have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤53587224*s+41043612*a-348396*H+60*e-22559004*v+102784488*i-61740876*b:=by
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
        · have modH:(y+512)%3=0:=by clear * - yi h range;omega
          have cutWM1:0≤-71830836*a+53587224*y-195768*H+36*e-142144740*v+158127696*i-69196860*b:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
            clear_value y
            by_cases vv:v=1
            · have:=va vv
              omega
            by_cases ii:i=1
            · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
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
theorem Point39.validPE50High256BigR0:ValidED47 256 3 (dSpec47 3) ⟨329482,411619,266267,154546,741000,48903,440,104,0,0,1184539,1317741,576640,0,1816⟩:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [ZeroED47,oneED47] at cost
    clear hsp

    have zlo:256≤H:=by clear * - range;omega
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
    have vi0:i+v+e≤1:=by
      clear * - hi hv hv3 src he
      by_cases vv:v=1
      · have:=hv3 vv;omega
      by_cases ii:i=1
      · have:=src ii;omega
      omega
    have pos:329482*(K-r+w)≤329482*K+411619*r-266267*w-741000*e-1184539*v+1317741*i-576640*b:=by
      linarith
    have neg: -411619*(K-r+w)-741000≤329482*K+411619*r-266267*w-741000*e-1184539*v+1317741*i-576640*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -411619*(K-r+w)≤329482*K+411619*r-266267*w-741000*e-1184539*v+1317741*i-576640*b:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e+2*v≤K+w:=by
        clear * - tm hp he vw vi0 hi hv
        omega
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
    have hf:0≤329482*K+411619*r-266267*w-741000*e-1184539*v+1317741*i-576640*b:=by
      have hpe2:e+2*v≤r∧e+2*v-i≤r-w:=by
        clear * - he hr hs3 hp hv3 hi hv
        by_cases vv:v=1
        · have u:=hv3.2 vv
          omega
        omega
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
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
    have cutU:0≤16042200*s+12381660*a+167700*H-44460000*e-6903540*v+30937860*i-18556200*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-21446964*a+16042200*y+1411356*H-26676000*e-42643404*v+47438676*i-20759040*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤-609156*a+1026290*y+399656*H-4446000*e-3153450*v+4941108*i-2471394*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u:=ht h
      · linarith
      · linarith
      · linarith
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+4-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM4:0≤16042200*s+12381660*a+117960*H-44460000*e-6903540*v+30937860*i-18556200*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM4
        linarith
      · have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤16042200*s+12381660*a+69810*H-44460000*e-6903540*v+30937860*i-18556200*b:=by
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
        · have modH:(y+512)%3=0:=by clear * - yi h range;omega
          have cutWM1:0≤-21446964*a+16042200*y+46038*H-26676000*e-42643404*v+47438676*i-20759040*b:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
            clear_value y
            by_cases vv:v=1
            · have:=va vv
              omega
            by_cases ii:i=1
            · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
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
      · have modL:(s+3*a-3*i+4*v+b+0-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM16:0≤16042200*s+12381660*a+21000*H-44460000*e-6903540*v+30937860*i-18556200*b:=by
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
theorem Point39.validPE50High512OneR0:ValidED47 (-512) 3 (dSpec47 3) ⟨331773,409528,267447,155462,741000,52800,673,791,0,0,1231003,1317941,576640,1482000,1793⟩:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [ZeroED47,oneED47] at cost
    clear hsp

    have zlo:512≤H:=by clear * - range;omega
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
    have vi0:i+v+e≤1:=by
      clear * - hi hv hv3 src he
      by_cases vv:v=1
      · have:=hv3 vv;omega
      by_cases ii:i=1
      · have:=src ii;omega
      omega
    have pos:331773*(K-r+w)≤331773*K+409528*r-267447*w-741000*e-1231003*v+1317941*i-576640*b:=by
      linarith
    have neg: -409528*(K-r+w)-741000≤331773*K+409528*r-267447*w-741000*e-1231003*v+1317941*i-576640*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -409528*(K-r+w)≤331773*K+409528*r-267447*w-741000*e-1231003*v+1317941*i-576640*b:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e+2*v≤K+w:=by
        clear * - tm hp he vw vi0 hi hv
        omega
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
    have hiH:H≤512:=by clear * - range;omega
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
    have hiH:H≤512:=by clear * - range;omega
    have hf:0≤331773*K+409528*r-267447*w+741000*e-1231003*v+1317941*i-576640*b:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,dSpec47] at hmt ht
    have rlo:512≤ H:=by clear * - range;omega
    have rhi:H≤512:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤16086252*s+12305556*a+18690*H+44460000*e-9515172*v+30817704*i-18512148*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-21571920*a+16086252*y+1290822*H+26676000*e-44316108*v+47445876*i-20759040*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤-609363*a+1022177*y+416726*H+4446000*e-3404742*v+4921689*i-2464521*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u:=ht h
      · linarith
      · linarith
      · linarith
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM4:0≤16086252*s+12305556*a-42432*H+44460000*e-9515172*v+30817704*i-18512148*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
          rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
        unfold s at cutUM4
        linarith
      · have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤16086252*s+12305556*a-89643*H+44460000*e-9515172*v+30817704*i-18512148*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
          rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
        unfold s at cutUM5
        linarith
      · linarith
      · rcases h7 h u.1 with h7|h7
        · have modH:(y+1024)%3=0:=by clear * - yi h range;omega
          have cutWM1:0≤-21571920*a+16086252*y-7617*H+26676000*e-44316108*v+47445876*i-20759040*b:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
            clear_value y
            by_cases vv:v=1
            · have:=va vv
              omega
            by_cases ii:i=1
            · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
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
theorem Point39.validPE50High512TwoR0:ValidED47 (-512) 3 (dSpec47 3) ⟨110691,136610,89149,51720,247000,17600,225,264,0,0,396893,446006,198705,494000,598⟩:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [ZeroED47,oneED47] at cost
    clear hsp

    have zlo:512≤H:=by clear * - range;omega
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
    have vi0:i+v+e≤1:=by
      clear * - hi hv hv3 src he
      by_cases vv:v=1
      · have:=hv3 vv;omega
      by_cases ii:i=1
      · have:=src ii;omega
      omega
    have pos:110691*(K-r+w)≤110691*K+136610*r-89149*w-247000*e-396893*v+446006*i-198705*b:=by
      linarith
    have neg: -136610*(K-r+w)-247000≤110691*K+136610*r-89149*w-247000*e-396893*v+446006*i-198705*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -136610*(K-r+w)≤110691*K+136610*r-89149*w-247000*e-396893*v+446006*i-198705*b:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e+2*v≤K+w:=by
        clear * - tm hp he vw vi0 hi hv
        omega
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
    have hiH:H≤512:=by clear * - range;omega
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
    have hiH:H≤512:=by clear * - range;omega
    have hf:0≤110691*K+136610*r-89149*w+247000*e-396893*v+446006*i-198705*b:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,dSpec47] at hmt ht
    have rlo:512≤ H:=by clear * - range;omega
    have rhi:H≤512:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤5365692*s+4106676*a+19590*H+14820000*e-2350812*v+10663284*i-6556608*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-7194240*a+5365692*y+6561*H+8892000*e-14288148*v+16056216*i-7153380*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤-202821*a+340827*y+145878*H+1482000*e-1053066*v+1679817*i-860157*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u:=ht h
      · linarith
      · linarith
      · linarith
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM4:0≤5365692*s+4106676*a-252*H+14820000*e-2350812*v+10663284*i-6556608*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
          rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
        unfold s at cutUM4
        linarith
      · have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤5365692*s+4106676*a-15753*H+14820000*e-2350812*v+10663284*i-6556608*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
          rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
        unfold s at cutUM5
        linarith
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
theorem Point39.validPE50High512BigR0:ValidED47 0 3 (dSpec47 3) ⟨1100588,1369713,890075,512675,2470000,166888,0,971,0,0,3859975,4434581,1964280,0,6071⟩:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [ZeroED47,oneED47] at cost
    clear hsp

    have zlo:512≤H:=by clear * - range;omega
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
    have vi0:i+v+e≤1:=by
      clear * - hi hv hv3 src he
      by_cases vv:v=1
      · have:=hv3 vv;omega
      by_cases ii:i=1
      · have:=src ii;omega
      omega
    have pos:1100588*(K-r+w)≤1100588*K+1369713*r-890075*w-2470000*e-3859975*v+4434581*i-1964280*b:=by
      linarith
    have neg: -1369713*(K-r+w)-2470000≤1100588*K+1369713*r-890075*w-2470000*e-3859975*v+4434581*i-1964280*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -1369713*(K-r+w)≤1100588*K+1369713*r-890075*w-2470000*e-3859975*v+4434581*i-1964280*b:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e+2*v≤K+w:=by
        clear * - tm hp he vw vi0 hi hv
        omega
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
    have hf:0≤1100588*K+1369713*r-890075*w-2470000*e-3859975*v+4434581*i-1964280*b:=by
      have hpe2:e+2*v≤r∧e+2*v-i≤r-w:=by
        clear * - he hr hs3 hp hv3 hi hv
        by_cases vv:v=1
        · have u:=hv3.2 vv
          omega
        omega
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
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
    have cutU:0≤53531568*s+41154924*a+263952*H-148200000*e-17472228*v+105480156*i-64325232*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-71663868*a+53531568*y+121536*H-88920000*e-138959100*v+159644916*i-70714080*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤-2038686*a+3418988*y+1396502*H-14820000*e-9952794*v+16702194*i-8483916*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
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
theorem Point39.validPE50Flat64MidR0:ValidED47 64 0 (dSpec47 0) ⟨11452,13253,7537,6736,24700,1334,407,752,0,0,38599,43926,19221,30414,34⟩:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [ZeroED47,oneED47] at cost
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
    have vi0:i+v+e≤1:=by
      clear * - hi hv hv3 src he
      by_cases vv:v=1
      · have:=hv3 vv;omega
      by_cases ii:i=1
      · have:=src ii;omega
      omega
    have pos:11452*(K-r+w)≤11452*K+13253*r-7537*w-24700*e-38599*v+43926*i-19221*b:=by
      linarith
    have neg: -13253*(K-r+w)-24700≤11452*K+13253*r-7537*w-24700*e-38599*v+43926*i-19221*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -13253*(K-r+w)≤11452*K+13253*r-7537*w-24700*e-38599*v+43926*i-19221*b:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e+2*v≤K+w:=by
        clear * - tm hp he vw vi0 hi hv
        omega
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
    have hf:0≤11452*K+13253*r-7537*w+5714*e-38599*v+43926*i-19221*b:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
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
    have cutU:0≤524328*s+433644*a+1080*H+342840*e-218628*v+1062576*i-628932*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-683604*a+524328*y+3216*H+205704*e-1389564*v+1581336*i-691956*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤-10866*a+30128*y+5378*H+34284*e-94170*v+160488*i-80970*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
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
        have cutUM3:0≤524328*s+433644*a-8364*H+342840*e-218628*v+1062576*i-628932*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
          rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
        unfold s at cutUM3
        linarith
      · have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM4:0≤524328*s+433644*a-648*H+342840*e-218628*v+1062576*i-628932*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
          rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
        unfold s at cutUM4
        linarith
      · have modL:(s+3*a-3*i+4*v+b+4-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤524328*s+433644*a-13212*H+342840*e-218628*v+1062576*i-628932*b:=by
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
          have cutWM1:0≤-683604*a+524328*y-11184*H+205704*e-1389564*v+1581336*i-691956*b:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
            clear_value y
            by_cases vv:v=1
            · have:=va vv
              omega
            by_cases ii:i=1
            · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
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
theorem Point39.validPE50Flat64BigR0:ValidED47 64 0 (dSpec47 0) ⟨113288,133745,77296,61701,247000,10693,2541,8592,0,0,385997,445738,198705,0,307⟩:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    norm_num [ZeroED47,oneED47] at cost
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
    have vi0:i+v+e≤1:=by
      clear * - hi hv hv3 src he
      by_cases vv:v=1
      · have:=hv3 vv;omega
      by_cases ii:i=1
      · have:=src ii;omega
      omega
    have pos:113288*(K-r+w)≤113288*K+133745*r-77296*w-247000*e-385997*v+445738*i-198705*b:=by
      linarith
    have neg: -133745*(K-r+w)-247000≤113288*K+133745*r-77296*w-247000*e-385997*v+445738*i-198705*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -133745*(K-r+w)≤113288*K+133745*r-77296*w-247000*e-385997*v+445738*i-198705*b:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e+2*v≤K+w:=by
        clear * - tm hp he vw vi0 hi hv
        omega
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
    have hf:0≤113288*K+133745*r-77296*w-247000*e-385997*v+445738*i-198705*b:=by
      have hpe2:e+2*v≤r∧e+2*v-i≤r-w:=by
        clear * - he hr hs3 hp hv3 hi hv
        by_cases vv:v=1
        · have u:=hv3.2 vv
          omega
        omega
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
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
    have cutU:0≤5251404*s+4319172*a+199476*H-14820000*e-2154204*v+10990068*i-6670896*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-6861024*a+5251404*y+84900*H-8892000*e-13895892*v+16046568*i-7153380*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤-123912*a+308794*y+84496*H-1482000*e-956526*v+1654836*i-852366*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u:=ht h
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+4-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤5251404*s+4319172*a+151914*H-14820000*e-2154204*v+10990068*i-6670896*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith
      · have modH:(y+128)%3=0:=by clear * - yi h range;omega
        have cutWM1:0≤-6861024*a+5251404*y+58200*H-8892000*e-13895892*v+16046568*i-7153380*b:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
          rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
        unfold y at cutWM1
        linarith
      · rcases h7 h u.1 with h7|h7
        · have modH:(y+128)%3=0:=by clear * - yi h range;omega
          have cutWM1:0≤-6861024*a+5251404*y+58200*H-8892000*e-13895892*v+16046568*i-7153380*b:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
            clear_value y
            by_cases vv:v=1
            · have:=va vv
              omega
            by_cases ii:i=1
            · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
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
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
