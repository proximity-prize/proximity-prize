import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.PackOfJEApply45
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open Point39

section
theorem Point39.validQ50Aux32Big:ValidE50 32 auxSpecE45 ⟨4989,7392,0,7014,12350,4339,456,0,0,2088,0,32566,0,0,348⟩ 641:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,auxSpecE45,zero_mul] at cost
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
    have repay:10117*(K-r+w)-21794≤4989*K+7392*r-12350*e+32566*i+641*ρ:=by
      linarith
    have pos:4989*(K-r+w)≤4989*K+7392*r-12350*e+32566*i:=by
      linarith
    have neg: -7392*(K-r+w)-12350≤4989*K+7392*r-12350*e+32566*i:=by
      linarith
    have negE:(K-r+w)%2=0 → -7392*(K-r+w)≤4989*K+7392*r-12350*e+32566*i:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e+v-i≤K+w:=by
        clear * - tm hp he vw src hi hv hv3
        by_cases vv:v=1
        · have:=(hv3 vv).1
          omega
        omega
      linarith
    rcases cost with h|h|h|h|h|h|h|h
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · linarith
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [auxSpecE45,zero_mul,add_zero] at hY
    obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    clear qn50
    have lo:32≤H:=by clear * - range;omega
    have hiH:H≤32:=by clear * - range;omega
    rcases hcase with h|h
    · linarith
    · rcases parity with pa|pa|pa <;> linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,auxSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    clear qn50
    have lo:32≤H:=by clear * - range;omega
    have hiH:H≤32:=by clear * - range;omega
    have hf:0≤4989*K+7392*r-12350*e+32566*i:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht ρ qn qh
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤641) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,auxSpecE45] at hmt ht
    have rlo:32≤ H:=by clear * - range;omega
    have rhi:H≤32:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤208440*s+325980*a+47070*H-741000*e+833760*v+1328640*i+208440*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-179604*a+208440*y+27891*H-444600*e+1172376*i:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤14967*a+9795*y+122808*H-74100*e+59868*v+150495*i+14967*b:=by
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
        have cutUM5:0≤208440*s+325980*a+15075*H-741000*e+833760*v+1328640*i+208440*b:=by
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
      · have modH:(y+64)%3=0:=by clear * - yi h range;omega
        have cutWM1:0≤-179604*a+208440*y-594*H-444600*e+1172376*i:=by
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
theorem Point39.validQ50Aux64Big:ValidE50 64 auxSpecE45 ⟨19954,29511,0,28173,49400,15913,2278,0,0,7638,0,94246,4317,0,1273⟩ 1627:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,auxSpecE45,zero_mul] at cost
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
    have repay:32970*(K-r+w)-55318≤19954*K+29511*r-49400*e+94246*i-4317*b+1627*ρ:=by
      linarith
    have pos:19954*(K-r+w)≤19954*K+29511*r-49400*e+94246*i-4317*b:=by
      linarith
    have neg: -29511*(K-r+w)-49400≤19954*K+29511*r-49400*e+94246*i-4317*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -29511*(K-r+w)≤19954*K+29511*r-49400*e+94246*i-4317*b:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e+v-i≤K+w:=by
        clear * - tm hp he vw src hi hv hv3
        by_cases vv:v=1
        · have:=(hv3 vv).1
          omega
        omega
      linarith
    rcases cost with h|h|h|h|h|h|h|h
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · linarith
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [auxSpecE45,zero_mul,add_zero] at hY
    obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    clear qn50
    have lo:64≤H:=by clear * - range;omega
    have hiH:H≤64:=by clear * - range;omega
    rcases hcase with h|h
    · linarith
    · rcases parity with pa|pa|pa <;> linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,auxSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    clear qn50
    have lo:64≤H:=by clear * - range;omega
    have hiH:H≤64:=by clear * - range;omega
    have hf:0≤19954*K+29511*r-49400*e+94246*i-4317*b:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht ρ qn qh
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤1627) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,auxSpecE45] at hmt ht
    have rlo:64≤ H:=by clear * - range;omega
    have rhi:H≤64:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤833028*s+1301844*a+37848*H-2964000*e+3332112*v+3155676*i+574008*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-718344*a+833028*y+17688*H-1778400*e+3392856*i-155412*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤59862*a+39068*y+452980*H-296400*e+239448*v+385890*i+33960*b:=by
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
theorem Point39.validQ50Aux128Mid:ValidE50 128 auxSpecE45 ⟨9693,15072,0,14378,11858,7853,1247,0,0,3774,2656,46284,3222,0,629⟩ 776:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,auxSpecE45,zero_mul] at cost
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
    have repay:15901*(K-r+w)-26384≤9693*K+15072*r-11858*e-2656*v+46284*i-3222*b+776*ρ:=by
      linarith
    have pos:9693*(K-r+w)≤9693*K+15072*r-11858*e-2656*v+46284*i-3222*b:=by
      linarith
    have neg: -15072*(K-r+w)-11858≤9693*K+15072*r-11858*e-2656*v+46284*i-3222*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -15072*(K-r+w)≤9693*K+15072*r-11858*e-2656*v+46284*i-3222*b:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e+v-i≤K+w:=by
        clear * - tm hp he vw src hi hv hv3
        by_cases vv:v=1
        · have:=(hv3 vv).1
          omega
        omega
      linarith
    rcases cost with h|h|h|h|h|h|h|h
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · linarith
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [auxSpecE45,zero_mul,add_zero] at hY
    obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    clear qn50
    have lo:128≤H:=by clear * - range;omega
    have hiH:H≤128:=by clear * - range;omega
    rcases hcase with h|h
    · linarith
    · rcases parity with pa|pa|pa <;> linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,auxSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    clear qn50
    have lo:128≤H:=by clear * - range;omega
    have hiH:H≤128:=by clear * - range;omega
    have hf:0≤9693*K+15072*r-11858*e-2656*v+46284*i-3222*b:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht ρ qn qh
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤776) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,auxSpecE45] at hmt ht
    have rlo:128≤ H:=by clear * - range;omega
    have rhi:H≤128:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤413496*s+658908*a+92523*H-711480*e+1494624*v+1536552*i+220176*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-348948*a+413496*y+41391*H-426888*e-95616*v+1666224*i-115992*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤29079*a+20451*y+217062*H-71148*e+100380*v+190467*i+9747*b:=by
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
      · have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤413496*s+658908*a-1929*H-711480*e+1494624*v+1536552*i+220176*b:=by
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
      · have modH:(y+256)%3=0:=by clear * - yi h range;omega
        have cutWM1:0≤-348948*a+413496*y-954*H-426888*e-95616*v+1666224*i-115992*b:=by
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
theorem Point39.validQ50Aux128Big:ValidE50 128 auxSpecE45 ⟨9732,14983,0,14340,24700,7849,1233,0,0,3768,0,49414,7131,0,628⟩ 757:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,auxSpecE45,zero_mul] at cost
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
    have repay:15788*(K-r+w)-25738≤9732*K+14983*r-24700*e+49414*i-7131*b+757*ρ:=by
      linarith
    have pos:9732*(K-r+w)≤9732*K+14983*r-24700*e+49414*i-7131*b:=by
      linarith
    have neg: -14983*(K-r+w)-24700≤9732*K+14983*r-24700*e+49414*i-7131*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -14983*(K-r+w)≤9732*K+14983*r-24700*e+49414*i-7131*b:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e+v-i≤K+w:=by
        clear * - tm hp he vw src hi hv hv3
        by_cases vv:v=1
        · have:=(hv3 vv).1
          omega
        omega
      linarith
    rcases cost with h|h|h|h|h|h|h|h
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · linarith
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [auxSpecE45,zero_mul,add_zero] at hY
    obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    clear qn50
    have lo:128≤H:=by clear * - range;omega
    have hiH:H≤128:=by clear * - range;omega
    rcases hcase with h|h
    · linarith
    · rcases parity with pa|pa|pa <;> linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,auxSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    clear qn50
    have lo:128≤H:=by clear * - range;omega
    have hiH:H≤128:=by clear * - range;omega
    have hf:0≤9732*K+14983*r-24700*e+49414*i-7131*b:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht ρ qn qh
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤757) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,auxSpecE45] at hmt ht
    have rlo:128≤ H:=by clear * - range;omega
    have rhi:H≤128:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤413364*s+656172*a+91182*H-1482000*e+1653456*v+1724748*i-14496*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-350352*a+413364*y+42864*H-889200*e+1778904*i-256716*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤29196*a+20234*y+217186*H-148200*e+116784*v+208896*i-13590*b:=by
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
      · have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤413364*s+656172*a-906*H-1482000*e+1653456*v+1724748*i-14496*b:=by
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
      · have modH:(y+256)%3=0:=by clear * - yi h range;omega
        have cutWM1:0≤-350352*a+413364*y-336*H-889200*e+1778904*i-256716*b:=by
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
theorem Point39.validQ50Aux256One:ValidE50 256 auxSpecE45 ⟨3709,8656,0,7188,12350,3562,731,0,0,1710,0,25848,378,20999,285⟩ 506:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,auxSpecE45,zero_mul] at cost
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
    have repay:7757*(K-r+w)-17204≤3709*K+8656*r-12350*e+25848*i-378*b+506*ρ:=by
      linarith
    have pos:3709*(K-r+w)≤3709*K+8656*r-12350*e+25848*i-378*b:=by
      linarith
    have neg: -8656*(K-r+w)-12350≤3709*K+8656*r-12350*e+25848*i-378*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -8656*(K-r+w)≤3709*K+8656*r-12350*e+25848*i-378*b:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e+v-i≤K+w:=by
        clear * - tm hp he vw src hi hv hv3
        by_cases vv:v=1
        · have:=(hv3 vv).1
          omega
        omega
      linarith
    rcases cost with h|h|h|h|h|h|h|h
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · linarith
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [auxSpecE45,zero_mul,add_zero] at hY
    obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    clear qn50
    have lo:256≤H:=by clear * - range;omega
    have hiH:H≤256:=by clear * - range;omega
    rcases hcase with h|h
    · linarith
    · rcases parity with pa|pa|pa <;> linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,auxSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    clear qn50
    have lo:256≤H:=by clear * - range;omega
    have hiH:H≤256:=by clear * - range;omega
    have hf:0≤3709*K+8656*r+8649*e+25848*i-378*b:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht ρ qn qh
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤506) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,auxSpecE45] at hmt ht
    have rlo:256≤ H:=by clear * - range;omega
    have rhi:H≤256:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤192888*s+356124*a+93699*H+518940*e+771552*v+972216*i+170208*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-133524*a+192888*y+5751*H+311364*e+930528*i-13608*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤11127*a+13603*y+99590*H+51894*e+44508*v+121707*i+8859*b:=by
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
        have cutUM5:0≤192888*s+356124*a-1137*H+518940*e+771552*v+972216*i+170208*b:=by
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
      · have modH:(y+512)%3=0:=by clear * - yi h range;omega
        have cutWM1:0≤-133524*a+192888*y-1314*H+311364*e+930528*i-13608*b:=by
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
theorem Point39.validQ50Aux256Two:ValidE50 256 auxSpecE45 ⟨3709,8656,0,7188,12350,3562,731,0,0,1710,0,25470,0,20999,285⟩ 506:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,auxSpecE45,zero_mul] at cost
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
    have repay:7757*(K-r+w)-17204≤3709*K+8656*r-12350*e+25470*i+506*ρ:=by
      linarith
    have pos:3709*(K-r+w)≤3709*K+8656*r-12350*e+25470*i:=by
      linarith
    have neg: -8656*(K-r+w)-12350≤3709*K+8656*r-12350*e+25470*i:=by
      linarith
    have negE:(K-r+w)%2=0 → -8656*(K-r+w)≤3709*K+8656*r-12350*e+25470*i:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e+v-i≤K+w:=by
        clear * - tm hp he vw src hi hv hv3
        by_cases vv:v=1
        · have:=(hv3 vv).1
          omega
        omega
      linarith
    rcases cost with h|h|h|h|h|h|h|h
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · linarith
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [auxSpecE45,zero_mul,add_zero] at hY
    obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    clear qn50
    have lo:256≤H:=by clear * - range;omega
    have hiH:H≤256:=by clear * - range;omega
    rcases hcase with h|h
    · linarith
    · rcases parity with pa|pa|pa <;> linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,auxSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    clear qn50
    have lo:256≤H:=by clear * - range;omega
    have hiH:H≤256:=by clear * - range;omega
    have hf:0≤3709*K+8656*r+8649*e+25470*i:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht ρ qn qh
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤506) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,auxSpecE45] at hmt ht
    have rlo:256≤ H:=by clear * - range;omega
    have rhi:H≤256:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤192888*s+356124*a+93699*H+518940*e+771552*v+949536*i+192888*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-133524*a+192888*y+5751*H+311364*e+916920*i:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤11127*a+13603*y+99590*H+51894*e+44508*v+119439*i+11127*b:=by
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
        have cutUM5:0≤192888*s+356124*a-1137*H+518940*e+771552*v+949536*i+192888*b:=by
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
      · have modH:(y+512)%3=0:=by clear * - yi h range;omega
        have cutWM1:0≤-133524*a+192888*y-1314*H+311364*e+916920*i:=by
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
theorem Point39.validQ50Aux256Five:ValidE50 256 auxSpecE45 ⟨4891,7524,0,7150,12350,3863,637,0,0,1860,0,24526,4447,4859,310⟩ 353:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,auxSpecE45,zero_mul] at cost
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
    have repay:7715*(K-r+w)-12002≤4891*K+7524*r-12350*e+24526*i-4447*b+353*ρ:=by
      linarith
    have pos:4891*(K-r+w)≤4891*K+7524*r-12350*e+24526*i-4447*b:=by
      linarith
    have neg: -7524*(K-r+w)-12350≤4891*K+7524*r-12350*e+24526*i-4447*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -7524*(K-r+w)≤4891*K+7524*r-12350*e+24526*i-4447*b:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e+v-i≤K+w:=by
        clear * - tm hp he vw src hi hv hv3
        by_cases vv:v=1
        · have:=(hv3 vv).1
          omega
        omega
      linarith
    rcases cost with h|h|h|h|h|h|h|h
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · linarith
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [auxSpecE45,zero_mul,add_zero] at hY
    obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    clear qn50
    have lo:256≤H:=by clear * - range;omega
    have hiH:H≤256:=by clear * - range;omega
    rcases hcase with h|h
    · linarith
    · rcases parity with pa|pa|pa <;> linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,auxSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    clear qn50
    have lo:256≤H:=by clear * - range;omega
    have hiH:H≤256:=by clear * - range;omega
    have hf:0≤4891*K+7524*r-7491*e+24526*i-4447*b:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht ρ qn qh
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤353) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,auxSpecE45] at hmt ht
    have rlo:256≤ H:=by clear * - range;omega
    have rhi:H≤256:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤207672*s+329556*a+2337*H-449460*e+830688*v+848544*i-59148*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-176076*a+207672*y+2946*H-269676*e+882936*i-160092*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤14673*a+10157*y+108490*H-44946*e+58692*v+103137*i-12009*b:=by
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
theorem Point39.validQ50Aux256Big:ValidE50 256 auxSpecE45 ⟨9782,14983,0,14300,24700,7725,1266,0,0,3708,0,47054,7298,0,618⟩ 697:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,auxSpecE45,zero_mul] at cost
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
    have repay:15358*(K-r+w)-23698≤9782*K+14983*r-24700*e+47054*i-7298*b+697*ρ:=by
      linarith
    have pos:9782*(K-r+w)≤9782*K+14983*r-24700*e+47054*i-7298*b:=by
      linarith
    have neg: -14983*(K-r+w)-24700≤9782*K+14983*r-24700*e+47054*i-7298*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -14983*(K-r+w)≤9782*K+14983*r-24700*e+47054*i-7298*b:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e+v-i≤K+w:=by
        clear * - tm hp he vw src hi hv hv3
        by_cases vv:v=1
        · have:=(hv3 vv).1
          omega
        omega
      linarith
    rcases cost with h|h|h|h|h|h|h|h
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · linarith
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [auxSpecE45,zero_mul,add_zero] at hY
    obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    clear qn50
    have lo:256≤H:=by clear * - range;omega
    have hiH:H≤256:=by clear * - range;omega
    rcases hcase with h|h
    · linarith
    · rcases parity with pa|pa|pa <;> linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,auxSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    clear qn50
    have lo:256≤H:=by clear * - range;omega
    have hiH:H≤256:=by clear * - range;omega
    have hf:0≤9782*K+14983*r-24700*e+47054*i-7298*b:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht ρ qn qh
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤697) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,auxSpecE45] at hmt ht
    have rlo:256≤ H:=by clear * - range;omega
    have rhi:H≤256:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤414564*s+656772*a+96552*H-1482000*e+1658256*v+1579548*i-23316*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-352152*a+414564*y+4764*H-889200*e+1693944*i-262728*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤29346*a+20184*y+216012*H-148200*e+117384*v+194286*i-14442*b:=by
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
        have cutUM5:0≤414564*s+656772*a+2664*H-1482000*e+1658256*v+1579548*i-23316*b:=by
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
theorem Point39.validQ50Aux512One:ValidE50 (-512) auxSpecE45 ⟨4868,7513,0,7170,12350,3895,629,0,0,0,0,25676,6089,24700,312⟩ 342:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,auxSpecE45,zero_mul] at cost
    have ze:z=0:=hsp (by decide)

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
    have repay:7604*(K-r+w)-11628≤4868*K+7513*r-12350*e+25676*i-6089*b+342*ρ:=by
      linarith
    have pos:4868*(K-r+w)≤4868*K+7513*r-12350*e+25676*i-6089*b:=by
      linarith
    have neg: -7513*(K-r+w)-12350≤4868*K+7513*r-12350*e+25676*i-6089*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -7513*(K-r+w)≤4868*K+7513*r-12350*e+25676*i-6089*b:=by
      intro tm
      have hk:e+2*v-i≤K:=by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h:v=1
        · have:=hv3 h;omega
        by_cases h:i=1
        · have:=src h;omega
        omega
      have hu:e+v-i≤K+w:=by
        clear * - tm hp he vw src hi hv hv3
        by_cases vv:v=1
        · have:=(hv3 vv).1
          omega
        omega
      linarith
    rcases cost with h|h|h|h|h|h|h|h
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · have bg:=negE (by clear * - h mod16;omega)
      linarith
    · linarith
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [auxSpecE45,zero_mul,add_zero] at hY
    obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
    clear qn50
    have lo:512≤H:=by clear * - range;omega
    have hiH:H≤512:=by clear * - range;omega
    rcases hcase with h|h
    · linarith
    · rcases parity with pa|pa|pa <;> linarith
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,auxSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
    obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
    clear qn50
    have lo:512≤H:=by clear * - range;omega
    have hiH:H≤512:=by clear * - range;omega
    have hf:0≤4868*K+7513*r+12350*e+25676*i-6089*b:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht ρ qn qh
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤342) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,auxSpecE45] at hmt ht
    have rlo:512≤ H:=by clear * - range;omega
    have rhi:H≤512:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤206988*s+328884*a+18*H+741000*e+827952*v+919596*i-158352*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-175248*a+206988*y+840*H+444600*e+924336*i-219204*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> omega
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤14604*a+10158*y+108234*H+74100*e+58416*v+110244*i-21930*b:=by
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
