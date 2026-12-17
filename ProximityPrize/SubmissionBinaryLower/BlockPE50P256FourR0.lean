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
theorem Point39.validPE50P32MidR0:ValidP45 32 pSpec45 ⟨11285,13476,4681,10029,23816,3586,1021,0,0,0,39484,43982,19221,48517,200⟩:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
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
    have vi0:i+v+e≤1:=by
      clear * - hi hv hv3 src he
      by_cases vv:v=1
      · have:=hv3 vv;omega
      by_cases ii:i=1
      · have:=src ii;omega
      omega
    have pos:11285*(K-r+w)≤11285*K+13476*r-4681*w-23816*e-39484*v+43982*i-19221*b:=by
      linarith
    have neg: -13476*(K-r+w)-23816≤11285*K+13476*r-4681*w-23816*e-39484*v+43982*i-19221*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -13476*(K-r+w)≤11285*K+13476*r-4681*w-23816*e-39484*v+43982*i-19221*b:=by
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
    rcases cost with h|h|h
    · linarith
    · linarith
    · rcases h with ⟨eq|le,hy⟩
      · have bg:=negE (by clear * - eq mod16;omega)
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
    have hf:0≤11285*K+13476*r-4681*w+24701*e-39484*v+43982*i-19221*b:=by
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
        have comb:(e=0∧v=0∧i=0∧b=0)∨(e=1∧v=0∧i=0∧b=0) ∨
            (e=1∧v=0∧i=1∧b=0)∨(e=1∧v=0∧i=1∧b=1)∨(e=1∧v=1∧i=0∧b=0):=by
          clear * - he hi hv ve b0 bi
          omega
        rcases comb with c1|c1|c1|c1|c1
        · have uv:16≤ r∧w+16≤ r+10:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:17≤ r∧w+17≤ r+11:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:15≤ r∧w+15≤ r+11:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:15≤ r∧w+15≤ r+10:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:17≤ r∧w+17≤ r+10:=by
            clear * - ev wr c1 lo hiH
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
    have rlo:32≤ H:=by clear * - range;omega
    have rhi:H≤32:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤488724*s+508212*a+90336*H+1482060*e-414144*v+1172748*i-664536*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-574776*a+488724*y+76251*H+889236*e-1421424*v+1583352*i-691956*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤5769*a+25029*y+78426*H+148206*e-101484*v+162327*i-81471*b:=by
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
      · have modL:(s+3*a-3*i+4*v+b+4-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3:0≤488724*s+508212*a-27837*H+1482060*e-414144*v+1172748*i-664536*b:=by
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
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤488724*s+508212*a-58011*H+1482060*e-414144*v+1172748*i-664536*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith
      · have modH:(y+64)%3=0:=by clear * - yi h range;omega
        have cutWM1:0≤-574776*a+488724*y-10158*H+889236*e-1421424*v+1583352*i-691956*b:=by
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
theorem Point39.validPE50P64MidR0:ValidP45 64 pSpec45 ⟨111819,135214,45437,97363,168442,43269,6317,0,0,0,385997,439246,192213,258203,2404⟩:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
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
    have vi0:i+v+e≤1:=by
      clear * - hi hv hv3 src he
      by_cases vv:v=1
      · have:=hv3 vv;omega
      by_cases ii:i=1
      · have:=src ii;omega
      omega
    have pos:111819*(K-r+w)≤111819*K+135214*r-45437*w-168442*e-385997*v+439246*i-192213*b:=by
      linarith
    have neg: -135214*(K-r+w)-168442≤111819*K+135214*r-45437*w-168442*e-385997*v+439246*i-192213*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -135214*(K-r+w)≤111819*K+135214*r-45437*w-168442*e-385997*v+439246*i-192213*b:=by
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
    rcases cost with h|h|h
    · linarith
    · linarith
    · rcases h with ⟨eq|le,hy⟩
      · have bg:=negE (by clear * - eq mod16;omega)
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
    have hf:0≤111819*K+135214*r-45437*w+89761*e-385997*v+439246*i-192213*b:=by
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
        have comb:(e=0∧v=0∧i=0∧b=0)∨(e=1∧v=0∧i=0∧b=0) ∨
            (e=1∧v=0∧i=1∧b=0)∨(e=1∧v=0∧i=1∧b=1)∨(e=1∧v=1∧i=0∧b=0):=by
          clear * - he hi hv ve b0 bi
          omega
        rcases comb with c1|c1|c1|c1|c1
        · have uv:32≤ r∧w+32≤ r+21:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:33≤ r∧w+33≤ r+22:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:31≤ r∧w+31≤ r+21:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:31≤ r∧w+31≤ r+21:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:33≤ r∧w+33≤ r+20:=by
            clear * - ev wr c1 lo hiH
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
    have rlo:64≤ H:=by clear * - range;omega
    have rhi:H≤64:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤4851468*s+5119044*a+1114032*H+5385660*e-3753948*v+11800356*i-6681312*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-5661216*a+4851468*y+913725*H+3231396*e-13895892*v+15812856*i-6919668*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤62835*a+249483*y+1075842*H+538566*e-974154*v+1629105*i-817821*b:=by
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
        have cutUM3:0≤4851468*s+5119044*a-103179*H+5385660*e-3753948*v+11800356*i-6681312*b:=by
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
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+4-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤4851468*s+5119044*a-157677*H+5385660*e-3753948*v+11800356*i-6681312*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith
      · have modH:(y+128)%3=0:=by clear * - yi h range;omega
        have cutWM1:0≤-5661216*a+4851468*y-124866*H+3231396*e-13895892*v+15812856*i-6919668*b:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          by_cases vv:v=1
          · have:=va vv
            have:7≤ y:=by omega
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
          rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
        unfold y at cutWM1
        linarith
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
theorem Point39.validPE50P64BigR0:ValidP45 64 pSpec45 ⟨110460,136557,42453,96200,247000,42729,6249,0,0,0,392063,445722,198705,0,2374⟩:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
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
    have vi0:i+v+e≤1:=by
      clear * - hi hv hv3 src he
      by_cases vv:v=1
      · have:=hv3 vv;omega
      by_cases ii:i=1
      · have:=src ii;omega
      omega
    have pos:110460*(K-r+w)≤110460*K+136557*r-42453*w-247000*e-392063*v+445722*i-198705*b:=by
      linarith
    have neg: -136557*(K-r+w)-247000≤110460*K+136557*r-42453*w-247000*e-392063*v+445722*i-198705*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -136557*(K-r+w)≤110460*K+136557*r-42453*w-247000*e-392063*v+445722*i-198705*b:=by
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
    rcases cost with h|h|h
    · linarith
    · linarith
    · rcases h with ⟨eq|le,hy⟩
      · have bg:=negE (by clear * - eq mod16;omega)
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
    have hf:0≤110460*K+136557*r-42453*w-247000*e-392063*v+445722*i-198705*b:=by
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
        have comb:(e=0∧v=0∧i=0∧b=0)∨(e=1∧v=0∧i=0∧b=0) ∨
            (e=1∧v=0∧i=1∧b=0)∨(e=1∧v=0∧i=1∧b=1)∨(e=1∧v=1∧i=0∧b=0):=by
          clear * - he hi hv ve b0 bi
          omega
        rcases comb with c1|c1|c1|c1|c1
        · have uv:32≤ r∧w+32≤ r+21:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:33≤ r∧w+33≤ r+22:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:31≤ r∧w+31≤ r+21:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:31≤ r∧w+31≤ r+21:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:33≤ r∧w+33≤ r+20:=by
            clear * - ev wr c1 lo hiH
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
    have rlo:64≤ H:=by clear * - range;omega
    have rhi:H≤64:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤4799160*s+5222700*a+218700*H-14820000*e-4327140*v+12345840*i-7123140*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-5504868*a+4799160*y+1090224*H-8892000*e-14114268*v+16045992*i-7153380*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤76662*a+247560*y+1187514*H-1482000*e-1026858*v+1680192*i-860850*b:=by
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
        have cutUM5:0≤4799160*s+5222700*a+157740*H-14820000*e-4327140*v+12345840*i-7123140*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith
      · have modH:(y+128)%3=0:=by clear * - yi h range;omega
        have cutWM1:0≤-5504868*a+4799160*y+64656*H-8892000*e-14114268*v+16045992*i-7153380*b:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          by_cases vv:v=1
          · have:=va vv
            have:7≤ y:=by omega
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
          rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
        unfold y at cutWM1
        linarith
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
theorem Point39.validPE50P128MidR1:ValidP45 128 pSpec45 ⟨34172,40029,12627,29679,74100,13177,1943,0,0,0,148200,274655,162179,115285,733⟩:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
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
    have vi0:i+v+e≤1:=by
      clear * - hi hv hv3 src he
      by_cases vv:v=1
      · have:=hv3 vv;omega
      by_cases ii:i=1
      · have:=src ii;omega
      omega
    have pos:34172*(K-r+w)≤34172*K+40029*r-12627*w-74100*e-148200*v+274655*i-162179*b:=by
      linarith
    have neg: -40029*(K-r+w)-74100≤34172*K+40029*r-12627*w-74100*e-148200*v+274655*i-162179*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -40029*(K-r+w)≤34172*K+40029*r-12627*w-74100*e-148200*v+274655*i-162179*b:=by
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
    rcases cost with h|h|h
    · linarith
    · linarith
    · rcases h with ⟨eq|le,hy⟩
      · have bg:=negE (by clear * - eq mod16;omega)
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
    have hf:0≤34172*K+40029*r-12627*w+41185*e-148200*v+274655*i-162179*b:=by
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
        have comb:(e=0∧v=0∧i=0∧b=0)∨(e=1∧v=0∧i=0∧b=0) ∨
            (e=1∧v=0∧i=1∧b=0)∨(e=1∧v=0∧i=1∧b=1)∨(e=1∧v=1∧i=0∧b=0):=by
          clear * - he hi hv ve b0 bi
          omega
        rcases comb with c1|c1|c1|c1|c1
        · have uv:64≤ r∧w+64≤ r+42:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:65≤ r∧w+65≤ r+43:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:63≤ r∧w+63≤ r+43:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:63≤ r∧w+63≤ r+42:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:65≤ r∧w+65≤ r+42:=by
            clear * - ev wr c1 lo hiH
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
    have cutU:0≤1452000*s+1548060*a+373740*H+2471100*e-3084000*v+12123300*i-8278740*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-1684764*a+1452000*y+311424*H+1482660*e-5335200*v+9887580*i-5838444*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤26754*a+71140*y+349058*H+247110*e-479136*v+1340382*i-870558*b:=by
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
      · have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3:0≤1452000*s+1548060*a-13200*H+2471100*e-3084000*v+12123300*i-8278740*b:=by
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
        have cutUM5:0≤1452000*s+1548060*a-240*H+2471100*e-3084000*v+12123300*i-8278740*b:=by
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
      · have modH:(y+256)%3=0:=by clear * - yi h range;omega
        have cutWM1:0≤-1684764*a+1452000*y-5340*H+1482660*e-5335200*v+9887580*i-5838444*b:=by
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
theorem Point39.validPE50P128MidR2:ValidP45 128 pSpec45 ⟨113609245,133390856,42377375,99239731,247000000,43108240,6848180,0,0,0,295165000,570570100,323569999,280366002,2394903⟩:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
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
    have vi0:i+v+e≤1:=by
      clear * - hi hv hv3 src he
      by_cases vv:v=1
      · have:=hv3 vv;omega
      by_cases ii:i=1
      · have:=src ii;omega
      omega
    have pos:113609245*(K-r+w)≤113609245*K+133390856*r-42377375*w-247000000*e-295165000*v+570570100*i-323569999*b:=by
      linarith
    have neg: -133390856*(K-r+w)-247000000≤113609245*K+133390856*r-42377375*w-247000000*e-295165000*v+570570100*i-323569999*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -133390856*(K-r+w)≤113609245*K+133390856*r-42377375*w-247000000*e-295165000*v+570570100*i-323569999*b:=by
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
    rcases cost with h|h|h
    · linarith
    · linarith
    · rcases h with ⟨eq|le,hy⟩
      · have bg:=negE (by clear * - eq mod16;omega)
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
    have hf:0≤113609245*K+133390856*r-42377375*w+33366002*e-295165000*v+570570100*i-323569999*b:=by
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
        have comb:(e=0∧v=0∧i=0∧b=0)∨(e=1∧v=0∧i=0∧b=0) ∨
            (e=1∧v=0∧i=1∧b=0)∨(e=1∧v=0∧i=1∧b=1)∨(e=1∧v=1∧i=0∧b=0):=by
          clear * - he hi hv ve b0 bi
          omega
        rcases comb with c1|c1|c1|c1|c1
        · have uv:64≤ r∧w+64≤ r+42:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:65≤ r∧w+65≤ r+43:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:63≤ r∧w+63≤ r+43:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:63≤ r∧w+63≤ r+42:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:65≤ r∧w+65≤ r+42:=by
            clear * - ev wr c1 lo hiH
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
    have cutU:0≤4835840652*s+5148324756*a+1199750688*H+2001960120*e+1633462608*v+19726684044*i-14578359288*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-5615518320*a+4835840652*y+1002913731*H+1201176072*e-10625940000*v+20540523600*i-11648519964*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤86563485*a+237927217*y+1121464244*H+200196012*e-407679060*v+2400937395*i-1600592259*b:=by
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
      · have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3:0≤4835840652*s+5148324756*a-77994441*H+2001960120*e+1633462608*v+19726684044*i-14578359288*b:=by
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
        have cutUM5:0≤4835840652*s+5148324756*a-68615943*H+2001960120*e+1633462608*v+19726684044*i-14578359288*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith
      · have modH:(y+256)%3=0:=by clear * - yi h range;omega
        have cutWM1:0≤-5615518320*a+4835840652*y-31684518*H+1201176072*e-10625940000*v+20540523600*i-11648519964*b:=by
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
theorem Point39.validPE50P256TwoR0:ValidP45 256 pSpec45 ⟨11395,13338,4211,9906,24700,4370,660,0,0,0,39484,44333,19600,47824,243⟩:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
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
    have pos:11395*(K-r+w)≤11395*K+13338*r-4211*w-24700*e-39484*v+44333*i-19600*b:=by
      linarith
    have neg: -13338*(K-r+w)-24700≤11395*K+13338*r-4211*w-24700*e-39484*v+44333*i-19600*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -13338*(K-r+w)≤11395*K+13338*r-4211*w-24700*e-39484*v+44333*i-19600*b:=by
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
    rcases cost with h|h|h
    · linarith
    · linarith
    · rcases h with ⟨eq|le,hy⟩
      · have bg:=negE (by clear * - eq mod16;omega)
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
    have lo:256≤H:=by clear * - range;omega
    have hiH:H≤256:=by clear * - range;omega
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
    have lo:256≤H:=by clear * - range;omega
    have hiH:H≤256:=by clear * - range;omega
    have hf:0≤11395*K+13338*r-4211*w+23124*e-39484*v+44333*i-19600*b:=by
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
        have comb:(e=0∧v=0∧i=0∧b=0)∨(e=1∧v=0∧i=0∧b=0) ∨
            (e=1∧v=0∧i=1∧b=0)∨(e=1∧v=0∧i=1∧b=1)∨(e=1∧v=1∧i=0∧b=0):=by
          clear * - he hi hv ve b0 bi
          omega
        rcases comb with c1|c1|c1|c1|c1
        · have uv:128≤ r∧w+128≤ r+85:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:129≤ r∧w+129≤ r+86:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:127≤ r∧w+127≤ r+85:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:127≤ r∧w+127≤ r+85:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:129≤ r∧w+129≤ r+84:=by
            clear * - ev wr c1 lo hiH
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
    have rlo:256≤ H:=by clear * - range;omega
    have rhi:H≤256:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤484068*s+515844*a+123732*H+1387440*e-432768*v+1207776*i-691932*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-561816*a+484068*y+103281*H+832464*e-1421424*v+1595988*i-705600*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤8919*a+23703*y+115404*H+138744*e-100164*v+163443*i-83415*b:=by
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
      · have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3:0≤484068*s+515844*a-5139*H+1387440*e-432768*v+1207776*i-691932*b:=by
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
      · linarith
      · have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5:0≤484068*s+515844*a-1557*H+1387440*e-432768*v+1207776*i-691932*b:=by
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
      · have modH:(y+512)%3=0:=by clear * - yi h range;omega
        have cutWM1:0≤-561816*a+484068*y-1758*H+832464*e-1421424*v+1595988*i-705600*b:=by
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
theorem Point39.validPE50P256FourR0:ValidP45 256 pSpec45 ⟨11281,13428,4270,9844,24700,4284,678,0,0,0,39443,43930,19221,24700,238⟩:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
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
    have pos:11281*(K-r+w)≤11281*K+13428*r-4270*w-24700*e-39443*v+43930*i-19221*b:=by
      linarith
    have neg: -13428*(K-r+w)-24700≤11281*K+13428*r-4270*w-24700*e-39443*v+43930*i-19221*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -13428*(K-r+w)≤11281*K+13428*r-4270*w-24700*e-39443*v+43930*i-19221*b:=by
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
    rcases cost with h|h|h
    · linarith
    · linarith
    · rcases h with ⟨eq|le,hy⟩
      · have bg:=negE (by clear * - eq mod16;omega)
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
    have lo:256≤H:=by clear * - range;omega
    have hiH:H≤256:=by clear * - range;omega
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
    have lo:256≤H:=by clear * - range;omega
    have hiH:H≤256:=by clear * - range;omega
    have hf:0≤11281*K+13428*r-4270*w-39443*v+43930*i-19221*b:=by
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
        have comb:(e=0∧v=0∧i=0∧b=0)∨(e=1∧v=0∧i=0∧b=0) ∨
            (e=1∧v=0∧i=1∧b=0)∨(e=1∧v=0∧i=1∧b=1)∨(e=1∧v=1∧i=0∧b=0):=by
          clear * - he hi hv ve b0 bi
          omega
        rcases comb with c1|c1|c1|c1|c1
        · have uv:128≤ r∧w+128≤ r+85:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:129≤ r∧w+129≤ r+86:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:127≤ r∧w+127≤ r+85:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:127≤ r∧w+127≤ r+85:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:129≤ r∧w+129≤ r+84:=by
            clear * - ev wr c1 lo hiH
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
    have rlo:256≤ H:=by clear * - range;omega
    have rhi:H≤256:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤483120*s+516300*a+124020*H-434100*v+1186440*i-670140*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-559836*a+483120*y+101367*H-1419948*v+1581480*i-691956*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤8223*a+24115*y+112628*H-101286*v+162051*i-81483*b:=by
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
      · have modL:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3:0≤483120*s+516300*a-1395*H-434100*v+1186440*i-670140*b:=by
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
        have cutUM5:0≤483120*s+516300*a-3285*H-434100*v+1186440*i-670140*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith
      · have modH:(y+512)%3=0:=by clear * - yi h range;omega
        have cutWM1:0≤-559836*a+483120*y-1458*H-1419948*v+1581480*i-691956*b:=by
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
