import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.GroupOfP45256Two

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open Point39

theorem Point39.validPE49P16BigR0:ValidP45 16 pSpec45 ⟨10603,14130,5188,9480,7667,3272,1012,0,0,0,29516,64746,32357,0,182⟩:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo:16≤H:=by clear * - range;omega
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
    have pos:10603*(K-r+w)≤10603*K+14130*r-5188*w-7667*e-29516*v+64746*i-32357*b:=by
      linarith
    have neg: -14130*(K-r+w)-7667≤10603*K+14130*r-5188*w-7667*e-29516*v+64746*i-32357*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -14130*(K-r+w)≤10603*K+14130*r-5188*w-7667*e-29516*v+64746*i-32357*b:=by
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
    have lo:16≤H:=by clear * - range;omega
    have hiH:H≤16:=by clear * - range;omega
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
    have lo:16≤H:=by clear * - range;omega
    have hiH:H≤16:=by clear * - range;omega
    have hf:0≤10603*K+14130*r-5188*w-7667*e-29516*v+64746*i-32357*b:=by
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
        · have uv:8≤ r∧w+8≤ r+5:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:9≤ r∧w+9≤ r+6:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:7≤ r∧w+7≤ r+5:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:7≤ r∧w+7≤ r+5:=by
            clear * - ev wr c1 lo hiH
            omega
          linarith
        · have uv:9≤ r∧w+9≤ r+4:=by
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
    have rlo:16≤ H:=by clear * - range;omega
    have rhi:H≤16:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤486288*s+511404*a+95772*H-460020*e+174192*v+2425896*i-1455132*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-568476*a+486288*y+66933*H-276012*e-1062576*v+2330856*i-1164852*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤681*a+28033*y+68096*H-46002*e-49860*v+293049*i-162333*b:=by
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
        have cutUM3:0≤486288*s+511404*a-969*H-460020*e+174192*v+2425896*i-1455132*b:=by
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
        have cutUM5:0≤486288*s+511404*a-59967*H-460020*e+174192*v+2425896*i-1455132*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            rcases numA4 ha with av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith
      · have modH:(y+32)%3=0:=by clear * - yi h range;omega
        have cutWM1:0≤-568476*a+486288*y-11718*H-276012*e-1062576*v+2330856*i-1164852*b:=by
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

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
