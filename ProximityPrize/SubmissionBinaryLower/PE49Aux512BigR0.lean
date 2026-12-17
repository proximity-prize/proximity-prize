import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.PackOfJEApply45

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open Point39

theorem Point39.validPE49Aux512BigR0:Valid43 0 auxSpecE45 ⟨37066,37066,6978,35203,74100,22877,1942,0,0,10986,110202,127414,49343,0,1831⟩:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,auxSpecE45,zero_mul] at cost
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
    have pos:37066*(K-r+w)≤37066*K+37066*r-6978*w-74100*e-110202*v+127414*i-49343*b:=by
      linarith
    have neg: -37066*(K-r+w)-74100≤37066*K+37066*r-6978*w-74100*e-110202*v+127414*i-49343*b:=by
      linarith
    have negE:(K-r+w)%2=0 → -37066*(K-r+w)≤37066*K+37066*r-6978*w-74100*e-110202*v+127414*i-49343*b:=by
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
    have hf:0≤37066*K+37066*r-6978*w-74100*e-110202*v+127414*i-49343*b:=by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,auxSpecE45] at hmt ht
    have rlo:512≤ H:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    have cutU:0≤1418112*s+1611696*a+9642*H-4446000*e-939672*v+3390504*i-1542468*b:=by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo
      clear_value s
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      by_cases ee:e=1 <;> omega
    unfold s at cutU
    have cutW:0≤-1585584*a+1418112*y+3816*H-2667600*e-3967272*v+4586904*i-1776348*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo
      clear_value y
      by_cases vv:v=1
      · have:=va vv
        omega
      by_cases ii:i=1
      · by_cases bb:b=1 <;> first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
      rcases numA7 ha with av|av|av|av|av|av|av|av <;> by_cases ee:e=1 <;> omega
    unfold y at cutW
    have cutY:0≤69330*a+51022*y+611396*H-444600*e-216420*v+430890*i-184860*b:=by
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
