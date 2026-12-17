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
theorem Point39.validQ50P512One:ValidP50 (-512) pSpec45 ⟨3354,9107,0,7215,12350,2290,864,0,0,0,0,29735,0,24700,128⟩ 613:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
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
    have repay:8258*(K-r+w)-20842≤3354*K+9107*r-12350*e+29735*i+613*ρ:=by
      linarith
    have pos:3354*(K-r+w)≤3354*K+9107*r-12350*e+29735*i:=by
      linarith
    have neg: -9107*(K-r+w)-12350≤3354*K+9107*r-12350*e+29735*i:=by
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
    have lo:512≤H:=by clear * - range;omega
    have hiH:H≤512:=by clear * - range;omega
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
    have lo:512≤H:=by clear * - range;omega
    have hiH:H≤512:=by clear * - range;omega
    have hf:0≤3354*K+9107*r+12350*e+29735*i:=by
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
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤613) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
    have rlo:512≤ H:=by clear * - range;omega
    have rhi:H≤512:=by clear * - range;omega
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
        have cut:0≤189780*s+368100*a+226500*H+741000*e+759120*v+1214760*i+189780*b:=by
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
        have cut:0≤189780*s+368100*a+183840*H+741000*e+759120*v+1214760*i+189780*b:=by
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
        have cut:0≤189780*s+368100*a+214140*H+741000*e+759120*v+1214760*i+189780*b:=by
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
        have cut:0≤189780*s+368100*a+17880*H+741000*e+759120*v+1214760*i+189780*b:=by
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
        have cut:0≤189780*s+368100*a+109620*H+741000*e+759120*v+1214760*i+189780*b:=by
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
        have cut:0≤189780*s+368100*a+5520*H+741000*e+759120*v+1214760*i+189780*b:=by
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
      · have modH:(y+1024)%3=0:=by clear * - yi h range;omega
        have cut:0≤-120744*a+189780*y+4152*H+444600*e+1070460*i:=by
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
        · have modH:(y+1024)%3=0:=by clear * - yi h range;omega
          have cut:0≤-120744*a+189780*y+17058*H+444600*e+1070460*i:=by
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
        · have modH:(y+1024)%3=0:=by clear * - yi h range;omega
          have cut:0≤-120744*a+189780*y+19596*H+444600*e+1070460*i:=by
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
      · have cut:0≤189780*s+368100*a+382260*H+741000*e+759120*v+1214760*i+189780*b:=by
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
      · have cut:0≤189780*s+368100*a+389520*H+741000*e+759120*v+1214760*i+189780*b:=by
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
      · have modH:(y+2048)%3=0:=by clear * - yi h range;omega
        have cut:0≤-120744*a+189780*y+194838*H+444600*e+1070460*i:=by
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
      · have cut:0≤189780*s+368100*a+418080*H+741000*e+759120*v+1214760*i+189780*b:=by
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
      · have cut:0≤189780*s+368100*a+425340*H+741000*e+759120*v+1214760*i+189780*b:=by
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
      · have modH:(y+3072)%3=0:=by clear * - yi h range;omega
        have cut:0≤-120744*a+189780*y+254286*H+444600*e+1070460*i:=by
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
      · have cut:0≤10062*s+10062*a+14860*y+71384*H+74100*e+40248*v+148224*i+10062*b:=by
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
      · have cut:0≤10062*s+10062*a+14860*y+77938*H+74100*e+40248*v+148224*i+10062*b:=by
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
theorem Point39.validQ50P512Two:ValidP50 (-512) pSpec45 ⟨6630,18135,0,14509,24700,4579,1728,0,0,0,0,59314,0,49400,255⟩ 1225:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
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
    have repay:16430*(K-r+w)-41650≤6630*K+18135*r-24700*e+59314*i+1225*ρ:=by
      linarith
    have pos:6630*(K-r+w)≤6630*K+18135*r-24700*e+59314*i:=by
      linarith
    have neg: -18135*(K-r+w)-24700≤6630*K+18135*r-24700*e+59314*i:=by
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
    have lo:512≤H:=by clear * - range;omega
    have hiH:H≤512:=by clear * - range;omega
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
    have lo:512≤H:=by clear * - range;omega
    have hiH:H≤512:=by clear * - range;omega
    have hf:0≤6630*K+18135*r+24700*e+59314*i:=by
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
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤1225) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
    have rlo:512≤ H:=by clear * - range;omega
    have rhi:H≤512:=by clear * - range;omega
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
        have cut:0≤376740*s+732420*a+441300*H+1482000*e+1506960*v+2428620*i+376740*b:=by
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
        have cut:0≤376740*s+732420*a+355800*H+1482000*e+1506960*v+2428620*i+376740*b:=by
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
        have cut:0≤376740*s+732420*a+416460*H+1482000*e+1506960*v+2428620*i+376740*b:=by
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
        have cut:0≤376740*s+732420*a+24960*H+1482000*e+1506960*v+2428620*i+376740*b:=by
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
        have cut:0≤376740*s+732420*a+208020*H+1482000*e+1506960*v+2428620*i+376740*b:=by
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
        have cut:0≤376740*s+732420*a+120*H+1482000*e+1506960*v+2428620*i+376740*b:=by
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
      · have modH:(y+1024)%3=0:=by clear * - yi h range;omega
        have cut:0≤-238680*a+376740*y+1656*H+889200*e+2135304*i:=by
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
        · have modH:(y+1024)%3=0:=by clear * - yi h range;omega
          have cut:0≤-238680*a+376740*y+26658*H+889200*e+2135304*i:=by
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
        · have modH:(y+1024)%3=0:=by clear * - yi h range;omega
          have cut:0≤-238680*a+376740*y+31248*H+889200*e+2135304*i:=by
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
      · have cut:0≤376740*s+732420*a+742320*H+1482000*e+1506960*v+2428620*i+376740*b:=by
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
      · have cut:0≤376740*s+732420*a+757080*H+1482000*e+1506960*v+2428620*i+376740*b:=by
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
      · have modH:(y+2048)%3=0:=by clear * - yi h range;omega
        have cut:0≤-238680*a+376740*y+376362*H+889200*e+2135304*i:=by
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
      · have cut:0≤376740*s+732420*a+803100*H+1482000*e+1506960*v+2428620*i+376740*b:=by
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
      · have cut:0≤376740*s+732420*a+817860*H+1482000*e+1506960*v+2428620*i+376740*b:=by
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
      · have modH:(y+3072)%3=0:=by clear * - yi h range;omega
        have cut:0≤-238680*a+376740*y+488178*H+889200*e+2135304*i:=by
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
      · have cut:0≤19890*s+19890*a+29640*y+138372*H+148200*e+79560*v+296214*i+19890*b:=by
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
      · have cut:0≤19890*s+19890*a+29640*y+150378*H+148200*e+79560*v+296214*i+19890*b:=by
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
theorem Point39.validQ50P1024One:ValidP50 1024 pSpec45 ⟨3352,9109,0,7200,12350,2312,851,0,0,0,0,29259,0,21404,129⟩ 602:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo:1024≤H:=by clear * - range;omega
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
    have repay:8168*(K-r+w)-20468≤3352*K+9109*r-12350*e+29259*i+602*ρ:=by
      linarith
    have pos:3352*(K-r+w)≤3352*K+9109*r-12350*e+29259*i:=by
      linarith
    have neg: -9109*(K-r+w)-12350≤3352*K+9109*r-12350*e+29259*i:=by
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
    have lo:1024≤H:=by clear * - range;omega
    have hiH:H≤1024:=by clear * - range;omega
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
    have lo:1024≤H:=by clear * - range;omega
    have hiH:H≤1024:=by clear * - range;omega
    have hf:0≤3352*K+9109*r+9054*e+29259*i:=by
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
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤602) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
    have rlo:1024≤ H:=by clear * - range;omega
    have rhi:H≤1024:=by clear * - range;omega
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
        have cut:0≤189756*s+368148*a+226896*H+543240*e+759024*v+1186272*i+189756*b:=by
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
        have cut:0≤189756*s+368148*a+185418*H+543240*e+759024*v+1186272*i+189756*b:=by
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
        have cut:0≤189756*s+368148*a+215100*H+543240*e+759024*v+1186272*i+189756*b:=by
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
        have cut:0≤189756*s+368148*a+18822*H+543240*e+759024*v+1186272*i+189756*b:=by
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
        have cut:0≤189756*s+368148*a+110424*H+543240*e+759024*v+1186272*i+189756*b:=by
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
        have cut:0≤189756*s+368148*a+7026*H+543240*e+759024*v+1186272*i+189756*b:=by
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
      · have modH:(y+2048)%3=0:=by clear * - yi h range;omega
        have cut:0≤-120672*a+189756*y+4248*H+325944*e+1053324*i:=by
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
        · have modH:(y+2048)%3=0:=by clear * - yi h range;omega
          have cut:0≤-120672*a+189756*y+17712*H+325944*e+1053324*i:=by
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
        · have modH:(y+2048)%3=0:=by clear * - yi h range;omega
          have cut:0≤-120672*a+189756*y+20016*H+325944*e+1053324*i:=by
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
      · have cut:0≤189756*s+368148*a+387150*H+543240*e+759024*v+1186272*i+189756*b:=by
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
      · have cut:0≤189756*s+368148*a+393612*H+543240*e+759024*v+1186272*i+189756*b:=by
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
      · have modH:(y+4096)%3=0:=by clear * - yi h range;omega
        have cut:0≤-120672*a+189756*y+197748*H+325944*e+1053324*i:=by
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
      · have cut:0≤189756*s+368148*a+423858*H+543240*e+759024*v+1186272*i+189756*b:=by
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
      · have cut:0≤189756*s+368148*a+430320*H+543240*e+759024*v+1186272*i+189756*b:=by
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
      · have modH:(y+6144)%3=0:=by clear * - yi h range;omega
        have cut:0≤-120672*a+189756*y+257724*H+325944*e+1053324*i:=by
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
      · have cut:0≤10056*s+10056*a+14866*y+72314*H+54324*e+40224*v+145386*i+10056*b:=by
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
      · have cut:0≤10056*s+10056*a+14866*y+78958*H+54324*e+40224*v+145386*i+10056*b:=by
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
theorem Point39.validQ50P512Big:ValidP50 0 pSpec45 ⟨3353,9062,0,7199,12350,2313,845,0,0,0,0,29413,0,0,129⟩ 606:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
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
    have repay:8201*(K-r+w)-20604≤3353*K+9062*r-12350*e+29413*i+606*ρ:=by
      linarith
    have pos:3353*(K-r+w)≤3353*K+9062*r-12350*e+29413*i:=by
      linarith
    have neg: -9062*(K-r+w)-12350≤3353*K+9062*r-12350*e+29413*i:=by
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
    have lo:512≤H:=by clear * - range;omega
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
    have lo:512≤H:=by clear * - range;omega
    have hf:0≤3353*K+9062*r-12350*e+29413*i:=by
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
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤606) qn)
    have qn50:=q
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
    have rlo:512≤ H:=by clear * - range;omega
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
    clear qn50
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u:=ht h
      · have cut:0≤189216*s+366468*a+223596*H-741000*e+756864*v+1197132*i+189216*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith
      · have cut:0≤189216*s+366468*a+182763*H-741000*e+756864*v+1197132*i+189216*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith
      · have cut:0≤189216*s+366468*a+212370*H-741000*e+756864*v+1197132*i+189216*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith
      · have cut:0≤189216*s+366468*a+16737*H-741000*e+756864*v+1197132*i+189216*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith
      · have cut:0≤189216*s+366468*a+108264*H-741000*e+756864*v+1197132*i+189216*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith
      · have cut:0≤189216*s+366468*a+5511*H-741000*e+756864*v+1197132*i+189216*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith
      · have cut:0≤-120708*a+189216*y+3186*H-444600*e+1058868*i:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 py rlo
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
        · have cut:0≤-120708*a+189216*y+16875*H-444600*e+1058868*i:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 py rlo
            clear_value y
            by_cases vv:v=1
            · have:=va vv
              omega
            by_cases ii:i=1
            · by_cases bb:b=1 <;> omega
            by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith
        · have cut:0≤-120708*a+189216*y+19188*H-444600*e+1058868*i:=by
            clear * - he hi hv b0 bi ie ha va hy hy3 py rlo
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
      · have cut:0≤189216*s+366468*a+383595*H-741000*e+756864*v+1197132*i+189216*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith
      · have cut:0≤189216*s+366468*a+389982*H-741000*e+756864*v+1197132*i+189216*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith
      · have cut:0≤-120708*a+189216*y+195903*H-444600*e+1058868*i:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 py rlo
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
      · have cut:0≤189216*s+366468*a+418713*H-741000*e+756864*v+1197132*i+189216*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith
      · have cut:0≤189216*s+366468*a+425100*H-741000*e+756864*v+1197132*i+189216*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith
      · have cut:0≤-120708*a+189216*y+254817*H-444600*e+1058868*i:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 py rlo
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
      · have cut:0≤10059*s+10059*a+14771*y+71662*H-74100*e+40236*v+146301*i+10059*b:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo
          clear_value s y
          by_cases vv:v=1
          · have:=va vv
            omega
          by_cases ii:i=1
          · by_cases bb:b=1 <;> omega
          by_cases ee:e=1 <;> first | omega | (rcases numA4 ha with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith
      · have cut:0≤10059*s+10059*a+14771*y+78128*H-74100*e+40236*v+146301*i+10059*b:=by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo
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
