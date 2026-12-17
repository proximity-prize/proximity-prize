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
theorem Point39.validQ50P128Big:ValidP50 128 pSpec45 ⟨3355,9026,0,7177,12350,2338,825,0,0,0,15495,32079,0,0,130⟩ 668:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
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
    have repay:8699*(K-r+w)-22712≤3355*K+9026*r-12350*e-15495*v+32079*i+668*ρ:=by
      linarith
    have pos:3355*(K-r+w)≤3355*K+9026*r-12350*e-15495*v+32079*i:=by
      linarith
    have neg: -9026*(K-r+w)-12350≤3355*K+9026*r-12350*e-15495*v+32079*i:=by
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
    have hf:0≤3355*K+9026*r-12350*e-15495*v+32079*i:=by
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
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤668) qn)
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
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u:=ht h
      · have modL:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut:0≤188832*s+365196*a+221772*H-741000*e-174372*v+1358244*i+188832*b:=by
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
        have cut:0≤188832*s+365196*a+182781*H-741000*e-174372*v+1358244*i+188832*b:=by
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
        have cut:0≤188832*s+365196*a+211590*H-741000*e-174372*v+1358244*i+188832*b:=by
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
        have cut:0≤188832*s+365196*a+16599*H-741000*e-174372*v+1358244*i+188832*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv:v=1
          · have:=va vv
            have e1:e=1:=by omega
            have i0:i=0:=by omega
            have b1:b=0:=by omega
            have sl:2≤ s:=by omega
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
        have cut:0≤188832*s+365196*a+107808*H-741000*e-174372*v+1358244*i+188832*b:=by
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
        have cut:0≤188832*s+365196*a+6417*H-741000*e-174372*v+1358244*i+188832*b:=by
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
      · have modH:(y+256)%3=0:=by clear * - yi h range;omega
        have cut:0≤-120780*a+188832*y+2742*H-444600*e-557820*v+1154844*i:=by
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
        · have modH:(y+256)%3=0:=by clear * - yi h range;omega
          have cut:0≤-120780*a+188832*y+17277*H-444600*e-557820*v+1154844*i:=by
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
        · have modH:(y+256)%3=0:=by clear * - yi h range;omega
          have cut:0≤-120780*a+188832*y+19392*H-444600*e-557820*v+1154844*i:=by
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
      · have cut:0≤188832*s+365196*a+386985*H-741000*e-174372*v+1358244*i+188832*b:=by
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
      · have cut:0≤188832*s+365196*a+392394*H-741000*e-174372*v+1358244*i+188832*b:=by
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
      · have modH:(y+512)%3=0:=by clear * - yi h range;omega
        have cut:0≤-120780*a+188832*y+198165*H-444600*e-557820*v+1154844*i:=by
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
      · have cut:0≤188832*s+365196*a+422211*H-741000*e-174372*v+1358244*i+188832*b:=by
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
      · have cut:0≤188832*s+365196*a+427620*H-741000*e-174372*v+1358244*i+188832*b:=by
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
      · have modH:(y+768)%3=0:=by clear * - yi h range;omega
        have cut:0≤-120780*a+188832*y+257067*H-444600*e-557820*v+1154844*i:=by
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
      · have cut:0≤10065*s+10065*a+14697*y+72330*H-74100*e-52710*v+162279*i+10065*b:=by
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
      · have cut:0≤10065*s+10065*a+14697*y+78792*H-74100*e-52710*v+162279*i+10065*b:=by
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
theorem Point39.validQ50P256Two:ValidP50 256 pSpec45 ⟨3291,9124,0,7248,12350,2329,850,0,0,0,0,30943,0,21442,130⟩ 643:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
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
    have repay:8435*(K-r+w)-21862≤3291*K+9124*r-12350*e+30943*i+643*ρ:=by
      linarith
    have pos:3291*(K-r+w)≤3291*K+9124*r-12350*e+30943*i:=by
      linarith
    have neg: -9124*(K-r+w)-12350≤3291*K+9124*r-12350*e+30943*i:=by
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
    have hf:0≤3291*K+9124*r+9092*e+30943*i:=by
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
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤643) qn)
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
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u:=ht h
      · have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut:0≤188472*s+367956*a+223032*H+545520*e+753888*v+1291164*i+188472*b:=by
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
        have cut:0≤188472*s+367956*a+181761*H+545520*e+753888*v+1291164*i+188472*b:=by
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
        have cut:0≤188472*s+367956*a+211290*H+545520*e+753888*v+1291164*i+188472*b:=by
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
        have cut:0≤188472*s+367956*a+14019*H+545520*e+753888*v+1291164*i+188472*b:=by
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
        have cut:0≤188472*s+367956*a+105948*H+545520*e+753888*v+1291164*i+188472*b:=by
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
        have cut:0≤188472*s+367956*a+2277*H+545520*e+753888*v+1291164*i+188472*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have ie0:(e=0∧i=0∧v=0∧b=0)∨(e=1∧i=0∧v=0∧b=0) ∨
              (e=1∧i=0∧v=1∧b=0∧a=1)∨(e=1∧i=1∧v=0∧b=0)∨(e=1∧i=1∧v=0∧b=1):=by
            by_cases vv:v=1
            · have:=va vv;omega
            omega
          rcases ie0 with hq|hq|hq|hq|hq
          all_goals
            first | omega | (rcases numA4 ha with av|av|av|av|av <;> first | omega | (by_cases ss:2≤ s <;> omega))
        unfold s at cut
        linarith
      · have modH:(y+512)%3=0:=by clear * - yi h range;omega
        have cut:0≤-118476*a+188472*y+618*H+327312*e+1113948*i:=by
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
        · have modH:(y+512)%3=0:=by clear * - yi h range;omega
          have cut:0≤-118476*a+188472*y+13677*H+327312*e+1113948*i:=by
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
        · have modH:(y+512)%3=0:=by clear * - yi h range;omega
          have cut:0≤-118476*a+188472*y+15216*H+327312*e+1113948*i:=by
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
      · have cut:0≤188472*s+367956*a+379905*H+545520*e+753888*v+1291164*i+188472*b:=by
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
      · have cut:0≤188472*s+367956*a+386034*H+545520*e+753888*v+1291164*i+188472*b:=by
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
      · have modH:(y+1024)%3=0:=by clear * - yi h range;omega
        have cut:0≤-118476*a+188472*y+192945*H+327312*e+1113948*i:=by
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
      · have cut:0≤188472*s+367956*a+411711*H+545520*e+753888*v+1291164*i+188472*b:=by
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
      · have cut:0≤188472*s+367956*a+417840*H+545520*e+753888*v+1291164*i+188472*b:=by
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
      · have modH:(y+1536)%3=0:=by clear * - yi h range;omega
        have cut:0≤-118476*a+188472*y+249723*H+327312*e+1113948*i:=by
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
      · have cut:0≤9873*s+9873*a+14957*y+70804*H+54552*e+39492*v+156039*i+9873*b:=by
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
      · have cut:0≤9873*s+9873*a+14957*y+76976*H+54552*e+39492*v+156039*i+9873*b:=by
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
theorem Point39.validQ50P256Four:ValidP50 256 pSpec45 ⟨3358,9057,0,7232,12350,2263,874,0,0,0,0,30408,0,3326,126⟩ 629:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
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
    have repay:8390*(K-r+w)-21386≤3358*K+9057*r-12350*e+30408*i+629*ρ:=by
      linarith
    have pos:3358*(K-r+w)≤3358*K+9057*r-12350*e+30408*i:=by
      linarith
    have neg: -9057*(K-r+w)-12350≤3358*K+9057*r-12350*e+30408*i:=by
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
    have hf:0≤3358*K+9057*r-9024*e+30408*i:=by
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
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤629) qn)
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
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u:=ht h
      · have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut:0≤189276*s+366348*a+223176*H-541440*e+757104*v+1256652*i+189276*b:=by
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
        have cut:0≤189276*s+366348*a+179388*H-541440*e+757104*v+1256652*i+189276*b:=by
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
        have cut:0≤189276*s+366348*a+210240*H-541440*e+757104*v+1256652*i+189276*b:=by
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
        have cut:0≤189276*s+366348*a+15252*H-541440*e+757104*v+1256652*i+189276*b:=by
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
        have cut:0≤189276*s+366348*a+106584*H-541440*e+757104*v+1256652*i+189276*b:=by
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
        have cut:0≤189276*s+366348*a+2316*H-541440*e+757104*v+1256652*i+189276*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have ie0:(e=0∧i=0∧v=0∧b=0)∨(e=1∧i=0∧v=0∧b=0) ∨
              (e=1∧i=0∧v=1∧b=0∧a=1)∨(e=1∧i=1∧v=0∧b=0)∨(e=1∧i=1∧v=0∧b=1):=by
            by_cases vv:v=1
            · have:=va vv;omega
            omega
          rcases ie0 with hq|hq|hq|hq|hq
          all_goals
            first | omega | (rcases numA4 ha with av|av|av|av|av <;> first | omega | (by_cases ss:2≤ s <;> omega))
        unfold s at cut
        linarith
      · have modH:(y+512)%3=0:=by clear * - yi h range;omega
        have cut:0≤-120888*a+189276*y+3324*H-324864*e+1094688*i:=by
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
        · have modH:(y+512)%3=0:=by clear * - yi h range;omega
          have cut:0≤-120888*a+189276*y+15690*H-324864*e+1094688*i:=by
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
        · have modH:(y+512)%3=0:=by clear * - yi h range;omega
          have cut:0≤-120888*a+189276*y+18696*H-324864*e+1094688*i:=by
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
      · have cut:0≤189276*s+366348*a+372900*H-541440*e+757104*v+1256652*i+189276*b:=by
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
      · have cut:0≤189276*s+366348*a+381072*H-541440*e+757104*v+1256652*i+189276*b:=by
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
      · have modH:(y+1024)%3=0:=by clear * - yi h range;omega
        have cut:0≤-120888*a+189276*y+189546*H-324864*e+1094688*i:=by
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
      · have cut:0≤189276*s+366348*a+406068*H-541440*e+757104*v+1256652*i+189276*b:=by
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
      · have cut:0≤189276*s+366348*a+414240*H-541440*e+757104*v+1256652*i+189276*b:=by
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
      · have modH:(y+1536)%3=0:=by clear * - yi h range;omega
        have cut:0≤-120888*a+189276*y+247302*H-324864*e+1094688*i:=by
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
      · have cut:0≤10074*s+10074*a+14756*y+69604*H-54144*e+40296*v+152226*i+10074*b:=by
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
      · have cut:0≤10074*s+10074*a+14756*y+75872*H-54144*e+40296*v+152226*i+10074*b:=by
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
theorem Point39.validQ50P256Five:ValidP50 256 pSpec45 ⟨3369,9046,0,7221,12350,2263,871,0,0,0,0,30291,0,0,126⟩ 626:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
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
    have repay:8377*(K-r+w)-21284≤3369*K+9046*r-12350*e+30291*i+626*ρ:=by
      linarith
    have pos:3369*(K-r+w)≤3369*K+9046*r-12350*e+30291*i:=by
      linarith
    have neg: -9046*(K-r+w)-12350≤3369*K+9046*r-12350*e+30291*i:=by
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
    have hf:0≤3369*K+9046*r-12350*e+30291*i:=by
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
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤626) qn)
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
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u:=ht h
      · have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut:0≤189408*s+366084*a+223308*H-741000*e+757632*v+1249236*i+189408*b:=by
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
        have cut:0≤189408*s+366084*a+179799*H-741000*e+757632*v+1249236*i+189408*b:=by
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
        have cut:0≤189408*s+366084*a+210570*H-741000*e+757632*v+1249236*i+189408*b:=by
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
        have cut:0≤189408*s+366084*a+15861*H-741000*e+757632*v+1249236*i+189408*b:=by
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
        have cut:0≤189408*s+366084*a+107112*H-741000*e+757632*v+1249236*i+189408*b:=by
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
        have cut:0≤189408*s+366084*a+3123*H-741000*e+757632*v+1249236*i+189408*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have ie0:(e=0∧i=0∧v=0∧b=0)∨(e=1∧i=0∧v=0∧b=0) ∨
              (e=1∧i=0∧v=1∧b=0∧a=1)∨(e=1∧i=1∧v=0∧b=0)∨(e=1∧i=1∧v=0∧b=1):=by
            by_cases vv:v=1
            · have:=va vv;omega
            omega
          rcases ie0 with hq|hq|hq|hq|hq
          all_goals
            first | omega | (rcases numA4 ha with av|av|av|av|av <;> first | omega | (by_cases ss:2≤ s <;> omega))
        unfold s at cut
        linarith
      · have modH:(y+512)%3=0:=by clear * - yi h range;omega
        have cut:0≤-121284*a+189408*y+3786*H-444600*e+1090476*i:=by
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
        · have modH:(y+512)%3=0:=by clear * - yi h range;omega
          have cut:0≤-121284*a+189408*y+16359*H-444600*e+1090476*i:=by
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
        · have modH:(y+512)%3=0:=by clear * - yi h range;omega
          have cut:0≤-121284*a+189408*y+19464*H-444600*e+1090476*i:=by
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
      · have cut:0≤189408*s+366084*a+374235*H-741000*e+757632*v+1249236*i+189408*b:=by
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
      · have cut:0≤189408*s+366084*a+382326*H-741000*e+757632*v+1249236*i+189408*b:=by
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
      · have modH:(y+1024)%3=0:=by clear * - yi h range;omega
        have cut:0≤-121284*a+189408*y+190479*H-444600*e+1090476*i:=by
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
      · have cut:0≤189408*s+366084*a+408129*H-741000*e+757632*v+1249236*i+189408*b:=by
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
      · have cut:0≤189408*s+366084*a+416220*H-741000*e+757632*v+1249236*i+189408*b:=by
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
      · have modH:(y+1536)%3=0:=by clear * - yi h range;omega
        have cut:0≤-121284*a+189408*y+248697*H-444600*e+1090476*i:=by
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
      · have cut:0≤10107*s+10107*a+14723*y+69886*H-74100*e+40428*v+151425*i+10107*b:=by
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
      · have cut:0≤10107*s+10107*a+14723*y+76220*H-74100*e+40428*v+151425*i+10107*b:=by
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
theorem Point39.validQ50P256Big:ValidP50 256 pSpec45 ⟨3369,9046,0,7221,12350,2263,871,0,0,0,0,30291,0,0,126⟩ 626:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost ρ qn qh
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
    have repay:8377*(K-r+w)-21284≤3369*K+9046*r-12350*e+30291*i+626*ρ:=by
      linarith
    have pos:3369*(K-r+w)≤3369*K+9046*r-12350*e+30291*i:=by
      linarith
    have neg: -9046*(K-r+w)-12350≤3369*K+9046*r-12350*e+30291*i:=by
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
    have hf:0≤3369*K+9046*r-12350*e+30291*i:=by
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
    refine add_nonneg ?_ (mul_nonneg (by decide:(0:ℤ)≤626) qn)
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
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u:=ht h
      · have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut:0≤189408*s+366084*a+223308*H-741000*e+757632*v+1249236*i+189408*b:=by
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
        have cut:0≤189408*s+366084*a+179799*H-741000*e+757632*v+1249236*i+189408*b:=by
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
        have cut:0≤189408*s+366084*a+210570*H-741000*e+757632*v+1249236*i+189408*b:=by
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
        have cut:0≤189408*s+366084*a+15861*H-741000*e+757632*v+1249236*i+189408*b:=by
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
        have cut:0≤189408*s+366084*a+107112*H-741000*e+757632*v+1249236*i+189408*b:=by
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
        have cut:0≤189408*s+366084*a+3123*H-741000*e+757632*v+1249236*i+189408*b:=by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have ie0:(e=0∧i=0∧v=0∧b=0)∨(e=1∧i=0∧v=0∧b=0) ∨
              (e=1∧i=0∧v=1∧b=0∧a=1)∨(e=1∧i=1∧v=0∧b=0)∨(e=1∧i=1∧v=0∧b=1):=by
            by_cases vv:v=1
            · have:=va vv;omega
            omega
          rcases ie0 with hq|hq|hq|hq|hq
          all_goals
            first | omega | (rcases numA4 ha with av|av|av|av|av <;> first | omega | (by_cases ss:2≤ s <;> omega))
        unfold s at cut
        linarith
      · have modH:(y+512)%3=0:=by clear * - yi h range;omega
        have cut:0≤-121284*a+189408*y+3786*H-444600*e+1090476*i:=by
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
        · have modH:(y+512)%3=0:=by clear * - yi h range;omega
          have cut:0≤-121284*a+189408*y+16359*H-444600*e+1090476*i:=by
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
        · have modH:(y+512)%3=0:=by clear * - yi h range;omega
          have cut:0≤-121284*a+189408*y+19464*H-444600*e+1090476*i:=by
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
      · have cut:0≤189408*s+366084*a+374235*H-741000*e+757632*v+1249236*i+189408*b:=by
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
      · have cut:0≤189408*s+366084*a+382326*H-741000*e+757632*v+1249236*i+189408*b:=by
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
      · have modH:(y+1024)%3=0:=by clear * - yi h range;omega
        have cut:0≤-121284*a+189408*y+190479*H-444600*e+1090476*i:=by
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
      · have cut:0≤189408*s+366084*a+408129*H-741000*e+757632*v+1249236*i+189408*b:=by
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
      · have cut:0≤189408*s+366084*a+416220*H-741000*e+757632*v+1249236*i+189408*b:=by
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
      · have modH:(y+1536)%3=0:=by clear * - yi h range;omega
        have cut:0≤-121284*a+189408*y+248697*H-444600*e+1090476*i:=by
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
      · have cut:0≤10107*s+10107*a+14723*y+69886*H-74100*e+40428*v+151425*i+10107*b:=by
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
      · have cut:0≤10107*s+10107*a+14723*y+76220*H-74100*e+40428*v+151425*i+10107*b:=by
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
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
