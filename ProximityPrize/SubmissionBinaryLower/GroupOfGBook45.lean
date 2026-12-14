import ProximityPrize.SubmissionBinaryLower.GroupOfG45512Two
import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.GroupOfG45128Mid
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaTerminalLogArithmetic6430

-- Source unit G45128Big.lean
section UnitOfG45128Big
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validG45128Big : Valid45 128 gSpec45 ⟨75572,97345,46887,50834,172900,2915,4765,0,0,0,206615,453014,226499,0,3532⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.Zero45 at cost
    clear hsp

    have zlo : 128 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 75572*(K-r+w) ≤ 75572*K+97345*r-46887*w-172900*e-206615*v+453014*i-226499*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -97345*(K-r+w)-172900 ≤ 75572*K+97345*r-46887*w-172900*e-206615*v+453014*i-226499*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [neg,h,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    clear hstep
    unfold Point39.Far45 at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 128 ≤ H := by clear * - range; omega
    have hiH : H ≤ 128 := by clear * - range; omega
    rcases hY with hY|hY|hY|hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · have hR : 11*H+6*v-6*i+2*b+8*v≤10*r := by linarith only [h,va,hY.1,so,hG]
      have hW : 6*w≤4*r+H+6*i-2*b-8*v := by linarith only [hY.1,so]
      have hvv : v+i≤e := by
        clear * - src sv hi he hv
        by_cases vv : v=1
        · have := sv vv; omega
        by_cases ii : i=1
        · have := src ii; omega
        omega
      by_cases ee : e=1 <;> by_cases ii : i=1 <;> by_cases vv : v=1 <;> omega
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,gSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 128 ≤ H := by clear * - range; omega
    have hiH : H ≤ 128 := by clear * - range; omega
    have hf : 0 ≤ 75572*K+97345*r-46887*w-172900*e-206615*v+453014*i-226499*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2]
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,gSpec45] at hmt ht
    have rlo : 128≤H := by clear * - range; omega
    have rhi : H≤128 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    have cutU : 0≤3544512*s+3285996*a+61080*H-10374000*e+1781148*v+16547304*i-10045428*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-4408524*a+3544512*y+22416*H-6224400*e-7438140*v+16308504*i-8153964*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
      rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤-54606*a+212892*y+24066*H-1037400*e-332826*v+2037936*i-1132278*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM1 : 0≤3544512*s+3285996*a+54336*H-10374000*e+1781148*v+16547304*i-10045428*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM1
        linarith only [cutUM1,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3 : 0≤3544512*s+3285996*a+48504*H-10374000*e+1781148*v+16547304*i-10045428*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM3
        linarith only [cutUM3,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤3544512*s+3285996*a+42672*H-10374000*e+1781148*v+16547304*i-10045428*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM5
        linarith only [cutUM5,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+256)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-4408524*a+3544512*y+14232*H-6224400*e-7438140*v+16308504*i-8153964*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold y at cutWM1
        linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+256)%3=0 := by clear * - yi h range; omega
          have cutWM1 : 0≤-4408524*a+3544512*y+14232*H-6224400*e-7438140*v+16308504*i-8153964*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
            rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
          unfold y at cutWM1
          linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,h7]
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u,h7]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfG45128Big

-- Source unit G45256Three.lean
section UnitOfG45256Three
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validG45256Three : Valid45 256 gSpec45 ⟨21652,27753,13441,14703,49400,1030,1445,0,0,0,59033,129432,64714,35091,992⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.Zero45 at cost
    clear hsp

    have zlo : 256 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 21652*(K-r+w) ≤ 21652*K+27753*r-13441*w-49400*e-59033*v+129432*i-64714*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -27753*(K-r+w)-49400 ≤ 21652*K+27753*r-13441*w-49400*e-59033*v+129432*i-64714*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [neg,h,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    clear hstep
    unfold Point39.Far45 at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 256 ≤ H := by clear * - range; omega
    have hiH : H ≤ 256 := by clear * - range; omega
    rcases hY with hY|hY|hY|hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · have hR : 11*H+6*v-6*i+2*b+8*v≤10*r := by linarith only [h,va,hY.1,so,hG]
      have hW : 6*w≤4*r+H+6*i-2*b-8*v := by linarith only [hY.1,so]
      have hvv : v+i≤e := by
        clear * - src sv hi he hv
        by_cases vv : v=1
        · have := sv vv; omega
        by_cases ii : i=1
        · have := src ii; omega
        omega
      by_cases ee : e=1 <;> by_cases ii : i=1 <;> by_cases vv : v=1 <;> omega
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,gSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 256 ≤ H := by clear * - range; omega
    have hiH : H ≤ 256 := by clear * - range; omega
    have hf : 0 ≤ 21652*K+27753*r-13441*w-14309*e-59033*v+129432*i-64714*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2]
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,gSpec45] at hmt ht
    have rlo : 256≤H := by clear * - range; omega
    have rhi : H≤256 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    have cutU : 0≤1013976*s+936348*a+72*H-858540*e+513924*v+4723992*i-2868864*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-1263348*a+1013976*y+2448*H-515124*e-2125188*v+4659552*i-2329704*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
      rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤-15690*a+60736*y+5690*H-85854*e-94374*v+581724*i-323328*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤1013976*s+936348*a-7224*H-858540*e+513924*v+4723992*i-2868864*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
              (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
            clear * - he hi hv b0 bi ie va
            by_cases vv : v=1
            · have := va vv
              omega
            omega
          rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
            rcases av with av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith only [cutUM5,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+512)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-1263348*a+1013976*y-1692*H-515124*e-2125188*v+4659552*i-2329704*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold y at cutWM1
        linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+512)%3=0 := by clear * - yi h range; omega
          have cutWM1 : 0≤-1263348*a+1013976*y-1692*H-515124*e-2125188*v+4659552*i-2329704*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
            rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
          unfold y at cutWM1
          linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,h7]
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u,h7]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfG45256Three

-- Source unit G45256Big.lean
section UnitOfG45256Big
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validG45256Big : Valid45 256 gSpec45 ⟨21628,27789,13354,14678,49400,892,1443,0,0,0,59033,129444,64714,0,991⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.Zero45 at cost
    clear hsp

    have zlo : 256 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 21628*(K-r+w) ≤ 21628*K+27789*r-13354*w-49400*e-59033*v+129444*i-64714*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -27789*(K-r+w)-49400 ≤ 21628*K+27789*r-13354*w-49400*e-59033*v+129444*i-64714*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [neg,h,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    clear hstep
    unfold Point39.Far45 at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 256 ≤ H := by clear * - range; omega
    have hiH : H ≤ 256 := by clear * - range; omega
    rcases hY with hY|hY|hY|hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · have hR : 11*H+6*v-6*i+2*b+8*v≤10*r := by linarith only [h,va,hY.1,so,hG]
      have hW : 6*w≤4*r+H+6*i-2*b-8*v := by linarith only [hY.1,so]
      have hvv : v+i≤e := by
        clear * - src sv hi he hv
        by_cases vv : v=1
        · have := sv vv; omega
        by_cases ii : i=1
        · have := src ii; omega
        omega
      by_cases ee : e=1 <;> by_cases ii : i=1 <;> by_cases vv : v=1 <;> omega
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,gSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 256 ≤ H := by clear * - range; omega
    have hiH : H ≤ 256 := by clear * - range; omega
    have hf : 0 ≤ 21628*K+27789*r-13354*w-49400*e-59033*v+129444*i-64714*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2]
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,gSpec45] at hmt ht
    have rlo : 256≤H := by clear * - range; omega
    have rhi : H≤256 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    have cutU : 0≤1012788*s+939444*a+8946*H-2964000*e+509172*v+4728276*i-2870052*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-1259352*a+1012788*y+3348*H-1778400*e-2125188*v+4659984*i-2329704*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
      rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤-15240*a+60658*y+5984*H-296400*e-94662*v+582012*i-323400*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤1012788*s+939444*a+1758*H-2964000*e+509172*v+4728276*i-2870052*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have opt : (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
              (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
            clear * - he hi hv b0 bi ie va
            by_cases vv : v=1
            · have := va vv
              omega
            omega
          rcases opt with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
          · omega
          all_goals
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
            rcases av with av|av|av|av|av <;> omega
        unfold s at cutUM5
        linarith only [cutUM5,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u]
      · rcases h7 h u.1 with h7|h7
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,h7]
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u,h7]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfG45256Big

-- Source unit G45512One.lean
section UnitOfG45512One
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validG45512One : Valid45 (-512) gSpec45 ⟨54345,69188,33471,36893,123500,2540,3629,0,0,0,147582,323602,161785,247000,2489⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.Zero45 at cost
    clear hsp

    have zlo : 512 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 54345*(K-r+w) ≤ 54345*K+69188*r-33471*w-123500*e-147582*v+323602*i-161785*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -69188*(K-r+w)-123500 ≤ 54345*K+69188*r-33471*w-123500*e-147582*v+323602*i-161785*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [neg,h,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    clear hstep
    unfold Point39.Far45 at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 512 ≤ H := by clear * - range; omega
    have hiH : H ≤ 512 := by clear * - range; omega
    rcases hY with hY|hY|hY|hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · have hR : 11*H+6*v-6*i+2*b+8*v≤10*r := by linarith only [h,va,hY.1,so,hG]
      have hW : 6*w≤4*r+H+6*i-2*b-8*v := by linarith only [hY.1,so]
      have hvv : v+i≤e := by
        clear * - src sv hi he hv
        by_cases vv : v=1
        · have := sv vv; omega
        by_cases ii : i=1
        · have := src ii; omega
        omega
      by_cases ee : e=1 <;> by_cases ii : i=1 <;> by_cases vv : v=1 <;> omega
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,gSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 512 ≤ H := by clear * - range; omega
    have hiH : H ≤ 512 := by clear * - range; omega
    have hf : 0 ≤ 54345*K+69188*r-33471*w+123500*e-147582*v+323602*i-161785*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2]
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,gSpec45] at hmt ht
    have rlo : 512≤H := by clear * - range; omega
    have rhi : H≤512 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    have cutU : 0≤2536188*s+2339604*a+2889*H+7410000*e+1289832*v+11807556*i-7170912*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-3161376*a+2536188*y+6531*H+4446000*e-5312952*v+11649672*i-5824260*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤-37791*a+150973*y+14408*H+741000*e-233352*v+1452507*i-807675*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3 : 0≤2536188*s+2339604*a-6909*H+7410000*e+1289832*v+11807556*i-7170912*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM3
        linarith only [cutUM3,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤2536188*s+2339604*a-16707*H+7410000*e+1289832*v+11807556*i-7170912*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM5
        linarith only [cutUM5,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+1024)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-3161376*a+2536188*y-2310*H+4446000*e-5312952*v+11649672*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold y at cutWM1
        linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+1024)%3=0 := by clear * - yi h range; omega
          have cutWM1 : 0≤-3161376*a+2536188*y-2310*H+4446000*e-5312952*v+11649672*i-5824260*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
            rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
          unfold y at cutWM1
          linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,h7]
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u,h7]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfG45512One

-- Source unit G45512Big.lean
section UnitOfG45512Big
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validG45512Big : Valid45 0 gSpec45 ⟨21711,27706,13374,14639,49400,873,1395,0,0,0,59033,129444,64714,0,1008⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.Zero45 at cost
    clear hsp

    have zlo : 512 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 21711*(K-r+w) ≤ 21711*K+27706*r-13374*w-49400*e-59033*v+129444*i-64714*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -27706*(K-r+w)-49400 ≤ 21711*K+27706*r-13374*w-49400*e-59033*v+129444*i-64714*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [neg,h,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    clear hstep
    unfold Point39.Far45 at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 512 ≤ H := by clear * - range; omega
    rcases hY with hY|hY|hY|hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo]
    · have hR : 11*H+6*v-6*i+2*b+8*v≤10*r := by linarith only [h,va,hY.1,so,hG]
      have hW : 6*w≤4*r+H+6*i-2*b-8*v := by linarith only [hY.1,so]
      have hvv : v+i≤e := by
        clear * - src sv hi he hv
        by_cases vv : v=1
        · have := sv vv; omega
        by_cases ii : i=1
        · have := src ii; omega
        omega
      by_cases ee : e=1 <;> by_cases ii : i=1 <;> by_cases vv : v=1 <;> omega
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,gSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 512 ≤ H := by clear * - range; omega
    have hf : 0 ≤ 21711*K+27706*r-13374*w-49400*e-59033*v+129444*i-64714*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2]
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo]
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo]
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,big]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,big]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,gSpec45] at hmt ht
    have rlo : 512≤H := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    have cutU : 0≤1014024*s+936972*a+4797*H-2964000*e+514116*v+4724568*i-2868816*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-1263060*a+1014024*y+2166*H-1778400*e-2125188*v+4659984*i-2329704*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
      rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤-15111*a+60449*y+5806*H-296400*e-93666*v+581265*i-323151*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u]
      · rcases h7 h u.1 with h7|h7
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,h7]
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u,h7]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfG45512Big

-- Source unit G451024One.lean
section UnitOfG451024One
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validG451024One : Valid45 1024 gSpec45 ⟨5436,6919,3353,3668,12350,241,351,0,0,0,14758,32361,16178,17575,252⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.Zero45 at cost
    clear hsp

    have zlo : 1024 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 5436*(K-r+w) ≤ 5436*K+6919*r-3353*w-12350*e-14758*v+32361*i-16178*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -6919*(K-r+w)-12350 ≤ 5436*K+6919*r-3353*w-12350*e-14758*v+32361*i-16178*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [pos,h,hc,hL,hH]
    · linarith only [neg,h,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    clear hstep
    unfold Point39.Far45 at hY
    have va : v≤a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 1024 ≤ H := by clear * - range; omega
    have hiH : H ≤ 1024 := by clear * - range; omega
    rcases hY with hY|hY|hY|hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · have hR : 11*H+6*v-6*i+2*b+8*v≤10*r := by linarith only [h,va,hY.1,so,hG]
      have hW : 6*w≤4*r+H+6*i-2*b-8*v := by linarith only [hY.1,so]
      have hvv : v+i≤e := by
        clear * - src sv hi he hv
        by_cases vv : v=1
        · have := sv vv; omega
        by_cases ii : i=1
        · have := src ii; omega
        omega
      by_cases ee : e=1 <;> by_cases ii : i=1 <;> by_cases vv : v=1 <;> omega
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,gSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 1024 ≤ H := by clear * - range; omega
    have hiH : H ≤ 1024 := by clear * - range; omega
    have hf : 0 ≤ 5436*K+6919*r-3353*w+5225*e-14758*v+32361*i-16178*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
      have even : e=0 := by omega
      linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2]
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · rcases hM with hm|hm <;> linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH]
      · have wr : 3*w≤2*r+3*i-4*v-b := by linarith only [so,hkw]
        have ve : i+v≤e := by
          have vp := hv3.2
          clear * - hi hv he vp src
          by_cases h : v=1
          · have := vp h; omega
          by_cases h : i=1
          · have := src h; omega
          omega
        have rh : H≤2*(r+i) := by
          rcases hM with hm|hm
          · linarith only [hm,ha,h,u.1,wr,hi,hv.1,b0,hH]
          · linarith only [hm,h,u.1]
        have ev : H+2*e≤2*r+4*i := by
          obtain ⟨l,hl⟩ := hv3.1
          clear * - hl hp rh he hi
          omega
        linarith only [h,u,hkw,hc,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,ve,lo,hiH,wr,ev]
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
      · have hh := hhi big
        linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big]
      · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,gSpec45] at hmt ht
    have rlo : 1024≤H := by clear * - range; omega
    have rhi : H≤1024 := by clear * - range; omega
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith only [so]
    have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
    have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
    have hy3 : 3*(a-i)+e ≤ 2*y := by
      clear * - py hy hy' ha hi hv he src
      clear_value y
      by_cases h : i=1
      · have := src h
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := by omega
        rcases av with av|av|av|av|av <;> omega
      have iz : i=0 := by omega
      omega
    have ext : e+b ≤ s+a+i := by
      have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
      clear * - par hs0 ha hi hv he b0 bi
      clear_value s
      omega
    have va : v=1 → a=1 := fun h => (hv1 h).1
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    have cutU : 0≤253728*s+233844*a+1200*H+313500*e+129432*v+1180476*i-716952*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-316404*a+253728*y+864*H+188100*e-531288*v+1164996*i-582408*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤-3810*a+15108*y+1494*H+31350*e-23316*v+145242*i-80760*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutY
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM1 : 0≤253728*s+233844*a-216*H+313500*e+129432*v+1180476*i-716952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM1
        linarith only [cutUM1,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM3 : 0≤253728*s+233844*a-144*H+313500*e+129432*v+1180476*i-716952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM3
        linarith only [cutUM3,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤253728*s+233844*a-72*H+313500*e+129432*v+1180476*i-716952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM5
        linarith only [cutUM5,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+2048)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-316404*a+253728*y-144*H+188100*e-531288*v+1164996*i-582408*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold y at cutWM1
        linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+2048)%3=0 := by clear * - yi h range; omega
          have cutWM1 : 0≤-316404*a+253728*y-144*H+188100*e-531288*v+1164996*i-582408*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
            rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
          unfold y at cutWM1
          linarith only [cutWM1,hwr,hL,hX,hc,hH,hz,so,h,h7]
        · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u,h7]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfG451024One

-- Source unit GBook45.lean
section UnitOfGBook45
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8000

theorem row45_of_scores (t : Window) (d : FifthJet.Branch) (k : FifthJet.Trial)
    (H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S Sold : ℤ)
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ -H)
    (hx : 4*xT ≤ 8*zDen+degY)
    (hv : V ≤ FifthJet.Price d zDen degY)
    (hi : low ≤ nLow)
    (hzz : 0 ≤ zDen)
    (hs41 : 4*S ≤ 21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (h : Retained43 t d k → 0 ≤ (table t d (selected43 t)).score K degU (524288+zDen-degR) (524288+zDen) degY c Λ xT V zDen
      nThree low nOne joint Sold)
    (skip41 : t≠.h16 → d≠.z → k=.skip → 572*524288-32*zDen+300*degY+1164*nThree+0*nOne ≤ 194*degK+600*degU+444*degR+1312*nLow+0*256)
    (range : t.bound H) (hrange : t=.h512 → H=512 ∨ 1024≤H)
    (minY : 4*zDen+2*H≤degY)
    (caps : B6444Jet.Caps46 H zDen degY joint)
    (zscore : d=.z → 0≤411*K+578*degU-145*(524288+zDen-degR)-422*(524288+zDen)-299*degY+169*c+60*Λ+21*xT-1171*nThree+2597*low-1298*nOne)
    (all : ∀ (t' : ℤ) (P : Weight), Range43 t' H → (t'= -512 → zDen=0) → P.V=0 →
      Valid45 t' gSpec45 P → 0≤P.score K degU (524288+zDen-degR) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S) :
    Grows45 degR zDen degK degU degY nLow nOne nThree := by
  have hH : 16≤H := by
    clear * - range
    cases t <;> simp only [Window.bound] at range <;> omega
  have hzeta : 4*zDen+32 ≤ degY := by linarith only [hH,minY]
  by_cases z : d=.z
  · have amount : 1189089024+1424*zDen+1006*degY+4684*nThree+5192*nOne ≤ 822*degK+2312*degU+580*degR+10388*nLow := by
      linarith only [hk,hc,hl,hx,hi,hH,zscore z]
    exact .P4316ZOpenm0 (by exact_mod_cast hzeta) (by exact_mod_cast amount)
  by_cases t16 : t=.h16
  · specialize h ⟨z,t16⟩
    subst t
    cases d
    · simp only [selected43,table,Weight.score] at h
      simp only [FifthJet.Price] at hv
      have amount : 580*524288+332*zDen+154*degY+1164*nThree+1324*nOne ≤ 240*degK+516*degU+292*degR+2608*nLow := by
        linarith only [hk,hc,hl,hx,hi,hH,hzz,hv,h]
      exact .low0 (by exact_mod_cast hzeta) (by exact_mod_cast amount)
    · simp only [selected43,table,Weight.score] at h
      simp only [FifthJet.Price] at hv
      have amount : 568*524288+432*zDen+176*degY+1164*nThree+1324*nOne ≤ 240*degK+508*degU+304*degR+2608*nLow := by
        linarith only [hk,hc,hl,hx,hi,hH,hzz,hv,h]
      exact .low1 (by exact_mod_cast hzeta) (by exact_mod_cast amount)
    · exact (z rfl).elim
  have h32 : 32≤H := by
    clear * - range t16
    cases t <;> simp [Window.bound] at range t16 <;> omega
  by_cases ks : k=.skip
  · have amount : 572*524288-32*zDen+300*degY+1164*nThree ≤ 194*degK+600*degU+444*degR+1312*nLow := by linarith only [skip41 t16 z ks]
    have b : 4*zDen+64 ≤ degY := by linarith only [minY,h32]
    exact .skip (by exact_mod_cast b) (by exact_mod_cast amount)
  have sizes : H=32 ∨ H=64 ∨ H=128 ∨ H=256 ∨ H=512 ∨ 1024≤H := by
    clear * - range h32 hrange
    cases t <;> simp [Window.bound] at range hrange <;> omega
  have high44 : (H=512 ∨ 1024≤H) →
      (H=512 ∧ degY=1024 ∧ zDen=0 ∧ joint≤1) ∨
      (H=512 ∧ degY=2048 ∧ zDen=0 ∧ joint≤256) ∨
      (H=1024 ∧ degY=2048 ∧ zDen=0 ∧ joint≤1) ∨ 3072≤degY := by
    clear * - caps minY hzz
    rintro (hh|hh)
    · have := caps.level512 hh
      omega
    by_cases h : H=1024
    · have := caps.level1024 h
      omega
    have := caps.pow (by omega)
    omega
  rcases sizes with hh|hh|hh|hh|hg
  · by_cases dy : degY≤15104
    · have cm := caps.level32 hh dy
      have paid := all 32 ⟨10880,13853,6748,7921,24700,1332,1044,0,0,0,29516,64746,32357,49196,419⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validG4532Mid
      simp only [Weight.score] at paid
      have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
      have b1 : degY ≤ 15104 := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 88864153088+54456*zDen+69223*degY+354192*nThree+388284*nOne ≤ 65280*degK+166236*degU+80976*degR+776952*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g0m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 88864153088-66216*zDen+69223*degY+354192*nThree+388284*nOne ≤ 95448*degK+105900*degU+20640*degR+776952*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g0m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    have dy : 15104≤degY := le_of_not_ge dy
    have paid := all 32 ⟨31671,42446,20332,20645,74100,717,1625,0,0,0,88549,194158,97071,0,1573⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validG4532Big
    simp only [Weight.score] at paid
    have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
    have b1 : 15104 ≤ degY := by exact dy
    rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
    · rw [max_eq_left cut] at hs41
      have amount : 85935205504+28908*zDen+262650*degY+354196*nThree+388284*nOne ≤ 63342*degK+169784*degU+81328*degR+776632*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
      exact .g1m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · rw [max_eq_right cut] at hs41
      have amount : 85935205504-122100*zDen+262650*degY+354196*nThree+388284*nOne ≤ 101094*degK+94280*degU+5824*degR+776632*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
      exact .g1m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
  · by_cases dy : degY≤8320 ∧ 3*joint≤8448+degY
    · obtain ⟨dy,cm⟩ := dy
      have paid := all 64 ⟨54266,69267,34838,36312,86161,4509,3322,0,0,0,147582,323602,161785,120574,2561⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validG4564Mid
      simp only [Weight.score] at paid
      have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
      have b1 : degY ≤ 8320 := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 443565209088+154320*zDen+376766*degY+1770984*nThree+1941420*nOne ≤ 325596*degK+831204*degU+418056*degR+3883224*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g2m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 443565209088-583248*zDen+376766*degY+1770984*nThree+1941420*nOne ≤ 509988*degK+462420*degU+49272*degR+3883224*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g2m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    have dy : 65536+zDen≤8*degY := (caps.level64_46 hh).resolve_left dy
    have paid := all 64 ⟨107451,139566,66507,71939,247000,2901,6578,0,0,0,295165,647156,323570,0,5071⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validG4564Big
    simp only [Weight.score] at paid
    have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
    have b1 : 65536+zDen ≤ 8*degY := by exact dy
    rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
    · rw [max_eq_left cut] at hs41
      have amount : 290343989760+116216*zDen+878608*degY+1180660*nThree+1294280*nOne ≤ 214902*degK+558264*degU+266028*degR+2588624*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
      exact .g3m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · rw [max_eq_right cut] at hs41
      have amount : 290343989760-370600*zDen+878608*degY+1180660*nThree+1294280*nOne ≤ 336606*degK+314856*degU+22620*degR+2588624*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
      exact .g3m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
  · rcases caps.level128_46 hh with ⟨dy,cm⟩|dy
    · have paid := all 128 ⟨217812,276191,134648,147690,494000,11859,14385,0,0,0,590330,1294282,647140,534547,10017⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validG45128Mid
      simp only [Weight.score] at paid
      have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
      have b1 : degY ≤ 4352 := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 59119364565600+24048800*zDen+49225308*degY+236132000*nThree+258856000*nOne ≤ 43562400*degK+110476400*degU+53859200*degR+517712800*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g4m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 59119364565600-72114400*zDen+49225308*degY+236132000*nThree+258856000*nOne ≤ 67603200*degK+62394800*degU+5777600*degR+517712800*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g4m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · have paid := all 128 ⟨75572,97345,46887,50834,172900,2915,4765,0,0,0,206615,453014,226499,0,3532⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validG45128Big
      simp only [Weight.score] at paid
      have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
      have b1 : 4608 ≤ degY := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 204938230272+82536*zDen+614513*degY+826460*nThree+905996*nOne ≤ 151144*degK+389380*degU+187548*degR+1812056*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .g5m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 204938230272-256536*zDen+614513*degY+826460*nThree+905996*nOne ≤ 235912*degK+219844*degU+18012*degR+1812056*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .g5m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
  · rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
    · have paid := all 256 ⟨54351,69166,33781,36647,123500,2836,3479,0,0,0,147582,323586,161785,167562,2527⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validG45256One
      simp only [Weight.score] at paid
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=512 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 147701113304+58100*zDen+438097*degY+590328*nThree+647140*nOne ≤ 108702*degK+276664*degU+135124*degR+1294344*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g6m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 147701113304-184492*zDen+438097*degY+590328*nThree+647140*nOne ≤ 169350*degK+155368*degU+13828*degR+1294344*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g6m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
    · have paid := all 256 ⟨21745,27672,13512,14654,49400,1135,1392,0,0,0,59033,129444,64714,67025,1011⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validG45256Two
      simp only [Weight.score] at paid
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=1024 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 59035491840+23200*zDen+175234*degY+236132*nThree+258856*nOne ≤ 43490*degK+110688*degU+54048*degR+517776*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g7m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 59035491840-73856*zDen+175234*degY+236132*nThree+258856*nOne ≤ 67754*degK+62160*degU+5520*degR+517776*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g7m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
    · have paid := all 256 ⟨21652,27753,13441,14703,49400,1030,1445,0,0,0,59033,129432,64714,35091,992⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validG45256Three
      simp only [Weight.score] at paid
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=1536 := by exact dy
      have b2 : zDen=256 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 58956350848+25128*zDen+175738*degY+236132*nThree+258856*nOne ≤ 43304*degK+111012*degU+53764*degR+517728*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g8m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 58956350848-70104*zDen+175738*degY+236132*nThree+258856*nOne ≤ 67112*degK+63396*degU+6148*degR+517728*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g8m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
    · have paid := all 256 ⟨21652,27753,13441,14703,49400,1030,1445,0,0,0,59033,129432,64714,35091,992⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validG45256Four
      simp only [Weight.score] at paid
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=2048 := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 58900205248+25128*zDen+175738*degY+236132*nThree+258856*nOne ≤ 43304*degK+111012*degU+53764*degR+517728*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g9m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 58900205248-70104*zDen+175738*degY+236132*nThree+258856*nOne ≤ 67112*degK+63396*degU+6148*degR+517728*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g9m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · have paid := all 256 ⟨54088,69417,33494,36737,123500,2316,3610,0,0,0,147582,323574,161785,43791,2478⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validG45256Five
      simp only [Weight.score] at paid
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=2560 := by exact dy
      have b2 : zDen=512 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 147008516352+63508*zDen+439646*degY+590328*nThree+647140*nOne ≤ 108176*degK+277668*degU+133976*degR+1294296*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g10m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 147008516352-174380*zDen+439646*degY+590328*nThree+647140*nOne ≤ 167648*degK+158724*degU+15032*degR+1294296*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g10m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
    · have paid := all 256 ⟨21628,27789,13354,14678,49400,892,1443,0,0,0,59033,129444,64714,0,991⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validG45256Big
      simp only [Weight.score] at paid
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : 3072 ≤ degY := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 58788842496+25316*zDen+175897*degY+236132*nThree+258856*nOne ≤ 43256*degK+111156*degU+53416*degR+517776*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .g11m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 58788842496-69820*zDen+175897*degY+236132*nThree+258856*nOne ≤ 67040*degK+63588*degU+5848*degR+517776*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .g11m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
  · rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
    · have paid := all (-512) ⟨54345,69188,33471,36893,123500,2540,3629,0,0,0,147582,323602,161785,247000,2489⟩ (by simpa [Range43] using hh) (fun _ => zz) rfl validG45512One
      simp only [Weight.score] at paid
      have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=1024 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 147570447520+62220*zDen+439191*degY+590328*nThree+647140*nOne ≤ 108690*degK+276752*degU+133884*degR+1294408*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g12m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 147570447520-176724*zDen+439191*degY+590328*nThree+647140*nOne ≤ 168426*degK+157280*degU+14412*degR+1294408*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g12m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
    · have paid := all (-512) ⟨5437,6922,3347,3686,12350,254,363,0,0,0,14758,32365,16178,24700,249⟩ (by simpa [Range43] using hh) (fun _ => zz) rfl validG45512Two
      simp only [Weight.score] at paid
      have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=2048 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 14724720640+6200*zDen+43917*degY+59032*nThree+64712*nOne ≤ 10874*degK+27688*degU+13388*degR+129460*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g13m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 14724720640-17704*zDen+43917*degY+59032*nThree+64712*nOne ≤ 16850*degK+15736*degU+1436*degR+129460*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g13m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
    · have paid := all 1024 ⟨5436,6919,3353,3668,12350,241,351,0,0,0,14758,32361,16178,17575,252⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validG451024One
      simp only [Weight.score] at paid
      have b0 : 4*zDen+2048 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=2048 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 14725471588+5952*zDen+43867*degY+59032*nThree+64712*nOne ≤ 10872*degK+27676*degU+13412*degR+129444*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g14m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 14725471588-18240*zDen+43867*degY+59032*nThree+64712*nOne ≤ 16920*degK+15580*degU+1316*degR+129444*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g14m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
    · have hh : 512≤H := by clear * - hg;omega
      have paid := all 0 ⟨21711,27706,13374,14639,49400,873,1395,0,0,0,59033,129444,64714,0,1008⟩ (by simpa [Range43] using hg) (fun h => by omega) rfl validG45512Big
      simp only [Weight.score] at paid
      have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
      have b1 : 3072 ≤ degY := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 58750375936+23888*zDen+175559*degY+236132*nThree+258856*nOne ≤ 43422*degK+110824*degU+53496*degR+517776*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .g15m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 58750375936-72880*zDen+175559*degY+236132*nThree+258856*nOne ≤ 67614*degK+62440*degU+5112*degR+517776*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .g15m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitOfGBook45
