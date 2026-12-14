import ProximityPrize.SubmissionBinaryLower.GroupOfEBook45

-- Source unit E45Psi256One.lean
section UnitOfE45Psi256One
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validE45Psi256One : Valid43 256 psiSpecE45 ⟨24193,25224,16155,12013,49400,2634,471,1011,0,0,59033,129444,64714,58460,1185⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,psiSpecE45,zero_mul] at cost
    clear hsp

    have zlo : 256 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 24193*(K-r+w) ≤ 24193*K+25224*r-16155*w-49400*e-59033*v+129444*i-64714*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -25224*(K-r+w)-49400 ≤ 24193*K+25224*r-16155*w-49400*e-59033*v+129444*i-64714*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    have negE : (K-r+w)%2=0 → -25224*(K-r+w) ≤ 24193*K+25224*r-16155*w-49400*e-59033*v+129444*i-64714*b := by
      intro tm
      have hk : e+2*v-i ≤ K := by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h : v=1
        · have := hv3 h; omega
        by_cases h : i=1
        · have := src h; omega
        omega
      have hu : e-i ≤ K+w := by clear * - tm hp he vw src hi hv; omega
      linarith only [hk,hu,he.1,hi,bi,hv.1]
    rcases cost with h|h|h|h|h|h|h|h
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · by_cases eq : 4*(K-r+w)= -2*H
      · have bg := negE (by clear * - eq mod16; omega)
        linarith only [bg,h,zlo,hc,hL,hX,hz]
      have more : 4*(K-r+w)≤ -2*H-4 := by clear * - h eq mod16;omega
      linarith only [neg,h,zlo,more,hc,hL,hX,hz]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [psiSpecE45,one_mul] at hY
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
    have bound : -6*H≤yT ∨ -6*H+4*(K-r+w)≤yT := by clear * - hY; omega
    clear hY
    rcases bound with hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,psiSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 256 ≤ H := by clear * - range; omega
    have hiH : H ≤ 256 := by clear * - range; omega
    have hf : 0 ≤ 24193*K+25224*r-16155*w+9060*e-59033*v+129444*i-64714*b := by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,psiSpecE45] at hmt ht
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
    have cutU : 0≤1077180*s+810660*a+1230*H+543600*e+766740*v+4535100*i-2805660*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-1452528*a+1077180*y+43359*H+326160*e-2125188*v+4659984*i-2329704*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤-24351*a+58565*y+15788*H+54360*e-63882*v+558927*i-315705*b := by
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
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM4 : 0≤1077180*s+810660*a-5100*H+543600*e+766740*v+4535100*i-2805660*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM4
        linarith only [cutUM4,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤1077180*s+810660*a-6195*H+543600*e+766740*v+4535100*i-2805660*b := by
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
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+512)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-1452528*a+1077180*y-4713*H+326160*e-2125188*v+4659984*i-2329704*b := by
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
end UnitOfE45Psi256One

-- Source unit E45Psi256Two.lean
section UnitOfE45Psi256Two
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validE45Psi256Two : Valid43 256 psiSpecE45 ⟨12101,12616,8077,6002,24700,1317,236,505,0,0,29516,64730,32357,29230,593⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,psiSpecE45,zero_mul] at cost
    clear hsp

    have zlo : 256 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 12101*(K-r+w) ≤ 12101*K+12616*r-8077*w-24700*e-29516*v+64730*i-32357*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -12616*(K-r+w)-24700 ≤ 12101*K+12616*r-8077*w-24700*e-29516*v+64730*i-32357*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    have negE : (K-r+w)%2=0 → -12616*(K-r+w) ≤ 12101*K+12616*r-8077*w-24700*e-29516*v+64730*i-32357*b := by
      intro tm
      have hk : e+2*v-i ≤ K := by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h : v=1
        · have := hv3 h; omega
        by_cases h : i=1
        · have := src h; omega
        omega
      have hu : e-i ≤ K+w := by clear * - tm hp he vw src hi hv; omega
      linarith only [hk,hu,he.1,hi,bi,hv.1]
    rcases cost with h|h|h|h|h|h|h|h
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · by_cases eq : 4*(K-r+w)= -2*H
      · have bg := negE (by clear * - eq mod16; omega)
        linarith only [bg,h,zlo,hc,hL,hX,hz]
      have more : 4*(K-r+w)≤ -2*H-4 := by clear * - h eq mod16;omega
      linarith only [neg,h,zlo,more,hc,hL,hX,hz]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [psiSpecE45,one_mul] at hY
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
    have bound : -6*H≤yT ∨ -6*H+4*(K-r+w)≤yT := by clear * - hY; omega
    clear hY
    rcases bound with hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,psiSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 256 ≤ H := by clear * - range; omega
    have hiH : H ≤ 256 := by clear * - range; omega
    have hf : 0 ≤ 12101*K+12616*r-8077*w+4530*e-29516*v+64730*i-32357*b := by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,psiSpecE45] at hmt ht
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
    have cutU : 0≤538740*s+405540*a+1170*H+271800*e+384000*v+2267580*i-1402680*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-726408*a+538740*y+22455*H+163080*e-1062576*v+2330280*i-1164852*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤-12159*a+29285*y+8216*H+27180*e-31884*v+279471*i-157839*b := by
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
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM4 : 0≤538740*s+405540*a-1920*H+271800*e+384000*v+2267580*i-1402680*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM4
        linarith only [cutUM4,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤538740*s+405540*a-2475*H+271800*e+384000*v+2267580*i-1402680*b := by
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
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+512)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-726408*a+538740*y-1989*H+163080*e-1062576*v+2330280*i-1164852*b := by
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
end UnitOfE45Psi256Two

-- Source unit E45Psi256Three.lean
section UnitOfE45Psi256Three
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validE45Psi256Three : Valid43 256 psiSpecE45 ⟨24267,25150,15894,12265,49400,2478,553,961,0,0,59033,129444,64714,40154,1197⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,psiSpecE45,zero_mul] at cost
    clear hsp

    have zlo : 256 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 24267*(K-r+w) ≤ 24267*K+25150*r-15894*w-49400*e-59033*v+129444*i-64714*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -25150*(K-r+w)-49400 ≤ 24267*K+25150*r-15894*w-49400*e-59033*v+129444*i-64714*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    have negE : (K-r+w)%2=0 → -25150*(K-r+w) ≤ 24267*K+25150*r-15894*w-49400*e-59033*v+129444*i-64714*b := by
      intro tm
      have hk : e+2*v-i ≤ K := by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h : v=1
        · have := hv3 h; omega
        by_cases h : i=1
        · have := src h; omega
        omega
      have hu : e-i ≤ K+w := by clear * - tm hp he vw src hi hv; omega
      linarith only [hk,hu,he.1,hi,bi,hv.1]
    rcases cost with h|h|h|h|h|h|h|h
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · by_cases eq : 4*(K-r+w)= -2*H
      · have bg := negE (by clear * - eq mod16; omega)
        linarith only [bg,h,zlo,hc,hL,hX,hz]
      have more : 4*(K-r+w)≤ -2*H-4 := by clear * - h eq mod16;omega
      linarith only [neg,h,zlo,more,hc,hL,hX,hz]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [psiSpecE45,one_mul] at hY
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
    have bound : -6*H≤yT ∨ -6*H+4*(K-r+w)≤yT := by clear * - hY; omega
    clear hY
    rcases bound with hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,psiSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 256 ≤ H := by clear * - range; omega
    have hiH : H ≤ 256 := by clear * - range; omega
    have hf : 0 ≤ 24267*K+25150*r-15894*w-9246*e-59033*v+129444*i-64714*b := by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,psiSpecE45] at hmt ht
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
    have cutU : 0≤1074936*s+815148*a+1230*H-554760*e+757764*v+4541832*i-2807904*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-1445796*a+1074936*y+39045*H-332856*e-2125188*v+4659984*i-2329704*b := by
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
    have cutY : 0≤-22563*a+57821*y+14888*H-55476*e-62994*v+558261*i-315483*b := by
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
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM4 : 0≤1074936*s+815148*a-756*H-554760*e+757764*v+4541832*i-2807904*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM4
        linarith only [cutUM4,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤1074936*s+815148*a-6099*H-554760*e+757764*v+4541832*i-2807904*b := by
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
      · have modH : (y+512)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-1445796*a+1074936*y-2091*H-332856*e-2125188*v+4659984*i-2329704*b := by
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
end UnitOfE45Psi256Three

-- Source unit E45Psi256Four.lean
section UnitOfE45Psi256Four
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validE45Psi256Four : Valid43 256 psiSpecE45 ⟨24267,25150,15894,12265,49400,2478,553,961,0,0,59033,129444,64714,40154,1197⟩ := by
  exact validE45Psi256Three

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfE45Psi256Four

-- Source unit E45Psi256Five.lean
section UnitOfE45Psi256Five
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validE45Psi256Five : Valid43 256 psiSpecE45 ⟨24362,25071,15599,12437,49400,2157,598,914,0,0,59033,129460,64714,0,1221⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,psiSpecE45,zero_mul] at cost
    clear hsp

    have zlo : 256 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 24362*(K-r+w) ≤ 24362*K+25071*r-15599*w-49400*e-59033*v+129460*i-64714*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -25071*(K-r+w)-49400 ≤ 24362*K+25071*r-15599*w-49400*e-59033*v+129460*i-64714*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    have negE : (K-r+w)%2=0 → -25071*(K-r+w) ≤ 24362*K+25071*r-15599*w-49400*e-59033*v+129460*i-64714*b := by
      intro tm
      have hk : e+2*v-i ≤ K := by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h : v=1
        · have := hv3 h; omega
        by_cases h : i=1
        · have := src h; omega
        omega
      have hu : e-i ≤ K+w := by clear * - tm hp he vw src hi hv; omega
      linarith only [hk,hu,he.1,hi,bi,hv.1]
    rcases cost with h|h|h|h|h|h|h|h
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · by_cases eq : 4*(K-r+w)= -2*H
      · have bg := negE (by clear * - eq mod16; omega)
        linarith only [bg,h,zlo,hc,hL,hX,hz]
      have more : 4*(K-r+w)≤ -2*H-4 := by clear * - h eq mod16;omega
      linarith only [neg,h,zlo,more,hc,hL,hX,hz]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [psiSpecE45,one_mul] at hY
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
    have bound : -6*H≤yT ∨ -6*H+4*(K-r+w)≤yT := by clear * - hY; omega
    clear hY
    have boost : 2*G+a≤w+r → 4*(K-r+w)=2*H → e+2*v-i≤r-w := by
      intro sum eq
      clear * - evenH hp he hi hv va sv b0 eq so hG hw re sum
      obtain ⟨l,hl⟩ := evenH
      by_cases vv : v=1
      · have := sv vv
        omega
      omega
    rcases bound with hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa
      · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
      · have extra := boost h pa.1
        linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,extra,lo,hiH]
      · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,psiSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 256 ≤ H := by clear * - range; omega
    have hiH : H ≤ 256 := by clear * - range; omega
    have hf : 0 ≤ 24362*K+25071*r-15599*w-49400*e-59033*v+129460*i-64714*b := by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,psiSpecE45] at hmt ht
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
    have cutU : 0≤1072728*s+820524*a+9732*H-2964000*e+748932*v+4549416*i-2810112*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-1438596*a+1072728*y+4266*H-1778400*e-2125188*v+4660560*i-2329704*b := by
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
    have cutY : 0≤-20508*a+56978*y+14150*H-296400*e-61854*v+557502*i-315198*b := by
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
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM2 : 0≤1072728*s+820524*a+3720*H-2964000*e+748932*v+4549416*i-2810112*b := by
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
        unfold s at cutUM2
        linarith only [cutUM2,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤1072728*s+820524*a+4278*H-2964000*e+748932*v+4549416*i-2810112*b := by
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
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM16 : 0≤1072728*s+820524*a+7020*H-2964000*e+748932*v+4549416*i-2810112*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM16
        linarith only [cutUM16,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfE45Psi256Five

-- Source unit E45Psi256Big.lean
section UnitOfE45Psi256Big
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validE45Psi256Big : Valid43 256 psiSpecE45 ⟨24362,25071,15599,12437,49400,2157,598,914,0,0,59033,129460,64714,0,1221⟩ := by
  exact validE45Psi256Five

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfE45Psi256Big

-- Source unit E45Psi512One.lean
section UnitOfE45Psi512One
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validE45Psi512One : Valid43 (-512) psiSpecE45 ⟨6081,6278,3995,3043,12350,632,132,253,0,0,14758,32365,16178,24700,294⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,psiSpecE45,zero_mul] at cost
    clear hsp

    have zlo : 512 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 6081*(K-r+w) ≤ 6081*K+6278*r-3995*w-12350*e-14758*v+32365*i-16178*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -6278*(K-r+w)-12350 ≤ 6081*K+6278*r-3995*w-12350*e-14758*v+32365*i-16178*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    have negE : (K-r+w)%2=0 → -6278*(K-r+w) ≤ 6081*K+6278*r-3995*w-12350*e-14758*v+32365*i-16178*b := by
      intro tm
      have hk : e+2*v-i ≤ K := by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h : v=1
        · have := hv3 h; omega
        by_cases h : i=1
        · have := src h; omega
        omega
      have hu : e-i ≤ K+w := by clear * - tm hp he vw src hi hv; omega
      linarith only [hk,hu,he.1,hi,bi,hv.1]
    rcases cost with h|h|h|h|h|h|h|h
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · by_cases eq : 4*(K-r+w)= -2*H
      · have bg := negE (by clear * - eq mod16; omega)
        linarith only [bg,h,zlo,hc,hL,hX,hz]
      have more : 4*(K-r+w)≤ -2*H-4 := by clear * - h eq mod16;omega
      linarith only [neg,h,zlo,more,hc,hL,hX,hz]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [psiSpecE45,one_mul] at hY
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
    have bound : -6*H≤yT ∨ -6*H+4*(K-r+w)≤yT := by clear * - hY; omega
    clear hY
    rcases bound with hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,psiSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 512 ≤ H := by clear * - range; omega
    have hiH : H ≤ 512 := by clear * - range; omega
    have hf : 0 ≤ 6081*K+6278*r-3995*w+12350*e-14758*v+32365*i-16178*b := by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,psiSpecE45] at hmt ht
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
    have cutU : 0≤269220*s+203100*a+630*H+741000*e+191400*v+1134240*i-701460*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-362736*a+269220*y+51*H+444600*e-531288*v+1165140*i-582408*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤-5727*a+14465*y+3902*H+74100*e-15576*v+139461*i-78825*b := by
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
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM4 : 0≤269220*s+203100*a-420*H+741000*e+191400*v+1134240*i-701460*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM4
        linarith only [cutUM4,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤269220*s+203100*a-1275*H+741000*e+191400*v+1134240*i-701460*b := by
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
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u]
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
end UnitOfE45Psi512One

-- Source unit E45Psi512Two.lean
section UnitOfE45Psi512Two
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validE45Psi512Two : Valid43 (-512) psiSpecE45 ⟨6081,6278,3995,3043,12350,632,132,253,0,0,14758,32365,16178,24700,294⟩ := by
  exact validE45Psi512One

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfE45Psi512Two

-- Source unit E45Psi512Big.lean
section UnitOfE45Psi512Big
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validE45Psi512Big : Valid43 0 psiSpecE45 ⟨24316,25101,15829,12197,49400,2264,510,968,0,0,59033,129444,64714,0,1211⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,psiSpecE45,zero_mul] at cost
    clear hsp

    have zlo : 512 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 24316*(K-r+w) ≤ 24316*K+25101*r-15829*w-49400*e-59033*v+129444*i-64714*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -25101*(K-r+w)-49400 ≤ 24316*K+25101*r-15829*w-49400*e-59033*v+129444*i-64714*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    have negE : (K-r+w)%2=0 → -25101*(K-r+w) ≤ 24316*K+25101*r-15829*w-49400*e-59033*v+129444*i-64714*b := by
      intro tm
      have hk : e+2*v-i ≤ K := by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h : v=1
        · have := hv3 h; omega
        by_cases h : i=1
        · have := src h; omega
        omega
      have hu : e-i ≤ K+w := by clear * - tm hp he vw src hi hv; omega
      linarith only [hk,hu,he.1,hi,bi,hv.1]
    rcases cost with h|h|h|h|h|h|h|h
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · by_cases eq : 4*(K-r+w)= -2*H
      · have bg := negE (by clear * - eq mod16; omega)
        linarith only [bg,h,zlo,hc,hL,hX,hz]
      have more : 4*(K-r+w)≤ -2*H-4 := by clear * - h eq mod16;omega
      linarith only [neg,h,zlo,more,hc,hL,hX,hz]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [psiSpecE45,one_mul] at hY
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
    have bound : -6*H≤yT ∨ -6*H+4*(K-r+w)≤yT := by clear * - hY; omega
    clear hY
    have boost : 2*G+a≤w+r → 4*(K-r+w)=2*H → e+2*v-i≤r-w := by
      intro sum eq
      clear * - evenH hp he hi hv va sv b0 eq so hG hw re sum
      obtain ⟨l,hl⟩ := evenH
      by_cases vv : v=1
      · have := sv vv
        omega
      omega
    rcases bound with hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo]
    · rcases parity with pa|pa|pa
      · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo]
      · have extra := boost h pa.1
        linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,extra,lo]
      · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,psiSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 512 ≤ H := by clear * - range; omega
    have hf : 0 ≤ 24316*K+25101*r-15829*w-49400*e-59033*v+129444*i-64714*b := by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,psiSpecE45] at hmt ht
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
    have cutU : 0≤1074744*s+815532*a+5316*H-2964000*e+756996*v+4542408*i-2808096*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-1445220*a+1074744*y+2232*H-1778400*e-2125188*v+4659984*i-2329704*b := by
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
    have cutY : 0≤-22026*a+57544*y+14398*H-296400*e-62406*v+557820*i-315336*b := by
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
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM2 : 0≤1074744*s+815532*a+1860*H-2964000*e+756996*v+4542408*i-2808096*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo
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
        unfold s at cutUM2
        linarith only [cutUM2,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt2 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      rcases hmt3 h.1 with u|u|u
      · linarith only [cutU,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u.1]
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM16 : 0≤1074744*s+815532*a+3900*H-2964000*e+756996*v+4542408*i-2808096*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM16
        linarith only [cutUM16,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h.1,h.2,vm,u]
    · have vm := hmt (by linarith only [h.1,hH])
      by_cases lg : G≤5*H
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]
      · linarith only [cutY,hwr,hL,hX,hc,hH,hz,so,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfE45Psi512Big

-- Source unit E45Psi1024One.lean
section UnitOfE45Psi1024One
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validE45Psi1024One : Valid43 1024 psiSpecE45 ⟨6068,6283,4002,3024,12350,615,121,251,0,0,14758,32357,16178,14630,298⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,psiSpecE45,zero_mul] at cost
    clear hsp

    have zlo : 1024 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 6068*(K-r+w) ≤ 6068*K+6283*r-4002*w-12350*e-14758*v+32357*i-16178*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -6283*(K-r+w)-12350 ≤ 6068*K+6283*r-4002*w-12350*e-14758*v+32357*i-16178*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    have negE : (K-r+w)%2=0 → -6283*(K-r+w) ≤ 6068*K+6283*r-4002*w-12350*e-14758*v+32357*i-16178*b := by
      intro tm
      have hk : e+2*v-i ≤ K := by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h : v=1
        · have := hv3 h; omega
        by_cases h : i=1
        · have := src h; omega
        omega
      have hu : e-i ≤ K+w := by clear * - tm hp he vw src hi hv; omega
      linarith only [hk,hu,he.1,hi,bi,hv.1]
    rcases cost with h|h|h|h|h|h|h|h
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · by_cases eq : 4*(K-r+w)= -2*H
      · have bg := negE (by clear * - eq mod16; omega)
        linarith only [bg,h,zlo,hc,hL,hX,hz]
      have more : 4*(K-r+w)≤ -2*H-4 := by clear * - h eq mod16;omega
      linarith only [neg,h,zlo,more,hc,hL,hX,hz]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [psiSpecE45,one_mul] at hY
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
    have bound : -6*H≤yT ∨ -6*H+4*(K-r+w)≤yT := by clear * - hY; omega
    clear hY
    rcases bound with hY|hY <;> rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,psiSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 1024 ≤ H := by clear * - range; omega
    have hiH : H ≤ 1024 := by clear * - range; omega
    have hf : 0 ≤ 6068*K+6283*r-4002*w+2280*e-14758*v+32357*i-16178*b := by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,psiSpecE45] at hmt ht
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
    have cutU : 0≤269052*s+202956*a+60*H+136800*e+190728*v+1134264*i-701628*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-362520*a+269052*y+9528*H+82080*e-531288*v+1164852*i-582408*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤-5808*a+14502*y+3666*H+13680*e-15732*v+139530*i-78864*b := by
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
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM4 : 0≤269052*s+202956*a-372*H+136800*e+190728*v+1134264*i-701628*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤a := by omega
          rcases av with av|av|av|av|av|av|av|av <;> by_cases ee : e=1 <;> omega
        unfold s at cutUM4
        linarith only [cutUM4,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤269052*s+202956*a-318*H+136800*e+190728*v+1134264*i-701628*b := by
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
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u]
      · have modH : (y+2048)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-362520*a+269052*y-312*H+82080*e-531288*v+1164852*i-582408*b := by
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
end UnitOfE45Psi1024One

-- Source unit E45Aux32Mid.lean
section UnitOfE45Aux32Mid
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validE45Aux32Mid : Valid43 32 auxSpecE45 ⟨6183,6183,1459,5903,12350,3299,489,0,0,1584,14758,32373,16178,23619,264⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Point39.Zero,auxSpecE45,zero_mul] at cost
    clear hsp

    have zlo : 32 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : v-i ≤ K+w := by
      clear * - hi hK hn hv hv3 vk
      by_cases vv : v=1
      · have := hv3 vv
        by_cases neg : w<0
        · have := (hv3 vv).2.2.2 neg
          omega
        omega
      omega
    have pos : 6183*(K-r+w) ≤ 6183*K+6183*r-1459*w-12350*e-14758*v+32373*i-16178*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -6183*(K-r+w)-12350 ≤ 6183*K+6183*r-1459*w-12350*e-14758*v+32373*i-16178*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    have negE : (K-r+w)%2=0 → -6183*(K-r+w) ≤ 6183*K+6183*r-1459*w-12350*e-14758*v+32373*i-16178*b := by
      intro tm
      have hk : e+2*v-i ≤ K := by
        clear * - vk tm hi hv hp he so b0 hn hv3 src
        by_cases h : v=1
        · have := hv3 h; omega
        by_cases h : i=1
        · have := src h; omega
        omega
      have hu : e+v-i ≤ K+w := by
        clear * - tm hp he vw src hi hv hv3
        by_cases vv : v=1
        · have := (hv3 vv).1
          omega
        omega
      linarith only [hk,hu,he.1,hi,bi,hv.1]
    rcases cost with h|h|h|h|h|h|h|h
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · linarith only [pos,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · have bg := negE (by clear * - h mod16; omega)
      linarith only [bg,h,zlo,hc,hL,hX,hz]
    · by_cases eq : 4*(K-r+w)= -2*H
      · have bg := negE (by clear * - eq mod16; omega)
        linarith only [bg,h,zlo,hc,hL,hX,hz]
      have more : 4*(K-r+w)≤ -2*H-4 := by clear * - h eq mod16;omega
      linarith only [neg,h,zlo,more,hc,hL,hX,hz]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [auxSpecE45,zero_mul,add_zero] at hY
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
    have lo : 32 ≤ H := by clear * - range; omega
    have hiH : H ≤ 32 := by clear * - range; omega
    rcases hcase with h|h
    · linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH]
    · rcases parity with pa|pa|pa <;> linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,auxSpecE45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 32 ≤ H := by clear * - range; omega
    have hiH : H ≤ 32 := by clear * - range; omega
    have hf : 0 ≤ 6183*K+6183*r-1459*w+11269*e-14758*v+32373*i-16178*b := by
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
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,auxSpecE45] at hmt ht
    have rlo : 32≤H := by clear * - range; omega
    have rhi : H≤32 := by clear * - range; omega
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
    have cutU : 0≤240096*s+261768*a+17673*H+676140*e+74904*v+1222092*i-730584*b := by
      clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
      clear_value s
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold s at cutU
    have cutW : 0≤-275112*a+240096*y+32361*H+405684*e-531288*v+1165428*i-582408*b := by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
      clear_value y
      by_cases vv : v=1
      · have := va vv
        omega
      by_cases ii : i=1
      · by_cases bb : b=1 <;> omega
      by_cases ee : e=1 <;> omega
    unfold y at cutW
    have cutY : 0≤9795*a+9101*y+79402*H+67614*e-14352*v+138591*i-78519*b := by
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
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cutUM5 : 0≤240096*s+261768*a-28179*H+676140*e+74904*v+1222092*i-730584*b := by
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
      · have modH : (y+64)%3=0 := by clear * - yi h range; omega
        have cutWM1 : 0≤-275112*a+240096*y-5682*H+405684*e-531288*v+1165428*i-582408*b := by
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
      · linarith only [cutW,hwr,hL,hX,hc,hH,hz,so,h,u]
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
end UnitOfE45Aux32Mid
