import ProximityPrize.SubmissionBinaryLower.GroupOfP45256Two
import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.GroupOfG45128Mid
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaTerminalLogArithmetic6430

-- Source unit P45256Three.lean
section UnitOfP45256Three
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validP45256Three : ValidP45 256 pSpec45 ⟨56547,67014,21341,49266,123500,21662,3299,0,0,0,147582,323630,161785,169142,1204⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo : 256 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 56547*(K-r+w) ≤ 56547*K+67014*r-21341*w-123500*e-147582*v+323630*i-161785*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -67014*(K-r+w)-123500 ≤ 56547*K+67014*r-21341*w-123500*e-147582*v+323630*i-161785*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · rcases h with ⟨eq|le,hy⟩
      · by_cases ee : e=1
        · have vi : v=0 ∧ i=0 := by
            clear * - hi hv hv3 src ee
            by_cases v1 : v=1
            · have := hv3 v1; omega
            by_cases i1 : i=1
            · have := src i1; omega
            omega
          have strong : 1≤K ∧ 1≤K+w := by
            clear * - ee vi so hK hn eq hp mod16 b0
            by_cases wd : w<0
            · have := hn wd; omega
            omega
          linarith only [eq,hy,hc,hL,zlo,vi,strong,ee,bi]
        have ez : e=0 := by clear * - ee he; omega
        linarith only [eq,hy,hc,hL,zlo,vk,vw,ez,hi,bi,hv.1]
      · linarith only [neg,le,hy,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.FarP45 at hY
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
    rcases hY with hY|hY
    · have hq := hfar (by clear * - hH hY; omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        first | linarith only [xf,h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,pSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 256 ≤ H := by clear * - range; omega
    have hiH : H ≤ 256 := by clear * - range; omega
    have hf : 0 ≤ 56547*K+67014*r-21341*w+45642*e-147582*v+323630*i-161785*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        first | linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
      have even : e=0 := by omega
      first | linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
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
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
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
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2417388*s+2578884*a+1479408*H+2738520*e+814632*v+12165636*i-7289712*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2417388*s+2578884*a+1426659*H+2738520*e+814632*v+12165636*i-7289712*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2417388*s+2578884*a+1480830*H+2738520*e+814632*v+12165636*i-7289712*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2417388*s+2578884*a-16719*H+2738520*e+814632*v+12165636*i-7289712*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2417388*s+2578884*a+615372*H+2738520*e+814632*v+12165636*i-7289712*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2417388*s+2578884*a-15297*H+2738520*e+814632*v+12165636*i-7289712*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have ie0 : (e=0 ∧ i=0 ∧ v=0 ∧ b=0) ∨ (e=1 ∧ i=0 ∧ v=0 ∧ b=0) ∨
              (e=1 ∧ i=0 ∧ v=1 ∧ b=0 ∧ a=1) ∨ (e=1 ∧ i=1 ∧ v=0 ∧ b=0) ∨ (e=1 ∧ i=1 ∧ v=0 ∧ b=1) := by
            by_cases vv : v=1
            · have := va vv; omega
            omega
          rcases ie0 with hq|hq|hq|hq|hq
          all_goals
            first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> first | omega | (by_cases ss : 2≤s <;> omega))
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modH : (y+512)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-2803968*a+2417388*y-13326*H+1643112*e-5312952*v+11650680*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+512)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-2803968*a+2417388*y+506865*H+1643112*e-5312952*v+11650680*i-5824260*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,h7]
        · have modH : (y+512)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-2803968*a+2417388*y+755724*H+1643112*e-5312952*v+11650680*i-5824260*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,u,h7]
    · have vm := hmt (by omega)
      rcases hmt2 h.1 with u|u|u
      · have cut : 0≤2417388*s+2578884*a+3127275*H+2738520*e+814632*v+12165636*i-7289712*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤2417388*s+2578884*a+2964726*H+2738520*e+814632*v+12165636*i-7289712*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+1024)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-2803968*a+2417388*y+1685517*H+1643112*e-5312952*v+11650680*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      rcases hmt3 h.1 with u|u|u
      · have cut : 0≤2417388*s+2578884*a+3166149*H+2738520*e+814632*v+12165636*i-7289712*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤2417388*s+2578884*a+3003600*H+2738520*e+814632*v+12165636*i-7289712*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+1536)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-2803968*a+2417388*y+2192319*H+1643112*e-5312952*v+11650680*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      by_cases lg : G≤5*H
      · have cut : 0≤169641*s+41595*a+120163*y+568430*H+273852*e-206928*v+1432857*i-801069*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]
      · have cut : 0≤169641*s+41595*a+120163*y+596350*H+273852*e-206928*v+1432857*i-801069*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfP45256Three

-- Source unit P45256Four.lean
section UnitOfP45256Four
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validP45256Four : ValidP45 256 pSpec45 ⟨56282,67251,21364,49177,123500,21216,3459,0,0,0,147582,323602,161785,85215,1179⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo : 256 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 56282*(K-r+w) ≤ 56282*K+67251*r-21364*w-123500*e-147582*v+323602*i-161785*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -67251*(K-r+w)-123500 ≤ 56282*K+67251*r-21364*w-123500*e-147582*v+323602*i-161785*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · rcases h with ⟨eq|le,hy⟩
      · by_cases ee : e=1
        · have vi : v=0 ∧ i=0 := by
            clear * - hi hv hv3 src ee
            by_cases v1 : v=1
            · have := hv3 v1; omega
            by_cases i1 : i=1
            · have := src i1; omega
            omega
          have strong : 1≤K ∧ 1≤K+w := by
            clear * - ee vi so hK hn eq hp mod16 b0
            by_cases wd : w<0
            · have := hn wd; omega
            omega
          linarith only [eq,hy,hc,hL,zlo,vi,strong,ee,bi]
        have ez : e=0 := by clear * - ee he; omega
        linarith only [eq,hy,hc,hL,zlo,vk,vw,ez,hi,bi,hv.1]
      · linarith only [neg,le,hy,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.FarP45 at hY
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
    rcases hY with hY|hY
    · have hq := hfar (by clear * - hH hY; omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        first | linarith only [xf,h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,pSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 256 ≤ H := by clear * - range; omega
    have hiH : H ≤ 256 := by clear * - range; omega
    have hf : 0 ≤ 56282*K+67251*r-21364*w-38285*e-147582*v+323602*i-161785*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        first | linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
      have even : e=0 := by omega
      first | linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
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
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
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
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2414148*s+2583684*a+1509348*H-2297100*e+801672*v+12173676*i-7292952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2414148*s+2583684*a+1434144*H-2297100*e+801672*v+12173676*i-7292952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2414148*s+2583684*a+1491060*H-2297100*e+801672*v+12173676*i-7292952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2414148*s+2583684*a+1056*H-2297100*e+801672*v+12173676*i-7292952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2414148*s+2583684*a+623892*H-2297100*e+801672*v+12173676*i-7292952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2414148*s+2583684*a-17232*H-2297100*e+801672*v+12173676*i-7292952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have ie0 : (e=0 ∧ i=0 ∧ v=0 ∧ b=0) ∨ (e=1 ∧ i=0 ∧ v=0 ∧ b=0) ∨
              (e=1 ∧ i=0 ∧ v=1 ∧ b=0 ∧ a=1) ∨ (e=1 ∧ i=1 ∧ v=0 ∧ b=0) ∨ (e=1 ∧ i=1 ∧ v=0 ∧ b=1) := by
            by_cases vv : v=1
            · have := va vv; omega
            omega
          rcases ie0 with hq|hq|hq|hq|hq
          all_goals
            first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> first | omega | (by_cases ss : 2≤s <;> omega))
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modH : (y+512)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-2795256*a+2414148*y-2688*H-1378260*e-5312952*v+11649672*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+512)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-2795256*a+2414148*y+506658*H-1378260*e-5312952*v+11649672*i-5824260*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,h7]
        · have modH : (y+512)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-2795256*a+2414148*y+758532*H-1378260*e-5312952*v+11649672*i-5824260*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,u,h7]
    · have vm := hmt (by omega)
      rcases hmt2 h.1 with u|u|u
      · have cut : 0≤2414148*s+2583684*a+3081840*H-2297100*e+801672*v+12173676*i-7292952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤2414148*s+2583684*a+2926536*H-2297100*e+801672*v+12173676*i-7292952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+1024)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-2795256*a+2414148*y+1655106*H-1378260*e-5312952*v+11649672*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      rcases hmt3 h.1 with u|u|u
      · have cut : 0≤2414148*s+2583684*a+3121524*H-2297100*e+801672*v+12173676*i-7292952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤2414148*s+2583684*a+2966220*H-2297100*e+801672*v+12173676*i-7292952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+1536)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-2795256*a+2414148*y+2161746*H-1378260*e-5312952*v+11649672*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      by_cases lg : G≤5*H
      · have cut : 0≤168846*s+40662*a+120948*y+558618*H-229710*e-210108*v+1435074*i-801864*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]
      · have cut : 0≤168846*s+40662*a+120948*y+586776*H-229710*e-210108*v+1435074*i-801864*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfP45256Four

-- Source unit P45256Five.lean
section UnitOfP45256Five
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validP45256Five : ValidP45 256 pSpec45 ⟨56282,67251,21364,49177,123500,21216,3459,0,0,0,147582,323602,161785,85215,1179⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo : 256 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 56282*(K-r+w) ≤ 56282*K+67251*r-21364*w-123500*e-147582*v+323602*i-161785*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -67251*(K-r+w)-123500 ≤ 56282*K+67251*r-21364*w-123500*e-147582*v+323602*i-161785*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · rcases h with ⟨eq|le,hy⟩
      · by_cases ee : e=1
        · have vi : v=0 ∧ i=0 := by
            clear * - hi hv hv3 src ee
            by_cases v1 : v=1
            · have := hv3 v1; omega
            by_cases i1 : i=1
            · have := src i1; omega
            omega
          have strong : 1≤K ∧ 1≤K+w := by
            clear * - ee vi so hK hn eq hp mod16 b0
            by_cases wd : w<0
            · have := hn wd; omega
            omega
          linarith only [eq,hy,hc,hL,zlo,vi,strong,ee,bi]
        have ez : e=0 := by clear * - ee he; omega
        linarith only [eq,hy,hc,hL,zlo,vk,vw,ez,hi,bi,hv.1]
      · linarith only [neg,le,hy,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.FarP45 at hY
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
    rcases hY with hY|hY
    · have hq := hfar (by clear * - hH hY; omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        first | linarith only [xf,h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,pSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 256 ≤ H := by clear * - range; omega
    have hiH : H ≤ 256 := by clear * - range; omega
    have hf : 0 ≤ 56282*K+67251*r-21364*w-38285*e-147582*v+323602*i-161785*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        first | linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
      have even : e=0 := by omega
      first | linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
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
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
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
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2414148*s+2583684*a+1509348*H-2297100*e+801672*v+12173676*i-7292952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2414148*s+2583684*a+1434144*H-2297100*e+801672*v+12173676*i-7292952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2414148*s+2583684*a+1491060*H-2297100*e+801672*v+12173676*i-7292952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2414148*s+2583684*a+1056*H-2297100*e+801672*v+12173676*i-7292952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2414148*s+2583684*a+623892*H-2297100*e+801672*v+12173676*i-7292952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤2414148*s+2583684*a-17232*H-2297100*e+801672*v+12173676*i-7292952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have ie0 : (e=0 ∧ i=0 ∧ v=0 ∧ b=0) ∨ (e=1 ∧ i=0 ∧ v=0 ∧ b=0) ∨
              (e=1 ∧ i=0 ∧ v=1 ∧ b=0 ∧ a=1) ∨ (e=1 ∧ i=1 ∧ v=0 ∧ b=0) ∨ (e=1 ∧ i=1 ∧ v=0 ∧ b=1) := by
            by_cases vv : v=1
            · have := va vv; omega
            omega
          rcases ie0 with hq|hq|hq|hq|hq
          all_goals
            first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> first | omega | (by_cases ss : 2≤s <;> omega))
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modH : (y+512)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-2795256*a+2414148*y-2688*H-1378260*e-5312952*v+11649672*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+512)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-2795256*a+2414148*y+506658*H-1378260*e-5312952*v+11649672*i-5824260*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,h7]
        · have modH : (y+512)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-2795256*a+2414148*y+758532*H-1378260*e-5312952*v+11649672*i-5824260*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,u,h7]
    · have vm := hmt (by omega)
      rcases hmt2 h.1 with u|u|u
      · have cut : 0≤2414148*s+2583684*a+3081840*H-2297100*e+801672*v+12173676*i-7292952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤2414148*s+2583684*a+2926536*H-2297100*e+801672*v+12173676*i-7292952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+1024)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-2795256*a+2414148*y+1655106*H-1378260*e-5312952*v+11649672*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      rcases hmt3 h.1 with u|u|u
      · have cut : 0≤2414148*s+2583684*a+3121524*H-2297100*e+801672*v+12173676*i-7292952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤2414148*s+2583684*a+2966220*H-2297100*e+801672*v+12173676*i-7292952*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+1536)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-2795256*a+2414148*y+2161746*H-1378260*e-5312952*v+11649672*i-5824260*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      by_cases lg : G≤5*H
      · have cut : 0≤168846*s+40662*a+120948*y+558618*H-229710*e-210108*v+1435074*i-801864*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]
      · have cut : 0≤168846*s+40662*a+120948*y+586776*H-229710*e-210108*v+1435074*i-801864*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfP45256Five

-- Source unit P45256Big.lean
section UnitOfP45256Big
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validP45256Big : ValidP45 256 pSpec45 ⟨22485,26932,8467,19643,49400,8475,1382,0,0,0,59033,129444,64714,0,471⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo : 256 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 22485*(K-r+w) ≤ 22485*K+26932*r-8467*w-49400*e-59033*v+129444*i-64714*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -26932*(K-r+w)-49400 ≤ 22485*K+26932*r-8467*w-49400*e-59033*v+129444*i-64714*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · rcases h with ⟨eq|le,hy⟩
      · by_cases ee : e=1
        · have vi : v=0 ∧ i=0 := by
            clear * - hi hv hv3 src ee
            by_cases v1 : v=1
            · have := hv3 v1; omega
            by_cases i1 : i=1
            · have := src i1; omega
            omega
          have strong : 1≤K ∧ 1≤K+w := by
            clear * - ee vi so hK hn eq hp mod16 b0
            by_cases wd : w<0
            · have := hn wd; omega
            omega
          linarith only [eq,hy,hc,hL,zlo,vi,strong,ee,bi]
        have ez : e=0 := by clear * - ee he; omega
        linarith only [eq,hy,hc,hL,zlo,vk,vw,ez,hi,bi,hv.1]
      · linarith only [neg,le,hy,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.FarP45 at hY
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
    rcases hY with hY|hY
    · have hq := hfar (by clear * - hH hY; omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        first | linarith only [xf,h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,pSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 256 ≤ H := by clear * - range; omega
    have hiH : H ≤ 256 := by clear * - range; omega
    have hf : 0 ≤ 22485*K+26932*r-8467*w-49400*e-59033*v+129444*i-64714*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        first | linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
      have even : e=0 := by omega
      first | linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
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
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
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
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤964428*s+1036164*a+611148*H-2964000*e+315732*v+4873356*i-2918412*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤964428*s+1036164*a+581109*H-2964000*e+315732*v+4873356*i-2918412*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤964428*s+1036164*a+603870*H-2964000*e+315732*v+4873356*i-2918412*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤964428*s+1036164*a+8631*H-2964000*e+315732*v+4873356*i-2918412*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤964428*s+1036164*a+257472*H-2964000*e+315732*v+4873356*i-2918412*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤964428*s+1036164*a+1353*H-2964000*e+315732*v+4873356*i-2918412*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          have ie0 : (e=0 ∧ i=0 ∧ v=0 ∧ b=0) ∨ (e=1 ∧ i=0 ∧ v=0 ∧ b=0) ∨
              (e=1 ∧ i=0 ∧ v=1 ∧ b=0 ∧ a=1) ∨ (e=1 ∧ i=1 ∧ v=0 ∧ b=0) ∨ (e=1 ∧ i=1 ∧ v=0 ∧ b=1) := by
            by_cases vv : v=1
            · have := va vv; omega
            omega
          rcases ie0 with hq|hq|hq|hq|hq
          all_goals
            first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> first | omega | (by_cases ss : 2≤s <;> omega))
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modH : (y+512)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1114272*a+964428*y+3882*H-1778400*e-2125188*v+4659984*i-2329704*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+512)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-1114272*a+964428*y+207363*H-1778400*e-2125188*v+4659984*i-2329704*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,h7]
        · have modH : (y+512)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-1114272*a+964428*y+307992*H-1778400*e-2125188*v+4659984*i-2329704*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,u,h7]
    · have vm := hmt (by omega)
      rcases hmt2 h.1 with u|u|u
      · have cut : 0≤964428*s+1036164*a+1247565*H-2964000*e+315732*v+4873356*i-2918412*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤964428*s+1036164*a+1185546*H-2964000*e+315732*v+4873356*i-2918412*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+1024)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1114272*a+964428*y+671055*H-1778400*e-2125188*v+4659984*i-2329704*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      rcases hmt3 h.1 with u|u|u
      · have cut : 0≤964428*s+1036164*a+1271679*H-2964000*e+315732*v+4873356*i-2918412*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤964428*s+1036164*a+1209660*H-2964000*e+315732*v+4873356*i-2918412*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+1536)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1114272*a+964428*y+878409*H-1778400*e-2125188*v+4659984*i-2329704*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      by_cases lg : G≤5*H
      · have cut : 0≤67455*s+16653*a+48313*y+226448*H-296400*e-84378*v+574299*i-320829*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]
      · have cut : 0≤67455*s+16653*a+48313*y+238522*H-296400*e-84378*v+574299*i-320829*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfP45256Big

-- Source unit P45512One.lean
section UnitOfP45512One
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validP45512One : ValidP45 (-512) pSpec45 ⟨22606,26827,8483,19731,49400,8527,1385,0,0,0,59033,129460,64714,98800,474⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo : 512 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 22606*(K-r+w) ≤ 22606*K+26827*r-8483*w-49400*e-59033*v+129460*i-64714*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -26827*(K-r+w)-49400 ≤ 22606*K+26827*r-8483*w-49400*e-59033*v+129460*i-64714*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · rcases h with ⟨eq|le,hy⟩
      · by_cases ee : e=1
        · have vi : v=0 ∧ i=0 := by
            clear * - hi hv hv3 src ee
            by_cases v1 : v=1
            · have := hv3 v1; omega
            by_cases i1 : i=1
            · have := src i1; omega
            omega
          have strong : 1≤K ∧ 1≤K+w := by
            clear * - ee vi so hK hn eq hp mod16 b0
            by_cases wd : w<0
            · have := hn wd; omega
            omega
          linarith only [eq,hy,hc,hL,zlo,vi,strong,ee,bi]
        have ez : e=0 := by clear * - ee he; omega
        linarith only [eq,hy,hc,hL,zlo,vk,vw,ez,hi,bi,hv.1]
      · linarith only [neg,le,hy,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.FarP45 at hY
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
    rcases hY with hY|hY
    · have hq := hfar (by clear * - hH hY; omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        first | linarith only [xf,h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,pSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 512 ≤ H := by clear * - range; omega
    have hiH : H ≤ 512 := by clear * - range; omega
    have hf : 0 ≤ 22606*K+26827*r-8483*w+49400*e-59033*v+129460*i-64714*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        first | linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
      have even : e=0 := by omega
      first | linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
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
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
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
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤966264*s+1033452*a+598644*H+2964000*e+323076*v+4868808*i-2916576*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤966264*s+1033452*a+570582*H+2964000*e+323076*v+4868808*i-2916576*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤966264*s+1033452*a+594960*H+2964000*e+323076*v+4868808*i-2916576*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤966264*s+1033452*a-1902*H+2964000*e+323076*v+4868808*i-2916576*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤966264*s+1033452*a+249996*H+2964000*e+323076*v+4868808*i-2916576*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤966264*s+1033452*a-5586*H+2964000*e+323076*v+4868808*i-2916576*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modH : (y+1024)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1119204*a+966264*y-240*H+1778400*e-2125188*v+4660560*i-2329704*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+1024)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-1119204*a+966264*y+204546*H+1778400*e-2125188*v+4660560*i-2329704*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,h7]
        · have modH : (y+1024)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-1119204*a+966264*y+305616*H+1778400*e-2125188*v+4660560*i-2329704*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,u,h7]
    · have vm := hmt (by omega)
      rcases hmt2 h.1 with u|u|u
      · have cut : 0≤966264*s+1033452*a+1239210*H+2964000*e+323076*v+4868808*i-2916576*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤966264*s+1033452*a+1178268*H+2964000*e+323076*v+4868808*i-2916576*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+2048)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1119204*a+966264*y+667302*H+1778400*e-2125188*v+4660560*i-2329704*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      rcases hmt3 h.1 with u|u|u
      · have cut : 0≤966264*s+1033452*a+1258002*H+2964000*e+323076*v+4868808*i-2916576*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤966264*s+1033452*a+1197060*H+2964000*e+323076*v+4868808*i-2916576*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+3072)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1119204*a+966264*y+871830*H+1778400*e-2125188*v+4660560*i-2329704*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      by_cases lg : G≤5*H
      · have cut : 0≤67818*s+16920*a+48014*y+225202*H+296400*e-82926*v+573306*i-320466*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]
      · have cut : 0≤67818*s+16920*a+48014*y+236684*H+296400*e-82926*v+573306*i-320466*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfP45512One

-- Source unit P45512Two.lean
section UnitOfP45512Two
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validP45512Two : ValidP45 (-512) pSpec45 ⟨22606,26827,8483,19731,49400,8527,1385,0,0,0,59033,129460,64714,98800,474⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo : 512 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 22606*(K-r+w) ≤ 22606*K+26827*r-8483*w-49400*e-59033*v+129460*i-64714*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -26827*(K-r+w)-49400 ≤ 22606*K+26827*r-8483*w-49400*e-59033*v+129460*i-64714*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · rcases h with ⟨eq|le,hy⟩
      · by_cases ee : e=1
        · have vi : v=0 ∧ i=0 := by
            clear * - hi hv hv3 src ee
            by_cases v1 : v=1
            · have := hv3 v1; omega
            by_cases i1 : i=1
            · have := src i1; omega
            omega
          have strong : 1≤K ∧ 1≤K+w := by
            clear * - ee vi so hK hn eq hp mod16 b0
            by_cases wd : w<0
            · have := hn wd; omega
            omega
          linarith only [eq,hy,hc,hL,zlo,vi,strong,ee,bi]
        have ez : e=0 := by clear * - ee he; omega
        linarith only [eq,hy,hc,hL,zlo,vk,vw,ez,hi,bi,hv.1]
      · linarith only [neg,le,hy,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.FarP45 at hY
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
    rcases hY with hY|hY
    · have hq := hfar (by clear * - hH hY; omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        first | linarith only [xf,h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,pSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 512 ≤ H := by clear * - range; omega
    have hiH : H ≤ 512 := by clear * - range; omega
    have hf : 0 ≤ 22606*K+26827*r-8483*w+49400*e-59033*v+129460*i-64714*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        first | linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
      have even : e=0 := by omega
      first | linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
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
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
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
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤966264*s+1033452*a+598644*H+2964000*e+323076*v+4868808*i-2916576*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤966264*s+1033452*a+570582*H+2964000*e+323076*v+4868808*i-2916576*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤966264*s+1033452*a+594960*H+2964000*e+323076*v+4868808*i-2916576*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤966264*s+1033452*a-1902*H+2964000*e+323076*v+4868808*i-2916576*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤966264*s+1033452*a+249996*H+2964000*e+323076*v+4868808*i-2916576*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤966264*s+1033452*a-5586*H+2964000*e+323076*v+4868808*i-2916576*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modH : (y+1024)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1119204*a+966264*y-240*H+1778400*e-2125188*v+4660560*i-2329704*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+1024)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-1119204*a+966264*y+204546*H+1778400*e-2125188*v+4660560*i-2329704*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,h7]
        · have modH : (y+1024)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-1119204*a+966264*y+305616*H+1778400*e-2125188*v+4660560*i-2329704*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,u,h7]
    · have vm := hmt (by omega)
      rcases hmt2 h.1 with u|u|u
      · have cut : 0≤966264*s+1033452*a+1239210*H+2964000*e+323076*v+4868808*i-2916576*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤966264*s+1033452*a+1178268*H+2964000*e+323076*v+4868808*i-2916576*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+2048)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1119204*a+966264*y+667302*H+1778400*e-2125188*v+4660560*i-2329704*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      rcases hmt3 h.1 with u|u|u
      · have cut : 0≤966264*s+1033452*a+1258002*H+2964000*e+323076*v+4868808*i-2916576*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤966264*s+1033452*a+1197060*H+2964000*e+323076*v+4868808*i-2916576*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+3072)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1119204*a+966264*y+871830*H+1778400*e-2125188*v+4660560*i-2329704*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      by_cases lg : G≤5*H
      · have cut : 0≤67818*s+16920*a+48014*y+225202*H+296400*e-82926*v+573306*i-320466*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]
      · have cut : 0≤67818*s+16920*a+48014*y+236684*H+296400*e-82926*v+573306*i-320466*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfP45512Two

-- Source unit P45512Big.lean
section UnitOfP45512Big
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validP45512Big : ValidP45 0 pSpec45 ⟨33861,40272,12616,29516,74100,12936,1994,0,0,0,88549,194174,97071,0,719⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo : 512 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 33861*(K-r+w) ≤ 33861*K+40272*r-12616*w-74100*e-88549*v+194174*i-97071*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -40272*(K-r+w)-74100 ≤ 33861*K+40272*r-12616*w-74100*e-88549*v+194174*i-97071*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · rcases h with ⟨eq|le,hy⟩
      · by_cases ee : e=1
        · have vi : v=0 ∧ i=0 := by
            clear * - hi hv hv3 src ee
            by_cases v1 : v=1
            · have := hv3 v1; omega
            by_cases i1 : i=1
            · have := src i1; omega
            omega
          have strong : 1≤K ∧ 1≤K+w := by
            clear * - ee vi so hK hn eq hp mod16 b0
            by_cases wd : w<0
            · have := hn wd; omega
            omega
          linarith only [eq,hy,hc,hL,zlo,vi,strong,ee,bi]
        have ez : e=0 := by clear * - ee he; omega
        linarith only [eq,hy,hc,hL,zlo,vk,vw,ez,hi,bi,hv.1]
      · linarith only [neg,le,hy,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.FarP45 at hY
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
    rcases hY with hY|hY
    · have hq := hfar (by clear * - hH hY; omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        first | linarith only [xf,h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo] | omega
    rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,pSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 512 ≤ H := by clear * - range; omega
    have hf : 0 ≤ 33861*K+40272*r-12616*w-74100*e-88549*v+194174*i-97071*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        first | linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
      have even : e=0 := by omega
      first | linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo] | omega
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo] | omega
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
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,big] | omega
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,big] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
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
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · have cut : 0≤1447320*s+1553340*a+904320*H-4446000*e+476340*v+7308480*i-4376940*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have cut : 0≤1447320*s+1553340*a+870915*H-4446000*e+476340*v+7308480*i-4376940*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have cut : 0≤1447320*s+1553340*a+904230*H-4446000*e+476340*v+7308480*i-4376940*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have cut : 0≤1447320*s+1553340*a+8025*H-4446000*e+476340*v+7308480*i-4376940*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have cut : 0≤1447320*s+1553340*a+386460*H-4446000*e+476340*v+7308480*i-4376940*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have cut : 0≤1447320*s+1553340*a+7935*H-4446000*e+476340*v+7308480*i-4376940*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have cut : 0≤-1673172*a+1447320*y+3606*H-2667600*e-3187764*v+6990264*i-3494556*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py rlo
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · rcases h7 h u.1 with h7|h7
        · have cut : 0≤-1673172*a+1447320*y+314223*H-2667600*e-3187764*v+6990264*i-3494556*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py rlo
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,h7]
        · have cut : 0≤-1673172*a+1447320*y+463668*H-2667600*e-3187764*v+6990264*i-3494556*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py rlo
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,u,h7]
    · have vm := hmt (by omega)
      rcases hmt2 h.1 with u|u|u
      · have cut : 0≤1447320*s+1553340*a+1903575*H-4446000*e+476340*v+7308480*i-4376940*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤1447320*s+1553340*a+1807470*H-4446000*e+476340*v+7308480*i-4376940*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤-1673172*a+1447320*y+1027983*H-2667600*e-3187764*v+6990264*i-3494556*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py rlo
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      rcases hmt3 h.1 with u|u|u
      · have cut : 0≤1447320*s+1553340*a+1944825*H-4446000*e+476340*v+7308480*i-4376940*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤1447320*s+1553340*a+1848720*H-4446000*e+476340*v+7308480*i-4376940*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤-1673172*a+1447320*y+1342197*H-2667600*e-3187764*v+6990264*i-3494556*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py rlo
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      by_cases lg : G≤5*H
      · have cut : 0≤101583*s+25887*a+71915*y+346648*H-444600*e-124962*v+860295*i-480843*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]
      · have cut : 0≤101583*s+25887*a+71915*y+365156*H-444600*e-124962*v+860295*i-480843*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfP45512Big

-- Source unit P451024One.lean
section UnitOfP451024One
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validP451024One : ValidP45 1024 pSpec45 ⟨33904,40229,12685,29559,74100,12938,2004,0,0,0,88549,194174,97071,101627,719⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo : 1024 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 33904*(K-r+w) ≤ 33904*K+40229*r-12685*w-74100*e-88549*v+194174*i-97071*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -40229*(K-r+w)-74100 ≤ 33904*K+40229*r-12685*w-74100*e-88549*v+194174*i-97071*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    rcases cost with h|h|h
    · linarith only [pos,h,hc]
    · linarith only [pos,h,hc,hL,hH]
    · rcases h with ⟨eq|le,hy⟩
      · by_cases ee : e=1
        · have vi : v=0 ∧ i=0 := by
            clear * - hi hv hv3 src ee
            by_cases v1 : v=1
            · have := hv3 v1; omega
            by_cases i1 : i=1
            · have := src i1; omega
            omega
          have strong : 1≤K ∧ 1≤K+w := by
            clear * - ee vi so hK hn eq hp mod16 b0
            by_cases wd : w<0
            · have := hn wd; omega
            omega
          linarith only [eq,hy,hc,hL,zlo,vi,strong,ee,bi]
        have ez : e=0 := by clear * - ee he; omega
        linarith only [eq,hy,hc,hL,zlo,vk,vw,ez,hi,bi,hv.1]
      · linarith only [neg,le,hy,hc,hL,zlo]
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.FarP45 at hY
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
    rcases hY with hY|hY
    · have hq := hfar (by clear * - hH hY; omega)
      rcases hq with xf|xf <;> rcases hcase with h|h <;>
        first | linarith only [xf,h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Near,pSpec45] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 1024 ≤ H := by clear * - range; omega
    have hiH : H ≤ 1024 := by clear * - range; omega
    have hf : 0 ≤ 33904*K+40229*r-12685*w+27527*e-88549*v+194174*i-97071*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤r := by omega
        first | linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
      have even : e=0 := by omega
      first | linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2] | omega
    rcases hG with h|h|h
    · have hd := hY1 h
      clear hY0 hY1 hhi
      rcases hd with u|u|u|u
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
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
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
    · have hY := hY0 (by clear * - h hH; omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
  · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    simp only [Main,pSpec45] at hmt ht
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
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1448664*s+1550652*a+896364*H+1651620*e+481716*v+7304448*i-4375596*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1448664*s+1550652*a+862332*H+1651620*e+481716*v+7304448*i-4375596*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1448664*s+1550652*a+896220*H+1651620*e+481716*v+7304448*i-4375596*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1448664*s+1550652*a-612*H+1651620*e+481716*v+7304448*i-4375596*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1448664*s+1550652*a+378396*H+1651620*e+481716*v+7304448*i-4375596*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1448664*s+1550652*a-756*H+1651620*e+481716*v+7304448*i-4375596*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modH : (y+2048)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1677204*a+1448664*y-996*H+990972*e-3187764*v+6990264*i-3494556*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+2048)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-1677204*a+1448664*y+309648*H+990972*e-3187764*v+6990264*i-3494556*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,h7]
        · have modH : (y+2048)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-1677204*a+1448664*y+459480*H+990972*e-3187764*v+6990264*i-3494556*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,u,h7]
    · have vm := hmt (by omega)
      rcases hmt2 h.1 with u|u|u
      · have cut : 0≤1448664*s+1550652*a+1887060*H+1651620*e+481716*v+7304448*i-4375596*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤1448664*s+1550652*a+1791528*H+1651620*e+481716*v+7304448*i-4375596*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+4096)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1677204*a+1448664*y+1018176*H+990972*e-3187764*v+6990264*i-3494556*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      rcases hmt3 h.1 with u|u|u
      · have cut : 0≤1448664*s+1550652*a+1920192*H+1651620*e+481716*v+7304448*i-4375596*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤1448664*s+1550652*a+1824660*H+1651620*e+481716*v+7304448*i-4375596*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+6144)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1677204*a+1448664*y+1327788*H+990972*e-3187764*v+6990264*i-3494556*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      by_cases lg : G≤5*H
      · have cut : 0≤101712*s+25602*a+71924*y+343396*H+165162*e-124446*v+859908*i-480714*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]
      · have cut : 0≤101712*s+25602*a+71924*y+361094*H+165162*e-124446*v+859908*i-480714*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfP451024One

-- Source unit PBook45.lean
section UnitOfPBook45
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8000

theorem rowP45_of_scores (t : Window) (d : FifthJet.Branch) (k : FifthJet.Trial)
    (H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S Sold : ℤ)
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ -H)
    (hx : 4*xT ≤ 8*zDen+degY)
    (hv : V ≤ FifthJet.Price d zDen degY)
    (hi : low ≤ nLow)
    (hzz : 0 ≤ zDen)
    (hs41 : 4*S ≤ 24*(8*zDen+(degY-4*zDen))+8*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (h : Retained43 t d k → 0 ≤ (table t d (selected43 t)).score K degU (524288+zDen-degR) (524288+zDen) degY c Λ xT V zDen
      nThree low nOne joint Sold)
    (skip41 : t≠.h16 → d≠.z → k=.skip → 572*524288-32*zDen+300*degY+1164*nThree+0*nOne ≤ 194*degK+600*degU+444*degR+1312*nLow+0*256)
    (range : t.bound H) (hrange : t=.h512 → H=512 ∨ 1024≤H)
    (minY : 4*zDen+2*H≤degY)
    (caps : B6444Jet.Caps46 H zDen degY joint)
    (zscore : d=.z → 0≤411*K+578*degU-145*(524288+zDen-degR)-422*(524288+zDen)-299*degY+169*c+60*Λ+21*xT-1171*nThree+2597*low-1298*nOne)
    (all : ∀ (t' : ℤ) (P : Weight), Range43 t' H → (t'= -512 → zDen=0) → P.V=0 →
      ValidP45 t' pSpec45 P → 0≤P.score K degU (524288+zDen-degR) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S) :
    Prows45 degR zDen degK degU degY nLow nOne nThree := by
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
      have paid := all 32 ⟨11285,13476,4681,10029,23816,3586,1021,0,0,0,29516,64774,32357,48517,200⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validP4532Mid
      simp only [Weight.score] at paid
      have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
      have b1 : degY ≤ 15104 := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 89169374080+75888*zDen+66566*degY+354192*nThree+388284*nOne ≤ 67710*degK+161712*degU+56172*degR+777288*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .p0m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 89169374080+37488*zDen+66566*degY+354192*nThree+388284*nOne ≤ 77310*degK+142512*degU+36972*degR+777288*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .p0m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    have dy : 15104≤degY := le_of_not_ge dy
    have paid := all 32 ⟨31700,42433,13646,27391,74100,12828,1508,0,0,0,88549,194174,97071,0,713⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validP4532Big
    simp only [Weight.score] at paid
    have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
    have b1 : 15104 ≤ degY := by exact dy
    rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
    · rw [max_eq_left cut] at hs41
      have amount : 86061019648+44388*zDen+266460*degY+354196*nThree+388284*nOne ≤ 63400*degK+169732*degU+54584*degR+776696*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
      exact .p1m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · rw [max_eq_right cut] at hs41
      have amount : 86061019648-1244*zDen+266460*degY+354196*nThree+388284*nOne ≤ 74808*degK+146916*degU+31768*degR+776696*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
      exact .p1m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
  · by_cases dy : degY≤8320 ∧ 3*joint≤8448+degY
    · obtain ⟨dy,cm⟩ := dy
      have paid := all 64 ⟨33870,40247,13390,29474,50517,13139,1897,0,0,0,88549,194158,97071,77366,730⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validP4564Mid
      simp only [Weight.score] at paid
      have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
      have b1 : degY ≤ 8320 := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 267064075008+146460*zDen+204763*degY+1062588*nThree+1164852*nOne ≤ 203220*degK+482964*degU+160680*degR+2329896*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .p2m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 267064075008+6300*zDen+204763*degY+1062588*nThree+1164852*nOne ≤ 238260*degK+412884*degU+90600*degR+2329896*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .p2m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    have dy : 65536+zDen≤8*degY := (caps.level64_46 hh).resolve_left dy
    have paid := all 64 ⟨56043,67490,20628,48757,123500,21759,3128,0,0,0,147582,323602,161785,0,1209⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validP4564Big
    simp only [Weight.score] at paid
    have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
    have b1 : 65536+zDen ≤ 8*degY := by exact dy
    rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
    · rw [max_eq_left cut] at hs41
      have amount : 145511692288+74440*zDen+443225*degY+590328*nThree+647140*nOne ≤ 112086*degK+269960*degU+82512*degR+1294408*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
      exact .p3m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · rw [max_eq_right cut] at hs41
      have amount : 145511692288-2936*zDen+443225*degY+590328*nThree+647140*nOne ≤ 131430*degK+231272*degU+43824*degR+1294408*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
      exact .p3m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
  · rcases caps.level128_46 hh with ⟨dy,cm⟩|dy
    · have paid := all 128 ⟨22724,26681,8475,19845,49400,8622,1370,0,0,0,59033,129432,64714,56074,479⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validP45128Mid
      simp only [Weight.score] at paid
      have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
      have b1 : degY ≤ 4352 := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 5929559880000+3280800*zDen+4514736*degY+23613200*nThree+25885600*nOne ≤ 4544800*degK+10672400*degU+3390000*degR+51772800*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .p4m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 5929559880000+215200*zDen+4514736*degY+23613200*nThree+25885600*nOne ≤ 5311200*degK+9139600*degU+1857200*degR+51772800*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .p4m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · have paid := all 128 ⟨33663,40454,12666,29315,74100,12995,1917,0,0,0,88549,194158,97071,0,722⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validP45128Big
      simp only [Weight.score] at paid
      have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
      have b1 : 4608 ≤ degY := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 88041519616+46632*zDen+266077*degY+354196*nThree+388284*nOne ≤ 67326*degK+161816*degU+50664*degR+776632*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .p5m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 88041519616+424*zDen+266077*degY+354196*nThree+388284*nOne ≤ 78878*degK+138712*degU+27560*degR+776632*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .p5m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
  · rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
    · have paid := all 256 ⟨56911,66622,21058,49596,123500,21848,3300,0,0,0,147582,323602,161785,239118,1214⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validP45256One
      simp only [Weight.score] at paid
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=512 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 148174600136+78680*zDen+443016*degY+590328*nThree+647140*nOne ≤ 113822*degK+266488*degU+84232*degR+1294408*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .p6m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 148174600136+984*zDen+443016*degY+590328*nThree+647140*nOne ≤ 133246*degK+227640*degU+45384*degR+1294408*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .p6m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
    · have paid := all 256 ⟨56911,66622,21058,49596,123500,21848,3300,0,0,0,147582,323602,161785,239118,1214⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validP45256Two
      simp only [Weight.score] at paid
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=1024 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 148053128192+78680*zDen+443016*degY+590328*nThree+647140*nOne ≤ 113822*degK+266488*degU+84232*degR+1294408*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .p7m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 148053128192+984*zDen+443016*degY+590328*nThree+647140*nOne ≤ 133246*degK+227640*degU+45384*degR+1294408*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .p7m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
    · have paid := all 256 ⟨56547,67014,21341,49266,123500,21662,3299,0,0,0,147582,323630,161785,169142,1204⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validP45256Three
      simp only [Weight.score] at paid
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=1536 := by exact dy
      have b2 : zDen=256 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 147752236800+80196*zDen+443442*degY+590328*nThree+647140*nOne ≤ 113094*degK+268056*degU+85364*degR+1294520*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .p8m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 147752236800+3140*zDen+443442*degY+590328*nThree+647140*nOne ≤ 132358*degK+229528*degU+46836*degR+1294520*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .p8m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
    · have paid := all 256 ⟨56282,67251,21364,49177,123500,21216,3459,0,0,0,147582,323602,161785,85215,1179⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validP45256Four
      simp only [Weight.score] at paid
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=2048 := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 147638784448+84116*zDen+444488*degY+590328*nThree+647140*nOne ≤ 112564*degK+269004*degU+85456*degR+1294408*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .p9m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 147638784448+8660*zDen+444488*degY+590328*nThree+647140*nOne ≤ 131428*degK+231276*degU+47728*degR+1294408*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .p9m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    · have paid := all 256 ⟨56282,67251,21364,49177,123500,21216,3459,0,0,0,147582,323602,161785,85215,1179⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validP45256Five
      simp only [Weight.score] at paid
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=2560 := by exact dy
      have b2 : zDen=512 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 147393365248+84116*zDen+444488*degY+590328*nThree+647140*nOne ≤ 112564*degK+269004*degU+85456*degR+1294408*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .p10m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 147393365248+8660*zDen+444488*degY+590328*nThree+647140*nOne ≤ 131428*degK+231276*degU+47728*degR+1294408*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .p10m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
    · have paid := all 256 ⟨22485,26932,8467,19643,49400,8475,1382,0,0,0,59033,129444,64714,0,471⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validP45256Big
      simp only [Weight.score] at paid
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : 3072 ≤ degY := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 58952357888+33324*zDen+177821*degY+236132*nThree+258856*nOne ≤ 44970*degK+107728*degU+33868*degR+517776*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .p11m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 58952357888+3180*zDen+177821*degY+236132*nThree+258856*nOne ≤ 52506*degK+92656*degU+18796*degR+517776*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .p11m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
  · rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
    · have paid := all (-512) ⟨22606,26827,8483,19731,49400,8527,1385,0,0,0,59033,129460,64714,98800,474⟩ (by simpa [Range43] using hh) (fun _ => zz) rfl validP45512One
      simp only [Weight.score] at paid
      have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=1024 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 59171487808+33244*zDen+177697*degY+236132*nThree+258856*nOne ≤ 45212*degK+107308*degU+33932*degR+517840*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .p12m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 59171487808+2908*zDen+177697*degY+236132*nThree+258856*nOne ≤ 52796*degK+92140*degU+18764*degR+517840*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .p12m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
    · have paid := all (-512) ⟨22606,26827,8483,19731,49400,8527,1385,0,0,0,59033,129460,64714,98800,474⟩ (by simpa [Range43] using hh) (fun _ => zz) rfl validP45512Two
      simp only [Weight.score] at paid
      have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=2048 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 59070711808+33244*zDen+177697*degY+236132*nThree+258856*nOne ≤ 45212*degK+107308*degU+33932*degR+517840*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .p13m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 59070711808+2908*zDen+177697*degY+236132*nThree+258856*nOne ≤ 52796*degK+92140*degU+18764*degR+517840*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .p13m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
    · have paid := all 1024 ⟨33904,40229,12685,29559,74100,12938,2004,0,0,0,88549,194174,97071,101627,719⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl validP451024One
      simp only [Weight.score] at paid
      have b0 : 4*zDen+2048 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=2048 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 88599890964+48200*zDen+266206*degY+354196*nThree+388284*nOne ≤ 67808*degK+160916*degU+50740*degR+776696*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .p14m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 88599890964+2184*zDen+266206*degY+354196*nThree+388284*nOne ≤ 79312*degK+137908*degU+27732*degR+776696*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .p14m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
    · have hh : 512≤H := by clear * - hg;omega
      have paid := all 0 ⟨33861,40272,12616,29516,74100,12936,1994,0,0,0,88549,194174,97071,0,719⟩ (by simpa [Range43] using hg) (fun h => by omega) rfl validP45512Big
      simp only [Weight.score] at paid
      have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
      have b1 : 3072 ≤ degY := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 88361291776+47760*zDen+266208*degY+354196*nThree+388284*nOne ≤ 67722*degK+161088*degU+50464*degR+776696*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .p15m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 88361291776+1744*zDen+266208*degY+354196*nThree+388284*nOne ≤ 79226*degK+138080*degU+27456*degR+776696*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        exact .p15m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitOfPBook45
