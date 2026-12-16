import ProximityPrize.SubmissionBinaryLower.GroupOfP45256Two

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 5000
open Point39

theorem Point39.validPE49P128MidR1 : ValidP45 128 pSpec45 ⟨34094,40023,12709,29764,74100,12939,2052,0,0,0,89178,163792,73653,84099,719⟩ := by
  constructor
  · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Weight.localPrice]
    norm_num [Range43] at range
    unfold Point39.ZeroP45 at cost
    clear hsp

    have zlo : 128 ≤ H := by clear * - range; omega
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 34094*(K-r+w) ≤ 34094*K+40023*r-12709*w-74100*e-89178*v+163792*i-73653*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -40023*(K-r+w)-74100 ≤ 34094*K+40023*r-12709*w-74100*e-89178*v+163792*i-73653*b := by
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
          have strong : 1≤ K ∧ 1≤ K+w := by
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
    have va : v≤ a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤ r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤ r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 128 ≤ H := by clear * - range; omega
    have hiH : H ≤ 128 := by clear * - range; omega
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
    have lo : 128 ≤ H := by clear * - range; omega
    have hiH : H ≤ 128 := by clear * - range; omega
    have hf : 0 ≤ 34094*K+40023*r-12709*w+9999*e-89178*v+163792*i-73653*b := by
      clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
      by_cases sm : r ≤ 1
      · by_cases rr : r=1
        · have := hw1 rr
          omega
        omega
      by_cases odd : e=1
      · have ge : 3≤ r := by omega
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
        have ve : i+v≤ e := by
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
    have rlo : 128≤ H := by clear * - range; omega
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
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤ a := by omega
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
    have ie : i+v≤ e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1451040*s+1544940*a+872640*H+599940*e+453480*v+5474400*i-2968140*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤ a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+4-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1451040*s+1544940*a+837390*H+599940*e+453480*v+5474400*i-2968140*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤ a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+0-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1451040*s+1544940*a+875820*H+599940*e+453480*v+5474400*i-2968140*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤ a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+6-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1451040*s+1544940*a-22230*H+599940*e+453480*v+5474400*i-2968140*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            have e1 : e=1 := by omega
            have i0 : i=0 := by omega
            have b1 : b=0 := by omega
            have sl : 2≤ s := by omega
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤ a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+2-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1451040*s+1544940*a+361320*H+599940*e+453480*v+5474400*i-2968140*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤ a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modL : (s+3*a-3*i+4*v+b+8-5*e)%10=0 := by
          unfold s
          clear * - hp hwr h range u
          omega
        have cut : 0≤1451040*s+1544940*a-19050*H+599940*e+453480*v+5474400*i-2968140*b := by
          clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤ a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · have modH : (y+256)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1684908*a+1451040*y-8772*H+359964*e-3210408*v+5896512*i-2651508*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤ a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h,u]
      · rcases h7 h u.1 with h7|h7
        · have modH : (y+256)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-1684908*a+1451040*y+301854*H+359964*e-3210408*v+5896512*i-2651508*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤ a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,h7]
        · have modH : (y+256)%3=0 := by clear * - yi h range; omega
          have cut : 0≤-1684908*a+1451040*y+453396*H+359964*e-3210408*v+5896512*i-2651508*b := by
            clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
            clear_value y
            by_cases vv : v=1
            · have := va vv
              omega
            by_cases ii : i=1
            · by_cases bb : b=1 <;> omega
            by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤ a := (by omega); rcases av with av|av|av|av|av <;> omega)
          unfold y at cut
          linarith only [cut,hwr,hL,hc,hH,h,u,h7]
    · have vm := hmt (by omega)
      rcases hmt2 h.1 with u|u|u
      · have cut : 0≤1451040*s+1544940*a+1851810*H+599940*e+453480*v+5474400*i-2968140*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤ a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤1451040*s+1544940*a+1760820*H+599940*e+453480*v+5474400*i-2968140*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤ a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+512)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1684908*a+1451040*y+999258*H+359964*e-3210408*v+5896512*i-2651508*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤ a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      rcases hmt3 h.1 with u|u|u
      · have cut : 0≤1451040*s+1544940*a+1871190*H+599940*e+453480*v+5474400*i-2968140*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤ a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have cut : 0≤1451040*s+1544940*a+1780200*H+599940*e+453480*v+5474400*i-2968140*b := by
          clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
          clear_value s
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤ a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
      · have modH : (y+768)%3=0 := by clear * - yi h range; omega
        have cut : 0≤-1684908*a+1451040*y+1301094*H+359964*e-3210408*v+5896512*i-2651508*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py modH rlo rhi
          clear_value y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤ a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2,vm,u]
    · have vm := hmt (by omega)
      by_cases lg : G≤5*H
      · have cut : 0≤102282*s+26028*a+71370*y+337188*H+59994*e-125940*v+675906*i-339636*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤ a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]
      · have cut : 0≤102282*s+26028*a+71370*y+353400*H+59994*e-125940*v+675906*i-339636*b := by
          clear * - he hi hv b0 bi ie ha va hy hy3 py hs0 sy rlo rhi
          clear_value s y
          by_cases vv : v=1
          · have := va vv
            omega
          by_cases ii : i=1
          · by_cases bb : b=1 <;> omega
          by_cases ee : e=1 <;> first | omega | (have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤ a := (by omega); rcases av with av|av|av|av|av <;> omega)
        unfold s y at cut
        linarith only [cut,hwr,hL,hc,hH,h.1,h.2.1,h.2.2,lg,vm]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
