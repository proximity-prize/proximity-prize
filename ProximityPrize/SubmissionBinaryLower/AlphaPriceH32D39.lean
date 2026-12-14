import ProximityPrize.SubmissionBinaryLower.AlphaCost39

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validH32D : Valid .h32 dSpec ⟨3018,1924,1363,1416,767,171,134,267,40,188,5858,12979,6494,0,0⟩ := by
  constructor
  · intro K r w e v i a H c L X Y b z q range b0 bi so src hz hsp mod16 hw hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Window.bound,Weight.localPrice] at range ⊢
    simp only [Point39.Zero,dSpec,zero_mul,zero_add] at cost
    clear hsp
    rcases cost with h|h|h|h|h|h|h|h <;> first | omega | grind (splits := 12) -ring
  · intro K r w G e v i a H c L X Y b z q range b0 bi so src hz evenH hG hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Window.bound,Weight.localPrice] at range ⊢
    simp only [dSpec,zero_mul,add_zero,one_mul] at hY
    have va : v≤a := by
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤r := by omega
    have re : H+e≤r := by
      obtain ⟨l,hl⟩ := evenH
      omega
    have lo : 32 ≤ H := by clear * - range; omega
    have hiH : H ≤ 32 := by clear * - range; omega
    rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
  · intro K r w G e v i a H c L X Y b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Window.bound,Weight.localPrice] at range ⊢
    simp only [Near,dSpec] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by omega
    have hir : i ≤ r := by omega
    have hrv : 2*v ≤ r := by omega
    have hw1 : r=1 → w ≤ i := by omega
    have lo : 32 ≤ H := by clear * - range; omega
    have hiH : H ≤ 32 := by clear * - range; omega
    have hf : 0 ≤ 3018*K+1924*r-1363*w-767*e-5858*v+12979*i-6494*b := by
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
      · rcases hM with hm|hm <;> first | linarith only [hm,u,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hL0,hX0,hf,hr,hre,hrv,hir,lo,hiH] | omega
      · linarith only [hf,h,hc,hz,u,hH]
    · have hY := hY0 (by omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
    · have hY := hY0 (by omega)
      clear hY0 hY1
      rcases hM with hm|hm <;> by_cases big : 4*G-H < M
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
      · have hh := hhi big
        first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,hh,big] | omega
      · first | linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,hY,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,lo,hiH,big] | omega
  · intro K r w G e v i a H c L X Y b z q range b0 bi so src hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Window.bound,Weight.localPrice] at range ⊢
    simp only [Main,dSpec] at hmt ht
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
    have cutY : -1046 ≤ 876*a+50712*i+1068*v-29910*b-4602*e+3556*y := by
      clear * - hy hy3 hy' py ha hi hv he b0 bi src va
      clear_value y
      by_cases v1 : v=1
      · have := va v1
        omega
      have vz : v=0 := by omega
      by_cases i1 : i=1
      · have := src i1
        omega
      have iz : i=0 := by omega
      have hye : e ≤ y := by omega
      have ev : e=0 ∨ e=1 := by omega
      rcases ev with ev | ev <;> omega
    unfold y at cutY
    have cutU : 0 ≤ 36384*a+221556*i+48012*v-138882*b-23010*e+55938*s := by
      clear * - hs0 ext ha hi hv he b0 bi src va
      clear_value s
      by_cases iv : i=1
      · have := src iv
        omega
      have iz : i=0 := by omega
      omega
    unfold s at cutU
    have cutW : 0 ≤ -78858*a+233622*i-105444*v-116892*b-13806*e+55938*y := by
      clear * - hy hy3 hy' py ha hi hv he b0 bi src va
      clear_value y
      by_cases v1 : v=1
      · have := va v1
        omega
      have vz : v=0 := by omega
      by_cases i1 : i=1
      · have := src i1
        omega
      have iz : i=0 := by omega
      have hye : e ≤ y := by omega
      have ev : e=0 ∨ e=1 := by omega
      rcases ev with ev | ev <;> omega
    unfold y at cutW
    rcases hmc with h|h|h|h
    · obtain u|u|u|u|u|u|u|u := ht h
      · linarith only [cutU,hwr,h,u,hH,hL,hX,hc,hz,rlo,rhi]
      · linarith only [cutU,hwr,h,u,hH,hL,hX,hc,hz,rlo,rhi]
      · linarith only [cutU,hwr,h,u,hH,hL,hX,hc,hz,rlo,rhi]
      · have residue : (2*s+6*a+9*H-6*i+8*v+2*b-10*e)%20=0 := by
          have rr : 2*s+6*a+9*H-6*i+8*v+2*b-10*e=10*(r-e) := by
            unfold s
            linarith only [hwr,h,u.1]
          rw [rr]
          clear * - hp
          omega
        have sharp : 1908*H ≤ 72768*a+443112*i+96024*v-277764*b-46020*e+111876*s := by
          clear * - residue hs0 ha hi hv he b0 bi src va range ext
          clear_value s
          by_cases v1 : v=1
          · have := va v1
            have vv : i=0 := by omega
            have bb : b=0 := by omega
            have ev : e=0 ∨ e=1 := by omega
            rcases ev with ev|ev <;> omega
          have vz : v=0 := by omega
          by_cases i1 : i=1
          · have := src i1
            have hb : b=0 ∨ b=1 := by omega
            rcases hb with hb | hb <;> omega
          have iz : i=0 := by omega
          have bz : b=0 := by omega
          have ev : e=0 ∨ e=1 := by omega
          by_contra bad
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by
            clear residue
            omega
          clear * - av ev residue range bad bz iz vz hs0
          rcases av with av|av|av|av|av|av|av|av|av|av <;> rcases ev with ev|ev <;> omega
        unfold s at sharp
        linarith only [sharp,hwr,h,u,hH,hL,hX,hc,hz,rlo,rhi]
      · linarith only [cutU,hwr,h,u,hH,hL,hX,hc,hz,rlo,rhi]
      · have residue : (2*s+6*a+7*H-6*i+8*v+2*b-10*e)%20=0 := by
          have rr : 2*s+6*a+7*H-6*i+8*v+2*b-10*e=10*(r-e) := by
            unfold s
            linarith only [hwr,h,u.1]
          rw [rr]
          clear * - hp
          omega
        have sharp : 804*H ≤ 72768*a+443112*i+96024*v-277764*b-46020*e+111876*s := by
          clear * - residue hs0 ha hi hv he b0 bi src va range ext
          clear_value s
          by_cases v1 : v=1
          · have := va v1
            have vv : i=0 := by omega
            have bb : b=0 := by omega
            have ev : e=0 ∨ e=1 := by omega
            rcases ev with ev|ev <;> omega
          have vz : v=0 := by omega
          by_cases i1 : i=1
          · have := src i1
            have hb : b=0 ∨ b=1 := by omega
            rcases hb with hb | hb <;> omega
          have iz : i=0 := by omega
          have bz : b=0 := by omega
          have ev : e=0 ∨ e=1 := by omega
          by_contra bad
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by
            clear residue
            omega
          clear * - av ev residue range bad bz iz vz hs0
          rcases av with av|av|av|av|av|av|av|av|av|av <;> rcases ev with ev|ev <;> omega
        unfold s at sharp
        linarith only [sharp,hwr,h,u,hH,hL,hX,hc,hz,rlo,rhi]
      · have res : (y-H)%3=0 := by
          unfold y
          clear * - h
          omega
        have sharp : 1788*H ≤ -157716*a+467244*i-210888*v-233784*b-27612*e+111876*y := by
          clear * - hy hy3 hy' py ha hi hv he b0 bi src va res range
          clear_value y
          by_cases v1 : v=1
          · have := va v1
            have vv : i=0 := by omega
            have bb : b=0 := by omega
            have ev : e=0 ∨ e=1 := by omega
            rcases ev with ev|ev <;> omega
          have vz : v=0 := by omega
          by_cases i1 : i=1
          · have := src i1
            have hb : b=0 ∨ b=1 := by omega
            rcases hb with hb|hb <;> omega
          have iz : i=0 := by omega
          have bz : b=0 := by omega
          have ev : e=0 ∨ e=1 := by omega
          by_contra bad
          have ay : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by
            clear res
            omega
          rcases ay with ay|ay|ay|ay|ay|ay|ay|ay|ay|ay <;> rcases ev with ev|ev <;> omega
        unfold y at sharp
        linarith only [sharp,hwr,h,u,hH,hL,hX,hc,hz,rlo,rhi]
      · linarith only [cutW,hwr,h,u,hH,hL,hX,hc,hz,rlo,rhi]
    · have vm := hmt (by linarith only [h.1,hH])
      obtain u|u|u := hmt2 h.1
      · linarith only [cutU,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,rlo,rhi]
      · have residue : (2*s+6*a+14*H-6*i+8*v+2*b-10*e)%20=0 := by
          have rr : 2*s+6*a+14*H-6*i+8*v+2*b-10*e=10*(r-e) := by
            unfold s
            linarith only [hwr,h.1,u.1]
          rw [rr]
          clear * - hp
          omega
        have sharp : 1848*H ≤ 72768*a+443112*i+96024*v-277764*b-46020*e+111876*s := by
          clear * - residue hs0 ha hi hv he b0 bi src va range ext
          clear_value s
          by_cases v1 : v=1
          · have := va v1
            have vv : i=0 := by omega
            have bb : b=0 := by omega
            have ev : e=0 ∨ e=1 := by omega
            rcases ev with ev|ev <;> omega
          have vz : v=0 := by omega
          by_cases i1 : i=1
          · have := src i1
            have hb : b=0 ∨ b=1 := by omega
            rcases hb with hb | hb <;> omega
          have iz : i=0 := by omega
          have bz : b=0 := by omega
          have ev : e=0 ∨ e=1 := by omega
          by_contra bad
          have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by
            clear residue
            omega
          clear * - av ev residue range bad bz iz vz hs0
          rcases av with av|av|av|av|av|av|av|av|av|av <;> rcases ev with ev|ev <;> omega
        unfold s at sharp
        linarith only [sharp,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,rlo,rhi]
      · have res : (y-2*H)%3=0 := by
          unfold y
          clear * - h
          omega
        have sharp : 1146*H ≤ -157716*a+467244*i-210888*v-233784*b-27612*e+111876*y := by
          clear * - hy hy3 hy' py ha hi hv he b0 bi src va res range
          clear_value y
          by_cases v1 : v=1
          · have := va v1
            have vv : i=0 := by omega
            have bb : b=0 := by omega
            have ev : e=0 ∨ e=1 := by omega
            rcases ev with ev|ev <;> omega
          have vz : v=0 := by omega
          by_cases i1 : i=1
          · have := src i1
            have hb : b=0 ∨ b=1 := by omega
            rcases hb with hb|hb <;> omega
          have iz : i=0 := by omega
          have bz : b=0 := by omega
          have ev : e=0 ∨ e=1 := by omega
          by_contra bad
          have ay : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by
            clear res
            omega
          rcases ay with ay|ay|ay|ay|ay|ay|ay|ay|ay|ay <;> rcases ev with ev|ev <;> omega
        unfold y at sharp
        linarith only [sharp,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,rlo,rhi]
    · have vm := hmt (by linarith only [h.1,hH])
      obtain u|u|u := hmt3 h.1
      · rcases u.2 with q14|q15
        · linarith only [cutU,hwr,h.1,h.2,q14,vm,hL,hX,hc,hz,rlo,rhi]
        · have residue : (2*s+6*a+21*H-6*i+8*v+2*b-10*e)%20=0 := by
            have rr : 2*s+6*a+21*H-6*i+8*v+2*b-10*e=10*(r-e) := by
              unfold s
              linarith only [hwr,h.1,q15]
            rw [rr]
            clear * - hp
            omega
          have sharp : 2652*H ≤ 72768*a+443112*i+96024*v-277764*b-46020*e+111876*s := by
            clear * - residue hs0 ha hi hv he b0 bi src va range ext
            clear_value s
            by_cases v1 : v=1
            · have := va v1
              have vv : i=0 := by omega
              have bb : b=0 := by omega
              have ev : e=0 ∨ e=1 := by omega
              rcases ev with ev|ev <;> omega
            have vz : v=0 := by omega
            by_cases i1 : i=1
            · have := src i1
              have hb : b=0 ∨ b=1 := by omega
              rcases hb with hb | hb <;> omega
            have iz : i=0 := by omega
            have bz : b=0 := by omega
            have ev : e=0 ∨ e=1 := by omega
            by_contra bad
            have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by
              clear residue
              omega
            clear * - av ev residue range bad bz iz vz hs0
            rcases av with av|av|av|av|av|av|av|av|av|av <;> rcases ev with ev|ev <;> omega
          unfold s at sharp
          linarith only [sharp,hwr,h.1,h.2,q15,vm,hL,hX,hc,hz,rlo,rhi]
      · linarith only [cutY,so,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,rlo,rhi]
      · linarith only [cutW,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,rlo,rhi]
    · have vm := hmt (by linarith only [h.1,hH])
      linarith only [cutY,so,hwr,h.1,h.2.1,h.2.2,vm,hL,hX,hc,hz,rlo,rhi]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
