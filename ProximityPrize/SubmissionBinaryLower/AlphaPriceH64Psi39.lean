import ProximityPrize.SubmissionBinaryLower.AlphaCost39

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validH64Psi : Valid .h64 psiSpec ⟨57569,65944,34595,35384,34116,2524,3348,0,0,0,146471,324570,162279,0,3667⟩ := by
  constructor
  · intro K r w e v i a H c L X Y b z q range b0 bi so src hz hsp mod16 hw hn hv3 cost
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Window.bound,Weight.localPrice] at range ⊢
    simp only [Point39.Zero,psiSpec,zero_mul,zero_add] at cost
    clear hsp

    have zlo : 64 ≤ H := by clear * - range; omega
    have vre : e ≤ r := by clear * - hr hp he; omega
    have vrw : 2*v-i ≤ r-w := by clear * - hi hv hw hv3; omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    have pos : 57569*(K-r+w)+(-2767) ≤ 57569*K+65944*r-34595*w-34116*e-146471*v+324570*i-162279*b := by
      linarith only [vre,vrw,he.1,he.2,hi,bi,hv.1]
    have neg : -65944*(K-r+w)-34116 ≤ 57569*K+65944*r-34595*w-34116*e-146471*v+324570*i-162279*b := by
      linarith only [vk,vw,he.2,hi,bi,hv.1]
    have negE : (K-r+w)%2=0 → -65944*(K-r+w) ≤ 57569*K+65944*r-34595*w-34116*e-146471*v+324570*i-162279*b := by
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
  · intro K r w G e v i a H c L X Y b z q range b0 bi so src hz evenH hG hw hcase parity hY
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Window.bound,Weight.localPrice] at range ⊢
    simp only [psiSpec,zero_mul,add_zero,one_mul] at hY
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
    have lo : 64 ≤ H := by clear * - range; omega
    have hiH : H ≤ 64 := by clear * - range; omega
    have bound : -6*H≤Y ∨ -6*H+4*(K-r+w)≤Y := by clear * - hY; omega
    clear hY
    rcases bound with hY|hY <;> rcases hcase with h|h
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
    · first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,lo,hiH] | omega
    · rcases parity with pa|pa|pa <;> first | linarith only [h,rG,re,hw,ha,va,residual,hG,hH,hK,so,hi,hv.1,hv.2,he.1,he.2,hc,hL,hX,hY,hz,b0,bi,pa,lo,hiH] | omega
  · intro K r w G e v i a H c L X Y b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Window.bound,Weight.localPrice] at range ⊢
    simp only [Near,psiSpec] at hN
    obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩ := hN
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    have lo : 64 ≤ H := by clear * - range; omega
    have hiH : H ≤ 64 := by clear * - range; omega
    have hf : 0 ≤ 57569*K+65944*r-34595*w-34116*e-146471*v+324570*i-162279*b := by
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
  · intro K r w G e v i a H c L X Y b z q range b0 bi so src hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Window.bound,Weight.localPrice] at range ⊢
    simp only [Main,psiSpec] at hmt ht
    have rlo : 64≤H := by clear * - range; omega
    have rhi : H≤64 := by clear * - range; omega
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
    have cutY : -61187 ≤ -34863*a+1429299*i-187998*v-800967*b-204696*e+143509*y := by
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
    have cutU : 0 ≤ 1117266*a+5854914*i+782118*v-3574308*b-1023480*e+1294062*s := by
      clear * - hs0 ext ha hi hv he b0 bi src va
      clear_value s
      by_cases iv : i=1
      · have := src iv
        omega
      have iz : i=0 := by omega
      omega
    unfold s at cutU
    have cutW : 0 ≤ -1658952*a+5842260*i-2636478*v-2921022*b-614088*e+1294062*y := by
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
        have sharp : 26517*H ≤ 2234532*a+11709828*i+1564236*v-7148616*b-2046960*e+2588124*s := by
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
        have sharp : 7491*H ≤ 2234532*a+11709828*i+1564236*v-7148616*b-2046960*e+2588124*s := by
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
        have sharp : 20694*H ≤ -3317904*a+11684520*i-5272956*v-5842044*b-1228176*e+2588124*y := by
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
      · have res : (y-H)%3=0 := by
          unfold y
          clear * - h
          omega
        have sharp : 20694*H ≤ -3317904*a+11684520*i-5272956*v-5842044*b-1228176*e+2588124*y := by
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
    · have vm := hmt (by linarith only [h.1,hH])
      obtain u|u|u := hmt2 h.1
      · linarith only [cutU,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,rlo,rhi]
      · linarith only [cutU,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,rlo,rhi]
      · linarith only [cutW,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,rlo,rhi]
    · have vm := hmt (by linarith only [h.1,hH])
      obtain u|u|u := hmt3 h.1
      · linarith only [cutU,hwr,h.1,h.2,u.1,vm,hL,hX,hc,hz,rlo,rhi]
      · linarith only [cutY,so,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,rlo,rhi]
      · linarith only [cutW,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,rlo,rhi]
    · have vm := hmt (by linarith only [h.1,hH])
      linarith only [cutY,so,hwr,h.1,h.2.1,h.2.2,vm,hL,hX,hc,hz,rlo,rhi]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
