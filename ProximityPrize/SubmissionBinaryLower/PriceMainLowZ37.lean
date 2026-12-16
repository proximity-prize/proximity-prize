import ProximityPrize.SubmissionBinaryLower.AlphaWallScore6437

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.main37_low_z (q : Point6435 K r w e v i a H G c L X)
    (range : Window6436.low.bound H) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=1) (hz : 0 ≤ z)
    (hmc : G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤G ∧ 4*G≤5*c))
    (hw : r<w) (hwr : w=2*G+a-r) (h2r : w≤2*r+i-4*v)
    (h5 : 5*w≤4*G+4*r-2*e+5*i+2)
    (hmt : 2*H≤G → -2*H ≤ V)
    (hmt2 : G=2*H → 4*(K-r+w)≤9*H ∨ (4*(K-r+w)=10*H ∧ 0≤L) ∨ 11*H≤4*(K-r+w))
    (hmt3 : G=3*H → 4*(K-r+w)≤15*H ∨ (4*(K-r+w)=16*H ∧ 0≤L ∧ -H≤X) ∨ 17*H≤4*(K-r+w))
    (ht : G=H →
       (4*(K-r+w)=0*H ∧ 2*H≤L ∧ -H≤X ∧ 0≤V) ∨
       (4*(K-r+w)=1*H ∧ 0≤X ∧ 0≤V) ∨
       (4*(K-r+w)=2*H ∧ 2*H≤L ∧ 0≤V) ∨
       (4*(K-r+w)=3*H ∧ 0≤V) ∨
       (4*(K-r+w)=4*H ∧ 2*H≤L ∧ -H≤X ∧ 0≤V) ∨
       (4*(K-r+w)=5*H ∧ 0≤X ∧ 0≤V) ∨
       (4*(K-r+w)=6*H ∧ 2*H≤L ∧ 0≤V) ∨ 7*H≤4*(K-r+w))
    (hV : V=0) :
    0 ≤ Window6436.low.score37 .z K r w G e c L X V z v i b e := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6436.bound, Window6436.score37] at range ⊢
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
  have maxH : H≤256 := by clear * - range; omega
  have cutY : -900 ≤ 174*a+174*i-510*v+738*b-654*e+416*y := by
    clear * - hy hy3 py ha hi hv he b0 bi src va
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
  have cutU : -6144 ≤ 4614*a-2874*i+2442*v+4938*b-3270*e+4938*s := by
    clear * - hs0 ext ha hi hv he b0 bi src va
    clear_value s
    by_cases iv : i=1
    · have := src iv
      omega
    have iz : i=0 := by omega
    omega
  unfold s at cutU
  have cutW : 0 ≤ -6120*a+7164*i-10386*v-1962*e+4938*y := by
    clear * - hy hy3 py ha hi hv he b0 bi src va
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
    · linarith only [cutU,hwr,h,u,hV,hL,hX,hc,hz,hH,maxH]
    · linarith only [cutU,hwr,h,u,hV,hL,hX,hc,hz,hH,maxH]
    · linarith only [cutU,hwr,h,u,hV,hL,hX,hc,hz,hH,maxH]
    · have residue : (2*s+6*a+9*H-6*i+8*v+2*b-10*e)%20=0 := by
        have rr : 2*s+6*a+9*H-6*i+8*v+2*b-10*e = 10*(r-e) := by
          unfold s
          linarith only [hwr,h,u.1]
        rw [rr]
        clear * - hp
        omega
      have sharp : -432*H ≤ 9228*a-5748*i+4884*v+9876*b-6540*e+9876*s := by
        clear * - residue hs0 ha hi hv he b0 bi src va range ext
        clear_value s
        by_cases v1 : v=1
        · have := va v1
          omega
        have vz : v=0 := by omega
        by_cases i1 : i=1
        · have := src i1
          have hb : b=0 ∨ b=1 := by omega
          rcases hb with hb | hb <;> omega
        have iz : i=0 := by omega
        have ev : e=0 ∨ e=1 := by omega
        rcases ev with ev | ev <;> omega
      unfold s at sharp
      linarith only [sharp,hwr,h,u,hV,hL,hX,hc,hz,hH,maxH]
    · linarith only [cutU,hwr,h,u,hV,hL,hX,hc,hz,hH,maxH]
    · have residue : (2*s+6*a+7*H-6*i+8*v+2*b-10*e)%20=0 := by
        have rr : 2*s+6*a+7*H-6*i+8*v+2*b-10*e = 10*(r-e) := by
          unfold s
          linarith only [hwr,h,u.1]
        rw [rr]
        clear * - hp
        omega
      have sharp : -96*H ≤ 9228*a-5748*i+4884*v+9876*b-6540*e+9876*s := by
        clear * - residue hs0 ha hi hv he b0 bi src va range ext
        clear_value s
        by_cases v1 : v=1
        · have := va v1
          omega
        have vz : v=0 := by omega
        by_cases i1 : i=1
        · have := src i1
          have hb : b=0 ∨ b=1 := by omega
          rcases hb with hb | hb <;> omega
        have iz : i=0 := by omega
        have ev : e=0 ∨ e=1 := by omega
        rcases ev with ev | ev <;> omega
      unfold s at sharp
      linarith only [sharp,hwr,h,u,hV,hL,hX,hc,hz,hH,maxH]
    · linarith only [cutW,hwr,h,u,hV,hL,hX,hc,hz,hH,maxH]
    · linarith only [cutW,hwr,h,u,hV,hL,hX,hc,hz,hH,maxH]
  · have vm := hmt (by linarith only [h.1,hH])
    obtain u|u|u := hmt2 h.1
    · linarith only [cutU,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,hH,maxH]
    · linarith only [cutU,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,hH,maxH]
    · linarith only [cutW,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,hH,maxH]
  · have vm := hmt (by linarith only [h.1,hH])
    obtain u|u|u := hmt3 h.1
    · linarith only [cutU,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,hH,maxH]
    · linarith only [cutY,so,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,hH,maxH]
    · linarith only [cutW,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,hH,maxH]
  · have vm := hmt (by linarith only [h.1,hH])
    linarith only [cutY,so,hwr,h.1,h.2,vm,hL,hX,hc,hz,hH,maxH]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
