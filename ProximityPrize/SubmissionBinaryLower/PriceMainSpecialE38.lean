import ProximityPrize.SubmissionBinaryLower.AlphaWallScore6438

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.main38_special_e (q : Point6435 K r w e v i a H G c L X)
    (range : Window6438.special.bound H) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=1) (hz : 0 ≤ z)
    (hmc : G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤G ∧ 4*G≤5*c))
    (hw : r<w) (hwr : w=2*G+a-r) (h2r : w≤2*r+i-4*v)
    (h5 : 5*w≤4*G+4*r-2*e+5*i+2)
    (hmt : 2*H≤G → -2*H ≤ V)
    (hmt2 : G=2*H → 4*(K-r+w)≤9*H ∨ (4*(K-r+w)=10*H ∧ 0≤L) ∨ 11*H≤4*(K-r+w))
    (hmt3 : G=3*H → 4*(K-r+w)≤15*H ∨ (4*(K-r+w)=16*H ∧ 0≤L ∧ -H≤X) ∨ 17*H≤4*(K-r+w))
    (ht : G=H →
       (4*(K-r+w)=0*H ∧ 0≤L ∧ -H≤X ∧ -4*H≤V) ∨
       (4*(K-r+w)=1*H ∧ 0≤X ∧ 0≤V) ∨
       (4*(K-r+w)=2*H ∧ 0≤L ∧ -2*H≤V) ∨
       (4*(K-r+w)=3*H ∧ -2*H≤V) ∨
       (4*(K-r+w)=4*H ∧ 0≤L ∧ -H≤X ∧ -4*H≤V) ∨
       (4*(K-r+w)=5*H ∧ 0≤X ∧ 0≤V) ∨
       (4*(K-r+w)=6*H ∧ 0≤L ∧ -2*H≤V) ∨ 7*H≤4*(K-r+w))
    (hV : -4*H ≤ V) :
    0 ≤ Window6438.special.score38 .e K r w G e c L X V z v i b e := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6438.bound, Window6438.score38] at range ⊢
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
  have cutY : 0 ≤ -423*a+36051*i-2586*v-20571*b+12066*e+3209*y := by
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
  have cutU : 0 ≤ 26766*a+151374*i+25578*v-93228*b+60330*e+34782*s := by
    clear * - hs0 ext ha hi hv he b0 bi src va
    clear_value s
    by_cases iv : i=1
    · have := src iv
      omega
    have iz : i=0 := by omega
    omega
  unfold s at cutU
  have cutW : 0 ≤ -46548*a+153432*i-68130*v-76806*b+36198*e+34782*y := by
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
    · linarith only [cutU,hwr,h,u,hV,hL,hX,hc,hz,range]
    · linarith only [cutU,hwr,h,u,hV,hL,hX,hc,hz,range]
    · linarith only [cutU,hwr,h,u,hV,hL,hX,hc,hz,range]
    · have residue : (2*s+6*a+9*H-6*i+8*v+2*b-10*e)%20=0 := by
        have rr : 2*s+6*a+9*H-6*i+8*v+2*b-10*e=10*(r-e) := by
          unfold s
          linarith only [hwr,h,u.1]
        rw [rr]
        clear * - hp
        omega
      have sharp : 117*H ≤ 53532*a+302748*i+51156*v-186456*b+120660*e+69564*s := by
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
      linarith only [sharp,hwr,h,u,hV,hL,hX,hc,hz,range]
    · have residue : (2*s+6*a+8*H-6*i+8*v+2*b-10*e)%20=0 := by
        have rr : 2*s+6*a+8*H-6*i+8*v+2*b-10*e=10*(r-e) := by
          unfold s
          linarith only [hwr,h,u.1]
        rw [rr]
        clear * - hp
        omega
      have sharp : 204*H ≤ 53532*a+302748*i+51156*v-186456*b+120660*e+69564*s := by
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
      linarith only [sharp,hwr,h,u,hV,hL,hX,hc,hz,range]
    · have residue : (2*s+6*a+7*H-6*i+8*v+2*b-10*e)%20=0 := by
        have rr : 2*s+6*a+7*H-6*i+8*v+2*b-10*e=10*(r-e) := by
          unfold s
          linarith only [hwr,h,u.1]
        rw [rr]
        clear * - hp
        omega
      have sharp : 291*H ≤ 53532*a+302748*i+51156*v-186456*b+120660*e+69564*s := by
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
      linarith only [sharp,hwr,h,u,hV,hL,hX,hc,hz,range]
    · have res : (y-H)%3=0 := by
        unfold y
        clear * - h
        omega
      have sharp : 30*H ≤ -93096*a+306864*i-136260*v-153612*b+72396*e+69564*y := by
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
      linarith only [sharp,hwr,h,u,hV,hL,hX,hc,hz,range]
    · linarith only [cutW,hwr,h,u,hV,hL,hX,hc,hz,range]
  · have vm := hmt (by linarith only [h.1,hH])
    obtain u|u|u := hmt2 h.1
    · linarith only [cutU,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,range]
    · linarith only [cutU,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,range]
    · linarith only [cutW,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,range]
  · have vm := hmt (by linarith only [h.1,hH])
    obtain u|u|u := hmt3 h.1
    · linarith only [cutU,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,range]
    · linarith only [cutY,so,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,range]
    · linarith only [cutW,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,range]
  · have vm := hmt (by linarith only [h.1,hH])
    linarith only [cutY,so,hwr,h.1,h.2,vm,hL,hX,hc,hz,range]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
