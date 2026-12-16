import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaCost39

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.main48_z (q : Point6435 K r w e v i a H G c L X)
    (range : H%16=0) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=1) (hz : 0 ≤ z)
    (hmc : G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤ G ∧ 4*G≤5*c))
    (hw : r< w) (hwr : w=2*G+a-r) (h2r : w≤2*r+i-4*v)
    (h5 : 5*w≤4*G+4*r-2*e+5*i+2)
    (hmt : 2*H≤ G → -2*H ≤ V)
    (hmt2 : G=2*H → 4*(K-r+w)≤9*H ∨ (4*(K-r+w)=10*H ∧ 0≤ L) ∨ 11*H≤4*(K-r+w))
    (hmt3 : G=3*H → 4*(K-r+w)≤15*H ∨ (4*(K-r+w)=16*H ∧ 0≤ L ∧ -H≤ X) ∨ 17*H≤4*(K-r+w))
    (ht : G=H →
       (4*(K-r+w)=0*H ∧ 2*H≤ L ∧ -H≤ X ∧ 0≤ V) ∨
       (4*(K-r+w)=1*H ∧ 0≤ X ∧ 0≤ V) ∨
       (4*(K-r+w)=2*H ∧ 2*H≤ L ∧ 0≤ V) ∨
       (4*(K-r+w)=3*H ∧ 0≤ V) ∨
       (4*(K-r+w)=4*H ∧ 2*H≤ L ∧ -H≤ X ∧ 0≤ V) ∨
       (4*(K-r+w)=5*H ∧ 0≤ X ∧ 0≤ V) ∨
       (4*(K-r+w)=6*H ∧ 2*H≤ L ∧ 0≤ V) ∨ 7*H≤4*(K-r+w))
    (hV : V=0) :
    0 ≤ 411*K+578*r-145*w-422*G-299*e+169*c+60*L+21*X-1184*v+2591*i-1296*b := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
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
  have cutY : -759 ≤ 363*a+11847*i-2172*v-6543*b-1794*e+1035*y := by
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
  have cutU : 0 ≤ 11130*a+49920*i+1560*v-29610*b-8970*e+9270*s := by
    clear * - hs0 ext ha hi hv he b0 bi src va
    clear_value s
    by_cases iv : i=1
    · have := src iv
      omega
    have iz : i=0 := by omega
    omega
  unfold s at cutU
  have cutW : 0 ≤ -10008*a+46638*i-21312*v-23328*b-5382*e+9270*y := by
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
    · linarith only [cutU,hwr,h,u,hH,hL,hX,hc,hz,hH]
    · linarith only [cutU,hwr,h,u,hH,hL,hX,hc,hz,hH]
    · linarith only [cutU,hwr,h,u,hH,hL,hX,hc,hz,hH]
    · linarith only [cutU,hwr,h,u,hH,hL,hX,hc,hz,hH]
    · linarith only [cutU,hwr,h,u,hH,hL,hX,hc,hz,hH]
    · linarith only [cutU,hwr,h,u,hH,hL,hX,hc,hz,hH]
    · linarith only [cutW,hwr,h,u,hH,hL,hX,hc,hz,hH]
    · linarith only [cutW,hwr,h,u,hH,hL,hX,hc,hz,hH]
  · have vm := hmt (by linarith only [h.1,hH])
    obtain u|u|u := hmt2 h.1
    · linarith only [cutU,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,hH]
    · linarith only [cutU,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,hH]
    · linarith only [cutW,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,hH]
  · have vm := hmt (by linarith only [h.1,hH])
    obtain u|u|u := hmt3 h.1
    · linarith only [cutU,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,hH]
    · linarith only [cutY,so,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,hH]
    · linarith only [cutW,hwr,h.1,h.2,u,vm,hL,hX,hc,hz,hH]
  · have vm := hmt (by linarith only [h.1,hH])
    linarith only [cutY,so,hwr,h.1,h.2,vm,hL,hX,hc,hz,hH]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
