import ProximityPrize.SubmissionBinaryLower.AlphaWallScore6437

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.main36_high_e (q : Point6435 K r w e v i a H G c L X)
    (hm16 : H%16=0) (hvE : v=1 → e=1)
    (range : Window6436.high.bound H) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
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
    0 ≤ 125*K+115*r-68*w-66*G-227*e+11*c+7*L+10*X+2*V+8*z-283*v+302*i := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6436.bound] at range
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
  unfold s at ext hs0
  unfold y at hy hy' py hy3
  have ib : i=0 ∨ i=1 := by clear * - hi hv; omega
  have vb : v=0 ∨ v=1 := by clear * - hi hv; omega
  rcases hmc with h|h|h|h
  · have u := ht h
    clear ht hmt hmt2 hmt3
    rcases u with u|u|u|u|u|u|u|u
    · grind -ring
    · grind -ring
    · grind -ring
    · grind -ring
    · grind -ring
    · have aux : 4540*e ≤ 7*H+1732*s+1336*a+1268*v+844*i+1732*b := by
        have eq : 2*s=10*r-6*a-7*H+6*i-8*v-2*b := by unfold s; linarith only [u.1,hwr,h]
        change e+b ≤ s+a+i at ext
        change 0 ≤ s at hs0
        clear * - eq range ext hs0 ha he hi hv b0 hm16
        clear_value s
        by_cases sm : H=512
        · subst H
          by_cases h0 : i=0 <;> by_cases r0 : r≤357 <;> omega
        have hh : 528 ≤ H := by omega
        omega
      unfold s at aux
      linarith only [aux,u,h,hwr,hL,hc,hz]
    · have aux : 6*(193*a+227*e+283*v) ≤ 512+866*y+1812*i := by
        change a-i+4*v ≤ y at hy
        change 5*a+2*e-5*i-2 ≤ 3*y at hy'
        change (y-e)%2=0 at py
        clear * - py hy hy' hi hv he ha va src
        clear_value y
        by_cases vo : v=1
        · have := va vo
          omega
        have vz : v=0 := by omega
        by_cases big : 3 ≤ a-i
        · linarith only [big,hy',hi,he.2,vz]
        have ab : a-i = -1 ∨ a-i=0 ∨ a-i=1 ∨ a-i=2 := by omega
        rcases ab with d|d|d|d <;> by_cases e0 : e=0 <;> omega
      unfold y at aux
      linarith only [u,h,range,hX,hwr,aux,hc,hz]
    · grind -ring
  · rcases hmt2 h.1 with u|u|u <;> grind -ring
  · rcases hmt3 h.1 with u|u|u <;> grind -ring
  · grind -ring

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
