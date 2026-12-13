import ProximityPrize.SubmissionBinaryLower.AlphaWallScore6437

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.main37_high_d (q : Point6435 K r w e v i a H G c L X)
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
       (4*(K-r+w)=0*H ∧ 0≤L ∧ -H≤X ∧ 2*H≤V) ∨
       (4*(K-r+w)=1*H ∧ 0≤X ∧ 0≤V) ∨
       (4*(K-r+w)=2*H ∧ 0≤L ∧ -2*H≤V) ∨
       (4*(K-r+w)=3*H ∧ 4*H≤V) ∨
       (4*(K-r+w)=4*H ∧ 0≤L ∧ -H≤X ∧ 2*H≤V) ∨
       (4*(K-r+w)=5*H ∧ 0≤X ∧ 0≤V) ∨
       (4*(K-r+w)=6*H ∧ 0≤L ∧ -2*H≤V) ∨ 7*H≤4*(K-r+w))
    (hV : -2*H ≤ V) :
    0 ≤ Window6436.high.score37 .d K r w G e c L X V z v i b e := by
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
  unfold s at ext hs0
  unfold y at hy hy' py hy3
  rcases hmc with h|h|h|h
  · rcases ht h with u|u|u|u|u|u|u|u
    · grind -ring
    · grind -ring
    · grind -ring
    · grind -ring
    · grind -ring
    · have aux : 2740*e ≤ 4*H+712*a+628*i+841*v+984*b+1024*s := by
        change 0 ≤ s at hs0
        change e+b ≤ s+a+i at ext
        have eq : 2*s=10*r-6*a-7*H+6*i-8*v-2*b := by unfold s; linarith only [u.1,hwr,h]
        clear * - hs0 ext ha hi hv he b0 bi range hm16 eq
        clear_value s
        by_cases sm : H=512
        · by_cases h1 : i=1 <;> omega
        have big : 528 ≤ H := by omega
        omega
      unfold s at aux
      linarith only [aux,h,u.1,u.2.1,u.2.2,hwr,hL,hz,hc]
    · have aux : 1416*a+1644*e+1953*v+24*b ≤ 1024+1024*y+2220*i := by
        change a-i+4*v ≤ y at hy
        change 3*(a-i)+e ≤ 2*y at hy3
        change (y-e)%2=0 at py
        clear * - hy hy3 ha hi hv he b0 bi va py
        clear_value y
        by_cases h1 : v=1
        · have := va h1
          omega
        have casesA : a=0 ∨ a=1 ∨ 2≤a := by omega
        rcases casesA with ha0|ha1|ha2 <;> by_cases hE : e=1 <;> by_cases hI : i=1 <;> omega
      unfold y at aux
      linarith only [aux,h,u.1,u.2.1,u.2.2,range,hwr,hX,hz,hc]
    · grind -ring
  · rcases hmt2 h.1 with u|u|u <;> grind -ring
  · rcases hmt3 h.1 with u|u|u <;> grind -ring
  · grind -ring

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
