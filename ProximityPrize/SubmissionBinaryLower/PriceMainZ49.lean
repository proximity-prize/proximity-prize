import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaCost39

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.main49_z (q : Point6435 K r w e v i a H G c L X)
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
    0 ≤ 2000*K+3601*r-240*w-3000*G-2115*e+1500*c+500*L-6690*v+7100*i-600*b := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  let s := 2*K-w+3*i-4*v-b
  let y := 3*r-2*G
  have hs0 : 0 ≤ s := by unfold s; linarith only [so]
  have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
  have se : s=2*K-w+3*i-4*v-b := rfl
  have ye : y=3*r-2*G := rfl
  have py : (y-e)%2=0 := by unfold y; clear * - hp; omega
  have ext : e+b ≤ s+a+i := by
    have par : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    clear * - par hs0 ha hi hv he b0 bi
    clear_value s
    omega
  have enough : 0 ≤ 414*G+947*y+760*a+1000*s-2115*e-2690*v+
      4100*i+400*b+1500*c+500*L := by
    rcases hmc with h|h|h|h
    · have split : (4*(K-r+w)≤4*H ∨ 4*(K-r+w)=5*H) ∨ 2*H≤L ∨ 7*H≤4*(K-r+w) := by
        rcases ht h with u|u|u|u|u|u|u|u <;> omega
      rcases split with lo|gain|high
      · have small : H≤10*y-18*a+18*i-24*v-6*b-6*s := by
          rcases lo with u|u <;> linarith only [se,ye,hwr,h,u,hH]
        have paid : 0≤87*y+2308*a+2552*i-626*v+916*b+1516*s-2115*e := by
          by_cases vv : v=1
          · linarith only [hy,hi,hv.2,vv,(hv1 vv).1,hs0,b0,he.2]
          have vz : v=0 := by omega
          by_cases pos : 1≤a+i
          · linarith only [hy,hi,ha,pos,vz,hs0,b0,he.2]
          have az : a=0 := by omega
          have iz : i=0 := by omega
          have bz : b=0 := by omega
          by_cases two : 2≤s
          · linarith only [hy,az,iz,bz,vz,two,he.2]
          by_cases ez : e=0
          · linarith only [hy,az,iz,bz,vz,hs0,ez]
          have so1 : s=1 := by omega
          have rise : 7≤y := by
            rcases lo with low|eq
            · linarith only [low,se,ye,hwr,h,hH,az,iz,bz,vz,so1]
            have eqn : 10*y=H+6 := by linarith only [eq,se,ye,hwr,h,az,iz,bz,vz,so1]
            clear * - eqn range hH
            clear_value y
            omega
          linarith only [rise,az,iz,bz,vz,so1,he.2]
        linarith only [small,paid,h,hc,hL]
      · linarith only [gain,h,hH,hc,hy,ha,hi,hv.1,he.2,hs0,b0]
      · have large : 5*H≤6*s-10*y+18*a-18*i+24*v+6*b := by
          linarith only [high,se,ye,hwr,h]
        by_cases vv : v=1
        · linarith only [large,h,hH,hL,hc,hy,ha,hi,vv,he.2,hs0,b0]
        have vz : v=0 := by omega
        have ey : e-2*i≤y := by
          clear * - py hy ha hi he vz
          clear_value y
          by_cases iz : i=0 <;> omega
        linarith only [large,h,hH,hL,hc,ey,ext,ha,hi,vz,he.2,hs0,b0]
    all_goals linarith only [h.1,h.2,hH,hc,hL,hy,ha,hi,hv.1,he.2,hs0,b0]
  linarith only [enough,se,ye,hwr]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
