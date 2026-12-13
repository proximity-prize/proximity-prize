import ProximityPrize.SubmissionBinaryLower.AlphaWallWindow6436

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

variable {K r w e v i a H G c L X b z : ℤ} {t : Window6436}

theorem Point6435.main6436_low (q : Point6435 K r w e v i a H G c L X)
    (range : Window6436.low.bound H) (b0 : 0≤b) (bi : b≤i) (so : 4*v-3*i+b≤2*K-w)
    (src : i=1 → e=1) (hz : 0≤z)
    (hmc : G = H ∨ (G = 2*H ∧ c = G) ∨ (3*H ≤ G ∧ 2*G ≤ 3*c))
    (hw : r < w) (hwr : w = 2*G+a-r) (h2r : w ≤ 2*r+i-4*v)
    (h5 : 5*w ≤ 4*G+4*r-2*e+5*i+2)
    (ht : G = H →
      4*(K-r+w) ≤ 3*H ∨
      (4*(K-r+w) = 4*H ∧ 0 ≤ L ∧ -H ≤ X) ∨
      (4*(K-r+w) = 5*H ∧ 0 ≤ X) ∨
      (4*(K-r+w) = 6*H ∧ 0 ≤ L) ∨
      7*H ≤ 4*(K-r+w)) :
    0 ≤ Window6436.low.score K r w G e c L X z v i b e := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6436.bound, Window6436.score] at range ⊢
  let s := 2*K-w+3*i-4*v-b
  let y := 3*r-2*G
  have hS : 0 ≤ s := by unfold s; omega
  have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
  have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
  have py : (y-e)%2=0 := by unfold y; omega
  have va : v = 1 → a = 1 := fun h => (hv1 h).1
  have hy3 : -32 ≤ 445*y-594*a-156*b-147*e+1140*i-864*v := by
    clear * - hy hy' py hi hv ha he va bi b0 src
    by_cases v1 : v=1
    · have := va v1
      omega
    have v0 : v=0 := by omega
    by_cases big : 5≤a
    · linarith only [hy',big,hi,hv.2,v0,he.1,he.2,bi]
    have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
    have ev : e=0 ∨ e=1 := by omega
    have iv : i=0 ∨ i=1 := by omega
    rcases av with av|av|av|av|av <;> rcases ev with ev|ev <;> rcases iv with iv|iv <;> omega
  unfold y at hy3
  have alt : -32 ≤ 125*y-18*a-147*e+564*i-96*v := by
    clear * - hy hy' py hi hv ha he
    clear_value y
    have ev : e=0 ∨ e=1 := by omega
    have iv : i=0 ∨ i=1 := by omega
    rcases ev with ev|ev <;> rcases iv with iv|iv <;> by_cases h0 : a=0 <;> omega
  unfold y at alt
  rcases hmc with h|h|h
  · obtain h₁|h₁|h₁|h₁|h₁ := ht h
    · have small : 49*e ≤ 89*s+69*a+37*b+113*i+68*v := by
        have par : (s-e-a-i-b)%2=0 := by unfold s; omega
        clear * - hS ha hi hv par he b0 bi
        clear_value s
        have ext : e ≤ s+a+i+b := by omega
        linarith only [hS,ha,hi,hv.1,ext,b0,bi]
      unfold s at small
      linarith only [small,hwr,h,h₁,hL,hX,hc,hz,hH]
    · have small : 49*e ≤ 89*s+69*a+37*b+113*i+68*v := by
        have par : (s-e-a-i-b)%2=0 := by unfold s; omega
        clear * - hS ha hi hv par he b0 bi
        clear_value s
        have ext : e ≤ s+a+i+b := by omega
        linarith only [hS,ha,hi,hv.1,ext,b0,bi]
      unfold s at small
      linarith only [small,hwr,h,h₁.1,h₁.2.1,h₁.2.2,hc,hz,hH]
    · have residue : (2*s+6*a+7*H-6*i+8*v+2*b-10*e)%20=0 := by
        have rr : 2*s+6*a+7*H-6*i+8*v+2*b-10*e = 10*(r-e) := by
          unfold s
          linarith only [hwr,h,h₁.1]
        rw [rr]
        omega
      have bound : H ≤ 2*(89*s+69*a+37*b+113*i+68*v-49*e) := by
        clear * - residue hS ha hi hv he b0 bi va src range
        clear_value s
        have maxH : H≤256 := by omega
        by_contra bad
        have i0 : i=0 := by
          by_contra h
          have i1 : i=1 := by omega
          have e1 := src i1
          have sa : s=0 ∧ a=0 := by clear range residue; omega
          have big : H=256 := by clear residue; omega
          omega
        have v0 : v=0 := by
          by_contra h
          have v1 : v=1 := by omega
          have a1 := va v1
          have sa : s=0 ∧ e=1 := by clear range residue; omega
          have big : H=256 := by clear residue; omega
          omega
        have sv : s=0 ∨ s=1 := by clear range residue; omega
        have av : a=0 ∨ a=1 ∨ a=2 := by clear range residue; omega
        have ev : e=0 ∨ e=1 := by omega
        have b0' : b=0 := by omega
        clear * - sv av ev residue range bad b0' i0 v0
        rcases sv with sv|sv <;> rcases av with av|av|av <;> rcases ev with ev|ev <;> omega
      unfold s at bound
      linarith only [bound,hwr,h,h₁.1,h₁.2,hL,hc,hz,hH]
    · linarith only [hy3,hwr,h,h₁.1,h₁.2,hX,hc,hz,hH]
    · linarith only [hy3,hwr,h,h₁,hX,hL,hc,hz,hH]
  · linarith only [alt,so,b0,hwr,h.1,h.2,hL,hX,hz,hH]
  · linarith only [alt,so,b0,hwr,h.1,h.2,hL,hX,hz,hH]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
