import ProximityPrize.SubmissionBinaryLower.AlphaWallWindow6436

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

variable {K r w e v i a H G c L X b z : ℤ} {t : Window6436}

theorem Point6435.main6436_special (q : Point6435 K r w e v i a H G c L X)
    (range : Window6436.special.bound H) (b0 : 0≤b) (bi : b≤i) (so : 4*v-3*i+b≤2*K-w)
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
    0 ≤ Window6436.special.score K r w G e c L X z v i b e := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6436.bound, Window6436.score] at range ⊢
  let s := 2*K-w+3*i-4*v-b
  let y := 3*r-2*G
  have hS : 0 ≤ s := by unfold s; omega
  have hy : a-i+4*v ≤ y := by unfold y; linarith only [h2r,hwr]
  have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith only [h5,hwr]
  have py : (y-e)%2=0 := by unfold y; omega
  have va : v = 1 → a = 1 := fun h => (hv1 h).1
  have hy3 : -256 ≤ 1315*y-1770*a+1332*e+1770*i-2562*v := by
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
  rcases hmc with h|h|h
  · obtain h₁|h₁|h₁|h₁|h₁ := ht h
    · omega
    · omega
    · have residue : (2*s+6*a+7*H-6*i+8*v+2*b-10*e)%20=0 := by
        have rr : 2*s+6*a+7*H-6*i+8*v+2*b-10*e = 10*(r-e) := by
          unfold s
          linarith only [hwr,h,h₁.1]
        rw [rr]
        omega
      have bound : 640 ≤ 263*s+199*a+263*b-199*i+198*v+444*e := by
        clear * - residue hS ha hi hv he b0 bi va src range
        by_cases h4 : 4 ≤ a
        · omega
        have av : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
        have ev : e=0 ∨ e=1 := by omega
        have iv : i=0 ∨ i=1 := by omega
        have vv : v=0 ∨ v=1 := by omega
        rcases av with av|av|av|av <;> rcases ev with ev|ev <;> rcases iv with iv|iv <;> rcases vv with vv|vv <;> omega
      unfold s at bound
      linarith only [bound,hwr,h,h₁.1,h₁.2,hL,hc,hz,range]
    · linarith only [hy3,hwr,h,h₁.1,h₁.2,hX,hc,hz,range]
    · omega
  · omega
  · omega

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
