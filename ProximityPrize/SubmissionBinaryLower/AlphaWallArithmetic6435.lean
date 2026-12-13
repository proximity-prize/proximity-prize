import Mathlib.Tactic.Linarith

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

/-- The shared integer hypotheses for the improved Hasse divisor estimate. -/
structure Point6435 (K r w e v i a H G c L X : ℤ) : Prop where
  hH : 16 ≤ H
  hc : 0 ≤ c
  hL : -H ≤ L
  hX : -2 * H ≤ X
  he : 0 ≤ e ∧ e ≤ 1
  hi : 0 ≤ i
  hv : 0 ≤ v ∧ i + v ≤ 1
  hr : 0 ≤ r
  ha : 0 ≤ a
  hK : -i ≤ K
  hs : 2*w-r-6*i ≤ 4*K
  hv1 : v = 1 → a = 1 ∧ w+4 ≤ 2*K ∧ 1 ≤ r
  he1 : i = 0 → e ≤ r
  hp : (r-e)%2 = 0

variable {K r w e v i a H G c L X : ℤ}

def cost6435 (K r w e v i G c L X : ℤ) :=
  104*K+95*r-57*w-54*G-38*e+15*c+6*L+10*X+260*i-260*v

theorem Point6435.zero (q : Point6435 K r w e v i a H 0 c L X) (z : ℤ)
    (hz : 0 ≤ z) (hw : w ≤ r+i) (hn : w < 0 → -w ≤ K)
    (hv3 : v = 1 → 2 ≤ r ∧ w ≤ 0 ∧ (w < 0 → 1-w ≤ K))
    (hcost : (0 ≤ K-r+w ∧ -104*(K-r+w) ≤ 6*L+10*X) ∨
      (4*(K-r+w) ≤ -H ∧ 64*(K-r+w) ≤ 6*L+10*X+10*z)) :
    0 ≤ cost6435 K r w e v i 0 c L X + 10*z := by
  unfold cost6435
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  rcases hcost with h|h <;> by_cases h3 : v = 1
  · obtain ⟨h1,h2,_⟩ := hv3 h3
    omega
  · by_cases h0 : i = 0
    · have := he1 h0
      omega
    omega
  · obtain ⟨h1,h2,h3n⟩ := hv3 h3
    have := hv1 h3
    by_cases hw0 : w < 0
    · have := h3n hw0
      omega
    omega
  · by_cases hw0 : w < 0
    · have := hn hw0
      omega
    omega

theorem Point6435.far (q : Point6435 K r w e v i a H G c L X)
    (hG : H ≤ G) (hw : w ≤ r)
    (hcase : 2*G-i ≤ r ∨ (2*G+a ≤ w+r ∧ (w ≤ 2*K+3*i ∨ 2*w ≤ r+2*i))) :
    0 ≤ cost6435 K r w e v i G c L X := by
  unfold cost6435
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  by_cases h3 : v = 1
  · have := hv1 h3
    rcases hcase with h|h <;> omega
  rcases hcase with h|h <;> omega

theorem Point6435.near (q : Point6435 K r w e v i a H G c L X)
    (hH2 : H%2=0) (hG : G = H ∨ (2*H ≤ G ∧ 2*G ≤ 3*c)) (hkw : K = r-w)
    (hs3 : 3*w ≤ 2*r+3*i-4*v) (hv3 : v = 1 → 2 ≤ r)
    (hL0 : 0 ≤ L) (hX0 : -H ≤ X)
    (hN : ∃ M : ℤ, (4*(a+2*G-w-r) ≤ M ∨ 4*G-2*(r+i) ≤ M) ∧
      M-H ≤ L ∧ M-2*H ≤ X ∧ (2*H < M → 2*H ≤ L ∧ H ≤ X) ∧
      (3*H < M → 4*H ≤ L ∧ 3*H ≤ X)) :
    0 ≤ cost6435 K r w e v i G c L X := by
  unfold cost6435
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  obtain ⟨M,hM,hML,hMX,high2,high3⟩ := hN
  rcases hG with h|h
  · by_cases big : 3*H ≤ 4*r
    · omega
    by_cases mid : H-2 ≤ 2*r
    · have := high2 (by omega)
      omega
    have hm : 2*r ≤ H-3 := by omega
    have := high3 (by omega)
    by_cases h3 : v = 1
    · have := hv3 h3
      omega
    by_cases h0 : i = 0
    · have := he1 h0
      omega
    omega
  · by_cases big : 3*G ≤ 5*r
    · omega
    have low : 4*G-2*(r+i) ≤ M := by omega
    omega

theorem Point6435.main (q : Point6435 K r w e v i a H G c L X)
    (hmc : G = H ∨ (G = 2*H ∧ c = G) ∨ (3*H ≤ G ∧ 2*G ≤ 3*c))
    (hw : r < w) (hwr : w = 2*G+a-r) (h2r : w ≤ 2*r+i-4*v)
    (h2K : w-3*i ≤ 2*K) (h5 : 5*w ≤ 4*G+4*r-2*e+5*i+2)
    (hodd : i = 0 → w%2 = 1 → w+1 ≤ 2*K)
    (ht : G = H →
      4*(K-r+w) ≤ 3*H ∨
      (4*(K-r+w) = 4*H ∧ 0 ≤ L ∧ -H ≤ X) ∨
      (4*(K-r+w) = 5*H ∧ 0 ≤ X) ∨
      (4*(K-r+w) = 6*H ∧ 0 ≤ L) ∨
      7*H ≤ 4*(K-r+w)) :
    0 ≤ cost6435 K r w e v i G c L X := by
  unfold cost6435
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  let s := 2*K-w+3*i-4*v
  let z := 3*r-2*G
  have hS : 0 ≤ s := by
    unfold s
    by_cases hv' : v = 1
    · have := hv1 hv'
      omega
    omega
  have hsmall : 38*e ≤ 72*s+55*a+44*i+28*v := by
    have hpar : (s-e-a-i)%2=0 := by unfold s; omega
    clear * - hS ha hi hv hpar he
    omega
  have hz1 : a-i+4*v ≤ z := by unfold z; linarith only [h2r,hwr]
  have hz2 : 5*a+2*e-5*i-2 ≤ 3*z := by unfold z; linarith only [h5,hwr]
  have hz3 : 161*a+38*e-260*i+260*v ≤ 120*z := by
    have hz4 : (z-e)%2=0 := by unfold z; omega
    have va : v = 1 → a = 1 := fun h => (hv1 h).1
    clear * - hz1 hz2 hz4 ha hi hv he va
    by_cases h3 : v = 1
    · have := va h3
      omega
    by_cases h3 : 3 ≤ a
    · linarith only [h3,hz2,hi,he.1,show v=0 by omega]
    have av : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    have ev : e = 0 ∨ e = 1 := by omega
    have iv : i = 0 ∨ i = 1 := by omega
    rcases av with av|av|av <;> rcases ev with ev|ev <;> rcases iv with iv|iv <;> omega
  have hrel : 104*K+95*r-57*w-54*G-38*e+15*c+6*L+10*X+260*i-260*v =
      72*s+56*G-40*(K-r+w)+55*a+44*i+28*v-38*e+15*c+6*L+10*X := by
    unfold s
    linarith only [hwr]
  have halt : 104*K+95*r-57*w-54*G-38*e+15*c+6*L+10*X+260*i-260*v =
      104*(K-r+w)+120*z-136*G-161*a-38*e+15*c+6*L+10*X+260*i-260*v := by
    unfold z
    linarith only [hwr]
  unfold s at hS
  rcases hmc with gh|gh|gh
  · rcases ht gh with b|⟨b,l,x⟩|⟨b,x⟩|⟨b,l⟩|b
    · linarith only [hrel,hsmall,gh,b,hL,hX,hc]
    · linarith only [hrel,hsmall,gh,b,l,x,hc,hH]
    · linarith only [hrel,hsmall,gh,b,hL,x,hc]
    · linarith only [halt,hz3,gh,b,l,hX,hc]
    · linarith only [halt,hz3,gh,b,hL,hX,hc,hH]
  · linarith only [hS,hwr,h5,gh.1,gh.2,hH,hL,hX,he.2,hi,hv.2,ha]
  · linarith only [hS,hwr,h5,gh.1,gh.2,hH,hL,hX,he.2,hi,hv.2,ha]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
