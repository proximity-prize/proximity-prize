import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaCost39
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {K r w e v i a H G c L X b : ℤ}

theorem numOpt50 (he:0≤ e ∧ e≤1) (hi:0≤ i) (hv:0≤ v ∧ i+v≤1) (b0:0≤ b) (bi:b≤ i) (ie:i+v≤ e) (va:v=1 → a=1) :
  (v=1 ∧ a=1 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=1 ∧ b=1) ∨
  (v=0 ∧ e=1 ∧ i=1 ∧ b=0) ∨ (v=0 ∧ e=1 ∧ i=0 ∧ b=0) ∨ (v=0 ∧ e=0 ∧ i=0 ∧ b=0) := by
  by_cases vv : v=1
  · have := va vv
    omega
  omega

theorem numA4 (ha:0≤ a) : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ 4≤ a := by omega
theorem numA7 (ha:0≤ a) : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ 7≤ a := by omega

theorem numZero50 (q:Point6435 K r w e v i a H G c L X)
  (hw:w≤ r+i) (gap:e=1 → w< r) (hn:w<0 → -w≤ K) (hv3:v=1 → e=0 ∧ 2≤ r ∧ w≤0 ∧ (w<0 → 1-w≤ K)) :
  (e+2*v≤ r) ∧ (e+2*v-i≤ r-w) ∧ (2*v-i≤ K) ∧ (-i≤ K+w) := by
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    have vre : e+2*v ≤ r := by clear * - hr hp he hv hv3 hi; by_cases h : v=1 <;> omega
    have vrw : e+2*v-i ≤ r-w := by clear * - hi hv hw hv3 gap he; by_cases h : v=1 <;> omega
    have vk : 2*v-i ≤ K := by clear * - hi hK hv hv1 hv3; omega
    have vw : -i ≤ K+w := by clear * - hi hK hn; omega
    exact ⟨vre,vrw,vk,vw⟩

theorem numFar50 (q:Point6435 K r w e v i a H G c L X)
  (b0:0≤ b) (bi:b≤ i) (so:4*v-3*i+b≤2*K-w) (evenH:16∣H) (hG:H≤ G) (hw:w≤ r) (hcase:2*G-i≤ r ∨ 2*G+a≤ w+r) :
  (v≤ a) ∧ (e≤2*K-w+4*i-4*v-b+r-w) ∧ (G≤ r) ∧ (H+e≤ r) := by
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    have va : v≤ a := by
      clear * - hv hi ha hv1
      by_cases v1 : v=1
      · have := (hv1 v1).1
        omega
      omega
    have residual : e≤2*K-w+4*i-4*v-b+r-w := by
      clear * - hw he so hp hi b0 bi
      by_cases iv : i=0 <;> omega
    have rG : G≤ r := by clear * - hw hcase ha hG hH hi hv; omega
    have re : H+e≤ r := by
      clear * - evenH hp he hG rG
      obtain ⟨l,hl⟩ := evenH
      omega
    exact ⟨va,residual,rG,re⟩

theorem numNear50 (q:Point6435 K r w e v i a H G c L X)
  (src:i=1 → e=1) (hs3:3*w≤2*r+3*i-4*v) (hv3:16∣H ∧ (v=1 → 2≤ r ∧ e=1)) :
  (e≤ r) ∧ (i≤ r) ∧ (2*v≤ r) ∧ (r=1 → w≤ i) := by
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    have hre : e ≤ r := by clear * - he hr hp; omega
    have hir : i ≤ r := by clear * - hv hi hr hre src; omega
    have hrv : 2*v ≤ r := by clear * - hv hi hr hv3; omega
    have hw1 : r=1 → w ≤ i := by clear * - hs3 hv; omega
    exact ⟨hre,hir,hrv,hw1⟩

theorem numMain50 (q:Point6435 K r w e v i a H G c L X)
  (b0:0≤ b) (bi:b≤ i) (so:4*v-3*i+b≤2*K-w) (src:i=1 → e=1) (sv:v=1 → e=1) (hwr:w=2*G+a-r) (h2r:w≤2*r+i-4*v) (h5:5*w≤4*G+4*r-2*e+5*i+2) (s y:ℤ) (se:s=2*K-w+3*i-4*v-b) (ye:y=3*r-2*G) :
  (0≤ s) ∧ (a-i+4*v≤ y) ∧ (5*a+2*e-5*i-2≤3*y) ∧ ((y-e)%2=0) ∧ (3*(a-i)+e≤2*y) ∧ (e+b≤ s+a+i) ∧ (v=1 → a=1) ∧ ((s-e-a-i-b)%2=0) ∧ ((y+2*G)%3=0) ∧ (i+v≤ e) := by
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    subst s y
    let s := 2*K-w+3*i-4*v-b
    let y := 3*r-2*G
    have hs0 : 0 ≤ s := by unfold s; linarith
    have hy : a-i+4*v ≤ y := by unfold y; linarith
    have hy' : 5*a+2*e-5*i-2 ≤ 3*y := by unfold y; linarith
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
    have sy : (s-e-a-i-b)%2=0 := by unfold s; clear * - hwr hp; omega
    have yi : (y+2*G)%3=0 := by unfold y; omega
    have ie : i+v≤ e := by
      clear * - he hi hv src sv
      by_cases vv : v=1
      · have := sv vv; omega
      by_cases ii : i=1
      · have := src ii; omega
      omega
    exact ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
