import ProximityPrize.SubmissionBinaryLower.AlphaWallScore6438

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.zero38_special_d (q : Point6435 K r w e v i a H 0 c L X)
    (range : Window6438.special.bound H) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=0) (hz : 0 ≤ z)
    (hsp : Window6438.special = .special → z=0)
    (h16 : H%16=0) (hw : w ≤ r+i) (hn : w < 0 → -w ≤ K)
    (hv3 : v=1 → 2 ≤ r ∧ w ≤ 0 ∧ (w < 0 → 1-w ≤ K))
    (cost : (K-r+w=0 ∧ 0≤L ∧ 0≤X ∧ 0≤V) ∨ (K-r+w=0 ∧ 0≤L ∧ 0≤X ∧ H≤z) ∨
      (4*(K-r+w)=H ∧ -2*H≤V) ∨ (4*(K-r+w)=H ∧ H≤z) ∨ 2*H≤4*(K-r+w) ∨
      (4*(K-r+w)= -H ∧ -H≤X) ∨ (4*(K-r+w)= -H ∧ H≤z) ∨ 4*(K-r+w)≤ -2*H)
    (hV : -2*H ≤ V) :
    0 ≤ Window6438.special.score38 .d K r w 0 e c L X V z v i b 0 := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6438.bound, Window6438.score38] at range ⊢
  have z0 := hsp rfl
  clear hsp
  have uv : K-r+w=0 → 0 ≤ 2839*K+1854*r-1253*w-4693*e-5533*v+12459*i-6235*b := by
    intro kt
    have sw : 3*w ≤ 2*r+3*i-4*v := by omega
    have hrv : 2*v ≤ r := by omega
    have hw1 : r=1 → w ≤ i := by omega
    clear * - kt he hi hv hr sw b0 bi hp hrv hw1
    by_cases sm : r ≤ 1
    · by_cases rr : r=1
      · have := hw1 rr
        omega
      omega
    by_cases odd : e=1
    · have ge : 3≤r := by omega
      linarith only [ge,odd,kt,sw,b0,bi,hi,hv.1,hv.2]
    have even : e=0 := by omega
    linarith only [sm,even,kt,sw,b0,bi,hi,hv.1,hv.2]
  have rwv : 2*v-i ≤ r-w := by
    by_cases v1 : v=1
    · have := hv3 v1
      omega
    omega
  have hre : e≤r := by omega
  have rv : 2*v≤r := by omega
  have extra : 2*v-i≤K ∧ v-i≤K+w := by
    by_cases v1 : v=1
    · have := hv3 v1
      by_cases neg : w<0 <;> omega
    by_cases neg : w<0 <;> omega
  have neg : 4*(K-r+w)= -H →
      e-2*i≤K+w ∧ e+v-i≤K := by
    clear * - so hc extra hi hv he b0 bi hp h16 hK src
    intro ht
    have qty : (K+w-e)%2=0 := by omega
    by_cases i1 : i=1
    · have := src i1
      omega
    omega
  rcases cost with h|h|h|h|h|h|h|h
  · linarith only [uv h.1,h.2.1,h.2.2.1,h.2.2.2,hz,hc]
  · linarith only [uv h.1,h.2.1,h.2.2.1,h.2.2.2,hV,hH,hz,hc,z0]
  · linarith only [h,hH,hi,hv.1,hv.2,he.1,he.2,hr,hc,hL,hX,hV,hz,b0,bi,rwv,hre,rv,extra.1,extra.2,so,range,z0]
  · linarith only [h,hH,hi,hv.1,hv.2,he.1,he.2,hr,hc,hL,hX,hV,hz,b0,bi,rwv,hre,rv,extra.1,extra.2,so,range,z0]
  · linarith only [h,hH,hi,hv.1,hv.2,he.1,he.2,hr,hc,hL,hX,hV,hz,b0,bi,rwv,hre,rv,extra.1,extra.2,so,range,z0]
  · have ne := neg h.1
    linarith only [h,hH,hi,hv.1,hv.2,he.1,he.2,hr,hc,hL,hX,hV,hz,b0,bi,rwv,hre,rv,extra.1,extra.2,so,range,z0,ne.1,ne.2]
  · have ne := neg h.1
    linarith only [h,hH,hi,hv.1,hv.2,he.1,he.2,hr,hc,hL,hX,hV,hz,b0,bi,rwv,hre,rv,extra.1,extra.2,so,range,z0,ne.1,ne.2]
  · linarith only [h,hH,hi,hv.1,hv.2,he.1,he.2,hr,hc,hL,hX,hV,hz,b0,bi,rwv,hre,rv,extra.1,extra.2,so,range,z0]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
