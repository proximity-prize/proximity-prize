import ProximityPrize.SubmissionBinaryLower.AlphaWallScore6437

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {K r w G e v i a H c L X V b z : ℤ}

theorem Point6435.near37_low_z (q : Point6435 K r w e v i a H G c L X)
    (range : Window6436.low.bound H) (b0 : 0 ≤ b) (bi : b ≤ i) (so : 4*v-3*i+b ≤ 2*K-w)
    (src : i=1 → e=1) (hz : 0 ≤ z)
    (hG : G = H ∨ (G = 2*H ∧ c = G) ∨ (3*H ≤ G ∧ 2*G ≤ 3*c))
    (hkw : K = r-w) (hs3 : 3*w ≤ 2*r+3*i-4*v) (hv3 : v=1 → 2 ≤ r)
    (hL0 : 0 ≤ L) (hX0 : -H ≤ X)
    (hN : ∃ M : ℤ, (4*(a+2*G-w-r) ≤ M ∨ 4*G-2*(r+i) ≤ M) ∧
      M-H ≤ L ∧ M-2*H ≤ X ∧ (4*G-H < M → 4*G ≤ L) ∧ (G≠H → -2*H ≤ V) ∧
      (G=H → ((M ≤ H ∧ -4*H ≤ V) ∨
          (M ≤ 2*H ∧ 2*H ≤ L ∧ 0 ≤ X ∧ -2*H ≤ V) ∨
          (M ≤ 3*H ∧ 2*H ≤ L ∧ H ≤ X ∧ -2*H ≤ V) ∨
          (4*H ≤ L ∧ 3*H ≤ X ∧ 0 ≤ V))))
    (d1 : G=H → 2*H ≤ L ∧ (4*H ≤ L → 6*H ≤ L))
    (hV : V=0) :
    0 ≤ Window6436.low.score37 .z K r w G e c L X V z v i b e := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only [Window6436.bound, Window6436.score37] at range ⊢
  have maxH : H≤256 := by omega
  have hstep : H=16 ∨ 32≤H := by omega
  clear range

  obtain ⟨M,hM,hML,hMX,hhi,hV0,hV1⟩ := hN
  have hre : e ≤ r := by omega
  have hir : i ≤ r := by omega
  have hrv : 2*v ≤ r := by omega
  have civ : i ≤ 1 := by omega
  have cv : v ≤ 1 := by omega
  have hw1 : r=1 → w ≤ i := by omega
  have hf : 0 ≤ 246*K+237*r-94*w-109*e-577*v+398*i := by
    clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1
    by_cases sm : r ≤ 1
    · by_cases rr : r=1
      · have := hw1 rr
        omega
      omega
    by_cases odd : e=1
    · have ge : 3≤r := by omega
      linarith only [ge,odd,hkw,hs3,b0,bi,hi,hv.1,hv.2]
    have even : e=0 := by omega
    linarith only [sm,even,hkw,hs3,b0,bi,hi,hv.1,hv.2]
  rcases hG with h|h|h
  · have hd := hV1 h
    have hn := d1 h
    rcases hd with u|u|u|u
    · rcases hM with hm|hm <;>
        linarith only [hm,u.1,u.2,hL0,hX0,hn.1,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hV]
    · rcases hM with hm|hm <;>
        linarith only [hm,u.1,u.2.1,u.2.2.1,u.2.2.2,hn.1,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hV]
    · rcases hM with hm|hm
      · linarith only [hm,u.1,u.2.1,u.2.2.1,u.2.2.2,hn.1,h,ha,hkw,hs3,hc,hH,hz,bi,b0,hi,hv.1,hv.2,he.1,he.2,hV]
      have hR : H ≤ 2*(r+i) := by omega
      have enough : 115*H ≤ 246*K+237*r-94*w-109*e-577*v+398*i := by
        clear * - hkw hs3 hR hstep hH hi hv he hp
        rcases hstep with h16 | big
        · by_cases rr : 9 ≤ r
          · linarith only [rr,h16,hkw,hs3,hv.1,hv.2,hi,he.1,he.2]
          have small : r=7 ∨ r=8 := by omega
          rcases small with small|small <;> by_cases iv : i=0 <;> by_cases vv : v=0 <;> omega
        · linarith only [hR,big,hkw,hs3,hv.1,hv.2,hi,he.1,he.2]
      linarith only [enough,h,hc,u.2.1,u.2.2.1,hz]
    · have hh := hn.2 u.1
      linarith only [hf,h,hc,hz,hh,u.2.1,hH]
  · have vm := hV0 (by omega)
    rcases hM with hm|hm <;> by_cases big : 4*G-H < M
    · have hh := hhi big
      linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,vm,hV,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,hh,big]
    · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,vm,hV,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,big]
    · have hh := hhi big
      linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,vm,hV,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,hh,big]
    · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,vm,hV,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,big]
  · have vm := hV0 (by omega)
    rcases hM with hm|hm <;> by_cases big : 4*G-H < M
    · have hh := hhi big
      linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,vm,hV,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,hh,big]
    · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,vm,hV,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,big]
    · have hh := hhi big
      linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,vm,hV,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,hh,big]
    · linarith only [h.1,h.2,ha,hkw,hs3,hH,hz,hML,hMX,hX0,hL0,vm,hV,bi,b0,hi,hv.1,hv.2,he.1,he.2,hr,hf,hm,hre,hrv,hir,big]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
