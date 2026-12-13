import ProximityPrize.SubmissionBinaryLower.AlphaWallWindow6436

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

variable {K r w e v i a H G c L X b z : ℤ} {t : Window6436}

theorem Point6435.zero6436 (q : Point6435 K r w e v i a H 0 c L X)
    (range : t.bound H) (b0 : 0≤b) (bi : b≤i) (so : 4*v-3*i+b≤2*K-w)
    (src : i=1 → e=0) (hz : 0≤z) (hsp : t=.special → z=0)
    (h16 : H%16=0) (hw : w ≤ r+i) (hn : w < 0 → -w ≤ K)
    (hv3 : v = 1 → 2 ≤ r ∧ w ≤ 0 ∧ (w < 0 → 1-w ≤ K))
    (cost : (K-r+w=0 ∧ 0≤L ∧ 0≤X) ∨ H≤4*(K-r+w) ∨
      (4*(K-r+w)= -H ∧ -H≤X+z) ∨ 4*(K-r+w)≤ -2*H) :
    0 ≤ t.score K r w 0 e c L X z v i b 0 := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  cases t <;> simp only [Window6436.bound, Window6436.score] at range ⊢
  · clear range hsp
    rcases cost with h|h|h|h <;> first | omega | grind (splits := 12) -ring
  · clear hsp
    rcases cost with h|h|h|h <;> first | omega | grind (splits := 12) -ring
  · have z0 := hsp rfl
    clear hsp
    rcases cost with h|h|h|h <;> first | omega | grind (splits := 12) -ring

theorem Point6435.far6436 (q : Point6435 K r w e v i a H G c L X)
    (range : t.bound H) (b0 : 0≤b) (bi : b≤i) (so : 4*v-3*i+b≤2*K-w)
    (src : i=1 → e=1) (hz : 0≤z)
    (hG : H ≤ G) (hw : w ≤ r)
    (hcase : 2*G-i ≤ r ∨ 2*G+a ≤ w+r) :
    0 ≤ t.score K r w G e c L X z v i b e := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  cases t <;> simp only [Window6436.bound, Window6436.score] at range ⊢
  · clear range
    rcases hcase with h|h <;> omega
  · rcases hcase with h|h <;> omega
  · rcases hcase with h|h <;> omega

theorem Point6435.near6436 (q : Point6435 K r w e v i a H G c L X)
    (range : t.bound H) (b0 : 0≤b) (bi : b≤i) (so : 4*v-3*i+b≤2*K-w)
    (src : i=1 → e=1) (hz : 0≤z)
    (hG : G = H ∨ (2*H ≤ G ∧ 2*G ≤ 3*c)) (hkw : K = r-w)
    (hs3 : 3*w ≤ 2*r+3*i-4*v) (hv3 : v = 1 → 2 ≤ r)
    (hL0 : 0 ≤ L) (hX0 : -H ≤ X)
    (hN : ∃ M : ℤ, (4*(a+2*G-w-r) ≤ M ∨ 4*G-2*(r+i) ≤ M) ∧
      M-H ≤ L ∧ M-2*H ≤ X ∧ (2*H < M → 2*H ≤ L ∧ H ≤ X) ∧
      (3*H < M → 4*H ≤ L ∧ 3*H ≤ X)) :
    0 ≤ t.score K r w G e c L X z v i b e := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  obtain ⟨M,hM,hML,hMX,high2,high3⟩ := hN
  have small : r≤1 → w≤1 := by
    intro rh
    omega
  have e2 : r≤2 → e=1 → r=1 := by omega
  clear hs he1 hv1 hK
  cases t <;> simp only [Window6436.bound, Window6436.score] at range ⊢
  · clear range
    rcases hG with h|h <;> rcases hM with h'|h' <;> omega
  · rcases hG with h|h
    · by_cases low : r≤2
      · by_cases odd : e=1
        · have hr1 := e2 low odd
          have := small (by omega)
          have := high3 (by omega)
          omega
        have := high3 (by omega)
        omega
      rcases hM with h'|h' <;> omega
    · rcases hM with h'|h' <;> omega
  · rcases hG with h|h <;> rcases hM with h'|h' <;> omega

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
