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
    (src3 : v=1 → e=0) (hex : i=0 → e=1 → w≠r)
    (cost : (K-r+w=0 ∧ 0≤L ∧ 0≤X) ∨ H≤4*(K-r+w) ∨
      (4*(K-r+w)= -H ∧ -H≤X+z) ∨ 4*(K-r+w)≤ -2*H) :
    0 ≤ t.score K r w 0 e c L X z v i b 0 a := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  have vcap : e+i+v≤1 := by omega
  have rc : e+2*v ≤ r := by omega
  have wc : w ≤ r+i-e-2*v := by omega
  have nw : -w ≤ K+i-v := by omega
  have hneg : 4*(K-r+w)= -H → H+4*(e-i+v) ≤ 4*r ∧ e-i≤K := by
    intro h
    have hm : (r-H/4-e)%2=0 := by omega
    have lr : H+4*(e-i+v) ≤ 4*r := by omega
    exact ⟨lr, by omega⟩
  have ha2 : 0 ≤ a-a%2 := by omega
  clear src src3 hex hv1 he1 hs hp hw hn hv3 h16 ha
  cases t <;> simp only [Window6436.bound, Window6436.score] at range ⊢
  · rcases cost with h|h|h|h
    · linarith only [hK, hr, hi, bi, hz, so, rc, wc, h.2.1, h.2.2, hc]
    · linarith only [hr, hL, wc, hH, hz, h, bi, hi, hv.1, he.1, hX, hc]
    · obtain ⟨hn1,hn2⟩ := hneg h.1
      linarith only [hK, he.1, h.2, hi, h.1, bi, hL, so, hX, hn1, hc]
    · linarith only [hz, vcap, bi, hX, hH, h, nw, hK, hL, hi, he.1, hc]
  · rcases cost with h|h|h|h
    · linarith only [hi, h.2.1, wc, hz, hv.1, rc, h.2.2, h.1, hc]
    · linarith only [hv.1, hz, hL, rc, range, h, hi, hX, wc, hc]
    · obtain ⟨hn1,hn2⟩ := hneg h.1
      linarith only [h.2, hX, hn1, so, he.2, hL, hi, h.1, b0, hn2, range, hc]
    · linarith only [hi, hz, hL, range, hX, he.2, hv.2, hK, hr, h, hc]
  · have z0 := hsp rfl
    rcases cost with h|h|h|h
    · linarith only [wc, rc, h.1, h.2.2, hv.1, h.2.1, hc]
    · linarith only [h, hL, hX, range, rc, wc, hv.1, hc]
    · obtain ⟨hn1,hn2⟩ := hneg h.1
      linarith only [range, z0, hi, nw, h.2, hv.2, h.1, hL, hK, he.2, hc]
    · linarith only [hL, hr, hX, range, he.2, hK, hv.2, h, hi, hc]
  · rcases cost with h|h|h|h
    · linarith only [h.2.1, hv.1, b0, h.2.2, so, hz, hr, hi, wc, rc, hc, ha2]
    · linarith only [hz, he.1, hX, wc, h, hi, hv.1, hL, hr, hc, ha2]
    · obtain ⟨hn1,hn2⟩ := hneg h.1
      linarith only [hi, h.2, hL, hX, range, b0, h.1, hv.1, so, he.1, hn1, hc, ha2]
    · linarith only [hr, he.2, hK, hX, range, hL, hz, hi, h, hv.2, hc, ha2]
  · rcases cost with h|h|h|h
    · linarith only [he.1, h.2.1, hi, rc, wc, hz, hr, so, b0, h.2.2, hc]
    · linarith only [hr, range, rc, he.1, h, hX, wc, hz, hL, hi, hc]
    · obtain ⟨hn1,hn2⟩ := hneg h.1
      linarith only [h.1, hL, b0, h.2, hK, hv.2, nw, hX, he.2, range, so, hc]
    · linarith only [hv.2, hz, hX, hL, h, hK, range, he.2, hr, hi, hc]

theorem Point6435.far6436 (q : Point6435 K r w e v i a H G c L X)
    (range : t.bound H) (b0 : 0≤b) (bi : b≤i) (so : 4*v-3*i+b≤2*K-w)
    (src : i=1 → e=1) (hz : 0≤z)
    (hG : H ≤ G) (hw : w ≤ r)
    (hcase : 2*G-i ≤ r ∨ 2*G+a ≤ w+r) :
    0 ≤ t.score K r w G e c L X z v i b e a := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  cases t <;> simp only [Window6436.bound, Window6436.score] at range ⊢
  · clear range
    rcases hcase with h|h <;> omega
  · rcases hcase with h|h <;> omega
  · rcases hcase with h|h <;> omega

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
    0 ≤ t.score K r w G e c L X z v i b e a := by
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  obtain ⟨M,hM,hML,hMX,high2,high3⟩ := hN
  have ie : i≤e := by omega
  have er : e+2*v ≤ r := by omega
  have ek : e-i+2*v ≤ K := by omega
  have ha2 : 0 ≤ a-a%2 := by omega
  clear hs he1 hv1 hp src hv3
  cases t <;> simp only [Window6436.bound, Window6436.score] at range ⊢
  · rcases hG with h|h
    · rcases hM with hm|hm
      · linarith only [hL0, he.2, hMX, hv.1, so, hz, h, hi, hkw, hH, hc, b0, hML, hm, ha]
      · rcases le_or_gt M (2*H) with m2|m2
        · linarith only [hc, hz, hX, hv.2, hML, he.2, so, m2, bi, hH, hkw, hi, hm, ha, h]
        obtain ⟨l2,x2⟩ := high2 m2
        rcases le_or_gt M (3*H) with m3|m3
        · linarith only [hv.2, he.2, m3, hz, hH, hc, so, hkw, h, hm, ha, hMX, bi, hML, hi]
        obtain ⟨l3,x3⟩ := high3 m3
        linarith only [hz, l3, so, h, er, hkw, hc, hr, hi, bi, hv.1, x3]
    · rcases hM with hm|hm
      · linarith only [hi, he.2, hMX, h.2, h.1, hL0, hz, b0, hv.1, hH, hkw, so, hm, ha, hML]
      · linarith only [h.1, hkw, hML, hr, hH, hz, hv.1, bi, hi, hMX, so, h.2, er, hm, ha]
  · rcases hG with h|h
    · rcases hM with hm|hm
      · linarith only [hz, hL0, hc, hMX, b0, hv.1, he.2, h, hML, so, range, hkw, hi, hm, ha]
      · rcases le_or_gt M (2*H) with m2|m2
        · linarith only [hc, hi, hm, ha, hML, hz, he.2, hkw, hMX, b0, h, so, range, hv.2, m2]
        obtain ⟨l2,x2⟩ := high2 m2
        rcases le_or_gt M (3*H) with m3|m3
        · linarith only [m3, hi, hkw, range, hML, hc, hm, ha, hv.2, hMX, hz, he.2, h, b0, so]
        obtain ⟨l3,x3⟩ := high3 m3
        linarith only [x3, hz, h, hv.1, l3, hc, ek, er, hkw, hi]
    · rcases hM with hm|hm
      · linarith only [b0, hm, ha, hMX, he.2, range, hML, hv.1, h.1, hz, so, hi, hkw, h.2, hL0]
      · linarith only [hm, ha, h.1, range, hv.1, hkw, hz, he.2, so, er, hML, hMX, b0, h.2, hi]
  · rcases hG with h|h
    · rcases hM with hm|hm
      · linarith only [hv.2, hc, hML, he.1, b0, hkw, so, hv.1, h, hL0, range, hm, ha, hMX]
      · rcases le_or_gt M (2*H) with m2|m2
        · linarith only [hML, hkw, hMX, hv.1, h, he.1, hv.2, hc, b0, so, hm, ha, range, m2]
        obtain ⟨l2,x2⟩ := high2 m2
        rcases le_or_gt M (3*H) with m3|m3
        · linarith only [hc, hv.1, so, h, hv.2, hm, ha, m3, hkw, he.1, hMX, range, b0, hML]
        obtain ⟨l3,x3⟩ := high3 m3
        linarith only [er, hr, hkw, l3, hc, so, x3, he.1, b0, h]
    · rcases hM with hm|hm
      · linarith only [hv.1, h.1, hMX, b0, so, hc, hm, ha, hML, range, hkw, hv.2, hL0, he.1]
      · linarith only [b0, hr, so, hm, ha, hv.2, hMX, hML, hkw, h.2, range, he.1, hv.1, h.1]
  · rcases hG with h|h
    · rcases hM with hm|hm
      · linarith only [hML, hm, ha, so, b0, hc, h, hz, range, hMX, hkw, hv.1, hL0, he.2, hi, ha2]
      · rcases le_or_gt M (2*H) with m2|m2
        · linarith only [hML, b0, hm, ha, so, hMX, hz, h, hi, hc, hv.2, m2, range, hkw, he.2, ha2]
        obtain ⟨l2,x2⟩ := high2 m2
        rcases le_or_gt M (3*H) with m3|m3
        · linarith only [b0, hi, hz, hc, so, hkw, he.2, hv.2, hML, hMX, h, hm, ha, m3, range, ha2]
        obtain ⟨l3,x3⟩ := high3 m3
        linarith only [so, x3, l3, hr, b0, er, hkw, hc, hv.1, hi, hz, h, ha2]
    · rcases hM with hm|hm
      · linarith only [hML, hz, range, h.2, he.2, hm, ha, so, hi, hkw, hv.1, hL0, h.1, b0, hMX, ha2]
      · linarith only [hr, hkw, so, hML, h.1, b0, hi, hMX, er, hm, ha, hv.1, range, h.2, hz, ha2]
  · rcases hG with h|h
    · rcases hM with hm|hm
      · linarith only [hv.2, hc, hm, ha, hMX, range, so, hkw, b0, he.2, hi, hz, hML, h, hL0]
      · rcases le_or_gt M (2*H) with m2|m2
        · linarith only [hi, hc, hkw, so, hML, h, hMX, b0, he.2, m2, hm, ha, range, hz, hv.2]
        obtain ⟨l2,x2⟩ := high2 m2
        rcases le_or_gt M (3*H) with m3|m3
        · linarith only [hz, b0, hi, hkw, hc, hMX, so, h, he.2, range, hv.2, hm, ha, m3, hML]
        obtain ⟨l3,x3⟩ := high3 m3
        linarith only [hr, so, hkw, hc, b0, h, x3, he.1, hz, l3, hi, er]
    · rcases hM with hm|hm
      · linarith only [hi, range, hMX, h.1, hkw, hv.2, hML, hm, ha, hz, h.2, b0, hL0, so, he.2]
      · linarith only [hkw, hv.2, er, range, hm, ha, so, he.1, h.1, b0, h.2, hMX, hML, hz, hi]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
