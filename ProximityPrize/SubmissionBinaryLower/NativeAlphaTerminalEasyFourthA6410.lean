import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

theorem easy4_exterior_f1_r0
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 0) (hx4 : x = 4 * x4 + 0)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ 0 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hg, hg1q, hloss, ho, hpeq, hpv1, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hg, hg1q, hloss, hm, ho, hpeq, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hg, hg1q, hloss, ho, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hg, hg1q, hloss, ho, hp, hpeq, hpv1, hq_pos, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hg1q, hh, hloss, hp, hpb2, hpb_pos, hpeq, hq_pos, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]

theorem easy4_exterior_f1_r1
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 0) (hx4 : x = 4 * x4 + 1)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ -3 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hg, hg1q, hloss, ho, hpeq, hpv1, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hg, hg1q, hloss, hm, ho, hpeq, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hg, hg1q, hloss, ho, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hg, hg1q, hloss, ho, hp, hpeq, hpv1, hq_pos, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hg1q, hh, hloss, hp, hpb2, hpb_pos, hpeq, hq_pos, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]

theorem easy4_exterior_f1_r2
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 0) (hx4 : x = 4 * x4 + 2)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ -2 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hg, hg1q, hloss, ho, hpeq, hpv1, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hg, hg1q, hloss, hm, ho, hpeq, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hg, hg1q, hloss, ho, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hg, hg1q, hloss, ho, hp, hpeq, hpv1, hq_pos, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hg1q, hh, hloss, hp, hpb2, hpb_pos, hpeq, hq_pos, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]

theorem easy4_exterior_f1_r3
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 0) (hx4 : x = 4 * x4 + 3)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ -1 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hg, hg1q, hloss, ho, hpeq, hpv1, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hg, hg1q, hloss, hm, ho, hpeq, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hg, hg1q, hloss, ho, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hg, hg1q, hloss, ho, hp, hpeq, hpv1, hq_pos, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hg1q, hh, hloss, hp, hpb2, hpb_pos, hpeq, hq_pos, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]

theorem easy4_exterior_f2_r0
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 0) (hx4 : x = 4 * x4 + 0)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ 0 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hcr1, hdl, hep0, hg, hloss, hm, ho, hpeq, hpv1, hsc2, hsf, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hg, hloss, ho, hpeq, hpv1, hsc2, hsf, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, hm, ho, hpb2, hpb_pos, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hcr1, hdl, hep0, hg, hloss, ho, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hcr1, hdl, hep0, hg, hloss, ho, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, ho, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hloss, hm, ho, hpeq, hpv1, hsc2, hsf, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hloss, hm, ho, hpeq, hpv1, hsc2, hsf, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hloss, hm, ho, hpeq, hpv1, hsc2, hsf, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hloss, ho, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hloss, ho, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hloss, ho, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]

theorem easy4_exterior_f2_r1
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 0) (hx4 : x = 4 * x4 + 1)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ -3 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hm, hmcap, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, ha, hb0', hcr1, hdeq, hep, hff, hloss, hpb1, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hx4, hyd, hyy, hzd0, hzz]
              ·
                linarith only [hDeq, hSeq, ha, hcr1, hdl, hep, hff, hh, hloss, hm, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hm, hmcap, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, ha, hb0', hcr1, hdeq, hep, hff, hloss, hpb1, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hx4, hyd, hyy, hzd0, hzz]
              ·
                linarith only [hDeq, hSeq, hcr1, hdl, hep, hloss, hm, ho, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hm, hmcap, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hdeq, hloss, ho, hpeq, hpv1, hsc2, hsf, hx4, hyd]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep, hloss, hm, ho, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hm, hmcap, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hdeq, hloss, ho, hpeq, hpv1, hsc2, hsf, hx4, hyd]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep, hloss, hm, ho, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, hm, ho, hpb2, hpb_pos, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hmcap, hsc1, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, ha, hb0', hcr1, hdeq, hep, hff, hloss, hp, hpb1, hpeq, hpv1, hsc2, hsf, hwr, hx4, hyd, hyy, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep, hff, hloss, hp, hpb1, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hm, hmcap, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, ha, hb0', hcr1, hdeq, hep, hff, hloss, hp, hpb1, hpeq, hpv1, hsc2, hsf, hwr, hx4, hyd, hyy, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep, hloss, ho, hp, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hm, hmcap, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, hep, hloss, ho, hp, hpeq, hpv1, hsc2, hsf, hwr, hx4, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep, hloss, ho, hp, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hmcap, hsc1, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, hep, hloss, ho, hp, hpeq, hpv1, hsc2, hsf, hwr, hx4, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep, hloss, ho, hp, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, ho, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hVeq, hb0, hdeq, hdl, hep, hm, hpv1, hx4]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, ha, hb0', hcr1, hdeq, hdl, hep, hff, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hx4, hyd, hyy, hzd0, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep, hff, hloss, hm, hpb1, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy, hzd0, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hVeq, hb0, hdeq, hdl, hep, hm, hpv1, hx4]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, ha, hb0', hcr1, hdeq, hdl, hep, hff, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hx4, hyd, hyy, hzd0, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep, hloss, hm, ho, hpeq, hpv1, hsc2, hsf, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hVeq, hb0, hdeq, hdl, hep, hm, hpv1, hx4]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hdeq, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hx4, hyd]
              ·
                linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep, hloss, hm, ho, hpeq, hpv1, hsc2, hsf, hyd]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hVeq, hb0, hdeq, hdl, hep, hm, hpv1, hx4]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hdeq, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hx4, hyd]
              ·
                linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep, hloss, hm, ho, hpeq, hpv1, hsc2, hsf, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hVeq, hb0, hdeq, hdl, hep, hm, hpv1, hx4]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hdeq, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hx4, hyd]
              ·
                linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep, hloss, hm, ho, hpeq, hpv1, hsc2, hsf, hyd]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hVeq, hb0, hdeq, hdl, hep, hm, hpv1, hx4]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hdeq, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hx4, hyd]
              ·
                linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep, hloss, hm, ho, hpeq, hpv1, hsc2, hsf, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hloss, ho, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hloss, ho, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hloss, ho, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]

theorem easy4_exterior_f2_r2
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 0) (hx4 : x = 4 * x4 + 2)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ -2 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hm, hmcap, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, ha, hb0', hcr1, hdeq, hep, hff, hloss, hpb1, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hx4, hyd, hyy, hzd0, hzz]
              ·
                linarith only [hDeq, hSeq, ha, hcr1, hdl, hep, hff, hh, hloss, hm, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hm, hmcap, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, ha, hb0', hcr1, hdeq, hep, hff, hloss, hpb1, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hx4, hyd, hyy, hzd0, hzz]
              ·
                linarith only [hDeq, hSeq, hcr1, hdl, hep, hloss, hm, ho, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hm, hmcap, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hdeq, hloss, ho, hpeq, hpv1, hsc2, hsf, hx4, hyd]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep, hloss, hm, ho, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hm, hmcap, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hdeq, hloss, ho, hpeq, hpv1, hsc2, hsf, hx4, hyd]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep, hloss, hm, ho, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, hm, ho, hpb2, hpb_pos, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hmcap, hsc1, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, ha, hb0', hcr1, hdeq, hep, hff, hloss, hp, hpb1, hpeq, hpv1, hsc2, hsf, hwr, hx4, hyd, hyy, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep, hff, hloss, hp, hpb1, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hm, hmcap, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, ha, hb0', hcr1, hdeq, hep, hff, hloss, hp, hpb1, hpeq, hpv1, hsc2, hsf, hwr, hx4, hyd, hyy, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep, hloss, ho, hp, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hm, hmcap, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, hep, hloss, ho, hp, hpeq, hpv1, hsc2, hsf, hwr, hx4, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep, hloss, ho, hp, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hmcap, hsc1, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, hep, hloss, ho, hp, hpeq, hpv1, hsc2, hsf, hwr, hx4, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep, hloss, ho, hp, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, ho, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            have h_rd : (2 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (2 : ℤ) * (-2) + 1 := by linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hloss, hm, ho, hpeq, hpv1, hsc2, hsf, hyd]
            clear * - h_rd; omega
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            have h_rd : (2 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (2 : ℤ) * (-2) + 1 := by linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hloss, hm, ho, hpeq, hpv1, hsc2, hsf, hyd]
            clear * - h_rd; omega
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            have h_rd : (2 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (2 : ℤ) * (-2) + 1 := by linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hloss, hm, ho, hpeq, hpv1, hsc2, hsf, hyd]
            clear * - h_rd; omega
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hloss, ho, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hloss, ho, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hloss, ho, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]

theorem easy4_exterior_f2_r3
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 0) (hx4 : x = 4 * x4 + 3)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ -1 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hm, hmcap, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, ha, hb0', hcr1, hdeq, hep, hff, hloss, hpb1, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hx4, hyd, hyy, hzd0, hzz]
              ·
                linarith only [hDeq, hSeq, ha, hcr1, hdl, hep, hff, hh, hloss, hm, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hm, hmcap, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, ha, hb0', hcr1, hdeq, hep, hff, hloss, hpb1, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hx4, hyd, hyy, hzd0, hzz]
              ·
                linarith only [hDeq, hSeq, hcr1, hdl, hep, hloss, hm, ho, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hm, hmcap, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hdeq, hloss, ho, hpeq, hpv1, hsc2, hsf, hx4, hyd]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep, hloss, hm, ho, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hm, hmcap, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hdeq, hloss, ho, hpeq, hpv1, hsc2, hsf, hx4, hyd]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep, hloss, hm, ho, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, hm, ho, hpb2, hpb_pos, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv1, hpv2, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, hcr1, hcr2, hdeq, hg1q, ho, hpv1, hpv2, hq_pos, hsc2, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hmcap, hsc1, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, ha, hb0', hcr1, hdeq, hep, hff, hloss, hp, hpb1, hpeq, hpv1, hsc2, hsf, hwr, hx4, hyd, hyy, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep, hff, hloss, hp, hpb1, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hm, hmcap, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, ha, hb0', hcr1, hdeq, hep, hff, hloss, hp, hpb1, hpeq, hpv1, hsc2, hsf, hwr, hx4, hyd, hyy, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep, hloss, ho, hp, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hm, hmcap, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, hep, hloss, ho, hp, hpeq, hpv1, hsc2, hsf, hwr, hx4, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep, hloss, ho, hp, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, hb0, hcr1, hmcap, hsc1, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, hep, hloss, ho, hp, hpeq, hpv1, hsc2, hsf, hwr, hx4, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep, hloss, ho, hp, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, ho, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hloss, hm, ho, hpeq, hpv1, hsc2, hsf, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hloss, hm, ho, hpeq, hpv1, hsc2, hsf, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hloss, hm, ho, hpeq, hpv1, hsc2, hsf, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hloss, ho, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hloss, ho, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hloss, ho, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hVeq, ha, hact, hdeq, hdl, hep0, hloss, hp, hpeq, hpv1, hsc2, hsf, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hg1q, ho, hq_pos, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, hg1q, ho, hq_pos, hsf, hyd, hzz]

theorem easy4_exterior_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (q poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 0)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv)) :
    let contact := 4 * poleV + 0 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
    4 * poleV - ((4 * (contact.toNat / 4) : ℕ) : ℤ) ≤ 7 * x - g1 - 2 * (loss - k) + (0) := by
  intro contact
  set A := 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)
  by_cases hA : A ≤ 0
  · have hnn : (0 : ℤ) ≤ ((4 * (contact.toNat / 4) : ℕ) : ℤ) := by positivity
    linarith only [hA, hnn]
  have hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0) := by omega
  set x4 := x / 4
  have hxm : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases hxm with hr | hr | hr | hr
  · have hx4 : x = 4 * x4 + 0 := by omega
    have hf1 := easy4_exterior_f1_r0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_exterior_f2_r0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 0 ≤ contact := by
      change A + 0 ≤ 4 * poleV + 0 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 0) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega
  · have hx4 : x = 4 * x4 + 1 := by omega
    have hf1 := easy4_exterior_f1_r1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_exterior_f2_r1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 3 ≤ contact := by
      change A + 3 ≤ 4 * poleV + 0 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 3) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega
  · have hx4 : x = 4 * x4 + 2 := by omega
    have hf1 := easy4_exterior_f1_r2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_exterior_f2_r2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 2 ≤ contact := by
      change A + 2 ≤ 4 * poleV + 0 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 2) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega
  · have hx4 : x = 4 * x4 + 3 := by omega
    have hf1 := easy4_exterior_f1_r3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_exterior_f2_r3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 1 ≤ contact := by
      change A + 1 ≤ 4 * poleV + 0 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 1) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega

theorem easy4_high_f1_r0
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 0)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ -2 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hg, hg1q, hloss, hpeq, hq_pos, hres, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hm, hpb1, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, he2_lo, hep0, hg, hg1q, hloss, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hpb1, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                exfalso; clear * - ha hep hp hsf hwr hzz; omega
              ·
                exfalso; linarith only [hApos, hDeq, ha, hcf, hcr1, hdl, hep, hloss, hmp, hp, hpb2, hpeq, hpv2, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hep with hep | hep
              ·
                exfalso; clear * - ha hep hp hsf hwr hzz; omega
              ·
                exfalso; linarith only [hApos, hDeq, ha, hcf, hcr1, hdl, hep, hloss, hmp, hp, hpb2, hpeq, hpv2, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hep0, hff, hloss, hp, hpb1, hpeq, hpv2, hres, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hep0, hff, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
  ·
    linarith only [hApos, hDeq, hSeq, hVeq, ha, hdeq, hloss, hpeq, hpv1, hpv2, hres, hsf, hzd, hzz]

theorem easy4_high_f1_r1
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 1)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ -1 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hg, hg1q, hloss, hpeq, hq_pos, hres, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hm, hpb1, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, he2_lo, hep0, hg, hg1q, hloss, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hpb1, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            have h_rd : (2 : ℤ) * (-x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv) ≤ (2 : ℤ) * (-1) + 1 := by linarith only [hDeq, hSeq, hVeq, ha, hcf, hcr1, hdeq, hdl, hep0, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            clear * - h_rd; omega
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hep0, hff, hloss, hp, hpb1, hpeq, hpv2, hres, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hep0, hff, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
  ·
    linarith only [hApos, hDeq, hSeq, hVeq, ha, hdeq, hloss, hpeq, hpv1, hpv2, hres, hsf, hzd, hzz]

theorem easy4_high_f1_r2
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 2)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ 0 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hg, hg1q, hloss, hpeq, hq_pos, hres, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hm, hpb1, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, he2_lo, hep0, hg, hg1q, hloss, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hpb1, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcf, hcr1, hdeq, hdl, hep0, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hep0, hff, hloss, hp, hpb1, hpeq, hpv2, hres, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hep0, hff, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
  ·
    linarith only [hApos, hDeq, hSeq, hVeq, ha, hdeq, hloss, hpeq, hpv1, hpv2, hres, hsf, hzd, hzz]

theorem easy4_high_f1_r3
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 3)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ -3 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hg, hg1q, hloss, hpeq, hq_pos, hres, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hm, hpb1, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, he2_lo, hep0, hg, hg1q, hloss, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hpb1, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                exfalso; clear * - ha hep hp hsf hwr hzz; omega
              ·
                exfalso; linarith only [hApos, hDeq, ha, hcf, hcr1, hdl, hep, hloss, hmp, hp, hpb2, hpeq, hpv2, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hep with hep | hep
              ·
                exfalso; clear * - ha hep hp hsf hwr hzz; omega
              ·
                exfalso; linarith only [hApos, hDeq, ha, hcf, hcr1, hdl, hep, hloss, hmp, hp, hpb2, hpeq, hpv2, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hep0, hff, hloss, hp, hpb1, hpeq, hpv2, hres, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hep0, hff, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
  ·
    linarith only [hApos, hDeq, hSeq, hVeq, ha, hdeq, hloss, hpeq, hpv1, hpv2, hres, hsf, hzd, hzz]

theorem easy4_high_f2_r0
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 0)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ -2 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            have h_rd : (8 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (8 : ℤ) * (-2) + 5 := by linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hg, hloss, hpeq, hres, hsc2, hsf, hyd, hzd, hzz]
            clear * - h_rd; omega
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hm, hpb1, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hg, hloss, hp, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hpb1, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcf, hcr1, hdeq, hdl, he2_lo, hep0, hg1q, hloss, hmp, hp, hpb2, hpeq, hq_pos, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hep0, hff, hloss, hp, hpb1, hpeq, hpv2, hres, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hep0, hff, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
  ·
    linarith only [hDeq, hSeq, hVeq, ha, hdeq, hdl, he2_lo, hep0, hloss, hm, hpeq, hpv1, hres, hsf, hyd, hzz]

theorem easy4_high_f2_r1
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 1)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ -1 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hg, hloss, hpeq, hres, hsc2, hsf, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hm, hpb1, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hg, hloss, hp, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hpb1, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcf, hcr1, hdeq, hdl, he2_lo, hep0, hg1q, hloss, hmp, hp, hpb2, hpeq, hq_pos, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hep0, hff, hloss, hp, hpb1, hpeq, hpv2, hres, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hep0, hff, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
  ·
    linarith only [hDeq, hSeq, hVeq, ha, hdeq, hdl, he2_lo, hep0, hloss, hm, hpeq, hpv1, hres, hsf, hyd, hzz]

theorem easy4_high_f2_r2
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 2)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ 0 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hg, hloss, hpeq, hres, hsc2, hsf, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hm, hpb1, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hg, hloss, hp, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hpb1, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcf, hcr1, hdeq, hdl, he2_lo, hep0, hg1q, hloss, hmp, hp, hpb2, hpeq, hq_pos, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hep0, hff, hloss, hp, hpb1, hpeq, hpv2, hres, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hep0, hff, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
  ·
    linarith only [hDeq, hSeq, hVeq, ha, hdeq, hdl, he2_lo, hep0, hloss, hm, hpeq, hpv1, hres, hsf, hyd, hzz]

theorem easy4_high_f2_r3
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 3)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ -3 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : kr ≤ 0
                ·
                  by_cases hb1 : fw ≤ (-1)
                  ·
                    exfalso; linarith only [hSeq, ha, hb0, hb1, hdeq, hpeq, hres, hwp, hzz]
                  · have hb1' : 0 ≤ fw := by omega
                    linarith only [hDeq, hSeq, hVeq, hb1', hcr1, hdeq, hdl, he2_lo, hep, hg, hloss, hm, hpeq, hsf, hyd, hzd, hzz]
                · have hb0' : 1 ≤ kr := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, he2_lo, hg, hloss, hpeq, hsc2, hsf, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep, hg, hloss, hm, hpeq, hsc2, hsf, hyd, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : kr ≤ 0
                ·
                  by_cases hb1 : fw ≤ (-1)
                  ·
                    exfalso; linarith only [hSeq, ha, hb0, hb1, hdeq, hpeq, hres, hwp, hzz]
                  · have hb1' : 0 ≤ fw := by omega
                    linarith only [hDeq, hSeq, hVeq, hb1', hcr1, hdeq, hdl, he2_lo, hep, hg, hloss, hm, hpeq, hsf, hyd, hzd, hzz]
                · have hb0' : 1 ≤ kr := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, he2_lo, hg, hloss, hpeq, hsc2, hsf, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep, hg, hloss, hm, hpeq, hsc2, hsf, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hm, hpb1, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hg1q, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : loss ≤ 0
                ·
                  have h_rd : (4 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (4 : ℤ) * (-3) + 3 := by linarith only [hDeq, hSeq, hVeq, hb0, hcr1, hdeq, hdl, he2_lo, hep, hg, hloss, hpeq, hsc1, hsf, hwr, hyd, hzd, hzz]
                  clear * - h_rd; omega
                · have hb0' : 1 ≤ loss := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, he2_lo, hep, hloss, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : loss ≤ 0
                ·
                  have h_rd : (4 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (4 : ℤ) * (-3) + 3 := by linarith only [hDeq, hSeq, hVeq, hb0, hcr1, hdeq, hdl, he2_lo, hep, hg, hloss, hpeq, hsc1, hsf, hwr, hyd, hzd, hzz]
                  clear * - h_rd; omega
                · have hb0' : 1 ≤ loss := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, he2_lo, hep, hloss, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hpb1, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hff, hloss, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, he2_lo, hep0, hg1q, hloss, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcf, hcr1, hdeq, hdl, he2_lo, hep0, hg1q, hloss, hmp, hp, hpb2, hpeq, hq_pos, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hep0, hff, hloss, hp, hpb1, hpeq, hpv2, hres, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, he2_lo, hep0, hff, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcr1, hcr2, hdl, he2_lo, hep0, hg1q, hloss, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hzd0, hzz]
  ·
    linarith only [hDeq, hSeq, hVeq, ha, hdeq, hdl, he2_lo, hep0, hloss, hm, hpeq, hpv1, hres, hsf, hyd, hzz]

theorem easy4_high_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 0) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (q poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv)) :
    let contact := 4 * poleV + 0 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
    4 * poleV - ((4 * (contact.toNat / 4) : ℕ) : ℤ) ≤ 7 * x - g1 - 2 * (loss - k) + (0) := by
  intro contact
  set A := 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)
  by_cases hA : A ≤ 0
  · have hnn : (0 : ℤ) ≤ ((4 * (contact.toNat / 4) : ℕ) : ℤ) := by positivity
    linarith only [hA, hnn]
  have hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0) := by omega
  set x4 := x / 4
  have hxm : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases hxm with hr | hr | hr | hr
  · have hx4 : x = 4 * x4 + 0 := by omega
    have hf1 := easy4_high_f1_r0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_high_f2_r0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 2 ≤ contact := by
      change A + 2 ≤ 4 * poleV + 0 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 2) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega
  · have hx4 : x = 4 * x4 + 1 := by omega
    have hf1 := easy4_high_f1_r1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_high_f2_r1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 1 ≤ contact := by
      change A + 1 ≤ 4 * poleV + 0 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 1) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega
  · have hx4 : x = 4 * x4 + 2 := by omega
    have hf1 := easy4_high_f1_r2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_high_f2_r2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 0 ≤ contact := by
      change A + 0 ≤ 4 * poleV + 0 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 0) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega
  · have hx4 : x = 4 * x4 + 3 := by omega
    have hf1 := easy4_high_f1_r3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_high_f2_r3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 3 ≤ contact := by
      change A + 3 ≤ 4 * poleV + 0 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 3) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega

theorem easy4_exception_f1_r0
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 1 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 0)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ -2 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hg, hg1q, hloss, hpeq, hq_pos, hres, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, he2_lo, hep0, hg, hg1q, hloss, hm, hpeq, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, he2_lo, hep0, hff, hg, hg1q, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hq_pos, hsc2, hwr, hyy0, hzd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hep1, hff, hg1q, hloss, hm, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hyd, hzd0, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, he2_lo, hep0, hg, hg1q, hloss, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hff, hg, hg1q, hloss, hp, hpb1, hpeq, hq_pos, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, he2_lo, hep0, hff, hg1q, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv1, hq_pos, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hcr1, he2_lo, hep0, hff, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hep0, hff, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hact, hcr1, hcr2, hdeq, hdl, hff, hg1q, hpb1, hpv2, hq_pos, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hloss, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hloss, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hff, hloss, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]

theorem easy4_exception_f1_r1
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 1 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 1)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ -1 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hg, hg1q, hloss, hpeq, hq_pos, hres, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, he2_lo, hep0, hg, hg1q, hloss, hm, hpeq, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, he2_lo, hep0, hff, hg, hg1q, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hq_pos, hsc2, hwr, hyy0, hzd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hep1, hff, hg1q, hloss, hm, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hyd, hzd0, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, he2_lo, hep0, hg, hg1q, hloss, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hff, hg, hg1q, hloss, hp, hpb1, hpeq, hq_pos, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, he2_lo, hep0, hff, hg1q, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv1, hq_pos, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hcr1, he2_lo, hep0, hff, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hep0, hff, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hact, hcr1, hcr2, hdeq, hdl, hff, hg1q, hpb1, hpv2, hq_pos, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hloss, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hloss, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hff, hloss, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]

theorem easy4_exception_f1_r2
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 1 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 2)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ 0 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hg, hg1q, hloss, hpeq, hq_pos, hres, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, he2_lo, hep0, hg, hg1q, hloss, hm, hpeq, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, he2_lo, hep0, hff, hg, hg1q, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hq_pos, hsc2, hwr, hyy0, hzd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hep1, hff, hg1q, hloss, hm, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hyd, hzd0, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, he2_lo, hep0, hg, hg1q, hloss, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hff, hg, hg1q, hloss, hp, hpb1, hpeq, hq_pos, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, he2_lo, hep0, hff, hg1q, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv1, hq_pos, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hcr1, he2_lo, hep0, hff, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hep0, hff, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hact, hcr1, hcr2, hdeq, hdl, hff, hg1q, hpb1, hpv2, hq_pos, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hloss, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hloss, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hff, hloss, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]

theorem easy4_exception_f1_r3
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 1 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 3)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ -3 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hg, hg1q, hloss, hpeq, hq_pos, hres, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, he2_lo, hep0, hg, hg1q, hloss, hm, hpeq, hq_pos, hsc2, hsf, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, he2_lo, hep0, hff, hg, hg1q, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hq_pos, hsc2, hwr, hyy0, hzd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hep1, hff, hg1q, hloss, hm, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hyd, hzd0, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, he2_lo, hep0, hg, hg1q, hloss, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hff, hg, hg1q, hloss, hp, hpb1, hpeq, hq_pos, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, he2_lo, hep0, hff, hg1q, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv1, hq_pos, hsc2, hsf, hwr, hyy0, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hcr1, he2_lo, hep0, hff, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hep0, hff, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hact, hcr1, hcr2, hdeq, hdl, hff, hg1q, hpb1, hpv2, hq_pos, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hloss, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hloss, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hff, hloss, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]

theorem easy4_exception_f2_r0
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 1 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 0)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ -2 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : fw ≤ (-1)
                ·
                  linarith only [hDeq, hSeq, hVeq, hb0, hcr1, hdeq, hg, hloss, hpeq, hpv1, hsc2, hsf, hyd, hzd, hzz]
                · have hb0' : 0 ≤ fw := by omega
                  linarith only [hDeq, hSeq, hb0', hcr1, hdl, he2_lo, hep, hg, hloss, hm, hpeq, hpv1, hsf, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep, hg, hloss, hm, hpeq, hsc2, hsf, hyd, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : fw ≤ (-1)
                ·
                  linarith only [hDeq, hSeq, hVeq, hb0, hcr1, hdeq, hg, hloss, hpeq, hpv1, hsc2, hsf, hyd, hzd, hzz]
                · have hb0' : 0 ≤ fw := by omega
                  linarith only [hDeq, hSeq, hb0', hcr1, hdl, he2_lo, hep, hg, hloss, hm, hpeq, hpv1, hsf, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep, hg, hloss, hm, hpeq, hsc2, hsf, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : fw ≤ (-1)
                ·
                  linarith only [hDeq, hSeq, hVeq, hb0, hcr1, hdeq, hg, hloss, hpeq, hpv1, hsc2, hsf, hyd, hzd, hzz]
                · have hb0' : 0 ≤ fw := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, he2_lo, hg, hloss, hpeq, hpv1, hsf, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep, hg, hloss, hm, hpeq, hsc2, hsf, hyd, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : fw ≤ (-1)
                ·
                  linarith only [hDeq, hSeq, hVeq, hb0, hcr1, hdeq, hg, hloss, hpeq, hpv1, hsc2, hsf, hyd, hzd, hzz]
                · have hb0' : 0 ≤ fw := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, he2_lo, hg, hloss, hpeq, hpv1, hsf, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep, hg, hloss, hm, hpeq, hsc2, hsf, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : fw ≤ (-1)
                ·
                  linarith only [hDeq, hSeq, hVeq, hb0, hcr1, hdeq, hg, hloss, hpeq, hpv1, hsc2, hsf, hyd, hzd, hzz]
                · have hb0' : 0 ≤ fw := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, he2_lo, hg, hloss, hpeq, hpv1, hsf, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep, hh, hloss, hm, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : fw ≤ (-1)
                ·
                  linarith only [hDeq, hSeq, hVeq, hb0, hcr1, hdeq, hg, hloss, hpeq, hpv1, hsc2, hsf, hyd, hzd, hzz]
                · have hb0' : 0 ≤ fw := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, he2_lo, hg, hloss, hpeq, hpv1, hsf, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep, hh, hloss, hm, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hep1, hff, hg1q, hloss, hm, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hyd, hzd0, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hg, hloss, hp, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hg, hloss, hp, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, he2_lo, hep0, hh, hloss, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hcr1, he2_lo, hep0, hff, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hep0, hff, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hm, hpb1, hpv1, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hVeq, hdeq, hdl, hep0, hff, hh, hm, hpv1, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hVeq, hdeq, hdl, hep0, hff, hh, hm, hpv1, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hact, hcr1, hcr2, hdeq, hdl, hff, hg1q, hpb1, hpv2, hq_pos, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hff, hloss, hpb1, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hloss, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hloss, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]

theorem easy4_exception_f2_r1
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 1 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 1)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ -1 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            have h_rd : (2 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (2 : ℤ) * (-1) + 1 := by linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hg, hloss, hm, hpeq, hsc2, hsf, hyd, hzd, hzz]
            clear * - h_rd; omega
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            have h_rd : (2 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (2 : ℤ) * (-1) + 1 := by linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hg, hloss, hm, hpeq, hsc2, hsf, hyd, hzd, hzz]
            clear * - h_rd; omega
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            have h_rd : (2 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (2 : ℤ) * (-1) + 1 := by linarith only [hDeq, hSeq, hcr1, hdl, he2_lo, hep0, hg, hloss, hm, hpeq, hpv1, hsc2, hsf, hyd, hzd, hzz]
            clear * - h_rd; omega
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hep1, hff, hg1q, hloss, hm, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hyd, hzd0, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hg, hloss, hp, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hg, hloss, hp, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, he2_lo, hep0, hh, hloss, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hcr1, he2_lo, hep0, hff, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hep0, hff, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hm, hpb1, hpv1, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hVeq, hdeq, hdl, hep0, hff, hh, hm, hpv1, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hVeq, hdeq, hdl, hep0, hff, hh, hm, hpv1, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hact, hcr1, hcr2, hdeq, hdl, hff, hg1q, hpb1, hpv2, hq_pos, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hff, hloss, hpb1, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hloss, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hloss, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]

theorem easy4_exception_f2_r2
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 1 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 2)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ 0 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hg, hloss, hm, hpeq, hsc2, hsf, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hg, hloss, hm, hpeq, hsc2, hsf, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hcr1, hdl, he2_lo, hep0, hg, hloss, hm, hpeq, hpv1, hsc2, hsf, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hep1, hff, hg1q, hloss, hm, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hyd, hzd0, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hg, hloss, hp, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hg, hloss, hp, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, he2_lo, hep0, hh, hloss, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hcr1, he2_lo, hep0, hff, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hep0, hff, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hm, hpb1, hpv1, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hVeq, hdeq, hdl, hep0, hff, hh, hm, hpv1, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hVeq, hdeq, hdl, hep0, hff, hh, hm, hpv1, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hact, hcr1, hcr2, hdeq, hdl, hff, hg1q, hpb1, hpv2, hq_pos, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hff, hloss, hpb1, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hloss, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hloss, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]

theorem easy4_exception_f2_r3
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 1 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 3)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ -3 := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : fw ≤ (-1)
                ·
                  linarith only [hDeq, hSeq, hVeq, hb0, hcr1, hdeq, hg, hloss, hpeq, hpv1, hsc2, hsf, hyd, hzd, hzz]
                · have hb0' : 0 ≤ fw := by omega
                  linarith only [hDeq, hSeq, hb0', hcr1, hdl, he2_lo, hep, hg, hloss, hm, hpeq, hpv1, hsf, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep, hg, hloss, hm, hpeq, hsc2, hsf, hyd, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : fw ≤ (-1)
                ·
                  linarith only [hDeq, hSeq, hVeq, hb0, hcr1, hdeq, hg, hloss, hpeq, hpv1, hsc2, hsf, hyd, hzd, hzz]
                · have hb0' : 0 ≤ fw := by omega
                  linarith only [hDeq, hSeq, hb0', hcr1, hdl, he2_lo, hep, hg, hloss, hm, hpeq, hpv1, hsf, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep, hg, hloss, hm, hpeq, hsc2, hsf, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : fw ≤ (-1)
                ·
                  linarith only [hDeq, hSeq, hVeq, hb0, hcr1, hdeq, hg, hloss, hpeq, hpv1, hsc2, hsf, hyd, hzd, hzz]
                · have hb0' : 0 ≤ fw := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, he2_lo, hg, hloss, hpeq, hpv1, hsf, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep, hg, hloss, hm, hpeq, hsc2, hsf, hyd, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : fw ≤ (-1)
                ·
                  linarith only [hDeq, hSeq, hVeq, hb0, hcr1, hdeq, hg, hloss, hpeq, hpv1, hsc2, hsf, hyd, hzd, hzz]
                · have hb0' : 0 ≤ fw := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, he2_lo, hg, hloss, hpeq, hpv1, hsf, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep, hg, hloss, hm, hpeq, hsc2, hsf, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : fw ≤ (-1)
                ·
                  linarith only [hDeq, hSeq, hVeq, hb0, hcr1, hdeq, hg, hloss, hpeq, hpv1, hsc2, hsf, hyd, hzd, hzz]
                · have hb0' : 0 ≤ fw := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, he2_lo, hg, hloss, hpeq, hpv1, hsf, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep, hh, hloss, hm, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : fw ≤ (-1)
                ·
                  linarith only [hDeq, hSeq, hVeq, hb0, hcr1, hdeq, hg, hloss, hpeq, hpv1, hsc2, hsf, hyd, hzd, hzz]
                · have hb0' : 0 ≤ fw := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, he2_lo, hg, hloss, hpeq, hpv1, hsf, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep, hh, hloss, hm, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hep1, hff, hg1q, hloss, hm, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, he2_lo, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, he2_lo, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hyd, hzd0, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : loss ≤ 0
                ·
                  have h_rd : (4 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (4 : ℤ) * (-3) + 3 := by linarith only [hDeq, hSeq, hVeq, hb0, hcr1, hdeq, hdl, he2_lo, hep, hg, hloss, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
                  clear * - h_rd; omega
                · have hb0' : 1 ≤ loss := by omega
                  linarith only [hDeq, hSeq, hVeq, ha, hb0', hcr1, hdeq, hep, hff, hloss, hp, hpb1, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : loss ≤ 0
                ·
                  have h_rd : (4 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (4 : ℤ) * (-3) + 3 := by linarith only [hDeq, hSeq, hVeq, hb0, hcr1, hdeq, hdl, he2_lo, hep, hg, hloss, hpeq, hsc1, hsf, hwr, hyd, hzd, hzz]
                  clear * - h_rd; omega
                · have hb0' : 1 ≤ loss := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, he2_lo, hep, hloss, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : loss ≤ 0
                ·
                  have h_rd : (4 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (4 : ℤ) * (-3) + 3 := by linarith only [hDeq, hSeq, hVeq, hb0, hcr1, hdeq, hdl, he2_lo, hep, hg, hloss, hpeq, hsc1, hsf, hwr, hyd, hzd, hzz]
                  clear * - h_rd; omega
                · have hb0' : 1 ≤ loss := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, he2_lo, hep, hloss, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : loss ≤ 0
                ·
                  have h_rd : (4 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (4 : ℤ) * (-3) + 3 := by linarith only [hDeq, hSeq, hVeq, hb0, hcr1, hdeq, hdl, he2_lo, hep, hg, hloss, hpeq, hsc1, hsf, hwr, hyd, hzd, hzz]
                  clear * - h_rd; omega
                · have hb0' : 1 ≤ loss := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, he2_lo, hep, hloss, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, he2_lo, hep0, hh, hloss, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, ha, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hcr1, he2_lo, hep0, hff, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hep0, hff, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            have h_rd : (2 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (2 : ℤ) * (-3) + 1 := by linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hm, hpb1, hpv1, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            clear * - h_rd; omega
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            ·
              have h_rd : (4 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (4 : ℤ) * (-3) + 3 := by linarith only [hVeq, hdeq, hdl, hep0, hff, hh, hm, hpv1, hres, hsc2, hsf, hyd, hyy, hzz]
              clear * - h_rd; omega
            · rcases hep with hep | hep
              ·
                by_cases hb0 : g ≤ 0
                ·
                  have h_rd : (2 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (2 : ℤ) * (-3) + 1 := by linarith only [hSeq, hVeq, hb0, hcr1, hdeq, hdl, hep, hloss, hm, hpeq, hpv1, hsc2, hsf, hyd, hzd0, hzz]
                  clear * - h_rd; omega
                · have hb0' : 1 ≤ g := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, he2_lo, hff, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hdeq, hdl, he2_lo, hep, hloss, hm, hpeq, hpv1, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            ·
              have h_rd : (4 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (4 : ℤ) * (-3) + 3 := by linarith only [hVeq, hdeq, hdl, hep0, hff, hh, hm, hpv1, hres, hsc2, hsf, hyd, hyy, hzz]
              clear * - h_rd; omega
            · rcases hep with hep | hep
              ·
                by_cases hb0 : g ≤ 0
                ·
                  have h_rd : (2 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (2 : ℤ) * (-3) + 1 := by linarith only [hSeq, hVeq, hb0, hcr1, hdeq, hdl, hep, hloss, hm, hpeq, hpv1, hsc2, hsf, hyd, hzd0, hzz]
                  clear * - h_rd; omega
                · have hb0' : 1 ≤ g := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, he2_lo, hff, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hdeq, hdl, he2_lo, hep, hloss, hm, hpeq, hpv1, hsc2, hsf, hyd, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hVeq, ha, hact, hcr1, hcr2, hdeq, hdl, hff, hg1q, hpb1, hpv2, hq_pos, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hg1q, hloss, hm, hp, hpeq, hq_pos, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep0, hff, hloss, hpb1, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hloss, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, he2_lo, hep0, hloss, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, hcr2, he2_lo, hg1q, hq_pos, hyd]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, hact, hcr1, he2_lo, hg1q, hq_pos, hyd]
          ·
            exfalso; linarith only [hDeq, hSeq, hVeq, ha, hact, hcr2, hdeq, hloss, hp, hpeq, hpv1, hres, hsc2, hsf, hwr, hzd0, hzz]

theorem easy4_exception_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 1 ≤ a) (hh : 0 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 0) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R) ∨ th - m - a = 2 * R)
    (hmp : g - R - pb ≤ P)
    (hpb : (th - ep - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 0) ∨ (0 ≤ th - ep - h ∧ 2 * pb - (th - ep - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : 0 ≤ a + zz + 4 * sc)
    (q poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv)) :
    let contact := 4 * poleV + 0 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
    4 * poleV - ((4 * (contact.toNat / 4) : ℕ) : ℤ) ≤ 7 * x - g1 - 2 * (loss - k) + (0) := by
  intro contact
  set A := 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0)
  by_cases hA : A ≤ 0
  · have hnn : (0 : ℤ) ≤ ((4 * (contact.toNat / 4) : ℕ) : ℤ) := by positivity
    linarith only [hA, hnn]
  have hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (0) := by omega
  set x4 := x / 4
  have hxm : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases hxm with hr | hr | hr | hr
  · have hx4 : x = 4 * x4 + 0 := by omega
    have hf1 := easy4_exception_f1_r0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_exception_f2_r0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 2 ≤ contact := by
      change A + 2 ≤ 4 * poleV + 0 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 2) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega
  · have hx4 : x = 4 * x4 + 1 := by omega
    have hf1 := easy4_exception_f1_r1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_exception_f2_r1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 1 ≤ contact := by
      change A + 1 ≤ 4 * poleV + 0 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 1) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega
  · have hx4 : x = 4 * x4 + 2 := by omega
    have hf1 := easy4_exception_f1_r2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_exception_f2_r2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 0 ≤ contact := by
      change A + 0 ≤ 4 * poleV + 0 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 0) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega
  · have hx4 : x = 4 * x4 + 3 := by omega
    have hf1 := easy4_exception_f1_r3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_exception_f2_r3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 3 ≤ contact := by
      change A + 3 ≤ 4 * poleV + 0 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 3) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
