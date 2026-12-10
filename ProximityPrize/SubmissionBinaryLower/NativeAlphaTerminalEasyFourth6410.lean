import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalEasyFourthA6410
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

theorem easy4_three_f1_r0
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 1) (hh : 2 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (hres : 18 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 0)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (-10)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ -10 := by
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
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hm, hpb1, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hg, hg1q, hloss, hp, hpeq, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hpb1, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hcr1, hep0, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
  ·
    linarith only [hApos, hDeq, hSeq, hVeq, ha, hdeq, hloss, hpeq, hpv1, hpv2, hres, hsf, hzd, hzz]

theorem easy4_three_f1_r1
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 1) (hh : 2 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (hres : 18 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 1)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (-10)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ -13 := by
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
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hm, hpb1, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hg, hg1q, hloss, hp, hpeq, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hpb1, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hcr1, hep0, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
  ·
    linarith only [hApos, hDeq, hSeq, hVeq, ha, hdeq, hloss, hpeq, hpv1, hpv2, hres, hsf, hzd, hzz]

theorem easy4_three_f1_r2
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 1) (hh : 2 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (hres : 18 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 2)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (-10)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ -12 := by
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
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hm, hpb1, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hg, hg1q, hloss, hp, hpeq, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hpb1, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hcr1, hep0, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
  ·
    linarith only [hApos, hDeq, hSeq, hVeq, ha, hdeq, hloss, hpeq, hpv1, hpv2, hres, hsf, hzd, hzz]

theorem easy4_three_f1_r3
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 1) (hh : 2 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (hres : 18 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 3)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (-10)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ -11 := by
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
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hm, hpb1, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hg, hg1q, hloss, hp, hpeq, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hpb1, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hcr1, hep0, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
  ·
    linarith only [hApos, hDeq, hSeq, hVeq, ha, hdeq, hloss, hpeq, hpv1, hpv2, hres, hsf, hzd, hzz]

theorem easy4_three_f2_r0
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 1) (hh : 2 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (hres : 18 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 0)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (-10)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ -10 := by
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
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hff, hh, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hff, hh, hloss, hm, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hg, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hff, hh, hloss, hpb1, hpeq, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hff, hh, hloss, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hcr1, hep0, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
  ·
    linarith only [hDeq, hSeq, hVeq, ha, hdeq, hdl, he2_lo, hep0, hloss, hm, hpeq, hpv1, hres, hsf, hyd, hzz]

theorem easy4_three_f2_r1
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 1) (hh : 2 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (hres : 18 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 1)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (-10)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ -13 := by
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
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hff, hh, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hff, hh, hloss, hm, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hg, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hff, hh, hloss, hpb1, hpeq, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hff, hh, hloss, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hcr1, hep0, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
  ·
    linarith only [hDeq, hSeq, hVeq, ha, hdeq, hdl, he2_lo, hep0, hloss, hm, hpeq, hpv1, hres, hsf, hyd, hzz]

theorem easy4_three_f2_r2
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 1) (hh : 2 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (hres : 18 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 2)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (-10)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ -12 := by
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
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hff, hh, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hff, hh, hloss, hm, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hg, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hff, hh, hloss, hpb1, hpeq, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hff, hh, hloss, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hcr1, hep0, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
  ·
    linarith only [hDeq, hSeq, hVeq, ha, hdeq, hdl, he2_lo, hep0, hloss, hm, hpeq, hpv1, hres, hsf, hyd, hzz]

theorem easy4_three_f2_r3
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 1) (hh : 2 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (hres : 18 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 3)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (-10)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ -11 := by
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
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hff, hh, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hff, hh, hloss, hm, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, he2_lo, hep0, hg, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hff, hh, hloss, hpb1, hpeq, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hff, hh, hloss, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcf, hcr1, hep0, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hDeq, ha, hact, hcr1, hcr2, hff, hg1q, hh, hq_pos, hsf, hyd, hyy1, hzz]
  ·
    linarith only [hDeq, hSeq, hVeq, ha, hdeq, hdl, he2_lo, hep0, hloss, hm, hpeq, hpv1, hres, hsf, hyd, hzz]

theorem easy4_three_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 1) (hh : 2 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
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
    (hres : 18 ≤ a + zz + 4 * sc)
    (q poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv)) :
    let contact := 4 * poleV + 0 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
    4 * poleV - ((4 * (contact.toNat / 4) : ℕ) : ℤ) ≤ 7 * x - g1 - 2 * (loss - k) + (-10) := by
  intro contact
  set A := 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (-10)
  by_cases hA : A ≤ 0
  · have hnn : (0 : ℤ) ≤ ((4 * (contact.toNat / 4) : ℕ) : ℤ) := by positivity
    linarith only [hA, hnn]
  have hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (-10) := by omega
  set x4 := x / 4
  have hxm : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases hxm with hr | hr | hr | hr
  · have hx4 : x = 4 * x4 + 0 := by omega
    have hf1 := easy4_three_f1_r0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_three_f2_r0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 0 ≤ contact := by
      change A + 0 ≤ 4 * poleV + 0 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 0) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega
  · have hx4 : x = 4 * x4 + 1 := by omega
    have hf1 := easy4_three_f1_r1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_three_f2_r1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 3 ≤ contact := by
      change A + 3 ≤ 4 * poleV + 0 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 3) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega
  · have hx4 : x = 4 * x4 + 2 := by omega
    have hf1 := easy4_three_f1_r2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_three_f2_r2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 2 ≤ contact := by
      change A + 2 ≤ 4 * poleV + 0 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 2) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega
  · have hx4 : x = 4 * x4 + 3 := by omega
    have hf1 := easy4_three_f1_r3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_three_f2_r3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 1 ≤ contact := by
      change A + 1 ≤ 4 * poleV + 0 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 1) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega

theorem easy4_one_f1_r0
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1) ≤ h) (ho : (-1) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -10 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 0)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (10)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ 14 := by
  have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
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
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hg1q, hh, hloss, hpeq, hq_pos, hres, hsc2, hsf, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hg1q, hh, hloss, hpeq, hq_pos, hres, hsc2, hsf, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep1, hff, hg1q, hloss, hm, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hg1q, hh, hloss, hp, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hg1q, hh, hloss, hp, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcf, hcr1, hdeq, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hff, hg1q, hh, hloss, hmcap, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcf, hcr1, hdeq, hep0, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, hcf, hcr1, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hyy1, hzd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hcr1, hep0, hg1q, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hep1, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hcr1, hep0, hg1q, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]

theorem easy4_one_f1_r1
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1) ≤ h) (ho : (-1) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -10 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 1)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (10)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ 11 := by
  have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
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
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hg1q, hh, hloss, hpeq, hq_pos, hres, hsc2, hsf, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hg1q, hh, hloss, hpeq, hq_pos, hres, hsc2, hsf, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep1, hff, hg1q, hloss, hm, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hg1q, hh, hloss, hp, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hg1q, hh, hloss, hp, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, ha, hb0, hcr1, hg1q, hloss, hmcap, hp, hpeq, hq_pos, hsc2, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  by_cases hb1 : Vv ≤ 0
                  ·
                    by_cases hb2 : a ≤ 0
                    ·
                      exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hb1, hb2, hcr1, hdeq, hloss, hp, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
                    · have hb2' : 1 ≤ a := by omega
                      exfalso; linarith only [hApos, hDeq, hSeq, hb2', hcf, hcr1, hloss, hmp, hp, hpb2, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
                  · have hb1' : 1 ≤ Vv := by omega
                    exfalso; linarith only [hApos, hDeq, hVeq, ha, hb1', hcr1, hdeq, hloss, hmcap, hp, hpeq, hpv2, hsc2, hsf, hwr, hzd0, hzz]
              ·
                exfalso; linarith only [hApos, hDeq, ha, hcr1, hdl, hep, hloss, hmcap, hp, hpeq, hpv2, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, ha, hb0, hcr1, hg1q, hloss, hmcap, hp, hpeq, hq_pos, hsc2, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  by_cases hb1 : Vv ≤ 0
                  ·
                    by_cases hb2 : a ≤ 0
                    ·
                      exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hb1, hb2, hcr1, hdeq, hloss, hp, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
                    · have hb2' : 1 ≤ a := by omega
                      exfalso; linarith only [hApos, hDeq, hSeq, hb2', hcf, hcr1, hloss, hmp, hp, hpb2, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
                  · have hb1' : 1 ≤ Vv := by omega
                    exfalso; linarith only [hApos, hDeq, hVeq, ha, hb1', hcr1, hdeq, hloss, hmcap, hp, hpeq, hpv2, hsc2, hsf, hwr, hzd0, hzz]
              ·
                exfalso; linarith only [hApos, hDeq, ha, hcr1, hdl, hep, hloss, hmcap, hp, hpeq, hpv2, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hff, hg1q, hh, hloss, hmcap, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, ha, hb0, hcr1, hg1q, hloss, hmcap, hp, hpeq, hq_pos, hsc2, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  by_cases hb1 : Vv ≤ 0
                  ·
                    by_cases hb2 : pb ≤ 0
                    ·
                      by_cases hb3 : a ≤ 0
                      ·
                        exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hb1, hb3, hcr1, hdeq, hloss, hp, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
                      · have hb3' : 1 ≤ a := by omega
                        exfalso; linarith only [hApos, hDeq, hVeq, hb2, hb3', hcf, hcr1, hdeq, hloss, hmp, hp, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd0, hzz]
                    · have hb2' : 1 ≤ pb := by omega
                      exfalso; linarith only [hApos, hDeq, hSeq, hb2', hcr1, hep, hh, hloss, hp, hpb2, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
                  · have hb1' : 1 ≤ Vv := by omega
                    exfalso; linarith only [hApos, hDeq, hVeq, ha, hb1', hcr1, hdeq, hloss, hmcap, hp, hpeq, hpv2, hsc2, hsf, hwr, hzd0, hzz]
              ·
                exfalso; linarith only [hApos, hDeq, ha, hcr1, hdl, hep, hh, hloss, hp, hpb1, hpeq, hpv2, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : x4 ≤ (-1)
                ·
                  exfalso; linarith only [hDeq, ha, hb0, hcr1, hg1q, hloss, hmcap, hp, hpeq, hq_pos, hsc2, hsf, hwr, hx4, hzd0, hzz]
                · have hb0' : 0 ≤ x4 := by omega
                  by_cases hb1 : Vv ≤ 0
                  ·
                    by_cases hb2 : pb ≤ 0
                    ·
                      by_cases hb3 : a ≤ 0
                      ·
                        exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hb1, hb3, hcr1, hdeq, hloss, hp, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
                      · have hb3' : 1 ≤ a := by omega
                        exfalso; linarith only [hApos, hDeq, hVeq, hb2, hb3', hcf, hcr1, hdeq, hloss, hmp, hp, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd0, hzz]
                    · have hb2' : 1 ≤ pb := by omega
                      exfalso; linarith only [hApos, hDeq, hSeq, hb2', hcr1, hep, hh, hloss, hp, hpb2, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
                  · have hb1' : 1 ≤ Vv := by omega
                    exfalso; linarith only [hApos, hDeq, hVeq, ha, hb1', hcr1, hdeq, hloss, hmcap, hp, hpeq, hpv2, hsc2, hsf, hwr, hzd0, hzz]
              ·
                exfalso; linarith only [hApos, hDeq, ha, hcr1, hdl, hep, hh, hloss, hp, hpb1, hpeq, hpv2, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, hcf, hcr1, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hyy1, hzd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hcr1, hep0, hg1q, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hep1, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hcr1, hep0, hg1q, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]

theorem easy4_one_f1_r2
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1) ≤ h) (ho : (-1) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -10 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 2)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (10)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ 12 := by
  have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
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
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hg1q, hh, hloss, hpeq, hq_pos, hres, hsc2, hsf, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hg1q, hh, hloss, hpeq, hq_pos, hres, hsc2, hsf, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep1, hff, hg1q, hloss, hm, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hg1q, hh, hloss, hp, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hg1q, hh, hloss, hp, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : Vv ≤ 0
                ·
                  have h_rd : (5 : ℤ) * (-x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv) ≤ (5 : ℤ) * (12) + 4 := by linarith only [hDeq, hSeq, hVeq, hb0, hcf, hcr1, hdeq, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
                  clear * - h_rd; omega
                · have hb0' : 1 ≤ Vv := by omega
                  exfalso; linarith only [hApos, hDeq, hVeq, ha, hb0', hcr1, hdeq, hloss, hmcap, hp, hpeq, hpv2, hsc2, hsf, hwr, hzd0, hzz]
              ·
                exfalso; linarith only [hApos, hDeq, ha, hcr1, hdl, hep, hloss, hmcap, hp, hpeq, hpv2, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : Vv ≤ 0
                ·
                  have h_rd : (5 : ℤ) * (-x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv) ≤ (5 : ℤ) * (12) + 4 := by linarith only [hDeq, hSeq, hVeq, hb0, hcf, hcr1, hdeq, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
                  clear * - h_rd; omega
                · have hb0' : 1 ≤ Vv := by omega
                  exfalso; linarith only [hApos, hDeq, hVeq, ha, hb0', hcr1, hdeq, hloss, hmcap, hp, hpeq, hpv2, hsc2, hsf, hwr, hzd0, hzz]
              ·
                exfalso; linarith only [hApos, hDeq, ha, hcr1, hdl, hep, hloss, hmcap, hp, hpeq, hpv2, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hff, hg1q, hh, hloss, hmcap, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            · rcases hep with hep | hep
              ·
                by_cases hb0 : Vv ≤ 0
                ·
                  have h_rd : (22 : ℤ) * (-x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv) ≤ (22 : ℤ) * (12) + 19 := by linarith only [hDeq, hSeq, hVeq, hb0, hcf, hcr1, hdeq, hep, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
                  clear * - h_rd; omega
                · have hb0' : 1 ≤ Vv := by omega
                  exfalso; linarith only [hApos, hDeq, hVeq, ha, hb0', hcr1, hdeq, hloss, hmcap, hp, hpeq, hpv2, hsc2, hsf, hwr, hzd0, hzz]
              ·
                exfalso; linarith only [hApos, hDeq, ha, hcr1, hdl, hep, hh, hloss, hp, hpb1, hpeq, hpv2, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : Vv ≤ 0
                ·
                  have h_rd : (22 : ℤ) * (-x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv) ≤ (22 : ℤ) * (12) + 19 := by linarith only [hDeq, hSeq, hVeq, hb0, hcf, hcr1, hdeq, hep, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
                  clear * - h_rd; omega
                · have hb0' : 1 ≤ Vv := by omega
                  exfalso; linarith only [hApos, hDeq, hVeq, ha, hb0', hcr1, hdeq, hloss, hmcap, hp, hpeq, hpv2, hsc2, hsf, hwr, hzd0, hzz]
              ·
                exfalso; linarith only [hApos, hDeq, ha, hcr1, hdl, hep, hh, hloss, hp, hpb1, hpeq, hpv2, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, hcf, hcr1, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hyy1, hzd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hcr1, hep0, hg1q, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hep1, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hcr1, hep0, hg1q, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]

theorem easy4_one_f1_r3
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1) ≤ h) (ho : (-1) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -10 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 3)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (10)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ 13 := by
  have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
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
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hg1q, hh, hloss, hpeq, hq_pos, hres, hsc2, hsf, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hg1q, hh, hloss, hpeq, hq_pos, hres, hsc2, hsf, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep1, hff, hg1q, hloss, hm, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hg1q, hh, hloss, hp, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hg1q, hh, hloss, hp, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            have h_rd : (8 : ℤ) * (-x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv) ≤ (8 : ℤ) * (13) + 1 := by linarith only [hDeq, hSeq, hVeq, hcf, hcr1, hdeq, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            clear * - h_rd; omega
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hff, hg1q, hh, hloss, hmcap, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            have h_rd : (8 : ℤ) * (-x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv) ≤ (8 : ℤ) * (13) + 1 := by linarith only [hDeq, hSeq, hVeq, hcf, hcr1, hdeq, hep0, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            clear * - h_rd; omega
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, hcf, hcr1, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hyy1, hzd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hcr1, hep0, hg1q, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hep1, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hcr1, hep0, hg1q, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]

theorem easy4_one_f2_r0
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1) ≤ h) (ho : (-1) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -10 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 0)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (10)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ 14 := by
  have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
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
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, hcf, hcr1, hdeq, hff, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, hm, ho, hpb2, hpb_pos, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep1, hff, hg1q, hloss, hm, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hh, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, hcf, hcr1, hdeq, hep0, hff, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, ho, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcf, hcr1, hdeq, hff, hg1q, hh, hloss, hmp, hp, hpb2, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hff, hg1q, hh, hloss, hmcap, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hg1q, hh, hloss, hmp, hp, hpb2, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hP, hSeq, hVeq, hcf, hcr1, hdeq, hdl, hff, hg, hloss, hpb1, hpeq, hpv1, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hVeq, hdeq, hdl, hep0, hff, hh, hm, hpv1, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hm, hpb2, hpb_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hep1, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hpb1, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]

theorem easy4_one_f2_r1
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1) ≤ h) (ho : (-1) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -10 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 1)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (10)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ 11 := by
  have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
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
            ·
              have h_rd : (8 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (8 : ℤ) * (11) + 5 := by linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hh, hloss, hpeq, hpv1, hsc2, hsf, hyd, hyy, hzz]
              clear * - h_rd; omega
            · rcases hep with hep | hep
              ·
                by_cases hb0 : Vv ≤ 0
                ·
                  by_cases hb1 : ep ≤ 0
                  ·
                    by_cases hb2 : th ≤ 0
                    ·
                      by_cases hb3 : fw ≤ (-1)
                      ·
                        exfalso; linarith only [hP, hb2, hb3, hcf, hcr1, hloss, hsc2, hsf, hwr, hzd0, hzz]
                      · have hb3' : 0 ≤ fw := by omega
                        have h_rd : (2 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (2 : ℤ) * (11) + 1 := by linarith only [hSeq, hVeq, hb0, hb2, hb3', hcr1, hdeq, hdl, hep, hloss, hm, ho, hpeq, hsf, hwr, hyd, hzd0, hzz]
                        clear * - h_rd; omega
                    · have hb2' : 1 ≤ th := by omega
                      linarith only [hDeq, hSeq, hVeq, ha, hb1, hb2', hcr1, hdeq, hff, hloss, hpb1, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
                  · have hb1' : 1 ≤ ep := by omega
                    linarith only [hDeq, hSeq, hVeq, ha, hb1', hcr1, hdeq, hep, hff, hloss, hpb1, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
                · have hb0' : 1 ≤ Vv := by omega
                  linarith only [hDeq, hSeq, hVeq, ha, hb0', hcr1, hdeq, hff, hh, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep, hff, hh, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            ·
              have h_rd : (8 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (8 : ℤ) * (11) + 5 := by linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hh, hloss, hpeq, hpv1, hsc2, hsf, hyd, hyy, hzz]
              clear * - h_rd; omega
            · rcases hep with hep | hep
              ·
                by_cases hb0 : Vv ≤ 0
                ·
                  by_cases hb1 : pb ≤ 0
                  ·
                    by_cases hb2 : ep ≤ 0
                    ·
                      by_cases hb3 : th ≤ 0
                      ·
                        by_cases hb4 : fw ≤ (-1)
                        ·
                          exfalso; linarith only [hP, hb3, hb4, hcf, hcr1, hloss, hsc2, hsf, hwr, hzd0, hzz]
                        · have hb4' : 0 ≤ fw := by omega
                          have h_rd : (2 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (2 : ℤ) * (11) + 1 := by linarith only [hSeq, hVeq, hb0, hb3, hb4', hcr1, hdeq, hdl, hep, hloss, hm, ho, hpeq, hsf, hwr, hyd, hzd0, hzz]
                          clear * - h_rd; omega
                      · have hb3' : 1 ≤ th := by omega
                        linarith only [hDeq, hSeq, hVeq, ha, hb1, hb2, hb3', hcr1, hdeq, hff, hloss, hpb2, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
                    · have hb2' : 1 ≤ ep := by omega
                      linarith only [hDeq, hSeq, hVeq, ha, hb1, hb2', hcr1, hdeq, hep, hff, hloss, hpb2, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
                  · have hb1' : 1 ≤ pb := by omega
                    linarith only [hDeq, hSeq, hVeq, hb1', hcr1, hdeq, hep, hh, hloss, hm, ho, hpb2, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
                · have hb0' : 1 ≤ Vv := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, hloss, hm, hmcap, ho, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep, hloss, hm, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, hm, ho, hpb2, hpb_pos, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep1, hff, hg1q, hloss, hm, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            ·
              have h_rd : (5 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (5 : ℤ) * (11) + 2 := by linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hloss, hp, hpb1, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy, hzd0, hzz]
              clear * - h_rd; omega
            · rcases hep with hep | hep
              ·
                by_cases hb0 : Vv ≤ 0
                ·
                  by_cases hb1 : ep ≤ 0
                  ·
                    by_cases hb2 : fw ≤ (-1)
                    ·
                      exfalso; linarith only [hP, hb1, hb2, hcf, hcr1, hep, hloss, hsc1, hsc2, hsf, hwr, hzd0, hzz]
                    · have hb2' : 0 ≤ fw := by omega
                      have h_rd : (2 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (2 : ℤ) * (11) + 1 := by linarith only [hSeq, hVeq, hb0, hb2', hcr1, hdeq, hdl, hep, hloss, hm, ho, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
                      clear * - h_rd; omega
                  · have hb1' : 1 ≤ ep := by omega
                    linarith only [hDeq, hSeq, hVeq, ha, hb1', hcr1, hdeq, hep, hff, hloss, hp, hpb1, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
                · have hb0' : 1 ≤ Vv := by omega
                  linarith only [hDeq, hSeq, hVeq, ha, hb0', hcr1, hdeq, hff, hh, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep, hff, hloss, hp, hpb1, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            ·
              have h_rd : (6 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (6 : ℤ) * (11) + 5 := by linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hh, hloss, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
              clear * - h_rd; omega
            · rcases hep with hep | hep
              ·
                by_cases hb0 : Vv ≤ 0
                ·
                  by_cases hb1 : ep ≤ 0
                  ·
                    by_cases hb2 : fw ≤ (-1)
                    ·
                      exfalso; linarith only [hP, hb1, hb2, hcf, hcr1, hep, hloss, hsc1, hsc2, hsf, hwr, hzd0, hzz]
                    · have hb2' : 0 ≤ fw := by omega
                      have h_rd : (2 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (2 : ℤ) * (11) + 1 := by linarith only [hSeq, hVeq, hb0, hb2', hcr1, hdeq, hdl, hep, hloss, hm, ho, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
                      clear * - h_rd; omega
                  · have hb1' : 1 ≤ ep := by omega
                    linarith only [hDeq, hSeq, hVeq, hb1', hcr1, hdeq, hep, hloss, ho, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
                · have hb0' : 1 ≤ Vv := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, hloss, hm, hmcap, ho, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep, hloss, ho, hp, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, ho, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcf, hcr1, hdeq, hff, hg1q, hh, hloss, hmp, hp, hpb2, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hff, hg1q, hh, hloss, hmcap, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hg1q, hh, hloss, hmp, hp, hpb2, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            have h_rd : (2 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (2 : ℤ) * (11) + 1 := by linarith only [hP, hSeq, hVeq, hcf, hcr1, hdeq, hdl, hff, hg, hloss, hpb1, hpeq, hpv1, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
            clear * - h_rd; omega
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            have h_rd : (4 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (4 : ℤ) * (11) + 3 := by linarith only [hVeq, hdeq, hdl, hep0, hff, hh, hm, hpv1, hres, hsc2, hsf, hyd, hyy1, hzz]
            clear * - h_rd; omega
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            have h_rd : (4 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (4 : ℤ) * (11) + 3 := by linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hm, hpb2, hpb_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
            clear * - h_rd; omega
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hep1, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hpb1, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]

theorem easy4_one_f2_r2
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1) ≤ h) (ho : (-1) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -10 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 2)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (10)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ 12 := by
  have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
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
            ·
              linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hh, hloss, hpeq, hpv1, hsc2, hsf, hyd, hyy, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : Vv ≤ 0
                ·
                  have h_rd : (37 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (37 : ℤ) * (12) + 36 := by linarith only [hDeq, hP, hSeq, hVeq, hb0, hcf, hcr1, hdeq, hep, hff, hloss, hpb1, hpeq, hres, hsc1, hsc2, hsf, hwr, hyd, hyy, hzd0, hzz]
                  clear * - h_rd; omega
                · have hb0' : 1 ≤ Vv := by omega
                  linarith only [hDeq, hSeq, hVeq, ha, hb0', hcr1, hdeq, hff, hh, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep, hff, hh, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            ·
              linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hh, hloss, hpeq, hpv1, hsc2, hsf, hyd, hyy, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : Vv ≤ 0
                ·
                  by_cases hb1 : pb ≤ 0
                  ·
                    have h_rd : (37 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (37 : ℤ) * (12) + 36 := by linarith only [hDeq, hP, hSeq, hVeq, hb0, hb1, hcf, hcr1, hdeq, hep, hff, hloss, hpb2, hpeq, hres, hsc1, hsc2, hsf, hwr, hyd, hyy, hzd0, hzz]
                    clear * - h_rd; omega
                  · have hb1' : 1 ≤ pb := by omega
                    linarith only [hDeq, hSeq, hVeq, hb1', hcr1, hdeq, hep, hh, hloss, hm, ho, hpb2, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
                · have hb0' : 1 ≤ Vv := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, hloss, hm, hmcap, ho, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep, hloss, hm, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, hm, ho, hpb2, hpb_pos, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep1, hff, hg1q, hloss, hm, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            ·
              linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hloss, hp, hpb1, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy, hzd0, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : Vv ≤ 0
                ·
                  by_cases hb1 : ep ≤ 0
                  ·
                    have h_rd : (4 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (4 : ℤ) * (12) + 3 := by linarith only [hDeq, hP, hSeq, hVeq, hb0, hb1, hcf, hcr1, hdeq, hep, hff, hh, hloss, hpeq, hres, hsc1, hsf, hwr, hyd, hyy, hzd0, hzz]
                    clear * - h_rd; omega
                  · have hb1' : 1 ≤ ep := by omega
                    linarith only [hDeq, hSeq, hVeq, ha, hb1', hcr1, hdeq, hep, hff, hloss, hp, hpb1, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
                · have hb0' : 1 ≤ Vv := by omega
                  linarith only [hDeq, hSeq, hVeq, ha, hb0', hcr1, hdeq, hff, hh, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep, hff, hloss, hp, hpb1, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            ·
              linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hh, hloss, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : Vv ≤ 0
                ·
                  by_cases hb1 : ep ≤ 0
                  ·
                    have h_rd : (4 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (4 : ℤ) * (12) + 3 := by linarith only [hDeq, hP, hSeq, hVeq, hb0, hb1, hcf, hcr1, hdeq, hep, hff, hh, hloss, hpeq, hres, hsc1, hsf, hwr, hyd, hyy, hzd0, hzz]
                    clear * - h_rd; omega
                  · have hb1' : 1 ≤ ep := by omega
                    linarith only [hDeq, hSeq, hVeq, hb1', hcr1, hdeq, hep, hloss, ho, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
                · have hb0' : 1 ≤ Vv := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, hloss, hm, hmcap, ho, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep, hloss, ho, hp, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, ho, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcf, hcr1, hdeq, hff, hg1q, hh, hloss, hmp, hp, hpb2, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hff, hg1q, hh, hloss, hmcap, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hg1q, hh, hloss, hmp, hp, hpb2, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hP, hSeq, hVeq, hcf, hcr1, hdeq, hdl, hff, hg, hloss, hpb1, hpeq, hpv1, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hVeq, hdeq, hdl, hep0, hff, hh, hm, hpv1, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hm, hpb2, hpb_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hep1, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hpb1, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]

theorem easy4_one_f2_r3
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1) ≤ h) (ho : (-1) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -10 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 3)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (10)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ 13 := by
  have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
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
            have h_rd : (8 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (8 : ℤ) * (13) + 1 := by linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
            clear * - h_rd; omega
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            have h_rd : (8 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (8 : ℤ) * (13) + 1 := by linarith only [hDeq, hP, hSeq, hVeq, hcf, hcr1, hdeq, hff, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
            clear * - h_rd; omega
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, hm, ho, hpb2, hpb_pos, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep1, hff, hg1q, hloss, hm, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            have h_rd : (8 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (8 : ℤ) * (13) + 1 := by linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hh, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
            clear * - h_rd; omega
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            have h_rd : (8 : ℤ) * (-6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv) ≤ (8 : ℤ) * (13) + 1 := by linarith only [hDeq, hP, hSeq, hVeq, hcf, hcr1, hdeq, hep0, hff, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
            clear * - h_rd; omega
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, ho, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcf, hcr1, hdeq, hff, hg1q, hh, hloss, hmp, hp, hpb2, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hff, hg1q, hh, hloss, hmcap, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hg1q, hh, hloss, hmp, hp, hpb2, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hP, hSeq, hVeq, hcf, hcr1, hdeq, hdl, hff, hg, hloss, hpb1, hpeq, hpv1, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hVeq, hdeq, hdl, hep0, hff, hh, hm, hpv1, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hm, hpb2, hpb_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hep1, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hpb1, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]

theorem easy4_one_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1) ≤ h) (ho : (-1) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -10 ≤ a + zz + 4 * sc)
    (q poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv)) :
    let contact := 4 * poleV + 4 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
    4 * poleV - ((4 * (contact.toNat / 4) : ℕ) : ℤ) ≤ 7 * x - g1 - 2 * (loss - k) + (10) := by
  intro contact
  set A := 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (10)
  by_cases hA : A ≤ 0
  · have hnn : (0 : ℤ) ≤ ((4 * (contact.toNat / 4) : ℕ) : ℤ) := by positivity
    linarith only [hA, hnn]
  have hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (10) := by omega
  set x4 := x / 4
  have hxm : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases hxm with hr | hr | hr | hr
  · have hx4 : x = 4 * x4 + 0 := by omega
    have hf1 := easy4_one_f1_r0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_one_f2_r0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 0 ≤ contact := by
      change A + 0 ≤ 4 * poleV + 4 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 0) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega
  · have hx4 : x = 4 * x4 + 1 := by omega
    have hf1 := easy4_one_f1_r1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_one_f2_r1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 3 ≤ contact := by
      change A + 3 ≤ 4 * poleV + 4 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 3) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega
  · have hx4 : x = 4 * x4 + 2 := by omega
    have hf1 := easy4_one_f1_r2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_one_f2_r2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 2 ≤ contact := by
      change A + 2 ≤ 4 * poleV + 4 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 2) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega
  · have hx4 : x = 4 * x4 + 3 := by omega
    have hf1 := easy4_one_f1_r3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_one_f2_r3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 1 ≤ contact := by
      change A + 1 ≤ 4 * poleV + 4 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 1) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega

theorem easy4_zero_f1_r0
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1) ≤ h) (ho : (-1) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -11 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 0)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (12)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ 14 := by
  have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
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
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hg1q, hh, hloss, hpeq, hq_pos, hres, hsc2, hsf, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hg1q, hh, hloss, hpeq, hpv1, hq_pos, hsc2, hsf, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hff, hg1q, hloss, hm, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hg1q, hloss, hm, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hg1q, hloss, hm, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hg1q, hh, hloss, hp, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hg1q, hh, hloss, hp, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hloss, hmcap, hp, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcf, hcr1, hff, hg1q, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hloss, hmcap, hp, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hcr1, hep0, hg1q, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hdeq, hep1, hff, hg1q, hloss, hm, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hg1q, hh, hloss, hp, hpb2, hpb_pos, hpeq, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcf, hdeq, hloss, hmp, hp, hpb2, hpeq, hpv2, hres, hsc2, hsf, hwr]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]

theorem easy4_zero_f1_r1
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1) ≤ h) (ho : (-1) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -11 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 1)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (12)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ 15 := by
  have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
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
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hg1q, hh, hloss, hpeq, hq_pos, hres, hsc2, hsf, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hg1q, hh, hloss, hpeq, hpv1, hq_pos, hsc2, hsf, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hff, hg1q, hloss, hm, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hg1q, hloss, hm, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hg1q, hloss, hm, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hg1q, hh, hloss, hp, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hg1q, hh, hloss, hp, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hloss, hmcap, hp, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcf, hcr1, hff, hg1q, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hloss, hmcap, hp, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hcr1, hep0, hg1q, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hdeq, hep1, hff, hg1q, hloss, hm, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hg1q, hh, hloss, hp, hpb2, hpb_pos, hpeq, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcf, hdeq, hloss, hmp, hp, hpb2, hpeq, hpv2, hres, hsc2, hsf, hwr]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]

theorem easy4_zero_f1_r2
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1) ≤ h) (ho : (-1) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -11 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 2)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (12)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ 16 := by
  have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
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
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hg1q, hh, hloss, hpeq, hq_pos, hres, hsc2, hsf, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hg1q, hh, hloss, hpeq, hpv1, hq_pos, hsc2, hsf, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hff, hg1q, hloss, hm, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hg1q, hloss, hm, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hg1q, hloss, hm, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hg1q, hh, hloss, hp, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hg1q, hh, hloss, hp, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hloss, hmcap, hp, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcf, hcr1, hff, hg1q, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hloss, hmcap, hp, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hcr1, hep0, hg1q, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hdeq, hep1, hff, hg1q, hloss, hm, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hg1q, hh, hloss, hp, hpb2, hpb_pos, hpeq, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcf, hdeq, hloss, hmp, hp, hpb2, hpeq, hpv2, hres, hsc2, hsf, hwr]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]

theorem easy4_zero_f1_r3
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1) ≤ h) (ho : (-1) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -11 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 3)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (12)) :
    -x - g1 + 2 * loss - 2 * k - zd - a - 2 * sc + Vv ≤ 13 := by
  have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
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
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hg1q, hh, hloss, hpeq, hq_pos, hres, hsc2, hsf, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hg1q, hh, hloss, hpeq, hpv1, hq_pos, hsc2, hsf, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hff, hg1q, hloss, hm, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hg1q, hloss, hm, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hg1q, hloss, hm, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hg1q, hh, hloss, hp, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hg1q, hh, hloss, hp, hpeq, hq_pos, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hApos, hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hh, hloss, hpb2, hpb_pos, hpeq, hpv1, hpv2, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hloss, hmcap, hp, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcf, hcr1, hff, hg1q, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hloss, hmcap, hp, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hdeq, hdl, hep0, hg1q, hloss, hm, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hzd]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hcr1, hep0, hg1q, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hdeq, hep1, hff, hg1q, hloss, hm, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hg1q, hloss, hp, hpeq, hpv1, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep0, hg1q, hh, hloss, hp, hpb2, hpb_pos, hpeq, hq_pos, hres, hsc2, hsf, hwr, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcf, hdeq, hloss, hmp, hp, hpb2, hpeq, hpv2, hres, hsc2, hsf, hwr]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]

theorem easy4_zero_f2_r0
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1) ≤ h) (ho : (-1) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -11 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 0)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (12)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ 14 := by
  have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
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
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hloss, hm, hmcap, ho, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, hm, ho, hpb2, hpb_pos, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hff, hg1q, hloss, hm, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hg1q, hloss, hm, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hg1q, hloss, hm, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hh, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, hcf, hcr1, hdeq, hep0, hff, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, ho, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hloss, hmcap, hp, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcf, hcr1, hff, hg1q, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hloss, hmcap, hp, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hm, hpb1, hpv1, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hVeq, hdeq, hdl, hep0, hff, hh, hm, hpv1, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hm, hpb2, hpb_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hdeq, hep1, hff, hg1q, hloss, hm, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hpb1, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcf, hdeq, hloss, hmp, hp, hpb2, hpeq, hpv2, hres, hsc2, hsf, hwr]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]

theorem easy4_zero_f2_r1
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1) ≤ h) (ho : (-1) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -11 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 1)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (12)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ 15 := by
  have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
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
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hloss, hm, hmcap, ho, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, hm, ho, hpb2, hpb_pos, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hff, hg1q, hloss, hm, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hg1q, hloss, hm, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hg1q, hloss, hm, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hh, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, hcf, hcr1, hdeq, hep0, hff, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, ho, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hloss, hmcap, hp, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcf, hcr1, hff, hg1q, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hloss, hmcap, hp, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hm, hpb1, hpv1, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hVeq, hdeq, hdl, hep0, hff, hh, hm, hpv1, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hm, hpb2, hpb_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hdeq, hep1, hff, hg1q, hloss, hm, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hpb1, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcf, hdeq, hloss, hmp, hp, hpb2, hpeq, hpv2, hres, hsc2, hsf, hwr]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]

theorem easy4_zero_f2_r2
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1) ≤ h) (ho : (-1) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -11 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 2)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (12)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ 16 := by
  have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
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
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep0, hloss, hm, hmcap, ho, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, hm, ho, hpb2, hpb_pos, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hff, hg1q, hloss, hm, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hg1q, hloss, hm, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hg1q, hloss, hm, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hh, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hP, hSeq, hVeq, hcf, hcr1, hdeq, hep0, hff, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, ho, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hloss, hmcap, hp, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcf, hcr1, hff, hg1q, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hloss, hmcap, hp, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hm, hpb1, hpv1, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hVeq, hdeq, hdl, hep0, hff, hh, hm, hpv1, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hm, hpb2, hpb_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hdeq, hep1, hff, hg1q, hloss, hm, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hpb1, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcf, hdeq, hloss, hmp, hp, hpb2, hpeq, hpv2, hres, hsc2, hsf, hwr]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]

theorem easy4_zero_f2_r3
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1) ≤ h) (ho : (-1) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -11 ≤ a + zz + 4 * sc)
    (q x4 poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1) (hx4 : x = 4 * x4 + 3)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (12)) :
    -6 * x + 2 * loss - 2 * k - sc - zz - yd - e2 - Vv ≤ 13 := by
  have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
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
            ·
              linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hh, hloss, hpeq, hpv1, hsc2, hsf, hyd, hyy, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : g ≤ 0
                ·
                  linarith only [hDeq, hP, hSeq, hVeq, hb0, hcf, hcr1, hdeq, hloss, hpeq, hpv1, hsc2, hsf, hyd, hzd0, hzz]
                · have hb0' : 1 ≤ g := by omega
                  linarith only [hDeq, hSeq, hVeq, ha, hb0', hcr1, hdeq, hep, hff, hloss, hpb1, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hdl, hep, hff, hh, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            ·
              linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hdeq, hff, hh, hloss, hpeq, hpv1, hsc2, hsf, hyd, hyy, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : g ≤ 0
                ·
                  linarith only [hDeq, hP, hSeq, hVeq, hb0, hcf, hcr1, hdeq, hloss, hpeq, hpv1, hsc2, hsf, hyd, hzd0, hzz]
                · have hb0' : 1 ≤ g := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, hloss, ho, hpeq, hpv1, hsc2, hsf, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hdl, hep, hloss, hm, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, hm, ho, hpb2, hpb_pos, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hff, hg1q, hloss, hm, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hg1q, hloss, hm, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hff, hg1q, hh, hloss, ho, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hg1q, hloss, hm, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            ·
              linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hloss, hp, hpb1, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy, hzd0, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : g ≤ 0
                ·
                  linarith only [hDeq, hP, hSeq, hVeq, hb0, hcf, hcr1, hdeq, hep, hloss, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd0, hzz]
                · have hb0' : 1 ≤ g := by omega
                  linarith only [hDeq, hSeq, hVeq, ha, hb0', hcr1, hdeq, hep, hff, hloss, hp, hpb1, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, ha, hcr1, hdeq, hep, hff, hloss, hp, hpb1, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hloss, ho, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, ha, hcr1, hcr2, hdl, hff, hg1q, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            rcases hyy with hyy | hyy
            ·
              linarith only [hDeq, hP, hSeq, hVeq, ha, hcf, hcr1, hdeq, hep0, hff, hh, hloss, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hyy, hzd, hzz]
            · rcases hep with hep | hep
              ·
                by_cases hb0 : g ≤ 0
                ·
                  linarith only [hDeq, hP, hSeq, hVeq, hb0, hcf, hcr1, hdeq, hep, hloss, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd0, hzz]
                · have hb0' : 1 ≤ g := by omega
                  linarith only [hDeq, hSeq, hVeq, hb0', hcr1, hdeq, hep, hloss, ho, hp, hpeq, hpv1, hsc2, hsf, hwr, hyd, hzd, hzz]
              ·
                linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep, hloss, ho, hp, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hSeq, hVeq, hcr1, hdeq, hep0, hh, hloss, ho, hpb2, hpb_pos, hpeq, hpv1, hsc1, hsc2, hsf, hwr, hyd, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpl, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hcr2, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hloss, hmcap, hp, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcf, hcr1, hff, hg1q, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcf, hcr1, hcr2, hdl, hep0, hff, hg1q, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hloss, hmcap, hp, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hcr1, hdl, hep0, hff, hg1q, hh, hloss, hmcap, ho, hp, hpeq, hpv2, hq_pos, hres, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hcr1, hcr2, hdl, hep0, hff, hg1q, hh, hloss, ho, hp, hpeq, hpv2, hq_pos, hsf, hwr, hyd, hyy1, hzd0, hzz]
  ·
    rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hm, hpb1, hpv1, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hVeq, hdeq, hdl, hep0, hff, hh, hm, hpv1, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hm, hpb2, hpb_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hdeq, hep1, hff, hg1q, hloss, hm, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hg1q, hloss, hm, hp, hpeq, hpv2, hq_pos, hres, hsc2, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hpb1, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hh, hloss, hp, hpb1, hpeq, hpv2, hq_pos, hres, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hff, hg1q, hloss, hpb1, hpeq, hpl, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            linarith only [hDeq, hVeq, hcr1, hdeq, hdl, hep0, hff, hh, hpv1, hres, hsc1, hsc2, hsf, hwr, hyd, hyy1, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcf, hdeq, hloss, hmp, hp, hpb2, hpeq, hpv2, hres, hsc2, hsf, hwr]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hcr1, hcr2, hdeq, hdl, hep0, hff, hg1q, hloss, hp, hpb1, hpeq, hpv1, hpv2, hq_pos, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
        · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
          rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
          ·
            exfalso; linarith only [hApos, hDeq, hSeq, hVeq, hact, hcr1, hdeq, hloss, hp, hpeq, hpv1, hpv2, hres, hsc2, hsf, hwr, hzd0, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]
          ·
            exfalso; linarith only [hApos, hSeq, hVeq, hact, hcr1, hcr2, hdeq, hff, hg1q, hh, hloss, hpeq, hpv2, hq_pos, hres, hyd, hyy1, hzz]

theorem easy4_zero_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : (-1) ≤ h) (ho : (-1) ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -11 ≤ a + zz + 4 * sc)
    (q poleV : ℤ) (hg1q : g1 = 4 * q) (hq_pos : 1 ≤ q) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv)) :
    let contact := 4 * poleV + 4 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
    4 * poleV - ((4 * (contact.toNat / 4) : ℕ) : ℤ) ≤ 7 * x - g1 - 2 * (loss - k) + (12) := by
  intro contact
  set A := 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (12)
  by_cases hA : A ≤ 0
  · have hnn : (0 : ℤ) ≤ ((4 * (contact.toNat / 4) : ℕ) : ℤ) := by positivity
    linarith only [hA, hnn]
  have hApos : 1 ≤ 4 * poleV - 7 * x + g1 + 2 * (loss - k) - (12) := by omega
  set x4 := x / 4
  have hxm : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases hxm with hr | hr | hr | hr
  · have hx4 : x = 4 * x4 + 0 := by omega
    have hf1 := easy4_zero_f1_r0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_zero_f2_r0 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 2 ≤ contact := by
      change A + 2 ≤ 4 * poleV + 4 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 2) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega
  · have hx4 : x = 4 * x4 + 1 := by omega
    have hf1 := easy4_zero_f1_r1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_zero_f2_r1 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 1 ≤ contact := by
      change A + 1 ≤ 4 * poleV + 4 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 1) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega
  · have hx4 : x = 4 * x4 + 2 := by omega
    have hf1 := easy4_zero_f1_r2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_zero_f2_r2 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 0 ≤ contact := by
      change A + 0 ≤ 4 * poleV + 4 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 0) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega
  · have hx4 : x = 4 * x4 + 3 := by omega
    have hf1 := easy4_zero_f1_r3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hf2 := easy4_zero_f2_r3 a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb ha hh ho hg hg1_0 hyd hzd hP hwp hm hmcap hyy hff hsf hwr hep hdl hsc hpe hmp hpb hcf hcr hpeq hdeq hloss hDeq hVeq hSeq hres q x4 poleV hg1q hq_pos hact hzd0 hzz hx4 hpv hApos
    have hcon : A + 3 ≤ contact := by
      change A + 3 ≤ 4 * poleV + 4 + min (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv)
      rcases le_total (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv) (g1 - x + sc + zz + yd + e2 + Vv) with hm1 | hm1
      · rw [min_eq_left hm1]; linarith only [hf1]
      · rw [min_eq_right hm1]; linarith only [hf2]
    have hdiv4 : (A + 3) % 4 = 0 := by
      clear * - hg1q hdeq hloss hsf hzz hx4; dsimp only [A]; omega
    clear * - hApos hcon hdiv4; dsimp only [A] at *; omega

private theorem hcr_of {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) :
    (n.crossPolynomial = n.firstNumerator + n.secondDenominator ∧
      n.firstNumerator + n.secondDenominator ≤ n.secondNumerator + n.firstDenominator) ∨
    (n.crossPolynomial = n.secondNumerator + n.firstDenominator ∧
      n.secondNumerator + n.firstDenominator ≤ n.firstNumerator + n.secondDenominator) ∨
    (n.firstNumerator + n.secondDenominator = n.secondNumerator + n.firstDenominator ∧
      n.firstNumerator + n.secondDenominator ≤ n.crossPolynomial) := by
  have h1 := data.cross_low
  have h2 := data.cross_upper_first
  have h3 := data.cross_upper_second
  omega

private theorem hep_of (n : TerminalPointNumbers) :
    2 * n.halfPole - n.effectivePole = 0 ∨ 2 * n.halfPole - n.effectivePole = 1 := by
  unfold TerminalPointNumbers.halfPole; omega

private theorem hsc_of {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) :
    (2 * n.effectivePole ≤ n.wronskianOrder ∧ n.shiftedLoss ≤ 2 * k.lowAllowance) ∨
    (n.wronskianOrder ≤ 2 * n.effectivePole ∧
      n.shiftedLoss ≤ 2 * n.effectivePole - n.wronskianOrder + 2 * k.lowAllowance) := by
  have h := data.shift_cap
  rcases le_total (2 * n.effectivePole) n.wronskianOrder with hle | hle
  · left; exact ⟨hle, by rw [max_eq_left (by omega)] at h; omega⟩
  · right; exact ⟨hle, by rw [max_eq_right (by omega)] at h; omega⟩

private theorem hpe_of {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) :
    (n.halfPole ≤ n.wronskianOrder - n.effectivePole ∧
      n.halfPole - k.lowAllowance ≤ n.leading + 2 * n.firstDirection) ∨
    n.wronskianOrder - n.effectivePole - k.lowAllowance - n.leading = 2 * n.firstDirection := by
  by_cases h : n.halfPole > n.wronskianOrder - n.effectivePole
  · exact Or.inr (data.polar_exact h)
  · left
    have hle : n.halfPole ≤ n.wronskianOrder - n.effectivePole := le_of_not_gt h
    have hp := data.polar_lower
    rw [min_eq_left hle] at hp
    exact ⟨hle, hp⟩

private theorem hpb_of {k : TerminalSiteKind} {n : TerminalPointNumbers} :
    let rem := n.wronskianOrder - n.halfPole - n.middle - k.lowAllowance
    (rem ≤ 0 ∧ n.middlePayment k.lowAllowance = 0) ∨
    (0 ≤ rem ∧ 2 * n.middlePayment k.lowAllowance - rem = 0) ∨
    (0 ≤ rem ∧ 2 * n.middlePayment k.lowAllowance - rem = 1) := by
  dsimp only [TerminalPointNumbers.middlePayment]
  set rem := n.wronskianOrder - n.halfPole - n.middle - k.lowAllowance
  rcases le_total rem 0 with hle | hle
  · left; exact ⟨hle, by rw [max_eq_left hle]; decide⟩
  · right
    rw [max_eq_right hle]
    omega

/-- Combined EasyFourth bonus: `12*allow - 2*one - 10*three`. -/
def TerminalSiteKind.easyFourthBonus : TerminalSiteKind → ℤ
  | .three => -10
  | .one => 10
  | .zero => 12
  | _ => 0

theorem TerminalPointRows.combined_easy_fourth_active {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (div4 : n.secondNumerator % 4 = 0)
    (active : 0 < n.secondNumerator - 3 * n.terminalDenominator)
    (posG : 0 < n.secondNumerator) :
    let contact := 4 * n.poleV + 4 * k.lowAllowance +
      min (n.secondDenominator + n.leading + 2 * (n.secondNumerator - 3 * n.terminalDenominator) +
           2 * n.resultantDirection - n.terminalVOrder)
          (n.secondNumerator - n.terminalDenominator + n.resultantDirection + n.finalSource +
           n.firstDenominator + n.secondCoefficient + n.terminalVOrder)
    4 * n.poleV - ((4 * (contact.toNat / 4) : ℕ) : ℤ) ≤
      7 * n.terminalDenominator - n.secondNumerator - 2 * n.signedCost + k.easyFourthBonus := by
  have hsc := hsc_of data
  have hpe := hpe_of data
  have hpb := hpb_of (k := k) (n := n)
  have hg1q : n.secondNumerator = 4 * (n.secondNumerator / 4) := by omega
  have hq_pos : 1 ≤ n.secondNumerator / 4 := by omega
  have hzd0 : n.secondDenominator = 0 := by rcases data.coprime_second with h | h <;> omega
  have hpv : (0 ≤ n.terminalVOrder ∧ n.poleV = 0) ∨ (n.terminalVOrder ≤ -1 ∧ n.poleV = -n.terminalVOrder) := by
    unfold TerminalPointNumbers.poleV
    by_cases h : 0 ≤ n.terminalVOrder
    · exact Or.inl ⟨h, max_eq_left (by omega)⟩
    · exact Or.inr ⟨by omega, max_eq_right (by omega)⟩
  cases k with
  | exterior =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.easyFourthBonus, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := easy4_exterior_int
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (n.secondNumerator / 4) n.poleV hg1q hq_pos (by omega) hzd0 (data.exteriorY1 rfl posG) hpv
    simpa [TerminalPointNumbers.signedCost] using hgoal
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.easyFourthBonus, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := easy4_high_int
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.high_leading rfl) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inl rfl); omega)
      (n.secondNumerator / 4) n.poleV hg1q hq_pos (by omega) hzd0 (by have h := data.originY1 rfl; rw [if_pos posG] at h; exact h) hpv
    simpa [TerminalPointNumbers.signedCost] using hgoal
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.easyFourthBonus, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := easy4_exception_int
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.exception_leading rfl) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega)
      (n.secondNumerator / 4) n.poleV hg1q hq_pos (by omega) hzd0 (by have h := data.originY1 rfl; rw [if_pos posG] at h; exact h) hpv
    simpa [TerminalPointNumbers.signedCost] using hgoal
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.easyFourthBonus, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := easy4_three_int
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.three_leading rfl) (data.three_middle rfl)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.three_resultant rfl; omega)
      (n.secondNumerator / 4) n.poleV hg1q hq_pos (by omega) hzd0 (by have h := data.originY1 rfl; rw [if_pos posG] at h; exact h) hpv
    simpa [TerminalPointNumbers.signedCost] using hgoal
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.easyFourthBonus, mul_one] at hsc hpe hpb ⊢
    have hgoal := easy4_one_int
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.one_resultant rfl; omega)
      (n.secondNumerator / 4) n.poleV hg1q hq_pos (by omega) hzd0 (by have h := data.originY1 rfl; rw [if_pos posG] at h; exact h) hpv
    simpa [TerminalPointNumbers.signedCost] using hgoal
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.easyFourthBonus, mul_one] at hsc hpe hpb ⊢
    have hgoal := easy4_zero_int
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
      data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.zero_resultant rfl; omega)
      (n.secondNumerator / 4) n.poleV hg1q hq_pos (by omega) hzd0 (by have h := data.originY1 rfl; rw [if_pos posG] at h; exact h) hpv
    simpa [TerminalPointNumbers.signedCost] using hgoal

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
