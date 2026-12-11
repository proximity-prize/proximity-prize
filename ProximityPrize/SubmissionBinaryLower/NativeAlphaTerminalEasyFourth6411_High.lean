import Mathlib.Tactic
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6411NativePlace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

theorem easy4_6411_high_f1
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
    (q16 poleV : ℤ) (hg1q : g1 = 16 * q16) (hq_pos : 1 ≤ q16) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 8 * poleV - (12 * x - 2 * g1 - 3 * (loss - k) + (0))) :
    (12 * x - 2 * g1 - 3 * (loss - k) + (0)) % 8 ≤ 2 * (0 + (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv)) + (12 * x - 2 * g1 - 3 * (loss - k) + (0)) := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  have hAid : 12 * x - 2 * g1 - 3 * (loss - k) + (0) = 6 * (x - Vv + sc) - 2 * g1 + 3 * zz + (0) := by
    linarith only [hDeq, hSeq, hVeq, hdeq, hloss, hpeq, hsf]
  have hu_mod : (x - Vv + sc) % 4 = 0 ∨ (x - Vv + sc) % 4 = 1 ∨ (x - Vv + sc) % 4 = 2 ∨ (x - Vv + sc) % 4 = 3 := by omega
  rcases hu_mod with hrm | hrm | hrm | hrm
  · have hrem : (12 * x - 2 * g1 - 3 * (loss - k) + (0)) % 8 = 3 := by
      rw [hAid, hg1q, hzz]; omega
    rw [hrem]
    by_contra hbad
    push_neg at hbad
    replace hbad : 2 * (0 + (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv)) + (12 * x - 2 * g1 - 3 * (loss - k) + (0)) ≤ 2 := by omega
    have hu_cases : x - Vv + sc ≤ -8 ∨ x - Vv + sc = -4 ∨ x - Vv + sc = 0 ∨ 4 ≤ x - Vv + sc := by omega
    rcases hu_cases with hu | hu | hu | hu
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl]
          ·
            rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl]
          ·
            rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl]
          ·
            rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl]
          ·
            rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
            ·
              rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
              ·
                by_cases hb1 : x - Vv + sc ≤ 4
                ·
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb1]
                · have hb1 : 5 ≤ x - Vv + sc := by omega
                  by_cases hb2 : Vv ≤ 0
                  ·
                    linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb1, hb2]
                  · have hb2 : 1 ≤ Vv := by omega
                    linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb1, hb2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
  · have hrem : (12 * x - 2 * g1 - 3 * (loss - k) + (0)) % 8 = 1 := by
      rw [hAid, hg1q, hzz]; omega
    rw [hrem]
    by_contra hbad
    push_neg at hbad
    replace hbad : 2 * (0 + (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv)) + (12 * x - 2 * g1 - 3 * (loss - k) + (0)) ≤ 0 := by omega
    have hu_cases : x - Vv + sc ≤ -7 ∨ x - Vv + sc = -3 ∨ x - Vv + sc = 1 ∨ 5 ≤ x - Vv + sc := by omega
    rcases hu_cases with hu | hu | hu | hu
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl]
          ·
            rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl]
          ·
            rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl]
          ·
            rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl]
          ·
            rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
            ·
              rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
  · have hrem : (12 * x - 2 * g1 - 3 * (loss - k) + (0)) % 8 = 7 := by
      rw [hAid, hg1q, hzz]; omega
    rw [hrem]
    by_contra hbad
    push_neg at hbad
    replace hbad : 2 * (0 + (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv)) + (12 * x - 2 * g1 - 3 * (loss - k) + (0)) ≤ 6 := by omega
    have hu_cases : x - Vv + sc ≤ -6 ∨ x - Vv + sc = -2 ∨ x - Vv + sc = 2 ∨ 6 ≤ x - Vv + sc := by omega
    rcases hu_cases with hu | hu | hu | hu
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl]
          ·
            rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl]
          ·
            rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl]
          ·
            rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl]
          ·
            rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
            ·
              rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
              ·
                by_cases hb3 : sc ≤ 0
                ·
                  by_cases hb4 : Vv ≤ 0
                  ·
                    linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb3, hb4]
                  · have hb4 : 1 ≤ Vv := by omega
                    linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb3, hb4]
                · have hb3 : 1 ≤ sc := by omega
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb3]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
  · have hrem : (12 * x - 2 * g1 - 3 * (loss - k) + (0)) % 8 = 5 := by
      rw [hAid, hg1q, hzz]; omega
    rw [hrem]
    by_contra hbad
    push_neg at hbad
    replace hbad : 2 * (0 + (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv)) + (12 * x - 2 * g1 - 3 * (loss - k) + (0)) ≤ 4 := by omega
    have hu_cases : x - Vv + sc ≤ -5 ∨ x - Vv + sc = -1 ∨ x - Vv + sc = 3 ∨ 7 ≤ x - Vv + sc := by omega
    rcases hu_cases with hu | hu | hu | hu
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl]
          ·
            rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl]
          ·
            rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl]
          ·
            rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl]
          ·
            rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
            ·
              rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
              ·
                by_cases hb5 : q16 ≤ 1
                ·
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb5]
                · have hb5 : 2 ≤ q16 := by omega
                  by_cases hb6 : Vv ≤ 0
                  ·
                    linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb5, hb6]
                  · have hb6 : 1 ≤ Vv := by omega
                    linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb5, hb6]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]

theorem easy4_6411_high_f2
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
    (q16 poleV : ℤ) (hg1q : g1 = 16 * q16) (hq_pos : 1 ≤ q16) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 8 * poleV - (12 * x - 2 * g1 - 3 * (loss - k) + (0))) :
    (12 * x - 2 * g1 - 3 * (loss - k) + (0)) % 8 ≤ 2 * (0 + (g1 - x + sc + zz + yd + e2 + Vv)) + (12 * x - 2 * g1 - 3 * (loss - k) + (0)) := by
  have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  have hAid : 12 * x - 2 * g1 - 3 * (loss - k) + (0) = 6 * (x - Vv + sc) - 2 * g1 + 3 * zz + (0) := by
    linarith only [hDeq, hSeq, hVeq, hdeq, hloss, hpeq, hsf]
  have hu_mod : (x - Vv + sc) % 4 = 0 ∨ (x - Vv + sc) % 4 = 1 ∨ (x - Vv + sc) % 4 = 2 ∨ (x - Vv + sc) % 4 = 3 := by omega
  rcases hu_mod with hrm | hrm | hrm | hrm
  · have hrem : (12 * x - 2 * g1 - 3 * (loss - k) + (0)) % 8 = 3 := by
      rw [hAid, hg1q, hzz]; omega
    rw [hrem]
    by_contra hbad
    push_neg at hbad
    replace hbad : 2 * (0 + (g1 - x + sc + zz + yd + e2 + Vv)) + (12 * x - 2 * g1 - 3 * (loss - k) + (0)) ≤ 2 := by omega
    have hu_cases : x - Vv + sc ≤ -8 ∨ x - Vv + sc = -4 ∨ x - Vv + sc = 0 ∨ 4 ≤ x - Vv + sc := by omega
    rcases hu_cases with hu | hu | hu | hu
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl]
          ·
            rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl]
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
    ·
      linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu]
    ·
      linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu]
  · have hrem : (12 * x - 2 * g1 - 3 * (loss - k) + (0)) % 8 = 1 := by
      rw [hAid, hg1q, hzz]; omega
    rw [hrem]
    by_contra hbad
    push_neg at hbad
    replace hbad : 2 * (0 + (g1 - x + sc + zz + yd + e2 + Vv)) + (12 * x - 2 * g1 - 3 * (loss - k) + (0)) ≤ 0 := by omega
    have hu_cases : x - Vv + sc ≤ -7 ∨ x - Vv + sc = -3 ∨ x - Vv + sc = 1 ∨ 5 ≤ x - Vv + sc := by omega
    rcases hu_cases with hu | hu | hu | hu
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
    ·
      linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu]
    ·
      linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu]
  · have hrem : (12 * x - 2 * g1 - 3 * (loss - k) + (0)) % 8 = 7 := by
      rw [hAid, hg1q, hzz]; omega
    rw [hrem]
    by_contra hbad
    push_neg at hbad
    replace hbad : 2 * (0 + (g1 - x + sc + zz + yd + e2 + Vv)) + (12 * x - 2 * g1 - 3 * (loss - k) + (0)) ≤ 6 := by omega
    have hu_cases : x - Vv + sc ≤ -6 ∨ x - Vv + sc = -2 ∨ x - Vv + sc = 2 ∨ 6 ≤ x - Vv + sc := by omega
    rcases hu_cases with hu | hu | hu | hu
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl]
          ·
            rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl]
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
    ·
      linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu]
    ·
      linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu]
  · have hrem : (12 * x - 2 * g1 - 3 * (loss - k) + (0)) % 8 = 5 := by
      rw [hAid, hg1q, hzz]; omega
    rw [hrem]
    by_contra hbad
    push_neg at hbad
    replace hbad : 2 * (0 + (g1 - x + sc + zz + yd + e2 + Vv)) + (12 * x - 2 * g1 - 3 * (loss - k) + (0)) ≤ 4 := by omega
    have hu_cases : x - Vv + sc ≤ -5 ∨ x - Vv + sc = -1 ∨ x - Vv + sc = 3 ∨ 7 ≤ x - Vv + sc := by omega
    rcases hu_cases with hu | hu | hu | hu
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl]
          ·
            rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl]
          ·
            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp]
      ·
        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2]
    ·
      linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu]
    ·
      linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu]

end ProximityPrize.SubmissionBinaryLower.B6411NativePlace
