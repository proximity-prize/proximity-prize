import Mathlib.Tactic
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6411NativePlace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

theorem easy4_6411_one_f1
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : -1 ≤ h) (ho : -1 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R + 1) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - 1 - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - 1 - h ∧ 2 * pb - (th - ep - 1 - h) = 0) ∨ (0 ≤ th - ep - 1 - h ∧ 2 * pb - (th - ep - 1 - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -10 ≤ a + zz + 4 * sc)
    (q16 poleV : ℤ) (hg1q : g1 = 16 * q16) (hq_pos : 1 ≤ q16) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 8 * poleV - (12 * x - 2 * g1 - 3 * (loss - k) + (15))) :
    (12 * x - 2 * g1 - 3 * (loss - k) + (15)) % 8 ≤ 2 * (4 + (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv)) + (12 * x - 2 * g1 - 3 * (loss - k) + (15)) := by
  have he2_lo : -1 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  have hAid : 12 * x - 2 * g1 - 3 * (loss - k) + (15) = 6 * (x - Vv + sc) - 2 * g1 + 3 * zz + (15) := by
    linarith only [hDeq, hSeq, hVeq, hdeq, hloss, hpeq, hsf]
  have hu_mod : (x - Vv + sc) % 4 = 0 ∨ (x - Vv + sc) % 4 = 1 ∨ (x - Vv + sc) % 4 = 2 ∨ (x - Vv + sc) % 4 = 3 := by omega
  rcases hu_mod with hrm | hrm | hrm | hrm
  · have hrem : (12 * x - 2 * g1 - 3 * (loss - k) + (15)) % 8 = 2 := by
      rw [hAid, hg1q, hzz]; omega
    rw [hrem]
    by_contra hbad
    push_neg at hbad
    replace hbad : 2 * (4 + (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv)) + (12 * x - 2 * g1 - 3 * (loss - k) + (15)) ≤ 1 := by omega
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
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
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
              rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
              ·
                by_cases hb7 : g1 - 3 * x ≤ 1
                ·
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb7]
                · have hb7 : 2 ≤ g1 - 3 * x := by omega
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb7]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
  · have hrem : (12 * x - 2 * g1 - 3 * (loss - k) + (15)) % 8 = 0 := by
      rw [hAid, hg1q, hzz]; omega
    rw [hrem]
    by_contra hbad
    push_neg at hbad
    replace hbad : 2 * (4 + (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv)) + (12 * x - 2 * g1 - 3 * (loss - k) + (15)) ≤ -1 := by omega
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
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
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
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
  · have hrem : (12 * x - 2 * g1 - 3 * (loss - k) + (15)) % 8 = 6 := by
      rw [hAid, hg1q, hzz]; omega
    rw [hrem]
    by_contra hbad
    push_neg at hbad
    replace hbad : 2 * (4 + (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv)) + (12 * x - 2 * g1 - 3 * (loss - k) + (15)) ≤ 5 := by omega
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
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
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
                by_cases hb8 : sc ≤ -3
                ·
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb8]
                · have hb8 : -2 ≤ sc := by omega
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb8]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
            ·
              rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
              ·
                by_cases hb9 : g ≤ 5
                ·
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb9]
                · have hb9 : 6 ≤ g := by omega
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb9]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
            ·
              rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
              ·
                by_cases hb10 : g ≤ 5
                ·
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb10]
                · have hb10 : 6 ≤ g := by omega
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb10]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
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
                by_cases hb11 : g ≤ 9
                ·
                  by_cases hb12 : sc ≤ -3
                  ·
                    linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb11, hb12]
                  · have hb12 : -2 ≤ sc := by omega
                    linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb11, hb12]
                · have hb11 : 10 ≤ g := by omega
                  by_cases hb13 : x - Vv + sc ≤ 6
                  ·
                    linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb11, hb13]
                  · have hb13 : 7 ≤ x - Vv + sc := by omega
                    by_cases hb14 : e2 ≤ -1
                    ·
                      by_cases hb15 : sc ≤ -3
                      ·
                        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb11, hb13, hb14, hb15]
                      · have hb15 : -2 ≤ sc := by omega
                        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb11, hb13, hb14, hb15]
                    · have hb14 : 0 ≤ e2 := by omega
                      by_cases hb16 : x - Vv + sc ≤ 7
                      ·
                        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb11, hb13, hb14, hb16]
                      · have hb16 : 8 ≤ x - Vv + sc := by omega
                        by_cases hb17 : g1 - 3 * x ≤ 1
                        ·
                          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb11, hb13, hb14, hb16, hb17]
                        · have hb17 : 2 ≤ g1 - 3 * x := by omega
                          by_cases hb18 : Vv ≤ 0
                          ·
                            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb11, hb13, hb14, hb16, hb17, hb18]
                          · have hb18 : 1 ≤ Vv := by omega
                            linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb11, hb13, hb14, hb16, hb17, hb18]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
            ·
              rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
              ·
                by_cases hb19 : x ≤ 8
                ·
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb19]
                · have hb19 : 9 ≤ x := by omega
                  by_cases hb20 : sc ≤ -3
                  ·
                    linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb19, hb20]
                  · have hb20 : -2 ≤ sc := by omega
                    linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb19, hb20]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
            ·
              rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
              ·
                by_cases hb21 : g1 - 3 * x ≤ 1
                ·
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb21]
                · have hb21 : 2 ≤ g1 - 3 * x := by omega
                  by_cases hb22 : o ≤ -1
                  ·
                    by_cases hb23 : Vv ≤ 0
                    ·
                      linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb21, hb22, hb23]
                    · have hb23 : 1 ≤ Vv := by omega
                      linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb21, hb22, hb23]
                  · have hb22 : 0 ≤ o := by omega
                    linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb21, hb22]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
  · have hrem : (12 * x - 2 * g1 - 3 * (loss - k) + (15)) % 8 = 4 := by
      rw [hAid, hg1q, hzz]; omega
    rw [hrem]
    by_contra hbad
    push_neg at hbad
    replace hbad : 2 * (4 + (zd + a + 2 * (g1 - 3 * x) + 2 * sc - Vv)) + (12 * x - 2 * g1 - 3 * (loss - k) + (15)) ≤ 3 := by omega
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
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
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
                by_cases hb24 : R ≤ -7
                ·
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb24]
                · have hb24 : -6 ≤ R := by omega
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb24]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
            ·
              rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
              ·
                by_cases hb25 : o ≤ -1
                ·
                  by_cases hb26 : R ≤ -7
                  ·
                    linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb25, hb26]
                  · have hb26 : -6 ≤ R := by omega
                    linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb25, hb26]
                · have hb25 : 0 ≤ o := by omega
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb25]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
            ·
              rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
              ·
                by_cases hb27 : o ≤ -1
                ·
                  by_cases hb28 : R ≤ -7
                  ·
                    linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb27, hb28]
                  · have hb28 : -6 ≤ R := by omega
                    linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb27, hb28]
                · have hb27 : 0 ≤ o := by omega
                  by_cases hb29 : e2 ≤ -1
                  ·
                    linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb27, hb29]
                  · have hb29 : 0 ≤ e2 := by omega
                    linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb27, hb29]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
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
                by_cases hb30 : R ≤ -11
                ·
                  by_cases hb31 : loss ≤ 64
                  ·
                    linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb30, hb31]
                  · have hb31 : 65 ≤ loss := by omega
                    by_cases hb32 : sc ≤ -3
                    ·
                      linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb30, hb31, hb32]
                    · have hb32 : -2 ≤ sc := by omega
                      linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb30, hb31, hb32]
                · have hb30 : -10 ≤ R := by omega
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb30]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
            ·
              rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
              ·
                by_cases hb33 : a ≤ 0
                ·
                  by_cases hb34 : m ≤ 40
                  ·
                    linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb33, hb34]
                  · have hb34 : 41 ≤ m := by omega
                    by_cases hb35 : g ≤ 10
                    ·
                      linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb33, hb34, hb35]
                    · have hb35 : 11 ≤ g := by omega
                      by_cases hb36 : g1 - 3 * x ≤ 1
                      ·
                        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb33, hb34, hb35, hb36]
                      · have hb36 : 2 ≤ g1 - 3 * x := by omega
                        by_cases hb37 : sc ≤ -3
                        ·
                          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb33, hb34, hb35, hb36, hb37]
                        · have hb37 : -2 ≤ sc := by omega
                          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb33, hb34, hb35, hb36, hb37]
                · have hb33 : 1 ≤ a := by omega
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb33]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
            ·
              rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
              ·
                by_cases hb38 : e2 ≤ -1
                ·
                  by_cases hb39 : R ≤ -11
                  ·
                    by_cases hb40 : g1 - 3 * x ≤ 1
                    ·
                      linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb38, hb39, hb40]
                    · have hb40 : 2 ≤ g1 - 3 * x := by omega
                      by_cases hb41 : pb ≤ 0
                      ·
                        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb38, hb39, hb40, hb41]
                      · have hb41 : 1 ≤ pb := by omega
                        linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb38, hb39, hb40, hb41]
                  · have hb39 : -10 ≤ R := by omega
                    linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb38, hb39]
                · have hb38 : 0 ≤ e2 := by omega
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2, hb38]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]

theorem easy4_6411_one_f2
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : -1 ≤ h) (ho : -1 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep ≤ a + 2 * R + 1) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - 1 - h ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - 1 - h ∧ 2 * pb - (th - ep - 1 - h) = 0) ∨ (0 ≤ th - ep - 1 - h ∧ 2 * pb - (th - ep - 1 - h) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcr : (wp = g + zd ∧ g + zd ≤ g1 + yd) ∨ (wp = g1 + yd ∧ g1 + yd ≤ g + zd) ∨ (g + zd = g1 + yd ∧ g + zd ≤ wp))
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1)
    (hres : -10 ≤ a + zz + 4 * sc)
    (q16 poleV : ℤ) (hg1q : g1 = 16 * q16) (hq_pos : 1 ≤ q16) (hact : 1 ≤ g1 - 3 * x)
    (hzd0 : zd = 0) (hzz : zz = 1)
    (hpv : (0 ≤ Vv ∧ poleV = 0) ∨ (Vv ≤ -1 ∧ poleV = -Vv))
    (hApos : 1 ≤ 8 * poleV - (12 * x - 2 * g1 - 3 * (loss - k) + (15))) :
    (12 * x - 2 * g1 - 3 * (loss - k) + (15)) % 8 ≤ 2 * (4 + (g1 - x + sc + zz + yd + e2 + Vv)) + (12 * x - 2 * g1 - 3 * (loss - k) + (15)) := by
  have he2_lo : -1 ≤ e2 := by clear * - ho hsf hzz; omega
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  have hAid : 12 * x - 2 * g1 - 3 * (loss - k) + (15) = 6 * (x - Vv + sc) - 2 * g1 + 3 * zz + (15) := by
    linarith only [hDeq, hSeq, hVeq, hdeq, hloss, hpeq, hsf]
  have hu_mod : (x - Vv + sc) % 4 = 0 ∨ (x - Vv + sc) % 4 = 1 ∨ (x - Vv + sc) % 4 = 2 ∨ (x - Vv + sc) % 4 = 3 := by omega
  rcases hu_mod with hrm | hrm | hrm | hrm
  · have hrem : (12 * x - 2 * g1 - 3 * (loss - k) + (15)) % 8 = 2 := by
      rw [hAid, hg1q, hzz]; omega
    rw [hrem]
    by_contra hbad
    push_neg at hbad
    replace hbad : 2 * (4 + (g1 - x + sc + zz + yd + e2 + Vv)) + (12 * x - 2 * g1 - 3 * (loss - k) + (15)) ≤ 1 := by omega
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
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
  · have hrem : (12 * x - 2 * g1 - 3 * (loss - k) + (15)) % 8 = 0 := by
      rw [hAid, hg1q, hzz]; omega
    rw [hrem]
    by_contra hbad
    push_neg at hbad
    replace hbad : 2 * (4 + (g1 - x + sc + zz + yd + e2 + Vv)) + (12 * x - 2 * g1 - 3 * (loss - k) + (15)) ≤ -1 := by omega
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
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
  · have hrem : (12 * x - 2 * g1 - 3 * (loss - k) + (15)) % 8 = 6 := by
      rw [hAid, hg1q, hzz]; omega
    rw [hrem]
    by_contra hbad
    push_neg at hbad
    replace hbad : 2 * (4 + (g1 - x + sc + zz + yd + e2 + Vv)) + (12 * x - 2 * g1 - 3 * (loss - k) + (15)) ≤ 5 := by omega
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
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          rcases hpe with ⟨hp, hpl⟩ | hp
          ·
            rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl, hpb1, hpb2]
            ·
              rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
              ·
                by_cases hb42 : Vv ≤ -2
                ·
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl, hpb1, hpb2, hcr1, hcr2, hb42]
                · have hb42 : -1 ≤ Vv := by omega
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl, hpb1, hpb2, hcr1, hcr2, hb42]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl, hpb1, hpb2, hcr1, hcr2]
            ·
              rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
              ·
                by_cases hb43 : Vv ≤ -2
                ·
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl, hpb1, hpb2, hcr1, hcr2, hb43]
                · have hb43 : -1 ≤ Vv := by omega
                  linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl, hpb1, hpb2, hcr1, hcr2, hb43]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpl, hpb1, hpb2, hcr1, hcr2]
          ·
            rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
            ·
              linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2]
            ·
              rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
            ·
              rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
              ·
                linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2, hp, hpb1, hpb2, hcr1, hcr2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
  · have hrem : (12 * x - 2 * g1 - 3 * (loss - k) + (15)) % 8 = 4 := by
      rw [hAid, hg1q, hzz]; omega
    rw [hrem]
    by_contra hbad
    push_neg at hbad
    replace hbad : 2 * (4 + (g1 - x + sc + zz + yd + e2 + Vv)) + (12 * x - 2 * g1 - 3 * (loss - k) + (15)) ≤ 3 := by omega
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
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
    ·
      rcases hpv with ⟨hpv1, hpv2⟩ | ⟨hpv1, hpv2⟩
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
      ·
        rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]
        ·
          linarith only [ha, hh, ho, hg, hg1_0, hyd, hzd, hP, hwp, hm, hmcap, hyy0, hyy1, hff, hsf, hwr, hep0, hep1, hcf, hpeq, hdeq, hloss, hDeq, hVeq, hSeq, he2_lo, hdl, hmp, hres, hg1q, hq_pos, hact, hzd0, hzz, hApos, hbad, hu, hpv1, hpv2, hsc1, hsc2]

end ProximityPrize.SubmissionBinaryLower.B6411NativePlace
