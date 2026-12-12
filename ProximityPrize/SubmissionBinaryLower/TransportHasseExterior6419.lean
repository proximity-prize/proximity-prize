import Mathlib.Tactic.Linarith

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500
set_option linter.unusedVariables false
set_option autoImplicit false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

theorem lossHasse6418_exterior_int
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
    (chg H az Hell : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 0 ∧ zz = 1) ∨ (g1 = H ∧ zd = 0 ∧ zz = 0) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 0))
    (hhell : let LF := zd + a + sc + 2 * (g1 - 3 * x) - 2 * Vv - zz
      let LS := g1 + yd - wp
      (az = 0 ∧ 0 ≤ Hell ∧ 4 * LF ≤ H) ∨
      (az = 0 ∧ 0 ≤ Hell ∧ 4 * LS ≤ H) ∨
      (az = 0 ∧ 2 * H ≤ Hell ∧ 4 * LF ≤ 3 * H) ∨
      (az = 0 ∧ 2 * H ≤ Hell ∧ 4 * LS ≤ 3 * H) ∨
      (az = 0 ∧ 4 * H ≤ Hell ∧ 4 * LF ≤ 5 * H) ∨
      (az = 0 ∧ 4 * H ≤ Hell ∧ 4 * LS ≤ 5 * H) ∨
      (az = 0 ∧ 6 * H ≤ Hell ∧ 4 * LF - H ≤ Hell) ∨
      (az = 0 ∧ 6 * H ≤ Hell ∧ 4 * LS - H ≤ Hell) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -2 * H ∧ 0 ≤ Hell ∧ LS ≤ 4 * az) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell ∧ LF ≤ 0) ∨
      (2 * H ≤ 16 * az ∧ 16 * az ≤ 4 * H ∧ 0 ≤ Hell ∧ LS ≤ 0) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell ∧ LF ≤ 0) ∨
      (6 * H ≤ 16 * az ∧ 0 ≤ Hell ∧ LS ≤ 0) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LS ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LF ≤ 4 * az) ∨
      (16 * az ≤ -H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LS ≤ 4 * az) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LF ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd ∧ LS ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LF ≤ 0) ∨
      (H ≤ 16 * az ∧ 16 * az ≤ 5 * H ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az ∧ LS ≤ 0) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 16 * az - 4 * zd) ∨
      (7 * H ≤ 16 * az ∧ -H ≤ Hell ∧ H ≤ 4 * zd - 16 * az)) :
    65 * g1 - 53 * R ≤ 6 * k + 218 * x + 66 * zz + 12 * chg + 3 * Hell + (0)  := by
  dsimp only at hhell
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c_0, hg1c_1⟩ | ⟨hg1c_0, hg1c_1⟩ | ⟨hg1c_0, hg1c_1, hg1c_2⟩ | ⟨hg1c_0, hg1c_1, hg1c_2⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hg1c_1; omega
    rcases hhell with ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3, hhell_4⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3, hhell_4⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3, hhell_4⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3, hhell_4⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩
    · linarith only [hDeq, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hwp, hzd]
    · linarith only [hDeq, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hwp, hzd]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hwp, hzd]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hwp, hzd]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hwp, hzd]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hwp, hzd]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hwp, hzd]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hwp, hzd]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hwp, hzd]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hwp, hzd]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hg1_0, hg1c_1, hhell_0, hhell_2, hhell_3, hloss, ho, hpeq, hratio, hsc_1, hsf, hwp]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hep0, hg1c_0, hg1c_1, hhell_0, hhell_2, hhell_3, hloss, ho, hpe_0, hpe_1, hpeq, hratio, hsc_1, hsf, hwp, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg, hg1c_0, hg1c_1, hhell_2, hm, hmp, ho, hpb_1, hsf, hwp]
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1c_0, hg1c_1, hh, hhell_2, hm, hmp, ho, hpb_1, hsf, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hep0, hff, hg1c_0, hg1c_1, hh, hhell_0, hhell_2, hhell_3, hmp, ho, hpb_1, hpb_pos, hpe_0, hratio, hsf, hwr, hyy1]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1c_0, hg1c_1, hhell_2, hloss, hm, ho, hpeq, hsc_1, hsf]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1c_0, hg1c_1, hhell_2, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr]
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1c_0, hg1c_1, hh, hhell_2, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, hep0, hg1c_0, hg1c_1, hh, hhell_0, hhell_2, hm, hmp, hpb_1, hpb_pos, hratio, hsf, hwr, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hhell_2, hloss, ho, hpb_1, hpb_pos, hpe_1, hpeq, hsc_1, hsf, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep_0, hg1c_0, hg1c_1, hh, hhell_2, hloss, hmp, ho, hpb_1, hpb_pos, hpeq, hsc_1, hsf, hwr]
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, hep0, hg1c_0, hg1c_1, hh, hhell_0, hhell_2, hhell_3, hloss, hmcap, hmp, hpb_1, hpeq, hratio, hsc_1, hsf, hwr, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg, hg1c_0, hg1c_1, hhell_2, hm, hmp, ho, hpb_1, hpe_0, hsf, hwr]
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1_0, hg1c_1, hh, hhell_2, hhell_3, hloss, hmcap, hmp, ho, hpb_1, hpeq, hsc_1, hsf, hwr, hyd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hdeq, hff, hg1_0, hg1c_1, hh, hhell_0, hhell_2, hhell_3, hloss, hmcap, hpe_0, hpeq, hratio, hsc_1, hsf, hwr, hyd, hyy1, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hff, hg1_0, hg1c_1, hh, hhell_2, hhell_3, hmp, hpb_1, hpb_pos, hpe_0, hsf, hwr, hyd, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hcf, hchg, hdl, hep_0, hff, hg1_0, hg1c_1, hh, hhell_2, hhell_3, hmp, ho, hpb_1, hpb_pos, hpe_0, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hdeq, hff, hg1_0, hg1c_1, hh, hhell_0, hhell_2, hhell_3, hmcap, ho, hpe_0, hratio, hsf, hwr, hyd, hyy1, hzd]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1_0, hg1c_1, hhell_0, hhell_1, hhell_2, hloss, ho, hpeq, hratio, hsc_1, hsf]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hhell_2, hloss, ho, hpe_0, hpe_1, hpeq, hratio, hsc_1, hsf, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hff, hg1c_0, hg1c_1, hh, hhell_0, hhell_1, hhell_2, hmcap, hmp, ho, hpb_1, hpe_0, hratio, hsf, hwr, hyy1]
          · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hep0, hff, hg1c_0, hg1c_1, hh, hhell_0, hhell_1, hhell_2, hmcap, hmp, ho, hpb_1, hpe_0, hratio, hsf, hwr, hyy1]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hep0, hff, hg1c_0, hg1c_1, hh, hhell_0, hhell_1, hhell_2, hmcap, hmp, ho, hpb_1, hpe_0, hratio, hsf, hwr, hyy1]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1c_0, hg1c_1, hhell_1, hloss, hm, ho, hpeq, hsc_1, hsf]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1c_0, hg1c_1, hhell_1, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr]
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1c_0, hg1c_1, hh, hhell_1, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, hep0, hg1c_0, hg1c_1, hh, hhell_0, hhell_1, hloss, hmcap, hmp, hpb_1, hpeq, hratio, hsc_1, hsf, hwr, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hhell_1, hloss, ho, hpb_1, hpb_pos, hpe_1, hpeq, hsc_1, hsf, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep_0, hg1c_0, hg1c_1, hh, hhell_1, hloss, hmp, ho, hpb_1, hpb_pos, hpeq, hsc_1, hsf, hwr]
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, hep0, hg1c_0, hg1c_1, hh, hhell_0, hhell_1, hhell_2, hloss, hmcap, hmp, hpb_1, hpeq, hratio, hsc_1, hsf, hwr, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg, hg1c_0, hg1c_1, hhell_1, hm, hmp, ho, hpb_1, hpe_0, hsf, hwr]
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1_0, hg1c_1, hh, hhell_1, hhell_2, hloss, hmcap, hmp, ho, hpb_1, hpeq, hsc_1, hsf, hwr, hyd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hdeq, hff, hg1_0, hg1c_1, hh, hhell_0, hhell_1, hhell_2, hmcap, ho, hpe_0, hratio, hsf, hwr, hyd, hyy1, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hcf, hchg, hdl, hep0, hff, hg1_0, hg1c_1, hh, hhell_1, hhell_2, hmp, ho, hpb_1, hpb_pos, hpe_0, hsf, hwr, hyd, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hcf, hchg, hdl, hep_0, hff, hg1_0, hg1c_1, hh, hhell_1, hhell_2, hmp, ho, hpb_1, hpb_pos, hpe_0, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hdeq, hff, hg1_0, hg1c_1, hh, hhell_0, hhell_1, hhell_2, hmcap, ho, hpe_0, hratio, hsf, hwr, hyd, hyy1, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, ho, hratio, hsf, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, ho, hratio, hsf, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, ho, hratio, hsf, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, ho, hratio, hsf, hzd]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, hg1c_0, hg1c_1, hhell_2, hhell_3, hloss, ho, hpeq, hratio, hsc_1, hsf]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, hep0, hg1c_0, hg1c_1, hhell_0, hhell_2, hhell_4, hloss, ho, hpe_0, hpe_1, hpeq, hratio, hsc_1, hsf, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, hg1c_0, hg1c_1, hhell_0, hhell_2, hhell_4, hmcap, hmp, ho, hpb_1, hpe_0, hratio, hsf, hwr, hzd]
          · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, hep0, hg1c_0, hg1c_1, hh, hhell_0, hhell_2, hhell_4, hmcap, hmp, ho, hpb_1, hpe_0, hratio, hsf, hwr, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, hep0, hg1c_0, hg1c_1, hh, hhell_0, hhell_2, hhell_4, hmp, ho, hpb_1, hpb_pos, hpe_0, hratio, hsf, hwr, hzd]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, hg1c_0, hg1c_1, hhell_2, hhell_3, hloss, ho, hpeq, hratio, hsc_1, hsf]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, hg, hg1c_0, hg1c_1, hhell_2, hhell_3, hmp, ho, hpb_1, hratio, hsf]
          · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, hep0, hg1c_0, hg1c_1, hh, hhell_2, hhell_3, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hratio, hsc_1, hsf, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, hep0, hg1c_0, hg1c_1, hh, hhell_0, hhell_2, hloss, hmp, hpb_1, hpb_pos, hpeq, hratio, hsc_1, hsf, hwr, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, hep0, hff, hg1c_0, hg1c_1, hh, hhell_2, hhell_3, hm, hpe_1, hratio, hsf, hwp, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, hep_0, hg1c_0, hg1c_1, hh, hhell_2, hhell_3, hloss, hmp, ho, hpb_1, hpb_pos, hpeq, hratio, hsc_1, hsf, hwr]
            · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, hep0, hg1c_0, hg1c_1, hh, hhell_0, hhell_2, hhell_4, hloss, hmp, hpb_1, hpb_pos, hpeq, hratio, hsc_1, hsf, hwr, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hdeq, hg, hg1_0, hg1c_1, hhell_2, hhell_3, hhell_4, hmp, ho, hpb_1, hratio, hsf, hyd]
          · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hdeq, hep0, hg1_0, hg1c_1, hh, hhell_2, hhell_3, hhell_4, hloss, hmcap, hmp, ho, hpb_1, hpeq, hratio, hsc_1, hsf, hwr, hyd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hSeq, hVeq, hchg, hcr_0, hdeq, hep0, hff, hg, hg1c_0, hg1c_1, hh, hhell_0, hhell_2, hloss, hpb_1, hpb_pos, hpe_0, hpeq, hratio, hsc_1, hsf, hwr, hyy1, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hdeq, hep0, hff, hg1_0, hg1c_1, hh, hhell_2, hhell_3, hhell_4, hmp, ho, hpb_1, hpb_pos, hpe_0, hratio, hsf, hwr, hyd, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hdeq, hep_0, hff, hg1_0, hg1c_1, hh, hhell_2, hhell_3, hhell_4, hmp, ho, hpb_1, hpb_pos, hpe_0, hratio, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hSeq, hVeq, hchg, hcr_0, hdeq, hep0, hff, hg, hg1c_0, hg1c_1, hh, hhell_0, hhell_2, hhell_4, hm, hpb_1, hpb_pos, hpe_0, hratio, hsf, hwr, hyy1, hzd]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hhell_2, hhell_3, hm, hratio, hsf, hwp, hyy1]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, hep0, hg1c_0, hg1c_1, hhell_2, hhell_3, hm, ho, hratio, hsf, hwp]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hSeq, hVeq, hchg, hdeq, hg1c_0, hg1c_1, hhell_1, hhell_2, hloss, ho, hpeq, hratio, hsc_1, hsf, hwp]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hdeq, hep0, hg1c_0, hg1c_1, hhell_1, hhell_2, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hratio, hsc_1, hsf, hwp, hwr]
          · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hdeq, hep0, hg1c_0, hg1c_1, hh, hhell_1, hhell_2, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hratio, hsc_1, hsf, hwp, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hdeq, hep0, hff, hg1c_0, hg1c_1, hh, hhell_0, hhell_1, hloss, hpb_1, hpb_pos, hpe_1, hpeq, hratio, hsc_1, hsf, hwp, hwr, hyy1, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hSeq, hVeq, hchg, hdeq, hep0, hff, hg1c_0, hg1c_1, hh, hhell_1, hhell_2, hm, ho, hpe_1, hratio, hsf, hwp, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hSeq, hVeq, hchg, hdeq, hep_0, hff, hg1c_0, hg1c_1, hh, hhell_1, hhell_2, ho, hpb_1, hpb_pos, hpe_1, hratio, hsc_0, hsf, hwp, hyy1]
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr_1, hdeq, hep0, hg1c_0, hg1c_1, hh, hhell_0, hhell_1, hloss, hmcap, hmp, hpb_1, hpeq, hratio, hsc_1, hsf, hwr, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, hg, hg1c_0, hg1c_1, hhell_1, hhell_2, hm, hmp, ho, hpb_1, hpe_0, hratio, hsf, hwr]
          · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, hep0, hg1c_0, hg1c_1, hh, hhell_1, hhell_2, hloss, hmcap, hmp, ho, hpb_1, hpeq, hratio, hsc_1, hsf, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hdeq, hep0, hff, hg, hg1c_0, hg1c_1, hh, hhell_0, hhell_1, hloss, hpb_1, hpb_pos, hpe_0, hpeq, hratio, hsc_1, hsf, hwr, hyy1, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hff, hg1c_0, hg1c_1, hh, hhell_1, hhell_2, hmp, hpb_1, hpb_pos, hpe_0, hratio, hsf, hwp, hwr, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, hep_0, hff, hg1_0, hg1c_1, hh, hhell_1, hhell_2, hmp, ho, hpb_1, hpb_pos, hpe_0, hratio, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_1, hdeq, hff, hg, hg1c_0, hg1c_1, hh, hhell_0, hhell_1, hmcap, hpe_0, hratio, hsf, hwr, hyy1, hzd]
    · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hhell_1, hhell_2, hm, hratio, hsf, hwp, hyy1]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hg1c_1; omega
    rcases hhell with ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3, hhell_4⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3, hhell_4⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3, hhell_4⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3, hhell_4⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩
    · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hzd]
    · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hzd]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hdeq, he2_lo, hg1_0, hg1c_1, hhell_0, hhell_2, hhell_3, hloss, hpeq, hratio, hsc_1, hsf]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1c_0, hg1c_1, hh, hhell_0, hhell_2, hhell_3, hloss, hpe_0, hpe_1, hpeq, hratio, hsc_1, hsf, hyy1]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hff, hg1c_0, hg1c_1, hh, hhell_0, hhell_2, hhell_3, hmcap, hmp, hpb_1, hpe_0, hratio, hsf, hwr, hyy1]
          · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1c_0, hg1c_1, hh, hhell_0, hhell_2, hhell_3, hmcap, hmp, hpb_1, hpe_0, hratio, hsf, hwr, hyy1]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1c_0, hg1c_1, hh, hhell_0, hhell_2, hhell_3, hmcap, hmp, hpb_1, hpe_0, hratio, hsf, hwr, hyy1]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_2, hloss, hm, hpeq, hsc_1, hsf]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hff, hg1c_0, hg1c_1, hh, hhell_2, hloss, hpe_0, hpe_1, hpeq, hsc_1, hsf, hyy1]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1c_0, hg1c_1, hh, hhell_2, hmp, hpb_1, hpe_0, hsf, hwr, hyy1]
          · linarith only [hDeq, hP, ha, hcf, hchg, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hh, hhell_2, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hg, hg1c_0, hg1c_1, hh, hhell_2, hloss, hmp, hpb_1, hpeq, hsc_1, hsf, hwr]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hdeq, he2_lo, hg1_0, hg1c_1, hhell_0, hhell_1, hhell_2, hloss, hpeq, hratio, hsc_1, hsf]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hhell_2, hloss, hpe_0, hpe_1, hpeq, hratio, hsc_1, hsf, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hdeq, he2_lo, hg, hg1c_0, hg1c_1, hhell_0, hhell_1, hhell_2, hmp, hpb_1, hratio]
          · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg, hg1c_0, hg1c_1, hh, hhell_0, hhell_1, hhell_2, hmp, hpb_1, hpe_0, hratio, hsf, hwr, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hh, hhell_1, hm, hmp, hpb_1, hsf, hwr]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_1, hloss, hm, hpeq, hsc_1, hsf]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hff, hg1c_0, hg1c_1, hh, hhell_1, hloss, hpe_0, hpe_1, hpeq, hsc_1, hsf, hyy1]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1c_0, hg1c_1, hh, hhell_1, hmp, hpb_1, hpe_0, hsf, hwr, hyy1]
          · linarith only [hDeq, hP, ha, hcf, hchg, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hh, hhell_1, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hg, hg1c_0, hg1c_1, hh, hhell_1, hloss, hmp, hpb_1, hpeq, hsc_1, hsf, hwr]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_1, hm, hratio, hzd]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg1c_0, hg1c_1, hhell_2, hhell_3, hloss, hpeq, hratio, hsc_1, hsf]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1c_0, hg1c_1, hhell_0, hhell_2, hhell_4, hloss, hpe_0, hpe_1, hpeq, hratio, hsc_1, hsf, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg, hg1c_0, hg1c_1, hhell_2, hhell_3, hmp, hpb_1, hratio]
          · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg, hg1c_0, hg1c_1, hh, hhell_2, hhell_3, hloss, hmp, hpb_1, hpeq, hratio, hsc_1, hsf, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg, hg1c_0, hg1c_1, hh, hhell_2, hhell_3, hloss, hmp, hpb_1, hpeq, hratio, hsc_1, hsf, hwr]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg1c_0, hg1c_1, hhell_2, hhell_3, hloss, hpeq, hratio, hsc_1, hsf]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1c_0, hg1c_1, hh, hhell_2, hhell_3, hloss, hpe_0, hpe_1, hpeq, hratio, hsc_1, hsf, hyy1]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg, hg1c_0, hg1c_1, hhell_2, hhell_3, hmp, hpb_1, hratio]
          · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg, hg1c_0, hg1c_1, hh, hhell_2, hhell_3, hloss, hmp, hpb_1, hpeq, hratio, hsc_1, hsf, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg, hg1c_0, hg1c_1, hh, hhell_2, hhell_3, hloss, hmp, hpb_1, hpeq, hratio, hsc_1, hsf, hwr]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_2, hhell_3, hm, hratio]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_2, hhell_3, hm, hratio]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg1c_0, hg1c_1, hhell_1, hhell_2, hloss, hpeq, hratio, hsc_1, hsf]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1c_0, hg1c_1, hh, hhell_1, hhell_2, hloss, hpe_0, hpe_1, hpeq, hratio, hsc_1, hsf, hyy1]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg, hg1c_0, hg1c_1, hhell_1, hhell_2, hmp, hpb_1, hratio]
          · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg, hg1c_0, hg1c_1, hh, hhell_1, hhell_2, hloss, hmp, hpb_1, hpeq, hratio, hsc_1, hsf, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg, hg1c_0, hg1c_1, hh, hhell_1, hhell_2, hloss, hmp, hpb_1, hpeq, hratio, hsc_1, hsf, hwr]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hhell_1, hhell_2, hm, hratio]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hg1c_2; omega
    rcases hhell with ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3, hhell_4⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3, hhell_4⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3, hhell_4⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3, hhell_4⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩
    · linarith only [hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1c_0, hg1c_2, hhell_0, hhell_1, hhell_2, hm, hratio, hzd]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hhell_0, hhell_1, hhell_2, hm, hratio, hyd, hzd]
    · linarith only [hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1c_0, hg1c_2, hhell_0, hhell_1, hhell_2, hm, hratio, hzd]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hhell_0, hhell_1, hhell_2, hm, hratio, hyd, hzd]
    · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hhell_0, hhell_1, hm, hratio, hzd]
    · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hhell_0, hhell_1, hm, hratio, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hhell_0, hhell_1, hm, hratio, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hhell_0, hhell_1, hm, hratio, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hhell_0, hhell_1, hm, hratio, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hhell_0, hhell_1, hm, hratio, hzd]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1c_0, hg1c_2, hhell_2, hhell_3, hloss, hm, hpeq, hsc_1, hsf, hzd]
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1c_0, hg1c_2, hhell_1, hhell_2, hhell_3, hloss, hmcap, hpeq, hratio, hsc_1, hsf, hzd]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hhell_1, hhell_2, hhell_3, hm, hratio, hyd, hzd]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hg1c_2, hhell_0, hhell_1, hloss, hm, hpeq, hratio, hsc_1, hsf]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1c_0, hg1c_2, hhell_1, hhell_2, hloss, hpe_0, hpe_1, hpeq, hsc_1, hsf, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1c_0, hg1c_2, hhell_0, hhell_1, hhell_2, hmcap, hmp, hpb_1, hpe_0, hratio, hsf, hwr, hzd]
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hg1c_0, hg1c_2, hh, hhell_0, hhell_1, hhell_2, hmcap, hmp, hpb_1, hpe_0, hratio, hsf, hwr, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            linarith only [hDeq, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1c_0, hg1c_2, hh, hhell_0, hhell_1, hhell_2, hmp, hpb_1, hpb_pos, hpe_0, hratio, hsf, hwr, hyy0, hzd]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hH, hchg, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hhell_1, hhell_2, hloss, hm, hpeq, hsc_1, hsf, hyd]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · linarith only [hDeq, hH, hchg, hdl, he2_lo, hep0, hff, hg1c_0, hg1c_2, hh, hhell_1, hhell_2, hloss, hpe_0, hpe_1, hpeq, hsc_1, hsf, hyd, hyy1]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hH, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1c_0, hg1c_2, hh, hhell_1, hhell_2, hmp, hpb_1, hpe_0, hsf, hwr, hyd, hyy1]
          · linarith only [hDeq, hH, hcf, hchg, hdl, he2_lo, hep0, hff, hg1c_0, hg1c_2, hh, hhell_1, hhell_2, hmcap, hmp, hpb_1, hpe_0, hsf, hwr, hyd, hyy1]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            linarith only [hDeq, hH, hcf, hchg, hdl, he2_lo, hep0, hff, hg1c_0, hg1c_2, hh, hhell_1, hhell_2, hmcap, hmp, hpb_1, hpe_0, hsf, hwr, hyd, hyy1]
    · linarith only [hH, hhell_0, hhell_2, hzd]
    · linarith only [hH, hhell_0, hhell_2, hzd]
    · linarith only [hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1c_0, hg1c_2, hhell_0, hhell_1, hhell_3, hm, hratio, hzd]
    · linarith only [hDeq, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1_0, hg1c_0, hg1c_2, hhell_0, hhell_1, hhell_3, hm, hratio, hyd, hzd]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1c_0, hg1c_2, hhell_2, hhell_4, hloss, hm, hpeq, hsc_1, hsf, hzd]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1c_0, hg1c_2, hhell_1, hhell_2, hhell_4, hloss, hpe_0, hpeq, hratio, hsc_1, hsf, hzd]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg1c_0, hg1c_2, hhell_1, hhell_2, hhell_4, hloss, hpe_0, hpeq, hratio, hsc_1, hsf, hzd]
    · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hhell_1, hhell_2, hhell_4, hm, hratio, hyd, hzd]
    · linarith only [hH, hg1c_1, hhell_0, hhell_3]
    · linarith only [hH, hg1c_1, hhell_0, hhell_3]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg1c_0, hg1c_1, hg1c_2, hhell_0, hhell_1, hloss, hpeq, hratio, hsc_1, hsf]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hdeq, he2_lo, hep0, hff, hg1c_0, hg1c_1, hg1c_2, hhell_0, hhell_1, hloss, hpb_0, hpe_0, hpeq, hratio, hsc_1, hsf, hyy1]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, he2_lo, hep0, hg1c_0, hg1c_2, hhell_0, hhell_1, hloss, hpe_0, hpeq, hratio, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hcf, hchg, hcr_0, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hh, hhell_1, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr_1, hdeq, hep0, hff, hg, hg1c_0, hg1c_2, hh, hhell_0, hhell_1, hloss, hpe_0, hpeq, hratio, hsc_1, hsf, hwr, hyy1, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, hep0, hg1c_0, hg1c_2, hhell_0, hhell_1, hloss, ho, hpe_0, hpeq, hratio, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hcf, hchg, hcr_0, hdl, hep0, hg1c_0, hg1c_2, hh, hhell_1, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hcr_1, hdeq, hep0, hff, hg1c_0, hg1c_1, hg1c_2, hh, hhell_0, hhell_1, hm, ho, hpe_1, hratio, hsf, hyd, hyy1]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1c_0, hg1c_1, hg1c_2, hhell_0, hhell_1, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hratio, hsc_1, hsf, hwr]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hSeq, hVeq, ha, hcf, hchg, hcr_0, hdeq, hep0, hg1c_0, hg1c_2, hh, hhell_0, hhell_1, hloss, hmp, hpb_1, hpe_0, hpeq, hratio, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hcr_0, hdeq, hep0, hg1c_0, hg1c_1, hg1c_2, hh, hhell_0, hhell_1, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hratio, hsc_1, hsf, hwr, hyd]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hcr_1, hdeq, hff, hg1c_0, hg1c_2, hh, hhell_0, hhell_1, hmcap, ho, hpe_0, hratio, hsf, hwr, hyd, hyy1, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, hep0, hg1c_0, hg1c_2, hh, hhell_0, hhell_1, hloss, hmp, hpb_1, hpb_pos, hpeq, hratio, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hcf, hchg, hcr_0, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hhell_1, hmp, ho, hpb_1, hpb_pos, hpe_0, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hcr_1, hdeq, hff, hg1c_0, hg1c_2, hh, hhell_0, hhell_1, hmcap, ho, hpe_0, hratio, hsf, hwr, hyd, hyy1, hzd]
    · linarith only [hH, hg1c_1, hhell_0, hhell_2]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hg1c_2; omega
    rcases hhell with ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3, hhell_4⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3, hhell_4⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3, hhell_4⟩ | ⟨hhell_0, hhell_1, hhell_2, hhell_3, hhell_4⟩ | ⟨hhell_0, hhell_1, hhell_2⟩ | ⟨hhell_0, hhell_1, hhell_2⟩
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hdl, he2_lo, hep0, hg1c_0, hhell_0, hhell_1, hhell_2, hm, hratio, hzd]
    · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hdl, he2_lo, hep0, hg1c_0, hhell_0, hhell_1, hhell_2, hm, ho, hratio, hsf, hyd, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hdl, he2_lo, hep0, hg1c_0, hhell_0, hhell_1, hhell_2, hm, hratio, hzd]
    · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hdl, he2_lo, hep0, hg1c_0, hhell_0, hhell_1, hhell_2, hm, ho, hratio, hsf, hyd, hzd]
    · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, he2_lo, hep0, hhell_0, hhell_1, hm, ho, hratio, hsf, hzd]
    · linarith only [hDeq, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, he2_lo, hep0, hhell_0, hhell_1, hm, ho, hratio, hsf, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, he2_lo, hep0, hhell_0, hhell_1, hm, ho, hratio, hsf, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, he2_lo, hep0, hhell_0, hhell_1, hm, ho, hratio, hsf, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, he2_lo, hep0, hhell_0, hhell_1, hm, ho, hratio, hsf, hzd]
    · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, he2_lo, hep0, hhell_0, hhell_1, hm, ho, hratio, hsf, hzd]
    · linarith only [hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1c_0, hg1c_2, hhell_1, hhell_2, hhell_3, hm, hratio, hzd]
    · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hhell_1, hhell_2, hhell_3, hm, hratio, hyd, hzd]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, he2_lo, hg1c_1, hg1c_2, hhell_0, hhell_1, hloss, hpeq, hratio, hsc_1, hsf]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1c_0, hg1c_2, hhell_1, hhell_2, hloss, hpe_0, hpe_1, hpeq, hsc_1, hsf, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hdl, hep0, hg1c_0, hg1c_2, hhell_1, hhell_2, hmcap, hmp, hpb_1, hpe_0, hsf, hwr, hzd]
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hdl, he2_lo, hep0, hff, hg1c_0, hg1c_2, hhell_1, hhell_2, hmcap, hmp, hpb_1, hpe_0, hsf, hwr, hyy0, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hdl, he2_lo, hep0, hff, hg1c_0, hg1c_2, hhell_1, hhell_2, hmcap, hmp, hpb_1, hpe_0, hsf, hwr, hyy0, hzd]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hH, hchgLo, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hhell_1, hhell_2, hloss, hm, hpeq, hsc_1, hsf, hyd]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · linarith only [hDeq, hH, hchgLo, hdl, he2_lo, hep0, hff, hg1c_0, hg1c_2, hh, hhell_1, hhell_2, hloss, hpe_0, hpe_1, hpeq, hsc_1, hsf, hyd, hyy1]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1c_0, hg1c_2, hh, hhell_1, hhell_2, hmcap, hmp, hpb_1, hpe_0, hsf, hwr, hyd, hyy1]
          · linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1c_0, hg1c_2, hh, hhell_1, hhell_2, hmcap, hmp, hpb_1, hpe_0, hsf, hwr, hyd, hyy1]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            linarith only [hDeq, hH, hcf, hchgLo, hdl, he2_lo, hep0, hff, hg1c_0, hg1c_2, hh, hhell_1, hhell_2, hmcap, hmp, hpb_1, hpe_0, hsf, hwr, hyd, hyy1]
    · linarith only [hH, hhell_0, hhell_2, hzd]
    · linarith only [hH, hhell_0, hhell_2, hzd]
    · linarith only [hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1c_0, hg1c_2, hhell_0, hhell_1, hhell_3, hm, hratio, hzd]
    · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hhell_0, hhell_1, hhell_3, hm, hratio, hyd, hzd]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1c_0, hg1c_2, hhell_2, hhell_4, hloss, hm, hpeq, hsc_1, hsf, hzd]
      · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hg1c_0, hg1c_2, hhell_1, hhell_2, hhell_4, hloss, hmcap, hpeq, hratio, hsc_1, hsf, hzd]
    · linarith only [hDeq, hH, hSeq, hVeq, hchgLo, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hhell_1, hhell_2, hhell_4, hm, hratio, hyd, hzd]
    · linarith only [hH, hg1c_1, hhell_0, hhell_3]
    · linarith only [hH, hg1c_1, hhell_0, hhell_3]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, he2_lo, hg1c_1, hg1c_2, hhell_0, hhell_1, hloss, hpeq, hratio, hsc_1, hsf]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchgLo, hdeq, he2_lo, hep0, hff, hg1c_1, hg1c_2, hhell_0, hhell_1, hloss, hpb_0, hpe_0, hpeq, hratio, hsc_1, hsf, hyy1]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hcr_0, hdeq, he2_lo, hep0, hg1c_2, hhell_0, hhell_1, hloss, hpe_0, hpeq, hratio, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr_0, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hh, hhell_1, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd]
            · linarith only [hDeq, hcf, hchg, hcr_0, hcr_1, hdl, he2_lo, hep0, hg, hg1c_0, hg1c_2, hh, hhell_1, hm, hmp, hpb_1, hsf, hwr, hyd, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hcr_0, hdeq, he2_lo, hep0, hg1c_2, hhell_0, hhell_1, hloss, hpe_0, hpeq, hratio, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr_0, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hh, hhell_1, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd]
            · linarith only [hDeq, hchg, hcr_0, hcr_1, hdl, hep0, hff, hg, hg1c_0, hg1c_2, hh, hhell_1, hm, hpb_1, hpb_pos, hpe_1, hsf, hwr, hyd, hyy1, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1c_0, hg1c_2, hhell_1, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr_0, hdl, hep0, hg1c_0, hg1c_2, hh, hhell_1, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr_0, hdl, hep0, hg1c_0, hg1c_2, hh, hhell_1, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr_0, hcr_1, hdl, hep0, hg1c_0, hg1c_2, hh, hhell_1, hm, hmp, ho, hpb_1, hsf, hwr, hyd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr_0, hdl, hep0, hg1c_0, hg1c_2, hh, hhell_1, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr_0, hdl, hep0, hg1c_0, hg1c_2, hh, hhell_1, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd]
            · linarith only [hDeq, hH, hchgLo, hcr_0, hcr_1, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hhell_1, hmcap, ho, hpe_0, hsf, hwr, hyd, hyy1, hzd]
    · linarith only [hH, hg1c_1, hhell_0, hhell_2]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
