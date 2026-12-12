import Mathlib.Tactic.Linarith

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 6500
set_option linter.unusedVariables false
set_option autoImplicit false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

theorem lossM76419_exterior_int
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
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 0 ∧ zz = 1) ∨ (g1 = H ∧ zd = 0 ∧ zz = 0) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 0))
    (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    29 * (loss - k) - 20 * (g1 - R) + 21 * k + 29 * zz ≤ 58 * x + 4 * chg + (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c_0, hg1c_1⟩ | ⟨hg1c_0, hg1c_1⟩ | ⟨hg1c_0, hg1c_1, hg1c_2⟩ | ⟨hg1c_0, hg1c_1, hg1c_2⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hg1c_1; omega
    rcases hrg with hrg_0 | hrg_0
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hchg, hdl, hep0, hg1c_1, hloss, hm, ho, hpeq, hsc_1, hsf, hwp]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1c_0, hg1c_1, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwp, hwr]
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1c_0, hg1c_1, hh, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwp, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hchg, hcr_0, hdl, hep0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hm, hpb_1, hpb_pos, hpe_1, hpeq, hsf, hwr, hyy1, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, ho, hpb_1, hpb_pos, hpe_1, hpeq, hsc_1, hsf, hwp, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hcf, hchg, hdl, hep_0, hg1c_0, hg1c_1, hh, hloss, hmp, ho, hpb_1, hpb_pos, hpeq, hsc_1, hsf, hwp, hwr]
            · linarith only [hDeq, hcf, hchg, hcr_1, hdl, hep0, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpb_pos, hpeq, hsc_1, hsf, hwr, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg, hg1c_0, hg1c_1, hloss, hm, hmp, ho, hpb_1, hpeq]
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hg1c_0, hg1c_1, hh, hloss, hmcap, hmp, ho, hpb_1, hpeq, hsc_1, hsf, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hchg, hcr_0, hdl, hep0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hpb_1, hpb_pos, hpe_0, hpeq, hsc_1, hsf, hwr, hyy1, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hmp, ho, hpb_1, hpb_pos, hpe_0, hpeq, hsf, hwp, hwr, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hcf, hchg, hcr_0, hdl, hep_0, hff, hg1_0, hg1c_1, hh, hloss, hmp, ho, hpb_1, hpb_pos, hpe_0, hpeq, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hchg, hcr_1, hdl, hep0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hm, hpb_1, hpb_pos, hpe_0, hpeq, hsf, hwr, hyy1, hzd]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hchg, hdl, hep0, hg1c_1, hloss, hm, ho, hpeq, hsc_1, hsf, hwp]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1c_0, hg1c_1, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwp, hwr]
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1c_0, hg1c_1, hh, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwp, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hdeq, hep0, hg1c_1, hloss, ho, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwp, hwr, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hchg, hdl, hep0, hff, hg, hg1c_0, hg1c_1, hh, hloss, ho, hpe_1, hpeq, hsc_1, hsf, hwp, hwr, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hdl, hep_0, hff, hg, hg1c_0, hg1c_1, hh, hloss, ho, hpe_1, hpeq, hsc_1, hsf, hwp, hwr, hyy1]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_1, hdeq, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hmcap, hpe_1, hpeq, hratio, hrg_0, hsc_1, hsf, hwp, hwr, hyy1, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg, hg1c_0, hg1c_1, hloss, hm, hmp, ho, hpb_1, hpeq, hsf, hwp]
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1c_0, hg1c_1, hh, hloss, hmcap, hmp, ho, hpb_1, hpeq, hsc_1, hsf, hwp, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, hep0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsf, hwr, hyy1, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpb_pos, hpe_0, hpeq, hwr, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep_0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpb_pos, hpe_0, hpeq, hwr, hyy1]
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_1, hdeq, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpb_pos, hpe_0, hpeq, hratio, hrg_0, hsf, hwp, hwr, hyy1]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hg1c_1; omega
    rcases hrg with hrg_0 | hrg_0
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hg, hg1c_0, hloss, hm, hmp, hpb_1, hpeq, hsf]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_0, hdl, hep_0, hg1c_1, hh, hloss, hm, hpb_1, hpb_pos, hpeq, hsc_1, hsf, hwr, hzd]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_0, hdl, hep_0, hg1c_1, hh, hloss, hm, hpb_1, hpb_pos, hpeq, hsc_1, hsf, hwr, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_1, hdl, hep_0, hg1c_1, hh, hloss, hm, hpb_1, hpb_pos, hpeq, hsc_1, hsf, hwr, hzd]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_1, hdl, hep_0, hg1c_1, hh, hloss, hm, hpb_1, hpb_pos, hpeq, hsc_1, hsf, hwr, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hg, hg1c_0, hloss, hm, hmp, hpb_1, hpeq, hsf]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hcf, hchg, hcr_0, hdl, he2_lo, hep_0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hmp, hpb_1, hpe_0, hpeq, hsf, hwr, hyy0, hzd]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hcf, hchg, hcr_0, hdl, he2_lo, hep_0, hff, hg1c_1, hloss, hm, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyy_0, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hcf, hchg, hcr_1, hdl, he2_lo, hep_0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hmp, hpb_1, hpe_0, hpeq, hsf, hwr, hyy0, hzd]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hcf, hchg, hcr_1, hdl, he2_lo, hep_0, hff, hg1c_1, hloss, hm, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyy_0, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_0, hdl, he2_lo, hep_0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hpb_1, hpb_pos, hpe_0, hpeq, hsf, hwr, hyy_0, hzd]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_0, hdl, he2_lo, hep_0, hff, hg1_0, hg1c_1, hloss, hm, hpb_1, hpb_pos, hpe_0, hpeq, hsc_1, hsf, hwr, hyy_0, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_1, hdl, he2_lo, hep_0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hpb_1, hpb_pos, hpe_0, hpeq, hsf, hwr, hyy_0, hzd]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_1, hdl, he2_lo, hep_0, hff, hg1_0, hg1c_1, hloss, hm, hpb_1, hpb_pos, hpe_0, hpeq, hsc_1, hsf, hwr, hyy_0, hzd]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hg, hg1c_0, hg1c_1, hloss, hmp, hpb_1, hpeq, hsc_0, hsf, hwr]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep_0, hg, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpeq, hsc_0, hsf, hwr]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep_0, hg, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpeq, hsc_0, hsf, hwr]
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep_0, hg, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpeq, hsc_0, hsf, hwr]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep_0, hg, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpeq, hsc_0, hsf, hwr]
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep_0, hg, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpeq, hsc_0, hsf, hwr]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep_0, hg, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpeq, hsc_0, hsf, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hcf, hchg, hcr_0, hdl, hep_0, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpb_pos, hpeq, hsc_0, hsf, hwr, hzd]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_0, hdl, hep_0, hg1c_1, hh, hloss, hpb_1, hpb_pos, hpe_0, hpeq, hsc_1, hsf, hwr, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · grind only
                · omega
              · rcases hep with hep_0 | hep_0
                · grind only
                · omega
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_1, hdl, hep_0, hg1c_1, hh, hloss, hpb_1, hpb_pos, hpe_0, hpeq, hsc_1, hsf, hwr, hzd]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_1, hdl, hep_0, hg1c_1, hh, hloss, hpb_1, hpb_pos, hpe_0, hpeq, hsc_1, hsf, hwr, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hg, hg1c_0, hloss, hmp, hpb_1, hpeq, hsc_1, hsf, hwr]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep_0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_0, hsf, hwr, hyy0]
              · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_0, hsf, hwr, hyy_0]
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep_0, hff, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_0, hsc_1, hsf, hwr, hyy0]
              · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_0, hsc_1, hsf, hwr, hyy_0]
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep_0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_0, hsf, hwr, hyy0]
              · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_0, hsf, hwr, hyy_0]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_0, hdl, hep_0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hpb_1, hpb_pos, hpe_0, hpeq, hsc_0, hsf, hwr, hyy_0, hzd]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hcf, hchg, hcr_0, hdl, hep_0, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpb_pos, hpeq, hsc_0, hsf, hwr, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hcf, hchg, hcr_0, hdl, he2_lo, hep_0, hff, hg1_0, hg1c_1, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd, hyy_0]
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_1, hdl, hep_0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hpb_1, hpb_pos, hpe_0, hpeq, hsc_1, hsf, hwr, hyy_0, hzd]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hcf, hchg, hcr_1, hdl, hep_0, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpb_pos, hpeq, hsc_1, hsf, hwr, hzd]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hg, hg1c_0, hloss, hm, hmp, hpb_1, hpeq, hsf]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, he2_lo, hep0, hg, hg1c_0, hg1c_1, hh, hloss, hm, hmp, hpb_1, hpeq, hratio, hrg_0, hsf, hwr]
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_1, hdeq, he2_lo, hg, hg1c_1, hloss, hpeq, hratio, hrg_0, hsc_1, hsf]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, he2_lo, hg, hg1c_1, hloss, hpeq, hratio, hrg_0, hsc_1, hsf]
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_1, hdeq, he2_lo, hg, hg1c_1, hloss, hpeq, hratio, hrg_0, hsc_1, hsf]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hg, hg1c_0, hloss, hm, hmp, hpb_1, hpeq, hsf]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, he2_lo, hep0, hg, hg1c_0, hg1c_1, hh, hloss, hm, hmp, hpb_1, hpeq, hratio, hrg_0, hsf, hwr]
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_1, hdeq, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmcap, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hyy1, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hdeq, hg, hg1c_1, hloss, ho, hpeq, hratio, hrg_0, hsc_1, hsf, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
            · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hcr_1, hdeq, he2_lo, hg1_0, hg1c_1, hloss, hm, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hg, hg1c_0, hg1c_1, hloss, hmp, hpb_1, hpeq, hsc_0, hsf, hwr]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, he2_lo, hep0, hg, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpeq, hratio, hrg_0, hsc_0, hsf, hwr]
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep_0, hg, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpeq, hsc_0, hsf, hwr]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep_0, hg, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpeq, hsc_0, hsf, hwr]
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_1, hdeq, he2_lo, hep0, hg, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpeq, hratio, hrg_0, hsc_0, hsf, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, hep0, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpb_pos, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · grind only
                · omega
              · rcases hep with hep_0 | hep_0
                · grind only
                · omega
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_1, hdeq, he2_lo, hep0, hg, hg1c_0, hg1c_1, hh, hloss, hm, hmp, hpb_1, hpeq, hratio, hrg_0, hsf, hwr]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hP, hcf, hchg, hdl, he2_lo, hep0, hg, hg1c_0, hg1c_1, hloss, hmp, hpb_1, hpeq, hsc_0, hsf, hwr]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, he2_lo, hep0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsc_0, hsf, hwr, hyy0]
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep_0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_0, hsf, hwr, hyy0]
              · linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_0, hsf, hwr, hyy_0]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hcr_1, hdeq, hdl, hep0, hff, hg1_0, hg1c_1, hh, hloss, hmcap, hpe_0, hpeq, hratio, hrg_0, hsf, hwr, hyd, hyy1, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hdeq, hdl, hep0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hpb_1, hpb_pos, hpe_0, hpeq, hratio, hrg_0, hsf, hwr, hyy1, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hcf, hchg, hcr_0, hdl, he2_lo, hep_0, hff, hg1_0, hg1c_1, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd, hyy_0]
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr_1, hdeq, hep0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsf, hwr, hyy1, hzd]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hg1c_2; omega
    rcases hrg with hrg_0 | hrg_0
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg1c_2, hloss, hm, hpeq, hsc_1, hsf, hwp]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hchg, hcr_0, hdl, he2_lo, hep0, hg1c_2, hloss, hpe_0, hpeq, hsc_1, hsf, hwp, hwr, hzd]
            · linarith only [hDeq, hH, ha, hchg, hcr_0, hdl, he2_lo, hep0, hff, hg1c_0, hg1c_2, hloss, hpb_0, hpe_0, hpeq, hsc_1, hsf, hyd, hyy1]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr_0, hdl, hff, hg1c_0, hg1c_1, hg1c_2, hloss, hmp, hpb_0, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwp, hwr, hyd, hyy1]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hchg, hcr_0, hdl, hep0, hg1c_2, hloss, ho, hpe_0, hpeq, hsc_1, hsf, hwp, hwr, hzd]
            · linarith only [hDeq, hH, hcf, hchg, hcr_0, hdl, hep0, hg1c_0, hg1c_2, hh, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd]
            · linarith only [hDeq, hchg, hcr_1, hdl, hep0, hg, hg1c_2, hloss, ho, hpe_0, hpeq, hsc_1, hsf, hwr, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hchg, hcr_0, hdl, hep0, hg1c_2, hh, hloss, hpb_1, hpb_pos, hpe_0, hpeq, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hcf, hchg, hcr_0, hdl, hep0, hg1c_0, hg1c_2, hh, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd]
            · linarith only [hDeq, hchg, hcr_1, hdl, hep0, hg, hg1c_2, hloss, ho, hpe_0, hpeq, hsc_1, hsf, hwr, hzd]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hdl, hep0, hg, hg1c_0, hg1c_2, hloss, ho, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hzd]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hg1c_1, hg1c_2, hloss, ho, hpeq, hratio, hrg_0, hsc_1, hsf]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hep0, hg1c_0, hg1c_1, hg1c_2, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, hep0, hg1c_2, hloss, ho, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hcf, hchg, hcr_0, hdl, hep0, hg1c_0, hg1c_2, hh, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd]
            · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr_0, hcr_1, hdeq, hep0, hg, hg1c_0, hg1c_1, hg1c_2, hh, hloss, hm, hmp, ho, hpb_1, hpeq, hratio, hrg_0, hsf, hwr, hyd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, hep0, hg1c_2, hloss, ho, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hcf, hchg, hcr_0, hdl, hep0, hg1c_0, hg1c_2, hh, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd]
            · linarith only [hDeq, hchg, hcr_0, hcr_1, hdl, hep0, hff, hg, hg1c_2, hh, hloss, hm, hpb_1, hpb_pos, hpe_1, hpeq, hsf, hwr, hyd, hyy1, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hcr_0, hdeq, hep0, hg1c_0, hg1c_1, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hcr_0, hdeq, hep0, hg1c_0, hg1c_1, hg1c_2, hh, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hyd]
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr_0, hcr_1, hdeq, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsf, hwr, hyd, hyy1, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, hdl, hep0, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpb_pos, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hcf, hchg, hcr_0, hdl, hep0, hg1c_0, hg1c_2, hh, hloss, hm, hmp, ho, hpb_1, hpeq, hsf, hwr, hyd]
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr_0, hcr_1, hdeq, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsf, hwr, hyd, hyy1, hzd]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hg1c_2; omega
    rcases hrg with hrg_0 | hrg_0
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hloss, hm, hpeq, hsc_1, hsf]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hloss, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hzd]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, he2_lo, hep0, hg, hg1c_0, hg1c_2, hloss, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hzd]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hloss, hm, hpeq, hsc_1, hsf]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hP, hcf, hchgLo, hcr_0, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hloss, hpe_0, hpeq, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr_0, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd]
            · linarith only [hDeq, hchgLo, hcr_1, hdl, he2_lo, hep0, hg, hg1_0, hg1c_0, hg1c_2, hloss, hpe_0, hpeq, hsc_1, hsf, hwr, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hP, hcf, hchgLo, hcr_0, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hloss, hpe_0, hpeq, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr_0, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd]
            · linarith only [hDeq, hchgLo, hcr_1, hdl, he2_lo, hep0, hg, hg1_0, hg1c_0, hg1c_2, hloss, hpe_0, hpeq, hsc_1, hsf, hwr, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hH, ha, hcf, hchgLo, hdl, hep0, hg1c_0, hg1c_2, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr_0, hdl, hep0, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr_0, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd]
            · linarith only [hDeq, hH, hchgLo, hcr_0, hcr_1, hdl, he2_lo, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hpe_0, hpeq, hsf, hwr, hyd, hyy1, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr_0, hdl, hep0, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr_0, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd]
            · linarith only [hDeq, hH, hchgLo, hcr_0, hcr_1, hdl, he2_lo, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hpe_0, hpeq, hsf, hwr, hyd, hyy1, hzd]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
