import Mathlib.Tactic.Linarith

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500
set_option linter.unusedVariables false
set_option autoImplicit false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

theorem lossM76419_exception_int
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
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    29 * (loss - k) - 20 * (g1 - R) + 21 * k + 29 * zz ≤ 58 * x + 4 * chg + (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c_0, hg1c_1⟩ | ⟨hg1c_0, hg1c_1, hg1c_2⟩ | ⟨hg1c_0, hg1c_1, hg1c_2⟩
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hg1c_1; omega
    rcases hrg with hrg_0 | hrg_0
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg1c_1, hloss, hm, ho, hpeq, hsc_1, hwp]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1c_0, hg1c_1, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwp, hwr]
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1c_0, hg1c_1, hh, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwp, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hchg, hcr_0, hdl, hep0, hg1c_1, hh, hloss, hpb_1, hpb_pos, hpe_0, hpeq, hsc_1, hsf, hwr, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, ha, hchg, hcr_0, hdl, hep0, hff, hg1_0, hg1c_1, hh, hloss, hm, hpe_1, hpeq, hsf, hyd, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, ha, hchg, hcr_0, hdl, hep_0, hff, hg1_0, hg1c_1, hh, hloss, hpb_1, hpb_pos, hpe_1, hpeq, hsc_0, hsf, hyd, hyy1]
            · linarith only [hDeq, hcf, hchg, hcr_1, hdl, hep0, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpb_pos, hpeq, hsc_1, hsf, hwr, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hm, hmp, hpb_1, hpe_0, hpeq, hwr, hyy1]
          · linarith only [hDeq, hP, ha, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyy1]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hchg, hcr_0, hdl, hep0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hm, hpb_1, hpb_pos, hpe_0, hpeq, hsf, hwr, hyy1, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, ha, hcf, hchg, hcr_0, hdl, hep0, hff, hg1_0, hg1c_1, hh, hloss, hmp, hpb_1, hpb_pos, hpe_0, hpeq, hsf, hwr, hyd, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, ha, hcf, hchg, hcr_0, hdl, hep_0, hff, hg1_0, hg1c_1, hh, hloss, hmp, hpb_1, hpb_pos, hpe_0, hpeq, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hchg, hcr_1, hdl, hep0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hm, hpb_1, hpb_pos, hpe_0, hpeq, hsf, hwr, hyy1, hzd]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hchg, hdl, hep0, hg1c_1, hloss, hm, ho, hpeq, hsc_1, hsf, hwp]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1c_0, hg1c_1, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwp, hwr]
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1c_0, hg1c_1, hh, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwp, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, hep0, hg, hg1c_0, hg1c_1, hh, hloss, hm, hmp, ho, hpb_1, hpeq, hratio, hrg_0, hsf, hwr, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpb_pos, hpeq, hsc_1, hsf, hwp, hwr, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, ha, hcf, hchg, hdl, hep_0, hff, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpb_pos, hpeq, hsc_1, hsf, hwp, hwr, hyy1]
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr_1, hdeq, hep0, hg1c_0, hg1c_1, hh, hloss, hmcap, hmp, hpb_1, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hm, hmp, hpb_1, hpe_0, hpeq, hwr, hyy1]
          · linarith only [hDeq, hP, ha, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyy1]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hdeq, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmcap, hpe_0, hpeq, hratio, hres, hrg_0, hsf, hwr, hyy1, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, ha, hcf, hchg, hcr_0, hdl, hep0, hff, hg1_0, hg1c_1, hh, hloss, hmp, hpb_1, hpb_pos, hpe_0, hpeq, hsf, hwr, hyd, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, ha, hcf, hchg, hcr_0, hdl, hep_0, hff, hg1_0, hg1c_1, hh, hloss, hmp, hpb_1, hpb_pos, hpe_0, hpeq, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_1, hdeq, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmcap, hpe_0, hpeq, hratio, hres, hrg_0, hsf, hwr, hyy1, hzd]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hg1c_2; omega
    rcases hrg with hrg_0 | hrg_0
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
            · linarith only [hDeq, hH, ha, hchg, hcr_0, hdl, he2_lo, hff, hg, hg1c_0, hg1c_2, hloss, hpb_0, hpeq, hsc_1, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hP, hcf, hchg, hcr_0, hdl, he2_lo, hep0, hg1c_1, hloss, hm, hmp, hpb_1, hpeq, hsf, hyd]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
            · linarith only [hDeq, hH, hSeq, hchg, hcr_0, he2_lo, hff, hg1c_0, hg1c_2, hh, hloss, hpeq, hres, hsc_1, hsf, hyd, hyy1]
            · linarith only [hDeq, hH, hchg, hcr_0, hcr_1, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hloss, hm, hpeq, hsc_1, hsf, hyd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_0, hdl, hep_0, hg1c_2, hh, hloss, hm, hpb_1, hpb_pos, hpeq, hsc_1, hsf, hwr, hzd]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_0, hdl, hep_0, hg1c_2, hh, hloss, hm, hpb_1, hpb_pos, hpeq, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hSeq, hchg, hcr_0, he2_lo, hff, hg1c_0, hg1c_2, hh, hloss, hpeq, hres, hsc_1, hsf, hyd, hyy1]
            · linarith only [hDeq, hH, hchg, hcr_0, hcr_1, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hloss, hm, hpeq, hsc_1, hsf, hyd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hH, hP, hSeq, ha, hcf, hchg, hdl, hff, hg1c_0, hg1c_2, hloss, hm, hpb_0, hpe_0, hpeq, hres, hsc_1, hsf, hyy1]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, ha, hchg, hcr_0, hg1c_0, hg1c_2, hloss, hm, hpe_0, hpeq, hres, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hSeq, ha, hchg, hcr_0, hff, hg1c_0, hg1c_2, hh, hloss, hpeq, hres, hsc_1, hsf, hyd, hyy1]
            · linarith only [hDeq, hH, hchg, hcr_0, hcr_1, hdl, he2_lo, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hpe_0, hpeq, hsf, hwr, hyd, hyy1, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, ha, hchg, hcr_0, hg1c_0, hg1c_2, hloss, hm, hpe_0, hpeq, hres, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hSeq, hchg, hcr_0, he2_lo, hff, hg1c_0, hg1c_2, hh, hloss, hpeq, hres, hsc_1, hsf, hyd, hyy1]
            · linarith only [hDeq, hH, hchg, hcr_0, hcr_1, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hloss, hm, hpeq, hsc_1, hsf, hyd]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_0, hdl, hep_0, hg1c_2, hloss, hpe_0, hpeq, hsc_0, hsc_1, hsf, hwr, hzd]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_0, hdl, hep_0, hg1c_2, hloss, hpe_0, hpeq, hsc_0, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hSeq, hcf, hchg, hcr_0, he2_lo, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hmp, hpb_1, hpeq, hres, hsc_1, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr_0, hdl, hff, hg1c_0, hg1c_1, hg1c_2, hloss, hmp, hpb_0, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwp, hwr, hyd, hyy1]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_0, hdl, hep_0, hg1c_2, hloss, hpe_0, hpeq, hsc_0, hsc_1, hsf, hwr, hzd]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_0, hdl, hep_0, hg1c_2, hloss, hpe_0, hpeq, hsc_0, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hSeq, hcf, hchg, hcr_0, he2_lo, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hmp, hpb_1, hpeq, hres, hsc_1, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hchg, hcr_0, hcr_1, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hloss, hpe_0, hpeq, hsc_1, hsf, hwr, hyd, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_0, hdl, hep_0, hg1c_2, hh, hloss, hpb_1, hpb_pos, hpe_0, hpeq, hsc_1, hsf, hwr, hzd]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_0, hdl, hep_0, hg1c_2, hh, hloss, hpb_1, hpb_pos, hpe_0, hpeq, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hSeq, hcf, hchg, hcr_0, he2_lo, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hmp, hpb_1, hpeq, hres, hsc_1, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hSeq, hchg, hcr_0, hcr_1, he2_lo, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hpe_0, hpeq, hres, hsc_1, hsf, hwr, hyd, hyy1, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr_0, hdeq, hdl, hep_0, hg1c_0, hg1c_2, hloss, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hzd]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr_0, hdeq, hdl, hep_0, hg1c_0, hg1c_2, hloss, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hSeq, hcf, hchg, hcr_0, he2_lo, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hres, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr_0, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hloss, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hyd, hzd]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr_0, hdeq, hdl, hep_0, hg1c_0, hg1c_2, hloss, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hzd]
              · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hdeq, hdl, he2_lo, hep0, hff, hg1c_0, hg1c_2, hloss, hpb_0, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hyy_0, hzd]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hh, hloss, hpb_0, hpeq, hratio, hrg_0, hsc_1, hsf, hyd, hzd]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr_0, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hloss, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hyd, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hdeq, hdl, he2_lo, hep0, hff, hg1c_0, hg1c_2, hloss, hpb_1, hpb_pos, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hyy0, hzd]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hdeq, hdl, he2_lo, hep0, hff, hg1c_0, hg1c_2, hloss, hpb_1, hpb_pos, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hyd, hyy0, hzd]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr_0, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hloss, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hyd, hzd]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hg1c_1, hg1c_2, hloss, hpeq, hratio, hrg_0, hsc_1, hsf]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, he2_lo, hep0, hg1c_0, hg1c_1, hg1c_2, hloss, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, he2_lo, hep0, hg1c_2, hloss, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hcf, hchg, hcr_0, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd]
            · linarith only [hDeq, hH, hSeq, hcf, hchg, hcr_0, hcr_1, he2_lo, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hm, hmp, hpb_1, hpeq, hres, hsf, hwr, hyd, hyy1]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, he2_lo, hep0, hg1c_2, hloss, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hcf, hchg, hcr_0, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd]
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_1, hdeq, he2_lo, hep0, hg1c_2, hloss, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, he2_lo, hep0, hff, hg1c_0, hg1c_1, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hyy0]
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, he2_lo, hep0, hff, hg1c_0, hg1c_1, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hyd, hyy0]
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr_0, hcr_1, hdeq, he2_lo, hep0, hg1c_0, hg1c_1, hg1c_2, hh, hloss, hm, hmp, hpb_1, hpeq, hratio, hrg_0, hsf, hwr, hyd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, hep0, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpb_pos, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, he2_lo, hep0, hg1c_0, hg1c_1, hg1c_2, hh, hloss, hmp, hpb_1, hpb_pos, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hyd]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hcr_1, hdeq, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hpe_0, hpeq, hratio, hres, hrg_0, hsf, hwr, hyd, hyy1, hzd]
  · have he2_lo : (0 : ℤ) ≤ e2 := by clear * - ho hsf hg1c_2; omega
    rcases hrg with hrg_0 | hrg_0
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hloss, hm, hpeq, hsc_1, hsf]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchgLo, hdeq, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hloss, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hzd]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, he2_lo, hep0, hg, hg1c_0, hg1c_2, hloss, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hzd]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, he2_lo, hff, hg1c_0, hg1c_2, hh, hloss, hpeq, hres, hsc_1, hsf, hyy1]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hep0, hff, hg, hg1c_1, hg1c_2, hloss, hpb_0, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwp, hwr, hyy1]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, ha, hchgLo, hcr_0, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hpe_0, hpeq, hsc_1, hsf, hwp, hwr, hyy1, hzd]
            · linarith only [hDeq, hH, hSeq, hcf, hchgLo, hcr_0, he2_lo, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hres, hsc_1, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr_0, hcr_1, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hg1c_2, hh, hloss, hmp, hpb_1, hpeq, hsc_1, hsf, hwr, hyd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hchgLo, hcr_0, hdl, he2_lo, hep0, hg, hg1c_0, hg1c_2, hloss, hpe_0, hpeq, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hSeq, hcf, hchgLo, hcr_0, he2_lo, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hres, hsc_1, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr_0, hcr_1, hdl, he2_lo, hep0, hg1c_0, hg1c_1, hg1c_2, hh, hloss, hmp, hpb_1, hpeq, hsc_1, hsf, hwr, hyd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1c_0, hg1c_2, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hres, hsc_1, hsf, hwr]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hcf, hchgLo, hcr_0, hdl, he2_lo, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyy0, hzd]
            · linarith only [hDeq, hH, hSeq, hcf, hchgLo, hcr_0, he2_lo, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hres, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr_0, hcr_1, hdl, he2_lo, hep0, hg1c_0, hg1c_2, hh, hloss, hm, hmp, hpb_1, hpeq, hsf, hwr, hyd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hcf, hchgLo, hcr_0, hdl, hep0, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpb_pos, hpeq, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hcf, hchgLo, hcr_0, hdl, he2_lo, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd, hyy0]
            · linarith only [hDeq, hH, hSeq, hchgLo, hcr_0, hcr_1, he2_lo, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hpe_0, hpeq, hres, hsf, hwr, hyd, hyy1, hzd]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
