import Mathlib.Tactic.Linarith

set_option Elab.async false
set_option maxHeartbeats 17500000
set_option maxRecDepth 6500
set_option linter.unusedVariables false
set_option autoImplicit false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

theorem lossM76419_zero_int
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
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    29 * (loss - k) - 20 * (g1 - R) + 21 * k + 29 * zz ≤ 58 * x + 4 * chg + (58) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c_0, hg1c_1⟩ | ⟨hg1c_0, hg1c_1, hg1c_2⟩ | ⟨hg1c_0, hg1c_1, hg1c_2⟩
  · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hg1c_1; omega
    rcases hrg with hrg_0 | hrg_0
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hcf, hchg, hcr_0, hdl, hep0, hg1c_0, hg1c_1, hloss, hm, hmcap, hmp, hpb_1, hpeq, hsf, hwr, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hmcap, hmp, hpb_1, hpe_1, hpeq, hwr, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep_0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hmcap, hmp, hpb_1, hpe_1, hpeq, hwr, hyy1]
            · linarith only [hDeq, hSeq, hcf, hchg, hcr_1, hff, hg, hg1c_0, hg1c_1, hh, hloss, hm, hmcap, hmp, hpb_1, hpeq, hres, hsf, hwr, hyy1, hzd]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hcf, hchg, hcr_0, hdl, hep0, hg1c_0, hg1c_1, hh, hloss, hm, hmcap, hmp, hpb_1, hpeq, hsf, hwr, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hmp, hpb_1, hpe_1, hpeq, hwr, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, ha, hcf, hchg, hdl, hep_0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hmp, hpb_1, hpeq, hwr, hyy1]
            · linarith only [hDeq, hSeq, hchg, hcr_1, hff, hg, hg1c_1, hh, hloss, hm, hmcap, hpeq, hres, hsc_1, hsf, hwr, hyy1, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hchg, hcr_0, hdl, hep0, hg1c_1, hh, hloss, hm, hpb_1, hpb_pos, hpeq, hsc_1, hsf, hwr, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hpe_1, hpeq, hsc_1, hsf, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep_0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hpe_1, hpeq, hsc_1, hsf, hyy1]
            · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr_1, hff, hg1c_1, hh, hloss, hm, hmcap, hpeq, hres, hsc_1, hsf, hwr, hyy1, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hcf, hchg, hcr_0, hdl, hep0, hg1c_0, hg1c_1, hloss, hm, hmcap, hmp, hpb_1, hpeq, hsf, hwr, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hmcap, hmp, hpb_1, hpe_0, hpeq, hwr, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, ha, hcf, hchg, hdl, hep_0, hg1c_0, hg1c_1, hloss, hm, hmcap, hmp, hpb_1, hpe_0, hpeq, hwr]
            · linarith only [hDeq, hSeq, hcf, hchg, hcr_1, hg1c_0, hg1c_1, hloss, hm, hmcap, hmp, hpb_1, hpe_0, hpeq, hres, hsf, hwr, hzd]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hchg, hcr_0, hdl, hep0, hg1c_1, hloss, hm, hmcap, hpeq, hsc_1, hsf, hwr, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hmcap, hmp, hpb_1, hpe_0, hpeq, hwr, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, ha, hcf, hchg, hdl, hep_0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hmp, hpb_1, hpeq, hwr, hyy1]
            · linarith only [hDeq, hSeq, hchg, hcr_1, hg1_0, hg1c_1, hloss, hm, hmcap, hpe_0, hpeq, hres, hsc_1, hsf, hwr, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hpb_1, hpb_pos, hpe_0, hpeq, hsc_1, hsf, hyy1]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hcf, hchg, hcr_0, hdl, hep0, hg1c_0, hg1c_1, hloss, hm, hmcap, hmp, hpb_1, hpeq, hsf, hwr, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hmcap, hmp, hpb_1, hpe_1, hpeq, hwr, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, ha, hcf, hchg, hdl, hep_0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hmcap, hmp, hpb_1, hpeq, hwr, hyy1]
            · linarith only [hDeq, hSeq, hcf, hchg, hcr_1, hff, hg, hg1c_0, hg1c_1, hh, hloss, hm, hmcap, hmp, hpb_1, hpeq, hres, hsf, hwr, hyy1, hzd]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hchg, hcr_0, hdl, hep0, hg1c_1, hloss, hmcap, hpe_0, hpeq, hsc_1, hsf, hwr, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hmp, hpb_1, hpe_1, hpeq, hwr, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep_0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpe_1, hpeq, hsc_0, hwr, hyy1]
            · linarith only [hDeq, hSeq, hcf, hchg, hcr_1, hep0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hm, hmcap, hmp, hpb_1, hpeq, hres, hsf, hwr, hyy1, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hpb_1, hpb_pos, hpe_1, hpeq, hsc_0, hsc_1, hsf, hyy1]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hcf, hchg, hcr_0, hdl, hep0, hg1c_0, hg1c_1, hloss, hm, hmcap, hmp, hpb_1, hpeq, hsf, hwr, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hmcap, hmp, hpb_1, hpe_0, hpeq, hwr, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, ha, hcf, hchg, hdl, hep_0, hg1c_0, hg1c_1, hloss, hm, hmcap, hmp, hpb_1, hpe_0, hpeq, hwr]
            · linarith only [hDeq, hSeq, hcf, hchg, hcr_1, hg1c_0, hg1c_1, hloss, hm, hmcap, hmp, hpb_1, hpe_0, hpeq, hres, hsf, hwr, hzd]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hchg, hcr_0, hdl, hep0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmcap, hpe_0, hpeq, hsc_1, hsf, hwr, hyy1, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hmcap, hmp, hpb_1, hpe_0, hpeq, hwr, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, ha, hcf, hchg, hcr_0, hdl, hep_0, hff, hg1_0, hg1c_1, hh, hloss, hm, hmp, hpb_1, hpeq, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hSeq, hcf, hchg, hcr_1, hep0, hg1c_0, hg1c_1, hh, hloss, hm, hmcap, hmp, hpb_1, hpe_0, hpeq, hres, hsf, hwr, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpb_pos, hpe_0, hpeq, hsf, hwp, hwr, hyy1]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, hg1c_0, hg1c_1, hloss, hm, hmcap, hmp, hpb_1, hpeq, hratio, hrg_0, hsf, hwr, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hP, hcf, hchg, hcr_0, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hpe_1, hpeq, hsf, hyd, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, hcf, hchg, hcr_0, hdl, hep_0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hpe_1, hpeq, hsf, hyd, hyy1]
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_1, hdeq, hg1c_0, hg1c_1, hloss, hm, hmcap, hmp, ho, hpb_1, hpeq, hratio, hrg_0, hsf, hwr]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hdeq, hg1c_1, hloss, hm, hmcap, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hP, hcf, hchg, hcr_0, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hpe_1, hpeq, hsf, hyd, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, hcf, hchg, hcr_0, hdl, hep_0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hpe_1, hpeq, hsf, hyd, hyy1]
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_1, hdeq, hep0, hg1c_0, hg1c_1, hh, hloss, hm, hmcap, hmp, ho, hpb_1, hpeq, hratio, hrg_0, hsf, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, hep0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hm, hpe_1, hpeq, hratio, hrg_0, hsf, hyy1, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr_0, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hpe_1, hpeq, hres, hsf, hyd, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, hcf, hchg, hcr_0, hdl, hep_0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hpe_1, hpeq, hsf, hyd, hyy1]
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_1, hdeq, hep0, hg1c_1, hh, hloss, hm, ho, hpb_1, hpb_pos, hpeq, hratio, hrg_0, hsc_1, hsf, hwr]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmcap, hpe_0, hpeq, hratio, hrg_0, hsc_0, hsf, hwr, hyy1]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hmcap, hmp, hpb_1, hpe_0, hpeq, hwr, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, ha, hcf, hchg, hdl, hep_0, hg1c_0, hg1c_1, hloss, hm, hmcap, hmp, hpb_1, hpe_0, hpeq, hwr]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hcr_1, hdeq, hg1c_0, hg1c_1, hloss, hm, hmcap, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsf, hwr]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hdeq, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmcap, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hyy1, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmcap, hpe_0, hpeq, hres, hsc_0, hwr, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, hcf, hchg, hcr_0, hdl, hep_0, hff, hg1c_0, hg1c_1, hh, hloss, hpb_0, hpe_0, hpeq, hsc_0, hsf, hyd, hyy1]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hcr_1, hdeq, hep0, hg1c_0, hg1c_1, hh, hloss, hm, hmcap, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsf, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpb_pos, hpe_0, hpeq, hsf, hwp, hwr, hyy1]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hcr_0, hdeq, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsf, hwr, hyy1]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hpe_1, hpeq, hsf, hwp, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep_0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hpe_1, hpeq, hsf, hwp, hyy1]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hcr_0, hcr_1, hdeq, hff, hg1c_0, hg1c_1, hh, hloss, hm, hmcap, hmp, hpb_1, hpeq, hratio, hrg_0, hsf, hwr, hyd, hyy1]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hcr_0, hdeq, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hmcap, hmp, hpb_1, hpeq, hratio, hrg_0, hsf, hwr, hyy1]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hP, hcf, hchg, hcr_0, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hpe_1, hpeq, hsf, hyd, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, hcf, hchg, hcr_0, hdl, hep_0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hpe_1, hpeq, hsf, hyd, hyy1]
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_1, hdeq, hep0, hg1c_0, hg1c_1, hh, hloss, hm, hmcap, hmp, ho, hpb_1, hpeq, hratio, hrg_0, hsf, hwr]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hpb_1, hpb_pos, hpe_1, hpeq, hsc_0, hsc_1, hsf, hyy1]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hcr_0, hdeq, hg1c_0, hg1c_1, hloss, hm, hmcap, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsf, hwr]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hwr, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep_0, hff, hg1c_0, hg1c_1, hh, hloss, hm, hmcap, hmp, hpb_1, hpe_0, hpeq, hwr, hyy1]
            · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hcr_1, hdeq, hff, hg1c_0, hg1c_1, hh, hloss, hm, hmcap, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsf, hwr, hyy1]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hdeq, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmcap, hpe_0, hpeq, hratio, hres, hrg_0, hsf, hwr, hyy1, hzd]
            · rcases hyy with hyy_0 | hyy_0
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hwr, hyy_0]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, ha, hcf, hchg, hcr_0, hdl, hep_0, hff, hg1_0, hg1c_1, hh, hloss, hm, hmp, hpb_1, hpeq, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_1, hdeq, hff, hg, hg1c_0, hg1c_1, hh, hloss, hmcap, hpe_0, hpeq, hratio, hres, hrg_0, hsf, hwr, hyy1, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1c_0, hg1c_1, hh, hloss, hmp, hpb_1, hpb_pos, hpe_0, hpeq, hsf, hwp, hwr, hyy1]
  · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hg1c_2; omega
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
            · linarith only [hDeq, hH, ha, hchg, hcr_0, hdl, hff, hg, hg1c_0, hg1c_2, hh, hloss, hpb_0, hpeq, hsc_1, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hP, ha, hcf, hchg, hcr_0, hdl, hff, hg1c_0, hg1c_1, hg1c_2, hh, hloss, hpb_0, hpeq, hsc_1, hsf, hwr, hyd, hyy1]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
            · linarith only [hDeq, hH, hSeq, ha, hchg, hcr_0, hff, hg1c_0, hg1c_2, hh, hloss, hpeq, hres, hsc_1, hsf, hyd, hyy1]
            · linarith only [hDeq, hH, hSeq, ha, hcf, hchg, hcr_0, hcr_1, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hm, hmp, hpb_1, hpeq, hres, hsf, hwr, hyd, hyy1]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_0, hdl, hep_0, hg1c_2, hh, hloss, hm, hpb_1, hpb_pos, hpeq, hsc_1, hsf, hwr, hzd]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_0, hdl, hep_0, hg1c_2, hh, hloss, hm, hpb_1, hpb_pos, hpeq, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hSeq, ha, hchg, hcr_0, hff, hg1c_0, hg1c_2, hh, hloss, hpeq, hres, hsc_1, hsf, hyd, hyy1]
            · linarith only [hDeq, hH, hSeq, ha, hchg, hcr_0, hcr_1, hff, hg1c_0, hg1c_2, hh, hloss, hpeq, hres, hsc_1, hsf, hyd, hyy1]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hH, hP, ha, hcf, hchg, hdl, hff, hg, hg1c_0, hg1c_2, hloss, hm, hpb_0, hpe_0, hpeq, hsc_1, hsf, hwr, hyy1]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, ha, hchg, hcr_0, hg1c_0, hg1c_2, hloss, hm, hpe_0, hpeq, hres, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hSeq, ha, hchg, hcr_0, hff, hg1c_0, hg1c_2, hh, hloss, hpeq, hres, hsc_1, hsf, hyd, hyy1]
            · linarith only [hDeq, hH, ha, hchg, hcr_0, hcr_1, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hpe_0, hpeq, hsf, hwr, hyd, hyy1, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, ha, hchg, hcr_0, hg1c_0, hg1c_2, hloss, hm, hpe_0, hpeq, hres, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr_0, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpb_pos, hpe_0, hpeq, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hSeq, hchg, hcr_0, hcr_1, hg1c_0, hg1c_2, hloss, hm, ho, hpe_0, hpeq, hres, hsc_1, hsf, hwr, hyd, hzd]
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
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr_0, hdl, hff, hg, hg1c_0, hg1c_2, hloss, hmcap, hmp, hpb_0, hpb_1, hpeq, hsc_1, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, ha, hchg, hcr_0, hdl, hep0, hff, hg1c_0, hg1c_1, hg1c_2, hloss, hpb_0, hpe_0, hpeq, hsc_1, hsf, hwp, hwr, hyd, hyy1]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_0, hdl, hep_0, hg1c_2, hloss, hpe_0, hpeq, hsc_0, hsc_1, hsf, hwr, hzd]
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hchg, hcr_0, hdl, hep_0, hg1c_2, hloss, hpe_0, hpeq, hsc_0, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hSeq, ha, hcf, hchg, hcr_0, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hmp, hpb_1, hpeq, hres, hsc_1, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, ha, hchg, hcr_0, hcr_1, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hpe_0, hpeq, hsc_1, hsf, hwr, hyd, hyy1, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hchg, hcr_0, hdl, hep0, hg1c_2, hh, hloss, hpb_1, hpb_pos, hpe_0, hpeq, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr_0, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hchg, hcr_1, hdl, hep0, hg1c_2, hh, hloss, hpb_1, hpb_pos, hpe_0, hpeq, hsc_1, hsf, hwr, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · rcases lt_trichotomy Vv (-1) with hphase | hphase | hphase <;> omega
                · omega
              · rcases hep with hep_0 | hep_0
                · rcases lt_trichotomy Vv (-1) with hphase | hphase | hphase <;> omega
                · omega
            · linarith only [hDeq, hH, hSeq, ha, hcf, hchg, hcr_0, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hres, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr_0, hdl, hep0, hff, hg1c_0, hg1c_1, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_0, hwr, hyd, hyy1]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · omega
              · rcases hep with hep_0 | hep_0
                · rcases lt_trichotomy Vv (-1) with hphase | hphase | hphase <;> omega
                · omega
            · linarith only [hDeq, hH, hSeq, ha, hcf, hchg, hcr_0, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hres, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr_0, hcr_1, hdeq, hdl, hep0, hff, hg1c_0, hg1c_1, hg1c_2, hh, hloss, hpe_0, hpeq, hratio, hrg_0, hsf, hwr, hyd, hyy1]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr_0, hdeq, hdl, hep_0, hg1c_0, hg1c_2, hh, hloss, hpb_1, hpb_pos, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hzd]
              · rcases hep with hep_0 | hep_0
                · rcases lt_trichotomy Vv (-1) with hphase | hphase | hphase <;> omega
                · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr_0, hdeq, hdl, hep_0, hg1c_0, hg1c_2, hh, hloss, hpb_1, hpb_pos, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hSeq, ha, hcf, hchg, hcr_0, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hres, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, ha, hchg, hcr_0, hcr_1, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hpe_0, hpeq, hsf, hwr, hyd, hyy1, hzd]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hdeq, hff, hg1c_1, hg1c_2, hh, hloss, hpeq, hratio, hrg_0, hsc_1, hsf, hyy1]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hdeq, hep0, hff, hg1c_0, hg1c_1, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hyy1]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hcr_0, hdeq, hep0, hff, hg1c_2, hh, hloss, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hyy1, hzd]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr_0, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hSeq, ha, hchg, hcr_0, hcr_1, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hm, hpe_1, hpeq, hres, hsf, hyd, hyy1]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hcr_0, hdeq, hep0, hff, hg1c_2, hh, hloss, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hyy1, hzd]
            · linarith only [hDeq, hH, ha, hcf, hchg, hcr_0, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hSeq, ha, hchg, hcr_0, hcr_1, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hm, hpe_1, hpeq, hres, hsf, hyd, hyy1]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · by_contra bad
                  have bnd : 29*(loss-k)-20*(g1-R)+21*k+29*zz ≥ 58*x+4*chg+60 := by
                    clear * - hsf hpeq hloss hDeq bad
                    omega
                  have hb0l : (0 : ℤ) ≤ a := by
                    by_contra hp
                    have hb0l : a ≤ (-1 : ℤ) := by clear * - hp; omega
                    linarith only [ha, hb0l]
                  have hb0r : a ≤ (0 : ℤ) := by
                    by_contra hp
                    have hb0r : (1 : ℤ) ≤ a := by clear * - hp; omega
                    linarith only [bnd, hDeq, hH, hSeq, hVeq, hb0r, hcf, hchg, hcr_0, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr]
                  by_cases hcut1 : Vv ≤ (4 : ℤ)
                  · have hb2l : (4 : ℤ) ≤ Vv := by
                      by_contra hp
                      have hb2l : Vv ≤ (3 : ℤ) := by clear * - hp; omega
                      linarith only [bnd, hDeq, hH, hSeq, hVeq, hb0r, hb2l, hcf, hchg, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsf, hwr]
                    have hb2r : Vv ≤ (4 : ℤ) := by
                      by_contra hp
                      have hb2r : (5 : ℤ) ≤ Vv := by clear * - hp; omega
                      linarith only [hb2r, hcut1]
                    have hb3l : (5 : ℤ) ≤ sc := by
                      by_contra hp
                      have hb3l : sc ≤ (4 : ℤ) := by clear * - hp; omega
                      linarith only [hDeq, hH, hSeq, hVeq, hb2l, hb3l, hcf, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmcap, hmp, hpb_1, hpeq, hratio, hrg_0, hsc_1, hsf, hwr]
                    have hb3r : sc ≤ (5 : ℤ) := by
                      by_contra hp
                      have hb3r : (6 : ℤ) ≤ sc := by clear * - hp; omega
                      linarith only [bnd, hDeq, hSeq, hVeq, hb0r, hb3r, hchg, hcr_0, hcut1, hdeq, hg1c_0, hg1c_2, hloss, hmcap, hpe_0, hpeq, hratio, hrg_0, hsf, hwr, hzd]
                    have hb4l : (7 : ℤ) ≤ az := by
                      by_contra hp
                      have hb4l : az ≤ (6 : ℤ) := by clear * - hp; omega
                      linarith only [hDeq, hH, ha, hb2l, hb3r, hb4l, hcf, hg1c_0, hg1c_2, hloss, hmp, hpb_1, hpe_0, hpeq, hratio, hsc_1, hsf, hwr, hzd]
                    have hb4r : az ≤ (7 : ℤ) := by
                      by_contra hp
                      have hb4r : (8 : ℤ) ≤ az := by clear * - hp; omega
                      linarith only [hDeq, hSeq, hVeq, hb2l, hb3r, hb4r, hcf, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmcap, hmp, hpb_1, hpeq, hratio, hrg_0, hsc_1, hsf, hwr]
                    by_cases hcut5 : x ≤ (5 : ℤ)
                    · linarith only [hb3l, hb4l, hcut1, hcut5, hg1c_1, hg1c_2, hratio]
                    · have hcut5 : (6 : ℤ) ≤ x := by clear * - hcut5; omega
                      linarith only [hb2l, hb3r, hb4r, hcut5, hg1c_2, hratio, hzd]
                  · have hcut1 : (5 : ℤ) ≤ Vv := by clear * - hcut1; omega
                    have hb2l : (5 : ℤ) ≤ Vv := by
                      by_contra hp
                      have hb2l : Vv ≤ (4 : ℤ) := by clear * - hp; omega
                      linarith only [hb2l, hcut1]
                    have hb2r : Vv ≤ (5 : ℤ) := by
                      by_contra hp
                      have hb2r : (6 : ℤ) ≤ Vv := by clear * - hp; omega
                      linarith only [bnd, hDeq, hSeq, hVeq, ha, hb2r, hcf, hchg, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr]
                    have hb3l : (7 : ℤ) ≤ sc := by
                      by_contra hp
                      have hb3l : sc ≤ (6 : ℤ) := by clear * - hp; omega
                      linarith only [hDeq, hSeq, hVeq, ha, hb3l, hcf, hcut1, hdeq, hg1c_2, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr]
                    have hb3r : sc ≤ (7 : ℤ) := by
                      by_contra hp
                      have hb3r : (8 : ℤ) ≤ sc := by clear * - hp; omega
                      linarith only [bnd, hDeq, hSeq, hVeq, hb2r, hb3r, hcf, hchg, hcr_0, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmp, hpb_1, hpeq, hratio, hrg_0, hsf]
                    have hb4l : (9 : ℤ) ≤ az := by
                      by_contra hp
                      have hb4l : az ≤ (8 : ℤ) := by clear * - hp; omega
                      linarith only [bnd, hDeq, hSeq, hVeq, hb2r, hb3l, hb4l, hchg, hdeq, hg1c_2, hloss, hpeq, hratio, hsf, hzd]
                    have hb4r : az ≤ (9 : ℤ) := by
                      by_contra hp
                      have hb4r : (10 : ℤ) ≤ az := by clear * - hp; omega
                      linarith only [hDeq, hSeq, hVeq, hb3r, hb4r, hcf, hcut1, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmcap, hmp, hpb_1, hpeq, hratio, hrg_0, hsc_1, hsf, hwr]
                    by_cases hcut5 : x ≤ (7 : ℤ)
                    · linarith only [hb2r, hb3l, hb4l, hcut5, hg1c_1, hg1c_2, hratio]
                    · have hcut5 : (8 : ℤ) ≤ x := by clear * - hcut5; omega
                      linarith only [hb3r, hb4r, hcut1, hcut5, hg1c_2, hratio, hzd]
                · omega
              · rcases hep with hep_0 | hep_0
                · by_contra bad
                  have bnd : 29*(loss-k)-20*(g1-R)+21*k+29*zz ≥ 58*x+4*chg+60 := by
                    clear * - hsf hpeq hloss hDeq bad
                    omega
                  have hb0l : (0 : ℤ) ≤ a := by
                    by_contra hp
                    have hb0l : a ≤ (-1 : ℤ) := by clear * - hp; omega
                    linarith only [ha, hb0l]
                  have hb0r : a ≤ (0 : ℤ) := by
                    by_contra hp
                    have hb0r : (1 : ℤ) ≤ a := by clear * - hp; omega
                    linarith only [bnd, hDeq, hH, hSeq, hVeq, hb0r, hcf, hchg, hcr_0, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr]
                  by_cases hcut1 : Vv ≤ (4 : ℤ)
                  · have hb2l : (4 : ℤ) ≤ Vv := by
                      by_contra hp
                      have hb2l : Vv ≤ (3 : ℤ) := by clear * - hp; omega
                      linarith only [bnd, hDeq, hH, hSeq, hVeq, hb0r, hb2l, hcf, hchg, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsf, hwr]
                    have hb2r : Vv ≤ (4 : ℤ) := by
                      by_contra hp
                      have hb2r : (5 : ℤ) ≤ Vv := by clear * - hp; omega
                      linarith only [hb2r, hcut1]
                    have hb3l : (5 : ℤ) ≤ sc := by
                      by_contra hp
                      have hb3l : sc ≤ (4 : ℤ) := by clear * - hp; omega
                      linarith only [hDeq, hH, hSeq, hVeq, hb2l, hb3l, hcf, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmcap, hmp, hpb_1, hpeq, hratio, hrg_0, hsc_1, hsf, hwr]
                    have hb3r : sc ≤ (5 : ℤ) := by
                      by_contra hp
                      have hb3r : (6 : ℤ) ≤ sc := by clear * - hp; omega
                      linarith only [bnd, hDeq, hSeq, hVeq, hb0r, hb3r, hchg, hcr_0, hcut1, hdeq, hg1c_0, hg1c_2, hloss, hmcap, hpe_0, hpeq, hratio, hrg_0, hsf, hwr, hzd]
                    have hb4l : (7 : ℤ) ≤ az := by
                      by_contra hp
                      have hb4l : az ≤ (6 : ℤ) := by clear * - hp; omega
                      linarith only [hDeq, hH, ha, hb2l, hb3r, hb4l, hcf, hg1c_0, hg1c_2, hloss, hmp, hpb_1, hpe_0, hpeq, hratio, hsc_1, hsf, hwr, hzd]
                    have hb4r : az ≤ (7 : ℤ) := by
                      by_contra hp
                      have hb4r : (8 : ℤ) ≤ az := by clear * - hp; omega
                      linarith only [hDeq, hSeq, hVeq, hb2l, hb3r, hb4r, hcf, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmcap, hmp, hpb_1, hpeq, hratio, hrg_0, hsc_1, hsf, hwr]
                    by_cases hcut5 : x ≤ (5 : ℤ)
                    · linarith only [hb3l, hb4l, hcut1, hcut5, hg1c_1, hg1c_2, hratio]
                    · have hcut5 : (6 : ℤ) ≤ x := by clear * - hcut5; omega
                      linarith only [hb2l, hb3r, hb4r, hcut5, hg1c_2, hratio, hzd]
                  · have hcut1 : (5 : ℤ) ≤ Vv := by clear * - hcut1; omega
                    have hb2l : (5 : ℤ) ≤ Vv := by
                      by_contra hp
                      have hb2l : Vv ≤ (4 : ℤ) := by clear * - hp; omega
                      linarith only [hb2l, hcut1]
                    have hb2r : Vv ≤ (5 : ℤ) := by
                      by_contra hp
                      have hb2r : (6 : ℤ) ≤ Vv := by clear * - hp; omega
                      linarith only [bnd, hDeq, hSeq, hVeq, ha, hb2r, hcf, hchg, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr]
                    have hb3l : (7 : ℤ) ≤ sc := by
                      by_contra hp
                      have hb3l : sc ≤ (6 : ℤ) := by clear * - hp; omega
                      linarith only [hDeq, hSeq, hVeq, ha, hb3l, hcf, hcut1, hdeq, hg1c_2, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr]
                    have hb3r : sc ≤ (7 : ℤ) := by
                      by_contra hp
                      have hb3r : (8 : ℤ) ≤ sc := by clear * - hp; omega
                      linarith only [bnd, hDeq, hSeq, hVeq, hb2r, hb3r, hcf, hchg, hcr_0, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmp, hpb_1, hpeq, hratio, hrg_0, hsf]
                    have hb4l : (9 : ℤ) ≤ az := by
                      by_contra hp
                      have hb4l : az ≤ (8 : ℤ) := by clear * - hp; omega
                      linarith only [bnd, hDeq, hSeq, hVeq, hb2r, hb3l, hb4l, hchg, hdeq, hg1c_2, hloss, hpeq, hratio, hsf, hzd]
                    have hb4r : az ≤ (9 : ℤ) := by
                      by_contra hp
                      have hb4r : (10 : ℤ) ≤ az := by clear * - hp; omega
                      linarith only [hDeq, hSeq, hVeq, hb3r, hb4r, hcf, hcut1, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmcap, hmp, hpb_1, hpeq, hratio, hrg_0, hsc_1, hsf, hwr]
                    by_cases hcut5 : x ≤ (7 : ℤ)
                    · linarith only [hb2r, hb3l, hb4l, hcut5, hg1c_1, hg1c_2, hratio]
                    · have hcut5 : (8 : ℤ) ≤ x := by clear * - hcut5; omega
                      linarith only [hb3r, hb4r, hcut1, hcut5, hg1c_2, hratio, hzd]
                · omega
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hcr_0, hdeq, hff, hg1c_0, hg1c_1, hg1c_2, hh, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchg, hcr_0, hdeq, hff, hg1c_1, hg1c_2, hh, hloss, hmp, hpb_1, hpeq, hratio, hrg_0, hsf, hyd, hyy1]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, hep_0, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_0, hpb_1, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hzd]
              · rcases hep with hep_0 | hep_0
                · by_contra bad
                  have bnd : 29*(loss-k)-20*(g1-R)+21*k+29*zz ≥ 58*x+4*chg+60 := by
                    clear * - hsf hpeq hloss hDeq bad
                    omega
                  have hb0l : (-1 : ℤ) ≤ o := by
                    by_contra hp
                    have hb0l : o ≤ (-2 : ℤ) := by clear * - hp; omega
                    linarith only [hb0l, ho]
                  have hb0r : o ≤ (-1 : ℤ) := by
                    by_contra hp
                    have hb0r : (0 : ℤ) ≤ o := by clear * - hp; omega
                    linarith only [bnd, hDeq, hH, hSeq, hVeq, hb0r, hcf, hchg, hcr_0, hdeq, hep0, hff, hg1c_0, hg1c_1, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hyy_0]
                  have hb1l : (0 : ℤ) ≤ pb := by
                    by_contra hp
                    have hb1l : pb ≤ (-1 : ℤ) := by clear * - hp; omega
                    linarith only [ha, hb0r, hb1l, hep_0, hff, hmcap, hpb_1, hyy1]
                  have hb1r : pb ≤ (0 : ℤ) := by
                    by_contra hp
                    have hb1r : (1 : ℤ) ≤ pb := by clear * - hp; omega
                    linarith only [bnd, hDeq, hH, hSeq, hVeq, hb0r, hb1r, hchg, hcr_0, hdeq, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hyy1, hzd]
                  by_cases hcut2 : Vv ≤ (4 : ℤ)
                  · have hb3l : (4 : ℤ) ≤ Vv := by
                      by_contra hp
                      have hb3l : Vv ≤ (3 : ℤ) := by clear * - hp; omega
                      linarith only [bnd, hDeq, hH, hSeq, hVeq, hb0r, hb1r, hb3l, hcf, hchg, hdeq, hff, hg1c_0, hg1c_1, hg1c_2, hh, hloss, hmcap, hmp, hpe_0, hpeq, hratio, hrg_0, hsf, hwr, hyy1]
                    have hb3r : Vv ≤ (4 : ℤ) := by
                      by_contra hp
                      have hb3r : (5 : ℤ) ≤ Vv := by clear * - hp; omega
                      linarith only [hb3r, hcut2]
                    have hb4l : (5 : ℤ) ≤ sc := by
                      by_contra hp
                      have hb4l : sc ≤ (4 : ℤ) := by clear * - hp; omega
                      linarith only [hDeq, hH, hSeq, hVeq, hb1r, hb3l, hb4l, hcf, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmcap, hmp, hpeq, hratio, hrg_0, hsc_1, hsf, hwr]
                    have hb4r : sc ≤ (5 : ℤ) := by
                      by_contra hp
                      have hb4r : (6 : ℤ) ≤ sc := by clear * - hp; omega
                      linarith only [bnd, hDeq, hSeq, hVeq, hb0r, hb1l, hb4r, hchg, hcr_0, hcut2, hdeq, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsf, hwr, hyy1, hzd]
                    have hb5l : (7 : ℤ) ≤ az := by
                      by_contra hp
                      have hb5l : az ≤ (6 : ℤ) := by clear * - hp; omega
                      linarith only [hDeq, hH, ha, hb1r, hb3l, hb4r, hb5l, hcf, hg1c_0, hg1c_2, hloss, hmp, hpe_0, hpeq, hratio, hsc_1, hsf, hwr, hzd]
                    have hb5r : az ≤ (7 : ℤ) := by
                      by_contra hp
                      have hb5r : (8 : ℤ) ≤ az := by clear * - hp; omega
                      linarith only [hDeq, hSeq, hVeq, hb1r, hb3l, hb4r, hb5r, hcf, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmcap, hmp, hpeq, hratio, hrg_0, hsc_1, hsf, hwr]
                    by_cases hcut6 : x ≤ (5 : ℤ)
                    · linarith only [hb4l, hb5l, hcut2, hcut6, hg1c_1, hg1c_2, hratio]
                    · have hcut6 : (6 : ℤ) ≤ x := by clear * - hcut6; omega
                      linarith only [hb3l, hb4r, hb5r, hcut6, hg1c_2, hratio, hzd]
                  · have hcut2 : (5 : ℤ) ≤ Vv := by clear * - hcut2; omega
                    have hb3l : (5 : ℤ) ≤ Vv := by
                      by_contra hp
                      have hb3l : Vv ≤ (4 : ℤ) := by clear * - hp; omega
                      linarith only [hb3l, hcut2]
                    have hb3r : Vv ≤ (5 : ℤ) := by
                      by_contra hp
                      have hb3r : (6 : ℤ) ≤ Vv := by clear * - hp; omega
                      linarith only [bnd, hDeq, hSeq, hVeq, ha, hb1r, hb3r, hcf, hchg, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmcap, hmp, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr]
                    have hb4l : (7 : ℤ) ≤ sc := by
                      by_contra hp
                      have hb4l : sc ≤ (6 : ℤ) := by clear * - hp; omega
                      linarith only [hDeq, hSeq, hVeq, ha, hb1r, hb4l, hcf, hcut2, hdeq, hg1c_2, hloss, hmcap, hmp, hpe_0, hpeq, hsc_1, hsf, hwr]
                    have hb4r : sc ≤ (7 : ℤ) := by
                      by_contra hp
                      have hb4r : (8 : ℤ) ≤ sc := by clear * - hp; omega
                      linarith only [bnd, hDeq, hSeq, hVeq, hb0r, hb1l, hb3r, hb4r, hcf, hchg, hdeq, hep0, hff, hg1c_0, hg1c_1, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsf, hwr, hyy1]
                    have hb5l : (9 : ℤ) ≤ az := by
                      by_contra hp
                      have hb5l : az ≤ (8 : ℤ) := by clear * - hp; omega
                      linarith only [bnd, hDeq, hSeq, hVeq, hb3r, hb4l, hb5l, hchg, hdeq, hg1c_2, hloss, hpeq, hratio, hsf, hzd]
                    have hb5r : az ≤ (9 : ℤ) := by
                      by_contra hp
                      have hb5r : (10 : ℤ) ≤ az := by clear * - hp; omega
                      linarith only [hDeq, hSeq, hVeq, hb1r, hb4r, hb5r, hcf, hcut2, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmcap, hmp, hpeq, hratio, hrg_0, hsc_1, hsf, hwr]
                    by_cases hcut6 : x ≤ (7 : ℤ)
                    · linarith only [hb3r, hb4l, hb5l, hcut6, hg1c_1, hg1c_2, hratio]
                    · have hcut6 : (8 : ℤ) ≤ x := by clear * - hcut6; omega
                      linarith only [hb4r, hb5r, hcut2, hcut6, hg1c_2, hratio, hzd]
                · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, hep_0, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_0, hpb_1, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hSeq, ha, hcf, hchg, hcr_0, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hres, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hcr_0, hcr_1, hdeq, hep0, hff, hg1c_0, hg1c_1, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hratio, hrg_0, hsf, hwr, hyd, hyy1]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr_0, hdeq, hep0, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpb_pos, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hcr_0, hdeq, hep0, hff, hg1c_0, hg1c_1, hg1c_2, hh, hloss, hmp, hpb_1, hpb_pos, hpe_0, hpeq, hratio, hrg_0, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hSeq, hVeq, hchg, hcr_0, hcr_1, hdeq, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hpe_0, hpeq, hratio, hres, hrg_0, hsf, hwr, hyd, hyy1, hzd]
  · have he2_lo : (-1 : ℤ) ≤ e2 := by clear * - ho hsf hg1c_2; omega
    rcases hrg with hrg_0 | hrg_0
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hH, hP, ha, hcf, hchgLo, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hm, hpeq, hsc_1, hsf, hyy1]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hH, hP, ha, hcf, hchgLo, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hpb_0, hpe_0, hpeq, hsc_1, hsf, hyy1]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hP, ha, hcf, hchgLo, hcr_0, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hpe_0, hpeq, hsc_1, hsf, hwr, hyy1, hzd]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr_0, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchgLo, hcr_0, hdeq, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hpeq, hratio, hrg_0, hsc_0, hsf, hwr, hyd, hyy1, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hcf, hchgLo, hcr_0, hdl, hep0, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpb_pos, hpeq, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr_0, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchgLo, hcr_0, hdeq, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hyd, hyy1, hzd]
        · linarith only [hDeq, hH, hSeq, hVeq, ha, hchgLo, hdeq, hdl, hep0, hff, hg, hg1c_0, hg1c_2, hh, hloss, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwr, hyy1, hzd]
    · rcases hsc with ⟨hsc_0, hsc_1⟩ | ⟨hsc_0, hsc_1⟩
      · linarith only [hDeq, hH, hP, hSeq, ha, hcf, hchgLo, hff, hg1c_0, hg1c_2, hh, hloss, hpeq, hres, hsc_1, hsf, hyy1]
      · rcases hpe with ⟨hpe_0, hpe_1⟩ | hpe_0
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hcf, hchgLo, hdeq, hep0, hff, hg1c_0, hg1c_1, hg1c_2, hloss, hpb_0, hpe_0, hpeq, hratio, hrg_0, hsc_1, hsf, hwp, hyy1]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hP, ha, hcf, hchgLo, hcr_0, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hpe_0, hpeq, hsc_1, hsf, hwr, hyy1, hzd]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr_0, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr_0, hcr_1, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hm, hpe_1, hpeq, hres, hsf, hyd, hyy1]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hcf, hchgLo, hcr_0, hdl, hep0, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpb_pos, hpeq, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr_0, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hchg, hcr_0, hcr_1, hdl, hep0, hff, hg, hg1c_2, hh, hloss, hpb_1, hpb_pos, hpe_1, hpeq, hsc_1, hsf, hwr, hyd, hyy1, hzd]
        · rcases hpb with ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩ | ⟨hpb_0, hpb_1⟩
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · by_contra bad
                  have bnd : 29*(loss-k)-20*(g1-R)+21*k+29*zz ≥ 58*x+4*chg+60 := by
                    clear * - hsf hpeq hloss hDeq bad
                    omega
                  by_cases hcut0 : Vv ≤ (0 : ℤ)
                  · have hb1l : (0 : ℤ) ≤ Vv := by
                      by_contra hp
                      have hb1l : Vv ≤ (-1 : ℤ) := by clear * - hp; omega
                      linarith only [bnd, hDeq, hH, hVeq, hb1l, hcf, hchgLo, hcr_0, hdeq, hdl, hep0, hg1c_0, hg1c_1, hloss, hmp, hpb_1, hpeq, hsc_1, hsf, hwr]
                    have hb1r : Vv ≤ (0 : ℤ) := by
                      by_contra hp
                      have hb1r : (1 : ℤ) ≤ Vv := by clear * - hp; omega
                      linarith only [hb1r, hcut0]
                    have hb2l : (-3 : ℤ) ≤ sc := by
                      by_contra hp
                      have hb2l : sc ≤ (-4 : ℤ) := by clear * - hp; omega
                      linarith only [hDeq, hSeq, hVeq, hb1l, hb2l, hdeq, hdl, hep0, hg1c_2, hloss, hmcap, hpeq, hsc_1, hsf]
                    have hb2r : sc ≤ (-3 : ℤ) := by
                      by_contra hp
                      have hb2r : (-2 : ℤ) ≤ sc := by clear * - hp; omega
                      linarith only [bnd, hDeq, hH, hSeq, hVeq, hb2r, hcf, hchgLo, hcr_0, hcut0, hdeq, hg1c_0, hg1c_1, hloss, hmp, hpb_1, hpeq, hsf]
                    by_cases hcut3 : az ≤ (18 : ℤ)
                    · by_cases hcut4 : x ≤ (13 : ℤ)
                      · by_cases hcut5 : az ≤ (12 : ℤ)
                        · by_cases hcut6 : x ≤ (10 : ℤ)
                          · by_cases hcut7 : az ≤ (10 : ℤ)
                            · linarith only [hDeq, hH, hVeq, ha, hb1l, hb2r, hcut7, hdeq, hdl, hep0, hg1c_0, hg1c_2, hloss, hpe_0, hpeq, hratio, hsc_1, hsf, hzd]
                            · have hcut7 : (11 : ℤ) ≤ az := by clear * - hcut7; omega
                              linarith only [hb2l, hcut0, hcut6, hcut7, hg1c_1, hg1c_2, hratio]
                          · have hcut6 : (11 : ℤ) ≤ x := by clear * - hcut6; omega
                            have hb7l : (11 : ℤ) ≤ x := by
                              by_contra hp
                              have hb7l : x ≤ (10 : ℤ) := by clear * - hp; omega
                              linarith only [hb7l, hcut6]
                            have hb7r : x ≤ (11 : ℤ) := by
                              by_contra hp
                              have hb7r : (12 : ℤ) ≤ x := by clear * - hp; omega
                              linarith only [hb1l, hb2r, hb7r, hcut5, hg1c_2, hratio, hzd]
                            by_cases hcut8 : az ≤ (11 : ℤ)
                            · linarith only [hb1l, hb2r, hcut6, hcut8, hg1c_2, hratio, hzd]
                            · have hcut8 : (12 : ℤ) ≤ az := by clear * - hcut8; omega
                              linarith only [hb2l, hb7r, hcut0, hcut8, hg1c_1, hg1c_2, hratio]
                        · have hcut5 : (13 : ℤ) ≤ az := by clear * - hcut5; omega
                          have hb6l : (13 : ℤ) ≤ x := by
                            by_contra hp
                            have hb6l : x ≤ (12 : ℤ) := by clear * - hp; omega
                            linarith only [hb2l, hb6l, hcut0, hcut5, hg1c_1, hg1c_2, hratio]
                          have hb6r : x ≤ (13 : ℤ) := by
                            by_contra hp
                            have hb6r : (14 : ℤ) ≤ x := by clear * - hp; omega
                            linarith only [hb6r, hcut4]
                          by_cases hcut7 : az ≤ (13 : ℤ)
                          · linarith only [hb1l, hb2r, hb6l, hcut7, hg1c_2, hratio, hzd]
                          · have hcut7 : (14 : ℤ) ≤ az := by clear * - hcut7; omega
                            linarith only [hb2l, hcut0, hcut4, hcut7, hg1c_1, hg1c_2, hratio]
                      · have hcut4 : (14 : ℤ) ≤ x := by clear * - hcut4; omega
                        by_cases hcut5 : x ≤ (15 : ℤ)
                        · have hb6l : (15 : ℤ) ≤ az := by
                            by_contra hp
                            have hb6l : az ≤ (14 : ℤ) := by clear * - hp; omega
                            linarith only [hb1l, hb2r, hb6l, hcut4, hg1c_2, hratio, hzd]
                          have hb6r : az ≤ (15 : ℤ) := by
                            by_contra hp
                            have hb6r : (16 : ℤ) ≤ az := by clear * - hp; omega
                            linarith only [hb2l, hb6r, hcut0, hcut5, hg1c_1, hg1c_2, hratio]
                          by_cases hcut7 : x ≤ (14 : ℤ)
                          · linarith only [hb2l, hb6l, hcut0, hcut7, hg1c_1, hg1c_2, hratio]
                          · have hcut7 : (15 : ℤ) ≤ x := by clear * - hcut7; omega
                            linarith only [hb1l, hb2r, hb6r, hcut7, hg1c_2, hratio, hzd]
                        · have hcut5 : (16 : ℤ) ≤ x := by clear * - hcut5; omega
                          by_cases hcut6 : x ≤ (16 : ℤ)
                          · by_cases hcut7 : az ≤ (16 : ℤ)
                            · linarith only [hb1l, hb2r, hcut5, hcut7, hg1c_2, hratio, hzd]
                            · have hcut7 : (17 : ℤ) ≤ az := by clear * - hcut7; omega
                              linarith only [hb2l, hcut0, hcut6, hcut7, hg1c_1, hg1c_2, hratio]
                          · have hcut6 : (17 : ℤ) ≤ x := by clear * - hcut6; omega
                            have hb7l : (17 : ℤ) ≤ x := by
                              by_contra hp
                              have hb7l : x ≤ (16 : ℤ) := by clear * - hp; omega
                              linarith only [hb7l, hcut6]
                            have hb7r : x ≤ (17 : ℤ) := by
                              by_contra hp
                              have hb7r : (18 : ℤ) ≤ x := by clear * - hp; omega
                              linarith only [hb1l, hb2r, hb7r, hcut3, hg1c_2, hratio, hzd]
                            by_cases hcut8 : az ≤ (17 : ℤ)
                            · linarith only [hb1l, hb2r, hcut6, hcut8, hg1c_2, hratio, hzd]
                            · have hcut8 : (18 : ℤ) ≤ az := by clear * - hcut8; omega
                              linarith only [hb2l, hb7r, hcut0, hcut8, hg1c_1, hg1c_2, hratio]
                    · have hcut3 : (19 : ℤ) ≤ az := by clear * - hcut3; omega
                      by_cases hcut4 : x ≤ (22 : ℤ)
                      · by_cases hcut5 : x ≤ (20 : ℤ)
                        · by_cases hcut6 : x ≤ (19 : ℤ)
                          · have hb7l : (19 : ℤ) ≤ x := by
                              by_contra hp
                              have hb7l : x ≤ (18 : ℤ) := by clear * - hp; omega
                              linarith only [hb2l, hb7l, hcut0, hcut3, hg1c_1, hg1c_2, hratio]
                            have hb7r : x ≤ (19 : ℤ) := by
                              by_contra hp
                              have hb7r : (20 : ℤ) ≤ x := by clear * - hp; omega
                              linarith only [hb7r, hcut6]
                            by_cases hcut8 : az ≤ (19 : ℤ)
                            · linarith only [hb1l, hb2r, hb7l, hcut8, hg1c_2, hratio, hzd]
                            · have hcut8 : (20 : ℤ) ≤ az := by clear * - hcut8; omega
                              linarith only [hb2l, hcut0, hcut6, hcut8, hg1c_1, hg1c_2, hratio]
                          · have hcut6 : (20 : ℤ) ≤ x := by clear * - hcut6; omega
                            by_cases hcut7 : az ≤ (20 : ℤ)
                            · linarith only [hb1l, hb2r, hcut6, hcut7, hg1c_2, hratio, hzd]
                            · have hcut7 : (21 : ℤ) ≤ az := by clear * - hcut7; omega
                              linarith only [hb2l, hcut0, hcut5, hcut7, hg1c_1, hg1c_2, hratio]
                        · have hcut5 : (21 : ℤ) ≤ x := by clear * - hcut5; omega
                          have hb6l : (22 : ℤ) ≤ az := by
                            by_contra hp
                            have hb6l : az ≤ (21 : ℤ) := by clear * - hp; omega
                            linarith only [hb1l, hb2r, hb6l, hcut5, hg1c_2, hratio, hzd]
                          have hb6r : az ≤ (22 : ℤ) := by
                            by_contra hp
                            have hb6r : (23 : ℤ) ≤ az := by clear * - hp; omega
                            linarith only [hb2l, hb6r, hcut0, hcut4, hg1c_1, hg1c_2, hratio]
                          by_cases hcut7 : x ≤ (21 : ℤ)
                          · linarith only [hb2l, hb6l, hcut0, hcut7, hg1c_1, hg1c_2, hratio]
                          · have hcut7 : (22 : ℤ) ≤ x := by clear * - hcut7; omega
                            linarith only [hb1l, hb2r, hb6r, hcut7, hg1c_2, hratio, hzd]
                      · have hcut4 : (23 : ℤ) ≤ x := by clear * - hcut4; omega
                        by_cases hcut5 : az ≤ (24 : ℤ)
                        · have hb6l : (23 : ℤ) ≤ x := by
                            by_contra hp
                            have hb6l : x ≤ (22 : ℤ) := by clear * - hp; omega
                            linarith only [hb6l, hcut4]
                          have hb6r : x ≤ (23 : ℤ) := by
                            by_contra hp
                            have hb6r : (24 : ℤ) ≤ x := by clear * - hp; omega
                            linarith only [hb1l, hb2r, hb6r, hcut5, hg1c_2, hratio, hzd]
                          by_cases hcut7 : az ≤ (23 : ℤ)
                          · linarith only [hb1l, hb2r, hcut4, hcut7, hg1c_2, hratio, hzd]
                          · have hcut7 : (24 : ℤ) ≤ az := by clear * - hcut7; omega
                            linarith only [hb2l, hb6r, hcut0, hcut7, hg1c_1, hg1c_2, hratio]
                        · have hcut5 : (25 : ℤ) ≤ az := by clear * - hcut5; omega
                          have hb6l : (25 : ℤ) ≤ x := by
                            by_contra hp
                            have hb6l : x ≤ (24 : ℤ) := by clear * - hp; omega
                            linarith only [hb2l, hb6l, hcut0, hcut5, hg1c_1, hg1c_2, hratio]
                          have hb6r : x ≤ (25 : ℤ) := by
                            by_contra hp
                            have hb6r : (26 : ℤ) ≤ x := by clear * - hp; omega
                            linarith only [bnd, hDeq, hSeq, hVeq, hb2l, hb6r, hcf, hchgLo, hcut0, hdeq, hg1c_0, hg1c_2, hloss, hmcap, hmp, hpb_1, hpeq, hsc_1, hsf, hwr]
                          by_cases hcut7 : az ≤ (25 : ℤ)
                          · linarith only [hb1l, hb2r, hb6l, hcut7, hg1c_2, hratio, hzd]
                          · have hcut7 : (26 : ℤ) ≤ az := by clear * - hcut7; omega
                            linarith only [hb2l, hb6r, hcut0, hcut7, hg1c_1, hg1c_2, hratio]
                  · have hcut0 : (1 : ℤ) ≤ Vv := by clear * - hcut0; omega
                    have hb1l : (1 : ℤ) ≤ Vv := by
                      by_contra hp
                      have hb1l : Vv ≤ (0 : ℤ) := by clear * - hp; omega
                      linarith only [hb1l, hcut0]
                    have hb1r : Vv ≤ (1 : ℤ) := by
                      by_contra hp
                      have hb1r : (2 : ℤ) ≤ Vv := by clear * - hp; omega
                      linarith only [bnd, hDeq, hH, hVeq, ha, hb1r, hcf, hchgLo, hdeq, hg1c_0, hg1c_2, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr]
                    have hb2l : (-1 : ℤ) ≤ sc := by
                      by_contra hp
                      have hb2l : sc ≤ (-2 : ℤ) := by clear * - hp; omega
                      linarith only [hDeq, hSeq, hVeq, ha, hb2l, hcf, hcut0, hdeq, hg1c_2, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr]
                    have hb2r : sc ≤ (-1 : ℤ) := by
                      by_contra hp
                      have hb2r : (0 : ℤ) ≤ sc := by clear * - hp; omega
                      linarith only [bnd, hDeq, hH, hSeq, hVeq, hb1r, hb2r, hcf, hchgLo, hcr_0, hdeq, hg1c_0, hg1c_1, hloss, hmp, hpb_1, hpeq, hsf]
                    by_cases hcut3 : az ≤ (14 : ℤ)
                    · by_cases hcut4 : x ≤ (11 : ℤ)
                      · have hb5l : (11 : ℤ) ≤ az := by
                          by_contra hp
                          have hb5l : az ≤ (10 : ℤ) := by clear * - hp; omega
                          linarith only [hDeq, hH, ha, hb2r, hb5l, hcf, hcut0, hg1c_0, hg1c_2, hloss, hmp, hpb_1, hpe_0, hpeq, hratio, hsc_1, hsf, hwr, hzd]
                        have hb5r : az ≤ (11 : ℤ) := by
                          by_contra hp
                          have hb5r : (12 : ℤ) ≤ az := by clear * - hp; omega
                          linarith only [hb1r, hb2l, hb5r, hcut4, hg1c_1, hg1c_2, hratio]
                        by_cases hcut6 : x ≤ (10 : ℤ)
                        · linarith only [hb1r, hb2l, hb5l, hcut6, hg1c_1, hg1c_2, hratio]
                        · have hcut6 : (11 : ℤ) ≤ x := by clear * - hcut6; omega
                          linarith only [hb2r, hb5r, hcut0, hcut6, hg1c_2, hratio, hzd]
                      · have hcut4 : (12 : ℤ) ≤ x := by clear * - hcut4; omega
                        by_cases hcut5 : x ≤ (12 : ℤ)
                        · by_cases hcut6 : az ≤ (12 : ℤ)
                          · linarith only [hb2r, hcut0, hcut4, hcut6, hg1c_2, hratio, hzd]
                          · have hcut6 : (13 : ℤ) ≤ az := by clear * - hcut6; omega
                            linarith only [hb1r, hb2l, hcut5, hcut6, hg1c_1, hg1c_2, hratio]
                        · have hcut5 : (13 : ℤ) ≤ x := by clear * - hcut5; omega
                          have hb6l : (13 : ℤ) ≤ x := by
                            by_contra hp
                            have hb6l : x ≤ (12 : ℤ) := by clear * - hp; omega
                            linarith only [hb6l, hcut5]
                          have hb6r : x ≤ (13 : ℤ) := by
                            by_contra hp
                            have hb6r : (14 : ℤ) ≤ x := by clear * - hp; omega
                            linarith only [hb2r, hb6r, hcut0, hcut3, hg1c_2, hratio, hzd]
                          by_cases hcut7 : az ≤ (13 : ℤ)
                          · linarith only [hb2r, hcut0, hcut5, hcut7, hg1c_2, hratio, hzd]
                          · have hcut7 : (14 : ℤ) ≤ az := by clear * - hcut7; omega
                            linarith only [hb1r, hb2l, hb6r, hcut7, hg1c_1, hg1c_2, hratio]
                    · have hcut3 : (15 : ℤ) ≤ az := by clear * - hcut3; omega
                      by_cases hcut4 : x ≤ (16 : ℤ)
                      · by_cases hcut5 : x ≤ (15 : ℤ)
                        · have hb6l : (15 : ℤ) ≤ x := by
                            by_contra hp
                            have hb6l : x ≤ (14 : ℤ) := by clear * - hp; omega
                            linarith only [hb1r, hb2l, hb6l, hcut3, hg1c_1, hg1c_2, hratio]
                          have hb6r : x ≤ (15 : ℤ) := by
                            by_contra hp
                            have hb6r : (16 : ℤ) ≤ x := by clear * - hp; omega
                            linarith only [hb6r, hcut5]
                          by_cases hcut7 : az ≤ (15 : ℤ)
                          · linarith only [hb2r, hb6l, hcut0, hcut7, hg1c_2, hratio, hzd]
                          · have hcut7 : (16 : ℤ) ≤ az := by clear * - hcut7; omega
                            linarith only [hb1r, hb2l, hcut5, hcut7, hg1c_1, hg1c_2, hratio]
                        · have hcut5 : (16 : ℤ) ≤ x := by clear * - hcut5; omega
                          by_cases hcut6 : az ≤ (16 : ℤ)
                          · linarith only [hb2r, hcut0, hcut5, hcut6, hg1c_2, hratio, hzd]
                          · have hcut6 : (17 : ℤ) ≤ az := by clear * - hcut6; omega
                            linarith only [hb1r, hb2l, hcut4, hcut6, hg1c_1, hg1c_2, hratio]
                      · have hcut4 : (17 : ℤ) ≤ x := by clear * - hcut4; omega
                        by_cases hcut5 : az ≤ (17 : ℤ)
                        · linarith only [hb2r, hcut0, hcut4, hcut5, hg1c_2, hratio, hzd]
                        · have hcut5 : (18 : ℤ) ≤ az := by clear * - hcut5; omega
                          linarith only [bnd, hDeq, hSeq, hVeq, hb1r, hb2l, hcf, hchgLo, hcut5, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmcap, hmp, hpb_1, hpeq, hratio, hsc_1, hsf, hwr]
                · omega
              · rcases hep with hep_0 | hep_0
                · by_contra bad
                  have bnd : 29*(loss-k)-20*(g1-R)+21*k+29*zz ≥ 58*x+4*chg+60 := by
                    clear * - hsf hpeq hloss hDeq bad
                    omega
                  by_cases hcut0 : Vv ≤ (0 : ℤ)
                  · have hb1l : (0 : ℤ) ≤ Vv := by
                      by_contra hp
                      have hb1l : Vv ≤ (-1 : ℤ) := by clear * - hp; omega
                      linarith only [bnd, hDeq, hH, hVeq, hb1l, hcf, hchgLo, hcr_0, hdeq, hdl, hep0, hg1c_0, hg1c_1, hloss, hmp, hpb_1, hpeq, hsc_1, hsf, hwr]
                    have hb1r : Vv ≤ (0 : ℤ) := by
                      by_contra hp
                      have hb1r : (1 : ℤ) ≤ Vv := by clear * - hp; omega
                      linarith only [hb1r, hcut0]
                    have hb2l : (-3 : ℤ) ≤ sc := by
                      by_contra hp
                      have hb2l : sc ≤ (-4 : ℤ) := by clear * - hp; omega
                      linarith only [hDeq, hSeq, hVeq, hb1l, hb2l, hdeq, hdl, hep0, hg1c_2, hloss, hmcap, hpeq, hsc_1, hsf]
                    have hb2r : sc ≤ (-3 : ℤ) := by
                      by_contra hp
                      have hb2r : (-2 : ℤ) ≤ sc := by clear * - hp; omega
                      linarith only [bnd, hDeq, hH, hSeq, hVeq, hb2r, hcf, hchgLo, hcr_0, hcut0, hdeq, hg1c_0, hg1c_1, hloss, hmp, hpb_1, hpeq, hsf]
                    by_cases hcut3 : az ≤ (18 : ℤ)
                    · by_cases hcut4 : x ≤ (13 : ℤ)
                      · by_cases hcut5 : az ≤ (12 : ℤ)
                        · by_cases hcut6 : x ≤ (10 : ℤ)
                          · by_cases hcut7 : az ≤ (10 : ℤ)
                            · linarith only [hDeq, hH, hVeq, ha, hb1l, hb2r, hcut7, hdeq, hdl, hep0, hg1c_0, hg1c_2, hloss, hpe_0, hpeq, hratio, hsc_1, hsf, hzd]
                            · have hcut7 : (11 : ℤ) ≤ az := by clear * - hcut7; omega
                              linarith only [hb2l, hcut0, hcut6, hcut7, hg1c_1, hg1c_2, hratio]
                          · have hcut6 : (11 : ℤ) ≤ x := by clear * - hcut6; omega
                            have hb7l : (11 : ℤ) ≤ x := by
                              by_contra hp
                              have hb7l : x ≤ (10 : ℤ) := by clear * - hp; omega
                              linarith only [hb7l, hcut6]
                            have hb7r : x ≤ (11 : ℤ) := by
                              by_contra hp
                              have hb7r : (12 : ℤ) ≤ x := by clear * - hp; omega
                              linarith only [hb1l, hb2r, hb7r, hcut5, hg1c_2, hratio, hzd]
                            by_cases hcut8 : az ≤ (11 : ℤ)
                            · linarith only [hb1l, hb2r, hcut6, hcut8, hg1c_2, hratio, hzd]
                            · have hcut8 : (12 : ℤ) ≤ az := by clear * - hcut8; omega
                              linarith only [hb2l, hb7r, hcut0, hcut8, hg1c_1, hg1c_2, hratio]
                        · have hcut5 : (13 : ℤ) ≤ az := by clear * - hcut5; omega
                          have hb6l : (13 : ℤ) ≤ x := by
                            by_contra hp
                            have hb6l : x ≤ (12 : ℤ) := by clear * - hp; omega
                            linarith only [hb2l, hb6l, hcut0, hcut5, hg1c_1, hg1c_2, hratio]
                          have hb6r : x ≤ (13 : ℤ) := by
                            by_contra hp
                            have hb6r : (14 : ℤ) ≤ x := by clear * - hp; omega
                            linarith only [hb6r, hcut4]
                          by_cases hcut7 : az ≤ (13 : ℤ)
                          · linarith only [hb1l, hb2r, hb6l, hcut7, hg1c_2, hratio, hzd]
                          · have hcut7 : (14 : ℤ) ≤ az := by clear * - hcut7; omega
                            linarith only [hb2l, hcut0, hcut4, hcut7, hg1c_1, hg1c_2, hratio]
                      · have hcut4 : (14 : ℤ) ≤ x := by clear * - hcut4; omega
                        by_cases hcut5 : x ≤ (15 : ℤ)
                        · have hb6l : (15 : ℤ) ≤ az := by
                            by_contra hp
                            have hb6l : az ≤ (14 : ℤ) := by clear * - hp; omega
                            linarith only [hb1l, hb2r, hb6l, hcut4, hg1c_2, hratio, hzd]
                          have hb6r : az ≤ (15 : ℤ) := by
                            by_contra hp
                            have hb6r : (16 : ℤ) ≤ az := by clear * - hp; omega
                            linarith only [hb2l, hb6r, hcut0, hcut5, hg1c_1, hg1c_2, hratio]
                          by_cases hcut7 : x ≤ (14 : ℤ)
                          · linarith only [hb2l, hb6l, hcut0, hcut7, hg1c_1, hg1c_2, hratio]
                          · have hcut7 : (15 : ℤ) ≤ x := by clear * - hcut7; omega
                            linarith only [hb1l, hb2r, hb6r, hcut7, hg1c_2, hratio, hzd]
                        · have hcut5 : (16 : ℤ) ≤ x := by clear * - hcut5; omega
                          by_cases hcut6 : x ≤ (16 : ℤ)
                          · by_cases hcut7 : az ≤ (16 : ℤ)
                            · linarith only [hb1l, hb2r, hcut5, hcut7, hg1c_2, hratio, hzd]
                            · have hcut7 : (17 : ℤ) ≤ az := by clear * - hcut7; omega
                              linarith only [hb2l, hcut0, hcut6, hcut7, hg1c_1, hg1c_2, hratio]
                          · have hcut6 : (17 : ℤ) ≤ x := by clear * - hcut6; omega
                            have hb7l : (17 : ℤ) ≤ x := by
                              by_contra hp
                              have hb7l : x ≤ (16 : ℤ) := by clear * - hp; omega
                              linarith only [hb7l, hcut6]
                            have hb7r : x ≤ (17 : ℤ) := by
                              by_contra hp
                              have hb7r : (18 : ℤ) ≤ x := by clear * - hp; omega
                              linarith only [hb1l, hb2r, hb7r, hcut3, hg1c_2, hratio, hzd]
                            by_cases hcut8 : az ≤ (17 : ℤ)
                            · linarith only [hb1l, hb2r, hcut6, hcut8, hg1c_2, hratio, hzd]
                            · have hcut8 : (18 : ℤ) ≤ az := by clear * - hcut8; omega
                              linarith only [hb2l, hb7r, hcut0, hcut8, hg1c_1, hg1c_2, hratio]
                    · have hcut3 : (19 : ℤ) ≤ az := by clear * - hcut3; omega
                      by_cases hcut4 : x ≤ (22 : ℤ)
                      · by_cases hcut5 : x ≤ (20 : ℤ)
                        · by_cases hcut6 : x ≤ (19 : ℤ)
                          · have hb7l : (19 : ℤ) ≤ x := by
                              by_contra hp
                              have hb7l : x ≤ (18 : ℤ) := by clear * - hp; omega
                              linarith only [hb2l, hb7l, hcut0, hcut3, hg1c_1, hg1c_2, hratio]
                            have hb7r : x ≤ (19 : ℤ) := by
                              by_contra hp
                              have hb7r : (20 : ℤ) ≤ x := by clear * - hp; omega
                              linarith only [hb7r, hcut6]
                            by_cases hcut8 : az ≤ (19 : ℤ)
                            · linarith only [hb1l, hb2r, hb7l, hcut8, hg1c_2, hratio, hzd]
                            · have hcut8 : (20 : ℤ) ≤ az := by clear * - hcut8; omega
                              linarith only [hb2l, hcut0, hcut6, hcut8, hg1c_1, hg1c_2, hratio]
                          · have hcut6 : (20 : ℤ) ≤ x := by clear * - hcut6; omega
                            by_cases hcut7 : az ≤ (20 : ℤ)
                            · linarith only [hb1l, hb2r, hcut6, hcut7, hg1c_2, hratio, hzd]
                            · have hcut7 : (21 : ℤ) ≤ az := by clear * - hcut7; omega
                              linarith only [hb2l, hcut0, hcut5, hcut7, hg1c_1, hg1c_2, hratio]
                        · have hcut5 : (21 : ℤ) ≤ x := by clear * - hcut5; omega
                          have hb6l : (22 : ℤ) ≤ az := by
                            by_contra hp
                            have hb6l : az ≤ (21 : ℤ) := by clear * - hp; omega
                            linarith only [hb1l, hb2r, hb6l, hcut5, hg1c_2, hratio, hzd]
                          have hb6r : az ≤ (22 : ℤ) := by
                            by_contra hp
                            have hb6r : (23 : ℤ) ≤ az := by clear * - hp; omega
                            linarith only [hb2l, hb6r, hcut0, hcut4, hg1c_1, hg1c_2, hratio]
                          by_cases hcut7 : x ≤ (21 : ℤ)
                          · linarith only [hb2l, hb6l, hcut0, hcut7, hg1c_1, hg1c_2, hratio]
                          · have hcut7 : (22 : ℤ) ≤ x := by clear * - hcut7; omega
                            linarith only [hb1l, hb2r, hb6r, hcut7, hg1c_2, hratio, hzd]
                      · have hcut4 : (23 : ℤ) ≤ x := by clear * - hcut4; omega
                        by_cases hcut5 : az ≤ (24 : ℤ)
                        · have hb6l : (23 : ℤ) ≤ x := by
                            by_contra hp
                            have hb6l : x ≤ (22 : ℤ) := by clear * - hp; omega
                            linarith only [hb6l, hcut4]
                          have hb6r : x ≤ (23 : ℤ) := by
                            by_contra hp
                            have hb6r : (24 : ℤ) ≤ x := by clear * - hp; omega
                            linarith only [hb1l, hb2r, hb6r, hcut5, hg1c_2, hratio, hzd]
                          by_cases hcut7 : az ≤ (23 : ℤ)
                          · linarith only [hb1l, hb2r, hcut4, hcut7, hg1c_2, hratio, hzd]
                          · have hcut7 : (24 : ℤ) ≤ az := by clear * - hcut7; omega
                            linarith only [hb2l, hb6r, hcut0, hcut7, hg1c_1, hg1c_2, hratio]
                        · have hcut5 : (25 : ℤ) ≤ az := by clear * - hcut5; omega
                          have hb6l : (25 : ℤ) ≤ x := by
                            by_contra hp
                            have hb6l : x ≤ (24 : ℤ) := by clear * - hp; omega
                            linarith only [hb2l, hb6l, hcut0, hcut5, hg1c_1, hg1c_2, hratio]
                          have hb6r : x ≤ (25 : ℤ) := by
                            by_contra hp
                            have hb6r : (26 : ℤ) ≤ x := by clear * - hp; omega
                            linarith only [bnd, hDeq, hSeq, hVeq, hb2l, hb6r, hcf, hchgLo, hcut0, hdeq, hg1c_0, hg1c_2, hloss, hmcap, hmp, hpb_1, hpeq, hsc_1, hsf, hwr]
                          by_cases hcut7 : az ≤ (25 : ℤ)
                          · linarith only [hb1l, hb2r, hb6l, hcut7, hg1c_2, hratio, hzd]
                          · have hcut7 : (26 : ℤ) ≤ az := by clear * - hcut7; omega
                            linarith only [hb2l, hb6r, hcut0, hcut7, hg1c_1, hg1c_2, hratio]
                  · have hcut0 : (1 : ℤ) ≤ Vv := by clear * - hcut0; omega
                    have hb1l : (1 : ℤ) ≤ Vv := by
                      by_contra hp
                      have hb1l : Vv ≤ (0 : ℤ) := by clear * - hp; omega
                      linarith only [hb1l, hcut0]
                    have hb1r : Vv ≤ (1 : ℤ) := by
                      by_contra hp
                      have hb1r : (2 : ℤ) ≤ Vv := by clear * - hp; omega
                      linarith only [bnd, hDeq, hH, hVeq, ha, hb1r, hcf, hchgLo, hdeq, hg1c_0, hg1c_2, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr]
                    have hb2l : (-1 : ℤ) ≤ sc := by
                      by_contra hp
                      have hb2l : sc ≤ (-2 : ℤ) := by clear * - hp; omega
                      linarith only [hDeq, hSeq, hVeq, ha, hb2l, hcf, hcut0, hdeq, hg1c_2, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr]
                    have hb2r : sc ≤ (-1 : ℤ) := by
                      by_contra hp
                      have hb2r : (0 : ℤ) ≤ sc := by clear * - hp; omega
                      linarith only [bnd, hDeq, hH, hSeq, hVeq, hb1r, hb2r, hcf, hchgLo, hcr_0, hdeq, hg1c_0, hg1c_1, hloss, hmp, hpb_1, hpeq, hsf]
                    by_cases hcut3 : az ≤ (14 : ℤ)
                    · by_cases hcut4 : x ≤ (11 : ℤ)
                      · have hb5l : (11 : ℤ) ≤ az := by
                          by_contra hp
                          have hb5l : az ≤ (10 : ℤ) := by clear * - hp; omega
                          linarith only [hDeq, hH, ha, hb2r, hb5l, hcf, hcut0, hg1c_0, hg1c_2, hloss, hmp, hpb_1, hpe_0, hpeq, hratio, hsc_1, hsf, hwr, hzd]
                        have hb5r : az ≤ (11 : ℤ) := by
                          by_contra hp
                          have hb5r : (12 : ℤ) ≤ az := by clear * - hp; omega
                          linarith only [hb1r, hb2l, hb5r, hcut4, hg1c_1, hg1c_2, hratio]
                        by_cases hcut6 : x ≤ (10 : ℤ)
                        · linarith only [hb1r, hb2l, hb5l, hcut6, hg1c_1, hg1c_2, hratio]
                        · have hcut6 : (11 : ℤ) ≤ x := by clear * - hcut6; omega
                          linarith only [hb2r, hb5r, hcut0, hcut6, hg1c_2, hratio, hzd]
                      · have hcut4 : (12 : ℤ) ≤ x := by clear * - hcut4; omega
                        by_cases hcut5 : x ≤ (12 : ℤ)
                        · by_cases hcut6 : az ≤ (12 : ℤ)
                          · linarith only [hb2r, hcut0, hcut4, hcut6, hg1c_2, hratio, hzd]
                          · have hcut6 : (13 : ℤ) ≤ az := by clear * - hcut6; omega
                            linarith only [hb1r, hb2l, hcut5, hcut6, hg1c_1, hg1c_2, hratio]
                        · have hcut5 : (13 : ℤ) ≤ x := by clear * - hcut5; omega
                          have hb6l : (13 : ℤ) ≤ x := by
                            by_contra hp
                            have hb6l : x ≤ (12 : ℤ) := by clear * - hp; omega
                            linarith only [hb6l, hcut5]
                          have hb6r : x ≤ (13 : ℤ) := by
                            by_contra hp
                            have hb6r : (14 : ℤ) ≤ x := by clear * - hp; omega
                            linarith only [hb2r, hb6r, hcut0, hcut3, hg1c_2, hratio, hzd]
                          by_cases hcut7 : az ≤ (13 : ℤ)
                          · linarith only [hb2r, hcut0, hcut5, hcut7, hg1c_2, hratio, hzd]
                          · have hcut7 : (14 : ℤ) ≤ az := by clear * - hcut7; omega
                            linarith only [hb1r, hb2l, hb6r, hcut7, hg1c_1, hg1c_2, hratio]
                    · have hcut3 : (15 : ℤ) ≤ az := by clear * - hcut3; omega
                      by_cases hcut4 : x ≤ (16 : ℤ)
                      · by_cases hcut5 : x ≤ (15 : ℤ)
                        · have hb6l : (15 : ℤ) ≤ x := by
                            by_contra hp
                            have hb6l : x ≤ (14 : ℤ) := by clear * - hp; omega
                            linarith only [hb1r, hb2l, hb6l, hcut3, hg1c_1, hg1c_2, hratio]
                          have hb6r : x ≤ (15 : ℤ) := by
                            by_contra hp
                            have hb6r : (16 : ℤ) ≤ x := by clear * - hp; omega
                            linarith only [hb6r, hcut5]
                          by_cases hcut7 : az ≤ (15 : ℤ)
                          · linarith only [hb2r, hb6l, hcut0, hcut7, hg1c_2, hratio, hzd]
                          · have hcut7 : (16 : ℤ) ≤ az := by clear * - hcut7; omega
                            linarith only [hb1r, hb2l, hcut5, hcut7, hg1c_1, hg1c_2, hratio]
                        · have hcut5 : (16 : ℤ) ≤ x := by clear * - hcut5; omega
                          by_cases hcut6 : az ≤ (16 : ℤ)
                          · linarith only [hb2r, hcut0, hcut5, hcut6, hg1c_2, hratio, hzd]
                          · have hcut6 : (17 : ℤ) ≤ az := by clear * - hcut6; omega
                            linarith only [hb1r, hb2l, hcut4, hcut6, hg1c_1, hg1c_2, hratio]
                      · have hcut4 : (17 : ℤ) ≤ x := by clear * - hcut4; omega
                        by_cases hcut5 : az ≤ (17 : ℤ)
                        · linarith only [hb2r, hcut0, hcut4, hcut5, hg1c_2, hratio, hzd]
                        · have hcut5 : (18 : ℤ) ≤ az := by clear * - hcut5; omega
                          linarith only [bnd, hDeq, hSeq, hVeq, hb1r, hb2l, hcf, hchgLo, hcut5, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmcap, hmp, hpb_1, hpeq, hratio, hsc_1, hsf, hwr]
                · omega
            · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hcr_0, hff, hg, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpeq, hres, hsf, hyd, hyy1]
            · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hcr_0, hg1c_0, hg1c_1, hg1c_2, hloss, hm, hmp, ho, hpb_1, hpe_0, hpeq, hres, hwr, hyd]
          · rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · rcases hyy with hyy_0 | hyy_0
              · rcases hep with hep_0 | hep_0
                · omega
                · linarith only [hDeq, hH, hcf, hchgLo, hcr_0, hdl, hep_0, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_0, hpb_1, hpeq, hsc_1, hsf, hwr, hzd]
              · rcases hep with hep_0 | hep_0
                · by_contra bad
                  have bnd : 29*(loss-k)-20*(g1-R)+21*k+29*zz ≥ 58*x+4*chg+60 := by
                    clear * - hsf hpeq hloss hDeq bad
                    omega
                  have hb0l : (-1 : ℤ) ≤ o := by
                    by_contra hp
                    have hb0l : o ≤ (-2 : ℤ) := by clear * - hp; omega
                    linarith only [hb0l, ho]
                  have hb0r : o ≤ (-1 : ℤ) := by
                    by_contra hp
                    have hb0r : (0 : ℤ) ≤ o := by clear * - hp; omega
                    linarith only [bnd, hDeq, hH, hb0r, hcf, hchgLo, hcr_0, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyy_0, hzd]
                  have hb1l : (0 : ℤ) ≤ pb := by
                    by_contra hp
                    have hb1l : pb ≤ (-1 : ℤ) := by clear * - hp; omega
                    linarith only [ha, hb0r, hb1l, hep_0, hff, hmcap, hpb_1, hyy1]
                  have hb1r : pb ≤ (0 : ℤ) := by
                    by_contra hp
                    have hb1r : (1 : ℤ) ≤ pb := by clear * - hp; omega
                    linarith only [bnd, hDeq, hH, hb0r, hb1r, hchgLo, hcr_0, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyy1, hzd]
                  by_cases hcut2 : Vv ≤ (0 : ℤ)
                  · have hb3l : (-3 : ℤ) ≤ sc := by
                      by_contra hp
                      have hb3l : sc ≤ (-4 : ℤ) := by clear * - hp; omega
                      linarith only [hb0r, hb3l, hff, hg1c_2, hh, hres, hyy1]
                    have hb3r : sc ≤ (-3 : ℤ) := by
                      by_contra hp
                      have hb3r : (-2 : ℤ) ≤ sc := by clear * - hp; omega
                      linarith only [bnd, hDeq, hH, hSeq, hVeq, hb0r, hb1l, hb3r, hcf, hchgLo, hcut2, hdeq, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsf, hwr, hyy1]
                    by_cases hcut4 : az ≤ (18 : ℤ)
                    · by_cases hcut5 : x ≤ (13 : ℤ)
                      · by_cases hcut6 : az ≤ (12 : ℤ)
                        · by_cases hcut7 : x ≤ (10 : ℤ)
                          · by_cases hcut8 : az ≤ (10 : ℤ)
                            · linarith only [hDeq, hH, hVeq, ha, hb3r, hcut7, hcut8, hdeq, hdl, hep0, hg1c_0, hg1c_2, hloss, hpe_0, hpeq, hratio, hsc_1, hsf, hzd]
                            · have hcut8 : (11 : ℤ) ≤ az := by clear * - hcut8; omega
                              linarith only [hb3l, hcut2, hcut7, hcut8, hg1c_1, hg1c_2, hratio]
                          · have hcut7 : (11 : ℤ) ≤ x := by clear * - hcut7; omega
                            have hb8l : (11 : ℤ) ≤ x := by
                              by_contra hp
                              have hb8l : x ≤ (10 : ℤ) := by clear * - hp; omega
                              linarith only [hb8l, hcut7]
                            have hb8r : x ≤ (11 : ℤ) := by
                              by_contra hp
                              have hb8r : (12 : ℤ) ≤ x := by clear * - hp; omega
                              linarith only [hDeq, hVeq, ha, hb0r, hb1r, hb3r, hb8r, hcr_0, hcut6, hdeq, hdl, hff, hg1c_1, hg1c_2, hpb_1, hratio, hsf, hwr, hyy1]
                            by_cases hcut9 : az ≤ (11 : ℤ)
                            · linarith only [hDeq, hVeq, ha, hb0r, hb1r, hb3r, hcr_0, hcut7, hcut9, hdeq, hdl, hff, hg1c_1, hg1c_2, hpb_1, hratio, hsf, hwr, hyy1]
                            · have hcut9 : (12 : ℤ) ≤ az := by clear * - hcut9; omega
                              linarith only [hb3l, hb8r, hcut2, hcut9, hg1c_1, hg1c_2, hratio]
                        · have hcut6 : (13 : ℤ) ≤ az := by clear * - hcut6; omega
                          have hb7l : (13 : ℤ) ≤ x := by
                            by_contra hp
                            have hb7l : x ≤ (12 : ℤ) := by clear * - hp; omega
                            linarith only [hb3l, hb7l, hcut2, hcut6, hg1c_1, hg1c_2, hratio]
                          have hb7r : x ≤ (13 : ℤ) := by
                            by_contra hp
                            have hb7r : (14 : ℤ) ≤ x := by clear * - hp; omega
                            linarith only [hb7r, hcut5]
                          by_cases hcut8 : az ≤ (13 : ℤ)
                          · linarith only [hDeq, hVeq, ha, hb0r, hb1r, hb3r, hb7l, hcr_0, hcut8, hdeq, hdl, hff, hg1c_1, hg1c_2, hpb_1, hratio, hsf, hwr, hyy1]
                          · have hcut8 : (14 : ℤ) ≤ az := by clear * - hcut8; omega
                            linarith only [hb3l, hcut2, hcut5, hcut8, hg1c_1, hg1c_2, hratio]
                      · have hcut5 : (14 : ℤ) ≤ x := by clear * - hcut5; omega
                        by_cases hcut6 : x ≤ (15 : ℤ)
                        · have hb7l : (15 : ℤ) ≤ az := by
                            by_contra hp
                            have hb7l : az ≤ (14 : ℤ) := by clear * - hp; omega
                            linarith only [hDeq, hVeq, ha, hb0r, hb1r, hb3r, hb7l, hcr_0, hcut5, hdeq, hdl, hff, hg1c_1, hg1c_2, hpb_1, hratio, hsf, hwr, hyy1]
                          have hb7r : az ≤ (15 : ℤ) := by
                            by_contra hp
                            have hb7r : (16 : ℤ) ≤ az := by clear * - hp; omega
                            linarith only [hb3l, hb7r, hcut2, hcut6, hg1c_1, hg1c_2, hratio]
                          by_cases hcut8 : x ≤ (14 : ℤ)
                          · linarith only [hb3l, hb7l, hcut2, hcut8, hg1c_1, hg1c_2, hratio]
                          · have hcut8 : (15 : ℤ) ≤ x := by clear * - hcut8; omega
                            linarith only [hDeq, hVeq, ha, hb0r, hb1r, hb3r, hb7r, hcr_0, hcut8, hdeq, hdl, hff, hg1c_1, hg1c_2, hpb_1, hratio, hsf, hwr, hyy1]
                        · have hcut6 : (16 : ℤ) ≤ x := by clear * - hcut6; omega
                          by_cases hcut7 : x ≤ (16 : ℤ)
                          · by_cases hcut8 : az ≤ (16 : ℤ)
                            · linarith only [hDeq, hVeq, ha, hb0r, hb1r, hb3r, hcr_0, hcut6, hcut8, hdeq, hdl, hff, hg1c_1, hg1c_2, hpb_1, hratio, hsf, hwr, hyy1]
                            · have hcut8 : (17 : ℤ) ≤ az := by clear * - hcut8; omega
                              linarith only [hb3l, hcut2, hcut7, hcut8, hg1c_1, hg1c_2, hratio]
                          · have hcut7 : (17 : ℤ) ≤ x := by clear * - hcut7; omega
                            have hb8l : (17 : ℤ) ≤ x := by
                              by_contra hp
                              have hb8l : x ≤ (16 : ℤ) := by clear * - hp; omega
                              linarith only [hb8l, hcut7]
                            have hb8r : x ≤ (17 : ℤ) := by
                              by_contra hp
                              have hb8r : (18 : ℤ) ≤ x := by clear * - hp; omega
                              linarith only [hDeq, hVeq, ha, hb0r, hb1r, hb3r, hb8r, hcr_0, hcut4, hdeq, hdl, hff, hg1c_1, hg1c_2, hpb_1, hratio, hsf, hwr, hyy1]
                            by_cases hcut9 : az ≤ (17 : ℤ)
                            · linarith only [hDeq, hVeq, ha, hb0r, hb1r, hb3r, hcr_0, hcut7, hcut9, hdeq, hdl, hff, hg1c_1, hg1c_2, hpb_1, hratio, hsf, hwr, hyy1]
                            · have hcut9 : (18 : ℤ) ≤ az := by clear * - hcut9; omega
                              linarith only [hb3l, hb8r, hcut2, hcut9, hg1c_1, hg1c_2, hratio]
                    · have hcut4 : (19 : ℤ) ≤ az := by clear * - hcut4; omega
                      by_cases hcut5 : x ≤ (22 : ℤ)
                      · by_cases hcut6 : x ≤ (20 : ℤ)
                        · by_cases hcut7 : x ≤ (19 : ℤ)
                          · have hb8l : (19 : ℤ) ≤ x := by
                              by_contra hp
                              have hb8l : x ≤ (18 : ℤ) := by clear * - hp; omega
                              linarith only [hb3l, hb8l, hcut2, hcut4, hg1c_1, hg1c_2, hratio]
                            have hb8r : x ≤ (19 : ℤ) := by
                              by_contra hp
                              have hb8r : (20 : ℤ) ≤ x := by clear * - hp; omega
                              linarith only [hb8r, hcut7]
                            by_cases hcut9 : az ≤ (19 : ℤ)
                            · linarith only [hDeq, hVeq, ha, hb0r, hb1r, hb3r, hb8l, hcr_0, hcut9, hdeq, hdl, hff, hg1c_1, hg1c_2, hpb_1, hratio, hsf, hwr, hyy1]
                            · have hcut9 : (20 : ℤ) ≤ az := by clear * - hcut9; omega
                              linarith only [hb3l, hcut2, hcut7, hcut9, hg1c_1, hg1c_2, hratio]
                          · have hcut7 : (20 : ℤ) ≤ x := by clear * - hcut7; omega
                            by_cases hcut8 : az ≤ (20 : ℤ)
                            · linarith only [hDeq, hVeq, ha, hb0r, hb1r, hb3r, hcr_0, hcut7, hcut8, hdeq, hdl, hff, hg1c_1, hg1c_2, hpb_1, hratio, hsf, hwr, hyy1]
                            · have hcut8 : (21 : ℤ) ≤ az := by clear * - hcut8; omega
                              linarith only [hb3l, hcut2, hcut6, hcut8, hg1c_1, hg1c_2, hratio]
                        · have hcut6 : (21 : ℤ) ≤ x := by clear * - hcut6; omega
                          have hb7l : (22 : ℤ) ≤ az := by
                            by_contra hp
                            have hb7l : az ≤ (21 : ℤ) := by clear * - hp; omega
                            linarith only [hDeq, hVeq, ha, hb0r, hb1r, hb3r, hb7l, hcr_0, hcut6, hdeq, hdl, hff, hg1c_1, hg1c_2, hpb_1, hratio, hsf, hwr, hyy1]
                          have hb7r : az ≤ (22 : ℤ) := by
                            by_contra hp
                            have hb7r : (23 : ℤ) ≤ az := by clear * - hp; omega
                            linarith only [hb3l, hb7r, hcut2, hcut5, hg1c_1, hg1c_2, hratio]
                          by_cases hcut8 : x ≤ (21 : ℤ)
                          · linarith only [hb3l, hb7l, hcut2, hcut8, hg1c_1, hg1c_2, hratio]
                          · have hcut8 : (22 : ℤ) ≤ x := by clear * - hcut8; omega
                            linarith only [hDeq, hVeq, ha, hb0r, hb1r, hb3r, hb7r, hcr_0, hcut8, hdeq, hdl, hff, hg1c_1, hg1c_2, hpb_1, hratio, hsf, hwr, hyy1]
                      · have hcut5 : (23 : ℤ) ≤ x := by clear * - hcut5; omega
                        by_cases hcut6 : az ≤ (24 : ℤ)
                        · have hb7l : (23 : ℤ) ≤ x := by
                            by_contra hp
                            have hb7l : x ≤ (22 : ℤ) := by clear * - hp; omega
                            linarith only [hb7l, hcut5]
                          have hb7r : x ≤ (23 : ℤ) := by
                            by_contra hp
                            have hb7r : (24 : ℤ) ≤ x := by clear * - hp; omega
                            linarith only [hDeq, hVeq, ha, hb0r, hb1r, hb3r, hb7r, hcr_0, hcut6, hdeq, hdl, hff, hg1c_1, hg1c_2, hpb_1, hratio, hsf, hwr, hyy1]
                          by_cases hcut8 : az ≤ (23 : ℤ)
                          · linarith only [hDeq, hVeq, ha, hb0r, hb1r, hb3r, hcr_0, hcut5, hcut8, hdeq, hdl, hff, hg1c_1, hg1c_2, hpb_1, hratio, hsf, hwr, hyy1]
                          · have hcut8 : (24 : ℤ) ≤ az := by clear * - hcut8; omega
                            linarith only [hb3l, hb7r, hcut2, hcut8, hg1c_1, hg1c_2, hratio]
                        · have hcut6 : (25 : ℤ) ≤ az := by clear * - hcut6; omega
                          have hb7l : (25 : ℤ) ≤ x := by
                            by_contra hp
                            have hb7l : x ≤ (24 : ℤ) := by clear * - hp; omega
                            linarith only [hb3l, hb7l, hcut2, hcut6, hg1c_1, hg1c_2, hratio]
                          have hb7r : x ≤ (25 : ℤ) := by
                            by_contra hp
                            have hb7r : (26 : ℤ) ≤ x := by clear * - hp; omega
                            linarith only [bnd, hDeq, hSeq, hVeq, hb0r, hb3l, hb7r, hchgLo, hcr_0, hcut2, hdeq, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hpe_0, hpeq, hsf, hwr, hyy1, hzd]
                          by_cases hcut8 : az ≤ (25 : ℤ)
                          · linarith only [hDeq, hVeq, ha, hb0r, hb1r, hb3r, hb7l, hcr_0, hcut8, hdeq, hdl, hff, hg1c_1, hg1c_2, hpb_1, hratio, hsf, hwr, hyy1]
                          · have hcut8 : (26 : ℤ) ≤ az := by clear * - hcut8; omega
                            linarith only [hb3l, hb7r, hcut2, hcut8, hg1c_1, hg1c_2, hratio]
                  · have hcut2 : (1 : ℤ) ≤ Vv := by clear * - hcut2; omega
                    have hb3l : (1 : ℤ) ≤ Vv := by
                      by_contra hp
                      have hb3l : Vv ≤ (0 : ℤ) := by clear * - hp; omega
                      linarith only [hb3l, hcut2]
                    have hb3r : Vv ≤ (1 : ℤ) := by
                      by_contra hp
                      have hb3r : (2 : ℤ) ≤ Vv := by clear * - hp; omega
                      linarith only [bnd, hDeq, hH, hVeq, ha, hb1r, hb3r, hcf, hchgLo, hdeq, hg1c_0, hg1c_2, hloss, hmcap, hmp, hpe_0, hpeq, hsc_1, hsf, hwr]
                    have hb4l : (-1 : ℤ) ≤ sc := by
                      by_contra hp
                      have hb4l : sc ≤ (-2 : ℤ) := by clear * - hp; omega
                      linarith only [hDeq, hSeq, hVeq, ha, hb1r, hb4l, hcf, hcut2, hdeq, hg1c_2, hloss, hmcap, hmp, hpe_0, hpeq, hsc_1, hsf, hwr]
                    have hb4r : sc ≤ (-1 : ℤ) := by
                      by_contra hp
                      have hb4r : (0 : ℤ) ≤ sc := by clear * - hp; omega
                      linarith only [bnd, hDeq, hH, hSeq, hVeq, hb0r, hb1l, hb3r, hb4r, hcf, hchgLo, hdeq, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpe_0, hpeq, hsf, hwr, hyy1]
                    by_cases hcut5 : az ≤ (14 : ℤ)
                    · by_cases hcut6 : x ≤ (11 : ℤ)
                      · have hb7l : (11 : ℤ) ≤ az := by
                          by_contra hp
                          have hb7l : az ≤ (10 : ℤ) := by clear * - hp; omega
                          linarith only [hDeq, hH, ha, hb1r, hb4r, hb7l, hcf, hcut2, hg1c_0, hg1c_2, hloss, hmp, hpe_0, hpeq, hratio, hsc_1, hsf, hwr, hzd]
                        have hb7r : az ≤ (11 : ℤ) := by
                          by_contra hp
                          have hb7r : (12 : ℤ) ≤ az := by clear * - hp; omega
                          linarith only [hb3r, hb4l, hb7r, hcut6, hg1c_1, hg1c_2, hratio]
                        by_cases hcut8 : x ≤ (10 : ℤ)
                        · linarith only [hb3r, hb4l, hb7l, hcut8, hg1c_1, hg1c_2, hratio]
                        · have hcut8 : (11 : ℤ) ≤ x := by clear * - hcut8; omega
                          linarith only [hb4r, hb7r, hcut2, hcut8, hg1c_2, hratio, hzd]
                      · have hcut6 : (12 : ℤ) ≤ x := by clear * - hcut6; omega
                        by_cases hcut7 : x ≤ (12 : ℤ)
                        · by_cases hcut8 : az ≤ (12 : ℤ)
                          · linarith only [hb4r, hcut2, hcut6, hcut8, hg1c_2, hratio, hzd]
                          · have hcut8 : (13 : ℤ) ≤ az := by clear * - hcut8; omega
                            linarith only [hb3r, hb4l, hcut7, hcut8, hg1c_1, hg1c_2, hratio]
                        · have hcut7 : (13 : ℤ) ≤ x := by clear * - hcut7; omega
                          have hb8l : (13 : ℤ) ≤ x := by
                            by_contra hp
                            have hb8l : x ≤ (12 : ℤ) := by clear * - hp; omega
                            linarith only [hb8l, hcut7]
                          have hb8r : x ≤ (13 : ℤ) := by
                            by_contra hp
                            have hb8r : (14 : ℤ) ≤ x := by clear * - hp; omega
                            linarith only [hb4r, hb8r, hcut2, hcut5, hg1c_2, hratio, hzd]
                          by_cases hcut9 : az ≤ (13 : ℤ)
                          · linarith only [hb4r, hcut2, hcut7, hcut9, hg1c_2, hratio, hzd]
                          · have hcut9 : (14 : ℤ) ≤ az := by clear * - hcut9; omega
                            linarith only [hb3r, hb4l, hb8r, hcut9, hg1c_1, hg1c_2, hratio]
                    · have hcut5 : (15 : ℤ) ≤ az := by clear * - hcut5; omega
                      by_cases hcut6 : x ≤ (16 : ℤ)
                      · by_cases hcut7 : x ≤ (15 : ℤ)
                        · have hb8l : (15 : ℤ) ≤ x := by
                            by_contra hp
                            have hb8l : x ≤ (14 : ℤ) := by clear * - hp; omega
                            linarith only [hb3r, hb4l, hb8l, hcut5, hg1c_1, hg1c_2, hratio]
                          have hb8r : x ≤ (15 : ℤ) := by
                            by_contra hp
                            have hb8r : (16 : ℤ) ≤ x := by clear * - hp; omega
                            linarith only [hb8r, hcut7]
                          by_cases hcut9 : az ≤ (15 : ℤ)
                          · linarith only [hb4r, hb8l, hcut2, hcut9, hg1c_2, hratio, hzd]
                          · have hcut9 : (16 : ℤ) ≤ az := by clear * - hcut9; omega
                            linarith only [hb3r, hb4l, hcut7, hcut9, hg1c_1, hg1c_2, hratio]
                        · have hcut7 : (16 : ℤ) ≤ x := by clear * - hcut7; omega
                          by_cases hcut8 : az ≤ (16 : ℤ)
                          · linarith only [hb4r, hcut2, hcut7, hcut8, hg1c_2, hratio, hzd]
                          · have hcut8 : (17 : ℤ) ≤ az := by clear * - hcut8; omega
                            linarith only [hb3r, hb4l, hcut6, hcut8, hg1c_1, hg1c_2, hratio]
                      · have hcut6 : (17 : ℤ) ≤ x := by clear * - hcut6; omega
                        by_cases hcut7 : az ≤ (17 : ℤ)
                        · linarith only [hb4r, hcut2, hcut6, hcut7, hg1c_2, hratio, hzd]
                        · have hcut7 : (18 : ℤ) ≤ az := by clear * - hcut7; omega
                          linarith only [bnd, hDeq, hSeq, hVeq, hb1r, hb3r, hb4l, hcf, hchgLo, hcut7, hdeq, hg1c_0, hg1c_1, hg1c_2, hloss, hmcap, hmp, hpeq, hratio, hsc_1, hsf, hwr]
                · linarith only [hDeq, hH, hcf, hchgLo, hcr_0, hdl, hep_0, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_0, hpb_1, hpeq, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hcr_0, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hmp, hpb_1, hpe_0, hpeq, hres, hsf, hwr, hyd, hyy1]
            · linarith only [hDeq, hH, ha, hchgLo, hcr_0, hcr_1, hdl, hep0, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, hpe_0, hpeq, hsf, hwr, hyd, hyy1, hzd]
          · have hpb_pos : (1 : ℤ) ≤ pb := by clear * - hpb_0 hpb_1; omega
            rcases hcr with ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩ | ⟨hcr_0, hcr_1⟩
            · linarith only [hDeq, hH, hcf, hchgLo, hcr_0, hdl, hep0, hg1c_0, hg1c_2, hh, hloss, hmp, hpb_1, hpb_pos, hpeq, hsc_1, hsf, hwr, hzd]
            · linarith only [hDeq, hH, ha, hcf, hchgLo, hcr_0, hdl, hep0, hg1c_0, hg1c_2, hh, hloss, hmp, ho, hpb_1, hpe_0, hpeq, hsc_1, hsf, hwr, hyd]
            · linarith only [hDeq, hH, hSeq, hchgLo, hcr_0, hcr_1, hff, hg1c_0, hg1c_2, hh, hloss, hmcap, ho, hpe_0, hpeq, hres, hsf, hwr, hyd, hyy1, hzd]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
