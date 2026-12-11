import Mathlib.Tactic
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6411NativePlace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

theorem lossF3_6411_exterior_int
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
    (-101) * g1 + 80 * R + 604 * (loss - k) - 20 * k - 604 * x + 40 * zz - 94 * chg ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hcr1, hdl, hep0, hg, hg1_0, hloss, hm, ho, hpeq, hsc2, hsf, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hzz]
          · linarith only [hDeq, hH, hchg, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
          · linarith only [hDeq, hH, hchgLo, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hdl, hep0, hg1_0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hm, hpb1, hpeq, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hm, hpb1, hpeq, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hdl, hep0, hg1_0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hm, hpb1, hpeq, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hm, hpb1, hpeq, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hcr1, hdl, hep0, hg, hg1_0, hloss, hm, ho, hpeq, hsc2, hsf, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, he2_lo, hep0, hg, hg1_0, hloss, hm, hpeq, hsc2, hsf, hzd]
          · linarith only [hDeq, hH, hchg, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
          · linarith only [hDeq, hH, hchgLo, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hdl, hep0, hg1_0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg1_0, hloss, hm, hpeq, hsc2, hsf, hwp]
          · linarith only [hDeq, hH, hchg, hcr1, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hcr2, hdl, hep0, hg, hg1_0, hloss, hm, ho, hpeq, hsc2, hsf, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr2, hdl, he2_lo, hep0, hg, hg1_0, hloss, hm, hpeq, hsc2, hsf, hzd]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hg1_0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, he2_lo, hep0, hg, hg1_0, hloss, hm, hpeq, hsc2, hsf, hzd]
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hm, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hm, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hdl, hep0, hg1_0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg1_0, hloss, hm, hpeq, hsc2, hsf, hwp]
          · linarith only [hDeq, hH, hchg, hcr1, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hchg, hcr2, hdl, hep0, hg1_0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg1_0, hloss, hm, hpeq, hsc2, hsf, hwp]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, ha, hchg, hcr1, hdl, hep0, hg, hg1_0, hm, ho, hp, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hloss, hm, hmp, hp, hpb1, hpb2, hpeq, hsf, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hdl, hep0, hg1, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hdl, hep0, hg1, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hdl, hep0, hg1_0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hloss, hm, hmp, hp, hpb1, hpb2, hpeq, hsf, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hdl, hep0, hg1_0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hloss, hm, hmp, hp, hpb1, hpb2, hpeq, hsf, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, ha, hchg, hcr1, hdl, hep0, hg, hg1_0, hm, ho, hp, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, he2_lo, hep0, hg, hg1_0, hloss, hm, hpeq, hsc2, hsf, hzd]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hdl, hep0, hg1, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hdl, hep0, hg1, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hdl, hep0, hg1_0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg1_0, hloss, hm, hpeq, hsc2, hsf, hwp]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hm, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hm, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hdl, hep0, hg1_0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg1_0, hloss, hm, hpeq, hsc2, hsf, hwp]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hm, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hm, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hg1_0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, he2_lo, hep0, hg, hg1_0, hloss, hm, hpeq, hsc2, hsf, hzd]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hdl, hep0, hg1, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hdl, hep0, hg1, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hdl, hep0, hg1_0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg1_0, hloss, hm, hpeq, hsc2, hsf, hwp]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hm, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hm, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hchg, hcr2, hdl, hep0, hg1_0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, he2_lo, hep0, hg1_0, hloss, hm, hpeq, hsc2, hsf, hwp]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hm, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hm, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hcr1, hdl, hep0, hg, hg1_0, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hloss, hmp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hdl, hep0, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hdl, hep0, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hdl, hep0, hg, hg1_0, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hloss, hmp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hdl, hep0, hg, hg1_0, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hloss, hmp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hcr1, hdl, hep0, hg, hg1_0, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hdl, hep0, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hdl, hep0, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hdl, hep0, hg, hg1_0, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hdl, hep0, hg, hg1_0, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hg1_0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hg1_0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hchg, hdl, hep0, hff, hg1, hh, hloss, ho, hpb2, hpb_pos, hpeq, hpl, hsc2, hsf, hwp, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hchg, hcr2, hdl, hep0, hg1_0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hchg, hcr2, hdl, hep0, hg1_0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hcf, hchg, hcr1, hdl, hep0, hg, hg1, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc1, hsf, hwr, hyy1, hzz]
          · rcases hrg with hrg1 | hrg2
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hrg1, hsc2, hsf, hwr, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hcr1, hdeq, hg1, hloss, hmp, hp, hpb2, hpeq, hratio, hrg2, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, ha, hcf, hchgLo, hcr1, hdl, hep0, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg, hg1, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc1, hsf, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg, hg1, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc1, hsf, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hcf, hchg, hcr1, hdl, hep0, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzz]
          · rcases hrg with hrg1 | hrg2
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hrg1, hsc2, hsf, hwr, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hratio, hrg2, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, ha, hcf, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg1 | hrg2
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hrg1, hsc2, hsf, hwr, hzz]
            · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
              linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hrg2, hsc2, hsf, hwr, hzd0, hzz]
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, ho, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hwr]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hcr2, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hcr2, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]

theorem lossF3_6411_high_int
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
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    (-101) * g1 + 80 * R + 604 * (loss - k) - 20 * k - 604 * x + 40 * zz - 94 * chg ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hg, hg1_0, hloss, ho, hpeq, hres, hsc2, hsf, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, ha, hchg, he2_lo, hg1, hloss, hpeq, hres, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, ha, hchgLo, he2_lo, hg1, hloss, hpeq, hres, hsc2, hsf, hwp, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hg1_0, hloss, ho, hpeq, hres, hsc2, hsf, hwp, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hg1_0, hloss, ho, hpeq, hres, hsc2, hsf, hwp, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, ha, hchg, hcr1, hdl, hep0, hg, hg1, hloss, hm, ho, hpeq, hpl, hsf, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, he2_lo, hep0, hff, hg1, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, he2_lo, hep0, hff, hg1, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hyy0, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, ha, hchg, hdl, hep0, hg1, hloss, hm, ho, hpeq, hpl, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, he2_lo, hep0, hg1, hloss, hm, hpeq, hpl, hres, hsf, hyd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, he2_lo, hep0, hg1, hloss, hm, hpeq, hpl, hres, hsf, hyd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, ha, hchg, hcr2, hdl, hep0, hg, hg1, hloss, hm, ho, hpeq, hpl, hsf, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, he2_lo, hep0, hg1, hloss, hm, hpeq, hpl, hres, hsf, hyd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, he2_lo, hep0, hg1, hloss, hm, hpeq, hpl, hres, hsf, hyd, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hff, hg1, hloss, hm, ho, hpb2, hpb_pos, hpeq, hpl, hres, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, he2_lo, hep0, hff, hg1, hloss, hm, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, he2_lo, hep0, hff, hg1, hloss, hm, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hyy0, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, ha, hchg, hdl, hep0, hg1, hloss, hm, ho, hpeq, hpl, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, he2_lo, hep0, hg1, hloss, hm, hpeq, hpl, hres, hsf, hyd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, he2_lo, hep0, hg1, hloss, hm, hpeq, hpl, hres, hsf, hyd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, ha, hchg, hcr2, hdl, hep0, hff, hg1, hloss, hm, ho, hpb2, hpb_pos, hpeq, hpl, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, he2_lo, hep0, hg1, hloss, hm, hpeq, hpl, hres, hsf, hyd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, he2_lo, hep0, hg1, hloss, hm, hpeq, hpl, hres, hsf, hyd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1_0, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hg1_0, hloss, ho, hpeq, hres, hsc2, hsf, hwp, hzz]
          · have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep_odd, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep_odd, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hg1_0, hloss, ho, hpeq, hres, hsc2, hsf, hwp, hzz]
          · have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep_odd, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep_odd, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, ha, hchg, hcr1, hdl, hep0, hg, hg1, hloss, hm, ho, hp, hpeq, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, ha, hchg, hdl, hep0, hg, hg1, hloss, hm, ho, hp, hpeq, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep_odd, hg1, hloss, hm, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep_odd, hg1, hloss, hm, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, ha, hchg, hcr2, hdl, hep0, hg, hg1, hloss, hm, ho, hp, hpeq, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep_odd, hg1, hloss, hm, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep_odd, hg1, hloss, hm, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, ha, hchg, hcr1, hdl, hep0, hff, hg1, hloss, hm, ho, hp, hpb2, hpb_pos, hpeq, hsf, hwr, hyy0, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, ha, hchg, hdl, hep0, hff, hg1, hloss, hm, ho, hp, hpb2, hpb_pos, hpeq, hsf, hwp, hyy0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep_odd, hg1, hloss, hm, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep_odd, hg1, hloss, hm, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, ha, hchg, hcr2, hdl, hep0, hff, hg1, hloss, hm, ho, hp, hpb2, hpb_pos, hpeq, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep_odd, hg1, hloss, hm, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep_odd, hg1, hloss, hm, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg, hg1, hloss, hm, ho, hpeq, hpl, hres, hsf, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchg, hcr1, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsc2, hsf, hwp, hwr, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchgLo, hcr1, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsc2, hsf, hwp, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hep0, hg1, hloss, hm, ho, hpeq, hpl, hres, hsf, hwp, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hep0, hg1, hloss, hm, ho, hpeq, hpl, hres, hsf, hwp, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg, hg1, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, ha, hchg, hcr1, hdl, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, ha, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hyy0, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hep0, hg, hg1, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hep0, hg, hg1, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, ha, hchg, hcr1, hdl, hep0, hff, hg1, hloss, ho, hpb2, hpb_pos, hpeq, hpl, hsc1, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, ha, hchg, hcr1, hdl, he2_lo, hep0, hff, hg1, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, ha, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, ha, hchg, hdl, hep0, hff, hg1, hloss, ho, hpb2, hpb_pos, hpeq, hpl, hsc1, hsf, hwp, hyy0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, ha, hchg, hcr2, hdl, hep0, hff, hg1, hloss, ho, hpb2, hpb_pos, hpeq, hpl, hsc1, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hg, hg1, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg1 | hrg2
            · have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
              linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep_odd, hg1, hloss, hp, hpeq, hratio, hrg1, hsc2, hsf, hwr, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hcr1, hdeq, hg1, hloss, hmp, hp, hpb2, hpeq, hratio, hrg2, hsc2, hsf, hwr, hzd0, hzz]
          · have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, ha, hcf, hchgLo, hcr1, hdl, hep_odd, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hdl, hep0, hg1, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep_odd, hff, hg1, hloss, hp, hpb1, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep_odd, hff, hg1, hloss, hp, hpb1, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hdl, hep0, hg1, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep_odd, hff, hg1, hloss, hp, hpb1, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep_odd, hff, hg1, hloss, hp, hpb1, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, ha, hchg, hcr1, hdl, hep0, hg, hg1, hloss, hm, ho, hp, hpeq, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg1 | hrg2
            · have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
              linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep_odd, hg1, hloss, hp, hpeq, hratio, hrg1, hsc2, hsf, hwr, hzz]
            · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
              have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
              linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, he2_lo, hep_odd, hff, hg1, hloss, hp, hpb1, hpeq, hratio, hrg2, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hdl, he2_lo, hep_odd, hff, hg1, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, ha, hchg, hdl, hep0, hg, hg1, hloss, hm, ho, hp, hpeq, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep_odd, hg1, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep_odd, hg1, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, ha, hchg, hdl, hep0, hg, hg1, hloss, hm, ho, hp, hpeq, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep_odd, hg1, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep_odd, hg1, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, ha, hchg, hcr1, hdl, hep0, hff, hg1, hloss, ho, hp, hpb2, hpb_pos, hpeq, hsc1, hsf, hwr, hyy0, hzd, hzz]
          · rcases hrg with hrg1 | hrg2
            · have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
              linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep_odd, hg1, hloss, hp, hpeq, hratio, hrg1, hsc2, hsf, hwr, hzz]
            · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
              have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
              have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
              linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, he2_lo, hep_odd, hff, hg1, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hrg2, hsc2, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hdl, he2_lo, hep_odd, hff, hg1, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, ha, hchg, hdl, hep0, hff, hg1, hloss, ho, hp, hpb2, hpb_pos, hpeq, hsc1, hsf, hwp, hyy0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep_odd, hg1, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep_odd, hg1, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, ha, hchg, hcr2, hdl, hep0, hff, hg1, hloss, ho, hp, hpb2, hpb_pos, hpeq, hsc1, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep_odd, hg1, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            have hep_odd : 2 * ep - m = 1 := by clear * - ha hsf hwr hp hep hzz; omega
            linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep_odd, hg1, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]

theorem lossF3_6411_exception_int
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
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    (-101) * g1 + 80 * R + 604 * (loss - k) - 20 * k - 604 * x + 40 * zz - 94 * chg ≤ (0) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, ha, hchg, hcr1, hdl, hep0, hff, hg, hg1_0, hh, hloss, hm, hpeq, hsc2, hsf, hyy1, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchg, hdl, he2_lo, hep0, hg1, hloss, hm, hpeq, hsc2, hsf, hwp]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchgLo, hdl, he2_lo, hep0, hg1, hloss, hm, hpeq, hsc2, hsf, hwp]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, ha, hchg, hdl, hep0, hff, hg1_0, hh, hloss, hm, hpeq, hsc2, hsf, hwp, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, ha, hchg, hdl, hep0, hff, hg1_0, hh, hloss, hm, hpeq, hsc2, hsf, hwp, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hcr1, hdl, hep0, hg, hg1_0, hloss, hm, ho, hpeq, hsc2, hsf, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchg, hdl, he2_lo, hep0, hg1, hloss, hm, hpeq, hsc2, hsf, hwp]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchgLo, hdl, he2_lo, hep0, hg1, hloss, hm, hpeq, hsc2, hsf, hwp]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hdl, hep0, hg1_0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, hchg, hcr1, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, hchgLo, hcr1, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hcr2, hdl, hep0, hg, hg1_0, hloss, hm, ho, hpeq, hsc2, hsf, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hg1_0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchg, hdl, he2_lo, hep0, hg1, hloss, hm, hpeq, hsc2, hsf, hwp]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchgLo, hdl, he2_lo, hep0, hg1, hloss, hm, hpeq, hsc2, hsf, hwp]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hdl, hep0, hg1_0, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, hchg, hcr1, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, hchgLo, hcr1, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hchg, hcr2, hdl, hep0, hg1_0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1_0, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hg1_0, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, ha, hchg, hcr2, hdl, hep0, hg1_0, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1_0, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, ha, hchg, hdl, hep0, hff, hg1_0, hh, hloss, hm, hpeq, hsc2, hsf, hwp, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr2, hg1_0, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hm, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, hchg, hcr1, hep0, hg1_0, hh, hloss, hm, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, ha, hchg, hdl, hep0, hff, hg1_0, hh, hloss, hm, hpeq, hsc2, hsf, hwp, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hm, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, hchg, hcr2, hep0, hg1_0, hh, hloss, hm, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hm, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, ha, hchg, hcr1, hdl, hep0, hff, hg, hg1_0, hh, hloss, hp, hpeq, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchg, hcr1, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsc2, hsf, hwp, hwr, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchgLo, hcr1, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsc2, hsf, hwp, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, ha, hchg, hdl, hep0, hff, hg1_0, hh, hloss, hmcap, hp, hpeq, hsc2, hsf, hwp, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, ha, hchg, hdl, hep0, hff, hg1_0, hh, hloss, hmcap, hp, hpeq, hsc2, hsf, hwp, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hcr1, hdl, hep0, hg, hg1_0, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchg, hcr1, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsc2, hsf, hwp, hwr, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchgLo, hcr1, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsc2, hsf, hwp, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hdl, hep0, hg, hg1_0, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hdl, hep0, hg, hg1_0, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hg1_0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hchg, hdl, hep0, hff, hg1, hh, hloss, ho, hpb2, hpb_pos, hpeq, hpl, hsc2, hsf, hwp, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hchg, hcr2, hdl, hep0, hg1_0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · rcases hrg with hrg1 | hrg2
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hrg1, hsc2, hsf, hwr, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hcr1, hdeq, hg1, hloss, hmp, hp, hpb2, hpeq, hratio, hrg2, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, ha, hcf, hchgLo, hcr1, hdl, hep0, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · rcases hrg with hrg1 | hrg2
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hrg1, hsc2, hsf, hwr, hzz]
            · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
              linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr1, hdeq, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hratio, hrg2, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg1 | hrg2
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hdl, hep0, hg1, hloss, hp, hpeq, hratio, hrg1, hsc2, hsf, hwr, hzz]
            · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
              linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hratio, hrg2, hsc2, hsf, hwr, hzd0, hzz]
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, ha, hchg, hdl, hep0, hff, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hcf, hchg, hcr2, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]

theorem lossF3_6411_three_int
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
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    (-101) * g1 + 80 * R + 604 * (loss - k) - 20 * k - 604 * x + 40 * zz - 94 * chg ≤ (-3060) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hff, hg, hg1_0, hh, hloss, hpeq, hres, hsc2, hsf, hyy1, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, ha, hchg, he2_lo, hg1, hloss, hpeq, hres, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, ha, hchgLo, he2_lo, hg1, hloss, hpeq, hres, hsc2, hsf, hwp, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hff, hg1_0, hh, hloss, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hff, hg1_0, hh, hloss, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hm, hpb1, hpeq, hpl, hres, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hep0, hg1, hh, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hres, hsf, hwp, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hloss, hm, hpb1, hpeq, hpl, hres, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpl, hres, hsf, hwr, hzd, hzz]
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hm, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hep0, hg1, hh, hloss, hm, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hff, hg1_0, hh, hloss, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpl, hres, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hff, hg, hg1, hh, hloss, hp, hpeq, hres, hsc1, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hff, hg, hg1, hh, hloss, hp, hpeq, hres, hsc1, hsf, hwp, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hff, hg, hg1, hh, hloss, hp, hpeq, hres, hsc1, hsf, hwp, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hm, hp, hpb1, hpeq, hres, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hres, hsf, hwp, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hloss, hm, hp, hpb1, hpeq, hres, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hm, hp, hpb2, hpb_pos, hpeq, hres, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, ha, hchg, hep0, hff, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc1, hsf, hwp, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hloss, hm, hp, hpb2, hpb_pos, hpeq, hres, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hff, hg, hg1, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwr, hyy1, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, he2_lo, hep0, hg1, hloss, hp, hpeq, hres, hsc2, hsf, hwp, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, he2_lo, hep0, hg1, hloss, hp, hpeq, hres, hsc2, hsf, hwp, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hep0, hff, hg, hg1, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwp, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hep0, hff, hg, hg1, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwp, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hep0, hg1, hh, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwp, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hpb2, hpb_pos, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hres, hsc1, hsf, hwp, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hloss, hpb2, hpb_pos, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hcr1, hff, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hyy1, hzd, hzz]
          · rcases hrg with hrg1 | hrg2
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hcr1, hdeq, hg1, hloss, hmp, hp, hpb2, hpeq, hratio, hrg2, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hSeq, ha, hcf, hchgLo, hcr1, hg1, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hwp, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hwp, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg1 | hrg2
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb1, hpeq, hratio, hrg2, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hep0, hg1, hh, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg1 | hrg2
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg1, hsc2, hsf, hwr, hzd, hzz]
            · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
              linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hratio, hrg2, hsc2, hsf, hwr, hzd, hzz]
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hres, hsf, hwp, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]

theorem lossF3_6411_one_int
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
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    (-101) * g1 + 80 * R + 604 * (loss - k) - 20 * k - 604 * x + 40 * zz - 94 * chg ≤ (2834) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hchg, hcr1, hff, hg, hg1_0, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchg, hcr1, hff, hg1, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hP, hSeq, ha, hcf, hchgLo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr2, hff, hg1_0, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hchg, hcr1, hff, hg, hg1_0, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchg, hcr1, hff, hg1, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hcr1, hff, hg1, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hep0, hff, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr2, hff, hg1_0, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hchg, hcr1, hff, hg, hg1_0, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchg, hcr1, hff, hg1, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hcr1, hff, hg1, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hep0, hff, hg1_0, hh, hloss, hm, hpeq, hpl, hres, hsc2, hsf, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr2, hff, hg1_0, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hchg, hcr1, hg1_0, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hg1, hh, hloss, hm, hmcap, hmp, hp, hpb2, hpeq, hres, hsf, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hchg, hcr2, hg1_0, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hchg, hcr1, hg1_0, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hep0, hff, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hchg, hcr2, hg1_0, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hchg, hcr1, hg1_0, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hg1_0, hh, hloss, hmcap, hp, hpeq, hres, hsc1, hsc2, hsf, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hchg, hcr2, hg1_0, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hchg, hcr1, hep0, hff, hg, hg1_0, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchg, hcr1, hep0, hff, hg1, hh, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hcr1, hep0, hff, hg1, hh, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hres, hsc2, hsf, hwp, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hg, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hres, hsf, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hchg, hcr1, hep0, hff, hg, hg1_0, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hep0, hff, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hres, hsc2, hsf, hwp, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr2, hdl, hep0, hff, hg1_0, hh, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hchg, hcr1, hep0, hff, hg, hg1_0, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hpl, hres, hsc2, hsf, hyy1, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hcr2, hdl, hep0, hff, hg1_0, hh, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hcf, hchg, hcr1, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg1 | hrg2
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hcr1, hdeq, hg1, hloss, hmp, hp, hpb2, hpeq, hratio, hrg2, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hSeq, ha, hcf, hchgLo, hcr1, hg1, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hg1, hh, hloss, hm, hmcap, hmp, hp, hpb2, hpeq, hres, hsf, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpb1, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpb1, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hcf, hchg, hcr2, hg1, hloss, hm, hmcap, hmp, hp, hpb2, hpeq, hres, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpb1, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpb1, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hcf, hchg, hcr1, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg1 | hrg2
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hratio, hrg2, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hSeq, ha, hcf, hchgLo, hcr1, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hep0, hff, hg1, hh, hloss, hm, hmp, hp, hpb2, hpeq, hres, hsc1, hsf, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hcf, hchg, hcr2, hep0, hg1, hh, hloss, hm, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg1 | hrg2
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hratio, hrg2, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hcf, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hcf, hchg, hcr2, hep0, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]

theorem lossF3_6411_zero_int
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
    (chg H az : ℤ) (hH : 16 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    (-101) * g1 + 80 * R + 604 * (loss - k) - 20 * k - 604 * x + 40 * zz - 94 * chg ≤ (3060) := by
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hcr1, hdl, hep0, hg1_0, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchg, hcr1, hff, hg1, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hP, hSeq, ha, hcf, hchgLo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hcr2, hdl, hep0, hg1_0, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hcr1, hdl, hep0, hg1_0, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchg, hcr1, hff, hg1, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hcr1, hff, hg1, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr]
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hcr2, hdl, hep0, hg1_0, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hcr1, hdl, hep0, hg1_0, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchg, hcr1, hff, hg1, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hcr1, hff, hg1, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hm, hpeq, hpl, hsc2, hsf, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hcr2, hdl, hep0, hg1_0, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, hchg, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, hchgLo, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hchg, hcr1, hg1_0, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep0, hg1, hloss, hm, hmcap, hmp, hp, hpb2, hpeq, hres, hsf, hwr]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hchg, hcr2, hg1_0, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hchg, hcr1, hg1_0, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hchg, hcr2, hg1_0, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hm, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hchg, hcr1, hg1_0, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hm, hmcap, hp, hpeq, hsc2, hsf, hyy1, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hchg, hcr2, hg1_0, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hm, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hcr1, hdl, hep0, hg1_0, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchg, hcr1, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hcr1, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hcr1, hdl, hep0, hg1_0, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hdl, hep0, hg1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hdl, hep0, hg1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hcf, hchg, hcr2, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hcr1, hdl, hep0, hg1_0, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hdl, hep0, hg1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hdl, hep0, hg1, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hm, hp, hpeq, hpl, hsc2, hsf, hyy1, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hchg, hcr2, hdl, hep0, hg1_0, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hcf, hchg, hcr1, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg1 | hrg2
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hcr1, hdeq, hg1, hloss, hmp, hp, hpb2, hpeq, hratio, hrg2, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hSeq, ha, hcf, hchgLo, hcr1, hg1, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep0, hg1, hloss, hm, hmcap, hmp, hp, hpb2, hpeq, hres, hsf, hwr]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpb1, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpb1, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hcf, hchg, hcr2, hg1, hloss, hm, hmcap, hmp, hp, hpb2, hpeq, hres, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpb1, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpb1, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg1 | hrg2
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hratio, hrg2, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, ha, hcf, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hSeq, hcf, hchg, hcr2, hep0, hg1, hh, hloss, hm, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hrg with hrg1 | hrg2
            · linarith only [hDeq, hSeq, hVeq, ha, hchg, hcr1, hdeq, hg1, hloss, hp, hpeq, hratio, hres, hrg1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hcr1, hdeq, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hratio, hrg2, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hcf, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy1, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · linarith only [hDeq, hcf, hchg, hcr2, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · linarith only [hDeq, hH, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]

end ProximityPrize.SubmissionBinaryLower.B6411NativePlace
