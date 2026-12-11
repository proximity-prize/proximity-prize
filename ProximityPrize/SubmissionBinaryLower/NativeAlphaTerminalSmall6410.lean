import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

/-- 64.10 j=3 small-power site bonuses for `12*cost ≤ 20*D + 3*chg + bonus`. -/
def TerminalSiteKind.smallBonus6410 : TerminalSiteKind → ℤ
  | .three => -60
  | .one => 48
  | .zero => 68
  | _ => 0

private theorem small6410_exterior_int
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
    (chg : ℤ) (hchg : 0 ≤ chg) (hchgLo : g1 - 8 ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 0 ∧ zz = 1) ∨ (g1 = 8 ∧ zd = 0 ∧ zz = 0) ∨ (16 ≤ g1 ∧ zd = 0 ∧ zz = 0)) :
    12 * (loss - k) ≤ 20 * x + 3 * chg + (0) := by
  suffices hgoal : 12 * (loss - k) - (20 * x + 3 * chg) ≤ 0 by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hg, hm, ho, hsc2, hsf, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, hep0, hm, ho, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hdl, hep0, hg1, hm, ho, hsc2, hsf, hwp, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, hep0, hm, ho, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hm, hpb1, hpeq, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hm, hpb1, hpeq, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, hep0, hm, ho, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hm, hpb1, hpeq, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hm, hpb1, hpeq, hpl, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hg, hm, ho, hsc2, hsf, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, he2_lo, hep0, hg, hm, hsc2, hzd]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, hep0, hm, ho, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hdl, hep0, hg1, hm, ho, hsc2, hsf, hwp, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, hep0, hm, ho, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, he2_lo, hep0, hm, hsc2, hwp]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hg1, hm, ho, hsc2, hsf, hyd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hdl, hep0, hg1, hm, ho, hsc2, hsf, hyd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr2, hdl, hep0, hg, hm, ho, hsc2, hsf, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr2, hdl, he2_lo, hep0, hg, hm, hsc2, hzd]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, hep0, hg1, hm, ho, hsc2, hsf, hyd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, hep0, hg1, hm, ho, hsc2, hsf, hyd, hzz]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hh, hm, hpb2, hpb_pos, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hh, hm, hpb2, hpb_pos, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hh, hm, hpb2, hpb_pos, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hdl, hep0, hg1, hh, hm, hpb2, hpb_pos, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, hep0, hm, ho, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, he2_lo, hep0, hm, hsc2, hwp]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hg1, hm, ho, hsc2, hsf, hyd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hdl, hep0, hg1, hm, ho, hsc2, hsf, hyd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr2, hdl, hep0, hh, hm, hpb2, hpb_pos, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr2, hdl, hep0, hh, hm, hpb2, hpb_pos, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, hep0, hg1, hm, ho, hsc2, hsf, hyd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, hep0, hg1, hm, ho, hsc2, hsf, hyd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hg, hm, ho, hsc2, hsf, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hloss, hm, hmp, hp, hpb1, hpb2, hpeq, hsf, hwr, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hdl, hep0, hg1, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hdl, hep0, hg1, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, hep0, hm, ho, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hloss, hm, hmp, hp, hpb1, hpb2, hpeq, hsf, hwr, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, hep0, hm, ho, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hloss, hm, hmp, hp, hpb1, hpb2, hpeq, hsf, hwr, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hg, hm, ho, hsc2, hsf, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, he2_lo, hep0, hg, hm, hsc2, hzd]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hdl, hep0, hg1, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hdl, hep0, hg1, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, hep0, hm, ho, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, he2_lo, hep0, hm, hsc2, hwp]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, hep0, hm, ho, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, he2_lo, hep0, hm, hsc2, hwp]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hh, hm, hpb2, hpb_pos, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hh, hm, hpb2, hpb_pos, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hdl, hep0, hg1, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hdl, hep0, hg1, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, hep0, hff, hg1, hh, hloss, hm, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, he2_lo, hep0, hm, hsc2, hwp]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr2, hdl, hep0, hh, hm, hpb2, hpb_pos, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr2, hdl, hep0, hh, hm, hpb2, hpb_pos, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hg, ho, hp, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hloss, hmp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, ho, hp, hsc2, hsf, hwp, hwr, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hdl, hep0, hg1, ho, hp, hsc2, hsf, hwp, hwr, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, hep0, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hloss, hmp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, hep0, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hloss, hmp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hg, ho, hp, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, ho, hp, hsc2, hsf, hwp, hwr, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hdl, hep0, hg1, ho, hp, hsc2, hsf, hwp, hwr, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, hep0, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, hep0, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hh, hp, hpb2, hpb_pos, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hh, hp, hpb2, hpb_pos, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hdl, hep0, hg1, hh, hp, hpb2, hpb_pos, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc1, hsc2, hwr]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc1, hsc2, hwr]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr2, hdl, hep0, hh, hp, hpb2, hpb_pos, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hcr2, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hcr1, hdl, hep0, hg, hg1, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc1, hsf, hwr, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            rcases (show x ≤ 2 ∨ 3 ≤ x by omega) with hx | hx <;> linarith
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hcf, hchgLo, hcr1, hdl, hep0, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, hep0, hg, hg1, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc1, hsf, hwr, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, hep0, hg, hg1, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc1, hsf, hwr, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hcr1, hdl, hep0, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hcf, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, hep0, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, hep0, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, he2_lo, hep0, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc1, hsc2, hwr]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc1, hsc2, hwr]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hcr2, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hcr2, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]

private theorem small6410_high_int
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
    (chg : ℤ) (hchg : 0 ≤ chg) (hchgLo : g1 - 8 ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 8 ∧ zd = 0 ∧ zz = 1) ∨ (16 ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    12 * (loss - k) ≤ 20 * x + 3 * chg + (0) := by
  suffices hgoal : 12 * (loss - k) - (20 * x + 3 * chg) ≤ 0 by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hg, hloss, ho, hpeq, hres, hsc2, hsf, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, he2_lo, hloss, hpeq, hres, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, he2_lo, hg1, hloss, hpeq, hres, hsc2, hsf, hwp, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hloss, ho, hpeq, hres, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hloss, ho, hpeq, hres, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hdl, hep0, hg, hg1, hloss, hm, ho, hpeq, hpl, hsf, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, he2_lo, hep0, hff, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, he2_lo, hep0, hff, hg1, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hyy0, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hdl, hep0, hg1, hloss, hm, ho, hpeq, hpl, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, he2_lo, hep0, hg1, hloss, hm, hpeq, hpl, hres, hsf, hyd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, he2_lo, hep0, hg1, hloss, hm, hpeq, hpl, hres, hsf, hyd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr2, hdl, hep0, hg, hg1, hloss, hm, ho, hpeq, hpl, hsf, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hcr2, he2_lo, hep0, hg1, hloss, hm, hpeq, hpl, hres, hsf, hyd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hcr2, he2_lo, hep0, hg1, hloss, hm, hpeq, hpl, hres, hsf, hyd, hzz]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hff, hg1, hloss, hm, ho, hpb2, hpb_pos, hpeq, hpl, hres, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, he2_lo, hep0, hff, hloss, hm, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, he2_lo, hep0, hff, hg1, hloss, hm, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hyy0, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hdl, hep0, hg1, hloss, hm, ho, hpeq, hpl, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, he2_lo, hep0, hg1, hloss, hm, hpeq, hpl, hres, hsf, hyd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, he2_lo, hep0, hg1, hloss, hm, hpeq, hpl, hres, hsf, hyd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr2, hdl, hep0, hff, hg1, hloss, hm, ho, hpb2, hpb_pos, hpeq, hpl, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hcr2, he2_lo, hep0, hg1, hloss, hm, hpeq, hpl, hres, hsf, hyd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hcr2, he2_lo, hep0, hg1, hloss, hm, hpeq, hpl, hres, hsf, hyd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hg, hg1_0, hm, ho, hp, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hloss, ho, hpeq, hres, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hloss, ho, hpeq, hres, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hdl, hep0, hg, hg1, hloss, ho, hp, hpeq, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hdl, hep0, hg, hg1, hloss, ho, hp, hpeq, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr2, hdl, hep0, hg, hg1, hloss, ho, hp, hpeq, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hdl, hep0, hff, hg1, hloss, hm, ho, hp, hpb2, hpb_pos, hpeq, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hdl, hep0, hff, hg1, hloss, hm, ho, hp, hpb2, hpb_pos, hpeq, hsf, hwp, hyy0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr2, hdl, hep0, hff, hg1, hloss, hm, ho, hp, hpb2, hpb_pos, hpeq, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg, hg1, hloss, hm, ho, hpeq, hpl, hres, hsf, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, he2_lo, hep0, hp, hsc2, hsf, hwp, hwr, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hdl, he2_lo, hep0, hg1, hp, hsc2, hsf, hwp, hwr, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hep0, hg1, hloss, hm, ho, hpeq, hpl, hres, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hep0, hg1, hloss, hm, ho, hpeq, hpl, hres, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg, hg1, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hdl, he2_lo, hep0, hff, hp, hpb1, hsc2, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hp, hpb1, hsc2, hsf, hwr, hyy0, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hep0, hg, hg1, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hep0, hg, hg1, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hdl, hep0, hff, hg1, hloss, ho, hpb2, hpb_pos, hpeq, hpl, hsc1, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hdl, he2_lo, hep0, hff, hp, hpb2, hpb_pos, hsc2, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hp, hpb2, hpb_pos, hsc2, hsf, hwr, hyy0, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hff, hg1, hloss, hmp, ho, hpb2, hpb_pos, hpeq, hpl, hsc1, hsf, hwr, hyy0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr2, hdl, hep0, hff, hg1, hloss, ho, hpb2, hpb_pos, hpeq, hpl, hsc1, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hg, hg1, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            rcases (show x ≤ 2 ∨ 3 ≤ x by omega) with hx | hx <;> linarith
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hcf, hchgLo, hcr1, hdl, hep0, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hdl, hep0, hg1, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hdl, hep0, hg1, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hdl, hep0, hg, hg1, hloss, ho, hp, hpeq, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hdl, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hyy0, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hdl, hep0, hg, hg1, hloss, ho, hp, hpeq, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hdl, hep0, hg, hg1, hloss, ho, hp, hpeq, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hdl, hep0, hff, hg1, hloss, ho, hp, hpb2, hpb_pos, hpeq, hsc1, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hdl, he2_lo, hep0, hff, hg1, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hloss, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hyy0, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hdl, hep0, hff, hg1, hloss, ho, hp, hpb2, hpb_pos, hpeq, hsc1, hsf, hwp, hyy0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr2, hdl, hep0, hff, hg1, hloss, ho, hp, hpb2, hpb_pos, hpeq, hsc1, hsf, hwr, hyy0, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]

private theorem small6410_exception_int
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
    (chg : ℤ) (hchg : 0 ≤ chg) (hchgLo : g1 - 8 ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 8 ∧ zd = 0 ∧ zz = 1) ∨ (16 ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    12 * (loss - k) ≤ 20 * x + 3 * chg + (0) := by
  suffices hgoal : 12 * (loss - k) - (20 * x + 3 * chg) ≤ 0 by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hdl, hep0, hff, hg, hh, hm, hsc2, hsf, hyy1, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, he2_lo, hep0, hm, hsc2, hwp]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hdl, he2_lo, hep0, hg1, hm, hsc2, hwp]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hdl, hep0, hff, hh, hm, hsc2, hsf, hwp, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hdl, hep0, hff, hh, hm, hsc2, hsf, hwp, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hg, hm, ho, hsc2, hsf, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, he2_lo, hep0, hm, hsc2, hwp]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hdl, he2_lo, hep0, hg1, hm, hsc2, hwp]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, hep0, hm, ho, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr1, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hyd, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchgLo, hcr1, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hyd, hyy1, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr2, hdl, hep0, hg, hm, ho, hsc2, hsf, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr1, hcr2, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hyd, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchgLo, hcr1, hcr2, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hyd, hyy1, hzz]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hh, hm, hpb2, hpb_pos, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hh, hm, hpb2, hpb_pos, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hdl, hep0, hg1, hh, hm, hpb2, hpb_pos, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, hep0, hm, ho, hsc2, hsf, hwp, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr1, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hyd, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchgLo, hcr1, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hyd, hyy1, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr2, hdl, hep0, hh, hm, hpb2, hpb_pos, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr1, hcr2, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hyd, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchgLo, hcr1, hcr2, he2_lo, hff, hg1, hh, hloss, hpeq, hres, hsc2, hyd, hyy1, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1_0, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hcf, hchg, hdl, hep0, hm, hmp, hp, hpb2, hsc2, hsf, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr2, hdl, hep0, hg1_0, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1_0, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hdl, hep0, hff, hh, hm, hsc2, hsf, hwp, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hwr, hyd, hyy1, hzd0]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hwr, hyd, hyy1, hzd0]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr2, hg1_0, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hwr, hyd, hyy1, hzd0]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hwr, hyd, hyy1, hzd0]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr1, hep0, hg1_0, hh, hloss, hm, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, hep0, hff, hg1, hh, hloss, hm, hp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwp, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hwr, hyd, hyy1, hzd0]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hwr, hyd, hyy1, hzd0]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr2, hep0, hg1_0, hh, hloss, hm, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hwr, hyd, hyy1, hzd0]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hwr, hyd, hyy1, hzd0]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hdl, hep0, hff, hg, hh, hp, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, he2_lo, hep0, hp, hsc2, hsf, hwp, hwr, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hdl, he2_lo, hep0, hg1, hp, hsc2, hsf, hwp, hwr, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hdl, hep0, hff, hh, hmcap, hp, hsc2, hsf, hwp, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hdl, hep0, hff, hh, hmcap, hp, hsc2, hsf, hwp, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hg, ho, hp, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, he2_lo, hep0, hp, hsc2, hsf, hwp, hwr, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hdl, he2_lo, hep0, hg1, hp, hsc2, hsf, hwp, hwr, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, hep0, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hdl, hep0, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hh, hp, hpb2, hpb_pos, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hh, hp, hpb2, hpb_pos, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hdl, hep0, hg1, hh, hp, hpb2, hpb_pos, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc1, hsc2, hwr]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr2, hdl, hep0, hh, hp, hpb2, hpb_pos, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hcf, hchg, hcr1, hdl, hep0, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hcf, hchgLo, hcr1, hdl, hep0, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hloss, hmp, hp, hpb1, hpb2, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hcr1, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchgLo, hcr1, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy0, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hwr, hyd, hyy1, hzd0]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hwr, hyd, hyy1, hzd0]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hwr, hyd, hyy1, hzd0]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hwr, hyd, hyy1, hzd0]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc1, hsc2, hwr]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hwr, hyd, hyy1, hzd0]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hwr, hyd, hyy1, hzd0]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hcr2, hdl, hep0, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hwr, hyd, hyy1, hzd0]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hff, hg1, hh, hloss, hp, hpeq, hwr, hyd, hyy1, hzd0]

private theorem small6410_three_int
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
    (chg : ℤ) (hchg : 0 ≤ chg) (hchgLo : g1 - 8 ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 8 ∧ zd = 0 ∧ zz = 1) ∨ (16 ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    12 * (loss - k) ≤ 20 * x + 3 * chg + (-60) := by
  suffices hgoal : 12 * (loss - k) - (20 * x + 3 * chg) ≤ -60 by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hff, hg, hh, hloss, hpeq, hres, hsc2, hsf, hyy1, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, he2_lo, hg1, hloss, hpeq, hres, hsc2, hsf, hwp, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hff, hh, hloss, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hff, hh, hloss, hpeq, hres, hsc2, hsf, hwp, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hm, hpb1, hpeq, hpl, hres, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hh, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hep0, hg1, hh, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hres, hsf, hwp, hwr, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hff, hg1, hh, hloss, hm, hpeq, hpl, hres, hsf, hyd, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hloss, hm, hpb1, hpeq, hpl, hres, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, hm, hpeq, hpl, hres, hsf, hyd, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hcr2, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpl, hres, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hh, hloss, hm, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hep0, hg1, hh, hloss, hm, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hres, hsf, hwp, hwr, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hff, hg1, hh, hloss, hm, hpeq, hpl, hres, hsf, hyd, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hloss, hm, hpb2, hpb_pos, hpeq, hpl, hres, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hcr2, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hcr2, hff, hg1, hh, hloss, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hff, hg, hg1, hh, hloss, hp, hpeq, hres, hsc1, hsf, hwr, hyy1, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hff, hg, hg1, hh, hloss, hp, hpeq, hres, hsc1, hsf, hwp, hwr, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hff, hg, hg1, hh, hloss, hp, hpeq, hres, hsc1, hsf, hwp, hwr, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hm, hp, hpb1, hpeq, hres, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hres, hsf, hwp, hwr, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hloss, hm, hp, hpb1, hpeq, hres, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hm, hp, hpb2, hpb_pos, hpeq, hres, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hep0, hff, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc1, hsf, hwp, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hloss, hm, hp, hpb2, hpb_pos, hpeq, hres, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hff, hg, hg1, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwr, hyy1, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, he2_lo, hep0, hg1, hloss, hp, hpeq, hres, hsc2, hsf, hwp, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hep0, hff, hg, hg1, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwp, hwr, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hep0, hff, hg, hg1, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwp, hwr, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hh, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hep0, hg1, hh, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwp, hwr, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hpb2, hpb_pos, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hloss, hmp, hpb2, hpb_pos, hpeq, hres, hsc1, hsf, hwp, hwr, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hloss, hpb2, hpb_pos, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hcr2, hep0, hff, hg1, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hcr1, hff, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hyy1, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hcf, hchgLo, hcr1, hg1, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hwp, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hwp, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, he2_lo, hep0, hg1, hloss, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hep0, hg1, hh, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1, hh, hloss, hmp, hp, hpb2, hpb_pos, hpeq, hres, hsf, hwp, hwr, hyy1, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr2, hep0, hg1, hh, hloss, hp, hpb2, hpb_pos, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : 0 ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]

private theorem small6410_one_int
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
    (chg : ℤ) (hchg : 0 ≤ chg) (hchgLo : g1 - 8 ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 8 ∧ zd = 0 ∧ zz = 1) ∨ (16 ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    12 * (loss - k) ≤ 20 * x + 3 * chg + (48) := by
  suffices hgoal : 12 * (loss - k) - (20 * x + 3 * chg) ≤ 48 by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hff, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchgLo, hcr1, hff, hg1, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hres, hsc2, hwr, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchg, hcr2, hff, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hff, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchgLo, hcr1, hff, hg1, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchgLo, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchg, hcr2, hff, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchgLo, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr1, hff, hg, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchgLo, hcr1, hff, hg1, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchgLo, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchg, hcr2, hff, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchgLo, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr1, hg1_0, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hg1, hh, hloss, hm, hmcap, hmp, hp, hpb2, hpeq, hres, hsf, hwr, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr2, hg1_0, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr1, hg1_0, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr2, hg1_0, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr1, hep0, hg1_0, hh, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr2, hep0, hg1_0, hh, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hg, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchgLo, hcr1, hep0, hff, hg1, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hres, hwp, hwr, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hg, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hres, hsf, hwr, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hep0, hff, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchgLo, hcr1, hep0, hff, hg1, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchg, hcr2, hep0, hff, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr1, hep0, hff, hg, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchgLo, hcr1, hep0, hff, hg1, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchg, hcr2, hep0, hff, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hcf, hchg, hcr1, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases (show Vv - sc ≤ 2 ∨ 3 ≤ Vv - sc by omega) with hx | hx <;> linarith
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hg1, hh, hloss, hm, hmcap, hmp, hp, hpb2, hpeq, hres, hsf, hwr, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hcf, hchg, hcr2, hg1, hloss, hm, hmcap, hmp, hp, hpb2, hpeq, hres, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]

private theorem small6410_zero_int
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
    (chg : ℤ) (hchg : 0 ≤ chg) (hchgLo : g1 - 8 ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 8 ∧ zd = 0 ∧ zz = 1) ∨ (16 ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    12 * (loss - k) ≤ 20 * x + 3 * chg + (68) := by
  suffices hgoal : 12 * (loss - k) - (20 * x + 3 * chg) ≤ 68 by linarith only [hgoal]
  have hyy0 : 0 ≤ yy := by rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by rcases hep with h | h <;> omega
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hm, hmcap, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hff, hh, hloss, hpeq, hres, hsc2, hsf, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchgLo, hcr1, hff, hg1, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr2, hdl, hep0, hm, hmcap, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hcr2, hdl, hff, hg1, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hm, hmcap, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hff, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchgLo, hcr1, hff, hg1, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hm, hpeq, hpl, hsc2, hsf, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchgLo, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr2, hdl, hep0, hm, hmcap, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchgLo, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hm, hmcap, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hff, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchgLo, hcr1, hff, hg1, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hm, hpeq, hpl, hsc2, hsf, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchgLo, hcr1, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr2, hdl, hep0, hm, hmcap, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchgLo, hcr1, hcr2, hff, hg1, hh, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hyy1, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr1, hg1_0, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr2, hg1_0, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep1, hff, hg1, hloss, hp, hpb1, hpeq, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr1, hg1_0, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hm, hmcap, hp, hpeq, hsc2, hsf, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr2, hg1_0, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr1, hep0, hg1_0, hh, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchg, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hchgLo, hcr1, hg1, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hm, hp, hpb1, hpeq, hsc2, hsf, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hchg, hcr2, hep0, hg1_0, hh, hloss, hm, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, ha, hcf, hchg, hcr1, hep0, hff, hh, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchgLo, hcr1, hep0, hff, hg1, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hdl, hep0, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hmcap, hp, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hep0, hff, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hdl, hep0, hg1, hmcap, hp, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hm, hp, hpeq, hpl, hsc2, hsf, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr2, hdl, hep0, hmcap, hp, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hmcap, hp, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hSeq, hcf, hchg, hcr1, hep0, hff, hh, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hdl, hep0, hg1, hmcap, hp, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hm, hp, hpeq, hpl, hsc2, hsf, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr2, hdl, hep0, hmcap, hp, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hyy1, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hcf, hchg, hcr1, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, ha, hcf, hchg, hcr1, hg1, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hcf, hchgLo, hcr1, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hcf, hchg, hdl, hep0, hg1, hloss, hm, hmcap, hmp, hp, hpb2, hpeq, hres, hsf, hwr]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hSeq, hcf, hchg, hcr2, hg1, hloss, hm, hmcap, hmp, hp, hpb2, hpeq, hres, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hcr1, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hmcap, hp, hpeq, hsc2, hsf, hwp, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchg, hcr2, hdl, hep0, hg1, hh, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
      · have hpb_pos : 1 ≤ pb := by clear * - hpb1 hpb2; omega
        rcases hcr with ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩ | ⟨hcr1, hcr2⟩
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr1, hdl, hep0, hff, hg, hg1, hh, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            rcases hyy with hyy | hyy <;> rcases hep with hep | hep <;> omega
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hcf, hchgLo, hcr1, hdl, hep0, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hP, hcf, hchg, hdl, hep0, hff, hg1, hh, hloss, hp, hpb1, hpeq, hsc2, hsf, hwp, hyy1, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
        ·
          rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, hchg, hcr2, hdl, hep0, hff, hg, hg1, hh, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hyy1, hzd, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchg, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]
          · have he2_lo : (-1) ≤ e2 := by clear * - ho hsf hzz; omega
            linarith only [hDeq, ha, hchgLo, hcr1, hcr2, hdl, hep0, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyd, hyy1, hzd0, hzz]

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

theorem TerminalPointRows.small_cost_6410 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (charge : ℤ)
    (chargeNonnegative : 0 ≤ charge) (charge8 : n.secondNumerator - 8 ≤ charge)
    (g1Cases : n.secondNumerator = 0 ∨ n.secondNumerator = 8 ∨ 16 ≤ n.secondNumerator) :
    12 * n.signedCost ≤ 20 * n.terminalDenominator + 3 * charge +
      k.smallBonus6410 := by
  have hsc := hsc_of data
  have hpe := hpe_of data
  have hpb := hpb_of (k := k) (n := n)
  have hg1_ext : k.isNode = 0 →
      (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨ (n.secondNumerator = 0 ∧ n.finalSource = 1) ∨
      (n.secondNumerator = 8 ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) ∨
      (16 ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) := by
    intro hk
    rcases g1Cases with h0 | h8 | h16
    · rcases data.second_source_simple with hz | hz
      · exact Or.inl ⟨h0, hz⟩
      · exact Or.inr (Or.inl ⟨h0, hz⟩)
    · have hzd : n.secondDenominator = 0 := by rcases data.coprime_second with h | h <;> omega
      exact Or.inr (Or.inr (Or.inl ⟨h8, hzd, data.exteriorY1 hk (by omega)⟩))
    · have hzd : n.secondDenominator = 0 := by rcases data.coprime_second with h | h <;> omega
      exact Or.inr (Or.inr (Or.inr ⟨h16, hzd, data.exteriorY1 hk (by omega)⟩))
  have hg1_node : k.isNode = 1 →
      (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
      (n.secondNumerator = 8 ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
      (16 ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
    intro hk
    have hzz := data.originY1 hk
    rcases g1Cases with h0 | h8 | h16
    · rw [h0] at hzz; simp at hzz; exact Or.inl ⟨h0, hzz⟩
    · have hzd : n.secondDenominator = 0 := by rcases data.coprime_second with h | h <;> omega
      rw [h8] at hzz; simp at hzz; exact Or.inr (Or.inl ⟨h8, hzd, hzz⟩)
    · have hzd : n.secondDenominator = 0 := by rcases data.coprime_second with h | h <;> omega
      rw [ite_eq_left (by omega)] at hzz; exact Or.inr (Or.inr ⟨h16, hzd, hzz⟩)
  cases k with
  | exterior =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.smallBonus6410, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := small6410_exterior_int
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
      charge chargeNonnegative charge8 (hg1_ext rfl)
    simpa [TerminalPointNumbers.signedCost] using hgoal
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.smallBonus6410, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := small6410_high_int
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
      charge chargeNonnegative charge8 (hg1_node rfl)
    simpa [TerminalPointNumbers.signedCost] using hgoal
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.smallBonus6410, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := small6410_exception_int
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
      charge chargeNonnegative charge8 (hg1_node rfl)
    simpa [TerminalPointNumbers.signedCost] using hgoal
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.smallBonus6410, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := small6410_three_int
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
      charge chargeNonnegative charge8 (hg1_node rfl)
    simpa [TerminalPointNumbers.signedCost] using hgoal
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.smallBonus6410, mul_one] at hsc hpe hpb ⊢
    have hgoal := small6410_one_int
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
      charge chargeNonnegative charge8 (hg1_node rfl)
    simpa [TerminalPointNumbers.signedCost] using hgoal
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.smallBonus6410, mul_one] at hsc hpe hpb ⊢
    have hgoal := small6410_zero_int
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
      charge chargeNonnegative charge8 (hg1_node rfl)
    simpa [TerminalPointNumbers.signedCost] using hgoal

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
