import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
import ProximityPrize.SubmissionBinaryLower.SmallGateKerD6410
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

/-- Tighter loss-power site bonuses for `4*cost ≤ 7*D + charge + bonus`. -/
def TerminalSiteKind.lossBonusTight : TerminalSiteKind → ℤ
  | .exception => -1
  | .three => -27
  | .one => 16
  | .zero => 20
  | _ => 0

private theorem loss471_ext_int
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
    (hcu1 : wp ≤ g + zd ∨ g1 + yd ≤ g + zd)
    (hcl : g + zd ≤ wp ∨ g1 + yd ≤ wp)
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1) 
    (az H chg : ℤ) (hH : 32 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 0 ∧ zz = 1) ∨ (g1 = H ∧ zd = 0 ∧ zz = 0) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 0))
    (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    4 * (loss - k) ≤ 7 * x + chg + (0) := by
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, hl, hm, ho, hsc2, hsf, hzd, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2]
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hm, ho, hsc2, hsf, hwp, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hm, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hchg, hdl, hep, hl, hm, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, hp, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, hl, hm, ho, hsc2, hsf, hzd, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hm, ho, hsc2, hsf, hwp, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, hl, hm, ho, hsc2, hsf, hzd, hzz]
              · rcases hrg with hr | hr
                · rcases hyy with hyy | hyy
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
                · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hg, hl, hloss, ho, hpeq, hr, hratio, hsc2, hsf, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hm, ho, hsc2, hsf, hwp, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · rcases hyy with hyy | hyy
                · rcases hrg with hr | hr
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
                · rcases hrg with hr | hr
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · rcases hrg with hr | hr
                · rcases hyy with hyy | hyy
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
                · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hg, hl, hloss, ho, hpeq, hr, hratio, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · rcases hyy with hyy | hyy
                · rcases hrg with hr | hr
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
                · rcases hrg with hr | hr
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, hl, hm, ho, hsc2, hsf, hzd, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2]
              · linarith only [hDeq, hH, ha, hchg, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, ha, hchgLo, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, hl, hm, ho, hsc2, hsf, hzd, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2]
              · linarith only [hDeq, hH, ha, hchg, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, ha, hchgLo, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, hl, hm, ho, hsc2, hsf, hzd, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, ha, hchg, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, ha, hchgLo, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, ha, hchg, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, ha, hchgLo, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, hl, hm, ho, hsc2, hsf, hzd, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hm, hp, hpeq, hsc2, hwr, hyy]
                · rcases hrg with hr | hr
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
                  · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hep, hff, hg1_0, hl, hloss, hm, ho, hp, hpb1, hpeq, hr, hratio, hsc2, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hH, ha, hchg, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, ha, hchgLo, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, ha, hchg, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, ha, hchgLo, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hm, hp, hpeq, hsc2, hwr, hyy]
                · rcases hrg with hr | hr
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hm, hp, hpeq, hsc2, hwr, hyy]
                · rcases hrg with hr | hr
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
                  · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hep, hff, hg1_0, hl, hloss, hm, ho, hp, hpb1, hpeq, hr, hratio, hsc2, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hm, hp, hpeq, hsc2, hwr, hyy]
                · rcases hrg with hr | hr
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, hl, ho, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hc, hchg, hdl, hep, ho, hp, hsc2, hsf, hwp, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hmcap, ho, hp, hsc2, hsf, hwp, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, hl, ho, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hh, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hc, hchg, hdl, hep, ho, hp, hsc2, hsf, hwp, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hmcap, ho, hp, hsc2, hsf, hwp, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hh, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hh, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hh, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, hl, ho, hp, hsc2, hsf, hwr, hzd, hzz]
              · rcases hyy with hyy | hyy
                · have h_rd : (2 : ℤ) * (4 * (loss - k)) ≤ (2 : ℤ) * (7 * x + chg + (0)) + 1 := by linarith only [hDeq, hP, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hpeq, hpl, hsc1, hsc2, hsf, hwr, hyy, hzz]
                  clear * - h_rd; omega
                · rcases hrg with hr | hr
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hchg, hcut, hdl, hep, hff, hg, hg1, hh, hloss, hp, hpeq, hpl, hsc2, hsf, hwr, hyy, hzz]
                  · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hep, hl, hloss, hmcap, ho, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hc, hchg, hdl, hep, ho, hp, hsc2, hsf, hwp, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hmcap, ho, hp, hsc2, hsf, hwp, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
              · rcases hyy with hyy | hyy
                · have h_rd : (2 : ℤ) * (4 * (loss - k)) ≤ (2 : ℤ) * (7 * x + chg + (0)) + 1 := by linarith only [hDeq, hP, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hpeq, hpl, hsc1, hsc2, hsf, hwr, hyy, hzz]
                  clear * - h_rd; omega
                · rcases hrg with hr | hr
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hchg, hcut, hdl, hep, hff, hg, hg1, hh, hloss, hp, hpeq, hpl, hsc2, hsf, hwr, hyy, hzz]
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hchg, hcut, hdl, hep, hff, hg, hg1, hh, hloss, hp, hpeq, hpl, hsc2, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, ho, hp, hsc1, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
              · rcases hyy with hyy | hyy
                · have h_rd : (2 : ℤ) * (4 * (loss - k)) ≤ (2 : ℤ) * (7 * x + chg + (0)) + 1 := by linarith only [hDeq, hP, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hpeq, hpl, hsc1, hsc2, hsf, hwr, hyy, hzz]
                  clear * - h_rd; omega
                · rcases hrg with hr | hr
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hchg, hcut, hdl, hep, hff, hg, hg1, hh, hloss, hp, hpeq, hpl, hsc2, hsf, hwr, hyy, hzz]
                  · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hep, hl, hloss, hmcap, ho, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
              · rcases hyy with hyy | hyy
                · have h_rd : (2 : ℤ) * (4 * (loss - k)) ≤ (2 : ℤ) * (7 * x + chg + (0)) + 1 := by linarith only [hDeq, hP, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hpeq, hpl, hsc1, hsc2, hsf, hwr, hyy, hzz]
                  clear * - h_rd; omega
                · rcases hrg with hr | hr
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hchg, hcut, hdl, hep, hff, hg, hg1, hh, hloss, hp, hpeq, hpl, hsc2, hsf, hwr, hyy, hzz]
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hchg, hcut, hdl, hep, hff, hg, hg1, hh, hloss, hp, hpeq, hpl, hsc2, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, ho, hp, hsc1, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
              · rcases hrg with hr | hr
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hcf, hchg, hdeq, hg1, hloss, hmp, hp, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hcf, hchgLo, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
              · rcases hrg with hr | hr
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hcf, hchg, hdeq, hg1, hloss, hmp, hp, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hcf, hchgLo, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hh, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hwr]
              · rcases hrg with hr | hr
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hep, hg1, hh, hl, hloss, hmcap, hmp, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hcf, hchgLo, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hwr]
              · rcases hrg with hr | hr
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hh, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hh, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg, hg1, hh, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · have h_rd : (2 : ℤ) * (4 * (loss - k)) ≤ (2 : ℤ) * (7 * x + chg + (0)) + 1 := by linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
                clear * - h_rd; omega
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(e2)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                    linarith only [hDeq, hcf, hchg, hcut, hdl, hep, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
                  · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hep, hff, hg, hg1, hh, hl, hloss, hmcap, hmp, hp, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hyy, hzz]
              · rcases hrg with hr | hr
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hep, hg1, hh, hl, hloss, hmcap, hmp, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · rcases hrg with hr | hr
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hp, hpeq, hsf, hwp, hwr, hyy, hzz]
                · have h_rd : (2 : ℤ) * (4 * (loss - k)) ≤ (2 : ℤ) * (7 * x + chg + (0)) + 1 := by linarith only [hDeq, hcf, hchg, hdl, hep, hff, hg1, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
                  clear * - h_rd; omega
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(e2)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                    linarith only [hDeq, hcf, hchg, hcut, hdl, hep, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
                  · have h_c0 : (3 : ℤ) * (-(e2)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                    linarith only [hDeq, hcf, hchg, hcut, hdl, hep, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, ho, hpb1, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · have h_rd : (2 : ℤ) * (4 * (loss - k)) ≤ (2 : ℤ) * (7 * x + chg + (0)) + 1 := by linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
                clear * - h_rd; omega
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(e2)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                    linarith only [hDeq, hcf, hchg, hcut, hdl, hep, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
                  · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hep, hff, hg, hg1, hh, hl, hloss, hmcap, hmp, hp, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hp, hpeq, hsf, hwp, hwr, hyy, hzz]
                · have h_rd : (2 : ℤ) * (4 * (loss - k)) ≤ (2 : ℤ) * (7 * x + chg + (0)) + 1 := by linarith only [hDeq, hcf, hchg, hdl, hep, hff, hg1, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
                  clear * - h_rd; omega
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(e2)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                    linarith only [hDeq, hcf, hchg, hcut, hdl, hep, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
                  · have h_c0 : (3 : ℤ) * (-(e2)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                    linarith only [hDeq, hcf, hchg, hcut, hdl, hep, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, ho, hpb1, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]

private theorem loss471_high_int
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
    (hcu1 : wp ≤ g + zd ∨ g1 + yd ≤ g + zd)
    (hcl : g + zd ≤ wp ∨ g1 + yd ≤ wp)
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1) (hres : 0 ≤ a + zz + 4 * sc)
    (az H chg : ℤ) (hH : 32 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (hpt_sp : kr ≤ a + 2 * R ∨ fw + o + g ≤ a + 2 * R)
    (hrt_sp : a + 2 * R ≤ kr ∨ fw + o + g ≤ kr)
    (hst_sp : kr ≤ fw + o + g ∨ a + 2 * R ≤ fw + o + g) :
    4 * (loss - k) ≤ 7 * x + chg + (0) := by
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · linarith only [hDeq, hSeq, ha, hchg, hloss, ho, hpeq, hres, hsc2, hsf, hwp, hzz]
    · rcases hcl with hl | hl
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hcu1 with hc | hc
          · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
            · linarith only [hDeq, hP, hSeq, ha, hc, hcf, hchg, hg_eq, hloss, hpeq, hres, hsc2, hsf, hzd0, hzz]
            · linarith only [hDeq, hSeq, ha, hchg, hg_ge, hl, hloss, ho, hpeq, hres, hsc2, hsf, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hc, hchg, hg1, hl, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
      · linarith only [hDeq, hH, hSeq, ha, hchg, hg1, hl, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, ha, hcf, hchgLo, hg1, hloss, ho, hpeq, hres, hsc2, hsf, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hg, hg1, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hwp, hzz]
        · rcases hep with hep | hep
          · rcases hcu1 with hc | hc
            · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
              · linarith only [hDeq, hP, hc, hcf, hchg, hdl, hep, hg_eq, hp, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hP, ha, hcf, hchg, hdl, hep, hff, hg_ge, hp, hpb1, hsc2, hsf, hwr, hyy, hzz]
            · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hloss, hmp, ho, hpb2, hpeq, hsc1, hsc2, hwr, hyd, hzd0]
          · linarith only [hDeq, hP, hcf, hchg, hdl, hep, ho, hp, hsc1, hsc2, hsf, hzz]
        · rcases hcl with hl | hl
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hl, hloss, hmcap, hmp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hl, hloss, hmcap, hmp, ho, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg, hg1, hl, hloss, hm, ho, hpeq, hpl, hres, hsf, hzd, hzz]
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hP, ha, hc, hcf, hep, hff, hg_eq, hpb1, hsc1, hsf, hwr, hyy, hzd0, hzz]
                · linarith only [hDeq, hchg, hdl, hep, hg_ge, hl, ho, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hP, hc, hcf, hchgLo, hdl, hep, hg1, ho, hp, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hchg, hdl, hep, hg1, hl, hloss, hp, hpeq, hpl, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hloss, hm, ho, hpeq, hpl, hres, hsf, hwp, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hchg, hdl, hep, hg1, hloss, ho, hp, hpeq, hpl, hsc1, hsf, hwp, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg, hg1, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hchg, hdl, hep, hg1, hl, hloss, hp, hpeq, hpl, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hloss, hm, ho, hpeq, hpl, hres, hsf, hwp, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hchg, hdl, hep, hg1, hloss, ho, hp, hpeq, hpl, hsc1, hsf, hwp, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg, hg1, hl, hloss, hm, ho, hpeq, hpl, hres, hsf, hzd, hzz]
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hP, ha, hc, hcf, hep, hff, hg_eq, hpb1, hsc1, hsf, hwr, hyy, hzd0, hzz]
                · linarith only [hDeq, hchg, hdl, hep, hg_ge, hl, ho, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hP, hc, hcf, hchgLo, hdl, hep, hg1, ho, hp, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hchg, hdl, hep, hg1, hl, hloss, hp, hpeq, hpl, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hloss, hm, ho, hpeq, hpl, hres, hsf, hwp, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hchg, hdl, hep, hg1, hloss, ho, hp, hpeq, hpl, hsc1, hsf, hwp, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg, hg1, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hchg, hdl, hep, hg1, hl, hloss, hp, hpeq, hpl, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hloss, hm, ho, hpeq, hpl, hres, hsf, hwp, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hchg, hdl, hep, hg1, hloss, ho, hp, hpeq, hpl, hsc1, hsf, hwp, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hres, hsf, hwp, hwr, hzz]
        · rcases hcu1 with hc | hc
          · rcases hcl with hl | hl
            · rcases hrg with hr | hr
              · rcases hep with hep | hep
                · rcases hpt_sp with hpt | hpt
                  · linarith only [hDeq, hH, ha, hchg, hdeq, hdl, hep, hg1, hl, hloss, hp, hpeq, hpt, hsc2, hsf, hwr, hzd, hzz]
                  · rcases hst_sp with hst | hst
                    · linarith only [hDeq, hH, ha, hchg, hdeq, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc2, hsf, hst, hwr, hzd, hzz]
                    · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                      · rcases hrt_sp with hrt | hrt
                        · rcases (show m ≤ (41 : ℤ) ∨ (42 : ℤ) ≤ m by omega) with hb0 | hb0
                          · linarith only [hDeq, hH, ha, hb0, hc, hchg, hdl, hep, hg1, hloss, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                          · rcases (show o ≤ (22 : ℤ) ∨ (23 : ℤ) ≤ o by omega) with hb1 | hb1
                            · linarith only [hDeq, hSeq, hVeq, ha, hb0, hb1, hc, hdeq, hdl, hep, hg1, hg_eq, hp, hr, hratio, hres, hsf, hwr, hzd0, hzz]
                            · rcases (show kr ≤ (21 : ℤ) ∨ (22 : ℤ) ≤ kr by omega) with hb2 | hb2
                              · linarith only [hDeq, hb1, hb2, hchg, hdeq, hdl, hep, hg, hloss, hp, hsf, hst, hwp, hwr, hzz]
                              · rcases (show az ≤ (10 : ℤ) ∨ (11 : ℤ) ≤ az by omega) with hb3 | hb3
                                · linarith only [hDeq, hSeq, hVeq, hb2, hb3, hc, hchg, hdeq, hdl, hep, hloss, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
                                · rcases (show Vv ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ Vv by omega) with hb4 | hb4
                                  · rcases (show az ≤ (12 : ℤ) ∨ (13 : ℤ) ≤ az by omega) with hb5 | hb5
                                    · rcases (show R ≤ (-12 : ℤ) ∨ (-11 : ℤ) ≤ R by omega) with hb6 | hb6
                                      · linarith only [hDeq, hSeq, hVeq, ha, hb5, hb6, hc, hdeq, hdl, hep, hg1, hp, hpeq, hpt, hr, hratio, hsf, hwr, hzd0]
                                      · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (0)) + 2 := by linarith only [hDeq, hVeq, ha, hb4, hb6, hc, hchg, hdeq, hdl, hep, hloss, hsc2, hsf, hst, hwr, hzd0, hzz]
                                        clear * - h_rd; omega
                                    · rcases (show Vv ≤ (-2 : ℤ) ∨ (-1 : ℤ) ≤ Vv by omega) with hb6 | hb6
                                      · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (0)) + 2 := by linarith only [hDeq, hSeq, hVeq, ha, hb6, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzz]
                                        clear * - h_rd; omega
                                      · linarith only [hDeq, hSeq, hVeq, ha, hb5, hb6, hchg, hdeq, hg1, hg_eq, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwp, hwr, hzd, hzz]
                                  · linarith only [hDeq, hSeq, hVeq, ha, hb3, hb4, hchg, hdeq, hg1, hg_eq, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwp, hwr, hzd, hzz]
                        · rcases (show m ≤ (41 : ℤ) ∨ (42 : ℤ) ≤ m by omega) with hb0 | hb0
                          · linarith only [hDeq, hH, ha, hb0, hc, hchg, hdl, hep, hg1, hloss, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                          · rcases (show o ≤ (22 : ℤ) ∨ (23 : ℤ) ≤ o by omega) with hb1 | hb1
                            · linarith only [hDeq, hSeq, hVeq, ha, hb0, hb1, hc, hdeq, hdl, hep, hg1, hg_eq, hp, hr, hratio, hres, hsf, hwr, hzd0, hzz]
                            · rcases (show kr ≤ (21 : ℤ) ∨ (22 : ℤ) ≤ kr by omega) with hb2 | hb2
                              · linarith only [hDeq, hb1, hb2, hchg, hdeq, hdl, hep, hg, hloss, hp, hsf, hst, hwp, hwr, hzz]
                              · rcases (show az ≤ (10 : ℤ) ∨ (11 : ℤ) ≤ az by omega) with hb3 | hb3
                                · linarith only [hDeq, hSeq, hVeq, hb2, hb3, hc, hchg, hdeq, hdl, hep, hloss, hpeq, hratio, hsc2, hsf, hwr, hzd, hzz]
                                · rcases (show Vv ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ Vv by omega) with hb4 | hb4
                                  · rcases (show az ≤ (12 : ℤ) ∨ (13 : ℤ) ≤ az by omega) with hb5 | hb5
                                    · rcases (show R ≤ (-12 : ℤ) ∨ (-11 : ℤ) ≤ R by omega) with hb6 | hb6
                                      · linarith only [hDeq, hSeq, hVeq, ha, hb5, hb6, hc, hdeq, hdl, hep, hg1, hp, hpeq, hpt, hr, hratio, hsf, hwr, hzd0]
                                      · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (0)) + 2 := by linarith only [hDeq, hVeq, ha, hb4, hb6, hc, hchg, hdeq, hdl, hep, hloss, hsc2, hsf, hst, hwr, hzd0, hzz]
                                        clear * - h_rd; omega
                                    · rcases (show Vv ≤ (-2 : ℤ) ∨ (-1 : ℤ) ≤ Vv by omega) with hb6 | hb6
                                      · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (0)) + 2 := by linarith only [hDeq, hSeq, hVeq, ha, hb6, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzz]
                                        clear * - h_rd; omega
                                      · linarith only [hDeq, hSeq, hVeq, ha, hb5, hb6, hchg, hdeq, hg1, hg_eq, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwp, hwr, hzd, hzz]
                                  · linarith only [hDeq, hSeq, hVeq, ha, hb3, hb4, hchg, hdeq, hg1, hg_eq, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwp, hwr, hzd, hzz]
                      · rcases hrt_sp with hrt | hrt
                        · rcases (show fw ≤ (-31 : ℤ) ∨ (-30 : ℤ) ≤ fw by omega) with hb0 | hb0
                          · rcases (show m ≤ (41 : ℤ) ∨ (42 : ℤ) ≤ m by omega) with hb1 | hb1
                            · linarith only [hDeq, hH, ha, hb1, hc, hchg, hdl, hep, hg1, hloss, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                            · rcases (show o ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ o by omega) with hb2 | hb2
                              · linarith only [hDeq, hSeq, hVeq, ha, hb0, hb2, hc, hdeq, hdl, hep, hff, hg1, hp, hpb1, hpeq, hr, hratio, hres, hsf, hwr, hyy, hzd0, hzz]
                              · rcases (show Vv ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ Vv by omega) with hb3 | hb3
                                · rcases (show x ≤ (13 : ℤ) ∨ (14 : ℤ) ≤ x by omega) with hb4 | hb4
                                  · rcases (show R ≤ (-12 : ℤ) ∨ (-11 : ℤ) ≤ R by omega) with hb5 | hb5
                                    · linarith only [hDeq, hSeq, hVeq, ha, hb4, hb5, hc, hdeq, hdl, hep, hg1, hp, hr, hratio, hres, hsf, hwr, hzd0, hzz]
                                    · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (0)) + 2 := by linarith only [hDeq, hVeq, ha, hb3, hb5, hc, hchg, hdeq, hdl, hep, hp, hsc2, hsf, hwr, hzd0, hzz]
                                      clear * - h_rd; omega
                                  · rcases (show m ≤ (53 : ℤ) ∨ (54 : ℤ) ≤ m by omega) with hb5 | hb5
                                    · linarith only [hDeq, hb4, hb5, hc, hchg, hdl, hep, hsc2, hsf, hwr, hzd0, hzz]
                                    · rcases (show Vv ≤ (-2 : ℤ) ∨ (-1 : ℤ) ≤ Vv by omega) with hb6 | hb6
                                      · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (0)) + 2 := by linarith only [hDeq, hSeq, hVeq, ha, hb6, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzz]
                                        clear * - h_rd; omega
                                      · linarith only [hDeq, hSeq, hVeq, ha, hb5, hb6, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                                · linarith only [hDeq, hSeq, hVeq, ha, hb1, hb3, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                          · linarith only [hDeq, hH, ha, hb0, hc, hchg, hdl, hep, hff, hg1, hloss, hp, hpb1, hpeq, hpt, hsc2, hsf, hyy, hzd0, hzz]
                        · rcases (show fw ≤ (-31 : ℤ) ∨ (-30 : ℤ) ≤ fw by omega) with hb0 | hb0
                          · rcases (show m ≤ (41 : ℤ) ∨ (42 : ℤ) ≤ m by omega) with hb1 | hb1
                            · linarith only [hDeq, hH, ha, hb1, hc, hchg, hdl, hep, hg1, hloss, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                            · rcases (show o ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ o by omega) with hb2 | hb2
                              · linarith only [hDeq, hSeq, hVeq, ha, hb0, hb2, hc, hdeq, hdl, hep, hff, hg1, hp, hpb1, hpeq, hr, hratio, hres, hsf, hwr, hyy, hzd0, hzz]
                              · rcases (show Vv ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ Vv by omega) with hb3 | hb3
                                · rcases (show x ≤ (13 : ℤ) ∨ (14 : ℤ) ≤ x by omega) with hb4 | hb4
                                  · rcases (show R ≤ (-12 : ℤ) ∨ (-11 : ℤ) ≤ R by omega) with hb5 | hb5
                                    · linarith only [hDeq, hSeq, hVeq, ha, hb4, hb5, hc, hdeq, hdl, hep, hg1, hp, hr, hratio, hres, hsf, hwr, hzd0, hzz]
                                    · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (0)) + 2 := by linarith only [hDeq, hVeq, ha, hb3, hb5, hc, hchg, hdeq, hdl, hep, hp, hsc2, hsf, hwr, hzd0, hzz]
                                      clear * - h_rd; omega
                                  · rcases (show m ≤ (53 : ℤ) ∨ (54 : ℤ) ≤ m by omega) with hb5 | hb5
                                    · linarith only [hDeq, hb4, hb5, hc, hchg, hdl, hep, hsc2, hsf, hwr, hzd0, hzz]
                                    · rcases (show Vv ≤ (-2 : ℤ) ∨ (-1 : ℤ) ≤ Vv by omega) with hb6 | hb6
                                      · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (0)) + 2 := by linarith only [hDeq, hSeq, hVeq, ha, hb6, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzz]
                                        clear * - h_rd; omega
                                      · linarith only [hDeq, hSeq, hVeq, ha, hb5, hb6, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                                · linarith only [hDeq, hSeq, hVeq, ha, hb1, hb3, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                          · linarith only [hDeq, hH, ha, hb0, hc, hchg, hdl, hep, hff, hg1, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hyy, hzd0, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hcf, hchg, hdeq, hg1, hloss, hmp, hp, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hc, hcf, hchg, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hyd, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hc, hcf, hchg, hg1, hloss, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, ha, hchg, hg, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hzd, hzz]
            · rcases hrg with hr | hr
              · rcases hep with hep | hep
                · rcases hpt_sp with hpt | hpt
                  · linarith only [hDeq, hH, ha, hchg, hdeq, hdl, hep, hg1, hl, hloss, hp, hpeq, hpt, hsc2, hsf, hwr, hzd, hzz]
                  · rcases hst_sp with hst | hst
                    · linarith only [hDeq, hH, ha, hchg, hdeq, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc2, hsf, hst, hwr, hzd, hzz]
                    · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                      · linarith only [hH, ha, hc, hep, hff, hg1, hg_eq, hloss, hmcap, hp, hpb1, hpeq, hsc2, hwr, hyy, hzd0]
                      · rcases hrt_sp with hrt | hrt
                        · have h_c0 : (3 : ℤ) * (-(e2)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [ho, hsf, hzz]
                          have hcut : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                          have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (0)) + 2 := by linarith only [hDeq, hSeq, hVeq, ha, hc, hchg, hcut, hdeq, hdl, hep, hff, hg1, hloss, hp, hpb1, hpeq, hr, hratio, hsf, hst, hwr, hyy, hzd, hzz]
                          clear * - h_rd; omega
                        · have h_c0 : (3 : ℤ) * (-(e2)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [ho, hsf, hzz]
                          have hcut : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                          have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (0)) + 2 := by linarith only [hDeq, hSeq, hVeq, ha, hc, hchg, hcut, hdeq, hdl, hep, hff, hg1, hloss, hp, hpb1, hpeq, hr, hratio, hsc2, hsf, hwr, hyy, hzd, hzz]
                          clear * - h_rd; omega
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hl, hloss, hmcap, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hg1, hl, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hchg, hdl, hep, hg, hg1, hloss, ho, hp, hpeq, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc1, hsf, hwr, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, ha, hchg, hg, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hc, hchg, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hc, hchgLo, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hchg, hdl, hep, hg, hg1, hloss, ho, hp, hpeq, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc1, hsf, hwr, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, ha, hchg, hg, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hzd, hzz]
            · rcases hrg with hr | hr
              · rcases hep with hep | hep
                · rcases hpt_sp with hpt | hpt
                  · linarith only [hDeq, hH, ha, hchg, hdeq, hdl, hep, hg1, hl, hloss, hp, hpeq, hpt, hsc2, hsf, hwr, hzd, hzz]
                  · rcases hst_sp with hst | hst
                    · linarith only [hDeq, hH, ha, hchg, hdeq, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc2, hsf, hst, hwr, hzd, hzz]
                    · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                      · linarith only [hH, ha, hc, hep, hff, hg1, hg_eq, hloss, hmcap, hp, hpb1, hpeq, hsc2, hwr, hyy, hzd0]
                      · rcases hrt_sp with hrt | hrt
                        · have h_c0 : (3 : ℤ) * (-(e2)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [ho, hsf, hzz]
                          have hcut : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                          have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (0)) + 2 := by linarith only [hDeq, hSeq, hVeq, ha, hc, hchg, hcut, hdeq, hdl, hep, hff, hg1, hloss, hp, hpb1, hpeq, hr, hratio, hsf, hst, hwr, hyy, hzd, hzz]
                          clear * - h_rd; omega
                        · have h_c0 : (3 : ℤ) * (-(e2)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [ho, hsf, hzz]
                          have hcut : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                          have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (0)) + 2 := by linarith only [hDeq, hSeq, hVeq, ha, hc, hchg, hcut, hdeq, hdl, hep, hff, hg1, hloss, hp, hpb1, hpeq, hr, hratio, hsc2, hsf, hwr, hyy, hzd, hzz]
                          clear * - h_rd; omega
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hl, hloss, hmcap, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hg1, hl, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hchg, hdl, hep, hg, hg1, hloss, ho, hp, hpeq, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hchg, hdl, hep, hg1, hh, hloss, ho, hp, hpb1, hpeq, hsc1, hsf, hwp, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, ha, hchg, hg, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hc, hchg, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hc, hchgLo, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hchg, hdl, hep, hg, hg1, hloss, ho, hp, hpeq, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hchg, hdl, hep, hg1, hh, hloss, ho, hp, hpb1, hpeq, hsc1, hsf, hwp, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]

private theorem loss471_exc_int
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
    (hcu1 : wp ≤ g + zd ∨ g1 + yd ≤ g + zd)
    (hcl : g + zd ≤ wp ∨ g1 + yd ≤ wp)
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1) (hres : 0 ≤ a + zz + 4 * sc)
    (az H chg : ℤ) (hH : 32 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (hpt_sp : kr ≤ a + 2 * R ∨ fw + o + g ≤ a + 2 * R)
    (hrt_sp : a + 2 * R ≤ kr ∨ fw + o + g ≤ kr)
    (hst_sp : kr ≤ fw + o + g ∨ a + 2 * R ≤ fw + o + g) :
    4 * (loss - k) ≤ 7 * x + chg + (-1) := by
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hSeq, ha, hchg, hdl, hff, hg, hloss, hpb1, hpeq, hres, hsc2, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, hSeq, ha, hchg, hdl, hff, hg1, hg_ge, hl, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyy, hzd, hzz]
              · rcases hrt_sp with hrt | hrt
                · linarith only [hDeq, hH, hSeq, ha, hchg, hdeq, hg1, hloss, hpeq, hres, hrt, hsc2, hsf, hzz]
                · have h_rd : (6 : ℤ) * (4 * (loss - k)) ≤ (6 : ℤ) * (7 * x + chg + (-1)) + 5 := by linarith only [hDeq, hP, hc, hcf, hchg, hdeq, hloss, ho, hrt, hsc2, hsf, hzd0, hzz]
                  clear * - h_rd; omega
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hm, ho, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hm, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hm, ho, hsc2, hsf, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hSeq, ha, hchg, hdl, hff, hg, hloss, hpb1, hpeq, hres, hsc2, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hff, hg1, hg_ge, hloss, hm, hmp, hpb1, hpb2, hpeq, hres, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hSeq, ha, hchg, hdl, hff, hg, hloss, hpb1, hpeq, hres, hsc2, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, hSeq, ha, hchg, hdl, hff, hg1, hg_ge, hl, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyy, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hSeq, ha, hchg, hdl, hff, hg, hloss, hpb1, hpeq, hres, hsc2, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hff, hg1, hg_ge, hloss, hm, hmp, hpb1, hpb2, hpeq, hres, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hh, hm, hsc2, hsf, hwp, hyy, hzz]
                · linarith only [hDeq, hSeq, hchg, hep, hff, hg1, hg_ge, hh, hl, hloss, hm, ho, hpeq, hpl, hres, hsf, hyy, hzd, hzz]
              · rcases hrt_sp with hrt | hrt
                · linarith only [hDeq, hH, hSeq, ha, hchg, hdeq, hg1, hloss, hpeq, hres, hrt, hsc2, hsf, hzz]
                · have h_rd : (6 : ℤ) * (4 * (loss - k)) ≤ (6 : ℤ) * (7 * x + chg + (-1)) + 5 := by linarith only [hDeq, hP, hc, hcf, hchg, hdeq, hloss, ho, hrt, hsc2, hsf, hzd0, hzz]
                  clear * - h_rd; omega
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hm, ho, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hm, ho, hsc2, hsf, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hh, hm, hsc2, hsf, hwp, hyy, hzz]
                · rcases hrt_sp with hrt | hrt
                  · linarith only [hDeq, hSeq, ha, hchg, hdeq, hg1_0, hloss, hpeq, hres, hrt, hsc2, hsf, hzz]
                  · linarith only [hDeq, hchg, hdeq, hg_ge, hloss, ho, hrt, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hh, hm, hsc2, hsf, hwp, hyy, hzz]
                · linarith only [hDeq, hSeq, hchg, hep, hff, hg1, hg_ge, hh, hl, hloss, hm, ho, hpeq, hpl, hres, hsf, hyy, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hh, hm, hsc2, hsf, hwp, hyy, hzz]
                · rcases hrt_sp with hrt | hrt
                  · linarith only [hDeq, hSeq, ha, hchg, hdeq, hg1_0, hloss, hpeq, hres, hrt, hsc2, hsf, hzz]
                  · linarith only [hDeq, hchg, hdeq, hg_ge, hloss, ho, hrt, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hh, hm, hsc2, hsf, hwp, hyy, hzz]
                · linarith only [hDeq, hSeq, hchg, hep, hff, hg1, hg_ge, hh, hl, hloss, hm, ho, hpeq, hpl, hres, hsf, hyy, hzd, hzz]
              · rcases hrt_sp with hrt | hrt
                · linarith only [hDeq, hH, hSeq, ha, hchg, hdeq, hg1, hloss, hpeq, hres, hrt, hsc2, hsf, hzz]
                · have h_rd : (6 : ℤ) * (4 * (loss - k)) ≤ (6 : ℤ) * (7 * x + chg + (-1)) + 5 := by linarith only [hDeq, hP, hc, hcf, hchg, hdeq, hloss, ho, hrt, hsc2, hsf, hzd0, hzz]
                  clear * - h_rd; omega
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hm, ho, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hm, ho, hsc2, hsf, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hh, hm, hsc2, hsf, hwp, hyy, hzz]
                · rcases hrt_sp with hrt | hrt
                  · linarith only [hDeq, hSeq, ha, hchg, hdeq, hg1_0, hloss, hpeq, hres, hrt, hsc2, hsf, hzz]
                  · linarith only [hDeq, hchg, hdeq, hg_ge, hloss, ho, hrt, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hh, hm, hsc2, hsf, hwp, hyy, hzz]
                · linarith only [hDeq, hSeq, hchg, hep, hff, hg1, hg_ge, hh, hl, hloss, hm, ho, hpeq, hpl, hres, hsf, hyy, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hh, hm, hsc2, hsf, hwp, hyy, hzz]
                · rcases hrt_sp with hrt | hrt
                  · linarith only [hDeq, hSeq, ha, hchg, hdeq, hg1_0, hloss, hpeq, hres, hrt, hsc2, hsf, hzz]
                  · linarith only [hDeq, hchg, hdeq, hg_ge, hloss, ho, hrt, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hloss, hm, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · rcases hcl with hl | hl
          · linarith only [hDeq, hH, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, hcf, hchg, hg1, hl, hloss, hm, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, ha, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hSeq, ha, hchg, hff, hg1_0, hg_eq, hh, hm, hp, hres, hsc2, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg1, hg_ge, hh, hloss, hp, hpeq, hsf, hwp, hwr, hyy, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, ha, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hc, hchg, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hc, hchgLo, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hSeq, ha, hchg, hff, hg1_0, hg_eq, hh, hm, hp, hres, hsc2, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg1, hg_ge, hh, hloss, hp, hpeq, hsf, hwp, hwr, hyy, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, ha, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hSeq, ha, hchg, hff, hg1_0, hg_eq, hh, hm, hp, hres, hsc2, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg1, hg_ge, hh, hloss, hp, hpeq, hsf, hwp, hwr, hyy, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, ha, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hc, hchg, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hc, hchgLo, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hSeq, ha, hchg, hff, hg1_0, hg_eq, hh, hm, hp, hres, hsc2, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg1, hg_ge, hh, hloss, hp, hpeq, hsf, hwp, hwr, hyy, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg, hg1, hloss, hpb1, hpeq, hpl, hsc2, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg1, hg_ge, hl, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyy, hzd, hzz]
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hP, hc, hcf, hchg, hdl, hep, hg_eq, hp, hsc2, hsf, hwr, hzd0, hzz]
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg_ge, hl, hp, hpb1, hsc2, hsf, hwr, hyy, hzd, hzz]
              · linarith only [hDeq, hH, hP, hc, hcf, hchgLo, hdl, hep, hg1, ho, hp, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg, hg1, hloss, hpb1, hpeq, hpl, hsc2, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, ha, hcf, hchg, hdl, hep, hff, hg1, hg_ge, hloss, hmp, hpb1, hpb2, hpeq, hpl, hsc1, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg, hg1, hloss, hpb1, hpeq, hpl, hsc2, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg1, hg_ge, hl, hloss, hpb1, hpeq, hpl, hsc1, hsf, hwr, hyy, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg, hg1, hloss, hpb1, hpeq, hpl, hsc2, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, ha, hcf, hchg, hdl, hep, hff, hg1, hg_ge, hloss, hmp, hpb1, hpb2, hpeq, hpl, hsc1, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg, hh, hp, hsc2, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, hchg, hdl, hep, hff, hg1, hg_ge, hh, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyy, hzd, hzz]
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hP, hc, hcf, hchg, hdl, hep, hg_eq, hp, hsc2, hsf, hwr, hzd0, hzz]
                · linarith only [hDeq, hchg, hdl, hep, hg_ge, hl, ho, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hP, hc, hcf, hchgLo, hdl, hep, hg1, ho, hp, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg, hh, hp, hsc2, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hg_ge, hh, hloss, hmp, ho, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg, hh, hp, hsc2, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, hchg, hdl, hep, hff, hg1, hg_ge, hh, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyy, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg, hh, hp, hsc2, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hg_ge, hh, hloss, hmp, ho, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg, hh, hp, hsc2, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, hchg, hdl, hep, hff, hg1, hg_ge, hh, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyy, hzd, hzz]
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hP, hc, hcf, hchg, hdl, hep, hg_eq, hp, hsc2, hsf, hwr, hzd0, hzz]
                · linarith only [hDeq, hchg, hdl, hep, hg_ge, hl, ho, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hP, hc, hcf, hchgLo, hdl, hep, hg1, ho, hp, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg, hh, hp, hsc2, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, hchg, hdl, hep, hff, hg1, hg_ge, hh, hloss, ho, hpeq, hpl, hsc2, hsf, hwp, hwr, hyy, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, ho, hp, hsc1, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg, hh, hp, hsc2, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, hchg, hdl, hep, hff, hg1, hg_ge, hh, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyy, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg, hh, hp, hsc2, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, hchg, hdl, hep, hff, hg1, hg_ge, hh, hloss, ho, hpeq, hpl, hsc2, hsf, hwp, hwr, hyy, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, ho, hp, hsc1, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · rcases hcu1 with hc | hc
          · rcases hcl with hl | hl
            · rcases hrg with hr | hr
              · rcases hep with hep | hep
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hcf, hchg, hdeq, hg1, hloss, hmp, hp, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hc, hcf, hchg, hg1, hl, hloss, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hc, hcf, hchg, hg1, hloss, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
              · rcases hrg with hr | hr
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hcf, hchg, hdeq, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hcf, hchgLo, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hwr]
              · rcases hrg with hr | hr
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hcf, hchg, hdeq, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hcf, hchgLo, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hp, hpeq, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg1, hg_ge, hh, hl, hloss, hp, hpeq, hsf, hwr, hyy, hzd, hzz]
              · rcases hrg with hr | hr
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hcf, hchg, hdeq, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hcf, hchgLo, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · rcases hrg with hr | hr
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hcf, hchgLo, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hp, hpeq, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg1, hg_ge, hh, hloss, hp, hpeq, hsf, hwp, hwr, hyy, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hp, hpeq, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg1, hg_ge, hh, hl, hloss, hp, hpeq, hsf, hwr, hyy, hzd, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hp, hpeq, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, ha, hchg, hdl, hep, hff, hg1, hg_ge, hh, hloss, hp, hpeq, hsf, hwp, hwr, hyy, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]

private theorem loss471_three_int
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
    (hcu1 : wp ≤ g + zd ∨ g1 + yd ≤ g + zd)
    (hcl : g + zd ≤ wp ∨ g1 + yd ≤ wp)
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1) (hres : 18 ≤ a + zz + 4 * sc)
    (az H chg : ℤ) (hH : 32 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1)) :
    4 * (loss - k) ≤ 7 * x + chg + (-27) := by
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · rcases hpe with ⟨hp, hpl⟩ | hp
      · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
        · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
          · rcases hep with hep | hep
            · have h_rd : (6 : ℤ) * (4 * (loss - k)) ≤ (6 : ℤ) * (7 * x + chg + (-27)) + 5 := by linarith only [hDeq, hSeq, ha, hchg, hep, hff, hg1, hh, hloss, hm, hpeq, hpl, hres, hsf, hwp, hyy, hzz]
              clear * - h_rd; omega
            · linarith only [hDeq, hSeq, ha, hchg, hep, hff, hg1, hh, hloss, hm, hpeq, hpl, hres, hsf, hwp, hyy, hzz]
          · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (-27)) + 2 := by linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hg1, hg_ge, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hwp, hyy, hzz]
            clear * - h_rd; omega
        · rcases hcu1 with hc | hc
          · rcases hcl with hl | hl
            · rcases hep with hep | hep
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hm, hpb1, hpeq, hpl, hres, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hm, hpb1, hpeq, hpl, hres, hsf, hwr, hzd, hzz]
            · rcases hep with hep | hep
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [ha, hep, hff, hg_eq, hh, hm, hpb1, hwr, hyy]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hloss, hm, hpeq, hpl, hres, hsf, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hloss, hm, hpeq, hpl, hres, hsf, hzz]
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [ha, hep, hff, hg_eq, hh, hm, hpb1, hwr, hyy]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hloss, hm, hpeq, hpl, hres, hsf, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hloss, hm, hpeq, hpl, hres, hsf, hzz]
          · rcases hcl with hl | hl
            · rcases hep with hep | hep
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hm, hpb1, hpeq, hpl, hres, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hm, hpb1, hpeq, hpl, hres, hsf, hwr, hzd, hzz]
            · rcases hep with hep | hep
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [ha, hep, hff, hg_eq, hh, hm, hpb1, hwr, hyy]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hloss, hm, hpeq, hpl, hres, hsf, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hloss, hm, hpeq, hpl, hres, hsf, hzz]
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [ha, hep, hff, hg_eq, hh, hm, hpb1, hwr, hyy]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hloss, hm, hpeq, hpl, hres, hsf, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hloss, hm, hpeq, hpl, hres, hsf, hzz]
        · rcases hcu1 with hc | hc
          · rcases hcl with hl | hl
            · rcases hep with hep | hep
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hm, hpb1, hpeq, hpl, hres, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hm, hpb1, hpeq, hpl, hres, hsf, hwr, hzd, hzz]
            · rcases hep with hep | hep
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [ha, hep, hff, hg_eq, hh, hm, hpb1, hwr, hyy]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hloss, hm, hpeq, hpl, hres, hsf, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hloss, hm, hpeq, hpl, hres, hsf, hzz]
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [ha, hep, hff, hg_eq, hh, hm, hpb1, hwr, hyy]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hloss, hm, hpeq, hpl, hres, hsf, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hloss, hm, hpeq, hpl, hres, hsf, hzz]
          · rcases hcl with hl | hl
            · rcases hep with hep | hep
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hm, hpb1, hpeq, hpl, hres, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hm, hpb1, hpeq, hpl, hres, hsf, hwr, hzd, hzz]
            · rcases hep with hep | hep
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [ha, hep, hff, hg_eq, hh, hm, hpb1, hwr, hyy]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hloss, hm, hpeq, hpl, hres, hsf, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hloss, hm, hpeq, hpl, hres, hsf, hzz]
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [ha, hep, hff, hg_eq, hh, hm, hpb1, hwr, hyy]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hloss, hm, hpeq, hpl, hres, hsf, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hloss, hm, hpeq, hpl, hres, hsf, hzz]
      · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
        · linarith only [hDeq, hSeq, ha, hchg, hff, hg, hg1, hh, hloss, hp, hpeq, hres, hsc1, hsf, hwp, hwr, hyy, hzz]
        · rcases hcl with hl | hl
          · linarith only [hDeq, hSeq, ha, hchg, hff, hg1, hg_ge, hh, hl, hloss, hp, hpeq, hres, hsc1, hsf, hwr, hyy, hzd, hzz]
          · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
            · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (-27)) + 2 := by linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hg1, hg_ge, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hwp, hyy, hzz]
              clear * - h_rd; omega
            · rcases hep with hep | hep
              · rcases hcu1 with hc | hc
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hff, hg1, hg_ge, hh, hloss, hp, hpeq, hres, hsc1, hsf, hwr, hyy, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hff, hg1, hg_ge, hh, hloss, hp, hpeq, hres, hsc1, hsf, hwr, hyy, hzz]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hff, hg1, hg_ge, hh, hloss, hp, hpeq, hres, hsc1, hsf, hwr, hyy, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hff, hg1, hg_ge, hh, hloss, hp, hpeq, hres, hsc1, hsf, hwr, hyy, hzz]
              · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (-27)) + 2 := by linarith only [hDeq, hSeq, ha, hcf, hchg, hep, hff, hg1, hg_ge, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsf, hwp, hwr, hyy, hzz]
                clear * - h_rd; omega
            · rcases hcu1 with hc | hc
              · rcases hep with hep | hep
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hff, hg1, hg_ge, hh, hloss, hp, hpeq, hres, hsc1, hsf, hwr, hyy, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hff, hg1, hg_ge, hh, hloss, hp, hpeq, hres, hsc1, hsf, hwr, hyy, hzz]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hh, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hh, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hzz]
              · rcases hep with hep | hep
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hff, hg1, hg_ge, hh, hloss, hp, hpeq, hres, hsc1, hsf, hwr, hyy, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hff, hg1, hg_ge, hh, hloss, hp, hpeq, hres, hsc1, hsf, hwr, hyy, hzz]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hh, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hh, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hzz]
    · rcases hcl with hl | hl
      · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
        · rcases hpe with ⟨hp, hpl⟩ | hp
          · rcases hcu1 with hc | hc
            · rcases hrg with hr | hr
              · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
                · rcases hep with hep | hep
                  · have h_c0 : (6 : ℤ) * (-(x)) ≤ (6 : ℤ) * (-1) + 5 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hloss, hpeq, hres, hsc2, hsf, hzz]
                  · have h_c0 : (6 : ℤ) * (-(x)) ≤ (6 : ℤ) * (-1) + 5 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hloss, hpeq, hres, hsc2, hsf, hzz]
                · rcases hep with hep | hep
                  · linarith only [ha, hep, hff, hg_eq, hh, hm, hpb1, hwr, hyy]
                  · linarith only [ha, hep, hff, hg_eq, hh, hm, hpb1, hwr, hyy]
                · rcases hep with hep | hep
                  · linarith only [ha, hep, hff, hg_eq, hh, hm, hpb1, hwr, hyy]
                  · linarith only [ha, hep, hff, hg_eq, hh, hm, hpb1, hwr, hyy]
              · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hff, hh, hloss, hpeq, hr, hratio, hsc2, hsf, hwp, hyy, hzd0, hzz]
            · linarith only [hH, hc, hg1, hg_eq, hyd, hzd0]
          · linarith only [hDeq, hH, hSeq, ha, hchg, hg1, hg_eq, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwp, hwr, hzz]
        · linarith only [hDeq, hSeq, ha, hchg, hff, hg_ge, hh, hl, hloss, hpeq, hres, hsc2, hsf, hyy, hzd, hzz]
      · linarith only [hDeq, hH, hSeq, ha, hchg, hg1, hl, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hzz]
    · linarith only [hDeq, hH, hP, hSeq, ha, hcf, hchgLo, hg1, hloss, ho, hpeq, hres, hsc2, hsf, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hSeq, ha, hchg, hep, hff, hg, hg1, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, hSeq, ha, hchg, hff, hg1, hg_ge, hh, hl, hloss, hpb1, hpeq, hpl, hres, hsf, hwr, hyy, hzd, hzz]
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · rcases hrg with hr | hr
                  · have h_c0 : (6 : ℤ) * (-(x)) ≤ (6 : ℤ) * (-1) + 5 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg_eq, hloss, hp, hpeq, hres, hsc2, hsf, hwp, hwr, hzz]
                  · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hep, hff, hg_eq, hh, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwp, hwr, hyy, hzd0, hzz]
                · linarith only [hDeq, hSeq, ha, hchg, hep, hff, hg_ge, hh, hl, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyy, hzd, hzz]
              · linarith only [hDeq, hH, hP, hSeq, ha, hcf, hchgLo, hep, hg1, hl, hloss, ho, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hl, hloss, hp, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
              · rcases hrg with hr | hr
                · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, hep, hg_eq, hp, hsc1, hsf, hwp, hwr, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg_eq, hloss, hp, hpeq, hres, hsc2, hsf, hwp, hwr, hzz]
                  · linarith only [hDeq, hSeq, ha, hchg, hep, hff, hg_ge, hh, hl, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyy, hzd, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, hchg, hdeq, hep, hl, hloss, hp, hpeq, hr, hratio, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hSeq, ha, hchgLo, hep, hg1, hl, hloss, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
              · rcases hep with hep | hep
                · linarith only [hDeq, hSeq, ha, hchg, hep, hff, hg, hg1, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hg_eq, hloss, hp, hpeq, hpl, hres, hsc1, hsf, hwp, hwr, hzz]
              · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (-27)) + 2 := by linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hg1, hg_ge, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hwp, hyy, hzz]
                clear * - h_rd; omega
            · linarith only [hDeq, hH, hSeq, ha, hc, hcf, hchg, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hc, hcf, hchgLo, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hyd, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
            · rcases hep with hep | hep
              · linarith only [hDeq, hSeq, ha, hchg, hep, hff, hg, hg1, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwp, hwr, hyy, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hg_eq, hloss, hp, hpeq, hpl, hres, hsc1, hsf, hwp, hwr, hzz]
            · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (-27)) + 2 := by linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hg1, hg_ge, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hwp, hyy, hzz]
              clear * - h_rd; omega
          · rcases hcl with hl | hl
            · linarith only [hDeq, hH, hSeq, ha, hc, hcf, hchg, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hyd, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hc, hcf, hchg, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hyd, hzd0, hzz]
          · linarith only [hDeq, hH, hP, hSeq, ha, hc, hcf, hchgLo, hg1, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hSeq, ha, hchgLo, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hSeq, ha, hchgLo, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [ha, hep, hff, hg_eq, hh, hpb1, hsc1, hwr, hyy]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hff, hg1, hg_ge, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwr, hyy, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hff, hg1, hg_ge, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [ha, hep, hff, hg_eq, hh, hpb1, hsc1, hwr, hyy]
                · linarith only [hDeq, hSeq, ha, hcf, hchg, hep, hff, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwp, hwr, hyy, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [ha, hep, hff, hg_eq, hh, hpb1, hsc1, hwr, hyy]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hff, hg1, hg_ge, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwr, hyy, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hff, hg1, hg_ge, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [ha, hep, hff, hg_eq, hh, hpb1, hsc1, hwr, hyy]
                · linarith only [hDeq, hSeq, ha, hcf, hchg, hep, hff, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwp, hwr, hyy, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hSeq, ha, hchgLo, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hSeq, ha, hchgLo, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [ha, hep, hff, hg_eq, hh, hpb1, hsc1, hwr, hyy]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hff, hg1, hg_ge, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwr, hyy, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hff, hg1, hg_ge, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [ha, hep, hff, hg_eq, hh, hpb1, hsc1, hwr, hyy]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hh, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hh, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [ha, hep, hff, hg_eq, hh, hpb1, hsc1, hwr, hyy]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hff, hg1, hg_ge, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwr, hyy, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hff, hg1, hg_ge, hh, hloss, hpeq, hpl, hres, hsc1, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [ha, hep, hff, hg_eq, hh, hpb1, hsc1, hwr, hyy]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hh, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hg1, hh, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
          · rcases hcu1 with hc | hc
            · rcases hcl with hl | hl
              · rcases hrg with hr | hr
                · rcases hep with hep | hep
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-1) + 1 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hSeq, hcf, hchg, hcut, hff, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hyy, hzz]
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-1) + 1 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hSeq, hcf, hchg, hcut, hff, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hyy, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hff, hg, hg1, hh, hl, hloss, hmcap, hmp, hp, hpb2, hpeq, hr, hratio, hsf, hwr, hyy, hzz]
              · rcases hep with hep | hep
                · rcases hrg with hr | hr
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-1) + 1 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hSeq, hcf, hchg, hcut, hff, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hyy, hzz]
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-1) + 1 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hSeq, hcf, hchg, hcut, hff, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hyy, hzz]
                · rcases hrg with hr | hr
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-1) + 1 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hSeq, hcf, hchg, hcut, hff, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hyy, hzz]
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-1) + 1 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hSeq, hcf, hchg, hcut, hff, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hyy, hzz]
            · rcases hcl with hl | hl
              · rcases hrg with hr | hr
                · rcases hep with hep | hep
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-1) + 1 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hSeq, hcf, hchg, hcut, hff, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hyy, hzz]
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-1) + 1 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hSeq, hcf, hchg, hcut, hff, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hyy, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hff, hg, hg1, hh, hl, hloss, hmcap, hmp, hp, hpb2, hpeq, hr, hratio, hsf, hwr, hyy, hzz]
              · rcases hep with hep | hep
                · rcases hrg with hr | hr
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-1) + 1 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hSeq, hcf, hchg, hcut, hff, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hyy, hzz]
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-1) + 1 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hSeq, hcf, hchg, hcut, hff, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hyy, hzz]
                · rcases hrg with hr | hr
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-1) + 1 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hSeq, hcf, hchg, hcut, hff, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hyy, hzz]
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-1) + 1 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hSeq, hcf, hchg, hcut, hff, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hyy, hzz]
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hg1, hg_ge, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc1, hsf, hwr, hyy, hzz]
        · rcases hcu1 with hc | hc
          · rcases hcl with hl | hl
            · rcases hrg with hr | hr
              · have h_rd : (6 : ℤ) * (4 * (loss - k)) ≤ (6 : ℤ) * (7 * x + chg + (-27)) + 5 := by linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hr, hratio, hres, hsc2, hsf, hwr, hzd, hzz]
                clear * - h_rd; omega
              · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hcf, hchg, hdeq, hg1, hloss, hmp, hp, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hc, hcf, hchg, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hyd, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hc, hcf, hchg, hg1, hloss, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
              · rcases hrg with hr | hr
                · have h_rd : (6 : ℤ) * (4 * (loss - k)) ≤ (6 : ℤ) * (7 * x + chg + (-27)) + 5 := by linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hr, hratio, hres, hsc2, hsf, hwr, hzd, hzz]
                  clear * - h_rd; omega
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hSeq, ha, hchgLo, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
              · rcases hrg with hr | hr
                · have h_rd : (6 : ℤ) * (4 * (loss - k)) ≤ (6 : ℤ) * (7 * x + chg + (-27)) + 5 := by linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hr, hratio, hres, hsc2, hsf, hwr, hzd, hzz]
                  clear * - h_rd; omega
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hSeq, ha, hchgLo, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (-27)) + 2 := by linarith only [hDeq, hSeq, ha, hcf, hchg, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
                clear * - h_rd; omega
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · rcases hep with hep | hep
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hc, hchg, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hc, hchgLo, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (-27)) + 2 := by linarith only [hDeq, hSeq, ha, hcf, hchg, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
                clear * - h_rd; omega
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
              · rcases hrg with hr | hr
                · have h_rd : (6 : ℤ) * (4 * (loss - k)) ≤ (6 : ℤ) * (7 * x + chg + (-27)) + 5 := by linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hr, hratio, hres, hsc2, hsf, hwr, hzd, hzz]
                  clear * - h_rd; omega
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hSeq, ha, hchgLo, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
              · rcases hrg with hr | hr
                · have h_rd : (6 : ℤ) * (4 * (loss - k)) ≤ (6 : ℤ) * (7 * x + chg + (-27)) + 5 := by linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hr, hratio, hres, hsc2, hsf, hwr, hzd, hzz]
                  clear * - h_rd; omega
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hSeq, ha, hchgLo, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [ha, hep, hff, hg_eq, hh, hpb1, hsc1, hwr, hyy]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hcf, hchg, hcut, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hres, hsf, hwr, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hcf, hchg, hcut, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hres, hsf, hwr, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [ha, hep, hff, hg_eq, hh, hpb1, hsc1, hwr, hyy]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hdl, hep, hg1, hh, hloss, hp, hpb1, hpeq, hres, hsf, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hdl, hep, hg1, hh, hloss, hp, hpb1, hpeq, hres, hsf, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · rcases hep with hep | hep
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hc, hchg, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hc, hchgLo, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [ha, hep, hff, hg_eq, hh, hpb1, hsc1, hwr, hyy]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hcf, hchg, hcut, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hres, hsf, hwr, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hcf, hchg, hcut, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hres, hsf, hwr, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [ha, hep, hff, hg_eq, hh, hpb1, hsc1, hwr, hyy]
                · rcases hrg with hr | hr
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hdl, hep, hg1, hh, hloss, hp, hpb1, hpeq, hres, hsf, hzz]
                  · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hDeq, ha, hff, hh, hsf, hwp, hyy, hzz]
                    have hcut : (1 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hSeq, ha, hchg, hcut, hdl, hep, hg1, hh, hloss, hp, hpb1, hpeq, hres, hsf, hzz]
              · linarith only [hDeq, hH, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hchgLo, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsf, hwr, hyd, hzd0, hzz]

private theorem loss471_one_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : -1 ≤ h) (ho : -1 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcu1 : wp ≤ g + zd ∨ g1 + yd ≤ g + zd)
    (hcl : g + zd ≤ wp ∨ g1 + yd ≤ wp)
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1) (hres : -10 ≤ a + zz + 4 * sc)
    (az H chg : ℤ) (hH : 32 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1))
    (hpt_sp : kr ≤ a + 2 * R ∨ fw + o + g ≤ a + 2 * R)
    (hrt_sp : a + 2 * R ≤ kr ∨ fw + o + g ≤ kr)
    (hst_sp : kr ≤ fw + o + g ∨ a + 2 * R ≤ fw + o + g) :
    4 * (loss - k) ≤ 7 * x + chg + (16) := by
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hm, hmcap, hsc2, hsf, hwr, hzd, hzz]
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hP, hSeq, hc, hcf, hchg, hdl, hff, hg_eq, hloss, hpb1, hpeq, hres, hsc2, hsf, hwr, hyy, hzd0]
                · linarith only [hDeq, hSeq, ha, hchg, hep, hff, hg_ge, hl, hloss, hpb1, hpeq, hres, hsc1, hsc2, hsf, hwr, hyy, hzd, hzz]
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hm, ho, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hm, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hl, hm, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, hp, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hm, hmcap, hsc2, hsf, hwr, hzd, hzz]
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hP, hc, hcf, hchg, hdl, hep, hg_eq, hm, hsc2, hzd0]
                · linarith only [hDeq, hSeq, hchg, hff, hg_ge, hh, hl, hloss, ho, hpeq, hres, hsc2, hsf, hyy, hzd, hzz]
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hm, ho, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hm, hmcap, hsc2, hsf, hwr, hzd, hzz]
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hP, hc, hcf, hchg, hdl, hep, hg_eq, hm, hsc2, hzd0]
                · linarith only [hDeq, hSeq, hchg, hff, hg_ge, hh, hl, hloss, ho, hpeq, hres, hsc2, hsf, hyy, hzd, hzz]
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hm, ho, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hSeq, hchg, hff, hg_eq, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwp, hwr, hyy, hzz]
                · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (16)) + 2 := by linarith only [hDeq, hP, hSeq, hcf, hchg, hep, hff, hg1, hh, hloss, hm, hpeq, hpl, hres, hsc2, hsf, hyy, hzz]
                  clear * - h_rd; omega
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hm, hmcap, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hSeq, hchg, hff, hg_eq, hh, hloss, hm, hmcap, hpeq, hres, hsc2, hsf, hwp, hwr, hyy, hzz]
                · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (16)) + 2 := by linarith only [hDeq, hP, hSeq, hcf, hchg, hep, hff, hg1, hh, hloss, hm, hpeq, hpl, hres, hsc2, hsf, hyy, hzz]
                  clear * - h_rd; omega
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · linarith only [hDeq, hP, hSeq, hcf, hchg, hg1, hloss, hm, hmp, ho, hp, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
        · rcases hcl with hl | hl
          · linarith only [hDeq, hH, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hH, hSeq, hcf, hchg, hg1, hl, hloss, hm, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzz]
        · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hg1, hloss, hm, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hc, hchg, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hc, hchgLo, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hSeq, hchg, hg1_0, hg_eq, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwp, hwr, hzz]
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hff, hg1, hg_ge, hh, hloss, hp, hpeq, hwp, hwr, hyy]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hc, hchg, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hc, hchgLo, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hSeq, hchg, hg1_0, hg_eq, hloss, hm, hmcap, hp, hpeq, hres, hsc2, hsf, hwp, hwr, hzz]
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hff, hg1, hg_ge, hh, hloss, hp, hpeq, hwp, hwr, hyy]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hmcap, hp, hsc2, hsf, hwr, hzd, hzz]
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hP, hc, hcf, hchg, hdl, hep, hg_eq, hp, hsc2, hsf, hwr, hzd0, hzz]
                · linarith only [hDeq, hSeq, ha, hchg, hep, hff, hg_ge, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hyy, hzd, hzz]
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hmcap, ho, hp, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hmcap, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hmcap, hp, hsc2, hsf, hwr, hzd, hzz]
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hP, hc, hcf, hchg, hdl, hep, hg_eq, hp, hsc2, hsf, hwr, hzd0, hzz]
                · linarith only [hDeq, hSeq, hchg, hep, hff, hg_ge, hh, hl, hloss, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyy, hzd, hzz]
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hmcap, ho, hp, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hmcap, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hmcap, hp, hsc2, hsf, hwr, hzd, hzz]
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hP, hc, hcf, hchg, hdl, hep, hg_eq, hp, hsc2, hsf, hwr, hzd0, hzz]
                · linarith only [hDeq, hSeq, hchg, hep, hff, hg_ge, hh, hl, hloss, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyy, hzd, hzz]
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hmcap, ho, hp, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hep, hff, hg1, hh, hloss, hm, hpeq, hpl, hres, hsf, hwp, hyy, hzz]
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hff, hg1, hg_ge, hh, hloss, hpeq, hpl, hsc1, hsc2, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hmcap, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hep, hff, hg1, hh, hloss, hm, hpeq, hpl, hres, hsf, hwp, hyy, hzz]
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hff, hg1, hg_ge, hh, hloss, hpeq, hpl, hsc1, hsc2, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · linarith only [hDeq, hP, hSeq, hcf, hchg, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
        · rcases hcu1 with hc | hc
          · rcases hcl with hl | hl
            · rcases hrg with hr | hr
              · rcases hpt_sp with hpt | hpt
                · linarith only [hDeq, hH, hSeq, ha, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hpt, hres, hsc2, hsf, hwr, hzd, hzz]
                · rcases hep with hep | hep
                  · rcases hst_sp with hst | hst
                    · linarith only [hDeq, hH, hSeq, ha, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hres, hsc2, hsf, hst, hwr, hzd, hzz]
                    · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                      · rcases hrt_sp with hrt | hrt
                        · rcases (show x ≤ (10 : ℤ) ∨ (11 : ℤ) ≤ x by omega) with hb0 | hb0
                          · linarith only [hDeq, hH, hSeq, hVeq, ha, hb0, hdeq, hg1, hg_eq, hloss, hp, hpeq, hr, hratio, hres, hsc2, hsf, hwp, hwr, hzd0, hzz]
                          · rcases (show az ≤ (10 : ℤ) ∨ (11 : ℤ) ≤ az by omega) with hb1 | hb1
                            · linarith only [hDeq, hSeq, hVeq, hb0, hb1, hc, hchg, hdeq, hdl, hep, hloss, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
                            · rcases (show Vv ≤ (-2 : ℤ) ∨ (-1 : ℤ) ≤ Vv by omega) with hb2 | hb2
                              · rcases (show x ≤ (16 : ℤ) ∨ (17 : ℤ) ≤ x by omega) with hb3 | hb3
                                · rcases (show sc ≤ (-3 : ℤ) ∨ (-2 : ℤ) ≤ sc by omega) with hb4 | hb4
                                  · rcases (show x ≤ (13 : ℤ) ∨ (14 : ℤ) ≤ x by omega) with hb5 | hb5
                                    · rcases (show R ≤ (-13 : ℤ) ∨ (-12 : ℤ) ≤ R by omega) with hb6 | hb6
                                      · linarith only [hDeq, hSeq, hVeq, hb5, hb6, hc, hchg, hdeq, hdl, hep, hg1, hloss, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                                      · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (16)) + 2 := by linarith only [hDeq, hSeq, hVeq, hb2, hb6, hc, hchg, hdeq, hdl, hep, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
                                        clear * - h_rd; omega
                                    · rcases (show Vv ≤ (-3 : ℤ) ∨ (-2 : ℤ) ≤ Vv by omega) with hb6 | hb6
                                      · linarith only [hDeq, hVeq, hb3, hb6, hc, hchg, hdeq, hdl, hep, hsc2, hsf, hwr, hzd0, hzz]
                                      · linarith only [hDeq, hSeq, hVeq, hb4, hb5, hb6, hdeq, hg1, hg_eq, hloss, hp, hpeq, hr, hratio, hres, hsc2, hsf, hwp, hwr, hzd0, hzz]
                                  · linarith only [hDeq, hSeq, hVeq, hb2, hb3, hb4, hchg, hdeq, hloss, hpeq, hsf, hzz]
                                · rcases (show m ≤ (65 : ℤ) ∨ (66 : ℤ) ≤ m by omega) with hb4 | hb4
                                  · rcases (show kr ≤ (31 : ℤ) ∨ (32 : ℤ) ≤ kr by omega) with hb5 | hb5
                                    · linarith only [hDeq, hb3, hb5, hc, hchg, hdeq, hdl, hep, hsc2, hsf, hwr, hzd0, hzz]
                                    · linarith only [hDeq, hVeq, hb2, hb4, hb5, hc, hchg, hdeq, hsc2, hsf, hwr, hzd0, hzz]
                                  · rcases (show sc ≤ (-3 : ℤ) ∨ (-2 : ℤ) ≤ sc by omega) with hb5 | hb5
                                    · have h_rd : (32 : ℤ) * (4 * (loss - k)) ≤ (32 : ℤ) * (7 * x + chg + (16)) + 31 := by linarith only [hDeq, hSeq, hVeq, hb4, hb5, hchg, hdeq, hg1, hg_eq, hloss, hp, hpeq, hr, hratio, hres, hsc2, hsf, hwp, hwr, hzd, hzz]
                                      clear * - h_rd; omega
                                    · linarith only [hDeq, hSeq, hVeq, ha, hb2, hb5, hchg, hdeq, hg1, hg_eq, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwp, hwr, hzd, hzz]
                              · linarith only [hDeq, hSeq, hVeq, ha, hb1, hb2, hchg, hdeq, hg1, hg_eq, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwp, hwr, hzd, hzz]
                        · rcases (show x ≤ (10 : ℤ) ∨ (11 : ℤ) ≤ x by omega) with hb0 | hb0
                          · linarith only [hDeq, hH, hSeq, hVeq, ha, hb0, hdeq, hg1, hg_eq, hloss, hp, hpeq, hr, hratio, hres, hsc2, hsf, hwp, hwr, hzd0, hzz]
                          · rcases (show az ≤ (10 : ℤ) ∨ (11 : ℤ) ≤ az by omega) with hb1 | hb1
                            · linarith only [hDeq, hSeq, hVeq, hb0, hb1, hc, hchg, hdeq, hdl, hep, hloss, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
                            · rcases (show Vv ≤ (-2 : ℤ) ∨ (-1 : ℤ) ≤ Vv by omega) with hb2 | hb2
                              · rcases (show x ≤ (16 : ℤ) ∨ (17 : ℤ) ≤ x by omega) with hb3 | hb3
                                · rcases (show sc ≤ (-3 : ℤ) ∨ (-2 : ℤ) ≤ sc by omega) with hb4 | hb4
                                  · rcases (show x ≤ (13 : ℤ) ∨ (14 : ℤ) ≤ x by omega) with hb5 | hb5
                                    · rcases (show R ≤ (-13 : ℤ) ∨ (-12 : ℤ) ≤ R by omega) with hb6 | hb6
                                      · linarith only [hDeq, hSeq, hVeq, hb5, hb6, hc, hchg, hdeq, hdl, hep, hg1, hloss, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                                      · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (16)) + 2 := by linarith only [hDeq, hSeq, hVeq, hb2, hb6, hc, hchg, hdeq, hdl, hep, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
                                        clear * - h_rd; omega
                                    · rcases (show Vv ≤ (-3 : ℤ) ∨ (-2 : ℤ) ≤ Vv by omega) with hb6 | hb6
                                      · linarith only [hDeq, hVeq, hb3, hb6, hc, hchg, hdeq, hdl, hep, hsc2, hsf, hwr, hzd0, hzz]
                                      · linarith only [hDeq, hSeq, hVeq, hb4, hb5, hb6, hdeq, hg1, hg_eq, hloss, hp, hpeq, hr, hratio, hres, hsc2, hsf, hwp, hwr, hzd0, hzz]
                                  · linarith only [hDeq, hSeq, hVeq, hb2, hb3, hb4, hchg, hdeq, hloss, hpeq, hsf, hzz]
                                · rcases (show m ≤ (65 : ℤ) ∨ (66 : ℤ) ≤ m by omega) with hb4 | hb4
                                  · rcases (show kr ≤ (31 : ℤ) ∨ (32 : ℤ) ≤ kr by omega) with hb5 | hb5
                                    · linarith only [hDeq, hb3, hb5, hc, hchg, hdeq, hdl, hep, hsc2, hsf, hwr, hzd0, hzz]
                                    · linarith only [hDeq, hVeq, hb2, hb4, hb5, hc, hchg, hdeq, hsc2, hsf, hwr, hzd0, hzz]
                                  · rcases (show sc ≤ (-3 : ℤ) ∨ (-2 : ℤ) ≤ sc by omega) with hb5 | hb5
                                    · have h_rd : (32 : ℤ) * (4 * (loss - k)) ≤ (32 : ℤ) * (7 * x + chg + (16)) + 31 := by linarith only [hDeq, hSeq, hVeq, hb4, hb5, hchg, hdeq, hg1, hg_eq, hloss, hp, hpeq, hr, hratio, hres, hsc2, hsf, hwp, hwr, hzd, hzz]
                                      clear * - h_rd; omega
                                    · linarith only [hDeq, hSeq, hVeq, ha, hb2, hb5, hchg, hdeq, hg1, hg_eq, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwp, hwr, hzd, hzz]
                              · linarith only [hDeq, hSeq, hVeq, ha, hb1, hb2, hchg, hdeq, hg1, hg_eq, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwp, hwr, hzd, hzz]
                      · rcases hrt_sp with hrt | hrt
                        · rcases (show x ≤ (10 : ℤ) ∨ (11 : ℤ) ≤ x by omega) with hb0 | hb0
                          · linarith only [hDeq, hH, hSeq, hVeq, ha, hb0, hdeq, hg1, hl, hloss, hp, hpeq, hr, hratio, hres, hsc2, hsf, hwr, hzd0, hzz]
                          · rcases (show ep ≤ (21 : ℤ) ∨ (22 : ℤ) ≤ ep by omega) with hb1 | hb1
                            · linarith only [hDeq, hb0, hb1, hc, hchg, hdl, hep, hsc2, hsf, hwr, hzd0, hzz]
                            · rcases (show Vv ≤ (-2 : ℤ) ∨ (-1 : ℤ) ≤ Vv by omega) with hb2 | hb2
                              · rcases (show az ≤ (15 : ℤ) ∨ (16 : ℤ) ≤ az by omega) with hb3 | hb3
                                · rcases (show a ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ a by omega) with hb4 | hb4
                                  · rcases (show wp ≤ (16 : ℤ) ∨ (17 : ℤ) ≤ wp by omega) with hb5 | hb5
                                    · rcases (show sc ≤ (-3 : ℤ) ∨ (-2 : ℤ) ≤ sc by omega) with hb6 | hb6
                                      · linarith only [hb4, hb6, hres, hzz]
                                      · linarith only [hDeq, hSeq, hVeq, hb2, hb3, hb6, hchg, hdeq, hloss, hpeq, hratio, hsf, hzd, hzz]
                                    · linarith only [hDeq, hSeq, hVeq, ha, hb3, hb5, hc, hchg, hdeq, hep, hff, hloss, hp, hpb1, hpeq, hpt, hratio, hres, hsf, hwr, hyy, hzd0, hzz]
                                  · rcases (show x ≤ (13 : ℤ) ∨ (14 : ℤ) ≤ x by omega) with hb5 | hb5
                                    · rcases (show R ≤ (-13 : ℤ) ∨ (-12 : ℤ) ≤ R by omega) with hb6 | hb6
                                      · linarith only [hDeq, hSeq, hVeq, hb5, hb6, hc, hchg, hdeq, hdl, hep, hg1, hloss, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                                      · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (16)) + 2 := by linarith only [hDeq, hVeq, hb2, hb4, hb6, hc, hchg, hdeq, hdl, hep, hloss, hsc2, hsf, hst, hwr, hzd0, hzz]
                                        clear * - h_rd; omega
                                    · rcases (show Vv ≤ (-3 : ℤ) ∨ (-2 : ℤ) ≤ Vv by omega) with hb6 | hb6
                                      · linarith only [hDeq, hSeq, hVeq, hb3, hb6, hc, hchg, hdeq, hdl, hep, hloss, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
                                      · linarith only [hDeq, hSeq, hVeq, hb4, hb5, hb6, hchg, hdeq, hg1, hl, hloss, hpeq, hr, hratio, hsf, hst, hzd, hzz]
                                · rcases (show fw ≤ (-50 : ℤ) ∨ (-49 : ℤ) ≤ fw by omega) with hb4 | hb4
                                  · rcases (show sc ≤ (-3 : ℤ) ∨ (-2 : ℤ) ≤ sc by omega) with hb5 | hb5
                                    · have h_rd : (24 : ℤ) * (4 * (loss - k)) ≤ (24 : ℤ) * (7 * x + chg + (16)) + 23 := by linarith only [hDeq, hSeq, hVeq, hb3, hb5, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hr, hratio, hres, hsc2, hsf, hwr, hzd, hzz]
                                      clear * - h_rd; omega
                                    · linarith only [hDeq, hSeq, hVeq, ha, hb2, hb5, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                                  · linarith only [hDeq, hSeq, hVeq, ha, hb2, hb3, hb4, hc, hchg, hdeq, hep, hff, hloss, hp, hpb1, hpeq, hpt, hratio, hsf, hwr, hyy, hzd0, hzz]
                              · linarith only [hDeq, hSeq, hVeq, ha, hb1, hb2, hchg, hdeq, hep, hg1, hl, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                        · rcases (show x ≤ (10 : ℤ) ∨ (11 : ℤ) ≤ x by omega) with hb0 | hb0
                          · linarith only [hDeq, hH, hSeq, hVeq, ha, hb0, hdeq, hg1, hl, hloss, hp, hpeq, hr, hratio, hres, hsc2, hsf, hwr, hzd0, hzz]
                          · rcases (show ep ≤ (21 : ℤ) ∨ (22 : ℤ) ≤ ep by omega) with hb1 | hb1
                            · linarith only [hDeq, hb0, hb1, hc, hchg, hdl, hep, hsc2, hsf, hwr, hzd0, hzz]
                            · rcases (show Vv ≤ (-2 : ℤ) ∨ (-1 : ℤ) ≤ Vv by omega) with hb2 | hb2
                              · rcases (show az ≤ (15 : ℤ) ∨ (16 : ℤ) ≤ az by omega) with hb3 | hb3
                                · rcases (show a ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ a by omega) with hb4 | hb4
                                  · rcases (show wp ≤ (16 : ℤ) ∨ (17 : ℤ) ≤ wp by omega) with hb5 | hb5
                                    · rcases (show sc ≤ (-3 : ℤ) ∨ (-2 : ℤ) ≤ sc by omega) with hb6 | hb6
                                      · linarith only [hb4, hb6, hres, hzz]
                                      · linarith only [hDeq, hSeq, hVeq, hb2, hb3, hb6, hchg, hdeq, hloss, hpeq, hratio, hsf, hzd, hzz]
                                    · linarith only [hDeq, hSeq, hVeq, ha, hb3, hb5, hc, hchg, hdeq, hep, hff, hloss, hp, hpb1, hpeq, hpt, hratio, hres, hsf, hwr, hyy, hzd0, hzz]
                                  · rcases (show x ≤ (13 : ℤ) ∨ (14 : ℤ) ≤ x by omega) with hb5 | hb5
                                    · rcases (show R ≤ (-13 : ℤ) ∨ (-12 : ℤ) ≤ R by omega) with hb6 | hb6
                                      · linarith only [hDeq, hSeq, hVeq, hb5, hb6, hc, hchg, hdeq, hdl, hep, hg1, hloss, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                                      · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (16)) + 2 := by linarith only [hDeq, hSeq, hVeq, hb2, hb6, hc, hchg, hdeq, hdl, hep, hloss, hpeq, hres, hsc2, hsf, hst, hwr, hzd0, hzz]
                                        clear * - h_rd; omega
                                    · rcases (show Vv ≤ (-3 : ℤ) ∨ (-2 : ℤ) ≤ Vv by omega) with hb6 | hb6
                                      · linarith only [hDeq, hSeq, hVeq, hb3, hb6, hc, hchg, hdeq, hdl, hep, hloss, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
                                      · linarith only [hDeq, hSeq, hVeq, hb4, hb5, hb6, hchg, hdeq, hg1, hl, hloss, hpeq, hr, hratio, hsf, hst, hzd, hzz]
                                · rcases (show fw ≤ (-50 : ℤ) ∨ (-49 : ℤ) ≤ fw by omega) with hb4 | hb4
                                  · rcases (show sc ≤ (-3 : ℤ) ∨ (-2 : ℤ) ≤ sc by omega) with hb5 | hb5
                                    · have h_rd : (24 : ℤ) * (4 * (loss - k)) ≤ (24 : ℤ) * (7 * x + chg + (16)) + 23 := by linarith only [hDeq, hSeq, hVeq, hb3, hb5, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hr, hratio, hres, hsc2, hsf, hwr, hzd, hzz]
                                      clear * - h_rd; omega
                                    · linarith only [hDeq, hSeq, hVeq, ha, hb2, hb5, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                                  · linarith only [hDeq, hSeq, hVeq, ha, hb2, hb3, hb4, hc, hchg, hdeq, hep, hff, hloss, hp, hpb1, hpeq, hpt, hratio, hsf, hwr, hyy, hzd0, hzz]
                              · linarith only [hDeq, hSeq, hVeq, ha, hb1, hb2, hchg, hdeq, hep, hg1, hl, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                  · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hc, hcf, hchg, hg1, hl, hloss, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hc, hcf, hchg, hg1, hloss, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hep, hg1, hh, hl, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · rcases hrg with hr | hr
                · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                  · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hff, hg1, hg_eq, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzd0, hzz]
                  · rcases hpt_sp with hpt | hpt
                    · linarith only [hDeq, hH, hSeq, ha, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hpt, hres, hsc2, hsf, hwr, hzd, hzz]
                    · rcases hst_sp with hst | hst
                      · linarith only [hDeq, hH, hSeq, ha, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hres, hsc2, hsf, hst, hwr, hzd, hzz]
                      · rcases hrt_sp with hrt | hrt
                        · rcases (show ep ≤ (20 : ℤ) ∨ (21 : ℤ) ≤ ep by omega) with hb0 | hb0
                          · linarith only [hDeq, hH, hSeq, ha, hb0, hc, hchg, hep, hg1, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
                          · rcases (show H ≤ (32 : ℤ) ∨ (33 : ℤ) ≤ H by omega) with hb1 | hb1
                            · linarith only [hDeq, hSeq, hVeq, hb0, hb1, hc, hchg, hdeq, hdl, hep, hloss, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                            · rcases (show m ≤ (42 : ℤ) ∨ (43 : ℤ) ≤ m by omega) with hb2 | hb2
                              · linarith only [hDeq, hSeq, ha, hb1, hb2, hc, hchg, hg1, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
                              · rcases (show ep ≤ (21 : ℤ) ∨ (22 : ℤ) ≤ ep by omega) with hb3 | hb3
                                · linarith only [hb2, hb3, hep]
                                · rcases (show h ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ h by omega) with hb4 | hb4
                                  · rcases (show o ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ o by omega) with hb5 | hb5
                                    · rcases (show sc ≤ (-3 : ℤ) ∨ (-2 : ℤ) ≤ sc by omega) with hb6 | hb6
                                      · linarith only [hb5, hb6, hff, hh, hres, hyy, hzz]
                                      · linarith only [hDeq, hSeq, hVeq, ha, hb3, hb6, hchg, hdeq, hep, hg1, hl, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                                    · rcases (show e2 ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ e2 by omega) with hb6 | hb6
                                      · linarith only [hb5, hb6, hsf, hzz]
                                      · linarith only [hDeq, hSeq, hVeq, hb3, hb4, hb6, hc, hchg, hdeq, hdl, hep, hff, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hyy, hzd, hzz]
                                  · rcases (show e2 ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ e2 by omega) with hb5 | hb5
                                    · linarith only [ha, hb4, hb5, hff, hsf, hyy, hzz]
                                    · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (16)) + 2 := by linarith only [hDeq, hSeq, hVeq, hb5, hchg, hdeq, hep, hff, hg1, hl, hloss, hp, hpb1, hpeq, hr, hratio, hres, hsc2, hsf, hwr, hyy, hzd, hzz]
                                      clear * - h_rd; omega
                        · rcases (show ep ≤ (20 : ℤ) ∨ (21 : ℤ) ≤ ep by omega) with hb0 | hb0
                          · linarith only [hDeq, hH, hSeq, ha, hb0, hc, hchg, hep, hg1, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
                          · rcases (show H ≤ (32 : ℤ) ∨ (33 : ℤ) ≤ H by omega) with hb1 | hb1
                            · linarith only [hDeq, hSeq, hVeq, hb0, hb1, hc, hchg, hdeq, hdl, hep, hloss, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                            · rcases (show m ≤ (42 : ℤ) ∨ (43 : ℤ) ≤ m by omega) with hb2 | hb2
                              · linarith only [hDeq, hSeq, ha, hb1, hb2, hc, hchg, hg1, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
                              · rcases (show ep ≤ (21 : ℤ) ∨ (22 : ℤ) ≤ ep by omega) with hb3 | hb3
                                · linarith only [hb2, hb3, hep]
                                · rcases (show h ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ h by omega) with hb4 | hb4
                                  · rcases (show o ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ o by omega) with hb5 | hb5
                                    · rcases (show sc ≤ (-3 : ℤ) ∨ (-2 : ℤ) ≤ sc by omega) with hb6 | hb6
                                      · linarith only [hb5, hb6, hff, hh, hres, hyy, hzz]
                                      · linarith only [hDeq, hSeq, hVeq, ha, hb3, hb6, hchg, hdeq, hep, hg1, hl, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                                    · rcases (show e2 ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ e2 by omega) with hb6 | hb6
                                      · linarith only [hb5, hb6, hsf, hzz]
                                      · linarith only [hDeq, hSeq, hVeq, hb3, hb4, hb6, hc, hchg, hdeq, hdl, hep, hff, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hyy, hzd, hzz]
                                  · rcases (show e2 ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ e2 by omega) with hb5 | hb5
                                    · linarith only [ha, hb4, hb5, hff, hsf, hyy, hzz]
                                    · have h_rd : (3 : ℤ) * (4 * (loss - k)) ≤ (3 : ℤ) * (7 * x + chg + (16)) + 2 := by linarith only [hDeq, hSeq, hVeq, hb5, hchg, hdeq, hep, hff, hg1, hl, hloss, hp, hpb1, hpeq, hr, hratio, hres, hsc2, hsf, hwr, hyy, hzd, hzz]
                                      clear * - h_rd; omega
                · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hep, hg1, hh, hl, hloss, hmcap, hmp, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hep, hg1, hh, hl, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · rcases hrg with hr | hr
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hep, hg1, hh, hloss, hm, hmp, ho, hp, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hep, hg1, hh, hl, hloss, hm, hmcap, hmp, hp, hpb2, hpeq, hres, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hep, hg1, hh, hloss, hm, hmp, ho, hp, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · have h_rd : (2 : ℤ) * (4 * (loss - k)) ≤ (2 : ℤ) * (7 * x + chg + (16)) + 1 := by linarith only [hDeq, hSeq, hcf, hchg, hep, hg1, hh, hl, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
                clear * - h_rd; omega
              · rcases hrg with hr | hr
                · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                  · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hff, hg1, hg_eq, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzd0, hzz]
                  · rcases hpt_sp with hpt | hpt
                    · linarith only [hDeq, hH, hSeq, ha, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hpt, hres, hsc2, hsf, hwr, hzd, hzz]
                    · rcases hst_sp with hst | hst
                      · linarith only [hDeq, hH, hSeq, ha, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hres, hsc2, hsf, hst, hwr, hzd, hzz]
                      · rcases hrt_sp with hrt | hrt
                        · rcases (show pb ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ pb by omega) with hb0 | hb0
                          · linarith only [hb0, hpb1, hpb2]
                          · rcases (show ep ≤ (20 : ℤ) ∨ (21 : ℤ) ≤ ep by omega) with hb1 | hb1
                            · linarith only [hDeq, hH, hSeq, ha, hb1, hc, hchg, hep, hg1, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
                            · rcases (show wp ≤ (11 : ℤ) ∨ (12 : ℤ) ≤ wp by omega) with hb2 | hb2
                              · linarith only [hDeq, hH, hSeq, hVeq, hb0, hb2, hchg, hdeq, hdl, hep, hff, hg1, hl, hloss, hp, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hyy, hzd, hzz]
                              · rcases (show H ≤ (33 : ℤ) ∨ (34 : ℤ) ≤ H by omega) with hb3 | hb3
                                · linarith only [hDeq, hSeq, ha, hb2, hb3, hc, hchg, hff, hg1, hh, hloss, hpeq, hpt, hres, hsf, hyy, hzd0, hzz]
                                · rcases (show fw ≤ (-33 : ℤ) ∨ (-32 : ℤ) ≤ fw by omega) with hb4 | hb4
                                  · rcases (show sc ≤ (-3 : ℤ) ∨ (-2 : ℤ) ≤ sc by omega) with hb5 | hb5
                                    · rcases (show e2 ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ e2 by omega) with hb6 | hb6
                                      · linarith only [hb5, hb6, hff, hh, hres, hsf, hyy, hzz]
                                      · linarith only [hDeq, hSeq, hVeq, hb0, hb6, hchg, hdeq, hep, hff, hg1, hl, hloss, hp, hpb2, hpeq, hr, hratio, hres, hsc2, hsf, hwr, hyy, hzd, hzz]
                                    · linarith only [hDeq, hSeq, hVeq, ha, hb0, hb4, hb5, hchg, hdeq, hep, hff, hg1, hl, hloss, hp, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hyy, hzd, hzz]
                                  · linarith only [hDeq, hSeq, ha, hb3, hb4, hchg, hff, hg1, hh, hl, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyy, hzd, hzz]
                        · rcases (show pb ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ pb by omega) with hb0 | hb0
                          · linarith only [hb0, hpb1, hpb2]
                          · rcases (show x ≤ (10 : ℤ) ∨ (11 : ℤ) ≤ x by omega) with hb1 | hb1
                            · linarith only [hDeq, hH, hSeq, hVeq, ha, hb1, hdeq, hg1, hl, hloss, hp, hpeq, hr, hratio, hres, hsc2, hsf, hwr, hzd0, hzz]
                            · rcases (show az ≤ (10 : ℤ) ∨ (11 : ℤ) ≤ az by omega) with hb2 | hb2
                              · linarith only [hDeq, hSeq, hVeq, hb1, hb2, hc, hchg, hdeq, hdl, hep, hloss, hpeq, hratio, hsc2, hsf, hwr, hzd0, hzz]
                              · rcases (show x ≤ (11 : ℤ) ∨ (12 : ℤ) ≤ x by omega) with hb3 | hb3
                                · linarith only [hDeq, hSeq, hVeq, ha, hb2, hb3, hdeq, hg1, hl, hloss, hp, hpeq, hr, hratio, hres, hsc2, hsf, hwr, hzd0, hzz]
                                · rcases (show kr ≤ (22 : ℤ) ∨ (23 : ℤ) ≤ kr by omega) with hb4 | hb4
                                  · linarith only [hDeq, hb3, hb4, hc, hchg, hdeq, hdl, hep, hsc2, hsf, hwr, hzd0, hzz]
                                  · rcases (show o ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ o by omega) with hb5 | hb5
                                    · rcases (show sc ≤ (-3 : ℤ) ∨ (-2 : ℤ) ≤ sc by omega) with hb6 | hb6
                                      · linarith only [hb5, hb6, hff, hh, hres, hyy, hzz]
                                      · linarith only [hDeq, hSeq, hVeq, ha, hb4, hb6, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                                    · rcases (show e2 ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ e2 by omega) with hb6 | hb6
                                      · linarith only [hb5, hb6, hsf, hzz]
                                      · linarith only [hDeq, hSeq, hVeq, hb0, hb6, hchg, hdeq, hep, hff, hg1, hl, hloss, hp, hpb2, hpeq, hr, hratio, hres, hsc2, hsf, hwr, hyy, hzd, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hep, hg1, hh, hl, hloss, hmcap, hmp, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, hSeq, hcf, hchgLo, hep, hg1, hh, hl, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · rcases hrg with hr | hr
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hSeq, hchg, hdl, hep, hff, hg1, hg_eq, hh, hloss, hmcap, hp, hpeq, hres, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hff, hg1, hg_ge, hh, hloss, hp, hpeq, hwp, hwr, hyy]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · have h_rd : (2 : ℤ) * (4 * (loss - k)) ≤ (2 : ℤ) * (7 * x + chg + (16)) + 1 := by linarith only [hDeq, hSeq, hcf, hchg, hep, hg1, hh, hl, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
                clear * - h_rd; omega
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases horigY with ⟨hg_eq, hyy⟩ | ⟨hg_ge, hyy⟩
                · linarith only [hDeq, hSeq, hchg, hdl, hep, hff, hg1, hg_eq, hh, hloss, hmcap, hp, hpeq, hres, hsf, hwp, hwr, hyy, hzz]
                · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hff, hg1, hg_ge, hh, hloss, hp, hpeq, hwp, hwr, hyy]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]

private theorem loss471_zero_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : 0 ≤ a) (hh : -1 ≤ h) (ho : -1 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m ≤ 2 * th)
    (hyy : yy = 0 ∨ yy = 1) (hff : a + h = 2 * o + yy) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g)
    (hep : 2 * ep - m = 0 ∨ 2 * ep - m = 1) (hdl : 2 * ep - 2 ≤ k)
    (hsc : (2 * m ≤ th ∧ loss ≤ 2) ∨ (th ≤ 2 * m ∧ loss ≤ 2 * m - th + 2))
    (hpe : (ep ≤ th - m ∧ ep - 1 ≤ a + 2 * R) ∨ th - m - 1 - a = 2 * R)
    (hmp : g - 1 - R - pb ≤ P)
    (hpb : (th - ep - h - 1 ≤ 0 ∧ pb = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 0) ∨ (0 ≤ th - ep - h - 1 ∧ 2 * pb - (th - ep - h - 1) = 1))
    (hcf : P = e2 + 2 * wp)
    (hcu1 : wp ≤ g + zd ∨ g1 + yd ≤ g + zd)
    (hcl : g + zd ≤ wp ∨ g1 + yd ≤ wp)
    (hpeq : fw = wp + (R - g1)) (hdeq : k = 2 * kr)
    (hloss : loss = -(o + 2 * fw)) (hDeq : x = e2 + wp) (hVeq : Vv = kr - 2 * x)
    (hSeq : sc = k + R - g1) (hres : -11 ≤ a + zz + 4 * sc)
    (az H chg : ℤ) (hH : 32 ≤ H) (hchg : 0 ≤ chg) (hchgLo : g1 - H ≤ chg)
    (hratio : 4 * az = zd + 4 * x + 3 * Vv - sc - zz)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = H ∧ zd = 0 ∧ zz = 1) ∨ (2 * H ≤ g1 ∧ zd = 0 ∧ zz = 1))
    (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az)
    (horigY : (g = 0 ∧ yy = 0) ∨ (1 ≤ g ∧ yy = 1)) :
    4 * (loss - k) ≤ 7 * x + chg + (20) := by
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hm, hmcap, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hm, ho, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hm, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hl, hm, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, hp, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hm, hmcap, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hm, ho, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hm, hmcap, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hm, ho, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hm, hmcap, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · linarith only [hDeq, hP, hSeq, hcf, hchg, hg1, hloss, hm, hmp, ho, hp, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
        · linarith only [hDeq, hP, hSeq, hcf, hchg, hloss, hm, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hH, hP, hSeq, hcf, hchgLo, hg1, hloss, hm, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hc, hchg, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hc, hchgLo, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hc, hchg, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, hc, hchgLo, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hmcap, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hmcap, ho, hp, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hmcap, ho, hp, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hmcap, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hmcap, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hmcap, ho, hp, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hmcap, ho, hp, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hmcap, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hmcap, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hmcap, ho, hp, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hmcap, ho, hp, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hmcap, ho, hp, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hmcap, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hmcap, ho, hp, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · linarith only [hDeq, hP, hSeq, hcf, hchg, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
        · rcases hcu1 with hc | hc
          · rcases hcl with hl | hl
            · rcases hrg with hr | hr
              · have h_rd : (6 : ℤ) * (4 * (loss - k)) ≤ (6 : ℤ) * (7 * x + chg + (20)) + 5 := by linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hr, hratio, hres, hsc2, hsf, hwr, hzd, hzz]
                clear * - h_rd; omega
              · linarith only [hDeq, hH, hSeq, hVeq, ha, hcf, hchg, hdeq, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hH, hSeq, hc, hcf, hchg, hg1, hl, hloss, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hH, hSeq, ha, hc, hcf, hchg, hg1, hloss, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hep, hg1, hh, hl, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · rcases hrg with hr | hr
                · have h_rd : (6 : ℤ) * (4 * (loss - k)) ≤ (6 : ℤ) * (7 * x + chg + (20)) + 5 := by linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hr, hratio, hres, hsc2, hsf, hwr, hzd, hzz]
                  clear * - h_rd; omega
                · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hep, hg1, hh, hl, hloss, hmcap, hmp, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hep, hg1, hh, hl, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · rcases hrg with hr | hr
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hep, hg1, hh, hl, hloss, hm, hmcap, hmp, hp, hpb2, hpeq, hres, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · rcases hrg with hr | hr
                · have h_rd : (6 : ℤ) * (4 * (loss - k)) ≤ (6 : ℤ) * (7 * x + chg + (20)) + 5 := by linarith only [hDeq, hH, hSeq, hVeq, ha, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hr, hratio, hres, hsc2, hsf, hwr, hzd, hzz]
                  clear * - h_rd; omega
                · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hep, hg1, hh, hl, hloss, hmcap, hmp, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · rcases hrg with hr | hr
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]


private theorem hsc_of {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows kind n) :
    (2 * n.effectivePole ≤ n.wronskianOrder ∧ n.shiftedLoss ≤ 2 * kind.lowAllowance) ∨
      (n.wronskianOrder ≤ 2 * n.effectivePole ∧
        n.shiftedLoss ≤ 2 * n.effectivePole - n.wronskianOrder + 2 * kind.lowAllowance) := by
  have h := data.shift_cap
  rcases le_total (2 * n.effectivePole) n.wronskianOrder with hm | hm
  · left; exact ⟨hm, by rw [max_eq_left (by omega), zero_add] at h; exact h⟩
  · right; exact ⟨hm, by rw [max_eq_right (by omega)] at h; exact h⟩

private theorem hpe_of {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows kind n) :
    (n.halfPole ≤ n.wronskianOrder - n.effectivePole ∧
      n.halfPole - kind.lowAllowance ≤ n.leading + 2 * n.firstDirection) ∨
      n.wronskianOrder - n.effectivePole - kind.lowAllowance - n.leading = 2 * n.firstDirection := by
  by_cases h : n.halfPole > n.wronskianOrder - n.effectivePole
  · exact Or.inr (data.polar_exact h)
  · left
    have hle : n.halfPole ≤ n.wronskianOrder - n.effectivePole := by omega
    have hpl := data.polar_lower
    rw [min_eq_left hle] at hpl
    exact ⟨hle, hpl⟩

private theorem hpb_of {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (_data : TerminalPointRows kind n) :
    (n.wronskianOrder - n.halfPole - n.middle - kind.lowAllowance ≤ 0 ∧
        n.middlePayment kind.lowAllowance = 0) ∨
      (0 ≤ n.wronskianOrder - n.halfPole - n.middle - kind.lowAllowance ∧
        2 * n.middlePayment kind.lowAllowance - (n.wronskianOrder - n.halfPole - n.middle - kind.lowAllowance) = 0) ∨
      (0 ≤ n.wronskianOrder - n.halfPole - n.middle - kind.lowAllowance ∧
        2 * n.middlePayment kind.lowAllowance - (n.wronskianOrder - n.halfPole - n.middle - kind.lowAllowance) = 1) := by
  unfold TerminalPointNumbers.middlePayment
  rcases le_total (n.wronskianOrder - n.halfPole - n.middle - kind.lowAllowance) 0 with h | h
  · left; exact ⟨h, by rw [max_eq_left h]; decide⟩
  · rw [max_eq_right h]
    have h2 : 2 * ((n.wronskianOrder - n.halfPole - n.middle - kind.lowAllowance + 1) / 2) -
        (n.wronskianOrder - n.halfPole - n.middle - kind.lowAllowance) = 0 ∨
      2 * ((n.wronskianOrder - n.halfPole - n.middle - kind.lowAllowance + 1) / 2) -
        (n.wronskianOrder - n.halfPole - n.middle - kind.lowAllowance) = 1 := by omega
    rcases h2 with h2 | h2
    · exact Or.inr (Or.inl ⟨h, h2⟩)
    · exact Or.inr (Or.inr ⟨h, h2⟩)

private theorem hep_of (n : TerminalPointNumbers) :
    2 * n.halfPole - n.effectivePole = 0 ∨ 2 * n.halfPole - n.effectivePole = 1 := by
  unfold TerminalPointNumbers.halfPole; omega

private theorem tri_of {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows kind n) :
    (n.determinantRoot ≤ n.leading + 2 * n.firstDirection ∨
      n.firstCompanion + n.firstCoefficient + n.firstNumerator ≤ n.leading + 2 * n.firstDirection) ∧
    (n.leading + 2 * n.firstDirection ≤ n.determinantRoot ∨
      n.firstCompanion + n.firstCoefficient + n.firstNumerator ≤ n.determinantRoot) ∧
    (n.determinantRoot ≤ n.firstCompanion + n.firstCoefficient + n.firstNumerator ∨
      n.leading + 2 * n.firstDirection ≤ n.firstCompanion + n.firstCoefficient + n.firstNumerator) := by
  have hpo := data.polar_eq
  have hsr : n.shiftedRoot = n.firstCompanion + n.firstCoefficient + n.firstNumerator := by
    have := data.w_eq; omega
  refine ⟨?_, ?_, ?_⟩
  · rcases min_le_iff.mp data.polar_triangle with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
  · rcases min_le_iff.mp data.root_triangle with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
  · rcases min_le_iff.mp data.shift_triangle with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]

/-- Tighter loss inequality `4*cost ≤ 7*D + charge + lossBonusTight` (with `-1` on `.exception`!). -/
theorem TerminalPointRows.loss_cost_tight {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows kind n) (az orderH charge : ℤ)
    (hH : 32 ≤ orderH)
    (ratioOrder : 4 * az = n.secondDenominator + 4 * n.terminalDenominator +
      3 * n.terminalVOrder - n.resultantDirection - n.finalSource)
    (chargeNonnegative : charge ≥ 0)
    (chargeLower : charge ≥ n.secondNumerator - orderH)
    (rootFirst : n.secondNumerator ≤ 0 ∨ n.secondNumerator ≥ orderH)
    (rootSecond : n.secondNumerator ≤ orderH ∨ n.secondNumerator ≥ 2 * orderH)
    (ratioGap : 16 * az ≤ 5 * orderH ∨ 16 * az ≥ 6 * orderH) :
    4 * n.signedCost ≤ 7 * n.terminalDenominator + charge + kind.lossBonusTight := by
  have hsc := hsc_of data
  have hpe := hpe_of data
  have hpb := hpb_of data
  have htri := tri_of data
  have horigY_node (hn : kind.isNode = 1) :
      (n.firstNumerator = 0 ∧ n.initialSource = 0) ∨ (1 ≤ n.firstNumerator ∧ n.initialSource = 1) := by
    have h0 := data.first_numerator_nonneg
    have ho := data.originY hn
    by_cases hp : 0 < n.firstNumerator
    · rw [ite_eq_left hp] at ho; exact Or.inr ⟨by omega, ho⟩
    · rw [ite_eq_right hp] at ho; exact Or.inl ⟨by omega, ho⟩
  have hg1_node (hn : kind.isNode = 1) :
      (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
      (n.secondNumerator = orderH ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
      (2 * orderH ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
    have h0 := data.second_numerator_nonneg
    have horig := data.originY1 hn
    have hcop := data.coprime_second
    rcases rootFirst with h1 | h1
    · have hg0 : n.secondNumerator = 0 := by omega
      rw [hg0] at horig; exact Or.inl ⟨hg0, by simpa using horig⟩
    · have hpos : 0 < n.secondNumerator := by omega
      have hzd : n.secondDenominator = 0 := hcop.resolve_left (by omega)
      have hzz : n.finalSource = 1 := by rw [ite_eq_left hpos] at horig; exact horig
      rcases rootSecond with h2 | h2
      · exact Or.inr (Or.inl ⟨by omega, hzd, hzz⟩)
      · exact Or.inr (Or.inr ⟨by omega, hzd, hzz⟩)
  cases kind with
  | exterior =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossBonusTight, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hg1_ext :
        (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = 0 ∧ n.finalSource = 1) ∨
        (n.secondNumerator = orderH ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) ∨
        (2 * orderH ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) := by
      have h0 := data.second_numerator_nonneg
      have hcop := data.coprime_second
      have hext := data.exteriorY1 rfl
      rcases rootFirst with h1 | h1
      · have hg0 : n.secondNumerator = 0 := by omega
        rcases data.second_source_simple with hz | hz
        · exact Or.inl ⟨hg0, hz⟩
        · exact Or.inr (Or.inl ⟨hg0, hz⟩)
      · have hpos : 0 < n.secondNumerator := by omega
        have hzd : n.secondDenominator = 0 := hcop.resolve_left (by omega)
        have hzz : n.finalSource = 0 := hext hpos
        rcases rootSecond with h2 | h2
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, hzd, hzz⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, hzd, hzz⟩))
    have hgoal := loss471_ext_int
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
      data.cross_formula (min_le_iff.mp data.cross_upper_first) (min_le_iff.mp data.cross_low)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      az orderH charge hH chargeNonnegative chargeLower ratioOrder hg1_ext ratioGap
    simpa [TerminalPointNumbers.signedCost] using hgoal
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossBonusTight, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := loss471_high_int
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
      data.cross_formula (min_le_iff.mp data.cross_upper_first) (min_le_iff.mp data.cross_low)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inl rfl); omega)
      az orderH charge hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
      (horigY_node rfl) htri.1 htri.2.1 htri.2.2
    simpa [TerminalPointNumbers.signedCost] using hgoal
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossBonusTight, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := loss471_exc_int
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
      data.cross_formula (min_le_iff.mp data.cross_upper_first) (min_le_iff.mp data.cross_low)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.high_resultant rfl (Or.inr (Or.inl rfl)); omega)
      az orderH charge hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
      (horigY_node rfl) htri.1 htri.2.1 htri.2.2
    simpa [TerminalPointNumbers.signedCost] using hgoal
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossBonusTight, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := loss471_three_int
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
      data.cross_formula (min_le_iff.mp data.cross_upper_first) (min_le_iff.mp data.cross_low)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.three_resultant rfl; omega)
      az orderH charge hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
      (horigY_node rfl)
    simpa [TerminalPointNumbers.signedCost] using hgoal
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossBonusTight, mul_one] at hsc hpe hpb ⊢
    have hgoal := loss471_one_int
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
      data.cross_formula (min_le_iff.mp data.cross_upper_first) (min_le_iff.mp data.cross_low)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.one_resultant rfl; omega)
      az orderH charge hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
      (horigY_node rfl) htri.1 htri.2.1 htri.2.2
    simpa [TerminalPointNumbers.signedCost] using hgoal
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.lossBonusTight, mul_one] at hsc hpe hpb ⊢
    have hgoal := loss471_zero_int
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
      data.cross_formula (min_le_iff.mp data.cross_upper_first) (min_le_iff.mp data.cross_low)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.zero_resultant rfl; omega)
      az orderH charge hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
      (horigY_node rfl)
    simpa [TerminalPointNumbers.signedCost] using hgoal

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
