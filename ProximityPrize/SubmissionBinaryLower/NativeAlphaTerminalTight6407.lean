import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

/-- Tighter small-power site bonuses for `12*cost ≤ 20*D + 3*chg + 5*S + 3*Y + bonus`. -/
def TerminalSiteKind.smallBonusTight : TerminalSiteKind → ℤ
  | .three => -80
  | .one => 64
  | .zero => 80
  | _ => 0

private theorem three_den_pos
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
    (hzz_sp : zz = 0 ∨ zz = 1) (hv : 0 ≤ Vv) :
    -2 * x + (loss - k) ≤ -5 := by
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hzz_sp with hzz | hzz
    · have h_rd : (6 : ℤ) * (-2 * x + (loss - k)) ≤ (6 : ℤ) * (-5) + 5 := by linarith only [hDeq, hSeq, ha, hloss, ho, hpeq, hres, hsc2, hsf, hwp, hzz]
      clear * - h_rd; omega
    · rcases hyy with hyy | hyy
      · linarith only [hDeq, hSeq, ha, hff, hh, hloss, hpeq, hres, hsc2, hsf, hwp, hyy, hzz]
      · have h_rd : (3 : ℤ) * (-2 * x + (loss - k)) ≤ (3 : ℤ) * (-5) + 2 := by linarith only [hDeq, hSeq, ha, hff, hh, hloss, hpeq, hres, hsc2, hsf, hwp, hyy, hzz]
        clear * - h_rd; omega
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hzz_sp with hzz | hzz
            · have h_rd : (6 : ℤ) * (-2 * x + (loss - k)) ≤ (6 : ℤ) * (-5) + 5 := by linarith only [hDeq, hSeq, ha, hl, hloss, hmcap, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              clear * - h_rd; omega
            · rcases hep with hep | hep
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hSeq, ha, hep, hff, hg, hh, hl, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyy, hzd, hzz]
                · have h_rd : (4 : ℤ) * (-2 * x + (loss - k)) ≤ (4 : ℤ) * (-5) + 3 := by linarith only [hDeq, hSeq, ha, hep, hff, hg, hh, hl, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyy, hzd, hzz]
                  clear * - h_rd; omega
              · linarith only [hDeq, hSeq, ha, hep, hl, hloss, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hzz_sp with hzz | hzz
            · have h_rd : (6 : ℤ) * (-2 * x + (loss - k)) ≤ (6 : ℤ) * (-5) + 5 := by linarith only [hDeq, hSeq, ha, hcf, hg, hl, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hwp, hyd, hzz]
              clear * - h_rd; omega
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hSeq, ha, hcf, hff, hg, hh, hl, hloss, hmp, hpb2, hpeq, hres, hsf, hwp, hyd, hyy, hzz]
              · linarith only [hDeq, hSeq, ha, hcf, hff, hg, hh, hl, hloss, hmp, hpb2, hpeq, hres, hsf, hwp, hyd, hyy, hzz]
        · rcases hcl with hl | hl
          · rcases hzz_sp with hzz | hzz
            · have h_rd : (6 : ℤ) * (-2 * x + (loss - k)) ≤ (6 : ℤ) * (-5) + 5 := by linarith only [hDeq, hSeq, ha, hc, hcf, hg, hl, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hyd, hzd, hzz]
              clear * - h_rd; omega
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hSeq, ha, hc, hcf, hff, hg, hh, hl, hloss, hmp, hpb2, hpeq, hres, hsf, hyd, hyy, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hcf, hff, hg, hh, hl, hloss, hmp, hpb2, hpeq, hres, hsf, hyd, hyy, hzd, hzz]
          · rcases hzz_sp with hzz | hzz
            · have h_rd : (6 : ℤ) * (-2 * x + (loss - k)) ≤ (6 : ℤ) * (-5) + 5 := by linarith only [hDeq, hSeq, ha, hcf, hg, hl, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hwp, hyd, hzz]
              clear * - h_rd; omega
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hSeq, ha, hcf, hff, hg, hh, hl, hloss, hmp, hpb2, hpeq, hres, hsf, hwp, hyd, hyy, hzz]
              · linarith only [hDeq, hSeq, ha, hcf, hff, hg, hh, hl, hloss, hmp, hpb2, hpeq, hres, hsf, hwp, hyd, hyy, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hzz_sp with hzz | hzz
            · have h_rd : (6 : ℤ) * (-2 * x + (loss - k)) ≤ (6 : ℤ) * (-5) + 5 := by linarith only [hDeq, hSeq, ha, hl, hloss, hmcap, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              clear * - h_rd; omega
            · rcases hep with hep | hep
              · linarith only [hDeq, hSeq, ha, hep, hh, hl, hloss, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hep, hh, hl, hloss, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hzz_sp with hzz | hzz
              · linarith only [hDeq, hSeq, ha, hcf, hep, hh, hl, hloss, hmp, ho, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwp, hwr, hyd, hzz]
              · linarith only [hDeq, hP, hSeq, ha, hcf, hep, hh, hl, hloss, hmp, ho, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
            · rcases hzz_sp with hzz | hzz
              · linarith only [hDeq, hSeq, ha, hcf, hdl, hep, hh, hl, hloss, hmp, ho, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
              · linarith only [hDeq, hSeq, ha, hcf, hdl, hep, hh, hl, hloss, hmp, ho, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hzz_sp with hzz | hzz
            · have h_rd : (6 : ℤ) * (-2 * x + (loss - k)) ≤ (6 : ℤ) * (-5) + 5 := by linarith only [hDeq, hSeq, ha, hl, hloss, hmcap, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              clear * - h_rd; omega
            · rcases hep with hep | hep
              · linarith only [hDeq, hSeq, ha, hep, hh, hl, hloss, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hep, hh, hl, hloss, ho, hpb1, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hzz_sp with hzz | hzz
              · linarith only [hDeq, hSeq, ha, hcf, hep, hh, hl, hloss, hmp, ho, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwp, hwr, hyd, hzz]
              · linarith only [hDeq, hP, hSeq, ha, hcf, hep, hh, hl, hloss, hmp, ho, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
            · rcases hzz_sp with hzz | hzz
              · linarith only [hDeq, hSeq, ha, hcf, hdl, hep, hh, hl, hloss, hmp, ho, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
              · linarith only [hDeq, hSeq, ha, hcf, hdl, hep, hh, hl, hloss, hmp, ho, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hzz_sp with hzz | hzz
            · have h_rd : (6 : ℤ) * (-2 * x + (loss - k)) ≤ (6 : ℤ) * (-5) + 5 := by linarith only [hDeq, hSeq, ha, hl, hloss, hmcap, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              clear * - h_rd; omega
            · rcases hep with hep | hep
              · linarith only [hDeq, hSeq, ha, hep, hh, hl, hloss, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hep, hh, hl, hloss, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hzz_sp with hzz | hzz
              · linarith only [hDeq, hSeq, ha, hcf, hep, hh, hl, hloss, hmp, ho, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwp, hwr, hyd, hzz]
              · have h_rd : (2 : ℤ) * (-2 * x + (loss - k)) ≤ (2 : ℤ) * (-5) + 1 := by linarith only [hDeq, hP, hSeq, ha, hcf, hep, hh, hl, hloss, hmp, ho, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
                clear * - h_rd; omega
            · rcases hzz_sp with hzz | hzz
              · linarith only [hDeq, hSeq, ha, hcf, hep, hh, hl, hloss, hmp, ho, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwp, hwr, hyd, hzz]
              · have h_rd : (2 : ℤ) * (-2 * x + (loss - k)) ≤ (2 : ℤ) * (-5) + 1 := by linarith only [hDeq, hP, hSeq, ha, hcf, hep, hh, hl, hloss, hmp, ho, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
                clear * - h_rd; omega
        · rcases hcl with hl | hl
          · rcases hzz_sp with hzz | hzz
            · have h_rd : (6 : ℤ) * (-2 * x + (loss - k)) ≤ (6 : ℤ) * (-5) + 5 := by linarith only [hDeq, hSeq, ha, hl, hloss, hmcap, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              clear * - h_rd; omega
            · rcases hep with hep | hep
              · linarith only [hDeq, hSeq, ha, hep, hh, hl, hloss, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hep, hh, hl, hloss, ho, hpb1, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hzz_sp with hzz | hzz
              · linarith only [hDeq, hSeq, ha, hcf, hep, hh, hl, hloss, hmp, ho, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwp, hwr, hyd, hzz]
              · have h_rd : (2 : ℤ) * (-2 * x + (loss - k)) ≤ (2 : ℤ) * (-5) + 1 := by linarith only [hDeq, hP, hSeq, ha, hcf, hep, hh, hl, hloss, hmp, ho, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
                clear * - h_rd; omega
            · rcases hzz_sp with hzz | hzz
              · linarith only [hDeq, hSeq, ha, hcf, hep, hh, hl, hloss, hmp, ho, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwp, hwr, hyd, hzz]
              · have h_rd : (2 : ℤ) * (-2 * x + (loss - k)) ≤ (2 : ℤ) * (-5) + 1 := by linarith only [hDeq, hP, hSeq, ha, hcf, hep, hh, hl, hloss, hmp, ho, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
                clear * - h_rd; omega
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hzz_sp with hzz | hzz
        · linarith only [hDeq, hSeq, ha, hcf, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · have h_rd : (3 : ℤ) * (-2 * x + (loss - k)) ≤ (3 : ℤ) * (-5) + 2 := by linarith only [hDeq, hSeq, ha, hcf, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          clear * - h_rd; omega
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hzz_sp with hzz | hzz
            · have h_rd : (6 : ℤ) * (-2 * x + (loss - k)) ≤ (6 : ℤ) * (-5) + 5 := by linarith only [hDeq, hSeq, ha, hl, hloss, hmcap, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              clear * - h_rd; omega
            · rcases hep with hep | hep
              · linarith only [hDeq, hSeq, ha, hep, hh, hl, hloss, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hep, hh, hl, hloss, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hzz_sp with hzz | hzz
              · linarith only [hDeq, hSeq, hcf, hep, hh, hl, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
              · linarith only [hDeq, hSeq, hcf, hep, hh, hl, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
            · rcases hzz_sp with hzz | hzz
              · linarith only [hDeq, hSeq, hcf, hep, hh, hl, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
              · linarith only [hDeq, hSeq, hcf, hep, hh, hl, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hzz_sp with hzz | hzz
            · have h_rd : (6 : ℤ) * (-2 * x + (loss - k)) ≤ (6 : ℤ) * (-5) + 5 := by linarith only [hDeq, hSeq, ha, hl, hloss, hmcap, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              clear * - h_rd; omega
            · rcases hep with hep | hep
              · linarith only [hDeq, hSeq, ha, hc, hep, hh, hl, hloss, ho, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hyd, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hep, hh, hl, hloss, ho, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hzz_sp with hzz | hzz
              · linarith only [hDeq, hSeq, hcf, hep, hh, hl, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
              · linarith only [hDeq, hSeq, hcf, hep, hh, hl, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
            · rcases hzz_sp with hzz | hzz
              · linarith only [hDeq, hSeq, hcf, hep, hh, hl, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
              · linarith only [hDeq, hSeq, hcf, hep, hh, hl, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hzz_sp with hzz | hzz
            · have h_rd : (6 : ℤ) * (-2 * x + (loss - k)) ≤ (6 : ℤ) * (-5) + 5 := by linarith only [hDeq, hSeq, ha, hl, hloss, hmcap, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              clear * - h_rd; omega
            · rcases hep with hep | hep
              · linarith only [hDeq, hSeq, ha, hep, hh, hl, hloss, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hep, hh, hl, hloss, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hzz_sp with hzz | hzz
              · linarith only [hDeq, hSeq, hcf, hep, hh, hl, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
              · have h_rd : (2 : ℤ) * (-2 * x + (loss - k)) ≤ (2 : ℤ) * (-5) + 1 := by linarith only [hDeq, hSeq, hcf, hep, hh, hl, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
                clear * - h_rd; omega
            · rcases hzz_sp with hzz | hzz
              · linarith only [hDeq, hSeq, hcf, hep, hh, hl, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
              · linarith only [hDeq, hSeq, hcf, hep, hh, hl, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hzz_sp with hzz | hzz
            · have h_rd : (6 : ℤ) * (-2 * x + (loss - k)) ≤ (6 : ℤ) * (-5) + 5 := by linarith only [hDeq, hSeq, ha, hl, hloss, hmcap, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              clear * - h_rd; omega
            · rcases hep with hep | hep
              · linarith only [hDeq, hSeq, ha, hc, hep, hh, hl, hloss, ho, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hyd, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hep, hh, hl, hloss, ho, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hzz_sp with hzz | hzz
              · linarith only [hDeq, hSeq, hcf, hep, hh, hl, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
              · have h_rd : (2 : ℤ) * (-2 * x + (loss - k)) ≤ (2 : ℤ) * (-5) + 1 := by linarith only [hDeq, hSeq, hcf, hep, hh, hl, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
                clear * - h_rd; omega
            · rcases hzz_sp with hzz | hzz
              · linarith only [hDeq, hSeq, hcf, hep, hh, hl, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]
              · linarith only [hDeq, hSeq, hcf, hep, hh, hl, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hyd, hzz]

private theorem three_den_neg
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
    (hzz_sp : zz = 0 ∨ zz = 1) (hv : Vv ≤ 0) :
    2 * (-Vv) - 2 * x + (loss - k) ≤ -5 := by
  rcases hzz_sp with hzz | hzz
  · linarith only [hDeq, hSeq, hVeq, ha, hdeq, hloss, hpeq, hres, hsf, hzz]
  · linarith only [hDeq, hSeq, hVeq, ha, hdeq, hloss, hpeq, hres, hsf, hzz]

private theorem exception_loss_four_int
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
    (hrg : 16 * az ≤ 5 * H ∨ 6 * H ≤ 16 * az) :
    28 * (loss - k) ≤ 48 * x + 7 * chg + 4 := by
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, hl, hm, ho, hsc2, hsf, hzd, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, ha, hc, hcf, hchg, hdl, hff, hloss, hpb1, hpeq, hres, hsc2, hsf, hwr, hyy, hzd0, hzz]
                · rcases hrg with hr | hr
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, ha, hc, hcf, hep, hff, hpb1, hsc1, hsf, hwr, hyy, hzd0, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
                  · linarith only [hDeq, hH, hP, hSeq, hVeq, ha, hc, hcf, hchg, hdeq, hep, hff, hloss, hpb1, hpeq, hr, hratio, hsc1, hsc2, hsf, hwr, hyy, hzd0, hzz]
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hm, ho, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hm, hp, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hm, ho, hsc2, hsf, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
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
              · linarith only [hDeq, hchg, hdl, hep, hg, hl, hm, ho, hsc2, hsf, hzd, hzz]
              · rcases hrg with hr | hr
                · rcases hyy with hyy | hyy
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, ha, hcf, hff, hh, hsf, hyy, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
                · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hloss, ho, hpeq, hr, hratio, hsc2, hsf, hzd0, hzz]
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hm, ho, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hm, ho, hsc2, hsf, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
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
              · linarith only [hDeq, hchg, hdl, hep, hg, hl, hm, ho, hsc2, hsf, hzd, hzz]
              · rcases hrg with hr | hr
                · rcases hyy with hyy | hyy
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, ha, hcf, hff, hh, hsf, hyy, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hchg, hcut, hdl, hep, hm, hsc2]
                · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hloss, ho, hpeq, hr, hratio, hsc2, hsf, hzd0, hzz]
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hm, ho, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hcf, hchg, hdl, hep, hm, ho, hsc2, hsf, hzz]
              · linarith only [hDeq, hH, hP, hcf, hchgLo, hdl, hep, hg1, hm, ho, hsc2, hsf, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hh, hl, hm, hpb1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hchg, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hm, ho, hsc2, hsf, hyd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hloss, hm, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hloss, hm, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hH, hSeq, ha, hcf, hchgLo, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, ha, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hH, hSeq, ha, hchgLo, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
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
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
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
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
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
              · linarith only [hDeq, hchg, hdl, hep, hm, ho, hsc2, hsf, hwp, hzz]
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
              · linarith only [hDeq, hchg, hdl, hep, hg, hl, ho, hp, hsc2, hsf, hwr, hzd, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, ha, hc, hcf, hchg, hdl, hep, hff, hp, hpb1, hsc2, hsf, hwr, hyy, hzd0, hzz]
                · linarith only [hDeq, hP, ha, hc, hcf, hchg, hdl, hep, hff, hp, hpb1, hsc2, hsf, hwr, hyy, hzd0, hzz]
              · linarith only [hDeq, hH, hP, hc, hcf, hchgLo, hdl, hep, hg1, ho, hp, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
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
              · linarith only [hDeq, hchg, hdl, hep, hg, hl, ho, hp, hsc2, hsf, hwr, hzd, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, ha, hc, hcf, hchg, hdl, hep, hff, hh, hp, hsc2, hsf, hwr, hyy, hzd0, hzz]
                · rcases hrg with hr | hr
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hc, hchg, hcut, hdl, hep, hp, hsc2, hsf, hwr, hzd0, hzz]
                  · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hep, hl, hloss, ho, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, hP, hc, hcf, hchgLo, hdl, hep, hg1, ho, hp, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hwr]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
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
              · linarith only [hDeq, hchg, hdl, hep, hg, hl, ho, hp, hsc2, hsf, hwr, hzd, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, ha, hc, hcf, hchg, hdl, hep, hff, hh, hp, hsc2, hsf, hwr, hyy, hzd0, hzz]
                · rcases hrg with hr | hr
                  · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                    have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                    linarith only [hDeq, hc, hchg, hcut, hdl, hep, hp, hsc2, hsf, hwr, hzd0, hzz]
                  · linarith only [hDeq, hH, hP, hSeq, hVeq, hcf, hchg, hdeq, hep, hl, hloss, ho, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, hP, hc, hcf, hchgLo, hdl, hep, hg1, ho, hp, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hchgLo, hdl, hep, hg1, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, ho, hp, hsc1, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hl, hp, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hchg, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hchgLo, hdl, hep, hg1, hl, ho, hp, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hchg, hdl, hep, hg, ho, hp, hsc2, hsf, hwp, hwr, hzz]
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
                · linarith only [hDeq, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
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
                · linarith only [hDeq, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hcf, hchg, hdeq, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hcf, hchgLo, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hwr]
              · rcases hrg with hr | hr
                · linarith only [hDeq, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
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
              · linarith only [hDeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · rcases hrg with hr | hr
                · linarith only [hDeq, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, ha, hc, hcf, hchg, hdeq, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hcf, hchgLo, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · rcases hrg with hr | hr
                · linarith only [hDeq, hSeq, hVeq, ha, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hr, hratio, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hH, hSeq, hVeq, hcf, hchg, hdeq, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hr, hratio, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hH, ha, hc, hcf, hchgLo, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hH, hc, hcf, hchgLo, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]

private theorem small_tight_ext_int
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
    (chg : ℤ) (hchg : 0 ≤ chg) (hchg16 : g1 - 16 ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 0 ∧ zz = 1) ∨ (g1 = 8 ∧ zd = 0 ∧ zz = 0) ∨ (g1 = 16 ∧ zd = 0 ∧ zz = 0) ∨ (g1 = 24 ∧ g1 - 8 ≤ chg ∧ zd = 0 ∧ zz = 0) ∨ (32 ≤ g1 ∧ zd = 0 ∧ zz = 0)) :
    12 * (loss - k) ≤ 20 * x + 3 * chg + 5 * sc + 3 * zz + (0) := by
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hl, hloss, hm, ho, hpeq, hsc2, hsf, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hl, hloss, hm, ho, hpeq, hsc2, hsf, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hl, hloss, hm, ho, hpeq, hsc2, hsf, hzd, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hl, hloss, hm, ho, hpeq, hsc2, hsf, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc8, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg16, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hl, hloss, hm, ho, hpeq, hsc2, hsf, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc8, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg16, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hl, hloss, hm, ho, hpeq, hsc2, hsf, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc8, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg16, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc8, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg16, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hl, hloss, hm, ho, hpeq, hsc2, hsf, hzd, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hl, hloss, hm, hp, hpeq, hsf, hwr, hyy, hzd, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc8, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg16, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc8, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg16, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hm, hp, hpeq, hsf, hwp, hwr, hyy, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hyy, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hm, hp, hpeq, hsf, hwp, hwr, hyy, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hh, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hh, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hh, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hh, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hpeq, hpl, hsc1, hsc2, hsf, hwr, hyy, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hff, hg, hg1, hh, hloss, ho, hpeq, hpl, hsc2, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hwp, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hpeq, hpl, hsc1, hsc2, hsf, hwr, hyy, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hff, hg, hg1, hh, hloss, ho, hpeq, hpl, hsc2, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, ho, hp, hpeq, hsc1, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hpeq, hpl, hsc1, hsc2, hsf, hwr, hyy, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hff, hg, hg1, hh, hloss, ho, hpeq, hpl, hsc2, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hpeq, hpl, hsc1, hsc2, hsf, hwr, hyy, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hff, hg, hg1, hh, hloss, ho, hpeq, hpl, hsc2, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, ho, hp, hpeq, hsc1, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-3) + 1 := by linarith only [hDeq, ha, hg1, hl, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
                  have hcut : (3 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hg1, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-3) + 1 := by linarith only [hDeq, ha, hcf, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                  have hcut : (3 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hg1, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (4 : ℤ) * (-(x)) ≤ (4 : ℤ) * (-6) + 3 := by linarith only [hDeq, ha, hg1, hl, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
                  have hcut : (6 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hg1, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                · have h_c0 : (4 : ℤ) * (-(x)) ≤ (4 : ℤ) * (-6) + 3 := by linarith only [hDeq, ha, hcf, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                  have hcut : (6 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hg1, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hcf, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg16, hdl, hep, hg1, hl, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (4 : ℤ) * (-(x)) ≤ (4 : ℤ) * (-6) + 3 := by linarith only [hDeq, ha, hg1, hl, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
                  have hcut : (6 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hg1, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                · have h_c0 : (4 : ℤ) * (-(x)) ≤ (4 : ℤ) * (-6) + 3 := by linarith only [hDeq, ha, hcf, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                  have hcut : (6 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hg1, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hcf, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg16, hdl, hep, hg1, hl, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hh, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · rcases hyy with hyy | hyy
                · rcases (show m ≤ (10 : ℤ) ∨ (11 : ℤ) ≤ m by omega) with hb0 | hb0
                  · linarith only [hDeq, hSeq, ha, hb0, hc, hchg, hdl, hep, hg1, hloss, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                  · rcases (show kr ≤ (5 : ℤ) ∨ (6 : ℤ) ≤ kr by omega) with hb1 | hb1
                    · linarith only [hb0, hb1, hdeq, hdl, hep]
                    · linarith only [hDeq, hSeq, hb1, hc, hcf, hchg, hdeq, hdl, hep, hg1, hh, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                · have h_c0 : (4 : ℤ) * ((ep - 2 * x)) ≤ (4 : ℤ) * (-1) + 3 := by linarith only [hDeq, hcf, hep, hff, hl, hmp, ho, hp, hpb2, hsf, hwr, hyy, hzd, hzz]
                  have hcut : (ep - 2 * x) ≤ (-1 : ℤ) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hg1, hh, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · rcases hyy with hyy | hyy
                · rcases (show kr ≤ (10 : ℤ) ∨ (11 : ℤ) ≤ kr by omega) with hb0 | hb0
                  · linarith only [hDeq, hSeq, ha, hb0, hc, hchg, hdeq, hdl, hep, hg1, hloss, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                  · rcases (show a ≤ (1 : ℤ) ∨ (2 : ℤ) ≤ a by omega) with hb1 | hb1
                    · rcases (show o ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ o by omega) with hb2 | hb2
                      · rcases (show x ≤ (5 : ℤ) ∨ (6 : ℤ) ≤ x by omega) with hb3 | hb3
                        · linarith only [hDeq, ha, hb3, hcf, hep, hff, hg1, hl, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzd0, hzz]
                        · linarith only [hDeq, hSeq, hb0, hb2, hb3, hc, hchg, hdeq, hdl, hep, hff, hg1, hh, hloss, hp, hpeq, hsf, hwr, hyy, hzd0, hzz]
                      · linarith only [hDeq, hSeq, hb0, hb1, hb2, hchg, hdeq, hep, hff, hg1, hl, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hyy, hzd, hzz]
                    · rcases (show e2 ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ e2 by omega) with hb2 | hb2
                      · linarith only [hb1, hb2, hff, hh, hsf, hyy, hzz]
                      · linarith only [hDeq, hSeq, hb2, hc, hcf, hchg, hdl, hep, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzd0, hzz]
                · have h_c0 : (4 : ℤ) * ((ep - 2 * x)) ≤ (4 : ℤ) * (-1) + 3 := by linarith only [hDeq, hcf, hep, hff, hl, hmp, ho, hp, hpb2, hsf, hwr, hyy, hzd, hzz]
                  have hcut : (ep - 2 * x) ≤ (-1 : ℤ) := by clear * - h_c0; omega
                  have h_rd : (4 : ℤ) * (12 * (loss - k)) ≤ (4 : ℤ) * (20 * x + 3 * chg + 5 * sc + 3 * zz + (0)) + 3 := by linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hg1, hh, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                  clear * - h_rd; omega
              · linarith only [hDeq, hSeq, ha, hc, hc8, hcf, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hh, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hh, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hh, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg, hg1, hh, hloss, hm, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · have h_rd : (4 : ℤ) * (12 * (loss - k)) ≤ (4 : ℤ) * (20 * x + 3 * chg + 5 * sc + 3 * zz + (0)) + 3 := by linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
                clear * - h_rd; omega
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hyy, hzz]
                · have h_c0 : (3 : ℤ) * (-(e2)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hcf, hchg, hcut, hdl, hep, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (3 : ℤ) * (-(pb)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hpb1, hpb2]
                  have hcut : (1 : ℤ) ≤ (pb) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hcf, hchg, hcut, hdl, hep, hg1, hh, hl, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
                · have h_c0 : (3 : ℤ) * (-(pb)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hpb1, hpb2]
                  have hcut : (1 : ℤ) ≤ (pb) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hcf, hchg, hcut, hdl, hep, hg1, hh, hl, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · rcases hyy with hyy | hyy
                · rcases (show x ≤ (5 : ℤ) ∨ (6 : ℤ) ≤ x by omega) with hb0 | hb0
                  · linarith only [hDeq, ha, hb0, hg1, hl, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                  · rcases (show fw ≤ (-18 : ℤ) ∨ (-17 : ℤ) ≤ fw by omega) with hb1 | hb1
                    · rcases (show kr ≤ (11 : ℤ) ∨ (12 : ℤ) ≤ kr by omega) with hb2 | hb2
                      · linarith only [hb1, hb2, hc, hdeq, hdl, hep, hff, hg1, hloss, hp, hpb1, hpeq, hsc2, hwr, hyy, hzd0]
                      · linarith only [hDeq, hSeq, hb2, hc, hcf, hchg, hdeq, hdl, hep, hg1, hh, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                    · rcases (show wp ≤ (5 : ℤ) ∨ (6 : ℤ) ≤ wp by omega) with hb2 | hb2
                      · linarith only [hb1, hb2, hep, hff, hg1, hl, hloss, hp, hpb1, hpeq, hsc2, hwr, hyy, hzd0]
                      · linarith only [hDeq, hSeq, ha, hb2, hc, hchg, hdl, hep, hff, hg1, hh, hloss, hp, hpeq, hsc2, hsf, hwr, hyy, hzd0, hzz]
                · rcases (show x ≤ (5 : ℤ) ∨ (6 : ℤ) ≤ x by omega) with hb0 | hb0
                  · linarith only [hDeq, hb0, hcf, hep, hff, hg1, hl, hloss, hmp, ho, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzd0, hzz]
                  · rcases (show wp ≤ (5 : ℤ) ∨ (6 : ℤ) ≤ wp by omega) with hb1 | hb1
                    · linarith only [hDeq, hSeq, hb1, hcf, hchg, hdl, hep, hff, hg1, hl, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzd, hzz]
                    · linarith only [hDeq, hSeq, hb1, hc, hchg, hdl, hep, hff, hg1, hh, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyy, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hm, hp, hpeq, hsf, hwp, hwr, hyy, hzz]
                · have h_rd : (4 : ℤ) * (12 * (loss - k)) ≤ (4 : ℤ) * (20 * x + 3 * chg + 5 * sc + 3 * zz + (0)) + 3 := by linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hff, hg1, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
                  clear * - h_rd; omega
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hyy, hzz]
                · have h_c0 : (3 : ℤ) * (-(e2)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hcf, hchg, hcut, hdl, hep, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, ho, hpb1, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · have h_rd : (4 : ℤ) * (12 * (loss - k)) ≤ (4 : ℤ) * (20 * x + 3 * chg + 5 * sc + 3 * zz + (0)) + 3 := by linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
                clear * - h_rd; omega
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hyy, hzz]
                · have h_c0 : (3 : ℤ) * (-(e2)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hcf, hchg, hcut, hdl, hep, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hm, hp, hpeq, hsf, hwp, hwr, hyy, hzz]
                · have h_rd : (4 : ℤ) * (12 * (loss - k)) ≤ (4 : ℤ) * (20 * x + 3 * chg + 5 * sc + 3 * zz + (0)) + 3 := by linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hff, hg1, hh, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
                  clear * - h_rd; omega
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hyy, hzz]
                · have h_c0 : (3 : ℤ) * (-(e2)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hcf, hchg, hcut, hdl, hep, hff, hg, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, ho, hpb1, hpb2, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]

private theorem small_tight_high_int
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
    (chg : ℤ) (hchg : 0 ≤ chg) (hchg16 : g1 - 16 ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 8 ∧ zd = 0 ∧ zz = 1) ∨ (g1 = 16 ∧ zd = 0 ∧ zz = 1) ∨ (g1 = 24 ∧ g1 - 8 ≤ chg ∧ zd = 0 ∧ zz = 1) ∨ (32 ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    12 * (loss - k) ≤ 20 * x + 3 * chg + 5 * sc + 3 * zz + (0) := by
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · linarith only [hDeq, hSeq, ha, hchg, hloss, ho, hpeq, hres, hsc2, hsf, hwp, hzz]
    · rcases hcl with hl | hl
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hcu1 with hc | hc
          · rcases hep with hep | hep
            · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
              · rcases hyy with hyy | hyy
                · have h_rd : (6 : ℤ) * (12 * (loss - k)) ≤ (6 : ℤ) * (20 * x + 3 * chg + 5 * sc + 3 * zz + (0)) + 5 := by linarith only [hDeq, hP, hSeq, ha, hc, hcf, hchg, hdl, hff, hloss, hpb1, hpeq, hres, hsc2, hsf, hwr, hyy, hzd0, hzz]
                  clear * - h_rd; omega
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hchg, hcut, hloss, hpeq, hres, hsc2, hsf, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hchg, hcut, hloss, hpeq, hres, hsc2, hsf, hzz]
                · linarith only [hDeq, hSeq, ha, hchg, hep, hff, hl, hloss, hm, ho, hpb1, hpeq, hres, hsc2, hsf, hwr, hyy, hzd, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hchg, hcut, hloss, hpeq, hres, hsc2, hsf, hzz]
                · linarith only [hDeq, hSeq, ha, hchg, hep, hff, hl, hloss, hm, ho, hpb1, hpeq, hres, hsc2, hsf, hwr, hyy, hzd, hzz]
            · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
          · linarith only [hDeq, hSeq, ha, hc, hchg, hg1, hl, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hzz]
        · linarith only [hDeq, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
      · linarith only [hDeq, hSeq, ha, hchg, hg1, hl, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hzz]
    · rcases hcl with hl | hl
      · rcases hpe with ⟨hp, hpl⟩ | hp
        · rcases hcu1 with hc | hc
          · rcases hep with hep | hep
            · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
              · rcases hyy with hyy | hyy
                · have h_rd : (6 : ℤ) * (12 * (loss - k)) ≤ (6 : ℤ) * (20 * x + 3 * chg + 5 * sc + 3 * zz + (0)) + 5 := by linarith only [hDeq, hP, hSeq, ha, hc, hcf, hchg, hdl, hff, hloss, hpb1, hpeq, hres, hsc2, hsf, hwr, hyy, hzd0, hzz]
                  clear * - h_rd; omega
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hchg, hcut, hloss, hpeq, hres, hsc2, hsf, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hchg, hcut, hloss, hpeq, hres, hsc2, hsf, hzz]
                · linarith only [hDeq, hSeq, ha, hchg, hep, hff, hl, hloss, hm, ho, hpb1, hpeq, hres, hsc2, hsf, hwr, hyy, hzd, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hchg, hcut, hloss, hpeq, hres, hsc2, hsf, hzz]
                · linarith only [hDeq, hSeq, ha, hchg, hep, hff, hl, hloss, hm, ho, hpb1, hpeq, hres, hsc2, hsf, hwr, hyy, hzd, hzz]
            · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
          · linarith only [hDeq, hSeq, ha, hc, hchg, hg1, hl, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hzz]
        · linarith only [hDeq, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
      · linarith only [hDeq, hSeq, ha, hchg, hg1, hl, hloss, ho, hpeq, hres, hsc2, hsf, hyd, hzz]
    · linarith only [hDeq, hP, hSeq, ha, hc8, hcf, hg1, hloss, ho, hpeq, hres, hsc2, hsf, hzz]
    · linarith only [hDeq, hP, hSeq, ha, hcf, hchg16, hg1, hloss, ho, hpeq, hres, hsc2, hsf, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hg, hg1, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hwp, hzz]
        · rcases hep with hep | hep
          · rcases hcu1 with hc | hc
            · linarith only [hDeq, hP, hSeq, hc, hcf, hchg, hdl, hep, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0]
            · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hloss, hmp, ho, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, ho, hp, hpeq, hsc1, hsc2, hsf, hzz]
        · rcases hep with hep | hep
          · rcases hcu1 with hc | hc
            · linarith only [hDeq, hP, hSeq, hc, hcf, hchg, hdl, hep, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0]
            · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hloss, hmp, ho, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, ho, hp, hpeq, hsc1, hsc2, hsf, hzz]
        · rcases hcl with hl | hl
          · linarith only [hDeq, hSeq, ha, hc8, hcf, hg1, hl, hloss, hmcap, hmp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hSeq, ha, hc8, hcf, hg1, hl, hloss, hmcap, hmp, ho, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzz]
        · rcases hep with hep | hep
          · linarith only [hDeq, hP, hSeq, ha, hcf, hchg16, hdl, hep, hg1, hloss, ho, hp, hpeq, hres, hsc2, hsf, hzz]
          · linarith only [hDeq, hP, hSeq, hcf, hchg16, hdl, hep, hg1, hloss, ho, hp, hpeq, hsc1, hsc2, hsf, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg, hg1, hl, hloss, hm, ho, hpeq, hpl, hres, hsf, hzd, hzz]
              · linarith only [hDeq, hP, hSeq, hc, hcf, hchg, hdl, hep, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0]
              · linarith only [hDeq, hP, hSeq, hc, hcf, hchg, hdl, hep, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0]
              · linarith only [hDeq, hP, hSeq, hc, hc8, hcf, hdl, hep, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0]
              · linarith only [hDeq, hP, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hl, hloss, hp, hpeq, hpl, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hloss, hm, ho, hpeq, hpl, hres, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hloss, ho, hp, hpeq, hpl, hsc1, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg, hg1, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hl, hloss, hp, hpeq, hpl, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hloss, hm, ho, hpeq, hpl, hres, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hloss, ho, hp, hpeq, hpl, hsc1, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg, hg1, hl, hloss, hm, ho, hpeq, hpl, hres, hsf, hzd, hzz]
              · linarith only [hDeq, hP, hSeq, hc, hcf, hchg, hdl, hep, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0]
              · linarith only [hDeq, hP, hSeq, hc, hcf, hchg, hdl, hep, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0]
              · linarith only [hDeq, hP, hSeq, hc, hc8, hcf, hdl, hep, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0]
              · linarith only [hDeq, hP, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hl, hloss, hp, hpeq, hpl, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hloss, hm, ho, hpeq, hpl, hres, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hloss, ho, hp, hpeq, hpl, hsc1, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg, hg1, hloss, ho, hpeq, hpl, hres, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hl, hloss, hp, hpeq, hpl, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hloss, hm, ho, hpeq, hpl, hres, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hloss, ho, hp, hpeq, hpl, hsc1, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hres, hsf, hwp, hwr, hzz]
        · rcases hcu1 with hc | hc
          · rcases hep with hep | hep
            · rcases hcl with hl | hl
              · rcases hyy with hyy | hyy
                · have h_c0 : (4 : ℤ) * (-(x)) ≤ (4 : ℤ) * (-3) + 3 := by linarith only [hDeq, ha, hcf, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                  have hcut : (3 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hc, hchg, hcut, hdl, hep, hg1, hloss, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                · have h_c0 : (4 : ℤ) * (-(x)) ≤ (4 : ℤ) * (-3) + 3 := by linarith only [hDeq, ha, hcf, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                  have hcut : (3 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hc, hchg, hcut, hdl, hep, hg1, hloss, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hg1, hloss, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcu1 with hc | hc
          · rcases hep with hep | hep
            · rcases hcl with hl | hl
              · rcases hyy with hyy | hyy
                · have h_c0 : (3 : ℤ) * ((ep - 2 * x)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [hDeq, ha, hcf, hep, hmp, hp, hpb2, hsf, hwr, hzz]
                  have hcut1 : (ep - 2 * x) ≤ (0 : ℤ) := by clear * - h_c0; omega
                  have h_c1 : (8 : ℤ) * (-(x)) ≤ (8 : ℤ) * (-6) + 7 := by linarith only [hDeq, ha, hcut1, hep, hg1, hloss, hp, hpeq, hsc2, hsf, hzz]
                  have hcut2 : (6 : ℤ) ≤ (x) := by clear * - h_c1; omega
                  linarith only [hDeq, hSeq, ha, hc, hchg, hcut2, hdl, hep, hg1, hloss, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                · have h_c0 : (3 : ℤ) * ((ep - 2 * x)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [hDeq, ha, hcf, hep, hmp, hp, hpb2, hsf, hwr, hzz]
                  have hcut1 : (ep - 2 * x) ≤ (0 : ℤ) := by clear * - h_c0; omega
                  have h_c1 : (8 : ℤ) * (-(x)) ≤ (8 : ℤ) * (-6) + 7 := by linarith only [hDeq, ha, hcut1, hep, hg1, hloss, hp, hpeq, hsc2, hsf, hzz]
                  have hcut2 : (6 : ℤ) ≤ (x) := by clear * - h_c1; omega
                  linarith only [hDeq, hSeq, ha, hc, hchg, hcut2, hdl, hep, hg1, hloss, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hg1, hloss, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · linarith only [hDeq, hSeq, ha, hc8, hcf, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hSeq, ha, hcf, hchg16, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, ha, hchg, hg, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hzd, hzz]
            · rcases hep with hep | hep
              · rcases hyy with hyy | hyy
                · have h_c0 : (4 : ℤ) * (-(x)) ≤ (4 : ℤ) * (-3) + 3 := by linarith only [hDeq, ha, hcf, hep, hff, hg1, hl, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzd, hzz]
                  have hcut : (3 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hc, hchg, hcut, hdl, hep, hg1, hloss, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hff, hg1, hl, hloss, ho, hp, hpb1, hpeq, hsc2, hsf, hwr, hyy, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzz]
            · rcases hep with hep | hep
              · rcases hyy with hyy | hyy
                · have h_c0 : (3 : ℤ) * (-(e2)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hchg, hcut, hdl, hep, hff, hg1, hl, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hyy, hzd, hzz]
                · have h_c0 : (8 : ℤ) * (-(x)) ≤ (8 : ℤ) * (-6) + 7 := by linarith only [hDeq, ha, hep, hff, hg1, hl, hloss, ho, hp, hpb1, hpeq, hsc2, hsf, hwr, hyy, hzd, hzz]
                  have hcut : (6 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hc, hchg, hcut, hdl, hep, hg1, hloss, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hSeq, ha, hc8, hg1, hl, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · rcases hep with hep | hep
              · linarith only [hDeq, hSeq, ha, hc, hcf, hchg16, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hcf, hchg16, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg, hg1, hloss, hm, ho, hp, hpeq, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc1, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, ha, hchg, hg, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hchg, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hchg, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hc8, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hchg16, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg, hg1, hloss, hm, ho, hp, hpeq, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc1, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, ha, hchg, hg, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hzd, hzz]
            · rcases hep with hep | hep
              · rcases hyy with hyy | hyy
                · have h_c0 : (8 : ℤ) * (-(x)) ≤ (8 : ℤ) * (-3) + 7 := by linarith only [hDeq, ha, hcf, hep, hff, hg1, hl, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzd, hzz]
                  have hcut : (3 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hc, hchg, hcut, hdl, hep, hg1, hloss, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hff, hg1, hl, hloss, ho, hp, hpb1, hpeq, hsc2, hsf, hwr, hyy, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · rcases hep with hep | hep
              · rcases hyy with hyy | hyy
                · have h_c0 : (3 : ℤ) * (-(e2)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hchg, hcut, hdl, hep, hff, hg1, hl, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hyy, hzd, hzz]
                · have h_c0 : (8 : ℤ) * (-(x)) ≤ (8 : ℤ) * (-6) + 7 := by linarith only [hDeq, ha, hep, hff, hg1, hl, hloss, ho, hp, hpb1, hpeq, hsc2, hsf, hwr, hyy, hzd, hzz]
                  have hcut : (6 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hc, hchg, hcut, hdl, hep, hg1, hloss, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc8, hg1, hl, hloss, hmcap, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · rcases hep with hep | hep
              · rcases hyy with hyy | hyy
                · have h_c0 : (8 : ℤ) * (-(x)) ≤ (8 : ℤ) * (-11) + 7 := by linarith only [hDeq, ha, hcf, hep, hff, hg1, hl, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzd, hzz]
                  have hcut : (11 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hc, hcf, hchg16, hcut, hdl, hep, hff, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzd0, hzz]
                · linarith only [hDeq, hSeq, ha, hchg16, hdl, hep, hff, hg1, hl, hloss, ho, hp, hpb1, hpeq, hsc2, hsf, hwr, hyy, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg16, hdl, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg, hg1, hloss, hm, ho, hp, hpeq, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hh, hloss, ho, hp, hpb1, hpeq, hsc1, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, ha, hchg, hg, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hchg, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hchg, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hc8, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hchg16, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg, hg1, hloss, hm, ho, hp, hpeq, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hdl, hep, hg1, hh, hloss, ho, hp, hpb1, hpeq, hsc1, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]

private theorem small_tight_exc_int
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
    (chg : ℤ) (hchg : 0 ≤ chg) (hchg16 : g1 - 16 ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 8 ∧ zd = 0 ∧ zz = 1) ∨ (g1 = 16 ∧ zd = 0 ∧ zz = 1) ∨ (g1 = 24 ∧ g1 - 8 ≤ chg ∧ zd = 0 ∧ zz = 1) ∨ (32 ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    12 * (loss - k) ≤ 20 * x + 3 * chg + 5 * sc + 3 * zz + (0) := by
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hl, hloss, hm, ho, hpeq, hsc2, hsf, hzd, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, ha, hc, hcf, hchg, hdl, hep, hff, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hyy, hzd0, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, ha, hc, hcf, hep, hff, hpb1, hsc1, hsf, hwr, hyy, hzd0, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, ha, hc, hcf, hchg, hdl, hep, hff, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hyy, hzd0, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, ha, hc, hcf, hep, hff, hpb1, hsc1, hsf, hwr, hyy, hzd0, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hc8, hcf, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg16, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hc8, hcf, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg16, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hl, hloss, hm, ho, hpeq, hsc2, hsf, hzd, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, ha, hcf, hff, hh, hsf, hyy, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, ha, hcf, hff, hh, hsf, hyy, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hc8, hcf, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg16, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hc8, hcf, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg16, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hl, hloss, hm, ho, hpeq, hsc2, hsf, hzd, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, ha, hcf, hff, hh, hsf, hyy, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, ha, hcf, hff, hh, hsf, hyy, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (0) + 1 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hc8, hcf, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg16, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hc8, hcf, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg16, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hloss, hm, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hloss, hm, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hloss, hm, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hSeq, ha, hc8, hcf, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hSeq, ha, hcf, hchg16, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, ha, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc8, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hchg16, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, ha, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hchg, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hchg, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hc8, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hchg16, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, ha, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc8, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hchg16, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, ha, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hchg, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hchg, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hc8, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hchg16, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hSeq, hc, hcf, hchg, hdl, hep, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0]
              · linarith only [hDeq, hP, hSeq, hc, hcf, hchg, hdl, hep, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0]
              · linarith only [hDeq, hP, hSeq, hc, hc8, hcf, hdl, hep, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0]
              · linarith only [hDeq, hP, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hSeq, hc, hcf, hchg, hdl, hep, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0]
              · linarith only [hDeq, hP, hSeq, hc, hcf, hchg, hdl, hep, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0]
              · linarith only [hDeq, hP, hSeq, hc, hc8, hcf, hdl, hep, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0]
              · linarith only [hDeq, hP, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hSeq, hc, hcf, hchg, hdl, hep, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0]
              · linarith only [hDeq, hP, hSeq, hc, hcf, hchg, hdl, hep, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0]
              · linarith only [hDeq, hP, hSeq, hc, hc8, hcf, hdl, hep, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0]
              · linarith only [hDeq, hP, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hzd0]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, ho, hp, hpeq, hsc1, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg, hloss, ho, hp, hpeq, hsc2, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hloss, ho, hp, hpeq, hsc1, hsc2, hsf, hwp, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · rcases hcu1 with hc | hc
          · rcases hep with hep | hep
            · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hg1, hloss, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcu1 with hc | hc
          · rcases hep with hep | hep
            · rcases hcl with hl | hl
              · rcases hyy with hyy | hyy
                · have h_c0 : (4 : ℤ) * (-(x)) ≤ (4 : ℤ) * (-6) + 3 := by linarith only [hDeq, ha, hcf, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                  have hcut : (6 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hg1, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                · have h_c0 : (4 : ℤ) * (-(x)) ≤ (4 : ℤ) * (-6) + 3 := by linarith only [hDeq, ha, hcf, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                  have hcut : (6 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hg1, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hg1, hloss, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · linarith only [hDeq, hSeq, ha, hc8, hcf, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hSeq, ha, hcf, hchg16, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-3) + 1 := by linarith only [hDeq, ha, hcf, hep, hg1, hh, hl, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
                  have hcut : (3 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hg1, hh, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-3) + 1 := by linarith only [hDeq, ha, hcf, hep, hg1, hh, hl, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
                  have hcut : (3 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hg1, hh, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (6 : ℤ) * (-(x)) ≤ (6 : ℤ) * (-6) + 5 := by linarith only [hDeq, ha, hcf, hep, hg1, hh, hl, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
                  have hcut : (6 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hg1, hh, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                · have h_c0 : (6 : ℤ) * (-(x)) ≤ (6 : ℤ) * (-6) + 5 := by linarith only [hDeq, ha, hcf, hep, hg1, hh, hl, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
                  have hcut : (6 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hg1, hh, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hcf, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hcf, hchg16, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hcf, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hcf, hchg16, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · have h_rd : (4 : ℤ) * (12 * (loss - k)) ≤ (4 : ℤ) * (20 * x + 3 * chg + 5 * sc + 3 * zz + (0)) + 3 := by linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                clear * - h_rd; omega
              · rcases hyy with hyy | hyy
                · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-3) + 2 := by linarith only [hDeq, ha, hcf, hep, hg1, hh, hl, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
                  have hcut : (3 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hg1, hh, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (-3) + 2 := by linarith only [hDeq, ha, hcf, hep, hg1, hh, hl, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
                  have hcut : (3 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hg1, hh, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (12 : ℤ) * (-(x)) ≤ (12 : ℤ) * (-6) + 11 := by linarith only [hDeq, ha, hcf, hep, hg1, hh, hl, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
                  have hcut : (6 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hg1, hh, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                · have h_c0 : (12 : ℤ) * (-(x)) ≤ (12 : ℤ) * (-6) + 11 := by linarith only [hDeq, ha, hcf, hep, hg1, hh, hl, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
                  have hcut : (6 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hg1, hh, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hcf, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hcf, hchg16, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · have h_rd : (4 : ℤ) * (12 * (loss - k)) ≤ (4 : ℤ) * (20 * x + 3 * chg + 5 * sc + 3 * zz + (0)) + 3 := by linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                clear * - h_rd; omega
              · linarith only [hDeq, hSeq, ha, hc, hc8, hcf, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hcf, hchg16, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · have h_rd : (4 : ℤ) * (12 * (loss - k)) ≤ (4 : ℤ) * (20 * x + 3 * chg + 5 * sc + 3 * zz + (0)) + 3 := by linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                clear * - h_rd; omega
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · have h_rd : (4 : ℤ) * (12 * (loss - k)) ≤ (4 : ℤ) * (20 * x + 3 * chg + 5 * sc + 3 * zz + (0)) + 3 := by linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                clear * - h_rd; omega
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · have h_rd : (4 : ℤ) * (12 * (loss - k)) ≤ (4 : ℤ) * (20 * x + 3 * chg + 5 * sc + 3 * zz + (0)) + 3 := by linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                clear * - h_rd; omega
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]

private theorem small_tight_three_int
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
    (chg : ℤ) (hchg : 0 ≤ chg) (hchg16 : g1 - 16 ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 8 ∧ zd = 0 ∧ zz = 1) ∨ (g1 = 16 ∧ zd = 0 ∧ zz = 1) ∨ (g1 = 24 ∧ g1 - 8 ≤ chg ∧ zd = 0 ∧ zz = 1) ∨ (32 ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    12 * (loss - k) ≤ 20 * x + 3 * chg + 5 * sc + 3 * zz + (-80) := by
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
    · rcases hyy with hyy | hyy
      · linarith only [hDeq, hSeq, ha, hchg, hff, hh, hloss, hpeq, hres, hsc2, hsf, hwp, hyy, hzz]
      · linarith only [hDeq, hSeq, ha, hchg, hff, hh, hloss, hpeq, hres, hsc2, hsf, hwp, hyy, hzz]
    · rcases hyy with hyy | hyy
      · linarith only [hDeq, hSeq, ha, hchg, hff, hh, hloss, hpeq, hres, hsc2, hsf, hwp, hyy, hzz]
      · rcases hcl with hl | hl
        · rcases hpe with ⟨hp, hpl⟩ | hp
          · rcases hcu1 with hc | hc
            · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
              · rcases hep with hep | hep
                · have h_c0 : (3 : ℤ) * ((3 * x + 2 * Vv - sc)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [hDeq, hSeq, hVeq, hdeq, hloss, hpeq, hsc2, hsf, hzz]
                  have hcut : (3 * x + 2 * Vv - sc) ≤ (0 : ℤ) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hVeq, ha, hchg, hcut, hdeq, hff, hh, hloss, hpeq, hres, hsf, hwp, hyy, hzz]
                · have h_c0 : (3 : ℤ) * (-(ep)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hep, hm]
                  have hcut : (1 : ℤ) ≤ (ep) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hl, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · rcases hep with hep | hep
                · linarith only [hDeq, hSeq, ha, hchg, hep, hh, hl, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hSeq, ha, hchg, hep, hh, hl, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · rcases hep with hep | hep
                · linarith only [hDeq, hSeq, ha, hchg, hep, hh, hl, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hSeq, ha, hchg, hep, hh, hl, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hchg, hff, hg1, hh, hl, hloss, hpeq, hres, hsc2, hsf, hyd, hyy, hzz]
          · linarith only [hDeq, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · linarith only [hDeq, hSeq, ha, hchg, hff, hg1, hh, hl, hloss, hpeq, hres, hsc2, hsf, hyd, hyy, hzz]
    · rcases hyy with hyy | hyy
      · linarith only [hDeq, hSeq, ha, hchg, hff, hh, hloss, hpeq, hres, hsc2, hsf, hwp, hyy, hzz]
      · rcases hcl with hl | hl
        · rcases hpe with ⟨hp, hpl⟩ | hp
          · rcases hcu1 with hc | hc
            · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
              · rcases hep with hep | hep
                · have h_c0 : (3 : ℤ) * ((3 * x + 2 * Vv - sc)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [hDeq, hSeq, hVeq, hdeq, hloss, hpeq, hsc2, hsf, hzz]
                  have hcut : (3 * x + 2 * Vv - sc) ≤ (0 : ℤ) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hVeq, ha, hchg, hcut, hdeq, hff, hh, hloss, hpeq, hres, hsf, hwp, hyy, hzz]
                · have h_c0 : (3 : ℤ) * (-(ep)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hep, hm]
                  have hcut : (1 : ℤ) ≤ (ep) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hl, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · rcases hep with hep | hep
                · linarith only [hDeq, hSeq, ha, hchg, hep, hh, hl, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hSeq, ha, hchg, hep, hh, hl, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · rcases hep with hep | hep
                · linarith only [hDeq, hSeq, ha, hchg, hep, hh, hl, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
                · linarith only [hDeq, hSeq, ha, hchg, hep, hh, hl, hloss, hm, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hchg, hff, hg1, hh, hl, hloss, hpeq, hres, hsc2, hsf, hyd, hyy, hzz]
          · linarith only [hDeq, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
        · linarith only [hDeq, hSeq, ha, hchg, hff, hg1, hh, hl, hloss, hpeq, hres, hsc2, hsf, hyd, hyy, hzz]
    · linarith only [hDeq, hP, hSeq, ha, hc8, hcf, hg1, hloss, ho, hpeq, hres, hsc2, hsf, hzz]
    · linarith only [hDeq, hP, hSeq, ha, hcf, hchg16, hg1, hloss, ho, hpeq, hres, hsc2, hsf, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hSeq, ha, hchg, hep, hff, hg, hg1, hh, hl, hloss, hpeq, hpl, hres, hsc1, hsf, hwr, hyy, hzd, hzz]
                · linarith only [hDeq, hSeq, ha, hchg, hep, hff, hg, hg1, hh, hl, hloss, hpeq, hpl, hres, hsc1, hsf, hwr, hyy, hzd, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hSeq, ha, hchg, hep, hff, hh, hl, hloss, hp, hpeq, hres, hsc2, hsf, hwp, hwr, hyy, hzd, hzz]
                · have h_c0 : (6 : ℤ) * (-(ep)) ≤ (6 : ℤ) * (-1) + 5 := by linarith only [ha, hc, hep, hff, hh, hsc1, hwp, hwr, hyy, hzd0]
                  have hcut : (1 : ℤ) ≤ (ep) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hl, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hSeq, ha, hchg, hep, hff, hh, hl, hloss, hp, hpeq, hres, hsc2, hsf, hwp, hwr, hyy, hzd, hzz]
                · have h_c0 : (6 : ℤ) * (-(ep)) ≤ (6 : ℤ) * (-1) + 5 := by linarith only [ha, hc, hep, hff, hh, hsc1, hwp, hwr, hyy, hzd0]
                  have hcut : (1 : ℤ) ≤ (ep) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hchg, hcut, hep, hl, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hSeq, ha, hc8, hcf, hep, hg1, hl, hloss, ho, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hSeq, ha, hcf, hchg16, hep, hg1, hl, hloss, ho, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hl, hloss, hp, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hl, hloss, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hl, hloss, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc8, hep, hg1, hl, hloss, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg16, hep, hg1, hl, hloss, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · rcases hyy with hyy | hyy
              · linarith only [hDeq, hSeq, ha, hchg, hff, hg, hg1, hh, hloss, hpb1, hpeq, hpl, hres, hsf, hwp, hwr, hyy, hzz]
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hwp, hyy, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hyd, hzd0, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hyd, hzd0, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hc8, hcf, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hyd, hzd0, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hcf, hchg16, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hyd, hzd0, hzz]
        · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
          · rcases hyy with hyy | hyy
            · linarith only [hDeq, hSeq, ha, hchg, hff, hg, hg1, hh, hloss, hpb1, hpeq, hpl, hres, hsf, hwp, hwr, hyy, hzz]
            · linarith only [hDeq, hSeq, ha, hcf, hchg, hff, hg, hg1, hh, hloss, hmp, hpb2, hpeq, hres, hsf, hwp, hyy, hzz]
          · rcases hcl with hl | hl
            · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hyd, hzd0, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hyd, hzd0, hzz]
          · rcases hcl with hl | hl
            · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hyd, hzd0, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hyd, hzd0, hzz]
          · linarith only [hDeq, hP, hSeq, ha, hc, hc8, hcf, hg1, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hyd, hzd0, hzz]
          · linarith only [hDeq, hP, hSeq, ha, hc, hcf, hchg16, hg1, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc8, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg16, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc8, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg16, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hep, hg1, hh, hloss, hmp, ho, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hep, hg1, hl, hloss, ho, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hep, hg1, hl, hloss, ho, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hep, hg1, hl, hloss, ho, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hep, hg1, hl, hloss, ho, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hep, hg1, hl, hloss, ho, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hep, hg1, hl, hloss, ho, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hep, hg1, hh, hloss, hmp, ho, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hep, hg1, hl, hloss, ho, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hep, hg1, hl, hloss, ho, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hep, hg1, hl, hloss, ho, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc8, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg16, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc8, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg16, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hep, hg1, hh, hloss, hmp, ho, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hep, hg1, hl, hloss, ho, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hep, hg1, hl, hloss, ho, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hep, hg1, hh, hloss, hmp, ho, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hep, hg1, hl, hloss, ho, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hep, hg1, hl, hloss, ho, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hep, hg1, hl, hloss, ho, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hpb1, hpeq, hpl, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hep, hg1, hl, hloss, ho, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hep, hg1, hh, hloss, hmp, ho, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hep, hg1, hl, hloss, ho, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hep, hg1, hl, hloss, ho, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hep, hg1, hh, hloss, hmp, ho, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwp, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hep, hg1, hl, hloss, ho, hpeq, hpl, hres, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hpeq, hpl, hsc1, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · have h_rd : (2 : ℤ) * (12 * (loss - k)) ≤ (2 : ℤ) * (20 * x + 3 * chg + 5 * sc + 3 * zz + (-80)) + 1 := by linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
          clear * - h_rd; omega
        · rcases hcu1 with hc | hc
          · rcases hcl with hl | hl
            · rcases hep with hep | hep
              · rcases hyy with hyy | hyy
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-3) + 1 := by linarith only [hDeq, ha, hcf, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                  have hcut : (3 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hcut, hg1, hloss, hmp, hpb2, hpeq, hres, hsf, hzd0, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-3) + 1 := by linarith only [hDeq, ha, hcf, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                  have hcut : (3 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hcut, hg1, hloss, hmp, hpb2, hpeq, hres, hsf, hzd0, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-3) + 1 := by linarith only [hDeq, ha, hcf, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                  have hcut : (3 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hcut, hg1, hloss, hmp, hpb2, hpeq, hres, hsf, hzd0, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-3) + 1 := by linarith only [hDeq, ha, hcf, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                  have hcut : (3 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hcut, hg1, hloss, hmp, hpb2, hpeq, hres, hsf, hzd0, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hyd, hzd0, hzz]
          · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hg1, hloss, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcu1 with hc | hc
          · rcases hcl with hl | hl
            · rcases hep with hep | hep
              · rcases hyy with hyy | hyy
                · have h_c0 : (4 : ℤ) * (-(x)) ≤ (4 : ℤ) * (-6) + 3 := by linarith only [hDeq, ha, hcf, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                  have hcut : (6 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hcut, hg1, hloss, hmp, hpb2, hpeq, hres, hsf, hzd0, hzz]
                · have h_c0 : (4 : ℤ) * (-(x)) ≤ (4 : ℤ) * (-6) + 3 := by linarith only [hDeq, ha, hcf, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                  have hcut : (6 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hcut, hg1, hloss, hmp, hpb2, hpeq, hres, hsf, hzd0, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (4 : ℤ) * (-(x)) ≤ (4 : ℤ) * (-6) + 3 := by linarith only [hDeq, ha, hcf, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                  have hcut : (6 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hcut, hg1, hloss, hmp, hpb2, hpeq, hres, hsf, hzd0, hzz]
                · have h_c0 : (4 : ℤ) * (-(x)) ≤ (4 : ℤ) * (-6) + 3 := by linarith only [hDeq, ha, hcf, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                  have hcut : (6 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hcut, hg1, hloss, hmp, hpb2, hpeq, hres, hsf, hzd0, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hres, hsf, hyd, hzd0, hzz]
          · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hg1, hloss, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · linarith only [hDeq, hSeq, ha, hc8, hcf, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hSeq, ha, hcf, hchg16, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc8, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg16, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc8, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg16, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
              · linarith only [hDeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · rcases hep with hep | hep
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hchg, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hchg, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hc8, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hchg16, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
              · linarith only [hDeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc8, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg16, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hc8, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg16, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
              · linarith only [hDeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · rcases hep with hep | hep
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hchg, hep, hg1, hh, hl, hloss, hp, hpb1, hpeq, hres, hsc1, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hchg, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hchg, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hc8, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hchg16, hg1, hl, hloss, hmcap, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
              · linarith only [hDeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hres, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hep, hg1, hh, hloss, hmp, hp, hpb1, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc1, hsf, hwr, hyd, hzd0, hzz]

private theorem small_tight_one_int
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
    (chg : ℤ) (hchg : 0 ≤ chg) (hchg16 : g1 - 16 ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 8 ∧ zd = 0 ∧ zz = 1) ∨ (g1 = 16 ∧ zd = 0 ∧ zz = 1) ∨ (g1 = 24 ∧ g1 - 8 ≤ chg ∧ zd = 0 ∧ zz = 1) ∨ (32 ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    12 * (loss - k) ≤ 20 * x + 3 * chg + 5 * sc + 3 * zz + (64) := by
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, ha, hc, hcf, hchg, hep, hff, hloss, hpb1, hpeq, hres, hsc1, hsc2, hsf, hwr, hyy, hzd0, hzz]
                · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [hDeq, hP, ha, hcf, hff, hh, hsf, hyy, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hchg, hcut, hdl, hff, hloss, hpb1, hpeq, hres, hsc2, hsf, hwp, hwr, hyy, hzd0, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, ha, hc, hcf, hchg, hep, hff, hloss, hpb1, hpeq, hres, hsc1, hsc2, hsf, hwr, hyy, hzd0, hzz]
                · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [hDeq, hP, ha, hcf, hff, hh, hsf, hyy, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hchg, hcut, hdl, hff, hloss, hpb1, hpeq, hres, hsc2, hsf, hwp, hwr, hyy, hzd0, hzz]
              · linarith only [hDeq, hP, hSeq, hc8, hcf, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg16, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hh, hloss, hm, hpeq, hres, hsc2, hsf, hyy, hzz]
                · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hh, hloss, hm, hpeq, hres, hsc2, hsf, hyy, hzz]
                · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hc8, hcf, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg16, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hh, hloss, hm, hpeq, hres, hsc2, hsf, hyy, hzz]
                · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hh, hloss, hm, hpeq, hres, hsc2, hsf, hyy, hzz]
                · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hchg, hcut, hdl, hep, hloss, hm, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hc8, hcf, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg16, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hep, hff, hg1, hh, hloss, hm, hpeq, hpl, hres, hsf, hwp, hyy, hzz]
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hh, hloss, hm, hpeq, hres, hsc2, hsf, hyy, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hep, hff, hg1, hh, hloss, hm, hpeq, hpl, hres, hsf, hwp, hyy, hzz]
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hh, hloss, hm, hpeq, hres, hsc2, hsf, hyy, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · linarith only [hDeq, hP, hSeq, hcf, hchg, hg1, hloss, hm, hmp, ho, hp, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
        · rcases hcl with hl | hl
          · linarith only [hDeq, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hSeq, hcf, hchg, hg1, hl, hloss, hm, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzz]
        · rcases hcl with hl | hl
          · linarith only [hDeq, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · linarith only [hDeq, hSeq, hcf, hchg, hg1, hl, hloss, hm, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzz]
        · linarith only [hDeq, hP, hSeq, hc8, hcf, hg1, hloss, hm, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hP, hSeq, hcf, hchg16, hg1, hloss, hm, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc8, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hchg16, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hchg, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hchg, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hc8, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hchg16, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc8, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hchg16, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hh, hloss, hpeq, hres, hsc2, hsf, hwp, hyy, hzz]
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hh, hloss, hm, hpeq, hres, hsc2, hsf, hyy, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hchg, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hchg, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hc8, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hchg16, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hff, hh, hloss, hpeq, hres, hsc2, hsf, hwp, hyy, hzz]
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hh, hloss, hm, hpeq, hres, hsc2, hsf, hyy, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hc, hcf, hchg, hdl, hep, hff, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hyy, hzd0, hzz]
                · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [hDeq, hP, ha, hcf, hff, hh, hsf, hyy, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hchg, hcut, hdl, hep, hloss, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hc, hcf, hchg, hdl, hep, hff, hloss, hp, hpb1, hpeq, hres, hsc2, hsf, hwr, hyy, hzd0, hzz]
                · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [hDeq, hP, ha, hcf, hff, hh, hsf, hyy, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hchg, hcut, hdl, hep, hloss, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hP, hSeq, hc8, hcf, hdl, hep, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg16, hdl, hep, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hh, hl, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyy, hzd, hzz]
                · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hchg, hcut, hdl, hep, hloss, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hh, hl, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyy, hzd, hzz]
                · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hchg, hcut, hdl, hep, hloss, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hP, hSeq, hc8, hcf, hdl, hep, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg16, hdl, hep, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hh, hl, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyy, hzd, hzz]
                · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hchg, hcut, hdl, hep, hloss, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hh, hl, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hyy, hzd, hzz]
                · have h_c0 : (3 : ℤ) * (-(x)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [hDeq, hP, hcf, ho, hsf, hzz]
                  have hcut : (0 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hchg, hcut, hdl, hep, hloss, hp, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hP, hSeq, hc8, hcf, hdl, hep, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg16, hdl, hep, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hep, hff, hg1, hh, hloss, hm, hpeq, hpl, hres, hsf, hwp, hyy, hzz]
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hg1, hh, hloss, hp, hpeq, hpl, hres, hsc2, hsf, hyy, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hep, hff, hg1, hh, hloss, hm, hpeq, hpl, hres, hsf, hwp, hyy, hzz]
                · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hff, hg1, hh, hloss, hp, hpeq, hpl, hres, hsc2, hsf, hyy, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · linarith only [hDeq, hP, hSeq, hcf, hchg, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
        · rcases hcu1 with hc | hc
          · rcases hcl with hl | hl
            · rcases hep with hep | hep
              · rcases hyy with hyy | hyy
                · rcases (show sc ≤ (-3 : ℤ) ∨ (-2 : ℤ) ≤ sc by omega) with hb0 | hb0
                  · rcases (show Vv ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ Vv by omega) with hb1 | hb1
                    · linarith only [hDeq, hSeq, hVeq, hb1, hc, hcf, hchg, hdeq, hdl, hep, hg1, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                    · linarith only [hDeq, hSeq, hVeq, hb0, hb1, hc, hcf, hdeq, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
                  · linarith only [hDeq, hSeq, ha, hb0, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                · rcases (show sc ≤ (-3 : ℤ) ∨ (-2 : ℤ) ≤ sc by omega) with hb0 | hb0
                  · rcases (show Vv ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ Vv by omega) with hb1 | hb1
                    · linarith only [hDeq, hSeq, hVeq, hb1, hc, hcf, hchg, hdeq, hdl, hep, hg1, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                    · linarith only [hDeq, hSeq, hVeq, hb0, hb1, hc, hcf, hdeq, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd0, hzz]
                  · linarith only [hDeq, hSeq, ha, hb0, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
            · linarith only [hDeq, hSeq, hc, hcf, hchg, hg1, hl, hloss, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hg1, hloss, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcu1 with hc | hc
          · rcases hcl with hl | hl
            · rcases hep with hep | hep
              · rcases hyy with hyy | hyy
                · rcases (show kr ≤ (9 : ℤ) ∨ (10 : ℤ) ≤ kr by omega) with hb0 | hb0
                  · linarith only [hDeq, hSeq, ha, hb0, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
                  · rcases (show o ≤ (10 : ℤ) ∨ (11 : ℤ) ≤ o by omega) with hb1 | hb1
                    · rcases (show o ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ o by omega) with hb2 | hb2
                      · linarith only [ha, hb2, hff, hh, hyy]
                      · rcases (show sc ≤ (-2 : ℤ) ∨ (-1 : ℤ) ≤ sc by omega) with hb3 | hb3
                        · linarith only [hDeq, hSeq, hb0, hb3, hc, hcf, hchg, hdeq, hg1, hloss, hmp, hpb2, hpeq, hsf, hzd0, hzz]
                        · linarith only [hDeq, hSeq, ha, hb3, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                    · linarith only [hDeq, hSeq, hb0, hb1, hc, hcf, hchg, hdeq, hg1, hloss, hmp, hpb2, hpeq, hsf, hwp, hzd0, hzz]
                · rcases (show kr ≤ (9 : ℤ) ∨ (10 : ℤ) ≤ kr by omega) with hb0 | hb0
                  · linarith only [hDeq, hSeq, ha, hb0, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
                  · rcases (show o ≤ (10 : ℤ) ∨ (11 : ℤ) ≤ o by omega) with hb1 | hb1
                    · rcases (show sc ≤ (-2 : ℤ) ∨ (-1 : ℤ) ≤ sc by omega) with hb2 | hb2
                      · linarith only [hDeq, hSeq, hb0, hb2, hc, hcf, hchg, hdeq, hg1, hloss, hmp, hpb2, hpeq, hsf, hzd0, hzz]
                      · linarith only [hDeq, hSeq, ha, hb2, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                    · linarith only [hDeq, hSeq, hb0, hb1, hc, hcf, hchg, hdeq, hg1, hloss, hmp, hpb2, hpeq, hsf, hwp, hzd0, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-5) + 1 := by linarith only [hDeq, ha, hcf, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                  have hcut : (5 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hg1, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-5) + 1 := by linarith only [hDeq, ha, hcf, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                  have hcut : (5 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hg1, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
            · linarith only [hDeq, hSeq, hc, hcf, hchg, hg1, hl, hloss, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hg1, hloss, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · linarith only [hDeq, hSeq, ha, hc8, hcf, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hSeq, ha, hcf, hchg16, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hep, hg1, hh, hl, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (6 : ℤ) * (-(e2)) ≤ (6 : ℤ) * (0) + 5 := by linarith only [ha, hff, hh, hsf, hyy, hzz]
                  have hcut : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzd0, hzz]
                · rcases (show sc ≤ (-3 : ℤ) ∨ (-2 : ℤ) ≤ sc by omega) with hb0 | hb0
                  · rcases (show o ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ o by omega) with hb1 | hb1
                    · linarith only [hb0, hb1, hff, hh, hres, hyy, hzz]
                    · rcases (show e2 ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ e2 by omega) with hb2 | hb2
                      · linarith only [hb1, hb2, hsf, hzz]
                      · linarith only [hDeq, hSeq, hb2, hc, hcf, hchg, hdl, hep, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzd0, hzz]
                  · linarith only [hDeq, hSeq, ha, hb0, hcf, hchg, hep, hg1, hh, hl, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (6 : ℤ) * (-(e2)) ≤ (6 : ℤ) * (0) + 5 := by linarith only [ha, hff, hh, hsf, hyy, hzz]
                  have hcut1 : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                  have h_c1 : (4 : ℤ) * (-(x)) ≤ (4 : ℤ) * (-6) + 3 := by linarith only [hDeq, hcf, hcut1, hep, hff, hg1, hl, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hwr, hyy, hzd]
                  have hcut2 : (6 : ℤ) ≤ (x) := by clear * - h_c1; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut2, hdl, hep, hg1, hh, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                · rcases (show kr ≤ (9 : ℤ) ∨ (10 : ℤ) ≤ kr by omega) with hb0 | hb0
                  · linarith only [hDeq, hSeq, ha, hb0, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
                  · rcases (show x ≤ (5 : ℤ) ∨ (6 : ℤ) ≤ x by omega) with hb1 | hb1
                    · rcases (show fw ≤ (-17 : ℤ) ∨ (-16 : ℤ) ≤ fw by omega) with hb2 | hb2
                      · linarith only [hDeq, hb1, hb2, hcf, hep, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzz]
                      · rcases (show Vv ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ Vv by omega) with hb3 | hb3
                        · linarith only [hDeq, hSeq, hVeq, hb0, hb2, hb3, hchg, hdeq, hloss, ho, hpeq, hsf, hzz]
                        · linarith only [hDeq, hSeq, hVeq, ha, hb2, hb3, hchg, hdeq, hff, hg1, hh, hl, hloss, hp, hpeq, hsc2, hsf, hwr, hyy, hzd, hzz]
                    · linarith only [hDeq, hSeq, hb1, hc, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc8, hcf, hep, hg1, hh, hl, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hcf, hchg16, hep, hg1, hh, hl, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hep, hg1, hh, hloss, hm, hmp, ho, hp, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hep, hg1, hh, hl, hloss, hm, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hep, hg1, hh, hloss, hm, hmp, ho, hp, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hep, hg1, hh, hl, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (3 : ℤ) * (-(pb)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hpb1, hpb2]
                  have hcut : (1 : ℤ) ≤ (pb) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hcf, hchg, hcut, hdl, hep, hg1, hh, hl, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
                · have h_c0 : (3 : ℤ) * (-(pb)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hpb1, hpb2]
                  have hcut : (1 : ℤ) ≤ (pb) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hcf, hchg, hcut, hdl, hep, hg1, hh, hl, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (6 : ℤ) * (-(e2)) ≤ (6 : ℤ) * (0) + 5 := by linarith only [ha, hff, hh, hsf, hyy, hzz]
                  have hcut1 : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                  have h_c1 : (4 : ℤ) * (-(x)) ≤ (4 : ℤ) * (-6) + 3 := by linarith only [hDeq, hcf, hcut1, hep, hff, hg1, hl, hloss, hmp, hp, hpb1, hpb2, hpeq, hsc2, hwr, hyy, hzd]
                  have hcut2 : (6 : ℤ) ≤ (x) := by clear * - h_c1; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut2, hdl, hep, hg1, hh, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                · rcases (show pb ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ pb by omega) with hb0 | hb0
                  · linarith only [hb0, hpb1, hpb2]
                  · rcases (show kr ≤ (10 : ℤ) ∨ (11 : ℤ) ≤ kr by omega) with hb1 | hb1
                    · rcases (show x ≤ (5 : ℤ) ∨ (6 : ℤ) ≤ x by omega) with hb2 | hb2
                      · linarith only [hDeq, hSeq, hb0, hb2, hchg, hep, hg1, hh, hl, hloss, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
                      · linarith only [hDeq, hSeq, hb1, hb2, hc, hchg, hdeq, hdl, hep, hloss, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                    · linarith only [hDeq, hSeq, hb1, hc, hcf, hchg, hdeq, hdl, hep, hg1, hh, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc8, hcf, hep, hg1, hh, hl, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · have h_rd : (4 : ℤ) * (12 * (loss - k)) ≤ (4 : ℤ) * (20 * x + 3 * chg + 5 * sc + 3 * zz + (64)) + 3 := by linarith only [hDeq, hSeq, hcf, hchg16, hep, hg1, hh, hl, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
                clear * - h_rd; omega
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hSeq, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hmcap, hp, hpeq, hres, hsf, hwp, hwr, hyy, hzz]
                · have h_c0 : (3 : ℤ) * (-(e2)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [ha, hff, hh, hsf, hyy, hzz]
                  have hcut : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hcf, hchg, hcut, hdl, hep, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hep, hg1, hh, hl, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · rcases hyy with hyy | hyy
                · linarith only [hDeq, hSeq, hchg, hdl, hep, hff, hg, hg1, hh, hloss, hmcap, hp, hpeq, hres, hsf, hwp, hwr, hyy, hzz]
                · have h_c0 : (3 : ℤ) * (-(e2)) ≤ (3 : ℤ) * (0) + 2 := by linarith only [ha, hff, hh, hsf, hyy, hzz]
                  have hcut : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hcf, hchg, hcut, hdl, hep, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hyy, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]

private theorem small_tight_zero_int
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
    (chg : ℤ) (hchg : 0 ≤ chg) (hchg16 : g1 - 16 ≤ chg)
    (hg1c : (g1 = 0 ∧ zz = 0) ∨ (g1 = 8 ∧ zd = 0 ∧ zz = 1) ∨ (g1 = 16 ∧ zd = 0 ∧ zz = 1) ∨ (g1 = 24 ∧ g1 - 8 ≤ chg ∧ zd = 0 ∧ zz = 1) ∨ (32 ≤ g1 ∧ zd = 0 ∧ zz = 1)) :
    12 * (loss - k) ≤ 20 * x + 3 * chg + 5 * sc + 3 * zz + (80) := by
  rcases hsc with ⟨hsc1, hsc2⟩ | ⟨hsc1, hsc2⟩
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hc8, hcf, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg16, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hc8, hcf, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg16, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hc8, hcf, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg16, hdl, hep, hg1, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hm, hmcap, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hh, hl, hloss, hm, hpb1, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · linarith only [hDeq, hP, hSeq, hcf, hchg, hg1, hloss, hm, hmp, ho, hp, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
        · linarith only [hDeq, hP, hSeq, hcf, hchg, hloss, hm, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hP, hSeq, hcf, hchg, hloss, hm, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hP, hSeq, hc8, hcf, hg1, hloss, hm, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hP, hSeq, hcf, hchg16, hg1, hloss, hm, hmp, ho, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc8, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hchg16, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hchg, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hchg, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hc8, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hchg16, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hchg, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hc8, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, ha, hchg16, hg1, hl, hloss, hm, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
        · rcases hcl with hl | hl
          · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
            · linarith only [hDeq, hSeq, hchg, hg1_0, hl, hloss, hm, hp, hpeq, hres, hsc1, hsc2, hsf, hwr, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hchg, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hchg, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hc8, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
            · linarith only [hDeq, hSeq, hc, hchg16, hg1, hl, hloss, hm, ho, hp, hpeq, hres, hsc2, hsf, hwr, hyd, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hm, ho, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hm, ho, hpeq, hsc2, hsf, hyd, hzz]
  · rcases hpe with ⟨hp, hpl⟩ | hp
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hc8, hcf, hdl, hep, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg16, hdl, hep, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hc8, hcf, hdl, hep, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg16, hdl, hep, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hc8, hcf, hdl, hep, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hP, hSeq, hcf, hchg16, hdl, hep, hg1, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hchg16, hdl, hep, hg1, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hmcap, hp, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hchg, hdl, hep, hl, hloss, hp, hpeq, hsc1, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hloss, hmcap, ho, hp, hpeq, hsc2, hsf, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hchg16, hdl, hep, hg1, hl, hloss, ho, hp, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
    · rcases hpb with ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩ | ⟨hpb1, hpb2⟩
      · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
        · linarith only [hDeq, hP, hSeq, hcf, hchg, hg1, hloss, hmcap, hmp, ho, hp, hpb2, hpeq, hres, hsc1, hsf, hwr, hzz]
        · linarith only [hDeq, hSeq, ha, hcf, hchg, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · rcases hep with hep | hep
          · rcases hcu1 with hc | hc
            · rcases hcl with hl | hl
              · rcases hyy with hyy | hyy
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-5) + 1 := by linarith only [hDeq, ha, hcf, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                  have hcut : (5 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hg1, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
                · have h_c0 : (2 : ℤ) * (-(x)) ≤ (2 : ℤ) * (-5) + 1 := by linarith only [hDeq, ha, hcf, hg1, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
                  have hcut : (5 : ℤ) ≤ (x) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hg1, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · linarith only [hDeq, hSeq, ha, hc, hcf, hchg, hdl, hep, hg1, hloss, hmp, ho, hp, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hSeq, ha, hc8, hcf, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
        · linarith only [hDeq, hSeq, ha, hcf, hchg16, hg1, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hep, hg1, hh, hl, hloss, hmcap, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
              · rcases hyy with hyy | hyy
                · have h_c0 : (6 : ℤ) * (-(e2)) ≤ (6 : ℤ) * (0) + 5 := by linarith only [ha, hff, hh, hsf, hyy, hzz]
                  have hcut : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzd0, hzz]
                · rcases (show kr ≤ (9 : ℤ) ∨ (10 : ℤ) ≤ kr by omega) with hb0 | hb0
                  · linarith only [hDeq, hSeq, ha, hb0, hchg, hdeq, hg1, hl, hloss, hp, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
                  · linarith only [hDeq, hSeq, hb0, hc, hcf, hchg, hdeq, hdl, hep, hg1, hh, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd0, hzz]
              · linarith only [hDeq, hSeq, ha, hc8, hcf, hep, hg1, hh, hl, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, ha, hcf, hchg16, hep, hg1, hh, hl, hloss, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hm, hmp, hp, hpb2, hpeq, hres, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
      · rcases hcu1 with hc | hc
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · have h_rd : (4 : ℤ) * (12 * (loss - k)) ≤ (4 : ℤ) * (20 * x + 3 * chg + 5 * sc + 3 * zz + (80)) + 3 := by linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
                clear * - h_rd; omega
              · rcases hyy with hyy | hyy
                · have h_c0 : (6 : ℤ) * (-(e2)) ≤ (6 : ℤ) * (0) + 5 := by linarith only [ha, hff, hh, hsf, hyy, hzz]
                  have hcut : (0 : ℤ) ≤ (e2) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hc, hcf, hchg, hcut, hdl, hep, hff, hg1, hh, hloss, hmp, hp, hpb2, hpeq, hsc2, hsf, hwr, hyy, hzd0, hzz]
                · have h_c0 : (3 : ℤ) * (-(pb)) ≤ (3 : ℤ) * (-1) + 2 := by linarith only [hpb1, hpb2]
                  have hcut : (1 : ℤ) ≤ (pb) := by clear * - h_c0; omega
                  linarith only [hDeq, hSeq, hcf, hchg, hcut, hdl, hep, hg1, hh, hl, hloss, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
        · rcases hcl with hl | hl
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmcap, hmp, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, hpb1, hpb2, hpeq, hsc2, hsf, hwr, hzd, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
          · rcases hep with hep | hep
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hP, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmcap, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
            · rcases hg1c with ⟨hg1, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩ | ⟨hg1, hc8, hzd0, hzz⟩ | ⟨hg1, hzd0, hzz⟩
              · linarith only [hDeq, hSeq, hcf, hchg, hdl, hep, hg1, hh, hloss, hmp, hpb1, hpb2, hpeq, hsc1, hsc2, hsf, hwr, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hc8, hcf, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]
              · linarith only [hDeq, hSeq, hc, hcf, hchg16, hdl, hep, hg1, hh, hl, hloss, hmp, ho, hpb2, hpeq, hsc2, hsf, hwr, hyd, hzd0, hzz]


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

/-- At an order-three site, `2*max 0 (-V) - 2*D + cost ≤ -5` (strengthening `-4` to `-5`). -/
theorem TerminalPointRows.three_denominator_five (n : TerminalPointNumbers)
    (data : TerminalPointRows .three n) :
    2 * max 0 (-n.terminalVOrder) - 2 * n.terminalDenominator + n.signedCost ≤ -5 := by
  have hsc := hsc_of data
  have hpe := hpe_of data
  have hpb := hpb_of data
  simp only [TerminalSiteKind.lowAllowance, mul_zero, add_zero, sub_zero] at hsc hpe hpb
  rcases le_total 0 n.terminalVOrder with hv | hv
  · rw [max_eq_left (by omega), mul_zero, zero_sub]
    have hgoal := three_den_pos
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
      (by have := data.three_resultant rfl; omega) data.second_source_simple hv
    simpa [TerminalPointNumbers.signedCost, neg_mul] using hgoal
  · rw [max_eq_right (by omega)]
    exact three_den_neg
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
      (by have := data.three_resultant rfl; omega) data.second_source_simple hv

/-- At an exceptional order-two site, `28*cost ≤ 48*D + 7*charge + 4` (tightening `+8` to `+4`). -/
theorem TerminalPointRows.exception_loss_four (n : TerminalPointNumbers)
    (data : TerminalPointRows .exception n) (az orderH charge : ℤ)
    (hH : 32 ≤ orderH)
    (ratioOrder : 4 * az = n.secondDenominator + 4 * n.terminalDenominator +
      3 * n.terminalVOrder - n.resultantDirection - n.finalSource)
    (chargeNonnegative : charge ≥ 0)
    (chargeLower : charge ≥ n.secondNumerator - orderH)
    (rootFirst : n.secondNumerator ≤ 0 ∨ n.secondNumerator ≥ orderH)
    (rootSecond : n.secondNumerator ≤ orderH ∨ n.secondNumerator ≥ 2 * orderH)
    (ratioGap : 16 * az ≤ 5 * orderH ∨ 16 * az ≥ 6 * orderH) :
    28 * n.signedCost ≤ 48 * n.terminalDenominator + 7 * charge + 4 := by
  have hsc := hsc_of data
  have hpe := hpe_of data
  have hpb := hpb_of data
  simp only [TerminalSiteKind.lowAllowance, mul_zero, add_zero, sub_zero] at hsc hpe hpb
  have hg1c : (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
      (n.secondNumerator = orderH ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
      (2 * orderH ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
    have h0 := data.second_numerator_nonneg
    have horig := data.originY1 rfl
    have hcop := data.coprime_second
    rcases rootFirst with h1 | h1
    · have hg0 : n.secondNumerator = 0 := by omega
      rw [hg0] at horig
      exact Or.inl ⟨hg0, by simpa using horig⟩
    · have hpos : 0 < n.secondNumerator := by omega
      have hzd : n.secondDenominator = 0 := hcop.resolve_left (by omega)
      have hzz : n.finalSource = 1 := by rw [ite_eq_left hpos] at horig; exact horig
      rcases rootSecond with h2 | h2
      · exact Or.inr (Or.inl ⟨by omega, hzd, hzz⟩)
      · exact Or.inr (Or.inr ⟨by omega, hzd, hzz⟩)
  exact exception_loss_four_int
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
    az orderH charge hH chargeNonnegative chargeLower ratioOrder hg1c ratioGap

/-- Tighter small-power inequality `12*cost ≤ 20*D + 3*chg + 5*S + 3*Y + smallBonusTight`. -/
theorem TerminalPointRows.small_cost_tight {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows kind n) (charge : ℤ)
    (chargeNonnegative : charge ≥ 0)
    (charge16 : charge ≥ n.secondNumerator - 16)
    (charge8 : n.secondNumerator % 16 ≠ 0 → charge ≥ n.secondNumerator - 8)
    (root8 : n.secondNumerator % 8 = 0) :
    12 * n.signedCost ≤ 20 * n.terminalDenominator + 3 * charge +
      5 * n.resultantDirection + 3 * n.finalSource + kind.smallBonusTight := by
  have hsc := hsc_of data
  have hpe := hpe_of data
  have hpb := hpb_of data
  have hg1_node (hn : kind.isNode = 1) :
      (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
      (n.secondNumerator = 8 ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
      (n.secondNumerator = 16 ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
      (n.secondNumerator = 24 ∧ n.secondNumerator - 8 ≤ charge ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) ∨
      (32 ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 1) := by
    have h0 := data.second_numerator_nonneg
    have horig := data.originY1 hn
    have hcop := data.coprime_second
    have hcases : n.secondNumerator = 0 ∨ n.secondNumerator = 8 ∨
        n.secondNumerator = 16 ∨ n.secondNumerator = 24 ∨ 32 ≤ n.secondNumerator := by omega
    rcases hcases with h | h | h | h | h
    · rw [h] at horig; exact Or.inl ⟨h, by simpa using horig⟩
    · have hpos : 0 < n.secondNumerator := by omega
      exact Or.inr (Or.inl ⟨h, hcop.resolve_left (by omega), by rw [ite_eq_left hpos] at horig; exact horig⟩)
    · have hpos : 0 < n.secondNumerator := by omega
      exact Or.inr (Or.inr (Or.inl ⟨h, hcop.resolve_left (by omega), by rw [ite_eq_left hpos] at horig; exact horig⟩))
    · have hpos : 0 < n.secondNumerator := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, charge8 (by omega), hcop.resolve_left (by omega), by rw [ite_eq_left hpos] at horig; exact horig⟩)))
    · have hpos : 0 < n.secondNumerator := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hcop.resolve_left (by omega), by rw [ite_eq_left hpos] at horig; exact horig⟩)))
  cases kind with
  | exterior =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.smallBonusTight, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hg1_ext :
        (n.secondNumerator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = 0 ∧ n.finalSource = 1) ∨
        (n.secondNumerator = 8 ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = 16 ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) ∨
        (n.secondNumerator = 24 ∧ n.secondNumerator - 8 ≤ charge ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) ∨
        (32 ≤ n.secondNumerator ∧ n.secondDenominator = 0 ∧ n.finalSource = 0) := by
      have h0 := data.second_numerator_nonneg
      have hcop := data.coprime_second
      have hext := data.exteriorY1 rfl
      have hcases : n.secondNumerator = 0 ∨ n.secondNumerator = 8 ∨
          n.secondNumerator = 16 ∨ n.secondNumerator = 24 ∨ 32 ≤ n.secondNumerator := by omega
      rcases hcases with h | h | h | h | h
      · rcases data.second_source_simple with hz | hz
        · exact Or.inl ⟨h, hz⟩
        · exact Or.inr (Or.inl ⟨h, hz⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h, hcop.resolve_left (by omega), hext (by omega)⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hcop.resolve_left (by omega), hext (by omega)⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, charge8 (by omega), hcop.resolve_left (by omega), hext (by omega)⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hcop.resolve_left (by omega), hext (by omega)⟩))))
    have hgoal := small_tight_ext_int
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
      charge chargeNonnegative charge16 hg1_ext
    simpa [TerminalPointNumbers.signedCost] using hgoal
  | high =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.smallBonusTight, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := small_tight_high_int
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
      charge chargeNonnegative charge16 (hg1_node rfl)
    simpa [TerminalPointNumbers.signedCost] using hgoal
  | exception =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.smallBonusTight, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := small_tight_exc_int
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
      charge chargeNonnegative charge16 (hg1_node rfl)
    simpa [TerminalPointNumbers.signedCost] using hgoal
  | three =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.smallBonusTight, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := small_tight_three_int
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
      charge chargeNonnegative charge16 (hg1_node rfl)
    simpa [TerminalPointNumbers.signedCost] using hgoal
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.smallBonusTight, mul_one] at hsc hpe hpb ⊢
    have hgoal := small_tight_one_int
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
      charge chargeNonnegative charge16 (hg1_node rfl)
    simpa [TerminalPointNumbers.signedCost] using hgoal
  | zero =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.smallBonusTight, mul_one] at hsc hpe hpb ⊢
    have hgoal := small_tight_zero_int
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
      charge chargeNonnegative charge16 (hg1_node rfl)
    simpa [TerminalPointNumbers.signedCost] using hgoal

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
