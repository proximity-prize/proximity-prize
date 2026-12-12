import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

/-- Marked-site contribution to the combined signed cost and resultant bound. -/
def TerminalSiteKind.transportBonus6415 : TerminalSiteKind → ℤ
  | .three => -306
  | .one => 442
  | .zero => 1080
  | _ => 0

private theorem step3exterior0 {o g1 wp m zz e2 k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hSeq, hchg, hdl, hep0, hg1c0x1, hloss, hm, ho, hpeq, hsc0x1, hsf, hwp]

private theorem step3exterior1 {o g1 P wp m zz e2 k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x1 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  omega

private theorem step3exterior2 {o g1 wp m zz e2 k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hSeq, hchg, hdl, hep0, hg1c2x2, hloss, hm, ho, hpeq, hsc0x1, hsf, hwp]

private theorem step3exterior3 {o g1 wp m zz e2 k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchgLo : g1 - 8 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 16 ≤ g1) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hSeq, hchgLo, hdl, hep0, hg1c3x0, hg1c3x2, hloss, hm, ho, hpeq, hsc0x1, hsf, hwp]

private theorem step3exterior4 {a h o g1 wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step3exterior5 {a o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hmcap, hmp, hpb0x1, hpe1x0, hpeq, hsc1x1, hsf, hwr]

private theorem step3exterior6 {a h o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hP, hSeq, ha, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hh, hloss, hmp, ho, hpb1x1, hpe1x0, hpeq, hsc1x1, hsf, hwr]

private theorem step3exterior7 {h o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  omega

private theorem step3exterior8 {a h o g1 P wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step3exterior9 {o g g1 P wp m zz e2 k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg : 0 ≤ g) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hSeq, hcf, hchg, hdl, hep0, hg, hg1c1x0, hg1c1x1, hloss, hm, hmp, ho, hpb0x1, hpeq, hsf]

private theorem step3exterior10 {h o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hP, hSeq, hcf, hchg, hdl, hep0, hg1c1x0, hg1c1x1, hh, hloss, hm, hmp, ho, hpb1x1, hpeq, hsf, hwr]

private theorem step3exterior11 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step3exterior12 {h o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 0) (hg1c1x1 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  omega

private theorem step3exterior13 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchg, hcr0x0, hdl, hep0, hg1c2x2, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step3exterior14 {a o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = 8) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  omega

private theorem step3exterior15 {a h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = 8) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  rcases (show R ≤ (-3) ∨ (-2) ≤ R by omega) with split2|split2
  · rcases (show ep ≤ (5) ∨ (6) ≤ ep by omega) with split1|split1
    · linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hmp, hpb1x1, hpe1x0, hpeq, hsc1x1, hsf, hwr, hzd, split2, split1]
    · linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hmp, hpb1x1, hpe1x0, hpeq, hsc1x1, hsf, hwr, hzd, split2, split1]
  · linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hmp, hpb1x1, hpe1x0, hpeq, hsc1x1, hsf, hwr, hzd, split2]

private theorem step3exterior16 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = 8) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step3exterior17 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = 8) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, hchg, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, ho, hpe0x0, hpe0x1, hpeq, hsc1x1, hsf, hyd, hyy1]

private theorem step3exterior18 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = 8) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x0 : th - ep - h ≤ 0) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, hcf, hchg, hcr1x0, hdl, hff, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hmp, ho, hpb0x0, hpb0x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3exterior19 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = 8) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hmp, ho, hpb1x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3exterior20 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = 8) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hmp, ho, hpb2x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3exterior21 {o g g1 yd zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : g1 = 8) (hg1c2x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchg, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hloss, ho, hpe0x0, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step3exterior22 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : g1 = 8) (hg1c2x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hmcap, ho, hpe1x0, hpeq, hsf, hwr, hyd, hyy1, hzd]

private theorem step3exterior23 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 16 ≤ g1) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchgLo, hcr0x0, hdl, hep0, hg1c3x0, hg1c3x2, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step3exterior24 {a o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 16 ≤ g1) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  rcases (show R ≤ (-6) ∨ (-5) ≤ R by omega) with split1|split1
  · linarith only [badI, hDeq, hSeq, ha, hcf, hchgLo, hdl, hep0, hg1c3x0, hg1c3x2, hloss, hmcap, hmp, hpb0x1, hpe1x0, hpeq, hsc1x1, hsf, hwr, split1]
  · linarith only [badI, hDeq, hSeq, ha, hcf, hchgLo, hdl, hep0, hg1c3x0, hg1c3x2, hloss, hmcap, hmp, hpb0x1, hpe1x0, hpeq, hsc1x1, hsf, hwr, split1]

private theorem step3exterior25 {a h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 16 ≤ g1) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  rcases (show R ≤ (-6) ∨ (-5) ≤ R by omega) with split1|split1
  · linarith only [badI, hDeq, hSeq, ha, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c3x0, hg1c3x2, hh, hloss, hmp, hpb1x1, hpe1x0, hpeq, hsc1x1, hsf, hwr, hzd, split1]
  · linarith only [badI, hDeq, hSeq, ha, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c3x0, hg1c3x2, hh, hloss, hmp, hpb1x1, hpe1x0, hpeq, hsc1x1, hsf, hwr, hzd, split1]

private theorem step3exterior26 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 16 ≤ g1) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step3exterior27 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 16 ≤ g1) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, hchgLo, hcr1x0, hdl, hep0, hff, hg1c3x0, hg1c3x2, hh, hloss, ho, hpe0x0, hpe0x1, hpeq, hsc1x1, hsf, hyd, hyy1]

private theorem step3exterior28 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 16 ≤ g1) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c3x0, hg1c3x2, hh, hloss, hmcap, hmp, ho, hpb1x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3exterior29 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 16 ≤ g1) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c3x0, hg1c3x2, hh, hloss, hmcap, hmp, ho, hpb2x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3exterior30 {o g g1 yd zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchgLo : g1 - 8 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c3x0 : 16 ≤ g1) (hg1c3x2 : zz = 0) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hg1c3x0, hg1c3x2, hloss, ho, hpe0x0, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step3exterior31 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchgLo : g1 - 8 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c3x0 : 16 ≤ g1) (hg1c3x2 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c3x0, hg1c3x2, hh, hloss, hmcap, ho, hpe1x0, hpeq, hsf, hwr, hyd, hyy1, hzd]

private theorem transport6415_exterior_int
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
    164 * (loss - k) ≤ 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) := by
  by_contra! bad
  have badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
    · exact step3exterior0 badI hDeq hSeq hchg hdl hep0 hg1c0x1 hloss hm ho hpeq hsc0x1 hsf hwp
    · exact step3exterior1 badI hDeq hP hSeq hcf hchg hdl hep0 hg1c1x1 hloss hm ho hpeq hsc0x1 hsf
    · exact step3exterior2 badI hDeq hSeq hchg hdl hep0 hg1c2x2 hloss hm ho hpeq hsc0x1 hsf hwp
    · exact step3exterior3 badI hDeq hSeq hchgLo hdl hep0 hg1c3x0 hg1c3x2 hloss hm ho hpeq hsc0x1 hsf hwp
  · rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact step3exterior4 badI hDeq hSeq hchg hdl hep0 hff hg1c0x0 hg1c0x1 hh hloss ho hpe0x0 hpe0x1 hpeq hsc1x1 hsf hwp hyy1
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · exact step3exterior5 badI hDeq hSeq ha hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hloss hmcap hmp hpb0x1 hpe1x0 hpeq hsc1x1 hsf hwr
        · exact step3exterior6 badI hDeq hP hSeq ha hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hh hloss hmp ho hpb1x1 hpe1x0 hpeq hsc1x1 hsf hwr
        · exact step3exterior7 badI hDeq hP hSeq hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hh hloss hmp ho hpb2x0 hpb2x1 hpeq hsc1x1 hsf hwr
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact step3exterior8 badI hDeq hP hSeq hcf hchg hdl hep0 hff hg1c1x0 hh hloss hpe0x0 hpe0x1 hpeq hsc1x0 hsf hwp hyy1
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3exterior9 badI hDeq hP hSeq hcf hchg hdl hep0 hg hg1c1x0 hg1c1x1 hloss hm hmp ho hpb0x1 hpeq hsf
          · exact step3exterior10 badI hDeq hP hSeq hcf hchg hdl hep0 hg1c1x0 hg1c1x1 hh hloss hm hmp ho hpb1x1 hpeq hsf hwr
          · exact step3exterior11 badI hDeq hSeq hchg hcr0x0 hdl hep0 hff hg hg1c1x0 hg1c1x1 hh hloss hpb2x0 hpb2x1 hpe1x0 hpeq hsc1x0 hsf hwr hyy1 hzd
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3exterior9 badI hDeq hP hSeq hcf hchg hdl hep0 hg hg1c1x0 hg1c1x1 hloss hm hmp ho hpb0x1 hpeq hsf
          · exact step3exterior10 badI hDeq hP hSeq hcf hchg hdl hep0 hg1c1x0 hg1c1x1 hh hloss hm hmp ho hpb1x1 hpeq hsf hwr
          · exact step3exterior12 badI hDeq hP hSeq hcf hchg hdl hep0 hg1c1x0 hg1c1x1 hh hloss hmp ho hpb2x0 hpb2x1 hpeq hsc1x0 hsf hwr
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3exterior9 badI hDeq hP hSeq hcf hchg hdl hep0 hg hg1c1x0 hg1c1x1 hloss hm hmp ho hpb0x1 hpeq hsf
          · exact step3exterior10 badI hDeq hP hSeq hcf hchg hdl hep0 hg1c1x0 hg1c1x1 hh hloss hm hmp ho hpb1x1 hpeq hsf hwr
          · exact step3exterior12 badI hDeq hP hSeq hcf hchg hdl hep0 hg1c1x0 hg1c1x1 hh hloss hmp ho hpb2x0 hpb2x1 hpeq hsc1x0 hsf hwr
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3exterior13 badI hDeq hSeq hchg hcr0x0 hdl hep0 hg1c2x2 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3exterior14 badI hDeq hSeq ha hcf hchg hcr0x0 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hloss hmp hpb0x1 hpe1x0 hpeq hsc1x1 hsf hwr
          · exact step3exterior15 badI hDeq hSeq ha hcf hchg hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hh hloss hmcap hmp hpb1x1 hpe1x0 hpeq hsc1x1 hsf hwr hzd
          · exact step3exterior16 badI hDeq hSeq hcf hchg hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hsc1x1 hsf hwr hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3exterior17 badI hDeq hSeq hchg hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss ho hpe0x0 hpe0x1 hpeq hsc1x1 hsf hyd hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3exterior18 badI hDeq hSeq hcf hchg hcr1x0 hdl hff hg1c2x0 hg1c2x2 hh hloss hmcap hmp ho hpb0x0 hpb0x1 hpe1x0 hpeq hsf hwr hyd hyy1
          · exact step3exterior19 badI hDeq hSeq hcf hchg hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hmcap hmp ho hpb1x1 hpe1x0 hpeq hsf hwr hyd hyy1
          · exact step3exterior20 badI hDeq hSeq hcf hchg hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hmcap hmp ho hpb2x1 hpe1x0 hpeq hsf hwr hyd hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3exterior21 badI hDeq hSeq hchg hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hloss ho hpe0x0 hpeq hsc1x1 hsf hwr hyd hzd
        · exact step3exterior22 badI hDeq hSeq hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hmcap ho hpe1x0 hpeq hsf hwr hyd hyy1 hzd
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3exterior23 badI hDeq hSeq hchgLo hcr0x0 hdl hep0 hg1c3x0 hg1c3x2 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3exterior24 badI hDeq hSeq ha hcf hchgLo hdl hep0 hg1c3x0 hg1c3x2 hloss hmcap hmp hpb0x1 hpe1x0 hpeq hsc1x1 hsf hwr
          · exact step3exterior25 badI hDeq hSeq ha hcf hchgLo hcr0x0 hdl hep0 hg1c3x0 hg1c3x2 hh hloss hmp hpb1x1 hpe1x0 hpeq hsc1x1 hsf hwr hzd
          · exact step3exterior26 badI hDeq hSeq hcf hchgLo hcr0x0 hdl hep0 hg1c3x0 hg1c3x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hsc1x1 hsf hwr hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3exterior27 badI hDeq hSeq hchgLo hcr1x0 hdl hep0 hff hg1c3x0 hg1c3x2 hh hloss ho hpe0x0 hpe0x1 hpeq hsc1x1 hsf hyd hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3exterior24 badI hDeq hSeq ha hcf hchgLo hdl hep0 hg1c3x0 hg1c3x2 hloss hmcap hmp hpb0x1 hpe1x0 hpeq hsc1x1 hsf hwr
          · exact step3exterior28 badI hDeq hSeq hcf hchgLo hcr1x0 hdl hep0 hff hg1c3x0 hg1c3x2 hh hloss hmcap hmp ho hpb1x1 hpe1x0 hpeq hsf hwr hyd hyy1
          · exact step3exterior29 badI hDeq hSeq hcf hchgLo hcr1x0 hdl hep0 hff hg1c3x0 hg1c3x2 hh hloss hmcap hmp ho hpb2x1 hpe1x0 hpeq hsf hwr hyd hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3exterior30 badI hDeq hSeq hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c3x0 hg1c3x2 hloss ho hpe0x0 hpeq hsc1x1 hsf hwr hyd hzd
        · exact step3exterior31 badI hDeq hSeq hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c3x0 hg1c3x2 hh hloss hmcap ho hpe1x0 hpeq hsf hwr hyd hyy1 hzd

private theorem step3high0 {o g1 wp m zz e2 k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hSeq, hchg, hdl, hep0, hg1c0x1, hloss, hm, ho, hpeq, hsc0x1, hsf, hwp]

private theorem step3high1 {a o g1 wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 0) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hloss, ho, hpe0x0, hpe0x1, hpeq, hsc1x1, hsf, hwp]

private theorem step3high2 {a o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 0) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hmcap, hmp, hpb0x1, hpe1x0, hpeq, hsc1x1, hsf, hwr]

private theorem step3high3 {a h o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 0) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hh, hloss, hmp, ho, hpb1x1, hpe1x0, hpeq, hsc1x1, hsf, hwp, hwr]

private theorem step3high4 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 0) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy0 : 0 ≤ yy) : False := by
  omega

private theorem step3high5 {a o g1 P wp zz e2 k loss R fw x sc chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (ha : a = 0) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hres : 0 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  omega

private theorem step3high6 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step3high7 {a o g1 yd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 0) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchg, hcr1x0, hdl, hep0, hg1c1x0, hg1c1x2, hloss, ho, hpe0x0, hpe0x1, hpeq, hsc1x1, hsf, hyd]

private theorem step3high8 {o g g1 yd zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchg, hcr2x0, hcr2x1, hdl, hep0, hg1c1x0, hg1c1x2, hloss, ho, hpe0x0, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step3high9 {a o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 0) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 8) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  omega

private theorem step3high10 {a o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 0) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hcr1x0, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, hmp, ho, hpb0x1, hpe1x0, hpeq, hsf, hwr, hyd]

private theorem step3high11 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 0) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy0 : 0 ≤ yy) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hloss, hmcap, hmp, ho, hpb1x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy0]

private theorem step3high12 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 0) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy0 : 0 ≤ yy) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hloss, hmcap, hmp, ho, hpb2x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy0]

private theorem step3high13 {a o g g1 yd zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 0) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchg, hcr2x0, hcr2x1, hdl, hep0, hg1c1x0, hg1c1x2, hloss, hmcap, ho, hpe1x0, hpeq, hsf, hwr, hyd, hzd]

private theorem step3high14 {o g1 P wp m zz e2 k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hSeq, hcf, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step3high15 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step3high16 {a o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 0) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step3high17 {a o g1 yd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 0) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchgLo, hcr1x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, ho, hpe0x0, hpe0x1, hpeq, hsc1x1, hsf, hyd]

private theorem step3high18 {a o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 0) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchgLo, hcr1x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hmp, ho, hpb0x1, hpe1x0, hpeq, hsf, hwr, hyd]

private theorem step3high19 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 0) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy0 : 0 ≤ yy) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hloss, hmcap, hmp, ho, hpb1x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy0]

private theorem step3high20 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 0) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy0 : 0 ≤ yy) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hloss, hmcap, hmp, ho, hpb2x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy0]

private theorem step3high21 {o g g1 yd zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchgLo : g1 - 8 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hloss, ho, hpe0x0, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step3high22 {a o g g1 yd zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 0) (hchgLo : g1 - 8 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, ho, hpe1x0, hpeq, hsf, hwr, hyd, hzd]

private theorem transport6415_high_int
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
    164 * (loss - k) ≤ 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) := by
  by_contra! bad
  have badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact step3high0 badI hDeq hSeq hchg hdl hep0 hg1c0x1 hloss hm ho hpeq hsc0x1 hsf hwp
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact step3high1 badI hDeq hSeq ha hchg hdl hep0 hg1c0x0 hg1c0x1 hloss ho hpe0x0 hpe0x1 hpeq hsc1x1 hsf hwp
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · exact step3high2 badI hDeq hSeq ha hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hloss hmcap hmp hpb0x1 hpe1x0 hpeq hsc1x1 hsf hwr
        · exact step3high3 badI hDeq hSeq ha hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hh hloss hmp ho hpb1x1 hpe1x0 hpeq hsc1x1 hsf hwp hwr
        · exact step3high4 badI hDeq hSeq ha hcf hchg hdl hep0 hff hg1c0x0 hg1c0x1 hloss hmp ho hpb2x0 hpb2x1 hpe1x0 hpeq hsf hwp hwr hyy0
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact step3high5 badI hDeq hP hSeq ha hcf hchg hg1c1x2 hloss ho hpeq hres hsc0x1 hsf
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · exact step3high6 badI hDeq hSeq hchg hcr0x0 hdl hep0 hg1c1x2 hloss hpe0x0 hpeq hsc1x0 hsc1x1 hsf hwr hzd
        · exact step3high7 badI hDeq hSeq ha hchg hcr1x0 hdl hep0 hg1c1x0 hg1c1x2 hloss ho hpe0x0 hpe0x1 hpeq hsc1x1 hsf hyd
        · exact step3high8 badI hDeq hSeq hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hloss ho hpe0x0 hpeq hsc1x1 hsf hwr hyd hzd
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · exact step3high9 badI hDeq hSeq ha hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3high10 badI hDeq hSeq ha hcf hchg hcr1x0 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap hmp ho hpb0x1 hpe1x0 hpeq hsf hwr hyd
          · exact step3high11 badI hDeq hSeq ha hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hloss hmcap hmp ho hpb1x1 hpe1x0 hpeq hsf hwr hyd hyy0
          · exact step3high12 badI hDeq hSeq ha hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hloss hmcap hmp ho hpb2x1 hpe1x0 hpeq hsf hwr hyd hyy0
        · exact step3high13 badI hDeq hSeq ha hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hloss hmcap ho hpe1x0 hpeq hsf hwr hyd hzd
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact step3high14 badI hDeq hP hSeq hcf hchgLo hdl hep0 hg1c2x0 hg1c2x2 hloss hm ho hpeq hsc0x1 hsf
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3high15 badI hDeq hSeq hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
        · exact step3high16 badI hDeq hSeq ha hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3high17 badI hDeq hSeq ha hchgLo hcr1x0 hdl hep0 hg1c2x0 hg1c2x2 hloss ho hpe0x0 hpe0x1 hpeq hsc1x1 hsf hyd
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3high18 badI hDeq hSeq ha hcf hchgLo hcr1x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hmp ho hpb0x1 hpe1x0 hpeq hsf hwr hyd
          · exact step3high19 badI hDeq hSeq ha hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hloss hmcap hmp ho hpb1x1 hpe1x0 hpeq hsf hwr hyd hyy0
          · exact step3high20 badI hDeq hSeq ha hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hloss hmcap hmp ho hpb2x1 hpe1x0 hpeq hsf hwr hyd hyy0
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3high21 badI hDeq hSeq hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hloss ho hpe0x0 hpeq hsc1x1 hsf hwr hyd hzd
        · exact step3high22 badI hDeq hSeq ha hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap ho hpe1x0 hpeq hsf hwr hyd hzd

private theorem step3exception0 {o g1 wp m zz e2 k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hSeq, hchg, hdl, hep0, hg1c0x1, hloss, hm, ho, hpeq, hsc0x1, hsf, hwp]

private theorem step3exception1 {a h o g1 wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step3exception2 {a o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hmcap, hmp, hpb0x1, hpe1x0, hpeq, hsc1x1, hsf, hwr]

private theorem step3exception3 {a h o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hP, hSeq, ha, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hh, hloss, hmp, ho, hpb1x1, hpe1x0, hpeq, hsc1x1, hsf, hwr]

private theorem step3exception4 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step3exception5 {o g1 P wp m zz e2 k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  omega

private theorem step3exception6 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step3exception7 {a o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 8) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hcr0x0, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hloss, hmp, hpb0x1, hpe1x0, hpeq, hsc1x1, hsf, hwr]

private theorem step3exception8 {a h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 8) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  rcases (show th ≤ (6) ∨ (7) ≤ th by omega) with split1|split1
  · linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hcr0x0, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hh, hloss, hmp, hpb1x1, hpe1x0, hpeq, hsc1x1, hsf, hwr, split1]
  · linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hcr0x0, hdl, hep0, hg1c1x0, hg1c1x1, hg1c1x2, hh, hloss, hmp, hpb1x1, hpe1x0, hpeq, hsc1x1, hsf, hwr, split1]

private theorem step3exception9 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step3exception10 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hloss, ho, hpe0x0, hpe0x1, hpeq, hsc1x1, hsf, hyd, hyy1]

private theorem step3exception11 {a h o g g1 yd zd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep1 : 2 * ep - m ≤ 1) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb0x0 : th - ep - h ≤ 0) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hcr1x0, hcr1x1, hdl, hep1, hff, hg1c1x0, hg1c1x1, hg1c1x2, hloss, hmp, hpb0x0, hpb0x1, hpe1x0, hpeq, hwr, hyd, hyy1]

private theorem step3exception12 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hloss, hmcap, hmp, hpb1x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3exception13 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hloss, hmcap, hmp, hpb2x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3exception14 {o g g1 yd zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchg, hcr2x0, hcr2x1, hdl, hep0, hg1c1x0, hg1c1x2, hloss, ho, hpe0x0, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step3exception15 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (ho : 0 ≤ o) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hloss, hmcap, ho, hpe1x0, hpeq, hsf, hwr, hyd, hyy1, hzd]

private theorem step3exception16 {o g1 P wp m zz e2 k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : 0 ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hSeq, hcf, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step3exception17 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step3exception18 {a o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 16 ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x1, hg1c2x2, hloss, hmp, hpb0x1, hpe1x0, hpeq, hsc1x1, hsf, hwr]

private theorem step3exception19 {a h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hh, hloss, hmp, hpb1x1, hpe1x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step3exception20 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step3exception21 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, ho, hpe0x0, hpe0x1, hpeq, hsc1x1, hsf, hyd, hyy1]

private theorem step3exception22 {a h o g g1 yd zd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 1 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hcr1x1 : g1 + yd ≤ g + zd) (hdl : 2 * ep ≤ k) (hep1 : 2 * ep - m ≤ 1) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x1 : zd = 0) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb0x0 : th - ep - h ≤ 0) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchgLo, hcr1x0, hcr1x1, hdl, hep1, hff, hg1c2x0, hg1c2x1, hg1c2x2, hloss, hmp, hpb0x0, hpb0x1, hpe1x0, hpeq, hwr, hyd, hyy1]

private theorem step3exception23 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hmp, ho, hpb1x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3exception24 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - R - pb ≤ P) (ho : 0 ≤ o) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hmp, ho, hpb2x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3exception25 {o g g1 yd zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchgLo : g1 - 8 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (ho : 0 ≤ o) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hg1c2x0, hg1c2x2, hloss, ho, hpe0x0, hpeq, hsc1x1, hsf, hwr, hyd, hzd]

private theorem step3exception26 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 1 ≤ a) (hchgLo : g1 - 8 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : 0 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hpe1x0, hpeq, hsf, hwr, hyd, hyy1, hzd]

private theorem transport6415_exception_int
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
    164 * (loss - k) ≤ 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) := by
  by_contra! bad
  have badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (0) + 1 ≤ 164 * (loss - k) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact step3exception0 badI hDeq hSeq hchg hdl hep0 hg1c0x1 hloss hm ho hpeq hsc0x1 hsf hwp
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact step3exception1 badI hDeq hSeq hchg hdl hep0 hff hg1c0x0 hg1c0x1 hh hloss ho hpe0x0 hpe0x1 hpeq hsc1x1 hsf hwp hyy1
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · exact step3exception2 badI hDeq hSeq ha hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hloss hmcap hmp hpb0x1 hpe1x0 hpeq hsc1x1 hsf hwr
        · exact step3exception3 badI hDeq hP hSeq ha hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hh hloss hmp ho hpb1x1 hpe1x0 hpeq hsc1x1 hsf hwr
        · exact step3exception4 badI hDeq hSeq ha hcf hchg hdl hep0 hff hg1c0x0 hg1c0x1 hh hloss hmp hpb2x0 hpb2x1 hpe1x0 hpeq hsf hwp hwr hyy1
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact step3exception5 badI hDeq hP hSeq hcf hchg hdl hep0 hg1c1x2 hloss hm ho hpeq hsc0x1 hsf
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3exception6 badI hDeq hSeq hchg hcr0x0 hdl hep0 hg1c1x2 hloss hpe0x0 hpeq hsc1x0 hsc1x1 hsf hwr hzd
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3exception7 badI hDeq hSeq ha hcf hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hloss hmp hpb0x1 hpe1x0 hpeq hsc1x1 hsf hwr
          · exact step3exception8 badI hDeq hSeq ha hcf hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x1 hg1c1x2 hh hloss hmp hpb1x1 hpe1x0 hpeq hsc1x1 hsf hwr
          · exact step3exception9 badI hDeq hSeq hcf hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hsc1x1 hsf hwr hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3exception10 badI hDeq hSeq hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hloss ho hpe0x0 hpe0x1 hpeq hsc1x1 hsf hyd hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3exception11 badI hDeq hSeq ha hcf hchg hcr1x0 hcr1x1 hdl hep1 hff hg1c1x0 hg1c1x1 hg1c1x2 hloss hmp hpb0x0 hpb0x1 hpe1x0 hpeq hwr hyd hyy1
          · exact step3exception12 badI hDeq hSeq ha hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hloss hmcap hmp hpb1x1 hpe1x0 hpeq hsf hwr hyd hyy1
          · exact step3exception13 badI hDeq hSeq ha hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hloss hmcap hmp hpb2x1 hpe1x0 hpeq hsf hwr hyd hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3exception14 badI hDeq hSeq hchg hcr2x0 hcr2x1 hdl hep0 hg1c1x0 hg1c1x2 hloss ho hpe0x0 hpeq hsc1x1 hsf hwr hyd hzd
        · exact step3exception15 badI hDeq hSeq hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x2 hh hloss hmcap ho hpe1x0 hpeq hsf hwr hyd hyy1 hzd
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact step3exception16 badI hDeq hP hSeq hcf hchgLo hdl hep0 hg1c2x0 hg1c2x2 hloss hm ho hpeq hsc0x1 hsf
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3exception17 badI hDeq hSeq hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3exception18 badI hDeq hSeq ha hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x1 hg1c2x2 hloss hmp hpb0x1 hpe1x0 hpeq hsc1x1 hsf hwr
          · exact step3exception19 badI hDeq hSeq ha hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hh hloss hmp hpb1x1 hpe1x0 hpeq hsc1x1 hsf hwr hzd
          · exact step3exception20 badI hDeq hSeq hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hsc1x1 hsf hwr hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3exception21 badI hDeq hSeq hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss ho hpe0x0 hpe0x1 hpeq hsc1x1 hsf hyd hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3exception22 badI hDeq hSeq ha hcf hchgLo hcr1x0 hcr1x1 hdl hep1 hff hg1c2x0 hg1c2x1 hg1c2x2 hloss hmp hpb0x0 hpb0x1 hpe1x0 hpeq hwr hyd hyy1
          · exact step3exception23 badI hDeq hSeq hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hmcap hmp ho hpb1x1 hpe1x0 hpeq hsf hwr hyd hyy1
          · exact step3exception24 badI hDeq hSeq hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hmcap hmp ho hpb2x1 hpe1x0 hpeq hsf hwr hyd hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3exception25 badI hDeq hSeq hchgLo hcr2x0 hcr2x1 hdl hep0 hg1c2x0 hg1c2x2 hloss ho hpe0x0 hpeq hsc1x1 hsf hwr hyd hzd
        · exact step3exception26 badI hDeq hSeq ha hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hmcap hpe1x0 hpeq hsf hwr hyd hyy1 hzd

private theorem step3three0 {a h o g1 P wp yy zz e2 k loss R fw x sc chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hff : a + h = 2 * o + yy) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step3three1 {a h o g1 wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem step3three2 {a o g g1 P wp m zz e2 th k loss R fw x sc pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hg1c0x0, hg1c0x1, hloss, hmcap, hmp, hpb0x1, hpe1x0, hpeq, hres, hsc1x0, hsf, hwr]

private theorem step3three3 {a h o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hep0, hg1c0x0, hg1c0x1, hh, hloss, hmcap, hmp, hpb1x1, hpe1x0, hpeq, hres, hsc1x0, hsf, hwr]

private theorem step3three4 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hep0, hff, hg1c0x0, hg1c0x1, hh, hloss, hmcap, hmp, hpb2x1, hpe1x0, hpeq, hres, hsf, hwp, hwr, hyy1]

private theorem step3three5 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hmcap : m + 4 ≤ 2 * th) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchg, hcr0x0, hg1c1x2, hloss, hm, hmcap, hpeq, hres, hsc0x1, hsf, hwr, hzd]

private theorem step3three6 {a o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchg, hcr0x0, hep0, hg1c1x2, hloss, hmcap, hpe0x0, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step3three7 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchg, hcr0x0, hg1c1x0, hg1c1x2, hloss, hmcap, hpe1x0, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step3three8 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hloss, hm, hpeq, hsc0x1, hsf, hyd, hyy1]

private theorem step3three9 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hloss, hpe0x0, hpe0x1, hpeq, hsc1x1, hsf, hyd, hyy1]

private theorem step3three10 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb0x0 : th - ep - h ≤ 0) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hcr1x0, hdl, hff, hg1c1x0, hg1c1x2, hh, hloss, hmcap, hmp, hpb0x0, hpb0x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3three11 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hloss, hmcap, hmp, hpb1x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3three12 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hloss, hmcap, hmp, hpb2x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3three13 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hloss, hm, hpeq, hsc0x1, hsf, hyd, hyy1]

private theorem step3three14 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchg, hcr2x0, hcr2x1, hep0, hff, hg1c1x0, hg1c1x2, hh, hloss, hpe0x0, hpeq, hres, hsc1x1, hsf, hwr, hyd, hyy1, hzd]

private theorem step3three15 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hloss, hmcap, hpe1x0, hpeq, hsf, hwr, hyd, hyy1, hzd]

private theorem step3three16 {a h o g1 P wp yy zz e2 k loss R fw x sc chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, hSeq, ha, hcf, hchgLo, hff, hg1c2x0, hg1c2x2, hh, hloss, hpeq, hres, hsc0x1, hsf, hyy1]

private theorem step3three17 {a o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchgLo, hcr0x0, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hpe0x0, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step3three18 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchgLo, hcr0x0, hg1c2x0, hg1c2x2, hloss, hmcap, hpe1x0, hpeq, hres, hsc1x1, hsf, hwr, hzd]

private theorem step3three19 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hpe0x0, hpe0x1, hpeq, hsc1x1, hsf, hyd, hyy1]

private theorem step3three20 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hmp, hpb0x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3three21 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb1x0 : 0 ≤ th - ep - h) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hmp, hpb1x0, hpb1x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3three22 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hmp, hpb2x0, hpb2x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3three23 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchgLo : g1 - 8 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hres : 18 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchgLo, hcr2x0, hcr2x1, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hpe0x0, hpeq, hres, hsc1x1, hsf, hwr, hyd, hyy1, hzd]

private theorem step3three24 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchgLo : g1 - 8 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hpe1x0, hpeq, hsf, hwr, hyd, hyy1, hzd]

private theorem transport6415_three_int
    (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb : ℤ)
    (ha : a = 1) (hh : 2 ≤ h) (ho : 0 ≤ o) (hg : 0 ≤ g) (hg1_0 : 0 ≤ g1)
    (hyd : 0 ≤ yd) (hzd : 0 ≤ zd) (hP : 0 ≤ P) (hwp : 0 ≤ wp) (hm : 0 ≤ m) (hmcap : m + 4 ≤ 2 * th)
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
    164 * (loss - k) ≤ 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) := by
  by_contra! bad
  have badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (-306) + 1 ≤ 164 * (loss - k) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact step3three0 badI hDeq hP hSeq ha hcf hchg hff hg1c0x1 hh hloss hpeq hres hsc0x1 hsf hyy1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact step3three1 badI hDeq hSeq ha hchg hep0 hff hg1c0x0 hg1c0x1 hh hloss hmcap hpe0x1 hpeq hres hsc1x0 hsf hwp hyy1
      · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
        · exact step3three2 badI hDeq hSeq ha hcf hchg hg1c0x0 hg1c0x1 hloss hmcap hmp hpb0x1 hpe1x0 hpeq hres hsc1x0 hsf hwr
        · exact step3three3 badI hDeq hSeq ha hcf hchg hep0 hg1c0x0 hg1c0x1 hh hloss hmcap hmp hpb1x1 hpe1x0 hpeq hres hsc1x0 hsf hwr
        · exact step3three4 badI hDeq hSeq ha hcf hchg hep0 hff hg1c0x0 hg1c0x1 hh hloss hmcap hmp hpb2x1 hpe1x0 hpeq hres hsf hwp hwr hyy1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step3three5 badI hDeq hSeq ha hchg hcr0x0 hg1c1x2 hloss hm hmcap hpeq hres hsc0x1 hsf hwr hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3three6 badI hDeq hSeq ha hchg hcr0x0 hep0 hg1c1x2 hloss hmcap hpe0x0 hpeq hres hsc1x1 hsf hwr hzd
        · exact step3three7 badI hDeq hSeq ha hchg hcr0x0 hg1c1x0 hg1c1x2 hloss hmcap hpe1x0 hpeq hres hsc1x1 hsf hwr hzd
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step3three8 badI hDeq hSeq ha hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hloss hm hpeq hsc0x1 hsf hyd hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3three9 badI hDeq hSeq ha hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hloss hpe0x0 hpe0x1 hpeq hsc1x1 hsf hyd hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3three10 badI hDeq hSeq ha hcf hchg hcr1x0 hdl hff hg1c1x0 hg1c1x2 hh hloss hmcap hmp hpb0x0 hpb0x1 hpe1x0 hpeq hsf hwr hyd hyy1
          · exact step3three11 badI hDeq hSeq ha hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hloss hmcap hmp hpb1x1 hpe1x0 hpeq hsf hwr hyd hyy1
          · exact step3three12 badI hDeq hSeq ha hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hloss hmcap hmp hpb2x1 hpe1x0 hpeq hsf hwr hyd hyy1
    · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
      · exact step3three13 badI hDeq hSeq ha hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x2 hh hloss hm hpeq hsc0x1 hsf hyd hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3three14 badI hDeq hSeq ha hchg hcr2x0 hcr2x1 hep0 hff hg1c1x0 hg1c1x2 hh hloss hpe0x0 hpeq hres hsc1x1 hsf hwr hyd hyy1 hzd
        · exact step3three15 badI hDeq hSeq ha hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x2 hh hloss hmcap hpe1x0 hpeq hsf hwr hyd hyy1 hzd
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact step3three16 badI hDeq hP hSeq ha hcf hchgLo hff hg1c2x0 hg1c2x2 hh hloss hpeq hres hsc0x1 hsf hyy1
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3three17 badI hDeq hSeq ha hchgLo hcr0x0 hep0 hg1c2x0 hg1c2x2 hloss hmcap hpe0x0 hpeq hres hsc1x1 hsf hwr hzd
        · exact step3three18 badI hDeq hSeq ha hchgLo hcr0x0 hg1c2x0 hg1c2x2 hloss hmcap hpe1x0 hpeq hres hsc1x1 hsf hwr hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3three19 badI hDeq hSeq ha hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hpe0x0 hpe0x1 hpeq hsc1x1 hsf hyd hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3three20 badI hDeq hSeq ha hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hmcap hmp hpb0x1 hpe1x0 hpeq hsf hwr hyd hyy1
          · exact step3three21 badI hDeq hSeq ha hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hmp hpb1x0 hpb1x1 hpe1x0 hpeq hsf hwr hyd hyy1
          · exact step3three22 badI hDeq hSeq ha hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hmp hpb2x0 hpb2x1 hpe1x0 hpeq hsf hwr hyd hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3three23 badI hDeq hSeq ha hchgLo hcr2x0 hcr2x1 hep0 hff hg1c2x0 hg1c2x2 hh hloss hpe0x0 hpeq hres hsc1x1 hsf hwr hyd hyy1 hzd
        · exact step3three24 badI hDeq hSeq ha hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hmcap hpe1x0 hpeq hsf hwr hyd hyy1 hzd

private theorem step3one0 {o g1 wp m zz e2 k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : (-1) ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hSeq, hchg, hdl, hep0, hg1c0x1, hloss, hm, ho, hpeq, hsc0x1, hsf, hwp]

private theorem step3one1 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchg, hcr0x0, hdl, hep0, hg1c0x1, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step3one2 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchg, hcr0x0, hdl, hep0, hff, hg, hg1c0x0, hg1c0x1, hh, hloss, hmcap, hpe1x0, hpeq, hsc1x1, hsf, hwr, hyy1, hzd]

private theorem step3one3 {a h o g1 P wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (ho : (-1) ≤ o) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, hSeq, hcf, hchg, hdl, hep0, hff, hg1c0x0, hg1c0x1, hh, hloss, ho, hpe0x0, hpe0x1, hpeq, hsc1x1, hsf, hyy1]

private theorem step3one4 {a o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hmcap, hmp, hpb0x1, hpe1x0, hpeq, hsc1x1, hsf, hwr]

private theorem step3one5 {a h o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (ho : (-1) ≤ o) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hP, hSeq, ha, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hh, hloss, hmp, ho, hpb1x1, hpe1x0, hpeq, hsc1x1, hsf, hwr]

private theorem step3one6 {h o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hmp : g - 1 - R - pb ≤ P) (ho : (-1) ≤ o) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hP, hSeq, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hh, hloss, hm, hmp, ho, hpb2x1, hpeq, hsf, hwr]

private theorem step3one7 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchg, hcr2x1, hdl, hep0, hff, hg, hg1c0x0, hg1c0x1, hh, hloss, hmcap, hpe1x0, hpeq, hsc1x1, hsf, hwr, hyy1, hzd]

private theorem step3one8 {o g1 P wp m zz e2 k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : (-1) ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hSeq, hcf, hchg, hdl, hep0, hg1c1x2, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step3one9 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchg, hcr0x0, hdl, hep0, hg1c1x2, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step3one10 {a o g g1 zd P wp m zz e2 th k kr loss R fw x sc pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hg1c1x0 : g1 = 8) (hg1c1x1 : zd = 0) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hwr : th = o + 2 * g) : False := by
  omega

private theorem step3one11 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdeq : k = 2 * kr) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hres : -10 ≤ a + zz + 4 * sc) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  rcases (show kr ≤ (4) ∨ (5) ≤ kr by omega) with split2|split2
  · rcases (show m ≤ (9) ∨ (10) ≤ m by omega) with split1|split1
    · linarith only [badI, hDeq, hSeq, hcf, hchg, hcr0x0, hdeq, hep0, hg1c1x0, hg1c1x2, hh, hloss, hmcap, hmp, hpb1x1, hpe1x0, hpeq, hres, hsc1x1, hsf, hwr, hzd, split2, split1]
    · linarith only [badI, hDeq, hSeq, hcf, hchg, hcr0x0, hdeq, hep0, hg1c1x0, hg1c1x2, hh, hloss, hmcap, hmp, hpb1x1, hpe1x0, hpeq, hres, hsc1x1, hsf, hwr, hzd, split2, split1]
  · linarith only [badI, hDeq, hSeq, hcf, hchg, hcr0x0, hdeq, hep0, hg1c1x0, hg1c1x2, hh, hloss, hmcap, hmp, hpb1x1, hpe1x0, hpeq, hres, hsc1x1, hsf, hwr, hzd, split2]

private theorem step3one12 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h - 1) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem step3one13 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hloss, hpe0x0, hpe0x1, hpeq, hsc1x1, hsf, hyd, hyy1]

private theorem step3one14 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x0 : th - ep - h - 1 ≤ 0) (hpb0x1 : pb = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hcr1x0, hdl, hff, hg1c1x0, hg1c1x2, hh, hloss, hmcap, hmp, hpb0x0, hpb0x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3one15 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hloss, hmcap, hmp, hpb1x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3one16 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hloss, hmcap, hmp, hpb2x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3one17 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hloss, hpe0x0, hpeq, hsc1x1, hsf, hwr, hyd, hyy1, hzd]

private theorem step3one18 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hloss, hmcap, hpe1x0, hpeq, hsf, hwr, hyd, hyy1, hzd]

private theorem step3one19 {o g1 P wp m zz e2 k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : (-1) ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hSeq, hcf, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step3one20 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step3one21 {o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hmp, hpb0x1, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step3one22 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hmp, hpb1x1, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step3one23 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hcf, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hmp, hpb2x1, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step3one24 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hpe0x0, hpe0x1, hpeq, hsc1x1, hsf, hyd, hyy1]

private theorem step3one25 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x0 : th - ep - h - 1 ≤ 0) (hpb0x1 : pb = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchgLo, hcr1x0, hdl, hff, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hmp, hpb0x0, hpb0x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3one26 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hmp, hpb1x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3one27 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hmp, hpb2x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3one28 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hchgLo : g1 - 8 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hpe0x0, hpeq, hsc1x1, hsf, hwr, hyd, hyy1, hzd]

private theorem step3one29 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hchgLo : g1 - 8 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hpe1x0, hpeq, hsf, hwr, hyd, hyy1, hzd]

private theorem transport6415_one_int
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
    164 * (loss - k) ≤ 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) := by
  by_contra! bad
  have badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (442) + 1 ≤ 164 * (loss - k) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact step3one0 badI hDeq hSeq hchg hdl hep0 hg1c0x1 hloss hm ho hpeq hsc0x1 hsf hwp
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3one1 badI hDeq hSeq hchg hcr0x0 hdl hep0 hg1c0x1 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
        · exact step3one2 badI hDeq hSeq hchg hcr0x0 hdl hep0 hff hg hg1c0x0 hg1c0x1 hh hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hyy1 hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3one3 badI hDeq hP hSeq hcf hchg hdl hep0 hff hg1c0x0 hg1c0x1 hh hloss ho hpe0x0 hpe0x1 hpeq hsc1x1 hsf hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3one4 badI hDeq hSeq ha hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hloss hmcap hmp hpb0x1 hpe1x0 hpeq hsc1x1 hsf hwr
          · exact step3one5 badI hDeq hP hSeq ha hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hh hloss hmp ho hpb1x1 hpe1x0 hpeq hsc1x1 hsf hwr
          · exact step3one6 badI hDeq hP hSeq hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hh hloss hm hmp ho hpb2x1 hpeq hsf hwr
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3one3 badI hDeq hP hSeq hcf hchg hdl hep0 hff hg1c0x0 hg1c0x1 hh hloss ho hpe0x0 hpe0x1 hpeq hsc1x1 hsf hyy1
        · exact step3one7 badI hDeq hSeq hchg hcr2x1 hdl hep0 hff hg hg1c0x0 hg1c0x1 hh hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hyy1 hzd
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact step3one8 badI hDeq hP hSeq hcf hchg hdl hep0 hg1c1x2 hloss hm ho hpeq hsc0x1 hsf
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3one9 badI hDeq hSeq hchg hcr0x0 hdl hep0 hg1c1x2 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3one10 badI hDeq hSeq ha hcf hchg hcr0x0 hdeq hg1c1x0 hg1c1x1 hg1c1x2 hloss hmcap hmp hpb0x1 hpe1x0 hpeq hres hsc1x1 hwr
          · exact step3one11 badI hDeq hSeq hcf hchg hcr0x0 hdeq hep0 hg1c1x0 hg1c1x2 hh hloss hmcap hmp hpb1x1 hpe1x0 hpeq hres hsc1x1 hsf hwr hzd
          · exact step3one12 badI hDeq hSeq hcf hchg hcr0x0 hdl hep0 hg1c1x0 hg1c1x2 hh hloss hmp hpb2x0 hpb2x1 hpeq hsc1x1 hsf hwr hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3one13 badI hDeq hSeq ha hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hloss hpe0x0 hpe0x1 hpeq hsc1x1 hsf hyd hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3one14 badI hDeq hSeq ha hcf hchg hcr1x0 hdl hff hg1c1x0 hg1c1x2 hh hloss hmcap hmp hpb0x0 hpb0x1 hpe1x0 hpeq hsf hwr hyd hyy1
          · exact step3one15 badI hDeq hSeq ha hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hloss hmcap hmp hpb1x1 hpe1x0 hpeq hsf hwr hyd hyy1
          · exact step3one16 badI hDeq hSeq ha hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hloss hmcap hmp hpb2x1 hpe1x0 hpeq hsf hwr hyd hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3one17 badI hDeq hSeq ha hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x2 hh hloss hpe0x0 hpeq hsc1x1 hsf hwr hyd hyy1 hzd
        · exact step3one18 badI hDeq hSeq ha hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x2 hh hloss hmcap hpe1x0 hpeq hsf hwr hyd hyy1 hzd
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact step3one19 badI hDeq hP hSeq hcf hchgLo hdl hep0 hg1c2x0 hg1c2x2 hloss hm ho hpeq hsc0x1 hsf
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3one20 badI hDeq hSeq hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3one21 badI hDeq hSeq hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hmp hpb0x1 hpeq hsc1x1 hsf hwr hzd
          · exact step3one22 badI hDeq hSeq hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hh hloss hmcap hmp hpb1x1 hpeq hsc1x1 hsf hwr hzd
          · exact step3one23 badI hDeq hSeq hcf hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hh hloss hmcap hmp hpb2x1 hpeq hsc1x1 hsf hwr hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3one24 badI hDeq hSeq ha hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hpe0x0 hpe0x1 hpeq hsc1x1 hsf hyd hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3one25 badI hDeq hSeq ha hcf hchgLo hcr1x0 hdl hff hg1c2x0 hg1c2x2 hh hloss hmcap hmp hpb0x0 hpb0x1 hpe1x0 hpeq hsf hwr hyd hyy1
          · exact step3one26 badI hDeq hSeq ha hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hmcap hmp hpb1x1 hpe1x0 hpeq hsf hwr hyd hyy1
          · exact step3one27 badI hDeq hSeq ha hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hmcap hmp hpb2x1 hpe1x0 hpeq hsf hwr hyd hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3one28 badI hDeq hSeq ha hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hpe0x0 hpeq hsc1x1 hsf hwr hyd hyy1 hzd
        · exact step3one29 badI hDeq hSeq ha hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hmcap hpe1x0 hpeq hsf hwr hyd hyy1 hzd

private theorem step3zero0 {o g1 wp m zz e2 k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : (-1) ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) : False := by
  linarith only [badI, hDeq, hSeq, hchg, hdl, hep0, hg1c0x1, hloss, hm, ho, hpeq, hsc0x1, hsf, hwp]

private theorem step3zero1 {a h o g1 P wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (ho : (-1) ≤ o) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hP, hSeq, hcf, hchg, hdl, hep0, hff, hg1c0x0, hg1c0x1, hh, hloss, ho, hpe0x0, hpe0x1, hpeq, hsc1x1, hsf, hyy1]

private theorem step3zero2 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchg, hcr0x0, hdl, hep0, hff, hg, hg1c0x0, hg1c0x1, hh, hloss, hmcap, hpe1x0, hpeq, hsc1x1, hsf, hwr, hyy1, hzd]

private theorem step3zero3 {a o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hloss, hmcap, hmp, hpb0x1, hpe1x0, hpeq, hsc1x1, hsf, hwr]

private theorem step3zero4 {a h o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (ho : (-1) ≤ o) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hP, hSeq, ha, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hh, hloss, hmp, ho, hpb1x1, hpe1x0, hpeq, hsc1x1, hsf, hwr]

private theorem step3zero5 {a h o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (ho : (-1) ≤ o) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  linarith only [badI, hDeq, hP, hSeq, ha, hcf, hchg, hdl, hep0, hg1c0x0, hg1c0x1, hh, hloss, hmp, ho, hpb2x1, hpe1x0, hpeq, hsc1x1, hsf, hwr]

private theorem step3zero6 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchg, hcr2x1, hdl, hep0, hff, hg, hg1c0x0, hg1c0x1, hh, hloss, hmcap, hpe1x0, hpeq, hsc1x1, hsf, hwr, hyy1, hzd]

private theorem step3zero7 {o g1 P wp m zz e2 k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : (-1) ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hSeq, hcf, hchg, hdl, hep0, hg1c1x2, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step3zero8 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchg, hcr0x0, hdl, hep0, hg1c1x2, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step3zero9 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchg, hcr0x0, hdl, hep0, hff, hg, hg1c1x0, hg1c1x2, hh, hloss, hmcap, hpe1x0, hpeq, hsc1x1, hsf, hwr, hyy1, hzd]

private theorem step3zero10 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hloss, hpe0x0, hpe0x1, hpeq, hsc1x1, hsf, hyd, hyy1]

private theorem step3zero11 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hloss, hmcap, hmp, hpb0x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3zero12 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hloss, hmcap, hmp, hpb1x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3zero13 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchg, hcr1x0, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hloss, hmcap, hmp, hpb2x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3zero14 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hP, hSeq, ha, hcf, hchg, hcr2x1, hdl, hep0, hff, hg1c1x2, hh, hloss, hpe0x0, hpeq, hsc1x1, hsf, hwr, hyy1, hzd]

private theorem step3zero15 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchg, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c1x0, hg1c1x2, hh, hloss, hmcap, hpe1x0, hpeq, hsf, hwr, hyd, hyy1, hzd]

private theorem step3zero16 {o g1 P wp m zz e2 k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (ho : (-1) ≤ o) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 2) (hsf : o = 2 * e2 + zz) : False := by
  linarith only [badI, hDeq, hP, hSeq, hcf, hchgLo, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hm, ho, hpeq, hsc0x1, hsf]

private theorem step3zero17 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hchgLo, hcr0x0, hdl, hep0, hg1c2x0, hg1c2x2, hloss, hmcap, hpe0x0, hpeq, hsc1x1, hsf, hwr, hzd]

private theorem step3zero18 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c2x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hcf, hchgLo, hcr0x0, hdl, hep0, hff, hg, hg1c2x2, hh, hloss, hmcap, hmp, hpb0x1, hpe1x0, hpeq, hsc1x1, hsf, hwr, hyy1, hzd]

private theorem step3zero19 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c2x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hcf, hchgLo, hcr0x0, hdl, hep0, hff, hg, hg1c2x2, hh, hloss, hmcap, hmp, hpb1x1, hpe1x0, hpeq, hsc1x1, hsf, hwr, hyy1, hzd]

private theorem step3zero20 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c2x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - 1 - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h - 1) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, hcf, hchgLo, hcr0x0, hdl, hep0, hff, hg, hg1c2x2, hh, hloss, hmp, hpb2x0, hpb2x1, hpe1x0, hpeq, hsc1x1, hsf, hwr, hyy1, hzd]

private theorem step3zero21 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpe0x1 : ep - 1 ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hpe0x0, hpe0x1, hpeq, hsc1x1, hsf, hyd, hyy1]

private theorem step3zero22 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hmp, hpb0x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3zero23 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h - 1) = 0) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hmp, hpb1x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3zero24 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hmp : g - 1 - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h - 1) = 1) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  linarith only [badI, hDeq, hSeq, ha, hcf, hchgLo, hcr1x0, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hmp, hpb2x1, hpe1x0, hpeq, hsf, hwr, hyd, hyy1]

private theorem step3zero25 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hP : 0 ≤ P) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th + 2) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hP, hSeq, ha, hcf, hchgLo, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hpe0x0, hpeq, hsc1x1, hsf, hwr, hyy1, hzd]

private theorem step3zero26 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : 0 ≤ a) (hchgLo : g1 - 8 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hdl : 2 * ep - 2 ≤ k) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : (-1) ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m ≤ 2 * th) (hpe1x0 : th - m - 1 - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  linarith only [badI, hDeq, hSeq, ha, hchgLo, hcr2x0, hcr2x1, hdl, hep0, hff, hg1c2x0, hg1c2x2, hh, hloss, hmcap, hpe1x0, hpeq, hsf, hwr, hyd, hyy1, hzd]

private theorem transport6415_zero_int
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
    164 * (loss - k) ≤ 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) := by
  by_contra! bad
  have badI : 271 * x + 35 * chg + 7 * zz - 157 * sc + (1080) + 1 ≤ 164 * (loss - k) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact step3zero0 badI hDeq hSeq hchg hdl hep0 hg1c0x1 hloss hm ho hpeq hsc0x1 hsf hwp
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact step3zero1 badI hDeq hP hSeq hcf hchg hdl hep0 hff hg1c0x0 hg1c0x1 hh hloss ho hpe0x0 hpe0x1 hpeq hsc1x1 hsf hyy1
      · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
        · exact step3zero2 badI hDeq hSeq hchg hcr0x0 hdl hep0 hff hg hg1c0x0 hg1c0x1 hh hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hyy1 hzd
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3zero3 badI hDeq hSeq ha hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hloss hmcap hmp hpb0x1 hpe1x0 hpeq hsc1x1 hsf hwr
          · exact step3zero4 badI hDeq hP hSeq ha hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hh hloss hmp ho hpb1x1 hpe1x0 hpeq hsc1x1 hsf hwr
          · exact step3zero5 badI hDeq hP hSeq ha hcf hchg hdl hep0 hg1c0x0 hg1c0x1 hh hloss hmp ho hpb2x1 hpe1x0 hpeq hsc1x1 hsf hwr
        · exact step3zero6 badI hDeq hSeq hchg hcr2x1 hdl hep0 hff hg hg1c0x0 hg1c0x1 hh hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hyy1 hzd
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact step3zero7 badI hDeq hP hSeq hcf hchg hdl hep0 hg1c1x2 hloss hm ho hpeq hsc0x1 hsf
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3zero8 badI hDeq hSeq hchg hcr0x0 hdl hep0 hg1c1x2 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
        · exact step3zero9 badI hDeq hSeq hchg hcr0x0 hdl hep0 hff hg hg1c1x0 hg1c1x2 hh hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hyy1 hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3zero10 badI hDeq hSeq ha hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hloss hpe0x0 hpe0x1 hpeq hsc1x1 hsf hyd hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3zero11 badI hDeq hSeq ha hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hloss hmcap hmp hpb0x1 hpe1x0 hpeq hsf hwr hyd hyy1
          · exact step3zero12 badI hDeq hSeq ha hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hloss hmcap hmp hpb1x1 hpe1x0 hpeq hsf hwr hyd hyy1
          · exact step3zero13 badI hDeq hSeq ha hcf hchg hcr1x0 hdl hep0 hff hg1c1x0 hg1c1x2 hh hloss hmcap hmp hpb2x1 hpe1x0 hpeq hsf hwr hyd hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3zero14 badI hDeq hP hSeq ha hcf hchg hcr2x1 hdl hep0 hff hg1c1x2 hh hloss hpe0x0 hpeq hsc1x1 hsf hwr hyy1 hzd
        · exact step3zero15 badI hDeq hSeq ha hchg hcr2x0 hcr2x1 hdl hep0 hff hg1c1x0 hg1c1x2 hh hloss hmcap hpe1x0 hpeq hsf hwr hyd hyy1 hzd
  · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
    · exact step3zero16 badI hDeq hP hSeq hcf hchgLo hdl hep0 hg1c2x0 hg1c2x2 hloss hm ho hpeq hsc0x1 hsf
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3zero17 badI hDeq hSeq hchgLo hcr0x0 hdl hep0 hg1c2x0 hg1c2x2 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3zero18 badI hDeq hSeq hcf hchgLo hcr0x0 hdl hep0 hff hg hg1c2x2 hh hloss hmcap hmp hpb0x1 hpe1x0 hpeq hsc1x1 hsf hwr hyy1 hzd
          · exact step3zero19 badI hDeq hSeq hcf hchgLo hcr0x0 hdl hep0 hff hg hg1c2x2 hh hloss hmcap hmp hpb1x1 hpe1x0 hpeq hsc1x1 hsf hwr hyy1 hzd
          · exact step3zero20 badI hDeq hSeq hcf hchgLo hcr0x0 hdl hep0 hff hg hg1c2x2 hh hloss hmp hpb2x0 hpb2x1 hpe1x0 hpeq hsc1x1 hsf hwr hyy1 hzd
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3zero21 badI hDeq hSeq ha hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hpe0x0 hpe0x1 hpeq hsc1x1 hsf hyd hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact step3zero22 badI hDeq hSeq ha hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hmcap hmp hpb0x1 hpe1x0 hpeq hsf hwr hyd hyy1
          · exact step3zero23 badI hDeq hSeq ha hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hmcap hmp hpb1x1 hpe1x0 hpeq hsf hwr hyd hyy1
          · exact step3zero24 badI hDeq hSeq ha hcf hchgLo hcr1x0 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hmcap hmp hpb2x1 hpe1x0 hpeq hsf hwr hyd hyy1
      · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
        · exact step3zero25 badI hDeq hP hSeq ha hcf hchgLo hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hpe0x0 hpeq hsc1x1 hsf hwr hyy1 hzd
        · exact step3zero26 badI hDeq hSeq ha hchgLo hcr2x0 hcr2x1 hdl hep0 hff hg1c2x0 hg1c2x2 hh hloss hmcap hpe1x0 hpeq hsf hwr hyd hyy1 hzd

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

theorem TerminalPointRows.transport_cost_6415 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (charge : ℤ)
    (chargeNonnegative : 0 ≤ charge) (charge8 : n.secondNumerator - 8 ≤ charge)
    (g1Cases : n.secondNumerator = 0 ∨ n.secondNumerator = 8 ∨ 16 ≤ n.secondNumerator) :
    164 * n.signedCost ≤ 271 * n.terminalDenominator + 35 * charge +
      7 * n.finalSource - 157 * n.resultantDirection + k.transportBonus6415 := by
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
      rw [if_pos (by omega)] at hzz; exact Or.inr (Or.inr ⟨h16, hzd, hzz⟩)
  cases k with
  | exterior =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.transportBonus6415, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := transport6415_exterior_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.transportBonus6415, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := transport6415_high_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.transportBonus6415, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := transport6415_exception_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.transportBonus6415, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := transport6415_three_int
      n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
      n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
      n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
      n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
      n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
      (data.three_leading rfl) (data.three_middle rfl)
      (by simpa [TerminalSiteKind.lowAllowance] using data.source_lower)
      data.first_numerator_nonneg data.second_numerator_nonneg
      data.first_denominator_nonneg data.second_denominator_nonneg
      data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg (data.three_effective_pole_cap rfl)
      data.first_source_simple data.first_factor data.second_factor data.wronskian
      (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
      hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
      data.cross_formula (hcr_of data)
      data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
      (by have := data.three_resultant rfl; omega)
      charge chargeNonnegative charge8 (hg1_node rfl)
    simpa [TerminalPointNumbers.signedCost,sub_eq_add_neg] using hgoal
  | one =>
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.transportBonus6415, mul_one] at hsc hpe hpb ⊢
    have hgoal := transport6415_one_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.transportBonus6415, mul_one] at hsc hpe hpb ⊢
    have hgoal := transport6415_zero_int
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
