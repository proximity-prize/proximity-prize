import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

/-- Marked-site contribution to the combined signed cost and resultant bound. -/
def TerminalSiteKind.transportBonus6415 : TerminalSiteKind → ℤ
  | .three => -24
  | .one => 29
  | .zero => 29
  | _ => 0

private theorem transportLeaf0 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf1 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ h) (u2 : 0 ≤ m) (u3 : 0 ≤ wp) (u4 : 0 ≤ zd) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  omega

private theorem transportLeaf2 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g1) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ o) (u6 : 0 ≤ yd) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  omega

private theorem transportLeaf3 {o g1 P wp zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u4 : P = e2 + 2 * wp) (u5 : fw = wp + (R - g1)) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 0) (u8 : o = 2 * e2 + zz) (u9 : sc = k + R - g1) (u10 : x = e2 + wp) (u11 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11]

private theorem transportLeaf4 {o g g1 P wp zz e2 k loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ o) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - R - pb ≤ P) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : o = 2 * e2 + zz) (u11 : pb = 0) (u12 : sc = k + R - g1) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf5 {h o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf6 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g1) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 0 ≤ th - ep - h) (u6 : 0 ≤ yd) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]

private theorem transportLeaf7 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g + zd ≤ wp) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf8 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ zd) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  omega

private theorem transportLeaf9 {a h o g g1 zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ o) (u6 : 0 ≤ zd) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  omega

private theorem transportLeaf10 {o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 2 * m ≤ th) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : fw = wp + (R - g1)) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 0) (u8 : o = 2 * e2 + zz) (u9 : sc = k + R - g1) (u10 : th = o + 2 * g) (u11 : wp = g + zd) (u12 : x = e2 + wp) (u13 : zz = 1) : False := by
  omega

private theorem transportLeaf11 {o g g1 P wp zz e2 k loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ o) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - R - pb ≤ P) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : o = 2 * e2 + zz) (u11 : pb = 0) (u12 : sc = k + R - g1) (u13 : x = e2 + wp) (u14 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf12 {h o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ h) (u5 : 0 ≤ o) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : th ≤ 2 * m) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf13 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ th - ep - h) (u5 : 0 ≤ zd) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : th ≤ 2 * m) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  omega

private theorem transportLeaf14 {a h o g1 wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ wp) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 1) : False := by
  omega

private theorem transportLeaf15 {a h o g1 P wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 2 * m ≤ th) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  omega

private theorem transportLeaf16 {h o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ o) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  omega

private theorem transportLeaf17 {a h o g g1 zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ o) (u6 : 0 ≤ zd) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g + zd ≤ wp) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  omega

private theorem transportLeaf18 {o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 2 * m ≤ th) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : fw = wp + (R - g1)) (u6 : g + zd ≤ wp) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 0) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th = o + 2 * g) (u12 : x = e2 + wp) (u13 : zz = 1) : False := by
  omega

private theorem transportLeaf19 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ h) (u5 : 0 ≤ th - ep - h) (u6 : 0 ≤ zd) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g + zd ≤ wp) (u13 : g1 = 0) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  omega

private theorem transportLeaf20 {o g g1 zd P wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : P = e2 + 2 * wp) (u7 : ep ≤ th - m) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf21 {o g g1 zd wp zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : fw = wp + (R - g1)) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 0) (u8 : o = 2 * e2 + zz) (u9 : sc = k + R - g1) (u10 : wp = g + zd) (u11 : x = e2 + wp) (u12 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]

private theorem transportLeaf22 {a o g g1 P wp m zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ a) (u1 : 0 ≤ chg) (u2 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u3 : P = e2 + 2 * wp) (u4 : fw = wp + (R - g1)) (u5 : g - R - pb ≤ P) (u6 : g1 = 8) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : pb = 0) (u12 : sc = k + R - g1) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  omega

private theorem transportLeaf23 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ th - ep - h) (u5 : 0 ≤ yy) (u6 : 0 ≤ zd) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = 8) (u14 : loss = -(o + 2 * fw)) (u15 : loss ≤ 2 * m - th) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - a = 2 * R) (u19 : th = o + 2 * g) (u20 : wp = g + zd) (u21 : x = e2 + wp) (u22 : zz = 0) : False := by
  rcases (show g ≤ (2:ℤ) ∨ (3:ℤ) ≤ g by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0]

private theorem transportLeaf24 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ zd) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 8) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  omega

private theorem transportLeaf25 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 = 8) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf26 {o g1 yd wp zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u4 : fw = wp + (R - g1)) (u5 : g1 = 8) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 0) (u8 : o = 2 * e2 + zz) (u9 : sc = k + R - g1) (u10 : wp = g1 + yd) (u11 : x = e2 + wp) (u12 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]

private theorem transportLeaf27 {o g g1 yd P wp zz e2 k loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - R - pb ≤ P) (u8 : g1 = 8) (u9 : loss = -(o + 2 * fw)) (u10 : o = 2 * e2 + zz) (u11 : pb = 0) (u12 : sc = k + R - g1) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf28 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 8) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf29 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf30 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = 8) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf31 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd = g1 + yd) (u9 : g + zd ≤ wp) (u10 : g1 = 8) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf32 {a h o g g1 zd wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ a) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 16 ≤ g1) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g1 - 8 ≤ chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf33 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 16 ≤ g1) (u3 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : g1 - 8 ≤ chg) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf34 {o g g1 zd wp zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ g) (u1 : 0 ≤ o) (u2 : 0 ≤ zd) (u3 : 16 ≤ g1) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : fw = wp + (R - g1)) (u6 : g1 - 8 ≤ chg) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 0) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : wp = g + zd) (u12 : x = e2 + wp) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf35 {o g g1 zd P wp m zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ zd) (u1 : 16 ≤ g1) (u2 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u3 : P = e2 + 2 * wp) (u4 : fw = wp + (R - g1)) (u5 : g - R - pb ≤ P) (u6 : g1 - 8 ≤ chg) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : pb = 0) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf36 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ zd) (u3 : 16 ≤ g1) (u4 : 2 * pb - (th - ep - h) = 0) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 - 8 ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf37 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ zd) (u3 : 16 ≤ g1) (u4 : 2 * pb - (th - ep - h) = 1) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 - 8 ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf38 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ g1) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 - 8 ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf39 {o g1 yd wp zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ o) (u1 : 0 ≤ yd) (u2 : 16 ≤ g1) (u3 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u4 : fw = wp + (R - g1)) (u5 : g1 - 8 ≤ chg) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 0) (u8 : o = 2 * e2 + zz) (u9 : sc = k + R - g1) (u10 : wp = g1 + yd) (u11 : x = e2 + wp) (u12 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]

private theorem transportLeaf40 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ h) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 16 ≤ g1) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 - 8 ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf41 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ g1) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf42 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ g1) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf43 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ g1) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - 8 ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf44 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ h) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 16 ≤ g1) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd = g1 + yd) (u9 : g + zd ≤ wp) (u10 : g1 - 8 ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf45 {a o g g1 zd wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ zd) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : a = 0) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf46 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g1 = 0) (u8 : loss = -(o + 2 * fw)) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf47 {a o g1 yd wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g1) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : a = 0) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : loss = -(o + 2 * fw)) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf48 {o g1 yd wp zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ g1) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : fw = wp + (R - g1)) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 0) (u8 : o = 2 * e2 + zz) (u9 : sc = k + R - g1) (u10 : wp = g1 + yd) (u11 : x = e2 + wp) (u12 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]

private theorem transportLeaf49 {o g g1 yd P wp zz e2 k loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ g) (u2 : 0 ≤ g1) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : loss = -(o + 2 * fw)) (u10 : o = 2 * e2 + zz) (u11 : pb = 0) (u12 : sc = k + R - g1) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf50 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g1) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf51 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ o) (u4 : 0 ≤ yy) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : a = 0) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : zz = 0) : False := by
  omega

private theorem transportLeaf52 {a o g1 P wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : P = e2 + 2 * wp) (u7 : a = 0) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf53 {a o g g1 zd P wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : a = 0) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf54 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 2 * m - th) (u8 : o = 2 * e2 + zz) (u9 : sc = k + R - g1) (u10 : th = o + 2 * g) (u11 : th ≤ 2 * m) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : zz = 1) : False := by
  omega

private theorem transportLeaf55 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u4 : a = 0) (u5 : fw = wp + (R - g1)) (u6 : g1 = 8) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 0) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th - m - a = 2 * R) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf56 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ zd) (u2 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u3 : a = 0) (u4 : fw = wp + (R - g1)) (u5 : g1 = 8) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 2 * m - th) (u8 : m ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th - m - a = 2 * R) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  omega

private theorem transportLeaf57 {a o g1 yd wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : a = 0) (u7 : ep ≤ a + 2 * R) (u8 : fw = wp + (R - g1)) (u9 : g1 = 8) (u10 : loss = -(o + 2 * fw)) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf58 {o g1 yd wp zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u4 : fw = wp + (R - g1)) (u5 : g1 = 8) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 0) (u8 : o = 2 * e2 + zz) (u9 : sc = k + R - g1) (u10 : wp = g1 + yd) (u11 : x = e2 + wp) (u12 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]

private theorem transportLeaf59 {o g g1 yd P wp zz e2 k loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - R - pb ≤ P) (u8 : g1 = 8) (u9 : loss = -(o + 2 * fw)) (u10 : o = 2 * e2 + zz) (u11 : pb = 0) (u12 : sc = k + R - g1) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf60 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 8) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf61 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 8) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf62 {a o g g1 yd zd wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : a = 0) (u7 : ep ≤ a + 2 * R) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf63 {a o g g1 yd zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g + zd = g1 + yd) (u8 : g + zd ≤ wp) (u9 : g1 = 8) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf64 {o g1 P wp zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ o) (u2 : 16 ≤ g1) (u3 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u4 : P = e2 + 2 * wp) (u5 : fw = wp + (R - g1)) (u6 : g1 - 8 ≤ chg) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 0) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : x = e2 + wp) (u12 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]

private theorem transportLeaf65 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 16 ≤ g1) (u3 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : g1 - 8 ≤ chg) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf66 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ zd) (u1 : 16 ≤ g1) (u2 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u3 : a = 0) (u4 : fw = wp + (R - g1)) (u5 : g1 - 8 ≤ chg) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 2 * m - th) (u8 : m ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th - m - a = 2 * R) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  omega

private theorem transportLeaf67 {a o g1 yd wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : a = 0) (u7 : ep ≤ a + 2 * R) (u8 : fw = wp + (R - g1)) (u9 : g1 - 8 ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf68 {o g1 yd wp zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ o) (u1 : 0 ≤ yd) (u2 : 16 ≤ g1) (u3 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u4 : fw = wp + (R - g1)) (u5 : g1 - 8 ≤ chg) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 0) (u8 : o = 2 * e2 + zz) (u9 : sc = k + R - g1) (u10 : wp = g1 + yd) (u11 : x = e2 + wp) (u12 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]

private theorem transportLeaf69 {o g g1 yd P wp zz e2 k loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ g) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 16 ≤ g1) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - R - pb ≤ P) (u8 : g1 - 8 ≤ chg) (u9 : loss = -(o + 2 * fw)) (u10 : o = 2 * e2 + zz) (u11 : pb = 0) (u12 : sc = k + R - g1) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf70 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 - 8 ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf71 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ g1) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf72 {a o g g1 yd zd wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : a = 0) (u7 : ep ≤ a + 2 * R) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf73 {a o g g1 yd zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ o) (u1 : 0 ≤ yd) (u2 : 0 ≤ zd) (u3 : 16 ≤ g1) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g + zd = g1 + yd) (u8 : g + zd ≤ wp) (u9 : g1 - 8 ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf74 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf75 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  omega

private theorem transportLeaf76 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g1) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ yd) (u6 : 1 ≤ a) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  omega

private theorem transportLeaf77 {a o g g1 P wp m zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ g) (u2 : 0 ≤ o) (u3 : 1 ≤ a) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - R - pb ≤ P) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : o = 2 * e2 + zz) (u12 : pb = 0) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf78 {a h o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 1 ≤ a) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf79 {a h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 1 ≤ a) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : zz = 0) : False := by
  omega

private theorem transportLeaf80 {a h o g g1 zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ o) (u6 : 0 ≤ zd) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g + zd ≤ wp) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  omega

private theorem transportLeaf81 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ h) (u2 : 0 ≤ m) (u3 : 0 ≤ wp) (u4 : 0 ≤ zd) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  omega

private theorem transportLeaf82 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 0) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th = o + 2 * g) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : zz = 1) : False := by
  omega

private theorem transportLeaf83 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 1 ≤ a) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : fw = wp + (R - g1)) (u6 : g1 = 8) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 0) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th - m - a = 2 * R) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf84 {a o g g1 zd P wp m zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ chg) (u1 : 1 ≤ a) (u2 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u3 : P = e2 + 2 * wp) (u4 : fw = wp + (R - g1)) (u5 : g - R - pb ≤ P) (u6 : g1 = 8) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : o = 2 * e2 + zz) (u10 : pb = 0) (u11 : sc = k + R - g1) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zd = 0) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf85 {a h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ zd) (u4 : 1 ≤ a) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 8) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  rcases (show x ≤ (2:ℤ) ∨ (3:ℤ) ≤ x by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]

private theorem transportLeaf86 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ zd) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 8) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  omega

private theorem transportLeaf87 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 = 8) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf88 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = 8) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf89 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf90 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf91 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = 8) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf92 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd = g1 + yd) (u9 : g + zd ≤ wp) (u10 : g1 = 8) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf93 {o g g1 zd wp zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ g) (u1 : 0 ≤ o) (u2 : 0 ≤ zd) (u3 : 16 ≤ g1) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : fw = wp + (R - g1)) (u6 : g1 - 8 ≤ chg) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 0) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : wp = g + zd) (u12 : x = e2 + wp) (u13 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf94 {a o g g1 zd P wp m zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : 1 ≤ a) (u1 : 16 ≤ g1) (u2 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u3 : P = e2 + 2 * wp) (u4 : fw = wp + (R - g1)) (u5 : g - R - pb ≤ P) (u6 : g1 - 8 ≤ chg) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : o = 2 * e2 + zz) (u10 : pb = 0) (u11 : sc = k + R - g1) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zd = 0) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf95 {a h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ zd) (u3 : 1 ≤ a) (u4 : 16 ≤ g1) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 - 8 ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf96 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ th - ep - h) (u3 : 0 ≤ zd) (u4 : 16 ≤ g1) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 - 8 ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  omega

private theorem transportLeaf97 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ g1) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 - 8 ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf98 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ h) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 16 ≤ g1) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 - 8 ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf99 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf100 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ g1) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf101 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ g1) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - 8 ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf102 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ h) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 16 ≤ g1) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd = g1 + yd) (u9 : g + zd ≤ wp) (u10 : g1 - 8 ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf103 {a h o g g1 zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ m) (u4 : 0 ≤ zd) (u5 : 2 ≤ h) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf104 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ g) (u2 : 0 ≤ zd) (u3 : 2 ≤ h) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : a + h = 2 * o + yy) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf105 {a h o g1 wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ wp) (u5 : 2 ≤ h) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf106 {o g1 wp zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ o) (u2 : 0 ≤ wp) (u3 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u4 : fw = wp + (R - g1)) (u5 : loss = -(o + 2 * fw)) (u6 : loss ≤ 0) (u7 : o = 2 * e2 + zz) (u8 : sc = k + R - g1) (u9 : x = e2 + wp) (u10 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10]

private theorem transportLeaf107 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ wp) (u2 : 2 ≤ h) (u3 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u4 : P = e2 + 2 * wp) (u5 : a + h = 2 * o + yy) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf108 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ o) (u4 : 0 ≤ th - ep - h) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 2 ≤ h) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf109 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ o) (u4 : 0 ≤ th - ep - h) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 2 ≤ h) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf110 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ g) (u2 : 0 ≤ zd) (u3 : 2 ≤ h) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : a + h = 2 * o + yy) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : g + zd ≤ wp) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf111 {a h o g1 P wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ chg) (u2 : 2 ≤ h) (u3 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u4 : P = e2 + 2 * wp) (u5 : a + h = 2 * o + yy) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : x = e2 + wp) (u13 : yy ≤ 1) (u14 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf112 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ zd) (u4 : 2 ≤ h) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : ep ≤ th - m) (u10 : fw = wp + (R - g1)) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf113 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u4 : a = 1) (u5 : fw = wp + (R - g1)) (u6 : g1 = 8) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 0) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th - m - a = 2 * R) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf114 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ zd) (u2 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u3 : a = 1) (u4 : fw = wp + (R - g1)) (u5 : g1 = 8) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 2 * m - th) (u8 : m ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th - m - a = 2 * R) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  omega

private theorem transportLeaf115 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 2 ≤ h) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : a + h = 2 * o + yy) (u7 : a = 1) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 = 8) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf116 {a h o g1 wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ wp) (u2 : 2 ≤ h) (u3 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u4 : a + h = 2 * o + yy) (u5 : a = 1) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 0) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : x = e2 + wp) (u12 : yy ≤ 1) (u13 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf117 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 2 ≤ h) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 = 8) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf118 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ yd) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 2 ≤ h) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 8) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf119 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 2 ≤ h) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf120 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 ≤ h) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = 8) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf121 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 2 ≤ h) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd = g1 + yd) (u9 : g + zd ≤ wp) (u10 : g1 = 8) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf122 {o g g1 zd P wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 16 ≤ g1) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : P = e2 + 2 * wp) (u7 : ep ≤ th - m) (u8 : fw = wp + (R - g1)) (u9 : g1 - 8 ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf123 {a o g g1 zd P wp m zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : 16 ≤ g1) (u1 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u2 : P = e2 + 2 * wp) (u3 : a = 1) (u4 : fw = wp + (R - g1)) (u5 : g - R - pb ≤ P) (u6 : g1 - 8 ≤ chg) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : o = 2 * e2 + zz) (u10 : pb = 0) (u11 : sc = k + R - g1) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zd = 0) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf124 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ th - ep - h) (u3 : 0 ≤ zd) (u4 : 2 * pb - (th - ep - h) = 0) (u5 : 2 ≤ h) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf125 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ th - ep - h) (u2 : 0 ≤ zd) (u3 : 16 ≤ g1) (u4 : 2 * pb - (th - ep - h) = 1) (u5 : 2 ≤ h) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 - 8 ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf126 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 2 ≤ h) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 - 8 ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf127 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ o) (u1 : 0 ≤ yd) (u2 : 16 ≤ g1) (u3 : 2 ≤ h) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g - R - pb ≤ P) (u9 : g1 - 8 ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf128 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ th - ep - h) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 2 ≤ h) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - 8 ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf129 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 2 ≤ h) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf130 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 2 ≤ h) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - 8 ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf131 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ o) (u1 : 0 ≤ yd) (u2 : 0 ≤ zd) (u3 : 16 ≤ g1) (u4 : 2 ≤ h) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd = g1 + yd) (u9 : g + zd ≤ wp) (u10 : g1 - 8 ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf132 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf133 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ m) (u4 : 0 ≤ zd) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th - m - 1 - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf134 {a h o g1 wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 0 ≤ m) (u5 : 0 ≤ wp) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf135 {a h o g1 wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ a) (u2 : 0 ≤ chg) (u3 : 0 ≤ wp) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u5 : a + h = 2 * o + yy) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : x = e2 + wp) (u12 : yy ≤ 1) (u13 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf136 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ chg) (u3 : 0 ≤ wp) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g - 1 - R - pb ≤ P) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf137 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ P) (u4 : 0 ≤ chg) (u5 : 2 * pb - (th - ep - h - 1) = 0) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf138 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ P) (u4 : 0 ≤ chg) (u5 : 2 * pb - (th - ep - h - 1) = 1) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf139 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf140 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ zd) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf141 {a h o g1 P wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ P) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : x = e2 + wp) (u13 : yy ≤ 1) (u14 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf142 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 2 * m - th + 2) (u8 : m ≤ 2 * th) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th = o + 2 * g) (u12 : wp = g + zd) (u13 : x = e2 + wp) (u14 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf143 {o g g1 zd P wp m zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ zd) (u2 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u3 : P = e2 + 2 * wp) (u4 : fw = wp + (R - g1)) (u5 : g - 1 - R - pb ≤ P) (u6 : g1 = 8) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th + 2) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : pb = 0) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf144 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ zd) (u4 : 2 * pb - (th - ep - h - 1) = 0) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - 1 - R - pb ≤ P) (u9 : g1 = 8) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th + 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf145 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ zd) (u4 : 2 * pb - (th - ep - h - 1) = 1) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - 1 - R - pb ≤ P) (u9 : g1 = 8) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th + 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf146 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 0 ≤ m) (u5 : 0 ≤ yd) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 = 8) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf147 {o g1 yd wp zz e2 k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ o) (u1 : 0 ≤ chg) (u2 : 0 ≤ yd) (u3 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u4 : fw = wp + (R - g1)) (u5 : g1 = 8) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 2) (u8 : o = 2 * e2 + zz) (u9 : sc = k + R - g1) (u10 : wp = g1 + yd) (u11 : x = e2 + wp) (u12 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]

private theorem transportLeaf148 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ chg) (u3 : 0 ≤ yd) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g - 1 - R - pb ≤ P) (u9 : g1 = 8) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf149 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 2 * pb - (th - ep - h - 1) = 0) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf150 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ m) (u5 : 0 ≤ yd) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf151 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ m) (u5 : 0 ≤ yd) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = 8) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf152 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ chg) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd = g1 + yd) (u9 : g + zd ≤ wp) (u10 : g1 = 8) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf153 {o g g1 zd wp zz e2 k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ o) (u1 : 0 ≤ g) (u2 : 0 ≤ zd) (u3 : 16 ≤ g1) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u5 : fw = wp + (R - g1)) (u6 : g1 - 8 ≤ chg) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : wp = g + zd) (u12 : x = e2 + wp) (u13 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]

private theorem transportLeaf154 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 16 ≤ g1) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u6 : a + h = 2 * o + yy) (u7 : ep - 1 ≤ a + 2 * R) (u8 : fw = wp + (R - g1)) (u9 : g1 - 8 ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th + 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf155 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ a) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 16 ≤ g1) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u5 : fw = wp + (R - g1)) (u6 : g1 - 8 ≤ chg) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th - m - 1 - a = 2 * R) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf156 {o g g1 zd P wp m zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ zd) (u1 : 16 ≤ g1) (u2 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u3 : P = e2 + 2 * wp) (u4 : fw = wp + (R - g1)) (u5 : g - 1 - R - pb ≤ P) (u6 : g1 - 8 ≤ chg) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th + 2) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : pb = 0) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf157 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ zd) (u3 : 16 ≤ g1) (u4 : 2 * pb - (th - ep - h - 1) = 0) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u6 : P = e2 + 2 * wp) (u7 : fw = wp + (R - g1)) (u8 : g - 1 - R - pb ≤ P) (u9 : g1 - 8 ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2 * m - th + 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf158 {a h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ zd) (u4 : 16 ≤ g1) (u5 : 2 * pb - (th - ep - h - 1) = 1) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - 1 - R - pb ≤ P) (u10 : g1 - 8 ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf159 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ m) (u4 : 0 ≤ yd) (u5 : 16 ≤ g1) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 - 8 ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf160 {o g1 yd wp zz e2 k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ o) (u1 : 0 ≤ yd) (u2 : 16 ≤ g1) (u3 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u4 : fw = wp + (R - g1)) (u5 : g1 - 8 ≤ chg) (u6 : loss = -(o + 2 * fw)) (u7 : loss ≤ 2) (u8 : o = 2 * e2 + zz) (u9 : sc = k + R - g1) (u10 : wp = g1 + yd) (u11 : x = e2 + wp) (u12 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]

private theorem transportLeaf161 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ yd) (u3 : 16 ≤ g1) (u4 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g - 1 - R - pb ≤ P) (u9 : g1 - 8 ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf162 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 2 * pb - (th - ep - h - 1) = 0) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf163 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ m) (u4 : 0 ≤ yd) (u5 : 16 ≤ g1) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf164 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ m) (u4 : 0 ≤ yd) (u5 : 16 ≤ g1) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - 8 ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf165 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 16 ≤ g1) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g + zd = g1 + yd) (u9 : g + zd ≤ wp) (u10 : g1 - 8 ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf166 {o g1 wp zz e2 k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ o) (u1 : 0 ≤ chg) (u2 : 0 ≤ wp) (u3 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u4 : fw = wp + (R - g1)) (u5 : loss = -(o + 2 * fw)) (u6 : loss ≤ 2) (u7 : o = 2 * e2 + zz) (u8 : sc = k + R - g1) (u9 : x = e2 + wp) (u10 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10]

private theorem transportLeaf167 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ chg) (u5 : 2 * pb - (th - ep - h - 1) = 0) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf168 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ chg) (u5 : 2 * pb - (th - ep - h - 1) = 1) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf169 {a h o g g1 zd wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ a) (u2 : 0 ≤ g) (u3 : 0 ≤ zd) (u4 : 16 ≤ g1) (u5 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u6 : a + h = 2 * o + yy) (u7 : fw = wp + (R - g1)) (u8 : g1 - 8 ≤ chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf170 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 16 ≤ g1) (u3 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u4 : ep ≤ th - m) (u5 : fw = wp + (R - g1)) (u6 : g1 - 8 ≤ chg) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th + 2) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf171 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ m) (u4 : 0 ≤ yd) (u5 : 16 ≤ g1) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 - 8 ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf172 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ m) (u4 : 0 ≤ yd) (u5 : 16 ≤ g1) (u6 : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep - 1 ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - 8 ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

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
    12 * (loss - k) ≤ 21 * x + 2 * chg + zz - 12 * sc + 0 := by
  by_contra! bad
  have badI : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf0 hep0 hchg hg hh hm hzd badI hff hpe0x1 hpeq hg1c0x0 hloss hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c0x1
      · exact transportLeaf1 hchg hh hm hwp hzd badI hff hpeq hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf2 hep0 hchg hg1_0 hh hm ho hyd badI hff hpe0x1 hpeq hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf3 hP hchg ho badI hcf hpeq hloss hsc0x1 hsf hSeq hDeq hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf4 hP hchg hg ho badI hcf hpeq hmp hg1c0x0 hloss hsf hpb0x1 hSeq hDeq hg1c0x1
          · exact transportLeaf5 hep0 hP hchg hh ho hpb1x1 badI hcf hpeq hmp hg1c0x0 hloss hsc1x1 hmcap hSeq hwr hDeq hg1c0x1
          · exact transportLeaf6 hep0 hchg hg1_0 hh ho hpb2x0 hyd hpb2x1 badI hcf hpeq hmp hloss hsc1x1 hsf hSeq hwr hcr1x0 hDeq hg1c0x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf7 hep0 hchg hg hh hm hzd badI hff hpe0x1 hpe0x0 hpeq hcr2x1 hg1c0x0 hloss hsf hSeq hwr hDeq hyy1 hg1c0x1
      · exact transportLeaf8 hchg hg hh hm hzd badI hff hpeq hcr2x1 hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf9 hep0 hchg hg hh hm ho hzd badI hff hpe0x1 hpeq hg1c1x0 hloss hsf hSeq hcr0x0 hDeq hyy1 hg1c1x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf10 hchg hm hzd hsc0x0 badI hpeq hloss hsc0x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf11 hP hchg hg ho badI hcf hpeq hmp hg1c1x0 hloss hsf hpb0x1 hSeq hDeq hg1c1x1
          · exact transportLeaf12 hep0 hP hchg hg hh ho hpb1x1 badI hcf hpeq hmp hg1c1x0 hloss hsf hSeq hwr hsc1x0 hDeq hg1c1x1
          · exact transportLeaf13 hep0 hchg hg hh hpb2x0 hzd hpb2x1 badI hff hpeq hg1c1x0 hloss hsf hSeq hpe1x0 hwr hsc1x0 hcr0x0 hDeq hyy1 hg1c1x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf14 hep0 hchg hh hm ho hwp badI hff hpe0x1 hpeq hg1c1x0 hloss hsf hSeq hDeq hyy1 hg1c1x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf15 hP hchg hh hm hsc0x0 badI hcf hff hpeq hg1c1x0 hloss hsc0x1 hsf hSeq hpe1x0 hDeq hyy1 hg1c1x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf11 hP hchg hg ho badI hcf hpeq hmp hg1c1x0 hloss hsf hpb0x1 hSeq hDeq hg1c1x1
          · exact transportLeaf12 hep0 hP hchg hg hh ho hpb1x1 badI hcf hpeq hmp hg1c1x0 hloss hsf hSeq hwr hsc1x0 hDeq hg1c1x1
          · exact transportLeaf16 hep0 hP hchg hh hm ho hpb2x1 badI hcf hpeq hmp hg1c1x0 hloss hsf hSeq hwr hDeq hg1c1x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf17 hep0 hchg hg hh hm ho hzd badI hff hpe0x1 hpeq hcr2x1 hg1c1x0 hloss hsf hSeq hDeq hyy1 hg1c1x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf18 hchg hm hzd hsc0x0 badI hpeq hcr2x1 hloss hsc0x1 hsf hSeq hwr hDeq hg1c1x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf11 hP hchg hg ho badI hcf hpeq hmp hg1c1x0 hloss hsf hpb0x1 hSeq hDeq hg1c1x1
          · exact transportLeaf12 hep0 hP hchg hg hh ho hpb1x1 badI hcf hpeq hmp hg1c1x0 hloss hsf hSeq hwr hsc1x0 hDeq hg1c1x1
          · exact transportLeaf19 hep0 hP hchg hg hh hpb2x0 hzd hpb2x1 badI hcf hff hpeq hcr2x1 hg1c1x0 hloss hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c1x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf3 hP hchg ho badI hcf hpeq hloss hsc0x1 hsf hSeq hDeq hg1c2x2
        · exact transportLeaf20 hep0 hP hchg ho hzd badI hcf hpe0x0 hpeq hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf21 hchg hg ho hzd badI hpeq hloss hsc0x1 hsf hSeq hcr0x0 hDeq hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf22 ha hchg badI hcf hpeq hmp hg1c2x0 hloss hsc1x1 hmcap hsf hpb0x1 hSeq hpe1x0 hwr hDeq hg1c2x2
          · exact transportLeaf23 hep0 hchg hh ho hpb1x0 hyy0 hzd hpb1x1 badI hcf hff hpeq hmp hg1c2x0 hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf24 hep0 hchg hh hpb2x0 hzd hpb2x1 badI hcf hpeq hmp hg1c2x0 hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hg1c2x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf25 hep0 hchg hh hm ho hyd badI hff hpe0x1 hpeq hg1c2x0 hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf26 hchg ho hyd badI hpeq hg1c2x0 hloss hsc0x1 hsf hSeq hcr1x0 hDeq hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf27 hchg hg ho hyd badI hcf hpeq hmp hg1c2x0 hloss hsf hpb0x1 hSeq hcr1x0 hDeq hg1c2x2
          · exact transportLeaf28 hep0 hchg hh ho hyd hpb1x1 badI hcf hpeq hmp hg1c2x0 hloss hsc1x1 hmcap hsf hSeq hwr hcr1x0 hDeq hg1c2x2
          · exact transportLeaf29 hep0 hchg hg hh ho hyd hpb2x1 badI hcf hpeq hmp hg1c2x0 hloss hsc1x1 hsf hSeq hwr hcr1x0 hDeq hg1c2x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf30 hep0 hchg hh hm ho hyd badI hff hpe0x1 hpeq hcr2x0 hcr2x1 hg1c2x0 hloss hsf hSeq hDeq hyy1 hg1c2x2
      · exact transportLeaf31 hchg hh ho hyd hzd badI hff hpeq hcr2x0 hcr2x1 hg1c2x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c2x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf32 ha hg hh hzd hg1c3x0 badI hff hpeq hchgLo hloss hsc0x1 hsf hSeq hcr0x0 hDeq hyy1 hg1c3x2
        · exact transportLeaf33 hep0 hzd hg1c3x0 badI hpe0x0 hpeq hchgLo hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c3x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf34 hg ho hzd hg1c3x0 badI hpeq hchgLo hloss hsc0x1 hsf hSeq hcr0x0 hDeq hg1c3x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf35 hzd hg1c3x0 badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hpb0x1 hSeq hwr hcr0x0 hDeq hg1c3x2
          · exact transportLeaf36 hep0 hh hzd hg1c3x0 hpb1x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c3x2
          · exact transportLeaf37 hep0 hh hzd hg1c3x0 hpb2x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c3x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf38 hep0 hh hm ho hyd hg1c3x0 badI hff hpe0x1 hpeq hchgLo hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c3x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf39 ho hyd hg1c3x0 badI hpeq hchgLo hloss hsc0x1 hsf hSeq hcr1x0 hDeq hg1c3x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf40 hh ho hyd hg1c3x0 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c3x2
          · exact transportLeaf41 hep0 hh hm ho hyd hg1c3x0 hpb1x1 badI hcf hpeq hmp hchgLo hloss hsf hSeq hwr hcr1x0 hDeq hg1c3x2
          · exact transportLeaf42 hep0 hh hm ho hyd hg1c3x0 hpb2x1 badI hcf hpeq hmp hchgLo hloss hsf hSeq hwr hcr1x0 hDeq hg1c3x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf43 hep0 hh hm ho hyd hg1c3x0 badI hff hpe0x1 hpeq hcr2x0 hcr2x1 hchgLo hloss hsf hSeq hDeq hyy1 hg1c3x2
      · exact transportLeaf44 hh ho hyd hzd hg1c3x0 badI hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c3x2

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
    12 * (loss - k) ≤ 21 * x + 2 * chg + zz - 12 * sc + 0 := by
  by_contra! bad
  have badI : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf45 hep0 hchg hg hm ho hzd badI ha hpe0x1 hpeq hg1c0x0 hloss hsf hSeq hcr0x0 hDeq hg1c0x1
      · exact transportLeaf46 hchg hg ho hzd badI ha hpeq hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c0x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf47 hep0 hchg hg1_0 hm ho hyd badI ha hpe0x1 hpeq hloss hsf hSeq hcr1x0 hDeq hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf48 hchg hg1_0 ho hyd badI hpeq hloss hsc0x1 hsf hSeq hcr1x0 hDeq hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf49 hchg hg hg1_0 ho hyd badI hcf hpeq hmp hloss hsf hpb0x1 hSeq hcr1x0 hDeq hg1c0x1
          · exact transportLeaf50 hep0 hchg hg1_0 hh ho hyd hpb1x1 badI hcf hpeq hmp hloss hsc1x1 hmcap hsf hSeq hwr hcr1x0 hDeq hg1c0x1
          · exact transportLeaf51 hep0 hP hchg ho hyy0 hpb2x1 badI hcf hff ha hpeq hmp hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hg1c0x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf52 hep0 hP hchg hm ho badI hcf ha hpe0x1 hpeq hg1c0x0 hloss hsf hSeq hDeq hg1c0x1
      · exact transportLeaf53 hP hchg ho hzd badI hcf ha hpeq hcr2x1 hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf10 hchg hm hzd hsc0x0 badI hpeq hloss hsc0x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x2
        · exact transportLeaf54 hep0 hchg hzd badI hpe0x0 hpeq hloss hsc1x1 hsf hSeq hwr hsc1x0 hcr0x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf55 hchg hm hzd badI ha hpeq hg1c1x0 hloss hsc0x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
        · exact transportLeaf56 hchg hzd badI ha hpeq hg1c1x0 hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf57 hep0 hchg hm ho hyd badI ha hpe0x1 hpeq hg1c1x0 hloss hsf hSeq hcr1x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf58 hchg ho hyd badI hpeq hg1c1x0 hloss hsc0x1 hsf hSeq hcr1x0 hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf59 hchg hg ho hyd badI hcf hpeq hmp hg1c1x0 hloss hsf hpb0x1 hSeq hcr1x0 hDeq hg1c1x2
          · exact transportLeaf60 hep0 hchg hh ho hyd hpb1x1 badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hmcap hsf hSeq hwr hcr1x0 hDeq hg1c1x2
          · exact transportLeaf61 hep0 hchg hh ho hyd hpb2x1 badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hmcap hsf hSeq hwr hcr1x0 hDeq hg1c1x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf62 hep0 hchg hm ho hyd badI ha hpe0x1 hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsf hSeq hDeq hg1c1x2
      · exact transportLeaf63 hchg ho hyd hzd badI ha hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf64 hP ho hg1c2x0 badI hcf hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hg1c2x2
        · exact transportLeaf65 hep0 hzd hg1c2x0 badI hpe0x0 hpeq hchgLo hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf64 hP ho hg1c2x0 badI hcf hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hg1c2x2
        · exact transportLeaf66 hzd hg1c2x0 badI ha hpeq hchgLo hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf67 hep0 hm ho hyd hg1c2x0 badI ha hpe0x1 hpeq hchgLo hloss hsf hSeq hcr1x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf68 ho hyd hg1c2x0 badI hpeq hchgLo hloss hsc0x1 hsf hSeq hcr1x0 hDeq hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf69 hg ho hyd hg1c2x0 badI hcf hpeq hmp hchgLo hloss hsf hpb0x1 hSeq hcr1x0 hDeq hg1c2x2
          · exact transportLeaf70 hep0 hh ho hyd hg1c2x0 hpb1x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hSeq hwr hcr1x0 hDeq hg1c2x2
          · exact transportLeaf71 hep0 hg hh ho hyd hg1c2x0 hpb2x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hSeq hwr hcr1x0 hDeq hg1c2x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf72 hep0 hm ho hyd hg1c2x0 badI ha hpe0x1 hpeq hcr2x0 hcr2x1 hchgLo hloss hsf hSeq hDeq hg1c2x2
      · exact transportLeaf73 ho hyd hzd hg1c2x0 badI ha hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hDeq hg1c2x2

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
    12 * (loss - k) ≤ 21 * x + 2 * chg + zz - 12 * sc + 0 := by
  by_contra! bad
  have badI : 21 * x + 2 * chg + zz - 12 * sc + 0 + 1 ≤ 12 * (loss - k) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf74 hep0 hchg hg hh hm hzd badI hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c0x1
      · exact transportLeaf75 hchg hg hh ho hzd badI hff hpeq hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf76 hep0 hchg hg1_0 hh hm hyd ha badI hff hpe0x1 hpeq hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf48 hchg hg1_0 ho hyd badI hpeq hloss hsc0x1 hsf hSeq hcr1x0 hDeq hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf77 hchg hg ho ha badI hcf hpeq hmp hg1c0x0 hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hDeq
          · exact transportLeaf78 hep0 hP hchg hh ho ha hpb1x1 badI hcf hpeq hmp hg1c0x0 hloss hsc1x1 hsf hSeq hpe1x0 hwr hDeq hg1c0x1
          · exact transportLeaf79 hep0 hchg hh ho hyd ha hpb2x1 badI hcf hpeq hmp hg1c0x0 hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr1x0 hDeq hg1c0x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf80 hep0 hchg hg hh hm ho hzd badI hff hpe0x1 hpeq hcr2x1 hg1c0x0 hloss hsf hSeq hDeq hyy1 hg1c0x1
      · exact transportLeaf81 hchg hh hm hwp hzd badI hff hpeq hcr2x1 hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf82 hep0 hchg hm hzd badI hpe0x0 hpeq hloss hsc0x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x2
        · exact transportLeaf54 hep0 hchg hzd badI hpe0x0 hpeq hloss hsc1x1 hsf hSeq hwr hsc1x0 hcr0x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf83 hchg hm hzd ha badI hpeq hg1c1x0 hloss hsc0x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf84 hchg ha badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
          · exact transportLeaf85 hep0 hchg hh hzd ha hpb1x1 badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
          · exact transportLeaf86 hep0 hchg hh hpb2x0 hzd hpb2x1 badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf87 hep0 hchg hh hm ho hyd badI hff hpe0x1 hpeq hg1c1x0 hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf58 hchg ho hyd badI hpeq hg1c1x0 hloss hsc0x1 hsf hSeq hcr1x0 hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf88 hchg hh ho hyd badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf89 hep0 hchg hh ho hyd hpb1x1 badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf90 hep0 hchg hh hm ho hyd hpb2x1 badI hcf hpeq hmp hg1c1x0 hloss hsf hSeq hwr hcr1x0 hDeq hg1c1x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf91 hep0 hchg hh hm ho hyd badI hff hpe0x1 hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsf hSeq hDeq hyy1 hg1c1x2
      · exact transportLeaf92 hchg hh ho hyd hzd badI hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf64 hP ho hg1c2x0 badI hcf hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hg1c2x2
        · exact transportLeaf65 hep0 hzd hg1c2x0 badI hpe0x0 hpeq hchgLo hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf93 hg ho hzd hg1c2x0 badI hpeq hchgLo hloss hsc0x1 hsf hSeq hcr0x0 hDeq hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf94 ha hg1c2x0 badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
          · exact transportLeaf95 hep0 hh hzd ha hg1c2x0 hpb1x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf96 hep0 hh hpb2x0 hzd hg1c2x0 hpb2x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hg1c2x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf97 hep0 hh hm ho hyd hg1c2x0 badI hff hpe0x1 hpeq hchgLo hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf68 ho hyd hg1c2x0 badI hpeq hchgLo hloss hsc0x1 hsf hSeq hcr1x0 hDeq hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf98 hh ho hyd hg1c2x0 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf99 hep0 hh ho hyd hg1c2x0 hpb1x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf100 hep0 hh hm ho hyd hg1c2x0 hpb2x1 badI hcf hpeq hmp hchgLo hloss hsf hSeq hwr hcr1x0 hDeq hg1c2x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf101 hep0 hh hm ho hyd hg1c2x0 badI hff hpe0x1 hpeq hcr2x0 hcr2x1 hchgLo hloss hsf hSeq hDeq hyy1 hg1c2x2
      · exact transportLeaf102 hh ho hyd hzd hg1c2x0 badI hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c2x2

private theorem boostLeaf0 {a h o g1 wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem boostLeaf1 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem boostLeaf2 {a h o g1 wp m yy zz e2 th k loss R fw x sc chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hff : a + h = 2 * o + yy) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc0x0 : 2 * m ≤ th) (hsf : o = 2 * e2 + zz) (hwp : 0 ≤ wp) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem boostLeaf3 {a o g g1 P wp m zz e2 th k loss R fw x sc pb chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  omega

private theorem boostLeaf4 {a h o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hep0 : 0 ≤ 2 * ep - m) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x0 : th ≤ 2 * m) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) : False := by
  omega

private theorem boostLeaf5 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1_0 : 0 ≤ g1) (hg1c0x1 : zz = 0) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hmp : g - R - pb ≤ P) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem boostLeaf6 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hcr2x1 : g + zd ≤ wp) (hg1c0x0 : g1 = 0) (hg1c0x1 : zz = 0) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem boostLeaf7 {o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hmcap : m + 4 ≤ 2 * th) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem boostLeaf8 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hep0 : 0 ≤ 2 * ep - m) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem boostLeaf9 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem boostLeaf10 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem boostLeaf11 {a o g g1 zd wp m zz e2 th k loss R x sc chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hm : 0 ≤ m) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem boostLeaf12 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hcr0x0 : wp = g + zd) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem boostLeaf13 {a h o g1 yd wp yy zz e2 k loss R fw x sc chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem boostLeaf14 {a h o g g1 yd P wp yy zz e2 k loss R fw x sc pb chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem boostLeaf15 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb1x0 : 0 ≤ th - ep - h) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem boostLeaf16 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchg : 0 ≤ chg) (hcr1x0 : wp = g1 + yd) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem boostLeaf17 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchg : 0 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hff : a + h = 2 * o + yy) (hg1c1x0 : g1 = 8) (hg1c1x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  omega

private theorem boostLeaf18 {o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hmcap : m + 4 ≤ 2 * th) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem boostLeaf19 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hep0 : 0 ≤ 2 * ep - m) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe0x0 : ep ≤ th - m) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem boostLeaf20 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem boostLeaf21 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchgLo : g1 - 8 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hm : 0 ≤ m) (hpe0x1 : ep ≤ a + 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem boostLeaf22 {a o g g1 zd wp m zz e2 th k loss R x sc chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hm : 0 ≤ m) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem boostLeaf23 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchgLo : g1 - 8 ≤ chg) (hcr0x0 : wp = g + zd) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsc1x1 : loss ≤ 2 * m - th) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hzd : 0 ≤ zd) : False := by
  omega

private theorem boostLeaf24 {a h o g1 yd wp yy zz e2 k loss R fw x sc chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hpeq : fw = wp + (R - g1)) (hsc0x1 : loss ≤ 0) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem boostLeaf25 {a h o g g1 yd P wp yy zz e2 k loss R fw x sc pb chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hff : a + h = 2 * o + yy) (hg : 0 ≤ g) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb0x1 : pb = 0) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem boostLeaf26 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb1x0 : 0 ≤ th - ep - h) (hpb1x1 : 2 * pb - (th - ep - h) = 0) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem boostLeaf27 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hcf : P = e2 + 2 * wp) (hchgLo : g1 - 8 ≤ chg) (hcr1x0 : wp = g1 + yd) (hep0 : 0 ≤ 2 * ep - m) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmp : g - R - pb ≤ P) (hpb2x0 : 0 ≤ th - ep - h) (hpb2x1 : 2 * pb - (th - ep - h) = 1) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) : False := by
  omega

private theorem boostLeaf28 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k)) (hDeq : x = e2 + wp) (hSeq : sc = k + R - g1) (ha : a = 1) (hchgLo : g1 - 8 ≤ chg) (hcr2x0 : g + zd = g1 + yd) (hcr2x1 : g + zd ≤ wp) (hff : a + h = 2 * o + yy) (hg1c2x0 : 16 ≤ g1) (hg1c2x2 : zz = 1) (hh : 2 ≤ h) (hloss : loss = -(o + 2 * fw)) (hmcap : m + 4 ≤ 2 * th) (hpe1x0 : th - m - a = 2 * R) (hpeq : fw = wp + (R - g1)) (hsf : o = 2 * e2 + zz) (hwr : th = o + 2 * g) (hyd : 0 ≤ yd) (hyy1 : yy ≤ 1) (hzd : 0 ≤ zd) : False := by
  omega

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
    12 * (loss - k) ≤ 21 * x + 2 * chg + zz - 12 * sc - 24 := by
  by_contra! neg
  have bad : 21 * x + 2 * chg + zz - 12 * sc - 24 + 1 ≤ 12 * (loss - k) := by clear * - neg; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
    · exact boostLeaf0 bad hDeq hSeq ha hchg hep0 hff hg1c0x0 hg1c0x1 hh hloss hm hpe0x1 hpeq hsf hwp hyy1
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · exact boostLeaf1 bad hDeq hSeq ha hchg hcr0x0 hg1c0x0 hg1c0x1 hloss hm hmcap hpe1x0 hpeq hsf hwr hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact boostLeaf2 bad hDeq hSeq ha hchg hff hg1c0x0 hg1c0x1 hh hloss hmcap hpe1x0 hpeq hsc0x0 hsf hwp hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact boostLeaf3 bad hDeq hSeq ha hcf hchg hg1c0x0 hg1c0x1 hloss hmcap hmp hpb0x1 hpe1x0 hpeq hsc1x0 hsf hwr
          · exact boostLeaf4 bad hDeq hSeq ha hcf hchg hep0 hg1c0x0 hg1c0x1 hh hloss hmcap hmp hpb1x1 hpe1x0 hpeq hsc1x0 hsf hwr
          · exact boostLeaf5 bad hDeq hSeq ha hcf hchg hcr1x0 hep0 hff hg1_0 hg1c0x1 hh hloss hmcap hmp hpb2x1 hpe1x0 hpeq hsf hwr hyd hyy1
      · exact boostLeaf6 bad hDeq hSeq ha hchg hcr2x1 hg1c0x0 hg1c0x1 hloss hm hmcap hpe1x0 hpeq hsf hwr hzd
  · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact boostLeaf7 bad hDeq hSeq hchg hcr0x0 hg1c1x2 hloss hm hmcap hpeq hsc0x1 hsf hwr hzd
        · exact boostLeaf8 bad hDeq hSeq hchg hcr0x0 hep0 hg1c1x2 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
      · exact boostLeaf9 bad hDeq hSeq ha hchg hcr1x0 hep0 hff hg1c1x0 hg1c1x2 hh hloss hm hpe0x1 hpeq hsf hyd hyy1
      · exact boostLeaf10 bad hDeq hSeq ha hchg hcr2x0 hcr2x1 hep0 hff hg1c1x0 hg1c1x2 hh hloss hm hpe0x1 hpeq hsf hyd hyy1
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact boostLeaf11 bad hDeq hSeq ha hchg hcr0x0 hg1c1x0 hg1c1x2 hm hmcap hpe1x0 hsc0x1 hsf hwr hzd
        · exact boostLeaf12 bad hDeq hSeq ha hchg hcr0x0 hg1c1x0 hg1c1x2 hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact boostLeaf13 bad hDeq hSeq ha hchg hcr1x0 hff hg1c1x0 hg1c1x2 hh hloss hpeq hsc0x1 hsf hyd hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact boostLeaf14 bad hDeq hSeq ha hcf hchg hcr1x0 hff hg hg1c1x0 hg1c1x2 hh hloss hmp hpb0x1 hpeq hsf hyd hyy1
          · exact boostLeaf15 bad hDeq hSeq ha hcf hchg hcr1x0 hep0 hff hg1c1x0 hg1c1x2 hh hloss hmp hpb1x0 hpb1x1 hpe1x0 hpeq hsf hwr hyd hyy1
          · exact boostLeaf16 bad hDeq hSeq ha hcf hchg hcr1x0 hep0 hff hg1c1x0 hg1c1x2 hh hloss hmp hpb2x0 hpb2x1 hpe1x0 hpeq hsf hwr hyd hyy1
      · exact boostLeaf17 bad hDeq hSeq ha hchg hcr2x0 hcr2x1 hff hg1c1x0 hg1c1x2 hh hloss hmcap hpe1x0 hpeq hsf hwr hyd hyy1 hzd
  · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact boostLeaf18 bad hDeq hSeq hchgLo hcr0x0 hg1c2x0 hg1c2x2 hloss hm hmcap hpeq hsc0x1 hsf hwr hzd
        · exact boostLeaf19 bad hDeq hSeq hchgLo hcr0x0 hep0 hg1c2x0 hg1c2x2 hloss hmcap hpe0x0 hpeq hsc1x1 hsf hwr hzd
      · exact boostLeaf20 bad hDeq hSeq ha hchgLo hcr1x0 hep0 hff hg1c2x0 hg1c2x2 hh hloss hm hpe0x1 hpeq hsf hyd hyy1
      · exact boostLeaf21 bad hDeq hSeq ha hchgLo hcr2x0 hcr2x1 hep0 hff hg1c2x0 hg1c2x2 hh hloss hm hpe0x1 hpeq hsf hyd hyy1
    · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact boostLeaf22 bad hDeq hSeq ha hchgLo hcr0x0 hg1c2x0 hg1c2x2 hm hmcap hpe1x0 hsc0x1 hsf hwr hzd
        · exact boostLeaf23 bad hDeq hSeq ha hchgLo hcr0x0 hg1c2x0 hg1c2x2 hloss hmcap hpe1x0 hpeq hsc1x1 hsf hwr hzd
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact boostLeaf24 bad hDeq hSeq ha hchgLo hcr1x0 hff hg1c2x0 hg1c2x2 hh hloss hpeq hsc0x1 hsf hyd hyy1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact boostLeaf25 bad hDeq hSeq ha hcf hchgLo hcr1x0 hff hg hg1c2x0 hg1c2x2 hh hloss hmp hpb0x1 hpeq hsf hyd hyy1
          · exact boostLeaf26 bad hDeq hSeq ha hcf hchgLo hcr1x0 hep0 hff hg1c2x0 hg1c2x2 hh hloss hmp hpb1x0 hpb1x1 hpe1x0 hpeq hsf hwr hyd hyy1
          · exact boostLeaf27 bad hDeq hSeq ha hcf hchgLo hcr1x0 hep0 hff hg1c2x0 hg1c2x2 hh hloss hmp hpb2x0 hpb2x1 hpe1x0 hpeq hsf hwr hyd hyy1
      · exact boostLeaf28 bad hDeq hSeq ha hchgLo hcr2x0 hcr2x1 hff hg1c2x0 hg1c2x2 hh hloss hmcap hpe1x0 hpeq hsf hwr hyd hyy1 hzd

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
    12 * (loss - k) ≤ 21 * x + 2 * chg + zz - 12 * sc + 29 := by
  by_contra! bad
  have badI : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf132 hh hep0 hchg hg hm hzd badI hff hpe0x1 hpeq hg1c0x0 hloss hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c0x1
      · exact transportLeaf133 hh hchg hg hm hzd badI hff hpeq hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf134 hh hep0 ha hchg hm hwp badI hff hpe0x1 hpeq hg1c0x0 hloss hsf hSeq hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf135 hh ha hchg hwp badI hff hpeq hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf136 hh ho hchg hwp badI hcf hff hpeq hmp hg1c0x0 hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
          · exact transportLeaf137 hh ho hep0 hP hchg hpb1x1 badI hcf hff hpeq hmp hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
          · exact transportLeaf138 hh ho hep0 hP hchg hpb2x1 badI hcf hff hpeq hmp hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf139 hh hep0 hchg hg hm hzd badI hff hpe0x1 hpeq hcr2x1 hg1c0x0 hloss hmcap hsf hSeq hwr hDeq hyy1 hg1c0x1
      · exact transportLeaf140 hh hP hchg hg hzd badI hcf hff hpeq hcr2x1 hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf141 hh hP ha hchg badI hcf hff hpeq hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c1x2
        · exact transportLeaf142 hep0 hchg hzd badI hpe0x0 hpeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf141 hh hP ha hchg badI hcf hff hpeq hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf143 hchg hzd badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hmcap hsf hpb0x1 hSeq hwr hcr0x0 hDeq hg1c1x2
          · exact transportLeaf144 hh hep0 hchg hzd hpb1x1 badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c1x2
          · exact transportLeaf145 hh hep0 hchg hzd hpb2x1 badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c1x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf146 hh hep0 ha hchg hm hyd badI hff hpe0x1 hpeq hg1c1x0 hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf147 ho hchg hyd badI hpeq hg1c1x0 hloss hsc0x1 hsf hSeq hcr1x0 hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf148 hh ho hchg hyd badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf149 hh ho hep0 hchg hyd hpb1x1 badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf150 hh ho hep0 hchg hm hyd hpb2x1 badI hcf hpeq hmp hg1c1x0 hloss hsf hSeq hwr hcr1x0 hDeq hg1c1x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf151 hh ho hep0 hchg hm hyd badI hff hpe0x1 hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsf hSeq hDeq hyy1 hg1c1x2
      · exact transportLeaf152 hh ho hchg hyd hzd badI hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf153 ho hg hzd hg1c2x0 badI hpeq hchgLo hloss hsc0x1 hsf hSeq hcr0x0 hDeq hg1c2x2
        · exact transportLeaf154 hh hep0 hg hzd hg1c2x0 badI hff hpe0x1 hpeq hchgLo hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf155 ha hm hzd hg1c2x0 badI hpeq hchgLo hloss hsc0x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf156 hzd hg1c2x0 badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hpb0x1 hSeq hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf157 hh hep0 hzd hg1c2x0 hpb1x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf158 hh hep0 ha hzd hg1c2x0 hpb2x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf159 hh ho hep0 hm hyd hg1c2x0 badI hff hpe0x1 hpeq hchgLo hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf160 ho hyd hg1c2x0 badI hpeq hchgLo hloss hsc0x1 hsf hSeq hcr1x0 hDeq hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf161 hh ho hyd hg1c2x0 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf162 hh ho hep0 hyd hg1c2x0 hpb1x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf163 hh ho hep0 hm hyd hg1c2x0 hpb2x1 badI hcf hpeq hmp hchgLo hloss hsf hSeq hwr hcr1x0 hDeq hg1c2x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf164 hh hep0 ha hm hyd hg1c2x0 badI hff hpe0x1 hpeq hcr2x0 hcr2x1 hchgLo hloss hsf hSeq hDeq hyy1 hg1c2x2
      · exact transportLeaf165 hh ho hyd hzd hg1c2x0 badI hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c2x2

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
    12 * (loss - k) ≤ 21 * x + 2 * chg + zz - 12 * sc + 29 := by
  by_contra! bad
  have badI : 21 * x + 2 * chg + zz - 12 * sc + 29 + 1 ≤ 12 * (loss - k) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf132 hh hep0 hchg hg hm hzd badI hff hpe0x1 hpeq hg1c0x0 hloss hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c0x1
      · exact transportLeaf133 hh hchg hg hm hzd badI hff hpeq hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf134 hh hep0 ha hchg hm hwp badI hff hpe0x1 hpeq hg1c0x0 hloss hsf hSeq hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf166 ho hchg hwp badI hpeq hloss hsc0x1 hsf hSeq hDeq hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf136 hh ho hchg hwp badI hcf hff hpeq hmp hg1c0x0 hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
          · exact transportLeaf167 hh hep0 hP ha hchg hpb1x1 badI hcf hff hpeq hmp hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
          · exact transportLeaf168 hh hep0 hP ha hchg hpb2x1 badI hcf hff hpeq hmp hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf139 hh hep0 hchg hg hm hzd badI hff hpe0x1 hpeq hcr2x1 hg1c0x0 hloss hmcap hsf hSeq hwr hDeq hyy1 hg1c0x1
      · exact transportLeaf140 hh hP hchg hg hzd badI hcf hff hpeq hcr2x1 hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf141 hh hP ha hchg badI hcf hff hpeq hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c1x2
        · exact transportLeaf142 hep0 hchg hzd badI hpe0x0 hpeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf141 hh hP ha hchg badI hcf hff hpeq hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf143 hchg hzd badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hmcap hsf hpb0x1 hSeq hwr hcr0x0 hDeq hg1c1x2
          · exact transportLeaf144 hh hep0 hchg hzd hpb1x1 badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c1x2
          · exact transportLeaf145 hh hep0 hchg hzd hpb2x1 badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c1x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf146 hh hep0 ha hchg hm hyd badI hff hpe0x1 hpeq hg1c1x0 hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf147 ho hchg hyd badI hpeq hg1c1x0 hloss hsc0x1 hsf hSeq hcr1x0 hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf148 hh ho hchg hyd badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf149 hh ho hep0 hchg hyd hpb1x1 badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf150 hh ho hep0 hchg hm hyd hpb2x1 badI hcf hpeq hmp hg1c1x0 hloss hsf hSeq hwr hcr1x0 hDeq hg1c1x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf151 hh ho hep0 hchg hm hyd badI hff hpe0x1 hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsf hSeq hDeq hyy1 hg1c1x2
      · exact transportLeaf152 hh ho hchg hyd hzd badI hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf169 hh ha hg hzd hg1c2x0 badI hff hpeq hchgLo hloss hsc0x1 hsf hSeq hcr0x0 hDeq hyy1 hg1c2x2
        · exact transportLeaf170 hep0 hzd hg1c2x0 badI hpe0x0 hpeq hchgLo hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf153 ho hg hzd hg1c2x0 badI hpeq hchgLo hloss hsc0x1 hsf hSeq hcr0x0 hDeq hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf156 hzd hg1c2x0 badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hpb0x1 hSeq hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf157 hh hep0 hzd hg1c2x0 hpb1x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf158 hh hep0 ha hzd hg1c2x0 hpb2x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf171 hh hep0 ha hm hyd hg1c2x0 badI hff hpe0x1 hpeq hchgLo hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf160 ho hyd hg1c2x0 badI hpeq hchgLo hloss hsc0x1 hsf hSeq hcr1x0 hDeq hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf161 hh ho hyd hg1c2x0 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf162 hh ho hep0 hyd hg1c2x0 hpb1x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf163 hh ho hep0 hm hyd hg1c2x0 hpb2x1 badI hcf hpeq hmp hchgLo hloss hsf hSeq hwr hcr1x0 hDeq hg1c2x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf172 hh ho hep0 hm hyd hg1c2x0 badI hff hpe0x1 hpeq hcr2x0 hcr2x1 hchgLo hloss hsf hSeq hDeq hyy1 hg1c2x2
      · exact transportLeaf165 hh ho hyd hzd hg1c2x0 badI hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c2x2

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
    12 * n.signedCost ≤ 21 * n.terminalDenominator + 2 * charge +
      n.finalSource - 12 * n.resultantDirection + k.transportBonus6415 := by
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
