import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

/-- Marked-site contribution to the combined signed cost and resultant bound. -/
def TerminalSiteKind.transportBonus6416 : TerminalSiteKind → ℤ
  | .three => -181
  | .one => 470
  | .zero => 472
  | _ => 0

private theorem transportLeaf0 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  omega

private theorem transportLeaf1 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  omega

private theorem transportLeaf2 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  omega

private theorem transportLeaf3 {o g1 P wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 2 * ep ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : x = e2 + wp) (u14 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf4 {o g g1 P wp m zz e2 k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ m) (u5 : 0 ≤ o) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf5 {h o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf6 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g1) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ o) (u6 : 0 ≤ yd) (u7 : 2 * ep ≤ k) (u8 : 2 * pb - (th - ep - h) = 1) (u9 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u10 : P = e2 + 2 * wp) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf7 {a h o g g1 zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ o) (u6 : 0 ≤ zd) (u7 : 2 * ep ≤ k) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ a + 2 * R) (u11 : fw = wp + (R - g1)) (u12 : g + zd ≤ wp) (u13 : g1 = 0) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf8 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ wp) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  omega

private theorem transportLeaf9 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ wp) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  omega

private theorem transportLeaf10 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ h) (u5 : 0 ≤ o) (u6 : 2 * ep ≤ k) (u7 : 2 * m ≤ th) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  omega

private theorem transportLeaf11 {o g g1 P wp m zz e2 k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ m) (u5 : 0 ≤ o) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf12 {h o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ o) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf13 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  omega

private theorem transportLeaf14 {a h o g1 yd P wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ yd) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ a + 2 * R) (u11 : fw = wp + (R - g1)) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) : False := by
  omega

private theorem transportLeaf15 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ h) (u5 : 0 ≤ m) (u6 : 2 * ep ≤ k) (u7 : 2 * m ≤ th) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  omega

private theorem transportLeaf16 {a h o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ th - ep - h) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : th ≤ 2 * m) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
  · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split1|split1
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1]
    · rcases (show R ≤ (0:ℤ) ∨ (1:ℤ) ≤ R by omega) with split2|split2
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2]
      · rcases (show x ≤ (-1:ℤ) ∨ (0:ℤ) ≤ x by omega) with split3|split3
        · rcases (show chg ≤ (2:ℤ) ∨ (3:ℤ) ≤ chg by omega) with split4|split4
          · rcases (show pb ≤ (3:ℤ) ∨ (4:ℤ) ≤ pb by omega) with split5|split5
            · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5]
            · rcases (show R ≤ (2:ℤ) ∨ (3:ℤ) ≤ R by omega) with split6|split6
              · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6]
              · rcases (show h ≤ (0:ℤ) ∨ (1:ℤ) ≤ h by omega) with split7|split7
                · rcases (show x ≤ (-2:ℤ) ∨ (-1:ℤ) ≤ x by omega) with split8|split8
                  · rcases (show chg ≤ (1:ℤ) ∨ (2:ℤ) ≤ chg by omega) with split9|split9
                    · rcases (show pb ≤ (9:ℤ) ∨ (10:ℤ) ≤ pb by omega) with split10|split10
                      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10]
                      · rcases (show x ≤ (-3:ℤ) ∨ (-2:ℤ) ≤ x by omega) with split11|split11
                        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11]
                        · rcases (show a ≤ (0:ℤ) ∨ (1:ℤ) ≤ a by omega) with split12|split12
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9, split10, split11, split12]
                    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8, split9]
                  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7, split8]
                · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4, split5, split6, split7]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3, split4]
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1, split2, split3]

private theorem transportLeaf17 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g + zd ≤ wp) (u13 : g1 = 0) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  omega

private theorem transportLeaf18 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 2 * m ≤ th) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g + zd ≤ wp) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  omega

private theorem transportLeaf19 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ th - ep - h) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g + zd ≤ wp) (u13 : g - R - pb ≤ P) (u14 : g1 = 0) (u15 : loss = -(o + 2 * fw)) (u16 : o = 2 * e2 + zz) (u17 : sc = k + R - g1) (u18 : th - m - a = 2 * R) (u19 : th = o + 2 * g) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  omega

private theorem transportLeaf20 {o g g1 zd wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf21 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * ep ≤ k) (u4 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf22 {a o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 0 ≤ chg) (u3 : 2 * ep ≤ k) (u4 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - R - pb ≤ P) (u8 : g1 = 8) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  rcases (show sc ≤ (-1:ℤ) ∨ (0:ℤ) ≤ sc by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0]
  · rcases (show a ≤ (1:ℤ) ∨ (2:ℤ) ≤ a by omega) with split1|split1
    · rcases (show R ≤ (-4:ℤ) ∨ (-3:ℤ) ≤ R by omega) with split2|split2
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2]
      · rcases (show ep ≤ (5:ℤ) ∨ (6:ℤ) ≤ ep by omega) with split3|split3
        · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3]
        · rcases (show x ≤ (2:ℤ) ∨ (3:ℤ) ≤ x by omega) with split4|split4
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4]
          · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1, split2, split3, split4]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, split0, split1]

private theorem transportLeaf23 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ th - ep - h) (u5 : 0 ≤ yy) (u6 : 0 ≤ zd) (u7 : 2 * ep ≤ k) (u8 : 2 * pb - (th - ep - h) = 0) (u9 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u10 : P = e2 + 2 * wp) (u11 : a + h = 2 * o + yy) (u12 : fw = wp + (R - g1)) (u13 : g - R - pb ≤ P) (u14 : g1 = 8) (u15 : loss = -(o + 2 * fw)) (u16 : loss ≤ 2 * m - th) (u17 : o = 2 * e2 + zz) (u18 : sc = k + R - g1) (u19 : th - m - a = 2 * R) (u20 : th = o + 2 * g) (u21 : wp = g + zd) (u22 : x = e2 + wp) (u23 : zz = 0) : False := by
  rcases (show ep ≤ (5:ℤ) ∨ (6:ℤ) ≤ ep by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, split0]

private theorem transportLeaf24 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf25 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf26 {o g1 yd wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * ep ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : fw = wp + (R - g1)) (u8 : g1 = 8) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf27 {o g g1 yd P wp m zz e2 k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : sc = k + R - g1) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf28 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ th - ep - h) (u5 : 0 ≤ yd) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 8) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf29 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 8) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf30 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = 8) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf31 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = 8) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf32 {o g g1 zd wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 16 ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : fw = wp + (R - g1)) (u9 : g1 - 8 ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf33 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 16 ≤ g1) (u3 : 2 * ep ≤ k) (u4 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : g1 - 8 ≤ chg) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf34 {a o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a) (u2 : 16 ≤ g1) (u3 : 2 * ep ≤ k) (u4 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - R - pb ≤ P) (u8 : g1 - 8 ≤ chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : o = 2 * e2 + zz) (u12 : pb = 0) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zd = 0) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf35 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ th - ep - h) (u3 : 0 ≤ zd) (u4 : 16 ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf36 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ zd) (u3 : 16 ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 - 8 ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split0|split0
  · rcases (show x ≤ (5:ℤ) ∨ (6:ℤ) ≤ x by omega) with split1|split1
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0, split1]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]

private theorem transportLeaf37 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf38 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 - 8 ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf39 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf40 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - 8 ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf41 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - 8 ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g1 + yd) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf42 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - 8 ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf43 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 16 ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - 8 ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf44 {a o g g1 zd wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ m) (u5 : 0 ≤ o) (u6 : 0 ≤ zd) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : a = 0) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf45 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ a + zz + 4 * sc) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u6 : a = 0) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf46 {a o g1 wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ wp) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : a = 0) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf47 {a o g1 wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ a + zz + 4 * sc) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 0 ≤ wp) (u4 : 2 * m ≤ th) (u5 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u6 : a = 0) (u7 : fw = wp + (R - g1)) (u8 : g1 = 0) (u9 : loss = -(o + 2 * fw)) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th - m - a = 2 * R) (u14 : x = e2 + wp) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf48 {a o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 0 ≤ wp) (u4 : 2 * ep ≤ k) (u5 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u6 : P = e2 + 2 * wp) (u7 : a = 0) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf49 {a h o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ wp) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a = 0) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf50 {a h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ g1) (u4 : 0 ≤ h) (u5 : 0 ≤ o) (u6 : 0 ≤ yd) (u7 : 2 * ep ≤ k) (u8 : 2 * pb - (th - ep - h) = 1) (u9 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u10 : P = e2 + 2 * wp) (u11 : a = 0) (u12 : fw = wp + (R - g1)) (u13 : g - R - pb ≤ P) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : zz = 0) : False := by
  rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0]

private theorem transportLeaf51 {a o g1 P wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ a + zz + 4 * sc) (u3 : 0 ≤ chg) (u4 : 0 ≤ m) (u5 : 0 ≤ o) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : a = 0) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf52 {a o g g1 zd P wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : a = 0) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf53 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ a + zz + 4 * sc) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 2 * m ≤ th) (u5 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u6 : a = 0) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  omega

private theorem transportLeaf54 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * ep ≤ k) (u4 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th) (u9 : o = 2 * e2 + zz) (u10 : sc = k + R - g1) (u11 : th = o + 2 * g) (u12 : th ≤ 2 * m) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  omega

private theorem transportLeaf55 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ a + zz + 4 * sc) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g1 = 8) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf56 {a o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * ep ≤ k) (u4 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g1 = 8) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  omega

private theorem transportLeaf57 {a o g1 yd wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : a = 0) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 = 8) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf58 {o g1 yd wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * ep ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : fw = wp + (R - g1)) (u8 : g1 = 8) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : wp = g1 + yd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf59 {o g g1 yd P wp m zz e2 k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : sc = k + R - g1) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf60 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ th - ep - h) (u5 : 0 ≤ yd) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 8) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf61 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf62 {a o g g1 yd zd wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : a = 0) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = 8) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf63 {a o g g1 yd zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ a + zz + 4 * sc) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u6 : a = 0) (u7 : fw = wp + (R - g1)) (u8 : g + zd = g1 + yd) (u9 : g + zd ≤ wp) (u10 : g1 = 8) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf64 {o g1 P wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 16 ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g1 - 8 ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf65 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 16 ≤ g1) (u3 : 2 * ep ≤ k) (u4 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : g1 - 8 ≤ chg) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf66 {a o g g1 zd P wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ zd) (u5 : 16 ≤ g1) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g1 - 8 ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf67 {a o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 16 ≤ g1) (u3 : 2 * ep ≤ k) (u4 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g1 - 8 ≤ chg) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  omega

private theorem transportLeaf68 {a o g1 yd wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ g1) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : a = 0) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g1 - 8 ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g1 + yd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf69 {a o g1 yd wp zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ a + zz + 4 * sc) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 16 ≤ g1) (u4 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u5 : a = 0) (u6 : fw = wp + (R - g1)) (u7 : g1 - 8 ≤ chg) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : wp = g1 + yd) (u13 : x = e2 + wp) (u14 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf70 {o g g1 yd P wp m zz e2 k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : sc = k + R - g1) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf71 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ yd) (u5 : 16 ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - 8 ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf72 {h o g g1 yd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ g) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - 8 ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf73 {a o g g1 yd zd wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : a = 0) (u8 : ep ≤ a + 2 * R) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 - 8 ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf74 {a o g g1 yd zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 16 ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : a = 0) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf75 {a h o g g1 zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ h) (u5 : 0 ≤ m) (u6 : 0 ≤ o) (u7 : 0 ≤ zd) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ a + 2 * R) (u11 : fw = wp + (R - g1)) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf76 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ wp) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  omega

private theorem transportLeaf77 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ yd) (u6 : 1 ≤ a) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  omega

private theorem transportLeaf78 {a h o g1 P wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : x = e2 + wp) (u14 : yy ≤ 1) (u15 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf79 {a h o g g1 P wp m yy zz e2 k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ h) (u5 : 0 ≤ m) (u6 : 1 ≤ a) (u7 : 2 * ep ≤ k) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = 0) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : pb = 0) (u17 : sc = k + R - g1) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf80 {a h o g g1 P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 1 ≤ a) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 0) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf81 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 2 * ep ≤ k) (u7 : 2 * pb - (th - ep - h) = 1) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = 0) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0]
  · rcases (show ep ≤ (0:ℤ) ∨ (1:ℤ) ≤ ep by omega) with split1|split1
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, split0, split1]

private theorem transportLeaf82 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ h) (u5 : 0 ≤ m) (u6 : 0 ≤ zd) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g + zd ≤ wp) (u13 : g1 = 0) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  omega

private theorem transportLeaf83 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd ≤ wp) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  omega

private theorem transportLeaf84 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 2 * ep ≤ k) (u5 : 2 * m ≤ th) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  omega

private theorem transportLeaf85 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ a + zz + 4 * sc) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 1 ≤ a) (u5 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u6 : fw = wp + (R - g1)) (u7 : g1 = 8) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf86 {a o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 1 ≤ a) (u3 : 2 * ep ≤ k) (u4 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - R - pb ≤ P) (u8 : g1 = 8) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : o = 2 * e2 + zz) (u12 : pb = 0) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zd = 0) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf87 {a h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 1 ≤ a) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - R - pb ≤ P) (u10 : g1 = 8) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zd = 0) (u20 : zz = 1) : False := by
  rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0]

private theorem transportLeaf88 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ zd) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  omega

private theorem transportLeaf89 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ yd) (u6 : 1 ≤ a) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf90 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * ep ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = 8) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf91 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * ep ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf92 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 8) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf93 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 = 8) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf94 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ h) (u4 : 0 ≤ m) (u5 : 0 ≤ o) (u6 : 0 ≤ yd) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = 8) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf95 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : g1 = 8) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf96 {a h o g1 P wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 1 ≤ a) (u5 : 16 ≤ g1) (u6 : 2 * ep ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 0) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf97 {o g g1 zd P wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 16 ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g1 - 8 ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf98 {a o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 1 ≤ a) (u2 : 16 ≤ g1) (u3 : 2 * ep ≤ k) (u4 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - R - pb ≤ P) (u8 : g1 - 8 ≤ chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : o = 2 * e2 + zz) (u12 : pb = 0) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zd = 0) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf99 {a h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ zd) (u3 : 1 ≤ a) (u4 : 16 ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf100 {a h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ zd) (u3 : 1 ≤ a) (u4 : 16 ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  rcases (show h ≤ (0:ℤ) ∨ (1:ℤ) ≤ h by omega) with split0|split0
  · rcases (show pb ≤ (0:ℤ) ∨ (1:ℤ) ≤ pb by omega) with split1|split1
    · rcases (show x ≤ (5:ℤ) ∨ (6:ℤ) ≤ x by omega) with split2|split2
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2]
      · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1, split2]
    · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0, split1]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, split0]

private theorem transportLeaf101 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ yd) (u5 : 1 ≤ a) (u6 : 16 ≤ g1) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf102 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf103 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - 8 ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf104 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ h) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 16 ≤ g1) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - R - pb ≤ P) (u12 : g1 - 8 ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf105 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ a + zz + 4 * sc) (u2 : 0 ≤ h) (u3 : 0 ≤ m) (u4 : 0 ≤ o) (u5 : 0 ≤ yd) (u6 : 16 ≤ g1) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - 8 ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf106 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ a + zz + 4 * sc) (u1 : 0 ≤ h) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 16 ≤ g1) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf107 {a h o g g1 zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ g) (u3 : 0 ≤ m) (u4 : 0 ≤ zd) (u5 : 18 ≤ a + zz + 4 * sc) (u6 : 2 ≤ h) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : a = 1) (u10 : ep ≤ a + 2 * R) (u11 : fw = wp + (R - g1)) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf108 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ g) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 ≤ h) (u5 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u6 : a + h = 2 * o + yy) (u7 : a = 1) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  omega

private theorem transportLeaf109 {a h o g1 wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ wp) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf110 {a h o g1 wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ m) (u2 : 0 ≤ wp) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 * m ≤ th) (u5 : 2 ≤ h) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : fw = wp + (R - g1)) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf111 {a h o g g1 P wp yy zz e2 k loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ g) (u2 : 0 ≤ wp) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 ≤ h) (u5 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : pb = 0) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf112 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ th - ep - h) (u3 : 0 ≤ wp) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 2 ≤ h) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : a = 1) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = 0) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf113 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ wp) (u5 : 18 ≤ a + zz + 4 * sc) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 2 ≤ h) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = 0) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf114 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ g1) (u2 : 0 ≤ yd) (u3 : 0 ≤ zd) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : fw = wp + (R - g1)) (u10 : g + zd = g1 + yd) (u11 : g + zd ≤ wp) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  omega

private theorem transportLeaf115 {a o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ zd) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u6 : a = 1) (u7 : ep ≤ th - m) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  omega

private theorem transportLeaf116 {a o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u5 : a = 1) (u6 : ep ≤ th - m) (u7 : fw = wp + (R - g1)) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th = o + 2 * g) (u13 : th ≤ 2 * m) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  omega

private theorem transportLeaf117 {a o g g1 zd wp m zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ m) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u5 : a = 1) (u6 : fw = wp + (R - g1)) (u7 : g1 = 8) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 0) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th - m - a = 2 * R) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf118 {a o g g1 zd P wp m zz e2 th k kr loss R fw x sc pb chg : ℤ} (u0 : 0 ≤ chg) (u1 : 18 ≤ a + zz + 4 * sc) (u2 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u3 : P = e2 + 2 * wp) (u4 : a = 1) (u5 : fw = wp + (R - g1)) (u6 : g - R - pb ≤ P) (u7 : g1 = 8) (u8 : k = 2 * kr) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th) (u11 : o = 2 * e2 + zz) (u12 : pb = 0) (u13 : sc = k + R - g1) (u14 : th - m - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zd = 0) (u19 : zz = 1) : False := by
  omega

private theorem transportLeaf119 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ th - ep - h) (u3 : 0 ≤ zd) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 2 ≤ h) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf120 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ th - ep - h) (u3 : 0 ≤ zd) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 2 ≤ h) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf121 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf122 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * ep ≤ k) (u5 : 2 ≤ h) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = 8) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - a = 2 * R) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf123 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 2 * ep ≤ k) (u5 : 2 ≤ h) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf124 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ o) (u3 : 0 ≤ th - ep - h) (u4 : 0 ≤ yd) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 2 ≤ h) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = 8) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf125 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ o) (u4 : 0 ≤ yd) (u5 : 18 ≤ a + zz + 4 * sc) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 2 ≤ h) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 = 8) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf126 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ m) (u3 : 0 ≤ yd) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = 8) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf127 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ chg) (u1 : 0 ≤ yd) (u2 : 0 ≤ zd) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 ≤ h) (u5 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u6 : a + h = 2 * o + yy) (u7 : a = 1) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf128 {a h o g1 P wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ P) (u1 : 0 ≤ o) (u2 : 16 ≤ g1) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 ≤ h) (u5 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 - 8 ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 0) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf129 {a h o g g1 zd P wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ P) (u2 : 0 ≤ o) (u3 : 0 ≤ zd) (u4 : 16 ≤ g1) (u5 : 18 ≤ a + zz + 4 * sc) (u6 : 2 ≤ h) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : ep ≤ th - m) (u11 : fw = wp + (R - g1)) (u12 : g1 - 8 ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf130 {a o g g1 zd P wp m zz e2 th k loss R fw x sc pb chg : ℤ} (u0 : 16 ≤ g1) (u1 : 18 ≤ a + zz + 4 * sc) (u2 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u3 : P = e2 + 2 * wp) (u4 : a = 1) (u5 : fw = wp + (R - g1)) (u6 : g - R - pb ≤ P) (u7 : g1 - 8 ≤ chg) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th) (u10 : o = 2 * e2 + zz) (u11 : pb = 0) (u12 : sc = k + R - g1) (u13 : th - m - a = 2 * R) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : zd = 0) (u18 : zz = 1) : False := by
  omega

private theorem transportLeaf131 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ th - ep - h) (u2 : 0 ≤ zd) (u3 : 16 ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 * pb - (th - ep - h) = 0) (u6 : 2 ≤ h) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf132 {a h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ th - ep - h) (u2 : 0 ≤ zd) (u3 : 16 ≤ g1) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 * pb - (th - ep - h) = 1) (u6 : 2 ≤ h) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf133 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ yd) (u3 : 16 ≤ g1) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf134 {a h o g1 wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : 0 ≤ wp) (u1 : 16 ≤ g1) (u2 : 18 ≤ a + zz + 4 * sc) (u3 : 2 ≤ h) (u4 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u5 : a + h = 2 * o + yy) (u6 : a = 1) (u7 : fw = wp + (R - g1)) (u8 : g1 - 8 ≤ chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 0) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : x = e2 + wp) (u14 : yy ≤ 1) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf135 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ yd) (u3 : 16 ≤ g1) (u4 : 2 * ep ≤ k) (u5 : 2 ≤ h) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - R - pb ≤ P) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf136 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ o) (u2 : 0 ≤ th - ep - h) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 2 * ep ≤ k) (u6 : 2 * pb - (th - ep - h) = 0) (u7 : 2 ≤ h) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - 8 ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf137 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ o) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 18 ≤ a + zz + 4 * sc) (u6 : 2 * pb - (th - ep - h) = 1) (u7 : 2 ≤ h) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - R - pb ≤ P) (u13 : g1 - 8 ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf138 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ m) (u2 : 0 ≤ yd) (u3 : 16 ≤ g1) (u4 : 18 ≤ a + zz + 4 * sc) (u5 : 2 ≤ h) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : a = 1) (u9 : ep ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - 8 ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf139 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : 0 ≤ yd) (u1 : 0 ≤ zd) (u2 : 16 ≤ g1) (u3 : 18 ≤ a + zz + 4 * sc) (u4 : 2 ≤ h) (u5 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k)) (u6 : a + h = 2 * o + yy) (u7 : a = 1) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf140 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ g) (u5 : 0 ≤ m) (u6 : 0 ≤ zd) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf141 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - 1 - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf142 {a h o g1 wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ chg) (u5 : 0 ≤ m) (u6 : 0 ≤ wp) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf143 {a h o g1 wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ wp) (u5 : 2 * ep - 2 ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf144 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 0 ≤ g1) (u5 : 0 ≤ yd) (u6 : 2 * ep - 2 ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf145 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ P) (u4 : 0 ≤ chg) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf146 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ chg) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf147 {a h o g1 P wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ P) (u4 : 0 ≤ chg) (u5 : 0 ≤ m) (u6 : 0 ≤ wp) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : ep - 1 ≤ a + 2 * R) (u11 : fw = wp + (R - g1)) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf148 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf149 {o g1 P wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ chg) (u4 : 0 ≤ m) (u5 : 2 * ep - 2 ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : x = e2 + wp) (u14 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf150 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * ep - 2 ≤ k) (u4 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th + 2) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf151 {a h o g1 P wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ chg) (u5 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : x = e2 + wp) (u14 : yy ≤ 1) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf152 {a o g g1 zd P wp m zz e2 th k kr loss R fw x sc pb chg : ℤ} (u0 : -10 ≤ a + zz + 4 * sc) (u1 : 0 ≤ a) (u2 : 0 ≤ chg) (u3 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u4 : P = e2 + 2 * wp) (u5 : fw = wp + (R - g1)) (u6 : g - 1 - R - pb ≤ P) (u7 : g1 = 8) (u8 : k = 2 * kr) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th + 2) (u11 : o = 2 * e2 + zz) (u12 : pb = 0) (u13 : sc = k + R - g1) (u14 : th - m - 1 - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zd = 0) (u19 : zz = 1) : False := by
  rcases (show kr ≤ (4:ℤ) ∨ (5:ℤ) ≤ kr by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, split0]

private theorem transportLeaf153 {a h o g g1 zd P wp m zz e2 th k kr loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ chg) (u5 : 0 ≤ zd) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = 8) (u12 : k = 2 * kr) (u13 : loss = -(o + 2 * fw)) (u14 : loss ≤ 2 * m - th + 2) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g + zd) (u20 : x = e2 + wp) (u21 : zz = 1) : False := by
  rcases (show kr ≤ (4:ℤ) ∨ (5:ℤ) ≤ kr by omega) with split0|split0
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0]
  · linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, split0]

private theorem transportLeaf154 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ th - ep - h - 1) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  omega

private theorem transportLeaf155 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ chg) (u5 : 0 ≤ m) (u6 : 0 ≤ yd) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf156 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 2 * ep - 2 ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = 8) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf157 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 2 * ep - 2 ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf158 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = 8) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf159 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ chg) (u5 : 0 ≤ yd) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = 8) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf160 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ chg) (u5 : 0 ≤ m) (u6 : 0 ≤ yd) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = 8) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf161 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf162 {a h o g1 P wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 16 ≤ g1) (u5 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u6 : P = e2 + 2 * wp) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 - 8 ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : x = e2 + wp) (u15 : yy ≤ 1) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf163 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : -10 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ g) (u4 : 0 ≤ zd) (u5 : 16 ≤ g1) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : ep ≤ th - m) (u9 : fw = wp + (R - g1)) (u10 : g1 - 8 ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf164 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ g) (u4 : 0 ≤ zd) (u5 : 16 ≤ g1) (u6 : 2 * ep - 2 ≤ k) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g1 - 8 ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf165 {o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 16 ≤ g1) (u3 : 2 * ep - 2 ≤ k) (u4 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - 1 - R - pb ≤ P) (u8 : g1 - 8 ≤ chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th + 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf166 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ zd) (u3 : 16 ≤ g1) (u4 : 2 * ep - 2 ≤ k) (u5 : 2 * pb - (th - ep - h - 1) = 0) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - 1 - R - pb ≤ P) (u10 : g1 - 8 ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf167 {a h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ zd) (u4 : 16 ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf168 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ m) (u5 : 0 ≤ yd) (u6 : 16 ≤ g1) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf169 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 - 8 ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf170 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf171 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 - 8 ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf172 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ m) (u5 : 0 ≤ yd) (u6 : 16 ≤ g1) (u7 : 2 * pb - (th - ep - h - 1) = 1) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 - 8 ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf173 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ m) (u5 : 0 ≤ yd) (u6 : 16 ≤ g1) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - 8 ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf174 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : -10 ≤ a + zz + 4 * sc) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 16 ≤ g1) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf175 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ g) (u5 : 0 ≤ m) (u6 : 0 ≤ zd) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf176 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th - m - 1 - a = 2 * R) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf177 {a h o g1 wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ chg) (u5 : 0 ≤ m) (u6 : 0 ≤ wp) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf178 {a h o g1 wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ chg) (u4 : 0 ≤ wp) (u5 : 2 * ep - 2 ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = 0) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf179 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ wp) (u5 : 2 * ep - 2 ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = 0) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf180 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ chg) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf181 {a h o g g1 P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ a) (u4 : 0 ≤ chg) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf182 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ g) (u5 : 0 ≤ m) (u6 : 0 ≤ zd) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g + zd ≤ wp) (u12 : g1 = 0) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf183 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd ≤ wp) (u10 : g1 = 0) (u11 : loss = -(o + 2 * fw)) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : th = o + 2 * g) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 0) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf184 {a h o g g1 zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ chg) (u3 : 0 ≤ g) (u4 : 0 ≤ m) (u5 : 0 ≤ zd) (u6 : 2 * m ≤ th) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : th = o + 2 * g) (u15 : wp = g + zd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf185 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * ep - 2 ≤ k) (u4 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : loss = -(o + 2 * fw)) (u8 : loss ≤ 2 * m - th + 2) (u9 : m ≤ 2 * th) (u10 : o = 2 * e2 + zz) (u11 : sc = k + R - g1) (u12 : th = o + 2 * g) (u13 : wp = g + zd) (u14 : x = e2 + wp) (u15 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

private theorem transportLeaf186 {o g1 P wp m zz e2 k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ o) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ P) (u3 : 0 ≤ chg) (u4 : 0 ≤ m) (u5 : 2 * ep - 2 ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : x = e2 + wp) (u14 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

private theorem transportLeaf187 {o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ chg) (u2 : 0 ≤ zd) (u3 : 2 * ep - 2 ≤ k) (u4 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - 1 - R - pb ≤ P) (u8 : g1 = 8) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th + 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf188 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ zd) (u4 : 2 * ep - 2 ≤ k) (u5 : 2 * pb - (th - ep - h - 1) = 0) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - 1 - R - pb ≤ P) (u10 : g1 = 8) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf189 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ chg) (u3 : 0 ≤ th - ep - h - 1) (u4 : 0 ≤ zd) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  omega

private theorem transportLeaf190 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ a) (u4 : 0 ≤ chg) (u5 : 0 ≤ m) (u6 : 0 ≤ yd) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf191 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 2 * ep - 2 ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 = 8) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf192 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 2 * ep - 2 ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf193 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 = 8) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf194 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : -11 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ chg) (u5 : 0 ≤ m) (u6 : 0 ≤ yd) (u7 : 2 * pb - (th - ep - h - 1) = 1) (u8 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u9 : P = e2 + 2 * wp) (u10 : a + h = 2 * o + yy) (u11 : fw = wp + (R - g1)) (u12 : g - 1 - R - pb ≤ P) (u13 : g1 = 8) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th = o + 2 * g) (u18 : wp = g1 + yd) (u19 : x = e2 + wp) (u20 : yy ≤ 1) (u21 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21]

private theorem transportLeaf195 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : -11 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ chg) (u5 : 0 ≤ m) (u6 : 0 ≤ yd) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 = 8) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf196 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : -11 ≤ a + zz + 4 * sc) (u3 : 0 ≤ chg) (u4 : 0 ≤ yd) (u5 : 0 ≤ zd) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 = 8) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf197 {a h o g g1 zd wp yy zz e2 k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ h) (u1 : -11 ≤ a + zz + 4 * sc) (u2 : 0 ≤ a) (u3 : 0 ≤ g) (u4 : 0 ≤ zd) (u5 : 16 ≤ g1) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 - 8 ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : o = 2 * e2 + zz) (u13 : sc = k + R - g1) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : yy ≤ 1) (u17 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17]

private theorem transportLeaf198 {o g g1 zd wp m zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 16 ≤ g1) (u3 : 2 * ep - 2 ≤ k) (u4 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u5 : ep ≤ th - m) (u6 : fw = wp + (R - g1)) (u7 : g1 - 8 ≤ chg) (u8 : loss = -(o + 2 * fw)) (u9 : loss ≤ 2 * m - th + 2) (u10 : m ≤ 2 * th) (u11 : o = 2 * e2 + zz) (u12 : sc = k + R - g1) (u13 : th = o + 2 * g) (u14 : wp = g + zd) (u15 : x = e2 + wp) (u16 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]

private theorem transportLeaf199 {o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : 0 ≤ 2 * ep - m) (u1 : 0 ≤ zd) (u2 : 16 ≤ g1) (u3 : 2 * ep - 2 ≤ k) (u4 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u5 : P = e2 + 2 * wp) (u6 : fw = wp + (R - g1)) (u7 : g - 1 - R - pb ≤ P) (u8 : g1 - 8 ≤ chg) (u9 : loss = -(o + 2 * fw)) (u10 : loss ≤ 2 * m - th + 2) (u11 : m ≤ 2 * th) (u12 : o = 2 * e2 + zz) (u13 : pb = 0) (u14 : sc = k + R - g1) (u15 : th = o + 2 * g) (u16 : wp = g + zd) (u17 : x = e2 + wp) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf200 {h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ zd) (u3 : 16 ≤ g1) (u4 : 2 * ep - 2 ≤ k) (u5 : 2 * pb - (th - ep - h - 1) = 0) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : fw = wp + (R - g1)) (u9 : g - 1 - R - pb ≤ P) (u10 : g1 - 8 ≤ chg) (u11 : loss = -(o + 2 * fw)) (u12 : loss ≤ 2 * m - th + 2) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th = o + 2 * g) (u17 : wp = g + zd) (u18 : x = e2 + wp) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf201 {a h o g g1 zd P wp m zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : 0 ≤ 2 * ep - m) (u2 : 0 ≤ a) (u3 : 0 ≤ zd) (u4 : 16 ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : loss ≤ 2 * m - th + 2) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : wp = g + zd) (u19 : x = e2 + wp) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transportLeaf202 {a h o g1 yd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : -11 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ m) (u5 : 0 ≤ yd) (u6 : 16 ≤ g1) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : wp = g1 + yd) (u16 : x = e2 + wp) (u17 : yy ≤ 1) (u18 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18]

private theorem transportLeaf203 {a h o g1 yd wp m yy zz e2 th k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g1 - 8 ≤ chg) (u10 : loss = -(o + 2 * fw)) (u11 : loss ≤ 2) (u12 : m ≤ 2 * th) (u13 : o = 2 * e2 + zz) (u14 : sc = k + R - g1) (u15 : th - m - 1 - a = 2 * R) (u16 : wp = g1 + yd) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf204 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u7 : P = e2 + 2 * wp) (u8 : a + h = 2 * o + yy) (u9 : fw = wp + (R - g1)) (u10 : g - 1 - R - pb ≤ P) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : pb = 0) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf205 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : 0 ≤ 2 * ep - m) (u3 : 0 ≤ yd) (u4 : 16 ≤ g1) (u5 : 2 * ep - 2 ≤ k) (u6 : 2 * pb - (th - ep - h - 1) = 0) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 - 8 ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf206 {a h o g g1 yd P wp m yy zz e2 th k loss R fw x sc ep pb chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : -11 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ yd) (u5 : 16 ≤ g1) (u6 : 2 * pb - (th - ep - h - 1) = 1) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u8 : P = e2 + 2 * wp) (u9 : a + h = 2 * o + yy) (u10 : fw = wp + (R - g1)) (u11 : g - 1 - R - pb ≤ P) (u12 : g1 - 8 ≤ chg) (u13 : loss = -(o + 2 * fw)) (u14 : m ≤ 2 * th) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : th - m - 1 - a = 2 * R) (u18 : th = o + 2 * g) (u19 : wp = g1 + yd) (u20 : x = e2 + wp) (u21 : yy ≤ 1) (u22 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22]

private theorem transportLeaf207 {a h o g g1 yd zd wp m yy zz e2 k loss R fw x sc ep chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : -11 ≤ a + zz + 4 * sc) (u3 : 0 ≤ 2 * ep - m) (u4 : 0 ≤ m) (u5 : 0 ≤ yd) (u6 : 16 ≤ g1) (u7 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u8 : a + h = 2 * o + yy) (u9 : ep - 1 ≤ a + 2 * R) (u10 : fw = wp + (R - g1)) (u11 : g + zd = g1 + yd) (u12 : g + zd ≤ wp) (u13 : g1 - 8 ≤ chg) (u14 : loss = -(o + 2 * fw)) (u15 : o = 2 * e2 + zz) (u16 : sc = k + R - g1) (u17 : x = e2 + wp) (u18 : yy ≤ 1) (u19 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19]

private theorem transportLeaf208 {a h o g g1 yd zd wp m yy zz e2 th k loss R fw x sc chg : ℤ} (u0 : (-1) ≤ h) (u1 : (-1) ≤ o) (u2 : -11 ≤ a + zz + 4 * sc) (u3 : 0 ≤ yd) (u4 : 0 ≤ zd) (u5 : 16 ≤ g1) (u6 : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k)) (u7 : a + h = 2 * o + yy) (u8 : fw = wp + (R - g1)) (u9 : g + zd = g1 + yd) (u10 : g + zd ≤ wp) (u11 : g1 - 8 ≤ chg) (u12 : loss = -(o + 2 * fw)) (u13 : m ≤ 2 * th) (u14 : o = 2 * e2 + zz) (u15 : sc = k + R - g1) (u16 : th - m - 1 - a = 2 * R) (u17 : th = o + 2 * g) (u18 : x = e2 + wp) (u19 : yy ≤ 1) (u20 : zz = 1) : False := by
  linarith only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20]

private theorem transport6416_exterior_int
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
    24 * (loss - k) ≤ 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) := by
  by_contra! bad
  have badI : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩ | ⟨hg1c3x0,hg1c3x1,hg1c3x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf0 hep0 hchg hg hh hm hzd hdl badI hff hpe0x1 hpe0x0 hpeq hg1c0x0 hloss hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c0x1
      · exact transportLeaf1 hep0 hchg hg hh ho hzd hdl badI hff hpeq hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf2 hep0 hchg hh hm ho hyd hdl badI hff hpe0x1 hpeq hg1c0x0 hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf3 hep0 hP hchg hm ho hdl badI hcf hpeq hloss hsc0x1 hsf hSeq hDeq hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf4 hep0 hP hchg hg hm ho hdl badI hcf hpeq hmp hg1c0x0 hloss hsf hpb0x1 hSeq hDeq hg1c0x1
          · exact transportLeaf5 hep0 hP hchg hh ho hdl hpb1x1 badI hcf hpeq hmp hg1c0x0 hloss hsc1x1 hmcap hsf hSeq hwr hDeq hg1c0x1
          · exact transportLeaf6 hep0 hchg hg1_0 hh hm ho hyd hdl hpb2x1 badI hcf hpeq hmp hloss hsf hSeq hwr hcr1x0 hDeq hg1c0x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf7 hep0 hchg hg hh hm ho hzd hdl badI hff hpe0x1 hpeq hcr2x1 hg1c0x0 hloss hsf hSeq hDeq hyy1 hg1c0x1
      · exact transportLeaf8 hep0 hchg hh ho hwp hzd hdl badI hff hpeq hcr2x1 hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf9 hep0 hchg hh hm hwp hzd hdl badI hff hpe0x1 hpe0x0 hpeq hg1c1x0 hloss hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c1x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf10 hep0 hP hchg hg hh ho hdl hsc0x0 badI hcf hff hpeq hg1c1x0 hloss hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c1x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf11 hep0 hP hchg hg hm ho hdl badI hcf hpeq hmp hg1c1x0 hloss hsf hpb0x1 hSeq hDeq hg1c1x1
          · exact transportLeaf12 hep0 hP hchg hh hm ho hdl hpb1x1 badI hcf hpeq hmp hg1c1x0 hloss hsf hSeq hwr hDeq hg1c1x1
          · exact transportLeaf13 hep0 hchg hh hpb2x0 hzd hdl hpb2x1 badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf14 hep0 hP hchg hh hm hyd hdl badI hcf hff hpe0x1 hpeq hg1c1x0 hloss hsf hSeq hcr1x0 hDeq hyy1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf15 hep0 hP hchg hg hh hm hdl hsc0x0 badI hcf hff hpeq hg1c1x0 hloss hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c1x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf11 hep0 hP hchg hg hm ho hdl badI hcf hpeq hmp hg1c1x0 hloss hsf hpb0x1 hSeq hDeq hg1c1x1
          · exact transportLeaf12 hep0 hP hchg hh hm ho hdl hpb1x1 badI hcf hpeq hmp hg1c1x0 hloss hsf hSeq hwr hDeq hg1c1x1
          · exact transportLeaf16 hep0 ha hchg hh hpb2x0 hdl hpb2x1 badI hcf hpeq hmp hg1c1x0 hloss hsf hSeq hpe1x0 hwr hsc1x0 hDeq hg1c1x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf17 hep0 hchg hg hh hm hzd hdl badI hff hpe0x1 hpe0x0 hpeq hcr2x1 hg1c1x0 hloss hsf hSeq hwr hDeq hyy1 hg1c1x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf18 hep0 hchg hg hh hm hzd hdl hsc0x0 badI hff hpeq hcr2x1 hg1c1x0 hloss hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c1x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf11 hep0 hP hchg hg hm ho hdl badI hcf hpeq hmp hg1c1x0 hloss hsf hpb0x1 hSeq hDeq hg1c1x1
          · exact transportLeaf12 hep0 hP hchg hh hm ho hdl hpb1x1 badI hcf hpeq hmp hg1c1x0 hloss hsf hSeq hwr hDeq hg1c1x1
          · exact transportLeaf19 hep0 hP hchg hh hpb2x0 hzd hdl hpb2x1 badI hcf hff hpeq hcr2x1 hmp hg1c1x0 hloss hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c1x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf20 hep0 hchg hg hm ho hzd hdl badI hpeq hloss hsc0x1 hsf hSeq hcr0x0 hDeq hg1c2x2
        · exact transportLeaf21 hep0 hchg hzd hdl badI hpe0x0 hpeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf20 hep0 hchg hg hm ho hzd hdl badI hpeq hloss hsc0x1 hsf hSeq hcr0x0 hDeq hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf22 hep0 ha hchg hdl badI hcf hpeq hmp hg1c2x0 hloss hsc1x1 hmcap hsf hpb0x1 hSeq hpe1x0 hwr hDeq hg1c2x2
          · exact transportLeaf23 hep0 hchg hh ho hpb1x0 hyy0 hzd hdl hpb1x1 badI hcf hff hpeq hmp hg1c2x0 hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf24 hep0 hchg hh hpb2x0 hzd hdl hpb2x1 badI hcf hpeq hmp hg1c2x0 hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hg1c2x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf25 hep0 hchg hh hm ho hyd hdl badI hff hpe0x1 hpeq hg1c2x0 hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf26 hep0 hchg hm ho hyd hdl badI hpeq hg1c2x0 hloss hsc0x1 hsf hSeq hcr1x0 hDeq hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf27 hep0 hchg hg hm ho hyd hdl badI hcf hpeq hmp hg1c2x0 hloss hsf hpb0x1 hSeq hcr1x0 hDeq hg1c2x2
          · exact transportLeaf28 hep0 hchg hh ho hpb1x0 hyd hdl hpb1x1 badI hcf hpeq hmp hg1c2x0 hloss hsc1x1 hsf hSeq hwr hcr1x0 hDeq hg1c2x2
          · exact transportLeaf29 hep0 hchg hg hh ho hyd hdl hpb2x1 badI hcf hpeq hmp hg1c2x0 hloss hsc1x1 hsf hSeq hwr hcr1x0 hDeq hg1c2x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf30 hep0 hchg hh hm ho hyd hdl badI hff hpe0x1 hpeq hcr2x0 hcr2x1 hg1c2x0 hloss hsf hSeq hDeq hyy1 hg1c2x2
      · exact transportLeaf31 hep0 hchg hh ho hyd hzd hdl badI hff hpeq hcr2x0 hcr2x1 hg1c2x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c2x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf32 hep0 hg hm ho hzd hg1c3x0 hdl badI hpeq hchgLo hloss hsc0x1 hsf hSeq hcr0x0 hDeq hg1c3x2
        · exact transportLeaf33 hep0 hzd hg1c3x0 hdl badI hpe0x0 hpeq hchgLo hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c3x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf32 hep0 hg hm ho hzd hg1c3x0 hdl badI hpeq hchgLo hloss hsc0x1 hsf hSeq hcr0x0 hDeq hg1c3x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf34 hep0 ha hg1c3x0 hdl badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c3x1 hg1c3x2
          · exact transportLeaf35 hep0 hh hpb1x0 hzd hg1c3x0 hdl hpb1x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hg1c3x2
          · exact transportLeaf36 hep0 hh hzd hg1c3x0 hdl hpb2x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c3x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf37 hep0 hh hm ho hyd hg1c3x0 hdl badI hff hpe0x1 hpeq hchgLo hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c3x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf38 hep0 hh ho hyd hg1c3x0 hdl badI hff hpeq hchgLo hloss hsc0x1 hmcap hsf hSeq hpe1x0 hcr1x0 hDeq hyy1 hg1c3x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf39 hep0 hh ho hyd hg1c3x0 hdl badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c3x2
          · exact transportLeaf40 hep0 hh ho hyd hg1c3x0 hdl hpb1x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c3x2
          · exact transportLeaf41 hep0 hh hm ho hyd hg1c3x0 hdl hpb2x1 badI hcf hpeq hmp hchgLo hloss hsf hSeq hwr hcr1x0 hDeq hg1c3x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf42 hep0 hh hm ho hyd hg1c3x0 hdl badI hff hpe0x1 hpeq hcr2x0 hcr2x1 hchgLo hloss hsf hSeq hDeq hyy1 hg1c3x2
      · exact transportLeaf43 hep0 hh ho hyd hzd hg1c3x0 hdl badI hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c3x2

private theorem transport6416_high_int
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
    24 * (loss - k) ≤ 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) := by
  by_contra! bad
  have badI : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf44 hep0 hres hchg hg hm ho hzd badI ha hpe0x1 hpeq hg1c0x0 hloss hsf hSeq hcr0x0 hDeq hg1c0x1
      · exact transportLeaf45 hres hchg hg ho hzd badI ha hpeq hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c0x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf46 hep0 hres hchg hm ho hwp badI ha hpe0x1 hpeq hg1c0x0 hloss hsf hSeq hDeq hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf47 hres hchg ho hwp hsc0x0 badI ha hpeq hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hDeq hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf48 hep0 hchg ho hwp hdl badI hcf ha hpeq hmp hg1c0x0 hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hDeq hg1c0x1
          · exact transportLeaf49 hep0 hchg hh ho hwp hdl hpb1x1 badI hcf ha hpeq hmp hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hg1c0x1
          · exact transportLeaf50 hep0 hchg hg hg1_0 hh ho hyd hdl hpb2x1 badI hcf ha hpeq hmp hloss hsf hSeq hpe1x0 hwr hcr1x0 hDeq hg1c0x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf51 hep0 hP hres hchg hm ho badI hcf ha hpe0x1 hpeq hg1c0x0 hloss hsf hSeq hDeq hg1c0x1
      · exact transportLeaf52 hep0 hP hchg ho hzd hdl badI hcf ha hpeq hcr2x1 hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf53 hres hchg hm hzd hsc0x0 badI ha hpeq hloss hsc0x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x2
        · exact transportLeaf54 hep0 hchg hzd hdl badI hpe0x0 hpeq hloss hsc1x1 hsf hSeq hwr hsc1x0 hcr0x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf55 hres hchg hm hzd badI ha hpeq hg1c1x0 hloss hsc0x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
        · exact transportLeaf56 hep0 hchg hzd hdl badI ha hpeq hg1c1x0 hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf57 hep0 hres hchg hm ho hyd badI ha hpe0x1 hpeq hg1c1x0 hloss hsf hSeq hcr1x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf58 hep0 hchg hm ho hyd hdl badI hpeq hg1c1x0 hloss hsc0x1 hsf hSeq hcr1x0 hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf59 hep0 hchg hg hm ho hyd hdl badI hcf hpeq hmp hg1c1x0 hloss hsf hpb0x1 hSeq hcr1x0 hDeq hg1c1x2
          · exact transportLeaf60 hep0 hchg hh ho hpb1x0 hyd hdl hpb1x1 badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hsf hSeq hwr hcr1x0 hDeq hg1c1x2
          · exact transportLeaf61 hep0 hchg hh ho hyd hdl hpb2x1 badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hmcap hsf hSeq hwr hcr1x0 hDeq hg1c1x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf62 hep0 hres hchg hm ho hyd badI ha hpe0x1 hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsf hSeq hDeq hg1c1x2
      · exact transportLeaf63 hres hchg ho hyd hzd badI ha hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf64 hep0 hP hm ho hg1c2x0 hdl badI hcf hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hg1c2x2
        · exact transportLeaf65 hep0 hzd hg1c2x0 hdl badI hpe0x0 hpeq hchgLo hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf66 hP hres hm ho hzd hg1c2x0 badI hcf hpeq hchgLo hloss hsc0x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
        · exact transportLeaf67 hep0 hzd hg1c2x0 hdl badI ha hpeq hchgLo hloss hsc1x1 hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf68 hep0 hres hm ho hyd hg1c2x0 badI ha hpe0x1 hpeq hchgLo hloss hsf hSeq hcr1x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf69 hres ho hyd hg1c2x0 badI ha hpeq hchgLo hloss hsc0x1 hsf hSeq hcr1x0 hDeq hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf70 hep0 hg hm ho hyd hg1c2x0 hdl badI hcf hpeq hmp hchgLo hloss hsf hpb0x1 hSeq hcr1x0 hDeq hg1c2x2
          · exact transportLeaf71 hep0 hh ho hpb1x0 hyd hg1c2x0 hdl hpb1x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hSeq hwr hcr1x0 hDeq hg1c2x2
          · exact transportLeaf72 hep0 hg hh ho hyd hg1c2x0 hdl hpb2x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hSeq hwr hcr1x0 hDeq hg1c2x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf73 hep0 hm ho hyd hg1c2x0 hdl badI ha hpe0x1 hpeq hcr2x0 hcr2x1 hchgLo hloss hsf hSeq hDeq hg1c2x2
      · exact transportLeaf74 hep0 ho hyd hzd hg1c2x0 hdl badI ha hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hDeq hg1c2x2

private theorem transport6416_exception_int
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
    24 * (loss - k) ≤ 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) := by
  by_contra! bad
  have badI : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (0) + 1 ≤ 24 * (loss - k) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf75 hep0 hres hchg hg hh hm ho hzd badI hff hpe0x1 hpeq hg1c0x0 hloss hsf hSeq hcr0x0 hDeq hyy1 hg1c0x1
      · exact transportLeaf76 hep0 hchg hh hm hwp hzd hdl badI hff hpeq hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf77 hep0 hres hchg hh hm hyd ha badI hff hpe0x1 hpeq hg1c0x0 hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf78 hP hres hchg hh ho badI hcf hff hpeq hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf79 hep0 hP hchg hg hh hm ha hdl badI hcf hff hpeq hmp hg1c0x0 hloss hsf hpb0x1 hSeq hDeq hyy1 hg1c0x1
          · exact transportLeaf80 hep0 hP hchg hh ho ha hdl hpb1x1 badI hcf hpeq hmp hg1c0x0 hloss hsc1x1 hsf hSeq hpe1x0 hwr hDeq hg1c0x1
          · exact transportLeaf81 hep0 hchg hg hh ho hyd hdl hpb2x1 badI hcf hff hpeq hmp hg1c0x0 hloss hsf hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c0x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf82 hep0 hres hchg hg hh hm hzd badI hff hpe0x1 hpe0x0 hpeq hcr2x1 hg1c0x0 hloss hsf hSeq hwr hDeq hyy1 hg1c0x1
      · exact transportLeaf83 hep0 hchg hg hh hm hzd hdl badI hff hpeq hcr2x1 hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf84 hep0 hchg hm hzd hdl hsc0x0 badI hpeq hloss hsc0x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x2
        · exact transportLeaf54 hep0 hchg hzd hdl badI hpe0x0 hpeq hloss hsc1x1 hsf hSeq hwr hsc1x0 hcr0x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf85 hres hchg hm hzd ha badI hpeq hg1c1x0 hloss hsc0x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf86 hep0 hchg ha hdl badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
          · exact transportLeaf87 hep0 hchg hh ha hdl hpb1x1 badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
          · exact transportLeaf88 hep0 hchg hh hpb2x0 hzd hdl hpb2x1 badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf89 hep0 hres hchg hh hm hyd ha badI hff hpe0x1 hpeq hg1c1x0 hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf90 hep0 hchg hh ho hyd hdl badI hff hpeq hg1c1x0 hloss hsc0x1 hmcap hsf hSeq hpe1x0 hcr1x0 hDeq hyy1 hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf91 hep0 hchg hh ho hyd hdl badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf92 hep0 hchg hh ho hyd hdl hpb1x1 badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf93 hep0 hres hchg hh ho hyd hpb2x1 badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf94 hep0 hres hchg hh hm ho hyd badI hff hpe0x1 hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsf hSeq hDeq hyy1 hg1c1x2
      · exact transportLeaf95 hep0 hchg hh ho hyd hzd hdl badI hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf96 hep0 hP hh hm ha hg1c2x0 hdl badI hcf hff hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
        · exact transportLeaf97 hep0 hP ho hzd hg1c2x0 hdl badI hcf hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf96 hep0 hP hh hm ha hg1c2x0 hdl badI hcf hff hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf98 hep0 ha hg1c2x0 hdl badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
          · exact transportLeaf99 hep0 hh hzd ha hg1c2x0 hdl hpb1x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf100 hep0 hh hzd ha hg1c2x0 hdl hpb2x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf101 hep0 hres hh hm hyd ha hg1c2x0 badI hff hpe0x1 hpeq hchgLo hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf96 hep0 hP hh hm ha hg1c2x0 hdl badI hcf hff hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf102 hep0 hh ho hyd hg1c2x0 hdl badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf103 hep0 hh ho hyd hg1c2x0 hdl hpb1x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf104 hep0 hres hh ho hyd hg1c2x0 hpb2x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf105 hep0 hres hh hm ho hyd hg1c2x0 badI hff hpe0x1 hpeq hcr2x0 hcr2x1 hchgLo hloss hsf hSeq hDeq hyy1 hg1c2x2
      · exact transportLeaf106 hres hh ho hyd hzd hg1c2x0 badI hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c2x2

private theorem transport6416_three_int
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
    24 * (loss - k) ≤ 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) := by
  by_contra! bad
  have badI : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (-181) + 1 ≤ 24 * (loss - k) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf107 hep0 hchg hg hm hzd hres hh badI hff ha hpe0x1 hpeq hg1c0x0 hloss hsf hSeq hcr0x0 hDeq hyy1 hg1c0x1
      · exact transportLeaf108 hchg hg hzd hres hh badI hff ha hpeq hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf109 hep0 hchg hm hwp hres hh badI hff ha hpe0x1 hpeq hg1c0x0 hloss hsf hSeq hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf110 hchg hm hwp hres hsc0x0 hh badI hff ha hpeq hg1c0x0 hloss hsf hSeq hpe1x0 hDeq hyy1 hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf111 hchg hg hwp hres hh badI hcf hff ha hpeq hmp hg1c0x0 hloss hsf hpb0x1 hSeq hDeq hyy1 hg1c0x1
          · exact transportLeaf112 hep0 hchg hpb1x0 hwp hdl hpb1x1 hh badI hcf hff ha hpeq hmp hg1c0x0 hloss hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
          · exact transportLeaf113 hep0 hchg ho hpb2x0 hwp hres hpb2x1 hh badI hcf hff hpeq hmp hg1c0x0 hloss hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf109 hep0 hchg hm hwp hres hh badI hff ha hpe0x1 hpeq hg1c0x0 hloss hsf hSeq hDeq hyy1 hg1c0x1
      · exact transportLeaf114 hchg hg1_0 hyd hzd hres hh badI hff ha hpeq hcr2x0 hcr2x1 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf115 hep0 hchg hm hzd hres badI ha hpe0x0 hpeq hloss hsc0x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x2
        · exact transportLeaf116 hep0 hchg hzd hres badI ha hpe0x0 hpeq hloss hsc1x1 hsf hSeq hwr hsc1x0 hcr0x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf117 hchg hm hzd hres badI ha hpeq hg1c1x0 hloss hsc0x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf118 hchg hres badI hcf ha hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
          · exact transportLeaf119 hep0 hchg hpb1x0 hzd hdl hpb1x1 hh badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x2
          · exact transportLeaf120 hep0 hchg hpb2x0 hzd hdl hpb2x1 hh badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf121 hep0 hchg hm hyd hres hh badI hff ha hpe0x1 hpeq hg1c1x0 hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf122 hep0 hchg ho hyd hdl hh badI hff hpeq hg1c1x0 hloss hsc0x1 hmcap hsf hSeq hpe1x0 hcr1x0 hDeq hyy1 hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf123 hep0 hchg ho hyd hdl hh badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf124 hep0 hchg ho hpb1x0 hyd hdl hpb1x1 hh badI hcf hff hpeq hmp hg1c1x0 hloss hsf hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf125 hep0 hchg hm ho hyd hres hpb2x1 hh badI hcf hff hpeq hmp hg1c1x0 hloss hsf hSeq hwr hcr1x0 hDeq hyy1 hg1c1x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf126 hep0 hchg hm hyd hres hh badI hff ha hpe0x1 hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsf hSeq hDeq hyy1 hg1c1x2
      · exact transportLeaf127 hchg hyd hzd hres hh badI hff ha hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf128 hP ho hg1c2x0 hres hh badI hcf hff hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
        · exact transportLeaf129 hep0 hP ho hzd hg1c2x0 hres hh badI hcf hff hpe0x0 hpeq hchgLo hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf128 hP ho hg1c2x0 hres hh badI hcf hff hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf130 hg1c2x0 hres badI hcf ha hpeq hmp hchgLo hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x1 hg1c2x2
          · exact transportLeaf131 hep0 hpb1x0 hzd hg1c2x0 hdl hpb1x1 hh badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf132 hep0 hpb2x0 hzd hg1c2x0 hres hpb2x1 hh badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf133 hep0 hm hyd hg1c2x0 hres hh badI hff ha hpe0x1 hpeq hchgLo hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf134 hwp hg1c2x0 hres hh badI hff ha hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf135 hep0 ho hyd hg1c2x0 hdl hh badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf136 hep0 ho hpb1x0 hyd hg1c2x0 hdl hpb1x1 hh badI hcf hff hpeq hmp hchgLo hloss hsf hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf137 hep0 hm ho hyd hg1c2x0 hres hpb2x1 hh badI hcf hff hpeq hmp hchgLo hloss hsf hSeq hwr hcr1x0 hDeq hyy1 hg1c2x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf138 hep0 hm hyd hg1c2x0 hres hh badI hff ha hpe0x1 hpeq hcr2x0 hcr2x1 hchgLo hloss hsf hSeq hDeq hyy1 hg1c2x2
      · exact transportLeaf139 hyd hzd hg1c2x0 hres hh badI hff ha hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c2x2

private theorem transport6416_one_int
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
    24 * (loss - k) ≤ 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) := by
  by_contra! bad
  have badI : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (470) + 1 ≤ 24 * (loss - k) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf140 hh hres hep0 hchg hg hm hzd badI hff hpe0x1 hpeq hg1c0x0 hloss hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c0x1
      · exact transportLeaf141 hh hres hchg hg hm hzd badI hff hpeq hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf142 hh hres hep0 ha hchg hm hwp badI hff hpe0x1 hpeq hg1c0x0 hloss hsf hSeq hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf143 hh ho hep0 hchg hwp hdl badI hff hpeq hg1c0x0 hloss hsc0x1 hmcap hsf hSeq hpe1x0 hDeq hyy1 hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf144 hh hep0 ha hchg hg1_0 hyd hdl badI hcf hff hpeq hmp hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c0x1
          · exact transportLeaf145 hh ho hep0 hP hchg hdl hpb1x1 badI hcf hff hpeq hmp hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
          · exact transportLeaf146 hh hep0 hP ha hchg hdl hpb2x1 badI hcf hff hpeq hmp hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf147 hh hres hep0 hP hchg hm hwp badI hcf hff hpe0x1 hpeq hg1c0x0 hloss hsf hSeq hDeq hyy1 hg1c0x1
      · exact transportLeaf148 hh hres hchg hg hm hzd badI hff hpeq hcr2x1 hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf149 ho hep0 hP hchg hm hdl badI hcf hpeq hloss hsc0x1 hsf hSeq hDeq hg1c1x2
        · exact transportLeaf150 hep0 hchg hzd hdl badI hpe0x0 hpeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf151 hh hres hP ha hchg badI hcf hff hpeq hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf152 hres ha hchg badI hcf hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hpb0x1 hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x1 hg1c1x2
          · exact transportLeaf153 hh hres hep0 ha hchg hzd hpb1x1 badI hcf hpeq hmp hg1c1x0 hdeq hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c1x2
          · exact transportLeaf154 hh hep0 hchg hpb2x0 hzd hdl hpb2x1 badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf155 hh hres hep0 ha hchg hm hyd badI hff hpe0x1 hpeq hg1c1x0 hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf156 hh ho hep0 hchg hyd hdl badI hff hpeq hg1c1x0 hloss hsc0x1 hmcap hsf hSeq hpe1x0 hcr1x0 hDeq hyy1 hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf157 hh ho hep0 hchg hyd hdl badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf158 hh ho hep0 hchg hyd hdl hpb1x1 badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf159 hh ho hres hep0 hchg hyd hpb2x1 badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf160 hh ho hres hep0 hchg hm hyd badI hff hpe0x1 hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsf hSeq hDeq hyy1 hg1c1x2
      · exact transportLeaf161 hh ho hres hchg hyd hzd badI hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf162 hh hres hP ha hg1c2x0 badI hcf hff hpeq hchgLo hloss hsc0x1 hsf hSeq hDeq hyy1 hg1c2x2
        · exact transportLeaf163 hh hres hep0 hg hzd hg1c2x0 badI hff hpe0x0 hpeq hchgLo hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf164 hh hep0 ha hg hzd hg1c2x0 hdl badI hff hpeq hchgLo hloss hsc0x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf165 hep0 hzd hg1c2x0 hdl badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hpb0x1 hSeq hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf166 hh hep0 hzd hg1c2x0 hdl hpb1x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf167 hh hep0 ha hzd hg1c2x0 hdl hpb2x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf168 hh ho hres hep0 hm hyd hg1c2x0 badI hff hpe0x1 hpeq hchgLo hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf169 hh ho hep0 hyd hg1c2x0 hdl badI hff hpeq hchgLo hloss hsc0x1 hmcap hsf hSeq hpe1x0 hcr1x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf170 hh ho hep0 hyd hg1c2x0 hdl badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf171 hh ho hep0 hyd hg1c2x0 hdl hpb1x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf172 hh ho hres hep0 hm hyd hg1c2x0 hpb2x1 badI hcf hff hpeq hmp hchgLo hloss hsf hSeq hwr hcr1x0 hDeq hyy1 hg1c2x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf173 hh ho hres hep0 hm hyd hg1c2x0 badI hff hpe0x1 hpeq hcr2x0 hcr2x1 hchgLo hloss hsf hSeq hDeq hyy1 hg1c2x2
      · exact transportLeaf174 hh ho hres hyd hzd hg1c2x0 badI hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c2x2

private theorem transport6416_zero_int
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
    24 * (loss - k) ≤ 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) := by
  by_contra! bad
  have badI : 597 * x + 37 * chg + 153 * zz + 129 * sc + (-152) * k + (472) + 1 ≤ 24 * (loss - k) := by clear * - bad; omega
  have hyy0 : 0 ≤ yy := by clear * - hyy; rcases hyy with h | h <;> omega
  have hyy1 : yy ≤ 1 := by clear * - hyy; rcases hyy with h | h <;> omega
  have hep0 : 0 ≤ 2 * ep - m := by clear * - hep; rcases hep with h | h <;> omega
  have hep1 : 2 * ep - m ≤ 1 := by clear * - hep; rcases hep with h | h <;> omega
  rcases hg1c with ⟨hg1c0x0,hg1c0x1⟩ | ⟨hg1c1x0,hg1c1x1,hg1c1x2⟩ | ⟨hg1c2x0,hg1c2x1,hg1c2x2⟩
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf175 hh hres hep0 hchg hg hm hzd badI hff hpe0x1 hpeq hg1c0x0 hloss hmcap hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c0x1
      · exact transportLeaf176 hh hres hchg hg hm hzd badI hff hpeq hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr0x0 hDeq hyy1 hg1c0x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf177 hh hres hep0 ha hchg hm hwp badI hff hpe0x1 hpeq hg1c0x0 hloss hsf hSeq hDeq hyy1 hg1c0x1
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf178 hh hep0 ha hchg hwp hdl badI hff hpeq hg1c0x0 hloss hsc0x1 hmcap hsf hSeq hpe1x0 hDeq hyy1 hg1c0x1
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf179 hh ho hep0 hchg hwp hdl badI hcf hff hpeq hmp hg1c0x0 hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
          · exact transportLeaf180 hh hep0 hP ha hchg hdl hpb1x1 badI hcf hff hpeq hmp hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
          · exact transportLeaf181 hh hep0 hP ha hchg hdl hpb2x1 badI hcf hff hpeq hmp hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf182 hh hres hep0 hchg hg hm hzd badI hff hpe0x1 hpeq hcr2x1 hg1c0x0 hloss hmcap hsf hSeq hwr hDeq hyy1 hg1c0x1
      · exact transportLeaf183 hh hres hchg hg hm hzd badI hff hpeq hcr2x1 hg1c0x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c0x1
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf184 hh hres hchg hg hm hzd hsc0x0 badI hff hpeq hloss hsc0x1 hsf hSeq hwr hcr0x0 hDeq hyy1 hg1c1x2
        · exact transportLeaf185 hep0 hchg hzd hdl badI hpe0x0 hpeq hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf186 ho hep0 hP hchg hm hdl badI hcf hpeq hloss hsc0x1 hsf hSeq hDeq hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf187 hep0 hchg hzd hdl badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hmcap hsf hpb0x1 hSeq hwr hcr0x0 hDeq hg1c1x2
          · exact transportLeaf188 hh hep0 hchg hzd hdl hpb1x1 badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c1x2
          · exact transportLeaf189 hh hep0 hchg hpb2x0 hzd hdl hpb2x1 badI hcf hpeq hmp hg1c1x0 hloss hsc1x1 hsf hSeq hwr hcr0x0 hDeq hg1c1x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf190 hh hres hep0 ha hchg hm hyd badI hff hpe0x1 hpeq hg1c1x0 hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c1x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf191 hh ho hep0 hchg hyd hdl badI hff hpeq hg1c1x0 hloss hsc0x1 hmcap hsf hSeq hpe1x0 hcr1x0 hDeq hyy1 hg1c1x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf192 hh ho hep0 hchg hyd hdl badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf193 hh ho hep0 hchg hyd hdl hpb1x1 badI hcf hff hpeq hmp hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c1x2
          · exact transportLeaf194 hh ho hres hep0 hchg hm hyd hpb2x1 badI hcf hff hpeq hmp hg1c1x0 hloss hsf hSeq hwr hcr1x0 hDeq hyy1 hg1c1x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf195 hh ho hres hep0 hchg hm hyd badI hff hpe0x1 hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hsf hSeq hDeq hyy1 hg1c1x2
      · exact transportLeaf196 hh ho hres hchg hyd hzd badI hff hpeq hcr2x0 hcr2x1 hg1c1x0 hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c1x2
  · rcases hcr with ⟨hcr0x0,hcr0x1⟩ | ⟨hcr1x0,hcr1x1⟩ | ⟨hcr2x0,hcr2x1⟩
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf197 hh hres ha hg hzd hg1c2x0 badI hff hpeq hchgLo hloss hsc0x1 hsf hSeq hcr0x0 hDeq hyy1 hg1c2x2
        · exact transportLeaf198 hep0 hzd hg1c2x0 hdl badI hpe0x0 hpeq hchgLo hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf197 hh hres ha hg hzd hg1c2x0 badI hff hpeq hchgLo hloss hsc0x1 hsf hSeq hcr0x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf199 hep0 hzd hg1c2x0 hdl badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hpb0x1 hSeq hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf200 hh hep0 hzd hg1c2x0 hdl hpb1x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hmcap hsf hSeq hwr hcr0x0 hDeq hg1c2x2
          · exact transportLeaf201 hh hep0 ha hzd hg1c2x0 hdl hpb2x1 badI hcf hpeq hmp hchgLo hloss hsc1x1 hsf hSeq hpe1x0 hwr hcr0x0 hDeq hg1c2x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf202 hh ho hres hep0 hm hyd hg1c2x0 badI hff hpe0x1 hpeq hchgLo hloss hsf hSeq hcr1x0 hDeq hyy1 hg1c2x2
      · rcases hsc with ⟨hsc0x0,hsc0x1⟩ | ⟨hsc1x0,hsc1x1⟩
        · exact transportLeaf203 hh ho hep0 hyd hg1c2x0 hdl badI hff hpeq hchgLo hloss hsc0x1 hmcap hsf hSeq hpe1x0 hcr1x0 hDeq hyy1 hg1c2x2
        · rcases hpb with ⟨hpb0x0,hpb0x1⟩ | ⟨hpb1x0,hpb1x1⟩ | ⟨hpb2x0,hpb2x1⟩
          · exact transportLeaf204 hh ho hep0 hyd hg1c2x0 hdl badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hpb0x1 hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf205 hh ho hep0 hyd hg1c2x0 hdl hpb1x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
          · exact transportLeaf206 hh ho hres hep0 hyd hg1c2x0 hpb2x1 badI hcf hff hpeq hmp hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hcr1x0 hDeq hyy1 hg1c2x2
    · rcases hpe with ⟨hpe0x0,hpe0x1⟩ | hpe1x0
      · exact transportLeaf207 hh ho hres hep0 hm hyd hg1c2x0 badI hff hpe0x1 hpeq hcr2x0 hcr2x1 hchgLo hloss hsf hSeq hDeq hyy1 hg1c2x2
      · exact transportLeaf208 hh ho hres hyd hzd hg1c2x0 badI hff hpeq hcr2x0 hcr2x1 hchgLo hloss hmcap hsf hSeq hpe1x0 hwr hDeq hyy1 hg1c2x2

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

theorem TerminalPointRows.transport_cost_6416 {k : TerminalSiteKind} {n : TerminalPointNumbers}
    (data : TerminalPointRows k n) (charge : ℤ)
    (chargeNonnegative : 0 ≤ charge) (charge8 : n.secondNumerator - 8 ≤ charge)
    (g1Cases : n.secondNumerator = 0 ∨ n.secondNumerator = 8 ∨ 16 ≤ n.secondNumerator) :
    24 * n.signedCost ≤ 597 * n.terminalDenominator + 37 * charge + 153 * n.finalSource + 129 * n.resultantDirection + (-152) * n.determinant + k.transportBonus6416 := by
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.transportBonus6416, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := transport6416_exterior_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.transportBonus6416, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := transport6416_high_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.transportBonus6416, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := transport6416_exception_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.transportBonus6416, mul_zero, add_zero, sub_zero] at hsc hpe hpb ⊢
    have hgoal := transport6416_three_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.transportBonus6416, mul_one] at hsc hpe hpb ⊢
    have hgoal := transport6416_one_int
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
    simp only [TerminalSiteKind.lowAllowance, TerminalSiteKind.transportBonus6416, mul_one] at hsc hpe hpb ⊢
    have hgoal := transport6416_zero_int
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
