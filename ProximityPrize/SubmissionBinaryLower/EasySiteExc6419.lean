import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
private theorem algebraicCut (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc bb u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 : ℤ)
    (r0 : (g1 ≥ 0))
    (r1 : (zd ≥ 0))
    (r2 : (k = (2 * kr)))
    (d0a : ((g1 - (16 * u0)) ≥ 0))
    (r3 : ((g1 - (16 * u0)) = 0))
    (d1b : (2 > ((m + 1) - (2 * u1))))
    (r5 : (g ≥ 0))
    (r6 : (sc = ((k + R) - g1)))
    (d2a : (u2 ≤ po))
    (d2b : (u2 ≤ sr))
    (r7 : (u2 ≤ kr))
    (r8 : (fw = ((wp + R) - g1)))
    (r9 : (loss ≤ (u3 + 0)))
    (r10 : (h ≥ 0))
    (r11 : (o = ((2 * e2) + zz)))
    (r12 : (loss = (-(o + (2 * fw)))))
    (r13 : (zz ≤ 1))
    (r14 : (yd ≥ 0))
    (r15 : (th = (o + (2 * g))))
    (r16 : ((a + h) = ((2 * o) + yy)))
    (r17 : (a ≥ 1))
    (r18 : (zz = u4))
    (r20 : (x = (e2 + wp)))
    (r21 : (V = (kr - (2 * x))))
    (r22 : (k ≥ ((2 * u1) - 0)))
    (r23 : (po = (a + (2 * R))))
    (r25 : (yy ≤ 1))
    (r26 : (((a + zz) + (4 * sc)) ≥ 0))
    (r27 : ((((((4 * u6) + 0) + V) + sc) + zz) ≤ (bb + 3)))
    (r28 : (P = (e2 + (2 * wp))))
    (d7a : (u7 ≤ (((((((4 * u6) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V)))
    (d7b : (u7 ≤ (((((((((4 * u6) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V)))
    (r29 : (u7 ≤ (bb + 3)))
    (r30 : (u8 ≤ wp))
    (r31 : (bb ≥ 0))
    (r32 : (fw = ((sr - o) - g)))
    (d10a : (((u9 + 1) - (2 * u10)) ≥ 0))
    (d10b : (2 > ((u9 + 1) - (2 * u10))))
    (r33 : ((((g - 0) - R) - u10) ≤ P))
    (r4 : ((u1 ≤ (th - m))) ∨ (((((th - m) - 0) - a) = (2 * R))))
    (d2c : ((u2 = po)) ∨ ((u2 = sr)))
    (d3c : ((((2 * m) - th) ≤ 0) ∧ (0 = u3)) ∨ ((¬ (((2 * m) - th) ≤ 0)) ∧ (u3 = ((2 * m) - th))))
    (d4c : ((g1 > 0) ∧ (1 = u4)) ∨ ((¬ (g1 > 0)) ∧ (0 = u4)))
    (d6c : (((-V) ≤ 0) ∧ (0 = u6)) ∨ ((¬ ((-V) ≤ 0)) ∧ (u6 = (-V))))
    (d7c : ((u7 = (((((((4 * u6) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V))) ∨ ((u7 = (((((((((4 * u6) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V))))
    (d8c : ((u8 = (g + zd))) ∨ ((u8 = (g1 + yd))))
    (d9c : (((((th - u1) - h) - 0) ≤ 0) ∧ (0 = u9)) ∨ ((¬ ((((th - u1) - h) - 0) ≤ 0)) ∧ (u9 = (((th - u1) - h) - 0)))) : (((15 * g1) + (44 * u6)) ≤ (((((52 * x) + (4 * R)) + (11 * bb)) + 0) - 0)) := by
  by_contra neg
  have d1bz : (((-1:ℤ) * m) + (2 * u1)) ≥ 0 := by clear * - d1b; omega
  have d10bz : (((-1:ℤ) * u9) + (2 * u10)) ≥ 0 := by clear * - d10b; omega
  have negz : ((-1:ℤ) + (15 * g1) + (44 * u6) + ((-52:ℤ) * x) + ((-4:ℤ) * R) + ((-11:ℤ) * bb)) ≥ 0 := by clear * - neg; omega
  rcases d2c with d2ch0b0 | d2ch1b0
  ·
    rcases d3c with ⟨d3ch0b0,d3ch0b1⟩ | ⟨d3ch1b0,d3ch1b1⟩
    ·
      by_cases sp1 : (zz ≤ 0)
      ·
        have cg3raw : 0 ≤ 816 * (1 + ((-3:ℤ) * R) + ((-2:ℤ) * bb) + ((-1:ℤ) * e2) + (2 * fw) + (6 * g1) + ((-2:ℤ) * kr) + o + po + ((-10:ℤ) * u0) + ((-1:ℤ) * u2) + (8 * u6) + ((-1:ℤ) * wp) + ((-11:ℤ) * x) + ((-1:ℤ) * zz)) + (608) := by linarith only [r0,r2,d0a,r6,d2a,r7,r8,r9,r11,r12,r17,r20,r21,r23,r27,negz,d3ch0b1,sp1]
        have cg3 : 0 ≤ (1 + ((-3:ℤ) * R) + ((-2:ℤ) * bb) + ((-1:ℤ) * e2) + (2 * fw) + (6 * g1) + ((-2:ℤ) * kr) + o + po + ((-10:ℤ) * u0) + ((-1:ℤ) * u2) + (8 * u6) + ((-1:ℤ) * wp) + ((-11:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg3raw; omega
        have cg5raw : 0 ≤ 816 * ((-1:ℤ) + ((-3:ℤ) * R) + ((-4:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (7 * g1) + o + po + ((-3:ℤ) * u0) + ((-1:ℤ) * u2) + (16 * u6) + ((-1:ℤ) * wp) + ((-19:ℤ) * x) + ((-2:ℤ) * zz)) + (512) := by linarith only [r0,r2,d0a,r6,d2a,r7,r8,r9,r11,r12,r17,r20,r21,r23,r27,negz,d3ch0b1,sp1]
        have cg5 : 0 ≤ ((-1:ℤ) + ((-3:ℤ) * R) + ((-4:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (7 * g1) + o + po + ((-3:ℤ) * u0) + ((-1:ℤ) * u2) + (16 * u6) + ((-1:ℤ) * wp) + ((-19:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg5raw; omega
        have cg6raw : 0 ≤ 4 * ((-1:ℤ) + a + g1 + (3 * sc) + ((-12:ℤ) * u0)) + (3) := by linarith only [r0,d0a,r17,r26,sp1]
        have cg6 : 0 ≤ ((-1:ℤ) + a + g1 + (3 * sc) + ((-12:ℤ) * u0)) := by clear * - cg6raw; omega
        have cg9raw : 0 ≤ 880 * ((-1:ℤ) + ((-5:ℤ) * R) + ((-3:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (7 * g1) + ((-1:ℤ) * kr) + o + (2 * po) + (3 * sc) + ((-3:ℤ) * u0) + ((-2:ℤ) * u2) + (12 * u6) + ((-1:ℤ) * wp) + ((-15:ℤ) * x) + ((-2:ℤ) * zz)) + (728) := by linarith only [r0,r2,d0a,r6,d2a,r7,r8,r11,r17,r21,r23,r26,r27,sp1,cg5]
        have cg9 : 0 ≤ ((-1:ℤ) + ((-5:ℤ) * R) + ((-3:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (7 * g1) + ((-1:ℤ) * kr) + o + (2 * po) + (3 * sc) + ((-3:ℤ) * u0) + ((-2:ℤ) * u2) + (12 * u6) + ((-1:ℤ) * wp) + ((-15:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg9raw; omega
        have cg13raw : 0 ≤ 8 * (((-5:ℤ) * R) + ((-3:ℤ) * bb) + ((-4:ℤ) * e2) + (2 * fw) + (9 * g1) + ((-2:ℤ) * kr) + (2 * o) + (2 * po) + sc + ((-3:ℤ) * u0) + ((-2:ℤ) * u2) + (12 * u6) + ((-2:ℤ) * wp) + ((-16:ℤ) * x) + ((-4:ℤ) * zz)) + (7) := by linarith only [r0,r2,r6,d2a,r8,r9,r11,r12,r20,r21,r27,d3ch0b1,sp1,cg5,cg9]
        have cg13 : 0 ≤ (((-5:ℤ) * R) + ((-3:ℤ) * bb) + ((-4:ℤ) * e2) + (2 * fw) + (9 * g1) + ((-2:ℤ) * kr) + (2 * o) + (2 * po) + sc + ((-3:ℤ) * u0) + ((-2:ℤ) * u2) + (12 * u6) + ((-2:ℤ) * wp) + ((-16:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg13raw; omega
        have cg14raw : 0 ≤ 8 * ((-1:ℤ) + ((-5:ℤ) * R) + ((-3:ℤ) * bb) + ((-4:ℤ) * e2) + (2 * fw) + (8 * g1) + ((-1:ℤ) * kr) + (2 * o) + (2 * po) + (2 * sc) + ((-3:ℤ) * u0) + ((-2:ℤ) * u2) + (12 * u6) + ((-2:ℤ) * wp) + ((-15:ℤ) * x) + ((-3:ℤ) * zz)) + (6) := by linarith only [r0,d2a,r8,r9,r11,r12,r20,r21,r27,d3ch0b1,cg5,cg9]
        have cg14 : 0 ≤ ((-1:ℤ) + ((-5:ℤ) * R) + ((-3:ℤ) * bb) + ((-4:ℤ) * e2) + (2 * fw) + (8 * g1) + ((-1:ℤ) * kr) + (2 * o) + (2 * po) + (2 * sc) + ((-3:ℤ) * u0) + ((-2:ℤ) * u2) + (12 * u6) + ((-2:ℤ) * wp) + ((-15:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg14raw; omega
        have cg15raw : 0 ≤ 8 * (1 + ((-4:ℤ) * R) + ((-3:ℤ) * bb) + ((-4:ℤ) * e2) + (2 * fw) + (8 * g1) + ((-2:ℤ) * kr) + (2 * o) + (2 * po) + ((-3:ℤ) * u0) + ((-2:ℤ) * u2) + (12 * u6) + ((-2:ℤ) * wp) + ((-16:ℤ) * x) + ((-4:ℤ) * zz)) + (5) := by linarith only [r0,r2,r6,d2a,r8,r9,r11,r12,r20,r21,r27,d3ch0b1,sp1,cg5,cg9]
        have cg15 : 0 ≤ (1 + ((-4:ℤ) * R) + ((-3:ℤ) * bb) + ((-4:ℤ) * e2) + (2 * fw) + (8 * g1) + ((-2:ℤ) * kr) + (2 * o) + (2 * po) + ((-3:ℤ) * u0) + ((-2:ℤ) * u2) + (12 * u6) + ((-2:ℤ) * wp) + ((-16:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg15raw; omega
        have cg23raw : 0 ≤ 96 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-3:ℤ) * bb) + ((-6:ℤ) * e2) + (3 * fw) + (11 * g1) + ((-3:ℤ) * kr) + (3 * o) + (2 * po) + (2 * sc) + ((-18:ℤ) * u0) + ((-2:ℤ) * u2) + (12 * u6) + ((-3:ℤ) * wp) + ((-15:ℤ) * x) + ((-5:ℤ) * zz)) + (64) := by linarith only [r0,r2,d0a,r6,r8,r9,r11,r12,r20,d3ch0b1,sp1,cg13,cg14]
        have cg23 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-3:ℤ) * bb) + ((-6:ℤ) * e2) + (3 * fw) + (11 * g1) + ((-3:ℤ) * kr) + (3 * o) + (2 * po) + (2 * sc) + ((-18:ℤ) * u0) + ((-2:ℤ) * u2) + (12 * u6) + ((-3:ℤ) * wp) + ((-15:ℤ) * x) + ((-5:ℤ) * zz)) := by clear * - cg23raw; omega
        have cg25raw : 0 ≤ 720 * ((-2:ℤ) + ((-3:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (6 * g1) + ((-2:ℤ) * kr) + o + po + (2 * sc) + ((-21:ℤ) * u0) + ((-1:ℤ) * u2) + (4 * u6) + ((-1:ℤ) * wp) + ((-5:ℤ) * x) + ((-2:ℤ) * zz)) + (336) := by linarith only [r0,r2,d0a,r6,d2a,r7,r17,r23,sp1,cg6,cg23]
        have cg25 : 0 ≤ ((-2:ℤ) + ((-3:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (6 * g1) + ((-2:ℤ) * kr) + o + po + (2 * sc) + ((-21:ℤ) * u0) + ((-1:ℤ) * u2) + (4 * u6) + ((-1:ℤ) * wp) + ((-5:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg25raw; omega
        have cg26raw : 0 ≤ 720 * ((-3:ℤ) + ((-5:ℤ) * R) + a + ((-2:ℤ) * bb) + ((-4:ℤ) * e2) + (2 * fw) + (9 * g1) + ((-2:ℤ) * kr) + (2 * o) + (2 * po) + (3 * sc) + ((-26:ℤ) * u0) + ((-2:ℤ) * u2) + (8 * u6) + ((-2:ℤ) * wp) + ((-10:ℤ) * x) + ((-4:ℤ) * zz)) + (672) := by linarith only [r0,r2,d0a,r6,d2a,r7,r17,r23,sp1,cg6,cg23]
        have cg26 : 0 ≤ ((-3:ℤ) + ((-5:ℤ) * R) + a + ((-2:ℤ) * bb) + ((-4:ℤ) * e2) + (2 * fw) + (9 * g1) + ((-2:ℤ) * kr) + (2 * o) + (2 * po) + (3 * sc) + ((-26:ℤ) * u0) + ((-2:ℤ) * u2) + (8 * u6) + ((-2:ℤ) * wp) + ((-10:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg26raw; omega
        have cg27raw : 0 ≤ 720 * ((-2:ℤ) + ((-2:ℤ) * R) + a + (2 * g1) + ((-1:ℤ) * kr) + po + (3 * sc) + ((-13:ℤ) * u0) + ((-1:ℤ) * u2)) + (288) := by linarith only [r0,r2,d0a,r6,d2a,r7,r17,r23,cg6]
        have cg27 : 0 ≤ ((-2:ℤ) + ((-2:ℤ) * R) + a + (2 * g1) + ((-1:ℤ) * kr) + po + (3 * sc) + ((-13:ℤ) * u0) + ((-1:ℤ) * u2)) := by clear * - cg27raw; omega
        have cg28raw : 0 ≤ 720 * ((-2:ℤ) + ((-6:ℤ) * R) + ((-2:ℤ) * bb) + ((-4:ℤ) * e2) + (2 * fw) + (9 * g1) + ((-2:ℤ) * kr) + (2 * o) + (3 * po) + (4 * sc) + ((-25:ℤ) * u0) + ((-3:ℤ) * u2) + (8 * u6) + ((-2:ℤ) * wp) + ((-10:ℤ) * x) + ((-4:ℤ) * zz)) + (384) := by linarith only [r0,r2,d0a,r6,d2a,r7,r17,r23,sp1,cg6,cg23]
        have cg28 : 0 ≤ ((-2:ℤ) + ((-6:ℤ) * R) + ((-2:ℤ) * bb) + ((-4:ℤ) * e2) + (2 * fw) + (9 * g1) + ((-2:ℤ) * kr) + (2 * o) + (3 * po) + (4 * sc) + ((-25:ℤ) * u0) + ((-3:ℤ) * u2) + (8 * u6) + ((-2:ℤ) * wp) + ((-10:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg28raw; omega
        have cg32raw : 0 ≤ 176 * ((-2:ℤ) + ((-7:ℤ) * R) + a + ((-2:ℤ) * bb) + ((-7:ℤ) * e2) + (5 * fw) + (13 * g1) + ((-5:ℤ) * kr) + (4 * o) + (2 * po) + (3 * sc) + ((-30:ℤ) * u0) + ((-2:ℤ) * u2) + (8 * u6) + ((-4:ℤ) * wp) + ((-10:ℤ) * x) + ((-6:ℤ) * zz)) + (112) := by linarith only [r0,r2,d0a,r6,d2a,r8,r9,r11,r12,r17,r20,r21,r27,d3ch0b1,sp1,cg23,cg25]
        have cg32 : 0 ≤ ((-2:ℤ) + ((-7:ℤ) * R) + a + ((-2:ℤ) * bb) + ((-7:ℤ) * e2) + (5 * fw) + (13 * g1) + ((-5:ℤ) * kr) + (4 * o) + (2 * po) + (3 * sc) + ((-30:ℤ) * u0) + ((-2:ℤ) * u2) + (8 * u6) + ((-4:ℤ) * wp) + ((-10:ℤ) * x) + ((-6:ℤ) * zz)) := by clear * - cg32raw; omega
        have cg33raw : 0 ≤ 48 * ((-2:ℤ) + ((-4:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-3:ℤ) * e2) + (3 * fw) + (8 * g1) + ((-3:ℤ) * kr) + (2 * o) + po + (2 * sc) + ((-28:ℤ) * u0) + ((-1:ℤ) * u2) + (4 * u6) + ((-2:ℤ) * wp) + ((-5:ℤ) * x) + ((-3:ℤ) * zz)) + (16) := by linarith only [r0,r2,d0a,r6,r8,r9,r12,r17,d3ch0b1,sp1,cg25,cg32]
        have cg33 : 0 ≤ ((-2:ℤ) + ((-4:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-3:ℤ) * e2) + (3 * fw) + (8 * g1) + ((-3:ℤ) * kr) + (2 * o) + po + (2 * sc) + ((-28:ℤ) * u0) + ((-1:ℤ) * u2) + (4 * u6) + ((-2:ℤ) * wp) + ((-5:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg33raw; omega
        have cg37raw : 0 ≤ 480 * ((-2:ℤ) + ((-7:ℤ) * R) + ((-3:ℤ) * bb) + ((-6:ℤ) * e2) + (3 * fw) + (13 * g1) + ((-4:ℤ) * kr) + (3 * o) + (3 * po) + (3 * sc) + ((-33:ℤ) * u0) + ((-3:ℤ) * u2) + (12 * u6) + ((-3:ℤ) * wp) + ((-15:ℤ) * x) + ((-6:ℤ) * zz)) + (320) := by linarith only [r0,r2,d0a,r6,d2a,r7,r23,sp1,cg23,cg26,cg28]
        have cg37 : 0 ≤ ((-2:ℤ) + ((-7:ℤ) * R) + ((-3:ℤ) * bb) + ((-6:ℤ) * e2) + (3 * fw) + (13 * g1) + ((-4:ℤ) * kr) + (3 * o) + (3 * po) + (3 * sc) + ((-33:ℤ) * u0) + ((-3:ℤ) * u2) + (12 * u6) + ((-3:ℤ) * wp) + ((-15:ℤ) * x) + ((-6:ℤ) * zz)) := by clear * - cg37raw; omega
        have cg41raw : 0 ≤ 288 * ((-2:ℤ) + ((-6:ℤ) * R) + ((-2:ℤ) * bb) + ((-4:ℤ) * e2) + (5 * fw) + (11 * g1) + ((-3:ℤ) * kr) + (3 * o) + (2 * po) + (2 * sc) + ((-29:ℤ) * u0) + ((-2:ℤ) * u2) + (8 * u6) + ((-3:ℤ) * wp) + ((-10:ℤ) * x) + ((-4:ℤ) * zz)) + (240) := by linarith only [r0,r2,d0a,r6,r7,r8,r9,r11,r12,r20,r23,d3ch0b1,sp1,cg3,cg33,cg37]
        have cg41 : 0 ≤ ((-2:ℤ) + ((-6:ℤ) * R) + ((-2:ℤ) * bb) + ((-4:ℤ) * e2) + (5 * fw) + (11 * g1) + ((-3:ℤ) * kr) + (3 * o) + (2 * po) + (2 * sc) + ((-29:ℤ) * u0) + ((-2:ℤ) * u2) + (8 * u6) + ((-3:ℤ) * wp) + ((-10:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg41raw; omega
        have cg44raw : 0 ≤ 176 * ((-4:ℤ) + ((-6:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-2:ℤ) * e2) + (4 * fw) + (9 * g1) + ((-3:ℤ) * kr) + (2 * o) + (3 * po) + (4 * sc) + ((-38:ℤ) * u0) + ((-3:ℤ) * u2) + (4 * u6) + ((-2:ℤ) * wp) + ((-5:ℤ) * x) + ((-2:ℤ) * zz)) + (168) := by linarith only [r0,r2,d0a,r6,d2a,r7,r8,r9,r12,r17,r23,d3ch0b1,cg27,cg41]
        have cg44 : 0 ≤ ((-4:ℤ) + ((-6:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-2:ℤ) * e2) + (4 * fw) + (9 * g1) + ((-3:ℤ) * kr) + (2 * o) + (3 * po) + (4 * sc) + ((-38:ℤ) * u0) + ((-3:ℤ) * u2) + (4 * u6) + ((-2:ℤ) * wp) + ((-5:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg44raw; omega
        have cg45raw : 0 ≤ 176 * ((-3:ℤ) + ((-3:ℤ) * R) + a + (3 * g1) + ((-2:ℤ) * kr) + (2 * po) + (3 * sc) + ((-18:ℤ) * u0) + ((-2:ℤ) * u2)) + (160) := by linarith only [r0,r2,d0a,r6,d2a,r7,r17,r23,cg27]
        have cg45 : 0 ≤ ((-3:ℤ) + ((-3:ℤ) * R) + a + (3 * g1) + ((-2:ℤ) * kr) + (2 * po) + (3 * sc) + ((-18:ℤ) * u0) + ((-2:ℤ) * u2)) := by clear * - cg45raw; omega
        have cg48raw : 0 ≤ 2 * ((-2:ℤ) + ((-2:ℤ) * R) + a + ((-1:ℤ) * e2) + fw + (2 * g1) + ((-2:ℤ) * kr) + o + po + (4 * sc) + ((-9:ℤ) * u0) + ((-1:ℤ) * u2)) + (1) := by linarith only [r2,r6,r9,r11,r12,r26,d3ch0b1,cg45]
        have cg48 : 0 ≤ ((-2:ℤ) + ((-2:ℤ) * R) + a + ((-1:ℤ) * e2) + fw + (2 * g1) + ((-2:ℤ) * kr) + o + po + (4 * sc) + ((-9:ℤ) * u0) + ((-1:ℤ) * u2)) := by clear * - cg48raw; omega
        have cg54raw : 0 ≤ 320 * ((-3:ℤ) + ((-7:ℤ) * R) + a + ((-4:ℤ) * e2) + (4 * fw) + (9 * g1) + ((-4:ℤ) * kr) + (3 * o) + (4 * po) + (5 * sc) + ((-41:ℤ) * u0) + ((-4:ℤ) * u2) + ((-2:ℤ) * wp) + ((-2:ℤ) * x) + ((-3:ℤ) * zz)) + (288) := by linarith only [r0,r2,d0a,r6,d2a,r7,r8,r11,r20,r21,r23,r27,cg44,cg48]
        have cg54 : 0 ≤ ((-3:ℤ) + ((-7:ℤ) * R) + a + ((-4:ℤ) * e2) + (4 * fw) + (9 * g1) + ((-4:ℤ) * kr) + (3 * o) + (4 * po) + (5 * sc) + ((-41:ℤ) * u0) + ((-4:ℤ) * u2) + ((-2:ℤ) * wp) + ((-2:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg54raw; omega
        have cg58raw : 0 ≤ 224 * ((-1:ℤ) + ((-4:ℤ) * R) + ((-2:ℤ) * e2) + (2 * fw) + (5 * g1) + ((-2:ℤ) * kr) + o + (2 * po) + (2 * sc) + ((-13:ℤ) * u0) + ((-2:ℤ) * u2) + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) + (32) := by linarith only [r0,r2,d0a,r6,d2a,r7,r8,r11,r20,r23,cg54]
        have cg58 : 0 ≤ ((-1:ℤ) + ((-4:ℤ) * R) + ((-2:ℤ) * e2) + (2 * fw) + (5 * g1) + ((-2:ℤ) * kr) + o + (2 * po) + (2 * sc) + ((-13:ℤ) * u0) + ((-2:ℤ) * u2) + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg58raw; omega
        have cg73raw : 0 ≤ 32 * ((-1:ℤ) + ((-2:ℤ) * R) + ((-2:ℤ) * e2) + fw + (3 * g1) + ((-1:ℤ) * kr) + o + po + sc + ((-12:ℤ) * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) + (16) := by linarith only [r0,d0a,r11,cg58]
        have cg73 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * R) + ((-2:ℤ) * e2) + fw + (3 * g1) + ((-1:ℤ) * kr) + o + po + sc + ((-12:ℤ) * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg73raw; omega
        linarith only [cg73,cg44,cg15,d3ch0b1,d2ch0b0,negz,r27,r23,r21,r20,r17,r12,r11,r9,r8,r7,r6,r3,r2]
      ·
        have sp1z : ((-1:ℤ) + zz) ≥ 0 := by clear * - sp1; omega
        by_cases sp75 : (fw ≤ (-1:ℤ))
        ·
          by_cases sp76 : (u6 ≤ (-1:ℤ))
          ·
            by_cases sp77 : (x ≤ (-1:ℤ))
            ·
              linarith only [sp77,d3ch0b1,d2ch0b0,negz,r27,r23,r21,r20,r17,r13,r12,r11,r9,r8,r7,r6,r2,r0]
            ·
              have sp77z : x ≥ 0 := by clear * - sp77; omega
              have cg78raw : 0 ≤ 1296 * (1 + ((-4:ℤ) * R) + ((-2:ℤ) * bb) + (6 * g1) + ((-2:ℤ) * kr) + po + ((-15:ℤ) * u0) + ((-1:ℤ) * u2) + (8 * u6) + ((-12:ℤ) * x) + ((-1:ℤ) * zz)) + (960) := by linarith only [r0,r2,d0a,r6,d2a,r7,r13,r17,r21,r23,r27,negz,sp77z]
              have cg78 : 0 ≤ (1 + ((-4:ℤ) * R) + ((-2:ℤ) * bb) + (6 * g1) + ((-2:ℤ) * kr) + po + ((-15:ℤ) * u0) + ((-1:ℤ) * u2) + (8 * u6) + ((-12:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg78raw; omega
              have cg82raw : 0 ≤ 352 * (((-1:ℤ) * R) + (2 * g1) + po + ((-16:ℤ) * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * zz)) + (288) := by linarith only [r0,r2,d0a,r6,d2a,r7,r13,r17,r21,r23,r27,sp77z,cg78]
              have cg82 : 0 ≤ (((-1:ℤ) * R) + (2 * g1) + po + ((-16:ℤ) * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * zz)) := by clear * - cg82raw; omega
              have cg84raw : 0 ≤ 352 * (1 + ((-1:ℤ) * R) + (2 * g1) + ((-1:ℤ) * kr) + po + ((-16:ℤ) * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * x) + ((-1:ℤ) * zz)) + (160) := by linarith only [r0,r2,d0a,r6,d2a,r7,r13,r17,r21,r23,r27,sp77z,cg78]
              have cg84 : 0 ≤ (1 + ((-1:ℤ) * R) + (2 * g1) + ((-1:ℤ) * kr) + po + ((-16:ℤ) * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg84raw; omega
              have cg89raw : 0 ≤ 144 * (((-1:ℤ) * R) + (2 * g1) + ((-1:ℤ) * kr) + po + sc + ((-9:ℤ) * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * zz)) + (128) := by linarith only [r0,r2,d0a,r6,d2a,r7,r13,r23,r26,cg82]
              have cg89 : 0 ≤ (((-1:ℤ) * R) + (2 * g1) + ((-1:ℤ) * kr) + po + sc + ((-9:ℤ) * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * zz)) := by clear * - cg89raw; omega
              have cg90raw : 0 ≤ 28 * (((-3:ℤ) * R) + ((-2:ℤ) * e2) + fw + (4 * g1) + ((-1:ℤ) * kr) + o + (2 * po) + sc + ((-26:ℤ) * u0) + ((-2:ℤ) * u2) + ((-1:ℤ) * wp) + ((-3:ℤ) * zz)) + (23) := by linarith only [r2,d0a,r6,d2a,r7,r8,r9,r11,r12,r13,r17,r20,r23,d3ch0b1,cg84,cg89]
              have cg90 : 0 ≤ (((-3:ℤ) * R) + ((-2:ℤ) * e2) + fw + (4 * g1) + ((-1:ℤ) * kr) + o + (2 * po) + sc + ((-26:ℤ) * u0) + ((-2:ℤ) * u2) + ((-1:ℤ) * wp) + ((-3:ℤ) * zz)) := by clear * - cg90raw; omega
              linarith only [cg90,cg84,sp1z,cg89,d3ch0b1,d2ch0b0,r26,r23,r20,r12,r11,r9,r8,r7,r6,r3,r2]
          ·
            by_cases sp95 : (x ≤ (-1:ℤ))
            ·
              linarith only [sp95,d3ch0b1,d2ch0b0,negz,r27,r23,r21,r20,r17,r13,r12,r11,r9,r8,r7,r6,r2,r0]
            ·
              have sp95z : x ≥ 0 := by clear * - sp95; omega
              have cg96raw : 0 ≤ 1296 * (1 + ((-4:ℤ) * R) + ((-2:ℤ) * bb) + (6 * g1) + ((-2:ℤ) * kr) + po + ((-15:ℤ) * u0) + ((-1:ℤ) * u2) + (8 * u6) + ((-12:ℤ) * x) + ((-1:ℤ) * zz)) + (960) := by linarith only [r0,r2,d0a,r6,d2a,r7,r13,r17,r21,r23,r27,negz,sp95z]
              have cg96 : 0 ≤ (1 + ((-4:ℤ) * R) + ((-2:ℤ) * bb) + (6 * g1) + ((-2:ℤ) * kr) + po + ((-15:ℤ) * u0) + ((-1:ℤ) * u2) + (8 * u6) + ((-12:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg96raw; omega
              have cg100raw : 0 ≤ 352 * (((-1:ℤ) * R) + (2 * g1) + po + ((-16:ℤ) * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * zz)) + (288) := by linarith only [r0,r2,d0a,r6,d2a,r7,r13,r17,r21,r23,r27,sp95z,cg96]
              have cg100 : 0 ≤ (((-1:ℤ) * R) + (2 * g1) + po + ((-16:ℤ) * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * zz)) := by clear * - cg100raw; omega
              have cg102raw : 0 ≤ 352 * (1 + ((-1:ℤ) * R) + (2 * g1) + ((-1:ℤ) * kr) + po + ((-16:ℤ) * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * x) + ((-1:ℤ) * zz)) + (160) := by linarith only [r0,r2,d0a,r6,d2a,r7,r13,r17,r21,r23,r27,sp95z,cg96]
              have cg102 : 0 ≤ (1 + ((-1:ℤ) * R) + (2 * g1) + ((-1:ℤ) * kr) + po + ((-16:ℤ) * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg102raw; omega
              have cg107raw : 0 ≤ 144 * (((-1:ℤ) * R) + (2 * g1) + ((-1:ℤ) * kr) + po + sc + ((-9:ℤ) * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * zz)) + (128) := by linarith only [r0,r2,d0a,r6,d2a,r7,r13,r23,r26,cg100]
              have cg107 : 0 ≤ (((-1:ℤ) * R) + (2 * g1) + ((-1:ℤ) * kr) + po + sc + ((-9:ℤ) * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * zz)) := by clear * - cg107raw; omega
              have cg108raw : 0 ≤ 28 * (((-3:ℤ) * R) + ((-2:ℤ) * e2) + fw + (4 * g1) + ((-1:ℤ) * kr) + o + (2 * po) + sc + ((-26:ℤ) * u0) + ((-2:ℤ) * u2) + ((-1:ℤ) * wp) + ((-3:ℤ) * zz)) + (23) := by linarith only [r2,d0a,r6,d2a,r7,r8,r9,r11,r12,r13,r17,r20,r23,d3ch0b1,cg102,cg107]
              have cg108 : 0 ≤ (((-3:ℤ) * R) + ((-2:ℤ) * e2) + fw + (4 * g1) + ((-1:ℤ) * kr) + o + (2 * po) + sc + ((-26:ℤ) * u0) + ((-2:ℤ) * u2) + ((-1:ℤ) * wp) + ((-3:ℤ) * zz)) := by clear * - cg108raw; omega
              linarith only [cg102,cg108,cg107,sp1z,d3ch0b1,d2ch0b0,r26,r23,r20,r12,r11,r9,r8,r7,r6,r3,r2]
        ·
          have sp75z : fw ≥ 0 := by clear * - sp75; omega
          by_cases sp113 : (u6 ≤ (-1:ℤ))
          ·
            by_cases sp114 : (P ≤ (-1:ℤ))
            ·
              linarith only [sp75z,sp114,d3ch0b1,d2ch0b0,negz,r28,r27,r23,r21,r20,r17,r13,r12,r11,r9,r8,r7,r6,r2,r0]
            ·
              have sp114z : P ≥ 0 := by clear * - sp114; omega
              by_cases sp115 : (fw ≤ 0)
              ·
                have cg116raw : 0 ≤ 1776 * (1 + P + ((-4:ℤ) * R) + ((-1:ℤ) * e2) + fw + (4 * g1) + ((-2:ℤ) * kr) + po + ((-1:ℤ) * u0) + ((-1:ℤ) * u2) + ((-2:ℤ) * wp) + ((-2:ℤ) * x) + ((-1:ℤ) * zz)) + (1632) := by linarith only [r0,r2,d0a,r6,d2a,r7,r8,r13,r17,r20,r21,r23,r27,r28,negz,sp75z,sp114z]
                have cg116 : 0 ≤ (1 + P + ((-4:ℤ) * R) + ((-1:ℤ) * e2) + fw + (4 * g1) + ((-2:ℤ) * kr) + po + ((-1:ℤ) * u0) + ((-1:ℤ) * u2) + ((-2:ℤ) * wp) + ((-2:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg116raw; omega
                have cg123raw : 0 ≤ 160 * (P + ((-1:ℤ) * R) + ((-1:ℤ) * e2) + fw + (2 * g1) + po + ((-16:ℤ) * u0) + ((-1:ℤ) * u2) + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) + (128) := by linarith only [r0,d0a,d2a,r7,r8,r13,r17,r20,r23,r28,sp75z,sp114z,cg116]
                have cg123 : 0 ≤ (P + ((-1:ℤ) * R) + ((-1:ℤ) * e2) + fw + (2 * g1) + po + ((-16:ℤ) * u0) + ((-1:ℤ) * u2) + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg123raw; omega
                have cg124raw : 0 ≤ 240 * (2 + P + ((-2:ℤ) * R) + a + ((-4:ℤ) * bb) + ((-1:ℤ) * e2) + fw + (8 * g1) + ((-1:ℤ) * kr) + po + (3 * sc) + ((-16:ℤ) * u0) + ((-1:ℤ) * u2) + (16 * u6) + ((-2:ℤ) * wp) + ((-21:ℤ) * x) + ((-1:ℤ) * zz)) + (186) := by linarith only [r0,r2,d0a,r6,d2a,r13,r17,r21,r26,r27,r28,negz,sp75z,cg123]
                have cg124 : 0 ≤ (2 + P + ((-2:ℤ) * R) + a + ((-4:ℤ) * bb) + ((-1:ℤ) * e2) + fw + (8 * g1) + ((-1:ℤ) * kr) + po + (3 * sc) + ((-16:ℤ) * u0) + ((-1:ℤ) * u2) + (16 * u6) + ((-2:ℤ) * wp) + ((-21:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg124raw; omega
                have cg129raw : 0 ≤ 8 * (a + g1 + (3 * sc) + ((-8:ℤ) * u0)) + (4) := by linarith only [r0,d0a,r13,r17,r26]
                have cg129 : 0 ≤ (a + g1 + (3 * sc) + ((-8:ℤ) * u0)) := by clear * - cg129raw; omega
                have cg130raw : 0 ≤ 8 * ((-1:ℤ) + P + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + fw + (2 * g1) + ((-1:ℤ) * kr) + po + sc + ((-12:ℤ) * u0) + ((-1:ℤ) * u2) + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) + (6) := by linarith only [r0,r2,d0a,r6,d2a,r13,r17,r26,r28,sp75z,cg123]
                have cg130 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + fw + (2 * g1) + ((-1:ℤ) * kr) + po + sc + ((-12:ℤ) * u0) + ((-1:ℤ) * u2) + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg130raw; omega
                have cg133raw : 0 ≤ 208 * (4 + (2 * P) + ((-3:ℤ) * R) + a + ((-3:ℤ) * bb) + ((-2:ℤ) * e2) + (2 * fw) + (10 * g1) + ((-3:ℤ) * kr) + (2 * po) + (3 * sc) + ((-30:ℤ) * u0) + ((-2:ℤ) * u2) + (12 * u6) + ((-4:ℤ) * wp) + ((-18:ℤ) * x) + ((-3:ℤ) * zz)) + (184) := by linarith only [r0,r2,d0a,r6,d2a,r13,r17,r21,r26,r27,r28,sp75z,cg123,cg124]
                have cg133 : 0 ≤ (4 + (2 * P) + ((-3:ℤ) * R) + a + ((-3:ℤ) * bb) + ((-2:ℤ) * e2) + (2 * fw) + (10 * g1) + ((-3:ℤ) * kr) + (2 * po) + (3 * sc) + ((-30:ℤ) * u0) + ((-2:ℤ) * u2) + (12 * u6) + ((-4:ℤ) * wp) + ((-18:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg133raw; omega
                have cg136raw : 0 ≤ 2 * (3 + P + ((-2:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-1:ℤ) * e2) + fw + (7 * g1) + ((-3:ℤ) * kr) + po + (3 * sc) + ((-27:ℤ) * u0) + ((-1:ℤ) * u2) + (4 * u6) + ((-2:ℤ) * wp) + ((-8:ℤ) * x) + ((-2:ℤ) * zz)) + (1) := by linarith only [r0,r2,d0a,r6,r21,r27,cg129,cg133]
                have cg136 : 0 ≤ (3 + P + ((-2:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-1:ℤ) * e2) + fw + (7 * g1) + ((-3:ℤ) * kr) + po + (3 * sc) + ((-27:ℤ) * u0) + ((-1:ℤ) * u2) + (4 * u6) + ((-2:ℤ) * wp) + ((-8:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg136raw; omega
                have cg137raw : 0 ≤ 2 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) + (1) := by linarith only [r9,r11,r12,r13,d3ch0b1]
                have cg137 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) := by clear * - cg137raw; omega
                linarith only [cg123,cg130,sp115,cg136,cg137,sp1z,d2ch0b0,negz,r28,r27,r23,r21,r20,r11,r8,r7,r6,r3,r2]
              ·
                by_cases sp142 : (x ≤ (-1:ℤ))
                ·
                  linarith only [sp142,d3ch0b1,d2ch0b0,negz,r27,r23,r21,r20,r17,r13,r12,r11,r9,r8,r7,r6,r2,r0]
                ·
                  have sp142z : x ≥ 0 := by clear * - sp142; omega
                  have cg145raw : 0 ≤ 1296 * (((-1:ℤ) * R) + ((-2:ℤ) * bb) + (4 * g1) + po + ((-13:ℤ) * u0) + ((-1:ℤ) * u2) + (8 * u6) + ((-9:ℤ) * x) + ((-1:ℤ) * zz)) + (1008) := by linarith only [r0,r2,d0a,r6,d2a,r7,r13,r17,r21,r23,r27,negz,sp142z]
                  have cg145 : 0 ≤ (((-1:ℤ) * R) + ((-2:ℤ) * bb) + (4 * g1) + po + ((-13:ℤ) * u0) + ((-1:ℤ) * u2) + (8 * u6) + ((-9:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg145raw; omega
                  have cg151raw : 0 ≤ 1586 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) + (793) := by linarith only [r9,r11,r12,r13,d3ch0b1]
                  have cg151 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) := by clear * - cg151raw; omega
                  have cg158raw : 0 ≤ 96 * (((-1:ℤ) * R) + ((-1:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (4 * g1) + o + po + ((-16:ℤ) * u0) + ((-1:ℤ) * u2) + (4 * u6) + ((-1:ℤ) * wp) + ((-4:ℤ) * x) + ((-2:ℤ) * zz)) + (48) := by linarith only [r0,d0a,d2a,r8,r11,r13,r20,cg145,cg151]
                  have cg158 : 0 ≤ (((-1:ℤ) * R) + ((-1:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (4 * g1) + o + po + ((-16:ℤ) * u0) + ((-1:ℤ) * u2) + (4 * u6) + ((-1:ℤ) * wp) + ((-4:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg158raw; omega
                  have cg162raw : 0 ≤ 80 * ((-1:ℤ) + ((-2:ℤ) * R) + (2 * g1) + ((-1:ℤ) * kr) + po + sc + ((-15:ℤ) * u0) + ((-1:ℤ) * u2)) + (40) := by linarith only [r0,r2,d0a,r6,d2a,r7,r13,r17,r23,r26]
                  have cg162 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * R) + (2 * g1) + ((-1:ℤ) * kr) + po + sc + ((-15:ℤ) * u0) + ((-1:ℤ) * u2)) := by clear * - cg162raw; omega
                  linarith only [cg162,cg151,cg158,sp1z,d2ch0b0,negz,r27,r26,r23,r21,r20,r11,r8,r7,r6,r3,r2]
          ·
            by_cases sp165 : (P ≤ (-1:ℤ))
            ·
              linarith only [sp75z,sp165,d3ch0b1,d2ch0b0,negz,r28,r27,r23,r21,r20,r17,r13,r12,r11,r9,r8,r7,r6,r2,r0]
            ·
              have sp165z : P ≥ 0 := by clear * - sp165; omega
              by_cases sp166 : (fw ≤ 0)
              ·
                have cg167raw : 0 ≤ 1776 * (1 + P + ((-4:ℤ) * R) + ((-1:ℤ) * e2) + fw + (4 * g1) + ((-2:ℤ) * kr) + po + ((-1:ℤ) * u0) + ((-1:ℤ) * u2) + ((-2:ℤ) * wp) + ((-2:ℤ) * x) + ((-1:ℤ) * zz)) + (1632) := by linarith only [r0,r2,d0a,r6,d2a,r7,r8,r13,r17,r20,r21,r23,r27,r28,negz,sp75z,sp165z]
                have cg167 : 0 ≤ (1 + P + ((-4:ℤ) * R) + ((-1:ℤ) * e2) + fw + (4 * g1) + ((-2:ℤ) * kr) + po + ((-1:ℤ) * u0) + ((-1:ℤ) * u2) + ((-2:ℤ) * wp) + ((-2:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg167raw; omega
                have cg174raw : 0 ≤ 160 * (P + ((-1:ℤ) * R) + ((-1:ℤ) * e2) + fw + (2 * g1) + po + ((-16:ℤ) * u0) + ((-1:ℤ) * u2) + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) + (128) := by linarith only [r0,d0a,d2a,r7,r8,r13,r17,r20,r23,r28,sp75z,sp165z,cg167]
                have cg174 : 0 ≤ (P + ((-1:ℤ) * R) + ((-1:ℤ) * e2) + fw + (2 * g1) + po + ((-16:ℤ) * u0) + ((-1:ℤ) * u2) + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg174raw; omega
                have cg175raw : 0 ≤ 240 * (2 + P + ((-2:ℤ) * R) + a + ((-4:ℤ) * bb) + ((-1:ℤ) * e2) + fw + (8 * g1) + ((-1:ℤ) * kr) + po + (3 * sc) + ((-16:ℤ) * u0) + ((-1:ℤ) * u2) + (16 * u6) + ((-2:ℤ) * wp) + ((-21:ℤ) * x) + ((-1:ℤ) * zz)) + (186) := by linarith only [r0,r2,d0a,r6,d2a,r13,r17,r21,r26,r27,r28,negz,sp75z,cg174]
                have cg175 : 0 ≤ (2 + P + ((-2:ℤ) * R) + a + ((-4:ℤ) * bb) + ((-1:ℤ) * e2) + fw + (8 * g1) + ((-1:ℤ) * kr) + po + (3 * sc) + ((-16:ℤ) * u0) + ((-1:ℤ) * u2) + (16 * u6) + ((-2:ℤ) * wp) + ((-21:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg175raw; omega
                have cg180raw : 0 ≤ 8 * (a + g1 + (3 * sc) + ((-8:ℤ) * u0)) + (4) := by linarith only [r0,d0a,r13,r17,r26]
                have cg180 : 0 ≤ (a + g1 + (3 * sc) + ((-8:ℤ) * u0)) := by clear * - cg180raw; omega
                have cg181raw : 0 ≤ 8 * ((-1:ℤ) + P + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + fw + (2 * g1) + ((-1:ℤ) * kr) + po + sc + ((-12:ℤ) * u0) + ((-1:ℤ) * u2) + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) + (6) := by linarith only [r0,r2,d0a,r6,d2a,r13,r17,r26,r28,sp75z,cg174]
                have cg181 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + fw + (2 * g1) + ((-1:ℤ) * kr) + po + sc + ((-12:ℤ) * u0) + ((-1:ℤ) * u2) + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg181raw; omega
                have cg184raw : 0 ≤ 208 * (4 + (2 * P) + ((-3:ℤ) * R) + a + ((-3:ℤ) * bb) + ((-2:ℤ) * e2) + (2 * fw) + (10 * g1) + ((-3:ℤ) * kr) + (2 * po) + (3 * sc) + ((-30:ℤ) * u0) + ((-2:ℤ) * u2) + (12 * u6) + ((-4:ℤ) * wp) + ((-18:ℤ) * x) + ((-3:ℤ) * zz)) + (184) := by linarith only [r0,r2,d0a,r6,d2a,r13,r17,r21,r26,r27,r28,sp75z,cg174,cg175]
                have cg184 : 0 ≤ (4 + (2 * P) + ((-3:ℤ) * R) + a + ((-3:ℤ) * bb) + ((-2:ℤ) * e2) + (2 * fw) + (10 * g1) + ((-3:ℤ) * kr) + (2 * po) + (3 * sc) + ((-30:ℤ) * u0) + ((-2:ℤ) * u2) + (12 * u6) + ((-4:ℤ) * wp) + ((-18:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg184raw; omega
                have cg187raw : 0 ≤ 2 * (3 + P + ((-2:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-1:ℤ) * e2) + fw + (7 * g1) + ((-3:ℤ) * kr) + po + (3 * sc) + ((-27:ℤ) * u0) + ((-1:ℤ) * u2) + (4 * u6) + ((-2:ℤ) * wp) + ((-8:ℤ) * x) + ((-2:ℤ) * zz)) + (1) := by linarith only [r0,r2,d0a,r6,r21,r27,cg180,cg184]
                have cg187 : 0 ≤ (3 + P + ((-2:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-1:ℤ) * e2) + fw + (7 * g1) + ((-3:ℤ) * kr) + po + (3 * sc) + ((-27:ℤ) * u0) + ((-1:ℤ) * u2) + (4 * u6) + ((-2:ℤ) * wp) + ((-8:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg187raw; omega
                have cg188raw : 0 ≤ 2 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) + (1) := by linarith only [r9,r11,r12,r13,d3ch0b1]
                have cg188 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) := by clear * - cg188raw; omega
                linarith only [cg188,cg174,cg187,sp166,sp1z,cg181,d2ch0b0,negz,r28,r27,r23,r21,r20,r11,r8,r7,r6,r3,r2]
              ·
                by_cases sp193 : (x ≤ (-1:ℤ))
                ·
                  linarith only [sp193,d3ch0b1,d2ch0b0,negz,r27,r23,r21,r20,r17,r13,r12,r11,r9,r8,r7,r6,r2,r0]
                ·
                  have sp193z : x ≥ 0 := by clear * - sp193; omega
                  have cg196raw : 0 ≤ 1296 * (1 + ((-4:ℤ) * R) + ((-7:ℤ) * bb) + (12 * g1) + ((-2:ℤ) * kr) + po + ((-3:ℤ) * u0) + ((-1:ℤ) * u2) + (28 * u6) + ((-35:ℤ) * x) + ((-1:ℤ) * zz)) + (720) := by linarith only [r0,r2,d0a,r6,d2a,r7,r13,r17,r21,r23,r27,negz,sp193z]
                  have cg196 : 0 ≤ (1 + ((-4:ℤ) * R) + ((-7:ℤ) * bb) + (12 * g1) + ((-2:ℤ) * kr) + po + ((-3:ℤ) * u0) + ((-1:ℤ) * u2) + (28 * u6) + ((-35:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg196raw; omega
                  have cg197raw : 0 ≤ 1296 * (((-1:ℤ) * R) + ((-1:ℤ) * bb) + (3 * g1) + po + ((-15:ℤ) * u0) + ((-1:ℤ) * u2) + (4 * u6) + ((-4:ℤ) * x) + ((-1:ℤ) * zz)) + (1056) := by linarith only [r0,r2,d0a,r6,d2a,r7,r13,r17,r21,r23,r27,negz,sp193z]
                  have cg197 : 0 ≤ (((-1:ℤ) * R) + ((-1:ℤ) * bb) + (3 * g1) + po + ((-15:ℤ) * u0) + ((-1:ℤ) * u2) + (4 * u6) + ((-4:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg197raw; omega
                  have cg199raw : 0 ≤ 4 * ((-1:ℤ) + a + g1 + sc + ((-8:ℤ) * u0)) + (2) := by linarith only [r0,d0a,r13,r17,r26]
                  have cg199 : 0 ≤ ((-1:ℤ) + a + g1 + sc + ((-8:ℤ) * u0)) := by clear * - cg199raw; omega
                  have cg204raw : 0 ≤ 80 * ((-2:ℤ) + ((-1:ℤ) * R) + a + (2 * g1) + ((-1:ℤ) * kr) + po + sc + ((-13:ℤ) * u0) + ((-1:ℤ) * u2)) + (64) := by linarith only [r0,r2,d0a,r6,d2a,r7,r17,r23,cg199]
                  have cg204 : 0 ≤ ((-2:ℤ) + ((-1:ℤ) * R) + a + (2 * g1) + ((-1:ℤ) * kr) + po + sc + ((-13:ℤ) * u0) + ((-1:ℤ) * u2)) := by clear * - cg204raw; omega
                  have cg208raw : 0 ≤ 2 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) + (1) := by linarith only [r9,r11,r12,r13,d3ch0b1]
                  have cg208 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) := by clear * - cg208raw; omega
                  have cg209raw : 0 ≤ 48 * (2 + ((-2:ℤ) * R) + ((-2:ℤ) * e2) + fw + (4 * g1) + ((-2:ℤ) * kr) + o + po + ((-17:ℤ) * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * wp) + ((-1:ℤ) * x) + ((-3:ℤ) * zz)) + (40) := by linarith only [r0,r2,d0a,r6,d2a,r8,r9,r11,r12,r13,r20,r21,r27,d3ch0b1,cg197]
                  have cg209 : 0 ≤ (2 + ((-2:ℤ) * R) + ((-2:ℤ) * e2) + fw + (4 * g1) + ((-2:ℤ) * kr) + o + po + ((-17:ℤ) * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * wp) + ((-1:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg209raw; omega
                  linarith only [cg208,cg196,sp1z,cg204,cg209,d2ch0b0,r27,r26,r23,r21,r20,r11,r8,r7,r6,r3,r2]
    ·
      have d3ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d3ch1b0; omega
      rcases d4c with ⟨d4ch0b0,d4ch0b1⟩ | ⟨d4ch1b0,d4ch1b1⟩
      ·
        have d4ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d4ch0b0; omega
        rcases d9c with ⟨d9ch0b0,d9ch0b1⟩ | ⟨d9ch1b0,d9ch1b1⟩
        ·
          have cg213raw : 0 ≤ 2 * (fw + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * u10) + u3) + (1) := by linarith only [r9,r12,r15,d3ch1b1,d10a,d9ch0b1]
          have cg213 : 0 ≤ (fw + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * u10) + u3) := by clear * - cg213raw; omega
          have cg220raw : 0 ≤ 48 * ((-1:ℤ) + g1 + ((-8:ℤ) * u0)) + (24) := by linarith only [d0a,d4ch0b0z]
          have cg220 : 0 ≤ ((-1:ℤ) + g1 + ((-8:ℤ) * u0)) := by clear * - cg220raw; omega
          have cg223raw : 0 ≤ 6 * ((-1:ℤ) + fw + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + th + ((-12:ℤ) * u0) + u3) + (3) := by linarith only [d0a,r9,r12,r15,d3ch1b1,cg220]
          have cg223 : 0 ≤ ((-1:ℤ) + fw + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + th + ((-12:ℤ) * u0) + u3) := by clear * - cg223raw; omega
          have cg229raw : 0 ≤ 120 * ((-1:ℤ) + g1 + ((-12:ℤ) * u0)) + (60) := by linarith only [d0a,cg220]
          have cg229 : 0 ≤ ((-1:ℤ) + g1 + ((-12:ℤ) * u0)) := by clear * - cg229raw; omega
          have cg238raw : 0 ≤ 4 * ((-1:ℤ) + a + fw + ((-1:ℤ) * g) + ((-1:ℤ) * m) + sc + th + u10 + u3 + ((-1:ℤ) * u9)) + (2) := by linarith only [r9,r12,r13,r15,r17,r26,d3ch1b1,d10bz,d9ch0b1]
          have cg238 : 0 ≤ ((-1:ℤ) + a + fw + ((-1:ℤ) * g) + ((-1:ℤ) * m) + sc + th + u10 + u3 + ((-1:ℤ) * u9)) := by clear * - cg238raw; omega
          have cg246raw : 0 ≤ 24 * ((-1:ℤ) + (2 * fw) + ((-2:ℤ) * g) + g1 + ((-2:ℤ) * m) + (2 * th) + ((-15:ℤ) * u0) + (2 * u3)) + (18) := by linarith only [d0a,r9,r12,r15,d3ch1b1,cg223]
          have cg246 : 0 ≤ ((-1:ℤ) + (2 * fw) + ((-2:ℤ) * g) + g1 + ((-2:ℤ) * m) + (2 * th) + ((-15:ℤ) * u0) + (2 * u3)) := by clear * - cg246raw; omega
          have cg251raw : 0 ≤ 264 * ((-1:ℤ) + g1 + ((-14:ℤ) * u0)) + (132) := by linarith only [d0a,cg229]
          have cg251 : 0 ≤ ((-1:ℤ) + g1 + ((-14:ℤ) * u0)) := by clear * - cg251raw; omega
          have cg259raw : 0 ≤ 48 * ((-1:ℤ) + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + fw + ((-2:ℤ) * m) + o + po + (4 * sc) + th + u1 + ((-1:ℤ) * u2) + u3 + ((-1:ℤ) * u9)) + (42) := by linarith only [d1bz,d2a,d2b,r11,r13,r17,r23,r26,d3ch1b1,r32,d9ch0b1,cg213,cg238]
          have cg259 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + fw + ((-2:ℤ) * m) + o + po + (4 * sc) + th + u1 + ((-1:ℤ) * u2) + u3 + ((-1:ℤ) * u9)) := by clear * - cg259raw; omega
          have cg263raw : 0 ≤ 36 * ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-1:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + o + po + th + ((-10:ℤ) * u0) + ((-1:ℤ) * u2) + u3 + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) + (21) := by linarith only [d0a,d2a,d2b,r8,r11,r13,r17,r23,r28,r32,r33,cg213,cg246,cg251]
          have cg263 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-1:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + o + po + th + ((-10:ℤ) * u0) + ((-1:ℤ) * u2) + u3 + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg263raw; omega
          have cg265raw : 0 ≤ 36 * ((-1:ℤ) + g1 + ((-15:ℤ) * u0)) + (18) := by linarith only [d0a,cg251]
          have cg265 : 0 ≤ ((-1:ℤ) + g1 + ((-15:ℤ) * u0)) := by clear * - cg265raw; omega
          have cg271raw : 0 ≤ 4 * ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + o + po + th + ((-5:ℤ) * u0) + ((-1:ℤ) * u2) + u3 + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) + (2) := by linarith only [d2a,r8,r9,r11,r12,r15,d3ch1b1,r28,cg263]
          have cg271 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + o + po + th + ((-5:ℤ) * u0) + ((-1:ℤ) * u2) + u3 + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg271raw; omega
          have cg280raw : 0 ≤ 78 * (P + ((-3:ℤ) * R) + ((-4:ℤ) * e2) + (3 * fw) + ((-1:ℤ) * g) + (4 * g1) + ((-2:ℤ) * kr) + ((-3:ℤ) * m) + (2 * o) + (2 * po) + sc + (2 * th) + ((-16:ℤ) * u0) + ((-2:ℤ) * u2) + (2 * u3) + ((-1:ℤ) * u9) + ((-3:ℤ) * wp) + ((-1:ℤ) * x) + ((-3:ℤ) * zz)) + (74) := by linarith only [r2,d0a,r6,d2a,d2b,r8,r11,r13,r20,r21,r22,r23,r26,r27,d3ch1b1,r32,r33,negz,d9ch0b1,cg213,cg259,cg265,cg271]
          have cg280 : 0 ≤ (P + ((-3:ℤ) * R) + ((-4:ℤ) * e2) + (3 * fw) + ((-1:ℤ) * g) + (4 * g1) + ((-2:ℤ) * kr) + ((-3:ℤ) * m) + (2 * o) + (2 * po) + sc + (2 * th) + ((-16:ℤ) * u0) + ((-2:ℤ) * u2) + (2 * u3) + ((-1:ℤ) * u9) + ((-3:ℤ) * wp) + ((-1:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg280raw; omega
          have cg281raw : 0 ≤ 6 * ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + fw + g1 + o + po + ((-5:ℤ) * u0) + ((-1:ℤ) * u2) + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) + (5) := by linarith only [d2a,d2b,r8,r11,r13,r17,r23,r28,r32,d10a,r33,d9ch0b1,cg265]
          have cg281 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + fw + g1 + o + po + ((-5:ℤ) * u0) + ((-1:ℤ) * u2) + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg281raw; omega
          have cg283raw : 0 ≤ 6 * ((-1:ℤ) * u10) + (3) := by linarith only [d10a,d9ch0b1]
          have cg283 : 0 ≤ ((-1:ℤ) * u10) := by clear * - cg283raw; omega
          linarith only [cg283,cg280,cg281,cg265,d2ch0b0,d9ch0b1,negz,d4ch0b1,r33,r22,r23,r2,r11,r26,r3,d1bz,r18,r6,r8,r27,r20,r21,d2b,r28,r32,d3ch1b1]
        ·
          have d9ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u1) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d9ch1b0; omega
          have cg288raw : 0 ≤ 16 * ((-1:ℤ) + g1 + ((-8:ℤ) * u0)) + (8) := by linarith only [d0a,d4ch0b0z]
          have cg288 : 0 ≤ ((-1:ℤ) + g1 + ((-8:ℤ) * u0)) := by clear * - cg288raw; omega
          have cg289raw : 0 ≤ 16 * ((-1:ℤ) + ((-1:ℤ) * R) + ((-1:ℤ) * e2) + fw + g1 + ((-2:ℤ) * m) + o + po + th + ((-15:ℤ) * u0) + u1 + ((-1:ℤ) * u2) + u3 + ((-1:ℤ) * zz)) + (15) := by linarith only [d0a,d1bz,d2a,d2b,r9,r11,r12,r13,r15,r17,r23,d3ch1b1,r32,d4ch0b0z]
          have cg289 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + ((-1:ℤ) * e2) + fw + g1 + ((-2:ℤ) * m) + o + po + th + ((-15:ℤ) * u0) + u1 + ((-1:ℤ) * u2) + u3 + ((-1:ℤ) * zz)) := by clear * - cg289raw; omega
          have cg291raw : 0 ≤ 648 * (2 + P + ((-2:ℤ) * e2) + ((-2:ℤ) * g) + (2 * g1) + h + k + ((-2:ℤ) * kr) + ((-10:ℤ) * u0) + ((-1:ℤ) * u1) + u9 + ((-1:ℤ) * wp) + ((-1:ℤ) * x) + ((-2:ℤ) * zz)) + (386) := by linarith only [r2,d0a,r6,r10,r11,r13,r15,r20,r21,r22,r27,r28,d10a,r33,negz,d9ch1b1,cg288]
          have cg291 : 0 ≤ (2 + P + ((-2:ℤ) * e2) + ((-2:ℤ) * g) + (2 * g1) + h + k + ((-2:ℤ) * kr) + ((-10:ℤ) * u0) + ((-1:ℤ) * u1) + u9 + ((-1:ℤ) * wp) + ((-1:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg291raw; omega
          have cg292raw : 0 ≤ 648 * (2 + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + ((-1:ℤ) * g) + (3 * g1) + h + ((-2:ℤ) * kr) + ((-11:ℤ) * u0) + ((-1:ℤ) * u10) + u9 + ((-2:ℤ) * wp) + ((-2:ℤ) * x) + ((-2:ℤ) * zz)) + (579) := by linarith only [r2,d0a,r6,r10,r11,r13,r15,r20,r21,r22,r27,r28,d10a,r33,negz,d9ch1b1,cg288]
          have cg292 : 0 ≤ (2 + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + ((-1:ℤ) * g) + (3 * g1) + h + ((-2:ℤ) * kr) + ((-11:ℤ) * u0) + ((-1:ℤ) * u10) + u9 + ((-2:ℤ) * wp) + ((-2:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg292raw; omega
          have cg293raw : 0 ≤ 648 * ((-1:ℤ) + g1 + ((-12:ℤ) * u0)) + (324) := by linarith only [d0a,cg288]
          have cg293 : 0 ≤ ((-1:ℤ) + g1 + ((-12:ℤ) * u0)) := by clear * - cg293raw; omega
          have cg298raw : 0 ≤ 88 * (1 + P + ((-3:ℤ) * e2) + fw + ((-1:ℤ) * g) + g1 + k + ((-2:ℤ) * kr) + ((-1:ℤ) * m) + o + th + ((-5:ℤ) * u0) + ((-1:ℤ) * u1) + ((-1:ℤ) * u10) + u3 + u9 + ((-2:ℤ) * wp) + ((-2:ℤ) * zz)) + (44) := by linarith only [r2,r9,r11,r12,r13,r20,d3ch1b1,r28,d10a,d9ch1b0z,cg291]
          have cg298 : 0 ≤ (1 + P + ((-3:ℤ) * e2) + fw + ((-1:ℤ) * g) + g1 + k + ((-2:ℤ) * kr) + ((-1:ℤ) * m) + o + th + ((-5:ℤ) * u0) + ((-1:ℤ) * u1) + ((-1:ℤ) * u10) + u3 + u9 + ((-2:ℤ) * wp) + ((-2:ℤ) * zz)) := by clear * - cg298raw; omega
          have cg299raw : 0 ≤ 88 * (1 + (2 * P) + ((-2:ℤ) * R) + ((-4:ℤ) * bb) + ((-4:ℤ) * e2) + fw + ((-2:ℤ) * g) + (9 * g1) + h + k + ((-3:ℤ) * kr) + ((-2:ℤ) * m) + o + po + th + ((-19:ℤ) * u0) + ((-1:ℤ) * u2) + u3 + (16 * u6) + u9 + ((-3:ℤ) * wp) + ((-20:ℤ) * x) + ((-3:ℤ) * zz)) + (59) := by linarith only [r2,d0a,d1bz,d2a,r8,r9,r10,r11,r12,r13,r15,r20,d3ch1b1,r28,d10a,r33,negz,d9ch1b1,d9ch1b0z,cg289,cg291,cg292]
          have cg299 : 0 ≤ (1 + (2 * P) + ((-2:ℤ) * R) + ((-4:ℤ) * bb) + ((-4:ℤ) * e2) + fw + ((-2:ℤ) * g) + (9 * g1) + h + k + ((-3:ℤ) * kr) + ((-2:ℤ) * m) + o + po + th + ((-19:ℤ) * u0) + ((-1:ℤ) * u2) + u3 + (16 * u6) + u9 + ((-3:ℤ) * wp) + ((-20:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg299raw; omega
          have cg300raw : 0 ≤ 2 * ((-1:ℤ) + fw + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + th + ((-14:ℤ) * u0) + u3) + (1) := by linarith only [d0a,r9,r12,r15,d3ch1b1,cg293]
          have cg300 : 0 ≤ ((-1:ℤ) + fw + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + th + ((-14:ℤ) * u0) + u3) := by clear * - cg300raw; omega
          have cg301raw : 0 ≤ 32 * (2 + (2 * P) + ((-1:ℤ) * R) + ((-1:ℤ) * bb) + ((-5:ℤ) * e2) + (2 * fw) + ((-3:ℤ) * g) + (5 * g1) + (2 * h) + (2 * k) + ((-3:ℤ) * kr) + ((-1:ℤ) * m) + o + po + ((-21:ℤ) * u0) + ((-1:ℤ) * u1) + ((-1:ℤ) * u2) + u3 + (4 * u6) + (2 * u9) + ((-4:ℤ) * wp) + ((-5:ℤ) * x) + ((-4:ℤ) * zz)) + (23) := by linarith only [r2,d0a,d1bz,d2a,r8,r9,r10,r11,r12,r13,r15,r20,r22,r28,r33,d9ch1b1,cg289,cg291,cg293,cg298,cg299]
          have cg301 : 0 ≤ (2 + (2 * P) + ((-1:ℤ) * R) + ((-1:ℤ) * bb) + ((-5:ℤ) * e2) + (2 * fw) + ((-3:ℤ) * g) + (5 * g1) + (2 * h) + (2 * k) + ((-3:ℤ) * kr) + ((-1:ℤ) * m) + o + po + ((-21:ℤ) * u0) + ((-1:ℤ) * u1) + ((-1:ℤ) * u2) + u3 + (4 * u6) + (2 * u9) + ((-4:ℤ) * wp) + ((-5:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg301raw; omega
          have cg306raw : 0 ≤ 88 * ((-1:ℤ) + P + ((-2:ℤ) * R) + ((-4:ℤ) * bb) + ((-3:ℤ) * e2) + (3 * fw) + ((-2:ℤ) * g) + (7 * g1) + h + k + ((-2:ℤ) * kr) + ((-4:ℤ) * m) + o + po + (2 * th) + ((-20:ℤ) * u0) + (2 * u1) + ((-2:ℤ) * u10) + ((-1:ℤ) * u2) + (3 * u3) + (16 * u6) + (2 * u9) + ((-3:ℤ) * wp) + ((-18:ℤ) * x) + ((-1:ℤ) * zz)) + (46) := by linarith only [r2,d0a,d1bz,d2a,r8,r9,r10,r11,r12,r13,r15,r20,d3ch1b1,r28,d10a,negz,d9ch1b1,d9ch1b0z,cg289,cg298,cg300]
          have cg306 : 0 ≤ ((-1:ℤ) + P + ((-2:ℤ) * R) + ((-4:ℤ) * bb) + ((-3:ℤ) * e2) + (3 * fw) + ((-2:ℤ) * g) + (7 * g1) + h + k + ((-2:ℤ) * kr) + ((-4:ℤ) * m) + o + po + (2 * th) + ((-20:ℤ) * u0) + (2 * u1) + ((-2:ℤ) * u10) + ((-1:ℤ) * u2) + (3 * u3) + (16 * u6) + (2 * u9) + ((-3:ℤ) * wp) + ((-18:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg306raw; omega
          have cg313raw : 0 ≤ 20 * ((-2:ℤ) + P + ((-2:ℤ) * R) + ((-3:ℤ) * bb) + ((-3:ℤ) * e2) + (4 * fw) + ((-3:ℤ) * g) + (8 * g1) + (2 * k) + ((-3:ℤ) * kr) + ((-5:ℤ) * m) + o + po + (4 * th) + ((-44:ℤ) * u0) + ((-1:ℤ) * u1) + ((-2:ℤ) * u10) + ((-1:ℤ) * u2) + (4 * u3) + (12 * u6) + (2 * u9) + ((-3:ℤ) * wp) + ((-14:ℤ) * x) + ((-2:ℤ) * zz)) + (18) := by linarith only [r2,d0a,r6,d2a,r8,r9,r12,r13,r15,r21,r22,r27,d3ch1b1,d10a,d9ch1b1,d9ch1b0z,cg298,cg300,cg306]
          have cg313 : 0 ≤ ((-2:ℤ) + P + ((-2:ℤ) * R) + ((-3:ℤ) * bb) + ((-3:ℤ) * e2) + (4 * fw) + ((-3:ℤ) * g) + (8 * g1) + (2 * k) + ((-3:ℤ) * kr) + ((-5:ℤ) * m) + o + po + (4 * th) + ((-44:ℤ) * u0) + ((-1:ℤ) * u1) + ((-2:ℤ) * u10) + ((-1:ℤ) * u2) + (4 * u3) + (12 * u6) + (2 * u9) + ((-3:ℤ) * wp) + ((-14:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg313raw; omega
          have cg317raw : 0 ≤ 16 * (1 + P + ((-2:ℤ) * R) + ((-3:ℤ) * e2) + (5 * fw) + ((-4:ℤ) * g) + (6 * g1) + k + ((-4:ℤ) * kr) + ((-4:ℤ) * m) + o + po + (4 * th) + ((-41:ℤ) * u0) + ((-1:ℤ) * u1) + ((-3:ℤ) * u10) + ((-1:ℤ) * u2) + (4 * u3) + (3 * u9) + ((-3:ℤ) * wp) + ((-2:ℤ) * x) + ((-3:ℤ) * zz)) + (14) := by linarith only [r2,d0a,r6,d2a,r8,r9,r12,r13,r15,r21,r27,d3ch1b1,d10a,d9ch1b1,d9ch1b0z,cg298,cg300,cg313]
          have cg317 : 0 ≤ (1 + P + ((-2:ℤ) * R) + ((-3:ℤ) * e2) + (5 * fw) + ((-4:ℤ) * g) + (6 * g1) + k + ((-4:ℤ) * kr) + ((-4:ℤ) * m) + o + po + (4 * th) + ((-41:ℤ) * u0) + ((-1:ℤ) * u1) + ((-3:ℤ) * u10) + ((-1:ℤ) * u2) + (4 * u3) + (3 * u9) + ((-3:ℤ) * wp) + ((-2:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg317raw; omega
          have cg320raw : 0 ≤ 116 * ((-2:ℤ) + P + ((-2:ℤ) * R) + ((-2:ℤ) * bb) + ((-3:ℤ) * e2) + (6 * fw) + ((-5:ℤ) * g) + (9 * g1) + h + (2 * k) + ((-4:ℤ) * kr) + ((-7:ℤ) * m) + o + po + (5 * th) + ((-68:ℤ) * u0) + ((-2:ℤ) * u10) + ((-1:ℤ) * u2) + (6 * u3) + (8 * u6) + (3 * u9) + ((-3:ℤ) * wp) + ((-10:ℤ) * x) + ((-3:ℤ) * zz)) + (114) := by linarith only [r2,d0a,r6,d2a,r8,r9,r11,r12,r13,r15,r20,r21,r27,d3ch1b1,r28,d9ch1b1,cg300,cg301,cg313,cg317]
          have cg320 : 0 ≤ ((-2:ℤ) + P + ((-2:ℤ) * R) + ((-2:ℤ) * bb) + ((-3:ℤ) * e2) + (6 * fw) + ((-5:ℤ) * g) + (9 * g1) + h + (2 * k) + ((-4:ℤ) * kr) + ((-7:ℤ) * m) + o + po + (5 * th) + ((-68:ℤ) * u0) + ((-2:ℤ) * u10) + ((-1:ℤ) * u2) + (6 * u3) + (8 * u6) + (3 * u9) + ((-3:ℤ) * wp) + ((-10:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg320raw; omega
          have cg325raw : 0 ≤ 376 * (1 + (2 * P) + ((-1:ℤ) * R) + ((-1:ℤ) * bb) + ((-6:ℤ) * e2) + (2 * fw) + ((-3:ℤ) * g) + (5 * g1) + (2 * h) + (2 * k) + ((-3:ℤ) * kr) + ((-3:ℤ) * m) + o + po + th + ((-32:ℤ) * u0) + ((-1:ℤ) * u2) + (2 * u3) + (4 * u6) + (2 * u9) + ((-5:ℤ) * wp) + ((-4:ℤ) * x) + ((-4:ℤ) * zz)) + (266) := by linarith only [r2,d0a,d1bz,d2a,r8,r9,r10,r11,r12,r13,r15,r20,r22,d3ch1b1,r28,r33,negz,d9ch1b1,cg289,cg300,cg301,cg320]
          have cg325 : 0 ≤ (1 + (2 * P) + ((-1:ℤ) * R) + ((-1:ℤ) * bb) + ((-6:ℤ) * e2) + (2 * fw) + ((-3:ℤ) * g) + (5 * g1) + (2 * h) + (2 * k) + ((-3:ℤ) * kr) + ((-3:ℤ) * m) + o + po + th + ((-32:ℤ) * u0) + ((-1:ℤ) * u2) + (2 * u3) + (4 * u6) + (2 * u9) + ((-5:ℤ) * wp) + ((-4:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg325raw; omega
          have cg331raw : 0 ≤ 4 * ((-1:ℤ) + fw + ((-1:ℤ) * g) + g1 + k + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + th + ((-15:ℤ) * u0) + ((-1:ℤ) * u1) + u3) + (2) := by linarith only [r2,d0a,r9,r12,r15,r22,d3ch1b1,cg300]
          have cg331 : 0 ≤ ((-1:ℤ) + fw + ((-1:ℤ) * g) + g1 + k + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + th + ((-15:ℤ) * u0) + ((-1:ℤ) * u1) + u3) := by clear * - cg331raw; omega
          have cg334raw : 0 ≤ 108 * (1 + P + ((-5:ℤ) * R) + ((-9:ℤ) * bb) + ((-3:ℤ) * e2) + (3 * fw) + ((-2:ℤ) * g) + (16 * g1) + h + k + ((-3:ℤ) * kr) + ((-2:ℤ) * m) + o + po + th + ((-18:ℤ) * u0) + ((-1:ℤ) * u2) + (2 * u3) + (36 * u6) + u9 + ((-3:ℤ) * wp) + ((-44:ℤ) * x) + ((-3:ℤ) * zz)) + (68) := by linarith only [r2,d0a,r6,d2a,r8,r9,r11,r12,r13,r15,r21,r22,r27,d3ch1b1,r28,negz,d9ch1b1,cg300,cg325]
          have cg334 : 0 ≤ (1 + P + ((-5:ℤ) * R) + ((-9:ℤ) * bb) + ((-3:ℤ) * e2) + (3 * fw) + ((-2:ℤ) * g) + (16 * g1) + h + k + ((-3:ℤ) * kr) + ((-2:ℤ) * m) + o + po + th + ((-18:ℤ) * u0) + ((-1:ℤ) * u2) + (2 * u3) + (36 * u6) + u9 + ((-3:ℤ) * wp) + ((-44:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg334raw; omega
          have cg340raw : 0 ≤ 102 * ((-1:ℤ) + (2 * P) + ((-5:ℤ) * R) + ((-9:ℤ) * bb) + ((-7:ℤ) * e2) + (3 * fw) + ((-4:ℤ) * g) + (18 * g1) + (2 * h) + (3 * k) + ((-4:ℤ) * kr) + ((-5:ℤ) * m) + o + (2 * po) + (3 * th) + ((-54:ℤ) * u0) + ((-1:ℤ) * u1) + ((-1:ℤ) * u10) + ((-2:ℤ) * u2) + (3 * u3) + (36 * u6) + (2 * u9) + ((-6:ℤ) * wp) + ((-42:ℤ) * x) + ((-4:ℤ) * zz)) + (96) := by linarith only [r2,d0a,d1bz,r6,d2a,r8,r10,r11,r13,r15,r20,r21,r22,r27,d3ch1b1,r28,d10a,negz,d9ch1b1,d9ch1b0z,cg289,cg325,cg331]
          have cg340 : 0 ≤ ((-1:ℤ) + (2 * P) + ((-5:ℤ) * R) + ((-9:ℤ) * bb) + ((-7:ℤ) * e2) + (3 * fw) + ((-4:ℤ) * g) + (18 * g1) + (2 * h) + (3 * k) + ((-4:ℤ) * kr) + ((-5:ℤ) * m) + o + (2 * po) + (3 * th) + ((-54:ℤ) * u0) + ((-1:ℤ) * u1) + ((-1:ℤ) * u10) + ((-2:ℤ) * u2) + (3 * u3) + (36 * u6) + (2 * u9) + ((-6:ℤ) * wp) + ((-42:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg340raw; omega
          have cg341raw : 0 ≤ 72 * (P + ((-3:ℤ) * R) + ((-2:ℤ) * bb) + ((-3:ℤ) * e2) + (3 * fw) + ((-2:ℤ) * g) + (6 * g1) + h + k + ((-2:ℤ) * kr) + ((-2:ℤ) * m) + o + po + (2 * th) + ((-14:ℤ) * u0) + ((-2:ℤ) * u1) + ((-1:ℤ) * u2) + (2 * u3) + (8 * u6) + u9 + ((-3:ℤ) * wp) + ((-11:ℤ) * x) + ((-2:ℤ) * zz)) + (40) := by linarith only [r2,d0a,r6,d2a,d2b,r8,r9,r10,r11,r12,r13,r15,r17,r20,r21,r22,r23,r27,d3ch1b1,r28,r32,negz,d9ch1b1,d9ch1b0z,cg331,cg334]
          have cg341 : 0 ≤ (P + ((-3:ℤ) * R) + ((-2:ℤ) * bb) + ((-3:ℤ) * e2) + (3 * fw) + ((-2:ℤ) * g) + (6 * g1) + h + k + ((-2:ℤ) * kr) + ((-2:ℤ) * m) + o + po + (2 * th) + ((-14:ℤ) * u0) + ((-2:ℤ) * u1) + ((-1:ℤ) * u2) + (2 * u3) + (8 * u6) + u9 + ((-3:ℤ) * wp) + ((-11:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg341raw; omega
          have cg343raw : 0 ≤ 72 * (1 + P + ((-5:ℤ) * R) + ((-7:ℤ) * bb) + ((-4:ℤ) * e2) + (5 * fw) + ((-3:ℤ) * g) + (15 * g1) + h + (2 * k) + ((-5:ℤ) * kr) + ((-4:ℤ) * m) + (2 * o) + po + (3 * th) + ((-26:ℤ) * u0) + ((-2:ℤ) * u1) + ((-1:ℤ) * u2) + (4 * u3) + (28 * u6) + u9 + ((-3:ℤ) * wp) + ((-36:ℤ) * x) + ((-4:ℤ) * zz)) + (48) := by linarith only [r2,r6,d2a,r8,r9,r10,r11,r12,r13,r15,r21,r22,r27,d3ch1b1,r28,negz,d9ch1b1,d9ch1b0z,cg331,cg334]
          have cg343 : 0 ≤ (1 + P + ((-5:ℤ) * R) + ((-7:ℤ) * bb) + ((-4:ℤ) * e2) + (5 * fw) + ((-3:ℤ) * g) + (15 * g1) + h + (2 * k) + ((-5:ℤ) * kr) + ((-4:ℤ) * m) + (2 * o) + po + (3 * th) + ((-26:ℤ) * u0) + ((-2:ℤ) * u1) + ((-1:ℤ) * u2) + (4 * u3) + (28 * u6) + u9 + ((-3:ℤ) * wp) + ((-36:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg343raw; omega
          have cg348raw : 0 ≤ 152 * ((3 * P) + ((-7:ℤ) * R) + ((-8:ℤ) * bb) + ((-8:ℤ) * e2) + (7 * fw) + ((-5:ℤ) * g) + (20 * g1) + (2 * h) + (4 * k) + ((-7:ℤ) * kr) + ((-7:ℤ) * m) + (3 * o) + (3 * po) + (4 * th) + ((-64:ℤ) * u0) + ((-1:ℤ) * u1) + ((-3:ℤ) * u2) + (5 * u3) + (32 * u6) + (2 * u9) + ((-7:ℤ) * wp) + ((-40:ℤ) * x) + ((-6:ℤ) * zz)) + (148) := by linarith only [r2,d0a,d1bz,r6,d2a,d2b,r8,r9,r11,r12,r13,r15,r17,r20,r21,r22,r23,r27,d3ch1b1,r28,r32,r33,d9ch1b1,cg289,cg340,cg343]
          have cg348 : 0 ≤ ((3 * P) + ((-7:ℤ) * R) + ((-8:ℤ) * bb) + ((-8:ℤ) * e2) + (7 * fw) + ((-5:ℤ) * g) + (20 * g1) + (2 * h) + (4 * k) + ((-7:ℤ) * kr) + ((-7:ℤ) * m) + (3 * o) + (3 * po) + (4 * th) + ((-64:ℤ) * u0) + ((-1:ℤ) * u1) + ((-3:ℤ) * u2) + (5 * u3) + (32 * u6) + (2 * u9) + ((-7:ℤ) * wp) + ((-40:ℤ) * x) + ((-6:ℤ) * zz)) := by clear * - cg348raw; omega
          have cg352raw : 0 ≤ 224 * (1 + P + ((-5:ℤ) * R) + ((-3:ℤ) * bb) + ((-5:ℤ) * e2) + (5 * fw) + ((-3:ℤ) * g) + (10 * g1) + (2 * h) + (2 * k) + ((-5:ℤ) * kr) + ((-6:ℤ) * m) + (2 * o) + (2 * po) + (3 * th) + ((-31:ℤ) * u0) + u1 + ((-1:ℤ) * u10) + ((-2:ℤ) * u2) + (4 * u3) + (12 * u6) + (2 * u9) + ((-4:ℤ) * wp) + ((-16:ℤ) * x) + ((-4:ℤ) * zz)) + (188) := by linarith only [r2,d0a,d1bz,r6,d2a,d2b,r8,r9,r10,r11,r12,r13,r15,r17,r20,r21,r22,r23,r27,d3ch1b1,r28,r32,d10a,d9ch1b1,cg289,cg343,cg348]
          have cg352 : 0 ≤ (1 + P + ((-5:ℤ) * R) + ((-3:ℤ) * bb) + ((-5:ℤ) * e2) + (5 * fw) + ((-3:ℤ) * g) + (10 * g1) + (2 * h) + (2 * k) + ((-5:ℤ) * kr) + ((-6:ℤ) * m) + (2 * o) + (2 * po) + (3 * th) + ((-31:ℤ) * u0) + u1 + ((-1:ℤ) * u10) + ((-2:ℤ) * u2) + (4 * u3) + (12 * u6) + (2 * u9) + ((-4:ℤ) * wp) + ((-16:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg352raw; omega
          have cg355raw : 0 ≤ 56 * ((-2:ℤ) + (2 * P) + ((-7:ℤ) * R) + ((-4:ℤ) * bb) + ((-7:ℤ) * e2) + (8 * fw) + ((-3:ℤ) * g) + (12 * g1) + (2 * h) + (3 * k) + ((-4:ℤ) * kr) + ((-6:ℤ) * m) + (4 * o) + (4 * po) + (4 * th) + ((-48:ℤ) * u0) + ((-2:ℤ) * u1) + ((-4:ℤ) * u2) + (5 * u3) + (16 * u6) + (2 * u9) + ((-6:ℤ) * wp) + ((-20:ℤ) * x) + ((-5:ℤ) * zz)) + (48) := by linarith only [r2,d0a,d1bz,d2a,d2b,r9,r10,r11,r12,r13,r15,r17,r20,r22,r23,d3ch1b1,r28,r32,d9ch1b1,d9ch1b0z,cg289,cg341,cg348]
          have cg355 : 0 ≤ ((-2:ℤ) + (2 * P) + ((-7:ℤ) * R) + ((-4:ℤ) * bb) + ((-7:ℤ) * e2) + (8 * fw) + ((-3:ℤ) * g) + (12 * g1) + (2 * h) + (3 * k) + ((-4:ℤ) * kr) + ((-6:ℤ) * m) + (4 * o) + (4 * po) + (4 * th) + ((-48:ℤ) * u0) + ((-2:ℤ) * u1) + ((-4:ℤ) * u2) + (5 * u3) + (16 * u6) + (2 * u9) + ((-6:ℤ) * wp) + ((-20:ℤ) * x) + ((-5:ℤ) * zz)) := by clear * - cg355raw; omega
          have cg357raw : 0 ≤ 56 * ((-1:ℤ) + (3 * P) + ((-7:ℤ) * R) + ((-7:ℤ) * bb) + ((-9:ℤ) * e2) + (8 * fw) + ((-5:ℤ) * g) + (19 * g1) + (2 * h) + (5 * k) + ((-8:ℤ) * kr) + ((-9:ℤ) * m) + (4 * o) + (4 * po) + (5 * th) + ((-78:ℤ) * u0) + ((-4:ℤ) * u2) + (6 * u3) + (28 * u6) + (2 * u9) + ((-7:ℤ) * wp) + ((-35:ℤ) * x) + ((-7:ℤ) * zz)) + (32) := by linarith only [r2,d0a,d1bz,d2a,d2b,r9,r10,r11,r12,r13,r15,r17,r20,r22,r23,d3ch1b1,r28,r32,d9ch1b1,d9ch1b0z,cg289,cg341,cg348]
          have cg357 : 0 ≤ ((-1:ℤ) + (3 * P) + ((-7:ℤ) * R) + ((-7:ℤ) * bb) + ((-9:ℤ) * e2) + (8 * fw) + ((-5:ℤ) * g) + (19 * g1) + (2 * h) + (5 * k) + ((-8:ℤ) * kr) + ((-9:ℤ) * m) + (4 * o) + (4 * po) + (5 * th) + ((-78:ℤ) * u0) + ((-4:ℤ) * u2) + (6 * u3) + (28 * u6) + (2 * u9) + ((-7:ℤ) * wp) + ((-35:ℤ) * x) + ((-7:ℤ) * zz)) := by clear * - cg357raw; omega
          have cg366raw : 0 ≤ 24 * ((-2:ℤ) + P + ((-2:ℤ) * R) + ((-2:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + g1 + h + ((-2:ℤ) * m) + o + (2 * po) + th + ((-10:ℤ) * u0) + (2 * u1) + ((-2:ℤ) * u2) + u3 + u9 + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) + (12) := by linarith only [d1bz,d2a,d2b,r8,r9,r10,r11,r12,r13,r15,r17,r23,d3ch1b1,r28,r32,d10a,r33,d9ch1b1,d9ch1b0z,cg289]
          have cg366 : 0 ≤ ((-2:ℤ) + P + ((-2:ℤ) * R) + ((-2:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + g1 + h + ((-2:ℤ) * m) + o + (2 * po) + th + ((-10:ℤ) * u0) + (2 * u1) + ((-2:ℤ) * u2) + u3 + u9 + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg366raw; omega
          have cg368raw : 0 ≤ 30 * ((-1:ℤ) + (3 * P) + ((-8:ℤ) * R) + ((-4:ℤ) * bb) + ((-9:ℤ) * e2) + (9 * fw) + ((-4:ℤ) * g) + (15 * g1) + (2 * h) + (4 * k) + ((-6:ℤ) * kr) + ((-8:ℤ) * m) + (4 * o) + (4 * po) + (5 * th) + ((-59:ℤ) * u0) + ((-3:ℤ) * u1) + ((-4:ℤ) * u2) + (6 * u3) + (16 * u6) + (2 * u9) + ((-9:ℤ) * wp) + ((-21:ℤ) * x) + ((-6:ℤ) * zz)) + (24) := by linarith only [r2,d0a,r6,d2a,r8,r9,r11,r12,r15,r20,r21,r22,r27,d3ch1b1,r28,r33,cg331,cg352,cg355,cg357]
          have cg368 : 0 ≤ ((-1:ℤ) + (3 * P) + ((-8:ℤ) * R) + ((-4:ℤ) * bb) + ((-9:ℤ) * e2) + (9 * fw) + ((-4:ℤ) * g) + (15 * g1) + (2 * h) + (4 * k) + ((-6:ℤ) * kr) + ((-8:ℤ) * m) + (4 * o) + (4 * po) + (5 * th) + ((-59:ℤ) * u0) + ((-3:ℤ) * u1) + ((-4:ℤ) * u2) + (6 * u3) + (16 * u6) + (2 * u9) + ((-9:ℤ) * wp) + ((-21:ℤ) * x) + ((-6:ℤ) * zz)) := by clear * - cg368raw; omega
          have cg376raw : 0 ≤ 10 * (2 + (2 * P) + ((-2:ℤ) * R) + ((-5:ℤ) * e2) + (2 * fw) + ((-2:ℤ) * g) + (5 * g1) + (2 * h) + (2 * k) + ((-4:ℤ) * kr) + ((-4:ℤ) * m) + o + (2 * po) + th + ((-37:ℤ) * u0) + u1 + ((-2:ℤ) * u2) + (2 * u3) + (2 * u9) + ((-5:ℤ) * wp) + ((-1:ℤ) * x) + ((-4:ℤ) * zz)) + (2) := by linarith only [r2,d0a,d1bz,r6,d2a,r8,r10,r13,r20,r21,r22,r27,d3ch1b1,r28,d9ch1b1,d9ch1b0z,cg289,cg325,cg366]
          have cg376 : 0 ≤ (2 + (2 * P) + ((-2:ℤ) * R) + ((-5:ℤ) * e2) + (2 * fw) + ((-2:ℤ) * g) + (5 * g1) + (2 * h) + (2 * k) + ((-4:ℤ) * kr) + ((-4:ℤ) * m) + o + (2 * po) + th + ((-37:ℤ) * u0) + u1 + ((-2:ℤ) * u2) + (2 * u3) + (2 * u9) + ((-5:ℤ) * wp) + ((-1:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg376raw; omega
          have cg379raw : 0 ≤ 6 * ((-1:ℤ) + P + ((-2:ℤ) * R) + ((-3:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + (3 * g1) + h + (2 * k) + ((-3:ℤ) * kr) + ((-4:ℤ) * m) + o + (2 * po) + (2 * th) + ((-26:ℤ) * u0) + ((-2:ℤ) * u2) + (2 * u3) + u9 + ((-3:ℤ) * wp) + ((-2:ℤ) * zz)) + (2) := by linarith only [r2,d0a,d2a,r8,r10,r20,r22,d3ch1b1,d9ch1b0z,cg289,cg366,cg376]
          have cg379 : 0 ≤ ((-1:ℤ) + P + ((-2:ℤ) * R) + ((-3:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + (3 * g1) + h + (2 * k) + ((-3:ℤ) * kr) + ((-4:ℤ) * m) + o + (2 * po) + (2 * th) + ((-26:ℤ) * u0) + ((-2:ℤ) * u2) + (2 * u3) + u9 + ((-3:ℤ) * wp) + ((-2:ℤ) * zz)) := by clear * - cg379raw; omega
          linarith only [cg379,cg368,r3,r6,r11,r15,r20,r18,r27,r26,r28,r32,r22,d9ch1b1,d2ch0b0,d4ch0b0z,d4ch0b1,r21,r23,d3ch1b1,cg331,d2b,r2,cg289,r8,d1bz]
      ·
        have d4ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d4ch1b0; omega
        rcases d9c with ⟨d9ch0b0,d9ch0b1⟩ | ⟨d9ch1b0,d9ch1b1⟩
        ·
          have cg382raw : 0 ≤ 2 * ((-1:ℤ) + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + h + m + ((-1:ℤ) * o) + ((-1:ℤ) * u4) + ((-1:ℤ) * yy)) + (1) := by linarith only [r10,r11,r15,r16,r17,r18,r25,d3ch1b0z,d4ch1b1]
          have cg382 : 0 ≤ ((-1:ℤ) + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + h + m + ((-1:ℤ) * o) + ((-1:ℤ) * u4) + ((-1:ℤ) * yy)) := by clear * - cg382raw; omega
          have cg386raw : 0 ≤ 360 * (((-3:ℤ) * R) + ((-4:ℤ) * bb) + ((-2:ℤ) * e2) + fw + g + (7 * g1) + h + k + ((-2:ℤ) * kr) + o + po + ((-1:ℤ) * u2) + ((-1:ℤ) * u4) + (16 * u6) + ((-1:ℤ) * wp) + ((-19:ℤ) * x) + ((-1:ℤ) * yy)) + (230) := by linarith only [r0,r2,d1bz,r5,r6,d2a,d2b,r8,r10,r11,r15,r16,r17,r18,r20,r21,r22,r23,r25,r27,r32,negz,d3ch1b0z,d4ch1b1]
          have cg386 : 0 ≤ (((-3:ℤ) * R) + ((-4:ℤ) * bb) + ((-2:ℤ) * e2) + fw + g + (7 * g1) + h + k + ((-2:ℤ) * kr) + o + po + ((-1:ℤ) * u2) + ((-1:ℤ) * u4) + (16 * u6) + ((-1:ℤ) * wp) + ((-19:ℤ) * x) + ((-1:ℤ) * yy)) := by clear * - cg386raw; omega
          have cg390raw : 0 ≤ 544 * ((-1:ℤ) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + m + ((-1:ℤ) * u4)) + (272) := by linarith only [r11,r15,r18,d3ch1b0z,d4ch1b1]
          have cg390 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + m + ((-1:ℤ) * u4)) := by clear * - cg390raw; omega
          have cg392raw : 0 ≤ 4 * (a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + sc + ((-1:ℤ) * u4) + ((-1:ℤ) * yy)) + (1) := by linarith only [r10,r11,r16,r18,r25,r26,d4ch1b1]
          have cg392 : 0 ≤ (a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + sc + ((-1:ℤ) * u4) + ((-1:ℤ) * yy)) := by clear * - cg392raw; omega
          have cg397raw : 0 ≤ 88 * (1 + ((-2:ℤ) * R) + (2 * a) + ((-1:ℤ) * bb) + ((-3:ℤ) * e2) + fw + (4 * g1) + (2 * h) + k + ((-3:ℤ) * kr) + ((-1:ℤ) * o) + po + sc + u1 + ((-1:ℤ) * u2) + ((-2:ℤ) * u4) + (4 * u6) + ((-1:ℤ) * wp) + ((-7:ℤ) * x) + ((-2:ℤ) * yy) + ((-1:ℤ) * zz)) + (82) := by linarith only [r0,r2,d1bz,r5,r6,d2a,r8,r10,r11,r16,r17,r18,r21,r25,r26,r27,d4ch1b1,cg382,cg386]
          have cg397 : 0 ≤ (1 + ((-2:ℤ) * R) + (2 * a) + ((-1:ℤ) * bb) + ((-3:ℤ) * e2) + fw + (4 * g1) + (2 * h) + k + ((-3:ℤ) * kr) + ((-1:ℤ) * o) + po + sc + u1 + ((-1:ℤ) * u2) + ((-2:ℤ) * u4) + (4 * u6) + ((-1:ℤ) * wp) + ((-7:ℤ) * x) + ((-2:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg397raw; omega
          have cg401raw : 0 ≤ 180 * (((-2:ℤ) * R) + (2 * a) + ((-2:ℤ) * e2) + fw + (3 * g1) + (2 * h) + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + po + sc + ((-1:ℤ) * u2) + ((-1:ℤ) * u4) + ((-1:ℤ) * wp) + ((-1:ℤ) * x) + ((-2:ℤ) * yy) + ((-1:ℤ) * zz)) + (176) := by linarith only [r0,r2,r6,d2a,r8,r10,r11,r16,r17,r18,r21,r22,r25,r27,negz,d4ch1b1,cg392,cg397]
          have cg401 : 0 ≤ (((-2:ℤ) * R) + (2 * a) + ((-2:ℤ) * e2) + fw + (3 * g1) + (2 * h) + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + po + sc + ((-1:ℤ) * u2) + ((-1:ℤ) * u4) + ((-1:ℤ) * wp) + ((-1:ℤ) * x) + ((-2:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg401raw; omega
          have cg408raw : 0 ≤ 48 * ((-1:ℤ) * u10) + (24) := by linarith only [d10a,d9ch0b1]
          have cg408 : 0 ≤ ((-1:ℤ) * u10) := by clear * - cg408raw; omega
          have cg413raw : 0 ≤ 60 * ((-1:ℤ) + P + ((-2:ℤ) * R) + a + ((-2:ℤ) * e2) + fw + (2 * g1) + h + ((-2:ℤ) * kr) + po + sc + ((-1:ℤ) * u2) + ((-1:ℤ) * u4) + ((-2:ℤ) * wp) + ((-1:ℤ) * yy)) + (30) := by linarith only [r2,r6,d2b,r17,r18,r20,r23,r28,r32,r33,cg401,cg408]
          have cg413 : 0 ≤ ((-1:ℤ) + P + ((-2:ℤ) * R) + a + ((-2:ℤ) * e2) + fw + (2 * g1) + h + ((-2:ℤ) * kr) + po + sc + ((-1:ℤ) * u2) + ((-1:ℤ) * u4) + ((-2:ℤ) * wp) + ((-1:ℤ) * yy)) := by clear * - cg413raw; omega
          have cg420raw : 0 ≤ 132 * ((-2:ℤ) + P + ((-2:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-4:ℤ) * e2) + fw + (4 * g1) + h + ((-1:ℤ) * kr) + po + sc + ((-1:ℤ) * u2) + ((-2:ℤ) * u4) + (4 * u6) + ((-2:ℤ) * wp) + ((-4:ℤ) * x) + ((-1:ℤ) * yy)) + (104) := by linarith only [r0,r2,d1bz,r5,r6,d2a,d2b,r8,r11,r16,r17,r18,r20,r22,r23,r28,r32,r33,negz,d4ch1b1,cg390,cg408,cg413]
          have cg420 : 0 ≤ ((-2:ℤ) + P + ((-2:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-4:ℤ) * e2) + fw + (4 * g1) + h + ((-1:ℤ) * kr) + po + sc + ((-1:ℤ) * u2) + ((-2:ℤ) * u4) + (4 * u6) + ((-2:ℤ) * wp) + ((-4:ℤ) * x) + ((-1:ℤ) * yy)) := by clear * - cg420raw; omega
          have cg426raw : 0 ≤ 8 * ((-2:ℤ) + (2 * P) + ((-2:ℤ) * R) + a + ((-5:ℤ) * e2) + fw + ((-1:ℤ) * g) + (4 * g1) + h + ((-2:ℤ) * kr) + po + sc + u1 + ((-1:ℤ) * u2) + ((-3:ℤ) * u4) + ((-4:ℤ) * wp) + ((-1:ℤ) * yy)) + (7) := by linarith only [r0,d1bz,r5,r6,r18,r20,r21,r22,r27,r28,r33,d4ch1b1,cg390,cg408,cg413,cg420]
          have cg426 : 0 ≤ ((-2:ℤ) + (2 * P) + ((-2:ℤ) * R) + a + ((-5:ℤ) * e2) + fw + ((-1:ℤ) * g) + (4 * g1) + h + ((-2:ℤ) * kr) + po + sc + u1 + ((-1:ℤ) * u2) + ((-3:ℤ) * u4) + ((-4:ℤ) * wp) + ((-1:ℤ) * yy)) := by clear * - cg426raw; omega
          linarith only [r22,r28,r27,r33,negz,d2ch0b0,d4ch1b1,r18,cg390,r16,r6,cg408,d4ch1b0z,cg426,r11,cg392,r20,d1bz,r21,r8,r5,r2]
        ·
          have d9ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u1) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d9ch1b0; omega
          have cg430raw : 0 ≤ 6 * ((-2:ℤ) + m) + (4) := by linarith only [d1bz,r10,d9ch1b0z,d3ch1b0z]
          have cg430 : 0 ≤ ((-2:ℤ) + m) := by clear * - cg430raw; omega
          linarith only [d1bz,negz,r10,cg430,r11,r18,r2,d10a,r6,r15,r27,d4ch1b0z,d9ch1b1,r20,d4ch1b1,r28,r33,r22,r21]
  ·
    rcases d3c with ⟨d3ch0b0,d3ch0b1⟩ | ⟨d3ch1b0,d3ch1b1⟩
    ·
      rcases d4c with ⟨d4ch0b0,d4ch0b1⟩ | ⟨d4ch1b0,d4ch1b1⟩
      ·
        have d4ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d4ch0b0; omega
        rcases d7c with d7ch0b0 | d7ch1b0
        ·
          have cg433raw : 0 ≤ 4 * (a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (2) := by linarith only [r10,r11,r13,r16,r17,r25]
          have cg433 : 0 ≤ (a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg433raw; omega
          have cg434raw : 0 ≤ 4 * (a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (2) := by linarith only [r10,r11,r13,r16,r17,r25]
          have cg434 : 0 ≤ (a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg434raw; omega
          by_cases sp435 : (loss ≤ (-1:ℤ))
          ·
            linarith only [r18,d7ch0b0,r32,r16,d2ch1b0,r7,r2,r1,r17,d4ch0b1,r27,r8,r6,negz,cg434,sp435,r5,r29,r20,r26,r12,r11]
          ·
            have sp435z : loss ≥ 0 := by clear * - sp435; omega
            have cg436raw : 0 ≤ 2 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) + (1) := by linarith only [r9,r11,r12,r13,d3ch0b1]
            have cg436 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) := by clear * - cg436raw; omega
            linarith only [r18,sp435z,d4ch0b1,cg436,r12,r11]
        ·
          rcases d8c with d8ch0b0 | d8ch1b0
          ·
            have cg437raw : 0 ≤ 2 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) + (1) := by linarith only [r9,r11,r12,r13,d3ch0b1]
            have cg437 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) := by clear * - cg437raw; omega
            have cg438raw : 0 ≤ 4 * (a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (2) := by linarith only [r10,r11,r13,r16,r17,r25]
            have cg438 : 0 ≤ (a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg438raw; omega
            linarith only [cg437,r30,d8ch0b0,d7ch1b0,cg438,r2,r7,negz,r29,d4ch0b1,r8,r21,r32,r14,r6,r1,r16,r5,r20,r11,d2ch1b0,r18]
          ·
            have cg440raw : 0 ≤ 2 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) + (1) := by linarith only [r9,r11,r12,r13,d3ch0b1]
            have cg440 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) := by clear * - cg440raw; omega
            have cg444raw : 0 ≤ 44 * ((-1:ℤ) + ((-2:ℤ) * R) + a + ((-3:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (5 * g1) + h + ((-1:ℤ) * o) + (12 * u6) + ((-1:ℤ) * wp) + ((-14:ℤ) * x) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (32) := by linarith only [r8,r9,r10,r11,r12,r13,r14,r16,r17,r20,r25,r30,negz,d8ch1b0,d3ch0b1,d4ch0b0z]
            have cg444 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * R) + a + ((-3:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (5 * g1) + h + ((-1:ℤ) * o) + (12 * u6) + ((-1:ℤ) * wp) + ((-14:ℤ) * x) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg444raw; omega
            have cg445raw : 0 ≤ 16 * (1 + ((-2:ℤ) * R) + a + ((-2:ℤ) * e2) + (2 * fw) + g + (3 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * sr) + ((-1:ℤ) * wp) + ((-2:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) + (14) := by linarith only [r2,r5,r6,r7,r8,r10,r11,r13,r16,r17,r21,r25,r27,r32,d4ch0b0z,d2ch1b0,cg440,cg444]
            have cg445 : 0 ≤ (1 + ((-2:ℤ) * R) + a + ((-2:ℤ) * e2) + (2 * fw) + g + (3 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * sr) + ((-1:ℤ) * wp) + ((-2:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) := by clear * - cg445raw; omega
            linarith only [r30,r25,r8,r18,r32,r16,cg445,r10,d2ch1b0,d8ch1b0,r5,r14,r17,r7,cg440,r11,d4ch0b1,r20]
      ·
        have d4ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d4ch1b0; omega
        rcases d7c with d7ch0b0 | d7ch1b0
        ·
          rcases d6c with ⟨d6ch0b0,d6ch0b1⟩ | ⟨d6ch1b0,d6ch1b1⟩
          ·
            rcases d8c with d8ch0b0 | d8ch1b0
            ·
              linarith only [d3ch0b1,d4ch1b0z,r5,r8,r1,r10,r12,r16,r20,r30,negz,r25,r31,d6ch0b1,r9,d8ch0b0,r11,r18,d4ch1b1,r17]
            ·
              linarith only [r30,d6ch0b1,r9,r20,r8,d7b,d4ch1b1,r21,r31,d3ch0b1,r6,r11,r1,d8ch1b0,r17,r0,d7ch0b0,r18,r2,r12,negz]
          ·
            have d6ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d6ch1b0; omega
            have cg451raw : 0 ≤ 440 * ((-2:ℤ) + ((-3:ℤ) * R) + a + ((-3:ℤ) * bb) + ((-1:ℤ) * e2) + fw + g + (5 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + po + sc + ((-1:ℤ) * sr) + ((-1:ℤ) * u2) + (12 * u6) + ((-1:ℤ) * wp) + ((-12:ℤ) * x) + ((-1:ℤ) * yy)) + (294) := by linarith only [r2,r5,r6,d2a,r7,r8,r10,r11,r16,r17,r20,r21,r23,r25,r26,r32,negz,d6ch1b0z,d2ch1b0,d4ch1b0z]
            have cg451 : 0 ≤ ((-2:ℤ) + ((-3:ℤ) * R) + a + ((-3:ℤ) * bb) + ((-1:ℤ) * e2) + fw + g + (5 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + po + sc + ((-1:ℤ) * sr) + ((-1:ℤ) * u2) + (12 * u6) + ((-1:ℤ) * wp) + ((-12:ℤ) * x) + ((-1:ℤ) * yy)) := by clear * - cg451raw; omega
            have cg456raw : 0 ≤ 40 * ((-1:ℤ) + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + fw + g + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + po + sc + ((-1:ℤ) * sr) + ((-1:ℤ) * u2) + ((-1:ℤ) * wp) + (2 * x) + ((-1:ℤ) * yy)) + (18) := by linarith only [r2,r5,r6,d2a,r7,r8,r10,r11,r16,r17,r20,r21,r23,r25,r26,r32,d6ch1b0z,d2ch1b0,d4ch1b0z]
            have cg456 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + fw + g + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + po + sc + ((-1:ℤ) * sr) + ((-1:ℤ) * u2) + ((-1:ℤ) * wp) + (2 * x) + ((-1:ℤ) * yy)) := by clear * - cg456raw; omega
            have cg457raw : 0 ≤ 52 * (((-4:ℤ) * R) + ((-1:ℤ) * bb) + ((-3:ℤ) * e2) + (2 * fw) + (2 * g) + (2 * g1) + (2 * h) + ((-2:ℤ) * kr) + po + ((-2:ℤ) * sr) + ((-1:ℤ) * u4) + (4 * u6) + ((-2:ℤ) * wp) + ((-2:ℤ) * x) + ((-2:ℤ) * yy)) + (46) := by linarith only [r1,r2,r5,r6,r7,r8,r10,r11,r16,r18,r20,r21,r23,r25,r29,r32,d7ch0b0,d6ch1b0z,d2ch1b0,d4ch1b0z,d4ch1b1,cg451,cg456]
            have cg457 : 0 ≤ (((-4:ℤ) * R) + ((-1:ℤ) * bb) + ((-3:ℤ) * e2) + (2 * fw) + (2 * g) + (2 * g1) + (2 * h) + ((-2:ℤ) * kr) + po + ((-2:ℤ) * sr) + ((-1:ℤ) * u4) + (4 * u6) + ((-2:ℤ) * wp) + ((-2:ℤ) * x) + ((-2:ℤ) * yy)) := by clear * - cg457raw; omega
            have cg458raw : 0 ≤ 52 * (((-3:ℤ) * R) + ((-2:ℤ) * e2) + fw + g + (2 * h) + ((-1:ℤ) * o) + po + ((-1:ℤ) * sr) + ((-1:ℤ) * u4) + ((-1:ℤ) * wp) + x + ((-2:ℤ) * yy)) + (40) := by linarith only [r1,r2,r5,r6,r7,r8,r10,r11,r16,r18,r20,r21,r23,r25,r29,r32,d7ch0b0,d6ch1b0z,d2ch1b0,d4ch1b0z,d4ch1b1,cg451,cg456]
            have cg458 : 0 ≤ (((-3:ℤ) * R) + ((-2:ℤ) * e2) + fw + g + (2 * h) + ((-1:ℤ) * o) + po + ((-1:ℤ) * sr) + ((-1:ℤ) * u4) + ((-1:ℤ) * wp) + x + ((-2:ℤ) * yy)) := by clear * - cg458raw; omega
            have cg462raw : 0 ≤ 94 * ((-1:ℤ) + ((-9:ℤ) * R) + V + ((-10:ℤ) * bb) + ((-3:ℤ) * e2) + (2 * fw) + (2 * g) + (14 * g1) + (3 * h) + ((-2:ℤ) * kr) + ((-2:ℤ) * o) + (2 * po) + ((-2:ℤ) * sr) + ((-1:ℤ) * u2) + ((-2:ℤ) * u4) + (40 * u6) + ((-2:ℤ) * wp) + ((-43:ℤ) * x) + ((-3:ℤ) * yy)) + (74) := by linarith only [r1,r2,r5,r6,r7,r8,r11,r16,r18,r20,r21,r23,r29,r32,negz,d7ch0b0,d2ch1b0,d4ch1b1,cg456,cg457,cg458]
            have cg462 : 0 ≤ ((-1:ℤ) + ((-9:ℤ) * R) + V + ((-10:ℤ) * bb) + ((-3:ℤ) * e2) + (2 * fw) + (2 * g) + (14 * g1) + (3 * h) + ((-2:ℤ) * kr) + ((-2:ℤ) * o) + (2 * po) + ((-2:ℤ) * sr) + ((-1:ℤ) * u2) + ((-2:ℤ) * u4) + (40 * u6) + ((-2:ℤ) * wp) + ((-43:ℤ) * x) + ((-3:ℤ) * yy)) := by clear * - cg462raw; omega
            have cg464raw : 0 ≤ 94 * ((-1:ℤ) + ((-3:ℤ) * R) + a + ((-3:ℤ) * e2) + (2 * fw) + (2 * g) + g1 + (2 * h) + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + po + sc + ((-2:ℤ) * sr) + ((-1:ℤ) * u4) + ((-2:ℤ) * wp) + (2 * x) + ((-2:ℤ) * yy)) + (47) := by linarith only [r2,r5,r6,r8,r11,r16,r18,r20,r32,d2ch1b0,cg456,cg458]
            have cg464 : 0 ≤ ((-1:ℤ) + ((-3:ℤ) * R) + a + ((-3:ℤ) * e2) + (2 * fw) + (2 * g) + g1 + (2 * h) + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + po + sc + ((-2:ℤ) * sr) + ((-1:ℤ) * u4) + ((-2:ℤ) * wp) + (2 * x) + ((-2:ℤ) * yy)) := by clear * - cg464raw; omega
            linarith only [r18,cg464,cg462,r23,r8,r11,r2,d3ch0b1,r9,d7ch0b0,d4ch1b1,r1,d2a,d2ch1b0,r29,r7,cg456,r16,d4ch1b0z,r5,r32,r6,r12,r21,r20]
        ·
          rcases d6c with ⟨d6ch0b0,d6ch0b1⟩ | ⟨d6ch1b0,d6ch1b1⟩
          ·
            rcases d8c with d8ch0b0 | d8ch1b0
            ·
              linarith only [r5,r1,r10,r11,r17,r25,r18,r31,r30,negz,d4ch1b1,r12,r20,r9,d4ch1b0z,r16,r8,d3ch0b1,d6ch0b1,d8ch0b0]
            ·
              linarith only [r14,r30,r9,r20,r12,r17,r31,r10,d6ch0b1,r18,r0,r25,d4ch1b1,negz,r11,r16,r8,d8ch1b0,d3ch0b1]
          ·
            have d6ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d6ch1b0; omega
            have cg471raw : 0 ≤ 40 * ((-1:ℤ) + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + fw + g + g1 + h + ((-1:ℤ) * kr) + ((-1:ℤ) * o) + po + sc + ((-2:ℤ) * u2) + ((-1:ℤ) * wp) + x + ((-1:ℤ) * yy)) + (36) := by linarith only [r0,r2,r5,r6,d2a,d2b,r7,r8,r10,r11,r16,r17,r20,r21,r23,r25,r26,r32,d6ch1b0z]
            have cg471 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + fw + g + g1 + h + ((-1:ℤ) * kr) + ((-1:ℤ) * o) + po + sc + ((-2:ℤ) * u2) + ((-1:ℤ) * wp) + x + ((-1:ℤ) * yy)) := by clear * - cg471raw; omega
            have cg475raw : 0 ≤ 252 * (((-4:ℤ) * R) + ((-5:ℤ) * bb) + ((-2:ℤ) * e2) + fw + g + (9 * g1) + h + po + ((-2:ℤ) * u2) + ((-1:ℤ) * u4) + (20 * u6) + ((-1:ℤ) * wp) + ((-24:ℤ) * x) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (188) := by linarith only [r0,r2,r5,r6,d2b,r7,r8,r10,r11,r16,r18,r20,r21,r23,r25,r27,r32,negz,d4ch1b1,cg471]
            have cg475 : 0 ≤ (((-4:ℤ) * R) + ((-5:ℤ) * bb) + ((-2:ℤ) * e2) + fw + g + (9 * g1) + h + po + ((-2:ℤ) * u2) + ((-1:ℤ) * u4) + (20 * u6) + ((-1:ℤ) * wp) + ((-24:ℤ) * x) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg475raw; omega
            have cg478raw : 0 ≤ 62 * (1 + ((-3:ℤ) * R) + a + ((-2:ℤ) * bb) + ((-3:ℤ) * e2) + (3 * fw) + (2 * g) + (6 * g1) + (2 * h) + ((-1:ℤ) * kr) + po + ((-3:ℤ) * u2) + ((-1:ℤ) * u4) + (8 * u6) + ((-2:ℤ) * wp) + ((-10:ℤ) * x) + ((-2:ℤ) * yy) + ((-1:ℤ) * zz)) + (46) := by linarith only [r0,r2,r5,r6,d2b,r7,r8,r9,r10,r11,r12,r16,r18,r20,r21,r23,r25,r27,r32,d3ch0b1,d4ch1b1,cg471,cg475]
            have cg478 : 0 ≤ (1 + ((-3:ℤ) * R) + a + ((-2:ℤ) * bb) + ((-3:ℤ) * e2) + (3 * fw) + (2 * g) + (6 * g1) + (2 * h) + ((-1:ℤ) * kr) + po + ((-3:ℤ) * u2) + ((-1:ℤ) * u4) + (8 * u6) + ((-2:ℤ) * wp) + ((-10:ℤ) * x) + ((-2:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg478raw; omega
            have cg479raw : 0 ≤ 62 * (((-2:ℤ) * R) + a + ((-3:ℤ) * e2) + (2 * fw) + (2 * g) + (2 * g1) + (2 * h) + ((-1:ℤ) * kr) + po + sc + ((-3:ℤ) * u2) + ((-1:ℤ) * u4) + ((-2:ℤ) * wp) + x + ((-2:ℤ) * yy)) + (30) := by linarith only [r0,r2,r5,r6,d2b,r7,r8,r10,r11,r16,r18,r20,r21,r23,r25,r27,r32,d4ch1b1,cg471,cg475]
            have cg479 : 0 ≤ (((-2:ℤ) * R) + a + ((-3:ℤ) * e2) + (2 * fw) + (2 * g) + (2 * g1) + (2 * h) + ((-1:ℤ) * kr) + po + sc + ((-3:ℤ) * u2) + ((-1:ℤ) * u4) + ((-2:ℤ) * wp) + x + ((-2:ℤ) * yy)) := by clear * - cg479raw; omega
            have cg482raw : 0 ≤ 50 * (((-4:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-4:ℤ) * e2) + (4 * fw) + (3 * g) + (6 * g1) + (2 * h) + ((-2:ℤ) * kr) + o + po + sc + ((-4:ℤ) * u2) + ((-1:ℤ) * u4) + (4 * u6) + ((-3:ℤ) * wp) + ((-4:ℤ) * x) + ((-2:ℤ) * yy) + ((-1:ℤ) * zz)) + (19) := by linarith only [r0,r2,r5,r6,d2b,r7,r8,r11,r16,r18,r20,r21,r23,r27,r32,d6ch1b0z,cg478,cg479]
            have cg482 : 0 ≤ (((-4:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-4:ℤ) * e2) + (4 * fw) + (3 * g) + (6 * g1) + (2 * h) + ((-2:ℤ) * kr) + o + po + sc + ((-4:ℤ) * u2) + ((-1:ℤ) * u4) + (4 * u6) + ((-3:ℤ) * wp) + ((-4:ℤ) * x) + ((-2:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg482raw; omega
            linarith only [r23,d2ch1b0,r8,r7,r18,r9,r20,r12,r21,r5,d3ch0b1,cg479,r16,r32,r11,d4ch1b0z,r2,d4ch1b1,r6,r27,d6ch1b0z,cg482]
    ·
      have d3ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d3ch1b0; omega
      rcases r4 with r4h0b0 | r4h1b0
      ·
        rcases d7c with d7ch0b0 | d7ch1b0
        ·
          have cg487raw : 0 ≤ 4 * ((-1:ℤ) + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + m + (3 * sc)) + (2) := by linarith only [r11,r13,r15,r17,r26,d3ch1b0z]
          have cg487 : 0 ≤ ((-1:ℤ) + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + m + (3 * sc)) := by clear * - cg487raw; omega
          have cg488raw : 0 ≤ 4 * ((-1:ℤ) + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + m + sc + ((-1:ℤ) * zz)) + (2) := by linarith only [r11,r13,r15,r17,r26,d3ch1b0z]
          have cg488 : 0 ≤ ((-1:ℤ) + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + m + sc + ((-1:ℤ) * zz)) := by clear * - cg488raw; omega
          have cg489raw : 0 ≤ 1040 * (1 + ((-3:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (4 * g1) + o + po + (4 * sc) + ((-9:ℤ) * u0) + u1 + ((-1:ℤ) * u2) + (8 * u6) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-9:ℤ) * x) + zd) + (894) := by linarith only [r1,r2,d0a,d1bz,r6,d2a,d2b,r7,r8,r11,r13,r15,r17,r20,r21,r23,r26,d7a,d3ch1b0z,r29,r32,negz,r4h0b0]
          have cg489 : 0 ≤ (1 + ((-3:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (4 * g1) + o + po + (4 * sc) + ((-9:ℤ) * u0) + u1 + ((-1:ℤ) * u2) + (8 * u6) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-9:ℤ) * x) + zd) := by clear * - cg489raw; omega
          have cg492raw : 0 ≤ 1040 * ((-1:ℤ) + ((-5:ℤ) * R) + a + ((-9:ℤ) * bb) + ((-1:ℤ) * e2) + fw + ((-1:ℤ) * g) + (16 * g1) + ((-2:ℤ) * kr) + po + (3 * sc) + th + ((-7:ℤ) * u0) + ((-2:ℤ) * u2) + (40 * u6) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-46:ℤ) * x) + zd + ((-1:ℤ) * zz)) + (146) := by linarith only [r1,r2,d0a,d1bz,r6,d2a,d2b,r7,r8,r11,r13,r15,r17,r20,r21,r23,r26,d7a,d3ch1b0z,r29,r32,negz,r4h0b0]
          have cg492 : 0 ≤ ((-1:ℤ) + ((-5:ℤ) * R) + a + ((-9:ℤ) * bb) + ((-1:ℤ) * e2) + fw + ((-1:ℤ) * g) + (16 * g1) + ((-2:ℤ) * kr) + po + (3 * sc) + th + ((-7:ℤ) * u0) + ((-2:ℤ) * u2) + (40 * u6) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-46:ℤ) * x) + zd + ((-1:ℤ) * zz)) := by clear * - cg492raw; omega
          have cg495raw : 0 ≤ 472 * ((-3:ℤ) + ((-3:ℤ) * R) + (2 * a) + ((-3:ℤ) * bb) + ((-1:ℤ) * e2) + (3 * fw) + ((-1:ℤ) * g) + (8 * g1) + ((-2:ℤ) * kr) + o + po + (3 * sc) + th + ((-8:ℤ) * u0) + u1 + ((-2:ℤ) * u2) + u3 + (16 * u6) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-18:ℤ) * x) + zd + ((-1:ℤ) * zz)) + (336) := by linarith only [r2,d0a,d1bz,r6,d2a,d2b,r8,r9,r11,r12,r13,r15,r17,r20,r21,r23,d7a,d3ch1b0z,r32,negz,r4h0b0,d3ch1b1,cg488,cg492]
          have cg495 : 0 ≤ ((-3:ℤ) + ((-3:ℤ) * R) + (2 * a) + ((-3:ℤ) * bb) + ((-1:ℤ) * e2) + (3 * fw) + ((-1:ℤ) * g) + (8 * g1) + ((-2:ℤ) * kr) + o + po + (3 * sc) + th + ((-8:ℤ) * u0) + u1 + ((-2:ℤ) * u2) + u3 + (16 * u6) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-18:ℤ) * x) + zd + ((-1:ℤ) * zz)) := by clear * - cg495raw; omega
          have cg499raw : 0 ≤ 192 * ((-1:ℤ) + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + po + sc + th + ((-1:ℤ) * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * zz)) + (24) := by linarith only [r2,d0a,d1bz,r6,d2a,r7,r11,r13,r15,r17,r22,r23,d3ch1b0z,r4h0b0,cg488]
          have cg499 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + po + sc + th + ((-1:ℤ) * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * zz)) := by clear * - cg499raw; omega
          have cg500raw : 0 ≤ 192 * ((-4:ℤ) + ((-4:ℤ) * R) + a + ((-2:ℤ) * bb) + ((-3:ℤ) * e2) + (3 * fw) + ((-1:ℤ) * g) + (7 * g1) + k + ((-1:ℤ) * kr) + (2 * m) + (2 * o) + (2 * po) + (3 * sc) + ((-21:ℤ) * u0) + ((-1:ℤ) * u1) + ((-3:ℤ) * u2) + u3 + (12 * u6) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-13:ℤ) * x) + zd + ((-2:ℤ) * zz)) + (184) := by linarith only [r2,d0a,d1bz,r6,d2a,d2b,r7,r9,r11,r12,r13,r15,r17,r20,r21,r22,r23,d7a,d3ch1b0z,r32,r4h0b0,cg488,cg495]
          have cg500 : 0 ≤ ((-4:ℤ) + ((-4:ℤ) * R) + a + ((-2:ℤ) * bb) + ((-3:ℤ) * e2) + (3 * fw) + ((-1:ℤ) * g) + (7 * g1) + k + ((-1:ℤ) * kr) + (2 * m) + (2 * o) + (2 * po) + (3 * sc) + ((-21:ℤ) * u0) + ((-1:ℤ) * u1) + ((-3:ℤ) * u2) + u3 + (12 * u6) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-13:ℤ) * x) + zd + ((-2:ℤ) * zz)) := by clear * - cg500raw; omega
          have cg501raw : 0 ≤ 2 * ((-4:ℤ) + ((-4:ℤ) * R) + (2 * a) + ((-1:ℤ) * bb) + ((-3:ℤ) * e2) + (3 * fw) + ((-1:ℤ) * g) + (6 * g1) + k + ((-2:ℤ) * kr) + (2 * o) + (2 * po) + (4 * sc) + th + ((-19:ℤ) * u0) + ((-1:ℤ) * u1) + ((-3:ℤ) * u2) + u3 + (8 * u6) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-8:ℤ) * x) + zd + ((-2:ℤ) * zz)) + (1) := by linarith only [r2,d0a,d1bz,r6,d2b,r7,r9,r12,r17,r20,r21,r22,r23,d7a,r32,r4h0b0,cg488,cg499,cg500]
          have cg501 : 0 ≤ ((-4:ℤ) + ((-4:ℤ) * R) + (2 * a) + ((-1:ℤ) * bb) + ((-3:ℤ) * e2) + (3 * fw) + ((-1:ℤ) * g) + (6 * g1) + k + ((-2:ℤ) * kr) + (2 * o) + (2 * po) + (4 * sc) + th + ((-19:ℤ) * u0) + ((-1:ℤ) * u1) + ((-3:ℤ) * u2) + u3 + (8 * u6) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-8:ℤ) * x) + zd + ((-2:ℤ) * zz)) := by clear * - cg501raw; omega
          have cg502raw : 0 ≤ 62 * ((-5:ℤ) + ((-4:ℤ) * R) + (3 * a) + ((-1:ℤ) * bb) + ((-4:ℤ) * e2) + (3 * fw) + ((-2:ℤ) * g) + (7 * g1) + k + ((-3:ℤ) * kr) + m + (2 * o) + (2 * po) + (5 * sc) + th + ((-23:ℤ) * u0) + ((-2:ℤ) * u1) + ((-3:ℤ) * u2) + u3 + (8 * u6) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-8:ℤ) * x) + zd + ((-3:ℤ) * zz)) + (59) := by linarith only [r2,d0a,d1bz,r6,d2b,r7,r9,r11,r12,r13,r15,r17,r20,r21,r22,r23,d7a,d3ch1b0z,r32,r4h0b0,cg488,cg499,cg500]
          have cg502 : 0 ≤ ((-5:ℤ) + ((-4:ℤ) * R) + (3 * a) + ((-1:ℤ) * bb) + ((-4:ℤ) * e2) + (3 * fw) + ((-2:ℤ) * g) + (7 * g1) + k + ((-3:ℤ) * kr) + m + (2 * o) + (2 * po) + (5 * sc) + th + ((-23:ℤ) * u0) + ((-2:ℤ) * u1) + ((-3:ℤ) * u2) + u3 + (8 * u6) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-8:ℤ) * x) + zd + ((-3:ℤ) * zz)) := by clear * - cg502raw; omega
          have cg507raw : 0 ≤ 24 * ((-6:ℤ) + ((-4:ℤ) * R) + (3 * a) + ((-1:ℤ) * bb) + ((-4:ℤ) * e2) + (3 * fw) + ((-2:ℤ) * g) + (7 * g1) + (2 * k) + ((-3:ℤ) * kr) + m + (2 * o) + (2 * po) + (5 * sc) + th + ((-28:ℤ) * u0) + ((-3:ℤ) * u1) + ((-3:ℤ) * u2) + u3 + (8 * u6) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-8:ℤ) * x) + zd + ((-3:ℤ) * zz)) + (20) := by linarith only [r2,d0a,d1bz,r22,d3ch1b0z,r4h0b0,cg488,cg501,cg502]
          have cg507 : 0 ≤ ((-6:ℤ) + ((-4:ℤ) * R) + (3 * a) + ((-1:ℤ) * bb) + ((-4:ℤ) * e2) + (3 * fw) + ((-2:ℤ) * g) + (7 * g1) + (2 * k) + ((-3:ℤ) * kr) + m + (2 * o) + (2 * po) + (5 * sc) + th + ((-28:ℤ) * u0) + ((-3:ℤ) * u1) + ((-3:ℤ) * u2) + u3 + (8 * u6) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-8:ℤ) * x) + zd + ((-3:ℤ) * zz)) := by clear * - cg507raw; omega
          have cg513raw : 0 ≤ 416 * ((-2:ℤ) + ((-8:ℤ) * R) + a + ((-5:ℤ) * bb) + ((-4:ℤ) * e2) + (4 * fw) + ((-2:ℤ) * g) + (15 * g1) + k + ((-3:ℤ) * kr) + (2 * o) + (3 * po) + (5 * sc) + (2 * th) + ((-33:ℤ) * u0) + ((-2:ℤ) * u1) + ((-4:ℤ) * u2) + u3 + (28 * u6) + ((-2:ℤ) * u7) + ((-2:ℤ) * wp) + ((-31:ℤ) * x) + (2 * zd) + ((-3:ℤ) * zz)) + (392) := by linarith only [r1,r2,d0a,d1bz,r6,d2a,d2b,r7,r8,r9,r11,r12,r13,r15,r20,r21,r22,r23,d7a,r29,r32,negz,r4h0b0,cg500,cg507]
          have cg513 : 0 ≤ ((-2:ℤ) + ((-8:ℤ) * R) + a + ((-5:ℤ) * bb) + ((-4:ℤ) * e2) + (4 * fw) + ((-2:ℤ) * g) + (15 * g1) + k + ((-3:ℤ) * kr) + (2 * o) + (3 * po) + (5 * sc) + (2 * th) + ((-33:ℤ) * u0) + ((-2:ℤ) * u1) + ((-4:ℤ) * u2) + u3 + (28 * u6) + ((-2:ℤ) * u7) + ((-2:ℤ) * wp) + ((-31:ℤ) * x) + (2 * zd) + ((-3:ℤ) * zz)) := by clear * - cg513raw; omega
          have cg515raw : 0 ≤ 704 * ((-2:ℤ) + ((-5:ℤ) * R) + ((-9:ℤ) * bb) + ((-1:ℤ) * e2) + fw + ((-1:ℤ) * g) + (14 * g1) + k + ((-1:ℤ) * kr) + po + (2 * sc) + th + ((-13:ℤ) * u0) + ((-1:ℤ) * u1) + ((-2:ℤ) * u2) + (36 * u6) + ((-1:ℤ) * wp) + ((-42:ℤ) * x)) + (376) := by linarith only [r2,d0a,d1bz,r6,d2a,d2b,r7,r8,r11,r13,r15,r20,r22,r23,r26,d3ch1b0z,r32,negz,r4h0b0,cg487]
          have cg515 : 0 ≤ ((-2:ℤ) + ((-5:ℤ) * R) + ((-9:ℤ) * bb) + ((-1:ℤ) * e2) + fw + ((-1:ℤ) * g) + (14 * g1) + k + ((-1:ℤ) * kr) + po + (2 * sc) + th + ((-13:ℤ) * u0) + ((-1:ℤ) * u1) + ((-2:ℤ) * u2) + (36 * u6) + ((-1:ℤ) * wp) + ((-42:ℤ) * x)) := by clear * - cg515raw; omega
          have cg530raw : 0 ≤ 180 * ((-1:ℤ) + ((-8:ℤ) * R) + ((-11:ℤ) * bb) + ((-3:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + (20 * g1) + k + ((-2:ℤ) * kr) + o + (2 * po) + (3 * sc) + th + ((-16:ℤ) * u0) + ((-1:ℤ) * u1) + ((-3:ℤ) * u2) + (48 * u6) + ((-1:ℤ) * u7) + ((-2:ℤ) * wp) + ((-56:ℤ) * x) + zd + ((-1:ℤ) * zz)) + (164) := by linarith only [r1,r2,d0a,d1bz,r6,d2a,d2b,r7,r8,r11,r13,r15,r20,r21,r22,r23,d7a,d3ch1b0z,r29,r32,negz,r4h0b0,cg515]
          have cg530 : 0 ≤ ((-1:ℤ) + ((-8:ℤ) * R) + ((-11:ℤ) * bb) + ((-3:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + (20 * g1) + k + ((-2:ℤ) * kr) + o + (2 * po) + (3 * sc) + th + ((-16:ℤ) * u0) + ((-1:ℤ) * u1) + ((-3:ℤ) * u2) + (48 * u6) + ((-1:ℤ) * u7) + ((-2:ℤ) * wp) + ((-56:ℤ) * x) + zd + ((-1:ℤ) * zz)) := by clear * - cg530raw; omega
          have cg544raw : 0 ≤ 94 * (((-8:ℤ) * R) + a + ((-3:ℤ) * bb) + ((-5:ℤ) * e2) + (4 * fw) + ((-3:ℤ) * g) + (14 * g1) + k + ((-4:ℤ) * kr) + m + (2 * o) + (3 * po) + (6 * sc) + (2 * th) + ((-29:ℤ) * u0) + ((-2:ℤ) * u1) + ((-4:ℤ) * u2) + u3 + (24 * u6) + ((-3:ℤ) * u7) + ((-2:ℤ) * wp) + ((-26:ℤ) * x) + (3 * zd) + ((-4:ℤ) * zz)) + (72) := by linarith only [r1,r2,d0a,d1bz,r6,d2a,d2b,r7,r8,r9,r11,r12,r13,r15,r20,r21,r22,r23,d7a,d3ch1b0z,r29,r32,r4h0b0,cg513]
          have cg544 : 0 ≤ (((-8:ℤ) * R) + a + ((-3:ℤ) * bb) + ((-5:ℤ) * e2) + (4 * fw) + ((-3:ℤ) * g) + (14 * g1) + k + ((-4:ℤ) * kr) + m + (2 * o) + (3 * po) + (6 * sc) + (2 * th) + ((-29:ℤ) * u0) + ((-2:ℤ) * u1) + ((-4:ℤ) * u2) + u3 + (24 * u6) + ((-3:ℤ) * u7) + ((-2:ℤ) * wp) + ((-26:ℤ) * x) + (3 * zd) + ((-4:ℤ) * zz)) := by clear * - cg544raw; omega
          have cg546raw : 0 ≤ 94 * (1 + ((-2:ℤ) * R) + ((-1:ℤ) * e2) + (3 * fw) + ((-1:ℤ) * g) + (3 * g1) + k + ((-1:ℤ) * kr) + o + po + sc + th + ((-10:ℤ) * u0) + ((-1:ℤ) * u1) + ((-2:ℤ) * u2) + u3 + (4 * u6) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-4:ℤ) * x) + zd + ((-1:ℤ) * zz)) + (58) := by linarith only [r1,r2,d0a,d1bz,r6,d2a,d2b,r7,r8,r9,r11,r12,r13,r15,r20,r21,r22,r23,d7a,d3ch1b0z,r29,r32,r4h0b0,cg513]
          have cg546 : 0 ≤ (1 + ((-2:ℤ) * R) + ((-1:ℤ) * e2) + (3 * fw) + ((-1:ℤ) * g) + (3 * g1) + k + ((-1:ℤ) * kr) + o + po + sc + th + ((-10:ℤ) * u0) + ((-1:ℤ) * u1) + ((-2:ℤ) * u2) + u3 + (4 * u6) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-4:ℤ) * x) + zd + ((-1:ℤ) * zz)) := by clear * - cg546raw; omega
          have cg567raw : 0 ≤ 2 * ((-2:ℤ) + a + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + m + o + (2 * sc) + u3 + ((-1:ℤ) * zz)) + (1) := by linarith only [r9,r11,r12,d3ch1b0z,d3ch1b1,cg487,cg488]
          have cg567 : 0 ≤ ((-2:ℤ) + a + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + m + o + (2 * sc) + u3 + ((-1:ℤ) * zz)) := by clear * - cg567raw; omega
          have cg573raw : 0 ≤ 48 * (1 + ((-6:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-4:ℤ) * e2) + (4 * fw) + ((-2:ℤ) * g) + (11 * g1) + k + ((-4:ℤ) * kr) + (2 * o) + (2 * po) + (5 * sc) + (2 * th) + ((-30:ℤ) * u0) + ((-1:ℤ) * u1) + ((-3:ℤ) * u2) + u3 + (16 * u6) + ((-3:ℤ) * u7) + ((-2:ℤ) * wp) + ((-17:ℤ) * x) + (3 * zd) + ((-3:ℤ) * zz)) + (20) := by linarith only [r1,r2,d0a,d1bz,r6,d2b,r8,r11,r13,r15,r21,r23,d7a,d3ch1b0z,r29,r32,r4h0b0,d3ch1b1,cg544,cg546]
          have cg573 : 0 ≤ (1 + ((-6:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-4:ℤ) * e2) + (4 * fw) + ((-2:ℤ) * g) + (11 * g1) + k + ((-4:ℤ) * kr) + (2 * o) + (2 * po) + (5 * sc) + (2 * th) + ((-30:ℤ) * u0) + ((-1:ℤ) * u1) + ((-3:ℤ) * u2) + u3 + (16 * u6) + ((-3:ℤ) * u7) + ((-2:ℤ) * wp) + ((-17:ℤ) * x) + (3 * zd) + ((-3:ℤ) * zz)) := by clear * - cg573raw; omega
          have cg579raw : 0 ≤ 40 * (2 + ((-7:ℤ) * R) + a + ((-7:ℤ) * e2) + (5 * fw) + ((-3:ℤ) * g) + (12 * g1) + k + ((-5:ℤ) * kr) + ((-1:ℤ) * m) + (3 * o) + (3 * po) + (6 * sc) + (3 * th) + ((-37:ℤ) * u0) + ((-4:ℤ) * u2) + (2 * u3) + (16 * u6) + ((-4:ℤ) * u7) + ((-3:ℤ) * wp) + ((-16:ℤ) * x) + (4 * zd) + ((-4:ℤ) * zz)) + (34) := by linarith only [r1,r2,d0a,d1bz,r6,d2a,d2b,r8,r9,r11,r12,r15,r20,r21,r23,d7a,d3ch1b0z,r29,r32,r4h0b0,d3ch1b1,cg546,cg567,cg573]
          have cg579 : 0 ≤ (2 + ((-7:ℤ) * R) + a + ((-7:ℤ) * e2) + (5 * fw) + ((-3:ℤ) * g) + (12 * g1) + k + ((-5:ℤ) * kr) + ((-1:ℤ) * m) + (3 * o) + (3 * po) + (6 * sc) + (3 * th) + ((-37:ℤ) * u0) + ((-4:ℤ) * u2) + (2 * u3) + (16 * u6) + ((-4:ℤ) * u7) + ((-3:ℤ) * wp) + ((-16:ℤ) * x) + (4 * zd) + ((-4:ℤ) * zz)) := by clear * - cg579raw; omega
          have cg580raw : 0 ≤ 50 * (1 + ((-8:ℤ) * R) + a + ((-7:ℤ) * e2) + (5 * fw) + ((-3:ℤ) * g) + (13 * g1) + k + ((-6:ℤ) * kr) + ((-1:ℤ) * m) + (3 * o) + (3 * po) + (7 * sc) + (3 * th) + ((-40:ℤ) * u0) + ((-4:ℤ) * u2) + (2 * u3) + (16 * u6) + ((-4:ℤ) * u7) + ((-3:ℤ) * wp) + ((-16:ℤ) * x) + (4 * zd) + ((-4:ℤ) * zz)) + (24) := by linarith only [r1,r2,d0a,d1bz,r6,r7,r20,r22,r23,d3ch1b0z,r29,r4h0b0,cg567,cg573,cg579]
          have cg580 : 0 ≤ (1 + ((-8:ℤ) * R) + a + ((-7:ℤ) * e2) + (5 * fw) + ((-3:ℤ) * g) + (13 * g1) + k + ((-6:ℤ) * kr) + ((-1:ℤ) * m) + (3 * o) + (3 * po) + (7 * sc) + (3 * th) + ((-40:ℤ) * u0) + ((-4:ℤ) * u2) + (2 * u3) + (16 * u6) + ((-4:ℤ) * u7) + ((-3:ℤ) * wp) + ((-16:ℤ) * x) + (4 * zd) + ((-4:ℤ) * zz)) := by clear * - cg580raw; omega
          linarith only [cg580,r6,r1,d2a,r7,r17,r21,r23,d1bz,d3ch1b1,r12,r3,r8,cg489,r9,r11,r32,d2ch1b0,cg530,d7ch0b0,r20,r29,r2,r15,r4h0b0,d3ch1b0z]
        ·
          rcases d8c with d8ch0b0 | d8ch1b0
          ·
            have cg584raw : 0 ≤ 192 * (((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + fw + g1 + h + ((-1:ℤ) * o) + ((-1:ℤ) * sr) + u1 + ((-1:ℤ) * wp) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (114) := by linarith only [r1,r2,d1bz,r6,r7,r8,r10,r11,r13,r14,r15,r16,r17,r20,r21,r25,d3ch1b0z,r29,r30,r32,negz,r4h0b0,d2ch1b0,d7ch1b0,d8ch0b0]
            have cg584 : 0 ≤ (((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + fw + g1 + h + ((-1:ℤ) * o) + ((-1:ℤ) * sr) + u1 + ((-1:ℤ) * wp) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg584raw; omega
            have cg588raw : 0 ≤ 44 * ((-2:ℤ) + ((-3:ℤ) * R) + (2 * a) + ((-6:ℤ) * bb) + ((-2:ℤ) * e2) + (2 * fw) + (9 * g1) + (2 * h) + ((-1:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * sr) + th + u3 + (24 * u6) + ((-1:ℤ) * wp) + ((-28:ℤ) * x) + ((-2:ℤ) * yy) + ((-1:ℤ) * zz)) + (34) := by linarith only [r1,d1bz,r8,r9,r10,r11,r12,r15,r16,r17,r20,r25,d3ch1b0z,r30,r32,negz,r4h0b0,d3ch1b1,d8ch0b0,cg584]
            have cg588 : 0 ≤ ((-2:ℤ) + ((-3:ℤ) * R) + (2 * a) + ((-6:ℤ) * bb) + ((-2:ℤ) * e2) + (2 * fw) + (9 * g1) + (2 * h) + ((-1:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * sr) + th + u3 + (24 * u6) + ((-1:ℤ) * wp) + ((-28:ℤ) * x) + ((-2:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg588raw; omega
            linarith only [r1,d3ch1b0z,r21,r12,negz,d2ch1b0,d8ch0b0,r7,r14,r2,r9,r6,r15,d7ch1b0,r29,r30,d3ch1b1,r32,d1bz,r16,r8,r20,r4h0b0,r11,cg584,cg588]
          ·
            rcases d4c with ⟨d4ch0b0,d4ch0b1⟩ | ⟨d4ch1b0,d4ch1b1⟩
            ·
              have d4ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d4ch0b0; omega
              linarith only [r11,r32,r29,r30,d3ch1b0z,r23,r22,d3ch1b1,r14,r20,r12,r21,negz,d1bz,r15,r6,r4h0b0,r25,r2,d2ch1b0,r16,d7ch1b0,d8ch1b0,r13,r9,d4ch0b0z,r10,d2a]
            ·
              linarith only [r18,r2,r30,negz,r16,r22,d1bz,d8ch1b0,r23,d3ch1b1,r9,d3ch1b0z,r4h0b0,d2a,d7ch1b0,d2ch1b0,r21,r11,r10,r32,r0,r14,r12,r20,r6,d4ch1b1,r25,r29,r15]
      ·
        rcases d4c with ⟨d4ch0b0,d4ch0b1⟩ | ⟨d4ch1b0,d4ch1b1⟩
        ·
          have d4ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d4ch0b0; omega
          rcases d9c with ⟨d9ch0b0,d9ch0b1⟩ | ⟨d9ch1b0,d9ch1b1⟩
          ·
            have cg592raw : 0 ≤ 2 * ((-1:ℤ) * u10) + (1) := by linarith only [d10a,d9ch0b1]
            have cg592 : 0 ≤ ((-1:ℤ) * u10) := by clear * - cg592raw; omega
            have cg597raw : 0 ≤ 48 * ((-1:ℤ) + g1 + ((-8:ℤ) * u0)) + (24) := by linarith only [d0a,d4ch0b0z]
            have cg597 : 0 ≤ ((-1:ℤ) + g1 + ((-8:ℤ) * u0)) := by clear * - cg597raw; omega
            have cg598raw : 0 ≤ 2 * ((-1:ℤ) + g1 + ((-12:ℤ) * u0) + u10 + ((-1:ℤ) * u9)) + (1) := by linarith only [d0a,d10bz,d9ch0b1,cg597]
            have cg598 : 0 ≤ ((-1:ℤ) + g1 + ((-12:ℤ) * u0) + u10 + ((-1:ℤ) * u9)) := by clear * - cg598raw; omega
            have cg639raw : 0 ≤ 24 * (a + fw + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + (3 * sc) + th + ((-15:ℤ) * u0) + u10 + u3 + ((-1:ℤ) * u9)) + (6) := by linarith only [d0a,r9,r12,r13,r15,r17,r26,d10bz,d9ch0b1,d3ch1b1,cg598]
            have cg639 : 0 ≤ (a + fw + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + (3 * sc) + th + ((-15:ℤ) * u0) + u10 + u3 + ((-1:ℤ) * u9)) := by clear * - cg639raw; omega
            have cg641raw : 0 ≤ 24 * ((-1:ℤ) + a + fw + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + (2 * sc) + th + ((-15:ℤ) * u0) + u10 + u3 + ((-1:ℤ) * u9)) + (14) := by linarith only [d0a,r9,r12,r15,r17,d10bz,d9ch0b1,d3ch1b1,cg598,cg639]
            have cg641 : 0 ≤ ((-1:ℤ) + a + fw + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + (2 * sc) + th + ((-15:ℤ) * u0) + u10 + u3 + ((-1:ℤ) * u9)) := by clear * - cg641raw; omega
            have cg643raw : 0 ≤ 24 * ((-1:ℤ) + fw + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + th + ((-15:ℤ) * u0) + u10 + u3 + ((-1:ℤ) * u9)) + (18) := by linarith only [d0a,r9,r12,r15,d10bz,d9ch0b1,d3ch1b1,cg598]
            have cg643 : 0 ≤ ((-1:ℤ) + fw + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + th + ((-15:ℤ) * u0) + u10 + u3 + ((-1:ℤ) * u9)) := by clear * - cg643raw; omega
            have cg645raw : 0 ≤ 12 * ((-1:ℤ) + P + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + (2 * fw) + ((-3:ℤ) * g) + g1 + ((-3:ℤ) * m) + (5 * sc) + (3 * th) + ((-10:ℤ) * u0) + (3 * u10) + (2 * u3) + ((-2:ℤ) * u9) + ((-1:ℤ) * wp)) + (10) := by linarith only [r8,r9,r11,r12,r13,r15,r17,r26,r28,d10bz,r33,r4h1b0,d9ch0b1,d3ch1b1,cg641]
            have cg645 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + (2 * fw) + ((-3:ℤ) * g) + g1 + ((-3:ℤ) * m) + (5 * sc) + (3 * th) + ((-10:ℤ) * u0) + (3 * u10) + (2 * u3) + ((-2:ℤ) * u9) + ((-1:ℤ) * wp)) := by clear * - cg645raw; omega
            have cg652raw : 0 ≤ 6 * ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + o + th + ((-5:ℤ) * u0) + u10 + u3 + ((-1:ℤ) * u9) + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) + (4) := by linarith only [r8,r9,r11,r12,r13,r15,r17,r28,d10bz,r33,r4h1b0,d9ch0b1,d3ch1b1,cg643]
            have cg652 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + o + th + ((-5:ℤ) * u0) + u10 + u3 + ((-1:ℤ) * u9) + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg652raw; omega
            linarith only [r33,r27,r15,r4h1b0,cg592,negz,r18,cg645,d3ch1b1,r2,cg643,d2a,r23,d4ch0b1,r21,r28,d1bz,r20,cg652,r32,r11,d2ch1b0,r8,r6,d9ch0b1,r3,r22]
          ·
            have d9ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u1) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d9ch1b0; omega
            have cg655raw : 0 ≤ 4 * ((-1:ℤ) + ((-1:ℤ) * R) + ((-1:ℤ) * e2) + fw + g1 + ((-2:ℤ) * m) + o + sc + th + ((-4:ℤ) * u0) + u1 + u3 + ((-1:ℤ) * zz)) + (3) := by linarith only [d0a,d1bz,r9,r11,r12,r13,r17,r26,r4h1b0,d4ch0b0z,d3ch1b1]
            have cg655 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + ((-1:ℤ) * e2) + fw + g1 + ((-2:ℤ) * m) + o + sc + th + ((-4:ℤ) * u0) + u1 + u3 + ((-1:ℤ) * zz)) := by clear * - cg655raw; omega
            have cg660raw : 0 ≤ 1872 * ((-1:ℤ) + g1 + ((-8:ℤ) * u0)) + (936) := by linarith only [d0a,d4ch0b0z]
            have cg660 : 0 ≤ ((-1:ℤ) + g1 + ((-8:ℤ) * u0)) := by clear * - cg660raw; omega
            have cg663raw : 0 ≤ 144 * ((-1:ℤ) + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + fw + g1 + ((-2:ℤ) * m) + o + (3 * sc) + th + ((-2:ℤ) * u0) + u3 + ((-1:ℤ) * zz)) + (108) := by linarith only [d0a,d1bz,r6,r9,r10,r11,r12,r13,r17,r22,r26,d9ch1b0z,r4h1b0,d3ch1b1,cg655]
            have cg663 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + fw + g1 + ((-2:ℤ) * m) + o + (3 * sc) + th + ((-2:ℤ) * u0) + u3 + ((-1:ℤ) * zz)) := by clear * - cg663raw; omega
            have cg666raw : 0 ≤ 64 * ((-1:ℤ) + g1 + ((-12:ℤ) * u0)) + (32) := by linarith only [d0a,cg660]
            have cg666 : 0 ≤ ((-1:ℤ) + g1 + ((-12:ℤ) * u0)) := by clear * - cg666raw; omega
            have cg671raw : 0 ≤ 4 * ((-1:ℤ) + ((-1:ℤ) * R) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + th + ((-15:ℤ) * u0) + u1 + ((-1:ℤ) * zz)) + (3) := by linarith only [d0a,d1bz,r11,r13,r15,r17,r4h1b0,cg666]
            have cg671 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + th + ((-15:ℤ) * u0) + u1 + ((-1:ℤ) * zz)) := by clear * - cg671raw; omega
            have cg675raw : 0 ≤ 16 * ((-2:ℤ) + ((-2:ℤ) * R) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + (2 * g1) + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + o + (2 * sc) + (2 * th) + ((-17:ℤ) * u0) + u3 + ((-1:ℤ) * zz)) + (8) := by linarith only [r2,d0a,d1bz,r6,r9,r10,r11,r12,r13,r15,r17,r26,d9ch1b0z,r4h1b0,d3ch1b1,cg663,cg666]
            have cg675 : 0 ≤ ((-2:ℤ) + ((-2:ℤ) * R) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + (2 * g1) + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + o + (2 * sc) + (2 * th) + ((-17:ℤ) * u0) + u3 + ((-1:ℤ) * zz)) := by clear * - cg675raw; omega
            have cg676raw : 0 ≤ 276 * ((-1:ℤ) + ((-4:ℤ) * R) + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + (3 * g1) + ((-2:ℤ) * kr) + ((-3:ℤ) * m) + (4 * sc) + (3 * th) + ((-14:ℤ) * u0) + u3 + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) + (185) := by linarith only [r2,d0a,r6,r8,r9,r11,r12,r13,r15,r20,r21,r22,r26,r27,negz,r4h1b0,d3ch1b1,cg666,cg671,cg675]
            have cg676 : 0 ≤ ((-1:ℤ) + ((-4:ℤ) * R) + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + (3 * g1) + ((-2:ℤ) * kr) + ((-3:ℤ) * m) + (4 * sc) + (3 * th) + ((-14:ℤ) * u0) + u3 + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg676raw; omega
            have cg679raw : 0 ≤ 276 * ((-1:ℤ) + g1 + ((-14:ℤ) * u0)) + (138) := by linarith only [d0a,cg666]
            have cg679 : 0 ≤ ((-1:ℤ) + g1 + ((-14:ℤ) * u0)) := by clear * - cg679raw; omega
            have cg682raw : 0 ≤ 198 * ((-2:ℤ) + ((-4:ℤ) * R) + ((-6:ℤ) * bb) + ((-3:ℤ) * e2) + fw + ((-1:ℤ) * g) + (10 * g1) + k + ((-2:ℤ) * kr) + ((-3:ℤ) * m) + o + sc + (2 * th) + ((-13:ℤ) * u0) + u1 + u3 + (24 * u6) + ((-1:ℤ) * wp) + ((-28:ℤ) * x) + ((-2:ℤ) * zz)) + (188) := by linarith only [r2,d0a,d1bz,r6,r8,r9,r10,r11,r12,r13,r15,r20,r22,negz,d9ch1b0z,d3ch1b1,cg671,cg676,cg679]
            have cg682 : 0 ≤ ((-2:ℤ) + ((-4:ℤ) * R) + ((-6:ℤ) * bb) + ((-3:ℤ) * e2) + fw + ((-1:ℤ) * g) + (10 * g1) + k + ((-2:ℤ) * kr) + ((-3:ℤ) * m) + o + sc + (2 * th) + ((-13:ℤ) * u0) + u1 + u3 + (24 * u6) + ((-1:ℤ) * wp) + ((-28:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg682raw; omega
            have cg683raw : 0 ≤ 198 * ((-1:ℤ) + fw + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + th + ((-15:ℤ) * u0) + u3) + (99) := by linarith only [d0a,r9,r12,r15,d3ch1b1,cg679]
            have cg683 : 0 ≤ ((-1:ℤ) + fw + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + th + ((-15:ℤ) * u0) + u3) := by clear * - cg683raw; omega
            have cg686raw : 0 ≤ 294 * (3 + P + ((-2:ℤ) * R) + ((-1:ℤ) * bb) + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + (5 * g1) + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + (2 * th) + ((-8:ℤ) * u0) + ((-2:ℤ) * u1) + ((-1:ℤ) * u10) + u3 + (4 * u6) + u9 + ((-2:ℤ) * wp) + ((-7:ℤ) * x) + ((-2:ℤ) * zz)) + (44) := by linarith only [r2,d0a,d1bz,r6,r8,r10,r11,r13,r15,r20,r21,r22,r27,r28,d10a,r33,negz,d9ch1b0z,d9ch1b1,d3ch1b1,cg671,cg683]
            have cg686 : 0 ≤ (3 + P + ((-2:ℤ) * R) + ((-1:ℤ) * bb) + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + (5 * g1) + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + (2 * th) + ((-8:ℤ) * u0) + ((-2:ℤ) * u1) + ((-1:ℤ) * u10) + u3 + (4 * u6) + u9 + ((-2:ℤ) * wp) + ((-7:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg686raw; omega
            have cg689raw : 0 ≤ 294 * ((-3:ℤ) + P + ((-4:ℤ) * R) + ((-9:ℤ) * bb) + ((-3:ℤ) * e2) + fw + ((-3:ℤ) * g) + (15 * g1) + h + k + ((-2:ℤ) * kr) + ((-3:ℤ) * m) + (2 * th) + ((-38:ℤ) * u0) + (3 * u1) + u3 + (36 * u6) + u9 + ((-2:ℤ) * wp) + ((-42:ℤ) * x) + ((-2:ℤ) * zz)) + (250) := by linarith only [r2,d0a,d1bz,r6,r8,r10,r11,r13,r15,r20,r21,r22,r27,r28,d10a,r33,negz,d9ch1b0z,d9ch1b1,d3ch1b1,cg671,cg683]
            have cg689 : 0 ≤ ((-3:ℤ) + P + ((-4:ℤ) * R) + ((-9:ℤ) * bb) + ((-3:ℤ) * e2) + fw + ((-3:ℤ) * g) + (15 * g1) + h + k + ((-2:ℤ) * kr) + ((-3:ℤ) * m) + (2 * th) + ((-38:ℤ) * u0) + (3 * u1) + u3 + (36 * u6) + u9 + ((-2:ℤ) * wp) + ((-42:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg689raw; omega
            have cg693raw : 0 ≤ 40 * (1 + (2 * P) + ((-2:ℤ) * R) + ((-1:ℤ) * bb) + ((-3:ℤ) * e2) + (2 * fw) + ((-3:ℤ) * g) + (5 * g1) + k + ((-2:ℤ) * kr) + ((-2:ℤ) * m) + (2 * th) + ((-13:ℤ) * u0) + ((-1:ℤ) * u1) + u3 + (4 * u6) + u9 + ((-4:ℤ) * wp) + ((-6:ℤ) * x) + ((-2:ℤ) * zz)) + (36) := by linarith only [r2,d0a,d1bz,r6,r8,r9,r11,r12,r13,r15,r17,r20,r21,r22,r27,r28,d10a,r33,d9ch1b0z,r4h1b0,d9ch1b1,cg686,cg689]
            have cg693 : 0 ≤ (1 + (2 * P) + ((-2:ℤ) * R) + ((-1:ℤ) * bb) + ((-3:ℤ) * e2) + (2 * fw) + ((-3:ℤ) * g) + (5 * g1) + k + ((-2:ℤ) * kr) + ((-2:ℤ) * m) + (2 * th) + ((-13:ℤ) * u0) + ((-1:ℤ) * u1) + u3 + (4 * u6) + u9 + ((-4:ℤ) * wp) + ((-6:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg693raw; omega
            have cg696raw : 0 ≤ 188 * ((-4:ℤ) + P + ((-5:ℤ) * R) + ((-7:ℤ) * bb) + ((-4:ℤ) * e2) + (2 * fw) + ((-4:ℤ) * g) + (15 * g1) + h + k + ((-2:ℤ) * kr) + ((-6:ℤ) * m) + (4 * th) + ((-61:ℤ) * u0) + (4 * u1) + (2 * u3) + (28 * u6) + u9 + ((-3:ℤ) * wp) + ((-33:ℤ) * x) + ((-3:ℤ) * zz)) + (120) := by linarith only [r2,d0a,d1bz,r6,r8,r10,r11,r13,r15,r20,r21,r22,r27,r28,d9ch1b0z,d9ch1b1,d3ch1b1,cg671,cg683,cg689,cg693]
            have cg696 : 0 ≤ ((-4:ℤ) + P + ((-5:ℤ) * R) + ((-7:ℤ) * bb) + ((-4:ℤ) * e2) + (2 * fw) + ((-4:ℤ) * g) + (15 * g1) + h + k + ((-2:ℤ) * kr) + ((-6:ℤ) * m) + (4 * th) + ((-61:ℤ) * u0) + (4 * u1) + (2 * u3) + (28 * u6) + u9 + ((-3:ℤ) * wp) + ((-33:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg696raw; omega
            have cg697raw : 0 ≤ 188 * (2 + P + ((-2:ℤ) * R) + ((-3:ℤ) * e2) + fw + ((-2:ℤ) * g) + (4 * g1) + k + ((-3:ℤ) * kr) + ((-2:ℤ) * m) + (2 * th) + ((-12:ℤ) * u0) + ((-2:ℤ) * u1) + u3 + u9 + ((-3:ℤ) * wp) + ((-2:ℤ) * x) + ((-3:ℤ) * zz)) + (148) := by linarith only [r2,d0a,d1bz,r6,r8,r10,r11,r13,r15,r20,r21,r22,r27,r28,d9ch1b0z,d9ch1b1,d3ch1b1,cg671,cg683,cg689,cg693]
            have cg697 : 0 ≤ (2 + P + ((-2:ℤ) * R) + ((-3:ℤ) * e2) + fw + ((-2:ℤ) * g) + (4 * g1) + k + ((-3:ℤ) * kr) + ((-2:ℤ) * m) + (2 * th) + ((-12:ℤ) * u0) + ((-2:ℤ) * u1) + u3 + u9 + ((-3:ℤ) * wp) + ((-2:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg697raw; omega
            have cg698raw : 0 ≤ 28 * ((-4:ℤ) + P + ((-8:ℤ) * R) + ((-6:ℤ) * bb) + ((-5:ℤ) * e2) + (3 * fw) + ((-5:ℤ) * g) + (14 * g1) + h + k + ((-2:ℤ) * kr) + ((-7:ℤ) * m) + sc + (5 * th) + ((-49:ℤ) * u0) + (4 * u1) + (2 * u3) + (24 * u6) + u9 + ((-4:ℤ) * wp) + ((-28:ℤ) * x) + ((-4:ℤ) * zz)) + (14) := by linarith only [r2,d0a,d1bz,r6,r8,r9,r11,r12,r13,r15,r17,r20,r21,r22,r27,r28,r4h1b0,d9ch1b1,d3ch1b1,cg671,cg682,cg696]
            have cg698 : 0 ≤ ((-4:ℤ) + P + ((-8:ℤ) * R) + ((-6:ℤ) * bb) + ((-5:ℤ) * e2) + (3 * fw) + ((-5:ℤ) * g) + (14 * g1) + h + k + ((-2:ℤ) * kr) + ((-7:ℤ) * m) + sc + (5 * th) + ((-49:ℤ) * u0) + (4 * u1) + (2 * u3) + (24 * u6) + u9 + ((-4:ℤ) * wp) + ((-28:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg698raw; omega
            linarith only [r6,r28,r10,r21,r9,r22,cg671,d4ch0b1,r11,cg697,d1bz,r4h1b0,r18,r26,r8,r12,r20,r15,cg698,cg683,d3ch1b1,r3,r27,d9ch1b1,r2]
        ·
          have d4ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d4ch1b0; omega
          rcases d9c with ⟨d9ch0b0,d9ch0b1⟩ | ⟨d9ch1b0,d9ch1b1⟩
          ·
            have cg701raw : 0 ≤ 2 * ((-1:ℤ) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + m + ((-1:ℤ) * u4)) + (1) := by linarith only [r11,r15,r18,d3ch1b0z,d4ch1b1]
            have cg701 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + m + ((-1:ℤ) * u4)) := by clear * - cg701raw; omega
            linarith only [r33,r28,r23,r5,r16,d1bz,d2a,r21,r32,r22,r11,d10a,r2,r4h1b0,cg701,r6,r8,r20,r27,negz,d4ch1b0z,d9ch0b1,r25,d4ch1b1,d2ch1b0,r15,r18,r10]
          ·
            have d9ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u1) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d9ch1b0; omega
            have cg703raw : 0 ≤ 6 * ((-1:ℤ) + u1) + (2) := by linarith only [d1bz,r10,d3ch1b0z,d9ch1b0z]
            have cg703 : 0 ≤ ((-1:ℤ) + u1) := by clear * - cg703raw; omega
            linarith only [r11,d10a,r15,d9ch1b1,r27,cg703,r2,r20,r21,r33,r28,d4ch1b1,r6,d4ch1b0z,negz,r22,r10,r18]
theorem improvedEasyExc6419 (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc bb : ℤ)
    (hs4 : (g1 ≥ 0))
    (hs6 : (zd ≥ 0))
    (hs28 : (k = (2 * kr)))
    (hs41 : ((g1 % 16) = 0))
    (hs20 : ((((m + 1) / 2) > (th - m)) → ((((th - m) - 0) - a) = (2 * R))))
    (hs3 : (g ≥ 0))
    (hs36 : (sc = ((k + R) - g1)))
    (hs31 : ((min po sr) ≤ kr))
    (hs27 : (fw = ((wp + R) - g1)))
    (hs19 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (hs1 : (h ≥ 0))
    (hs16 : (o = ((2 * e2) + zz)))
    (hs33 : (loss = (-(o + (2 * fw)))))
    (hs14 : (zz ≤ 1))
    (hs5 : (yd ≥ 0))
    (hs17 : (th = (o + (2 * g))))
    (hs15 : ((a + h) = ((2 * o) + yy)))
    (hs46 : (a ≥ 1))
    (hs44 : (zz = (if (g1 > 0) then 1 else 0)))
    (hs37 : ((g1 = 0) ∨ (zd = 0)))
    (hs34 : (x = (e2 + wp)))
    (hs35 : (V = (kr - (2 * x))))
    (hs18 : (k ≥ ((2 * ((m + 1) / 2)) - 0)))
    (hs29 : (po = (a + (2 * R))))
    (hs24 : ((min wp (g1 + yd)) ≤ (g + zd)))
    (hs12 : (yy ≤ 1))
    (hs47 : (((a + zz) + (4 * sc)) ≥ 0))
    (hblockzero : ((((((4 * (max 0 (-V))) + 0) + V) + sc) + zz) ≤ (bb + 3)))
    (hs22 : (P = (e2 + (2 * wp))))
    (hblockq : ((min (((((((4 * (max 0 (-V))) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) (((((((((4 * (max 0 (-V))) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V)) ≤ (bb + 3)))
    (hs23 : ((min (g + zd) (g1 + yd)) ≤ wp))
    (hnonneg : (bb ≥ 0))
    (hs26 : (fw = ((sr - o) - g)))
    (hs21 : ((((g - 0) - R) - (((max 0 (((th - ((m + 1) / 2)) - h) - 0)) + 1) / 2)) ≤ P)) : (((15 * g1) + (44 * (max 0 (-V)))) ≤ (((((52 * x) + (4 * R)) + (11 * bb)) + 0) - 0)) := by
  let u0 : ℤ := (g1 / 16)
  let u1 : ℤ := ((m + 1) / 2)
  let u2 : ℤ := (min po sr)
  let u3 : ℤ := (max 0 ((2 * m) - th))
  let u4 : ℤ := (if (g1 > 0) then 1 else 0)
  let u5 : ℤ := (min wp (g1 + yd))
  let u6 : ℤ := (max 0 (-V))
  let u7 : ℤ := (min (((((((4 * u6) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) (((((((((4 * u6) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V))
  let u8 : ℤ := (min (g + zd) (g1 + yd))
  let u9 : ℤ := (max 0 (((th - u1) - h) - 0))
  let u10 : ℤ := ((u9 + 1) / 2)
  have r0 : (g1 ≥ 0) := hs4
  have r1 : (zd ≥ 0) := hs6
  have r2 : (k = (2 * kr)) := hs28
  have d0a : ((g1 - (16 * u0)) ≥ 0) := by
    clear * - u0
    unfold u0
    first | omega | (split <;> omega)
  have r3 : ((g1 - (16 * u0)) = 0) := by
    clear * - hs41 u0
    first | exact hs41 | (change ((g1 - (16 * u0)) = 0) at hs41; omega) | (dsimp only [u0]; omega)
  have d1b : (2 > ((m + 1) - (2 * u1))) := by
    clear * - u1
    unfold u1
    first | omega | (split <;> omega)
  have r5 : (g ≥ 0) := hs3
  have r6 : (sc = ((k + R) - g1)) := hs36
  have d2a : (u2 ≤ po) := by
    clear * - u2
    unfold u2
    first | omega | (split <;> omega)
  have d2b : (u2 ≤ sr) := by
    clear * - u2
    unfold u2
    first | omega | (split <;> omega)
  have r7 : (u2 ≤ kr) := hs31
  have r8 : (fw = ((wp + R) - g1)) := hs27
  have r9 : (loss ≤ (u3 + 0)) := hs19
  have r10 : (h ≥ 0) := hs1
  have r11 : (o = ((2 * e2) + zz)) := hs16
  have r12 : (loss = (-(o + (2 * fw)))) := hs33
  have r13 : (zz ≤ 1) := hs14
  have r14 : (yd ≥ 0) := hs5
  have r15 : (th = (o + (2 * g))) := hs17
  have r16 : ((a + h) = ((2 * o) + yy)) := hs15
  have r17 : (a ≥ 1) := hs46
  have r18 : (zz = u4) := hs44
  have r20 : (x = (e2 + wp)) := hs34
  have r21 : (V = (kr - (2 * x))) := hs35
  have r22 : (k ≥ ((2 * u1) - 0)) := hs18
  have r23 : (po = (a + (2 * R))) := hs29
  have r25 : (yy ≤ 1) := hs12
  have r26 : (((a + zz) + (4 * sc)) ≥ 0) := hs47
  have r27 : ((((((4 * u6) + 0) + V) + sc) + zz) ≤ (bb + 3)) := hblockzero
  have r28 : (P = (e2 + (2 * wp))) := hs22
  have d7a : (u7 ≤ (((((((4 * u6) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V)) := by
    clear * - u7
    unfold u7
    first | omega | (split <;> omega)
  have d7b : (u7 ≤ (((((((((4 * u6) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V)) := by
    clear * - u7
    unfold u7
    first | omega | (split <;> omega)
  have r29 : (u7 ≤ (bb + 3)) := hblockq
  have r30 : (u8 ≤ wp) := hs23
  have r31 : (bb ≥ 0) := hnonneg
  have r32 : (fw = ((sr - o) - g)) := hs26
  have d10a : (((u9 + 1) - (2 * u10)) ≥ 0) := by
    clear * - u10
    unfold u10
    first | omega | (split <;> omega)
  have d10b : (2 > ((u9 + 1) - (2 * u10))) := by
    clear * - u10
    unfold u10
    first | omega | (split <;> omega)
  have r33 : ((((g - 0) - R) - u10) ≤ P) := hs21
  have r4 : ((u1 ≤ (th - m))) ∨ (((((th - m) - 0) - a) = (2 * R))) := by
    clear * - hs20 u1
    first | exact hs20 | (change ((u1 > (th - m)) → ((((th - m) - 0) - a) = (2 * R))) at hs20; omega) | (dsimp only [u1]; omega)
  have d2c : ((u2 = po)) ∨ ((u2 = sr)) := by
    clear * - u2
    unfold u2
    first | omega | (split <;> omega)
  have d3c : ((((2 * m) - th) ≤ 0) ∧ (0 = u3)) ∨ ((¬ (((2 * m) - th) ≤ 0)) ∧ (u3 = ((2 * m) - th))) := by
    clear * - u3
    unfold u3
    first | omega | (split <;> omega)
  have d4c : ((g1 > 0) ∧ (1 = u4)) ∨ ((¬ (g1 > 0)) ∧ (0 = u4)) := by
    clear * - u4
    unfold u4
    first | omega | (split <;> omega)
  have d6c : (((-V) ≤ 0) ∧ (0 = u6)) ∨ ((¬ ((-V) ≤ 0)) ∧ (u6 = (-V))) := by
    clear * - u6
    unfold u6
    first | omega | (split <;> omega)
  have d7c : ((u7 = (((((((4 * u6) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V))) ∨ ((u7 = (((((((((4 * u6) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V))) := by
    clear * - u7
    unfold u7
    first | omega | (split <;> omega)
  have d8c : ((u8 = (g + zd))) ∨ ((u8 = (g1 + yd))) := by
    clear * - u8
    unfold u8
    first | omega | (split <;> omega)
  have d9c : (((((th - u1) - h) - 0) ≤ 0) ∧ (0 = u9)) ∨ ((¬ ((((th - u1) - h) - 0) ≤ 0)) ∧ (u9 = (((th - u1) - h) - 0))) := by
    clear * - u9
    unfold u9
    first | omega | (split <;> omega)
  exact algebraicCut a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc bb u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 r0 r1 r2 d0a r3 d1b r5 r6 d2a d2b r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r20 r21 r22 r23 r25 r26 r27 r28 d7a d7b r29 r30 r31 r32 d10a d10b r33 r4 d2c d3c d4c d6c d7c d8c d9c
#print axioms improvedEasyExc6419
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
