import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
private theorem algebraicCut (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc bb u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 : ℤ)
    (d0a : ((g1 - (16 * u0)) ≥ 0))
    (r0 : ((g1 - (16 * u0)) = 0))
    (r1 : (V = (kr - (2 * x))))
    (d1a : (u1 ≤ po))
    (d1b : (u1 ≤ sr))
    (r2 : (u1 ≤ kr))
    (r3 : (a = 0))
    (r4 : (((a + zz) + (4 * sc)) ≥ 0))
    (r5 : ((((((4 * u2) + 0) + V) + sc) + zz) ≤ (bb + 3)))
    (r6 : (th = (o + (2 * g))))
    (r7 : (loss = (-(o + (2 * fw)))))
    (r8 : (o = ((2 * e2) + zz)))
    (r9 : (loss ≤ (u3 + 0)))
    (r10 : (g ≥ 0))
    (d4a : (u4 ≤ (g + zd)))
    (d4b : (u4 ≤ (g1 + yd)))
    (r11 : (u4 ≤ wp))
    (d5b : (2 > ((m + 1) - (2 * u5))))
    (r12 : (k ≥ ((2 * u5) - 0)))
    (r13 : (o ≥ 0))
    (r14 : (zz = u6))
    (r15 : (po = (a + (2 * R))))
    (r16 : (g1 ≥ 0))
    (d7a : (u7 ≤ (((((((4 * u2) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V)))
    (d7b : (u7 ≤ (((((((((4 * u2) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V)))
    (r17 : (u7 ≤ (bb + 3)))
    (r18 : (k = (2 * kr)))
    (r19 : (fw = ((wp + R) - g1)))
    (r20 : (m ≤ (2 * th)))
    (r21 : ((a + h) = ((2 * o) + yy)))
    (r22 : (yd ≥ 0))
    (r23 : (zd ≥ 0))
    (r24 : (fw = ((sr - o) - g)))
    (r25 : (bb ≥ 0))
    (r26 : (x = (e2 + wp)))
    (d8a : (u8 ≥ (((4 * m) + 0) - 1)))
    (d9a : (u9 ≥ (a + 0)))
    (d9b : (u9 ≥ u8))
    (r27 : ((-u9) ≤ (zz + (4 * (R - g1)))))
    (r29 : (yy ≥ 0))
    (d1c : ((u1 = po)) ∨ ((u1 = sr)))
    (d2c : (((-V) ≤ 0) ∧ (0 = u2)) ∨ ((¬ ((-V) ≤ 0)) ∧ (u2 = (-V))))
    (d3c : ((((2 * m) - th) ≤ 0) ∧ (0 = u3)) ∨ ((¬ (((2 * m) - th) ≤ 0)) ∧ (u3 = ((2 * m) - th))))
    (d4c : ((u4 = (g + zd))) ∨ ((u4 = (g1 + yd))))
    (d6c : ((g1 > 0) ∧ (1 = u6)) ∨ ((¬ (g1 > 0)) ∧ (0 = u6)))
    (d7c : ((u7 = (((((((4 * u2) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V))) ∨ ((u7 = (((((((((4 * u2) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V))))
    (d8c : ((u8 = (((4 * m) + 0) - 1))) ∨ ((u8 = ((((2 * m) + a) + 0) - h))))
    (d9c : ((u9 = (a + 0))) ∨ ((u9 = u8)))
    (r28 : ((u5 ≤ (th - m))) ∨ (((((th - m) - 0) - a) = (2 * R)))) : (((22 * g1) + (40 * u2)) ≤ (((((((((64 * x) + (6 * zz)) + (5 * zd)) + (4 * k)) + (12 * R)) + (10 * bb)) - 0) + 0) + 0)) := by
  by_contra neg
  have d5bz : (((-1:ℤ) * m) + (2 * u5)) ≥ 0 := by clear * - d5b; omega
  have negz : ((-1:ℤ) + (22 * g1) + (40 * u2) + ((-64:ℤ) * x) + ((-6:ℤ) * zz) + ((-5:ℤ) * zd) + ((-4:ℤ) * k) + ((-12:ℤ) * R) + ((-10:ℤ) * bb)) ≥ 0 := by clear * - neg; omega
  rcases d3c with ⟨d3ch0b0,d3ch0b1⟩ | ⟨d3ch1b0,d3ch1b1⟩
  ·
    rcases d4c with d4ch0b0 | d4ch1b0
    ·
      rcases d6c with ⟨d6ch0b0,d6ch0b1⟩ | ⟨d6ch1b0,d6ch1b1⟩
      ·
        have d6ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d6ch0b0; omega
        rcases d7c with d7ch0b0 | d7ch1b0
        ·
          have cg1raw : 0 ≤ 2 * (((-1:ℤ) * e2) + o + ((-1:ℤ) * u6)) + (1) := by linarith only [r8,r13,r14,d6ch0b1]
          have cg1 : 0 ≤ (((-1:ℤ) * e2) + o + ((-1:ℤ) * u6)) := by clear * - cg1raw; omega
          have cg3raw : 0 ≤ 16 * ((-1:ℤ) + g1 + ((-14:ℤ) * u0)) + (14) := by linarith only [d0a,d6ch0b0z]
          have cg3 : 0 ≤ ((-1:ℤ) + g1 + ((-14:ℤ) * u0)) := by clear * - cg3raw; omega
          linarith only [cg3,cg1,d7ch0b0,d6ch0b1,d4ch0b0,d3ch0b1,negz,r26,r23,r19,r18,r17,r14,r11,r10,r9,r8,r7,r5,r4,r3,r1,r0]
        ·
          rcases d1c with d1ch0b0 | d1ch1b0
          ·
            rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
            ·
              linarith only [d4ch0b0,negz,r7,d3ch0b1,d6ch0b1,r8,d6ch0b0z,r11,r9,d1ch0b0,r15,r14,d2ch0b1,r18,r19,r3,r23,r24,r2,r25,r26,d1b]
            ·
              have d2ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d2ch1b0; omega
              rcases d9c with d9ch0b0 | d9ch1b0
              ·
                linarith only [r1,d2ch1b0z,d1ch0b0,d4b,d6ch0b1,d6ch0b0z,d9ch0b0,d4ch0b0,r18,r10,r8,r14,r5,negz,r15,r22,r27,r3,d7ch1b0,r2,r13,d7a]
              ·
                rcases d8c with d8ch0b0 | d8ch1b0
                ·
                  linarith only [d5bz,d4b,r27,d2ch1b0z,d8ch0b0,r24,r9,r12,r22,d1b,r19,r5,r18,r14,r7,r15,negz,d9ch1b0,d4ch0b0,r26,r8,r3,d7a,r2,r13,d7ch1b0,r1,d3ch0b1,d6ch0b1,d1ch0b0]
                ·
                  linarith only [d1ch0b0,r3,r29,r13,d2ch1b0z,d7ch1b0,r2,d8ch1b0,r22,r20,d8a,r6,r15,d7a,r18,d6ch0b1,r14,r1,d4b,r21,d9ch1b0,r5,r8,r27,d6ch0b0z,negz,d4ch0b0]
          ·
            have cg7raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u2) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
            have cg7 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u2) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg7raw; omega
            have cg11raw : 0 ≤ 20 * (a + (2 * sc) + ((-1:ℤ) * u6) + zz) + (10) := by linarith only [r3,r4,r14,d6ch0b1]
            have cg11 : 0 ≤ (a + (2 * sc) + ((-1:ℤ) * u6) + zz) := by clear * - cg11raw; omega
            have cg13raw : 0 ≤ 50 * ((-1:ℤ) + ((-6:ℤ) * R) + a + ((-4:ℤ) * bb) + ((-1:ℤ) * e2) + (2 * fw) + (2 * g) + (10 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + o + sc + ((-1:ℤ) * u1) + (16 * u2) + ((-1:ℤ) * u4) + ((-1:ℤ) * u6) + ((-1:ℤ) * wp) + ((-26:ℤ) * x) + ((-2:ℤ) * zz)) + (39) := by linarith only [r1,d1b,r2,r3,r7,r8,r9,r10,d4a,r11,r14,r17,r18,r19,r22,r23,r24,r26,d7ch1b0,d3ch0b1,d6ch0b1,cg7,cg11]
            have cg13 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + a + ((-4:ℤ) * bb) + ((-1:ℤ) * e2) + (2 * fw) + (2 * g) + (10 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + o + sc + ((-1:ℤ) * u1) + (16 * u2) + ((-1:ℤ) * u4) + ((-1:ℤ) * u6) + ((-1:ℤ) * wp) + ((-26:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg13raw; omega
            have cg17raw : 0 ≤ 50 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * u6)) + (25) := by linarith only [r7,r8,r9,r14,d3ch0b1,d6ch0b1]
            have cg17 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * u6)) := by clear * - cg17raw; omega
            have cg18raw : 0 ≤ 2 * (((-1:ℤ) * e2) + o + ((-1:ℤ) * u6)) + (1) := by linarith only [r8,r13,r14,d6ch0b1]
            have cg18 : 0 ≤ (((-1:ℤ) * e2) + o + ((-1:ℤ) * u6)) := by clear * - cg18raw; omega
            linarith only [cg17,cg13,cg11,cg18,d1ch1b0,d6ch0b1,r18,r8,r17,r26,d4ch0b0,r10,r3,r14,r11,d7ch1b0,r19,r22,r1,r23,r2,r24]
      ·
        have d6ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d6ch1b0; omega
        rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
        ·
          linarith only [r8,r13,r11,r14,r1,r23,r26,r25,d2ch0b1,d2ch0b0,negz,d4ch0b0,d6ch1b1,d3ch0b1,d6ch1b0z,r19,r10,r18,r9,r7]
        ·
          have d2ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d2ch1b0; omega
          rcases d1c with d1ch0b0 | d1ch1b0
          ·
            rcases d9c with d9ch0b0 | d9ch1b0
            ·
              have cg19raw : 0 ≤ 2 * ((-1:ℤ) + ((-1:ℤ) * R) + x) + (1) := by linarith only [r1,r2,r3,r15,d2ch1b0z,d1ch0b0]
              have cg19 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + x) := by clear * - cg19raw; omega
              linarith only [r5,negz,r1,cg19,r23,r2,d9ch0b0,d1ch0b0,r27,r3,r4,r18,r16,r15,r14,d6ch1b1]
            ·
              rcases d8c with d8ch0b0 | d8ch1b0
              ·
                have cg25raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u2) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
                have cg25 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u2) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg25raw; omega
                have cg29raw : 0 ≤ 4 * ((-1:ℤ) + ((-3:ℤ) * R) + ((-5:ℤ) * bb) + (8 * g1) + ((-2:ℤ) * k) + ((-1:ℤ) * m) + (20 * u2) + ((-1:ℤ) * u6) + u9 + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-2:ℤ) * zz)) + (3) := by linarith only [r14,r23,d8a,d9b,r27,negz,d6ch1b1]
                have cg29 : 0 ≤ ((-1:ℤ) + ((-3:ℤ) * R) + ((-5:ℤ) * bb) + (8 * g1) + ((-2:ℤ) * k) + ((-1:ℤ) * m) + (20 * u2) + ((-1:ℤ) * u6) + u9 + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-2:ℤ) * zz)) := by clear * - cg29raw; omega
                have cg30raw : 0 ≤ 12 * ((-1:ℤ) + ((-5:ℤ) * R) + a + ((-5:ℤ) * bb) + (10 * g1) + ((-2:ℤ) * k) + ((-3:ℤ) * m) + (3 * sc) + (20 * u2) + ((-2:ℤ) * u6) + u9 + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-1:ℤ) * zz)) + (8) := by linarith only [r3,r4,r14,d8a,d9b,d6ch1b1,cg25,cg29]
                have cg30 : 0 ≤ ((-1:ℤ) + ((-5:ℤ) * R) + a + ((-5:ℤ) * bb) + (10 * g1) + ((-2:ℤ) * k) + ((-3:ℤ) * m) + (3 * sc) + (20 * u2) + ((-2:ℤ) * u6) + u9 + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-1:ℤ) * zz)) := by clear * - cg30raw; omega
                have cg40raw : 0 ≤ 300 * ((2 * R) + ((-2:ℤ) * g1) + ((-2:ℤ) * m) + ((-1:ℤ) * u6) + u9 + zz) + (150) := by linarith only [r14,d8a,d9b,r27,d6ch1b1]
                have cg40 : 0 ≤ ((2 * R) + ((-2:ℤ) * g1) + ((-2:ℤ) * m) + ((-1:ℤ) * u6) + u9 + zz) := by clear * - cg40raw; omega
                have cg41raw : 0 ≤ 2 * (R + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * g1) + ((-4:ℤ) * m) + th + ((-1:ℤ) * u6) + u9) + (1) := by linarith only [r6,r8,d8a,d9b,d3ch0b0,d6ch1b1,cg40]
                have cg41 : 0 ≤ (R + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * g1) + ((-4:ℤ) * m) + th + ((-1:ℤ) * u6) + u9) := by clear * - cg41raw; omega
                linarith only [cg41,negz,r11,r12,r18,r14,d1ch0b0,r23,d6ch1b1,r4,r26,r1,d5bz,r5,r2,r8,r16,r15,d4ch0b0,r3,r6,d8ch0b0,cg30,d9ch1b0]
              ·
                have cg46raw : 0 ≤ 2 * ((-1:ℤ) + ((-1:ℤ) * R) + po + ((-1:ℤ) * u1) + x) + (1) := by linarith only [r1,d1a,r2,r3,r15,d2ch1b0z]
                have cg46 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + po + ((-1:ℤ) * u1) + x) := by clear * - cg46raw; omega
                linarith only [r1,r3,r4,r5,r21,d8ch1b0,r13,r14,d1ch0b0,r18,negz,d6ch1b1,d2ch1b0z,d9ch1b0,r12,r23,r29,d5bz,cg46,r27,r16]
          ·
            linarith only [d1a,r1,d1ch1b0,r2,r24,r19,r14,d6ch1b1,r26,r8,r10,d6ch1b0z,r3,r15,r13,d2ch1b0z]
    ·
      rcases d6c with ⟨d6ch0b0,d6ch0b1⟩ | ⟨d6ch1b0,d6ch1b1⟩
      ·
        have d6ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d6ch0b0; omega
        rcases d1c with d1ch0b0 | d1ch1b0
        ·
          rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
          ·
            linarith only [r26,r11,r14,r2,r8,d1ch0b0,r3,r22,d2ch0b1,d6ch0b0z,negz,r25,r9,r23,r15,r13,d4ch1b0,d3ch0b1,d6ch0b1,r19,r18,r7]
          ·
            have d2ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d2ch1b0; omega
            rcases d7c with d7ch0b0 | d7ch1b0
            ·
              have cg54raw : 0 ≤ 2 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * u6)) + (1) := by linarith only [r7,r8,r9,r14,d6ch0b1,d3ch0b1]
              have cg54 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * u6)) := by clear * - cg54raw; omega
              linarith only [r26,r1,r4,negz,r5,d6ch0b0z,cg54,d7ch0b0,d1ch0b0,r15,d4ch1b0,r19,r18,r14,r23,r11,r3,r2,r8,d6ch0b1,d7b]
            ·
              rcases d9c with d9ch0b0 | d9ch1b0
              ·
                linarith only [r14,d7a,r8,r4,r5,negz,d6ch0b1,r1,d9ch0b0,r18,r22,d2ch1b0z,d1ch0b0,r15,r13,d6ch0b0z,r27,d7ch1b0,r2,r3]
              ·
                rcases d8c with d8ch0b0 | d8ch1b0
                ·
                  linarith only [r14,r22,r13,d8ch0b0,r12,r1,r7,d1ch0b0,d3ch0b1,d6ch0b1,r26,d2ch1b0z,d9ch1b0,r18,r2,r27,r5,d7ch1b0,r8,r15,r4,r9,r3,r19,d5bz,d7a,negz]
                ·
                  linarith only [d2ch1b0z,r21,r1,r5,d7a,r8,r18,r3,r22,d9ch1b0,d7ch1b0,r2,r29,d6ch0b0z,d8a,r14,r13,r15,r27,r4,negz,d8ch1b0,d1ch0b0,d6ch0b1]
        ·
          have cg55raw : 0 ≤ 2 * (((-1:ℤ) * e2) + o + ((-1:ℤ) * u6)) + (1) := by linarith only [r8,r13,r14,d6ch0b1]
          have cg55 : 0 ≤ (((-1:ℤ) * e2) + o + ((-1:ℤ) * u6)) := by clear * - cg55raw; omega
          linarith only [r7,r11,r2,r10,r4,d4a,cg55,r18,r22,r8,r3,r19,r5,d6ch0b0z,d3ch0b1,negz,r26,d6ch0b1,d1ch1b0,r9,r1,d4ch1b0,r14,r24]
      ·
        have d6ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d6ch1b0; omega
        rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
        ·
          linarith only [r14,d6ch1b1,r22,d2ch0b1,r16,r13,r23,negz,r9,r8,d3ch0b1,r1,d4ch1b0,r25,r18,r7,d2ch0b0,r19,r26,r11]
        ·
          have d2ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d2ch1b0; omega
          rcases d9c with d9ch0b0 | d9ch1b0
          ·
            rcases d1c with d1ch0b0 | d1ch1b0
            ·
              have cg61raw : 0 ≤ 2 * ((-1:ℤ) + ((-1:ℤ) * R) + x) + (1) := by linarith only [r1,r2,r3,r15,d1ch0b0,d2ch1b0z]
              have cg61 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + x) := by clear * - cg61raw; omega
              linarith only [d9ch0b0,r23,r1,r2,r15,r5,r3,r4,r27,negz,d6ch1b1,r18,r14,cg61,r16,d1ch0b0]
            ·
              linarith only [d2ch1b0z,r19,r8,d6ch1b1,r2,d1ch1b0,r1,d1a,r10,d6ch1b0z,r13,r15,r3,r24,r26,r14]
          ·
            rcases d8c with d8ch0b0 | d8ch1b0
            ·
              have cg68raw : 0 ≤ 4 * ((-1:ℤ) + ((-7:ℤ) * R) + ((-7:ℤ) * bb) + (14 * g1) + ((-3:ℤ) * k) + ((-1:ℤ) * m) + (30 * u2) + u9 + ((-48:ℤ) * x) + ((-3:ℤ) * zd) + ((-4:ℤ) * zz)) + (2) := by linarith only [r3,r23,r25,d8a,d9a,d9b,r27,negz,d6ch1b0z]
              have cg68 : 0 ≤ ((-1:ℤ) + ((-7:ℤ) * R) + ((-7:ℤ) * bb) + (14 * g1) + ((-3:ℤ) * k) + ((-1:ℤ) * m) + (30 * u2) + u9 + ((-48:ℤ) * x) + ((-3:ℤ) * zd) + ((-4:ℤ) * zz)) := by clear * - cg68raw; omega
              have cg69raw : 0 ≤ 8 * (((-1:ℤ) * R) + ((-2:ℤ) * bb) + (3 * g1) + ((-1:ℤ) * k) + ((-4:ℤ) * m) + (10 * u2) + u5 + (2 * u9) + ((-16:ℤ) * x) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) + (5) := by linarith only [r3,d5bz,r23,r25,d8a,d9a,d9b,r27,negz,d6ch1b0z]
              have cg69 : 0 ≤ (((-1:ℤ) * R) + ((-2:ℤ) * bb) + (3 * g1) + ((-1:ℤ) * k) + ((-4:ℤ) * m) + (10 * u2) + u5 + (2 * u9) + ((-16:ℤ) * x) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) := by clear * - cg69raw; omega
              linarith only [d9ch1b0,r14,d6ch1b1,d6ch1b0z,d2ch1b1,r5,d8ch0b0,r23,r27,r18,cg69,d5bz,cg68,r12,r1,r3,r4,r25]
            ·
              have cg77raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u2) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
              have cg77 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u2) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg77raw; omega
              have cg84raw : 0 ≤ 2 * ((-1:ℤ) + ((-3:ℤ) * R) + a + ((-2:ℤ) * bb) + (5 * g1) + ((-1:ℤ) * k) + (2 * sc) + (10 * u2) + ((-16:ℤ) * x) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) + (1) := by linarith only [r3,r4,r25,d6ch1b0z,cg77]
              have cg84 : 0 ≤ ((-1:ℤ) + ((-3:ℤ) * R) + a + ((-2:ℤ) * bb) + (5 * g1) + ((-1:ℤ) * k) + (2 * sc) + (10 * u2) + ((-16:ℤ) * x) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) := by clear * - cg84raw; omega
              have cg98raw : 0 ≤ 16 * ((-1:ℤ) + R + a + ((-1:ℤ) * g1) + h + k + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * u6) + u9 + x + zz) + (8) := by linarith only [r1,r3,d5bz,r12,r13,r14,r18,r21,d9a,r27,r29,d8ch1b0,d9ch1b0,d2ch1b0z,d6ch1b1]
              have cg98 : 0 ≤ ((-1:ℤ) + R + a + ((-1:ℤ) * g1) + h + k + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * u6) + u9 + x + zz) := by clear * - cg98raw; omega
              linarith only [cg98,r21,r1,r3,r5,r13,d6ch1b0z,r29,d2ch1b0z,d6ch1b1,d8ch1b0,r18,d2ch1b1,cg84,r27,d9ch1b0,r12,d5bz,r14,r23]
  ·
    have d3ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d3ch1b0; omega
    rcases d6c with ⟨d6ch0b0,d6ch0b1⟩ | ⟨d6ch1b0,d6ch1b1⟩
    ·
      have d6ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d6ch0b0; omega
      rcases d4c with d4ch0b0 | d4ch1b0
      ·
        rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
        ·
          rcases r28 with r28h0b0 | r28h1b0
          ·
            rcases d7c with d7ch0b0 | d7ch1b0
            ·
              linarith only [r4,r3,r6,r7,r9,r8,r19,r1,d6ch0b1,r28h0b0,d2ch0b1,r17,r11,d2ch0b0,r25,r14,r26,d4ch0b0,d3ch1b1,r23,d3ch1b0z,d5bz,r18,negz,d7ch0b0]
            ·
              linarith only [d5bz,r11,d6ch0b1,d3ch1b0z,r9,r17,d3ch1b1,r23,d4ch0b0,r14,r6,r13,d2ch0b0,r28h0b0,r7,r4,r1,r26,negz,d7ch1b0,r19,r8,r22,r18,r3]
          ·
            have cg108raw : 0 ≤ 496 * ((-1:ℤ) + g1 + ((-8:ℤ) * u0)) + (248) := by linarith only [d0a,d6ch0b0z]
            have cg108 : 0 ≤ ((-1:ℤ) + g1 + ((-8:ℤ) * u0)) := by clear * - cg108raw; omega
            have cg110raw : 0 ≤ 2 * (((-1:ℤ) * R) + ((-1:ℤ) * e2) + fw + ((-2:ℤ) * m) + o + (2 * th) + u3 + ((-1:ℤ) * u6)) + (1) := by linarith only [r3,r7,r8,r9,r14,r20,d6ch0b1,r28h1b0,d3ch1b1]
            have cg110 : 0 ≤ (((-1:ℤ) * R) + ((-1:ℤ) * e2) + fw + ((-2:ℤ) * m) + o + (2 * th) + u3 + ((-1:ℤ) * u6)) := by clear * - cg110raw; omega
            have cg115raw : 0 ≤ 24 * ((-1:ℤ) + g1 + ((-12:ℤ) * u0)) + (12) := by linarith only [d0a,cg108]
            have cg115 : 0 ≤ ((-1:ℤ) + g1 + ((-12:ℤ) * u0)) := by clear * - cg115raw; omega
            have cg122raw : 0 ≤ 24 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u2) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (12) := by linarith only [r23,negz]
            have cg122 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u2) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg122raw; omega
            have cg127raw : 0 ≤ 24 * ((-1:ℤ) + g1 + ((-14:ℤ) * u0)) + (12) := by linarith only [d0a,cg115]
            have cg127 : 0 ≤ ((-1:ℤ) + g1 + ((-14:ℤ) * u0)) := by clear * - cg127raw; omega
            have cg129raw : 0 ≤ 2 * ((-1:ℤ) + ((-4:ℤ) * R) + ((-2:ℤ) * bb) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (6 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * m) + th + ((-8:ℤ) * u0) + (10 * u2) + u5 + ((-16:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) + (1) := by linarith only [d0a,r3,r6,r8,d5bz,r25,r28h1b0,cg122]
            have cg129 : 0 ≤ ((-1:ℤ) + ((-4:ℤ) * R) + ((-2:ℤ) * bb) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (6 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * m) + th + ((-8:ℤ) * u0) + (10 * u2) + u5 + ((-16:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) := by clear * - cg129raw; omega
            have cg130raw : 0 ≤ 2 * ((-1:ℤ) + g1 + ((-15:ℤ) * u0)) + (1) := by linarith only [d0a,cg127]
            have cg130 : 0 ≤ ((-1:ℤ) + g1 + ((-15:ℤ) * u0)) := by clear * - cg130raw; omega
            have cg135raw : 0 ≤ 2 * (((-1:ℤ) * R) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + u5 + ((-1:ℤ) * u6)) + (1) := by linarith only [r3,r6,r8,d5bz,r14,d6ch0b1,r28h1b0]
            have cg135 : 0 ≤ (((-1:ℤ) * R) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + u5 + ((-1:ℤ) * u6)) := by clear * - cg135raw; omega
            linarith only [cg130,cg129,r0,d2ch0b1,r25,d3ch1b1,cg110,r8,r3,r14,r20,d4ch0b0,r12,d6ch0b1,r23,cg135,r11,r28h1b0,r26,r6,r19]
        ·
          have d2ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d2ch1b0; omega
          rcases d7c with d7ch0b0 | d7ch1b0
          ·
            have cg136raw : 0 ≤ 2 * (((-1:ℤ) * e2) + o + ((-1:ℤ) * u6)) + (1) := by linarith only [r8,r13,r14,d6ch0b1]
            have cg136 : 0 ≤ (((-1:ℤ) * e2) + o + ((-1:ℤ) * u6)) := by clear * - cg136raw; omega
            have cg145raw : 0 ≤ 80 * ((-1:ℤ) + g1 + ((-8:ℤ) * u0)) + (40) := by linarith only [d0a,d6ch0b0z]
            have cg145 : 0 ≤ ((-1:ℤ) + g1 + ((-8:ℤ) * u0)) := by clear * - cg145raw; omega
            have cg149raw : 0 ≤ 8 * ((-1:ℤ) + g1 + ((-12:ℤ) * u0)) + (4) := by linarith only [d0a,cg145]
            have cg149 : 0 ≤ ((-1:ℤ) + g1 + ((-12:ℤ) * u0)) := by clear * - cg149raw; omega
            have cg150raw : 0 ≤ 8 * ((-1:ℤ) + fw + ((-1:ℤ) * g) + g1 + k + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + th + ((-15:ℤ) * u0) + u3 + ((-1:ℤ) * u5)) + (7) := by linarith only [d0a,r6,r7,r9,r12,r18,d3ch1b1,cg145]
            have cg150 : 0 ≤ ((-1:ℤ) + fw + ((-1:ℤ) * g) + g1 + k + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + th + ((-15:ℤ) * u0) + u3 + ((-1:ℤ) * u5)) := by clear * - cg150raw; omega
            have cg152raw : 0 ≤ 40 * (1 + ((-5:ℤ) * R) + a + ((-3:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (10 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + o + sc + th + ((-8:ℤ) * u0) + (16 * u2) + u3 + ((-2:ℤ) * u6) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-24:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) + (38) := by linarith only [d0a,r1,r3,r6,r7,r8,r9,r10,d5bz,r12,r14,d7a,r17,r18,r19,r23,r26,negz,d6ch0b1,d3ch1b1,d2ch1b0z,cg136]
            have cg152 : 0 ≤ (1 + ((-5:ℤ) * R) + a + ((-3:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (10 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + o + sc + th + ((-8:ℤ) * u0) + (16 * u2) + u3 + ((-2:ℤ) * u6) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-24:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) := by clear * - cg152raw; omega
            have cg155raw : 0 ≤ 40 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u2) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (20) := by linarith only [r23,negz]
            have cg155 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u2) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg155raw; omega
            have cg162raw : 0 ≤ 4 * ((-1:ℤ) + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + k + ((-2:ℤ) * kr) + ((-1:ℤ) * m) + (2 * sc) + (2 * th) + x) + (2) := by linarith only [r1,r3,r4,r6,r8,d5bz,r12,r18,r20,d2ch1b0z]
            have cg162 : 0 ≤ ((-1:ℤ) + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + k + ((-2:ℤ) * kr) + ((-1:ℤ) * m) + (2 * sc) + (2 * th) + x) := by clear * - cg162raw; omega
            have cg164raw : 0 ≤ 4 * (a + sc + ((-1:ℤ) * u6) + zz) + (1) := by linarith only [r3,r4,r14,d6ch0b1]
            have cg164 : 0 ≤ (a + sc + ((-1:ℤ) * u6) + zz) := by clear * - cg164raw; omega
            have cg169raw : 0 ≤ 16 * ((-1:ℤ) + g1 + k + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + th + ((-14:ℤ) * u0)) + (8) := by linarith only [d0a,d5bz,r12,r18,r20,cg149]
            have cg169 : 0 ≤ ((-1:ℤ) + g1 + k + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + th + ((-14:ℤ) * u0)) := by clear * - cg169raw; omega
            have cg171raw : 0 ≤ 2 * ((-1:ℤ) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + g1 + k + ((-2:ℤ) * kr) + ((-1:ℤ) * m) + th + ((-15:ℤ) * u0) + u5 + ((-1:ℤ) * u6) + x) + (1) := by linarith only [d0a,r1,r6,r8,d5bz,r14,r18,d6ch0b1,d2ch1b0z,cg169]
            have cg171 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + g1 + k + ((-2:ℤ) * kr) + ((-1:ℤ) * m) + th + ((-15:ℤ) * u0) + u5 + ((-1:ℤ) * u6) + x) := by clear * - cg171raw; omega
            have cg174raw : 0 ≤ 16 * (2 + ((-2:ℤ) * R) + ((-1:ℤ) * V) + (2 * a) + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + (6 * g1) + k + ((-3:ℤ) * kr) + ((-2:ℤ) * m) + (2 * sc) + (2 * th) + ((-11:ℤ) * u0) + (8 * u2) + u3 + ((-1:ℤ) * u6) + ((-2:ℤ) * u7) + ((-1:ℤ) * wp) + ((-12:ℤ) * x) + zd + ((-1:ℤ) * zz)) + (7) := by linarith only [d0a,r1,r3,r5,r6,r8,d5bz,r14,d7a,r17,r18,r19,r23,r26,d3ch1b1,d2ch1b0z,cg150,cg152,cg169]
            have cg174 : 0 ≤ (2 + ((-2:ℤ) * R) + ((-1:ℤ) * V) + (2 * a) + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + (6 * g1) + k + ((-3:ℤ) * kr) + ((-2:ℤ) * m) + (2 * sc) + (2 * th) + ((-11:ℤ) * u0) + (8 * u2) + u3 + ((-1:ℤ) * u6) + ((-2:ℤ) * u7) + ((-1:ℤ) * wp) + ((-12:ℤ) * x) + zd + ((-1:ℤ) * zz)) := by clear * - cg174raw; omega
            have cg177raw : 0 ≤ 48 * (1 + ((-1:ℤ) * V) + (2 * a) + bb + ((-1:ℤ) * e2) + (2 * fw) + ((-3:ℤ) * g) + g1 + (3 * k) + ((-4:ℤ) * kr) + ((-3:ℤ) * m) + (2 * sc) + (4 * th) + ((-10:ℤ) * u0) + (2 * u3) + ((-2:ℤ) * u5) + ((-1:ℤ) * u6) + ((-1:ℤ) * u7) + zd) + (24) := by linarith only [r1,r3,r5,r6,r7,r8,r9,d5bz,r12,r14,d7a,r17,r18,r20,r23,d6ch0b1,d3ch1b1,d2ch1b0z,cg150,cg162]
            have cg177 : 0 ≤ (1 + ((-1:ℤ) * V) + (2 * a) + bb + ((-1:ℤ) * e2) + (2 * fw) + ((-3:ℤ) * g) + g1 + (3 * k) + ((-4:ℤ) * kr) + ((-3:ℤ) * m) + (2 * sc) + (4 * th) + ((-10:ℤ) * u0) + (2 * u3) + ((-2:ℤ) * u5) + ((-1:ℤ) * u6) + ((-1:ℤ) * u7) + zd) := by clear * - cg177raw; omega
            linarith only [cg177,cg174,cg171,r1,r0,r5,r3,r6,r14,r12,r23,d7ch0b0,d5bz,cg155,r26,cg150,r19,cg164,d6ch0b1,r8,r18,d2ch1b0z,d3ch1b1]
          ·
            have cg181raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u2) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
            have cg181 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u2) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg181raw; omega
            have cg182raw : 0 ≤ 4 * (a + (3 * sc) + ((-1:ℤ) * u6) + zz) + (3) := by linarith only [r3,r4,r14,d6ch0b1]
            have cg182 : 0 ≤ (a + (3 * sc) + ((-1:ℤ) * u6) + zz) := by clear * - cg182raw; omega
            have cg184raw : 0 ≤ 12 * ((-1:ℤ) + k + ((-2:ℤ) * kr) + x) + (4) := by linarith only [r1,d5bz,r12,r18,r20,d3ch1b0z,d2ch1b0z]
            have cg184 : 0 ≤ ((-1:ℤ) + k + ((-2:ℤ) * kr) + x) := by clear * - cg184raw; omega
            have cg185raw : 0 ≤ 12 * ((-1:ℤ) + k + ((-1:ℤ) * kr)) + (8) := by linarith only [d5bz,r12,r18,r20,d3ch1b0z]
            have cg185 : 0 ≤ ((-1:ℤ) + k + ((-1:ℤ) * kr)) := by clear * - cg185raw; omega
            have cg189raw : 0 ≤ 60 * ((-1:ℤ) + ((-2:ℤ) * R) + ((-1:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (3 * g1) + k + ((-2:ℤ) * kr) + ((-3:ℤ) * m) + o + (2 * th) + (4 * u2) + u3 + ((-1:ℤ) * u6) + ((-1:ℤ) * wp) + ((-5:ℤ) * x) + ((-1:ℤ) * zz)) + (36) := by linarith only [r1,r7,r8,r9,d5bz,r12,r14,r18,r19,r20,r23,r26,d6ch0b1,d3ch1b1,d2ch1b0z,cg181,cg184]
            have cg189 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * R) + ((-1:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (3 * g1) + k + ((-2:ℤ) * kr) + ((-3:ℤ) * m) + o + (2 * th) + (4 * u2) + u3 + ((-1:ℤ) * u6) + ((-1:ℤ) * wp) + ((-5:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg189raw; omega
            linarith only [r17,r13,r12,r19,r26,r23,r14,d6ch0b1,d3ch1b1,d7ch1b0,r9,cg189,cg185,cg182,r1,r8,r22,d5bz,negz,cg184,r7,r18,r3]
      ·
        have cg191raw : 0 ≤ 64 * (a + (2 * sc) + ((-1:ℤ) * u6) + zz) + (32) := by linarith only [r3,r4,r14,d6ch0b1]
        have cg191 : 0 ≤ (a + (2 * sc) + ((-1:ℤ) * u6) + zz) := by clear * - cg191raw; omega
        have cg193raw : 0 ≤ 64 * (2 + ((-3:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (5 * g1) + ((-1:ℤ) * kr) + ((-3:ℤ) * m) + o + sc + (2 * th) + (4 * u2) + u3 + ((-1:ℤ) * u6) + ((-1:ℤ) * wp) + ((-10:ℤ) * x) + ((-2:ℤ) * zz)) + (58) := by linarith only [r1,r3,r4,r5,r7,r8,r9,d5bz,r12,r14,r18,r19,r20,r23,r26,negz,d6ch0b1,d6ch0b0z,d3ch1b1]
        have cg193 : 0 ≤ (2 + ((-3:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (5 * g1) + ((-1:ℤ) * kr) + ((-3:ℤ) * m) + o + sc + (2 * th) + (4 * u2) + u3 + ((-1:ℤ) * u6) + ((-1:ℤ) * wp) + ((-10:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg193raw; omega
        have cg199raw : 0 ≤ 30 * (2 + ((-2:ℤ) * R) + a + ((-1:ℤ) * e2) + (2 * fw) + (3 * g1) + k + ((-2:ℤ) * kr) + ((-2:ℤ) * m) + o + th + u3 + ((-1:ℤ) * u6) + ((-1:ℤ) * wp) + ((-4:ℤ) * x) + ((-1:ℤ) * zz)) + (15) := by linarith only [r1,r3,r5,r7,r9,d5bz,r12,r14,r18,r19,cg193]
        have cg199 : 0 ≤ (2 + ((-2:ℤ) * R) + a + ((-1:ℤ) * e2) + (2 * fw) + (3 * g1) + k + ((-2:ℤ) * kr) + ((-2:ℤ) * m) + o + th + u3 + ((-1:ℤ) * u6) + ((-1:ℤ) * wp) + ((-4:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg199raw; omega
        have cg200raw : 0 ≤ 30 * ((-1:ℤ) + ((-5:ℤ) * R) + a + ((-4:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (10 * g1) + ((-2:ℤ) * kr) + ((-2:ℤ) * m) + o + th + (16 * u2) + u3 + ((-1:ℤ) * u6) + ((-1:ℤ) * wp) + ((-25:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (23) := by linarith only [r1,r3,r5,r7,r8,r9,d5bz,r12,r14,r18,r19,r20,r26,negz,d6ch0b1,d6ch0b0z,d3ch1b1,cg193]
        have cg200 : 0 ≤ ((-1:ℤ) + ((-5:ℤ) * R) + a + ((-4:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (10 * g1) + ((-2:ℤ) * kr) + ((-2:ℤ) * m) + o + th + (16 * u2) + u3 + ((-1:ℤ) * u6) + ((-1:ℤ) * wp) + ((-25:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg200raw; omega
        have cg201raw : 0 ≤ 18 * (3 + ((-3:ℤ) * R) + (2 * a) + ((-3:ℤ) * e2) + (3 * fw) + (5 * g1) + k + ((-3:ℤ) * kr) + ((-4:ℤ) * m) + (2 * o) + sc + (2 * th) + (2 * u3) + u5 + ((-3:ℤ) * u6) + ((-2:ℤ) * wp) + ((-6:ℤ) * x) + ((-1:ℤ) * zz)) + (13) := by linarith only [r1,r3,r5,r7,r8,r9,d5bz,r14,r18,r19,r20,r23,r26,d6ch0b1,d6ch0b0z,d3ch1b1,cg191,cg199,cg200]
        have cg201 : 0 ≤ (3 + ((-3:ℤ) * R) + (2 * a) + ((-3:ℤ) * e2) + (3 * fw) + (5 * g1) + k + ((-3:ℤ) * kr) + ((-4:ℤ) * m) + (2 * o) + sc + (2 * th) + (2 * u3) + u5 + ((-3:ℤ) * u6) + ((-2:ℤ) * wp) + ((-6:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg201raw; omega
        have cg206raw : 0 ≤ 6 * (1 + ((-3:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-3:ℤ) * e2) + (3 * fw) + (6 * g1) + k + ((-3:ℤ) * kr) + ((-3:ℤ) * m) + (2 * o) + (2 * th) + (4 * u2) + (2 * u3) + ((-2:ℤ) * u6) + ((-2:ℤ) * wp) + ((-9:ℤ) * x) + ((-2:ℤ) * zz)) + (4) := by linarith only [r1,r5,r7,r8,r9,r12,r18,r19,r20,r23,r26,d6ch0b1,d6ch0b0z,d3ch1b1,cg200,cg201]
        have cg206 : 0 ≤ (1 + ((-3:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-3:ℤ) * e2) + (3 * fw) + (6 * g1) + k + ((-3:ℤ) * kr) + ((-3:ℤ) * m) + (2 * o) + (2 * th) + (4 * u2) + (2 * u3) + ((-2:ℤ) * u6) + ((-2:ℤ) * wp) + ((-9:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg206raw; omega
        have cg213raw : 0 ≤ 22 * (((-1:ℤ) * R) + a + ((-2:ℤ) * e2) + fw + (2 * g1) + k + ((-2:ℤ) * kr) + ((-2:ℤ) * m) + o + th + u3 + ((-1:ℤ) * u6) + ((-1:ℤ) * wp) + ((-1:ℤ) * x) + ((-1:ℤ) * zz)) + (14) := by linarith only [r1,r3,r5,r8,d5bz,r12,r18,r19,r26,d6ch0b1,d6ch0b0z,d3ch1b1,cg201,cg206]
        have cg213 : 0 ≤ (((-1:ℤ) * R) + a + ((-2:ℤ) * e2) + fw + (2 * g1) + k + ((-2:ℤ) * kr) + ((-2:ℤ) * m) + o + th + u3 + ((-1:ℤ) * u6) + ((-1:ℤ) * wp) + ((-1:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg213raw; omega
        linarith only [r26,r22,d4ch1b0,d6ch0b1,r11,d3ch1b1,r3,r19,r13,r8,r18,cg213,r14]
    ·
      have d6ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d6ch1b0; omega
      rcases r28 with r28h0b0 | r28h1b0
      ·
        rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
        ·
          rcases d4c with d4ch0b0 | d4ch1b0
          ·
            linarith only [r18,r1,d6ch1b1,d2ch0b0,d6ch1b0z,r19,d4ch0b0,r26,r14,r11,r25,d5bz,negz,r7,r9,d3ch1b1,r6,d3ch1b0z,d2ch0b1,r28h0b0,r8,r23]
          ·
            linarith only [d6ch1b1,r16,r19,r13,r28h0b0,negz,r8,r7,d4ch1b0,r25,r11,r23,r26,r12,r22,d3ch1b0z,d2ch0b1,d5bz,r9,d3ch1b1,r14]
        ·
          have d2ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d2ch1b0; omega
          linarith only [d5bz,r18,r19,r9,r5,d2ch1b0z,d3ch1b1,negz,r4,r7,r8,d6ch1b0z,r1,r23,d3ch1b0z,r14,r12,d6ch1b1,r28h0b0,r3,r26]
      ·
        rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
        ·
          rcases d4c with d4ch0b0 | d4ch1b0
          ·
            linarith only [r12,d2ch0b1,r11,r9,r23,d4ch0b0,r7,r6,r14,r25,d6ch1b0z,d3ch1b1,d5bz,d6ch1b1,negz,d3ch1b0z,r8,r20,r26,r19]
          ·
            linarith only [r23,d6ch1b1,r20,d4ch1b0,r26,negz,r25,d5bz,r14,r8,r22,d3ch1b0z,r12,r3,r16,d2ch0b1,r13,r28h1b0,r11]
        ·
          have d2ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d2ch1b0; omega
          linarith only [r14,d2ch1b0z,r28h1b0,d6ch1b1,r1,r3,r20,d3ch1b0z,r5,r23,r4,r12,d6ch1b0z,negz,d5bz,r18]
theorem adaptiveEasyHigh6412 (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc bb : ℤ)
    (hs41 : ((g1 % 16) = 0))
    (hs35 : (V = (kr - (2 * x))))
    (hs31 : ((min po sr) ≤ kr))
    (hs46 : (a = 0))
    (hs47 : (((a + zz) + (4 * sc)) ≥ 0))
    (hblockzero : ((((((4 * (max 0 (-V))) + 0) + V) + sc) + zz) ≤ (bb + 3)))
    (hs17 : (th = (o + (2 * g))))
    (hs33 : (loss = (-(o + (2 * fw)))))
    (hs16 : (o = ((2 * e2) + zz)))
    (hs19 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (hs3 : (g ≥ 0))
    (hs23 : ((min (g + zd) (g1 + yd)) ≤ wp))
    (hs18 : (k ≥ ((2 * ((m + 1) / 2)) - 0)))
    (hs2 : (o ≥ 0))
    (hs44 : (zz = (if (g1 > 0) then 1 else 0)))
    (hs29 : (po = (a + (2 * R))))
    (hs4 : (g1 ≥ 0))
    (hblockq : ((min (((((((4 * (max 0 (-V))) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) (((((((((4 * (max 0 (-V))) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V)) ≤ (bb + 3)))
    (hs28 : (k = (2 * kr)))
    (hs27 : (fw = ((wp + R) - g1)))
    (hs10 : (m ≤ (2 * th)))
    (hs15 : ((a + h) = ((2 * o) + yy)))
    (hs5 : (yd ≥ 0))
    (hs6 : (zd ≥ 0))
    (hs26 : (fw = ((sr - o) - g)))
    (hnonneg : (bb ≥ 0))
    (hs34 : (x = (e2 + wp)))
    (hs38 : ((-(max (a + 0) (max (((4 * m) + 0) - 1) ((((2 * m) + a) + 0) - h)))) ≤ (zz + (4 * (R - g1)))))
    (hs20 : ((((m + 1) / 2) > (th - m)) → ((((th - m) - 0) - a) = (2 * R))))
    (hs11 : (yy ≥ 0)) : (((22 * g1) + (40 * (max 0 (-V)))) ≤ (((((((((64 * x) + (6 * zz)) + (5 * zd)) + (4 * k)) + (12 * R)) + (10 * bb)) - 0) + 0) + 0)) := by
  let u0 : ℤ := (g1 / 16)
  let u1 : ℤ := (min po sr)
  let u2 : ℤ := (max 0 (-V))
  let u3 : ℤ := (max 0 ((2 * m) - th))
  let u4 : ℤ := (min (g + zd) (g1 + yd))
  let u5 : ℤ := ((m + 1) / 2)
  let u6 : ℤ := (if (g1 > 0) then 1 else 0)
  let u7 : ℤ := (min (((((((4 * u2) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) (((((((((4 * u2) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V))
  let u8 : ℤ := (max (((4 * m) + 0) - 1) ((((2 * m) + a) + 0) - h))
  let u9 : ℤ := (max (a + 0) u8)
  have d0a : ((g1 - (16 * u0)) ≥ 0) := by
    clear * - u0
    unfold u0
    first | omega | (split <;> omega)
  have r0 : ((g1 - (16 * u0)) = 0) := by
    clear * - hs41 u0
    first | exact hs41 | (change ((g1 - (16 * u0)) = 0) at hs41; omega) | (dsimp only [u0]; omega)
  have r1 : (V = (kr - (2 * x))) := hs35
  have d1a : (u1 ≤ po) := by
    clear * - u1
    unfold u1
    first | omega | (split <;> omega)
  have d1b : (u1 ≤ sr) := by
    clear * - u1
    unfold u1
    first | omega | (split <;> omega)
  have r2 : (u1 ≤ kr) := hs31
  have r3 : (a = 0) := hs46
  have r4 : (((a + zz) + (4 * sc)) ≥ 0) := hs47
  have r5 : ((((((4 * u2) + 0) + V) + sc) + zz) ≤ (bb + 3)) := hblockzero
  have r6 : (th = (o + (2 * g))) := hs17
  have r7 : (loss = (-(o + (2 * fw)))) := hs33
  have r8 : (o = ((2 * e2) + zz)) := hs16
  have r9 : (loss ≤ (u3 + 0)) := hs19
  have r10 : (g ≥ 0) := hs3
  have d4a : (u4 ≤ (g + zd)) := by
    clear * - u4
    unfold u4
    first | omega | (split <;> omega)
  have d4b : (u4 ≤ (g1 + yd)) := by
    clear * - u4
    unfold u4
    first | omega | (split <;> omega)
  have r11 : (u4 ≤ wp) := hs23
  have d5b : (2 > ((m + 1) - (2 * u5))) := by
    clear * - u5
    unfold u5
    first | omega | (split <;> omega)
  have r12 : (k ≥ ((2 * u5) - 0)) := hs18
  have r13 : (o ≥ 0) := hs2
  have r14 : (zz = u6) := hs44
  have r15 : (po = (a + (2 * R))) := hs29
  have r16 : (g1 ≥ 0) := hs4
  have d7a : (u7 ≤ (((((((4 * u2) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V)) := by
    clear * - u7
    unfold u7
    first | omega | (split <;> omega)
  have d7b : (u7 ≤ (((((((((4 * u2) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V)) := by
    clear * - u7
    unfold u7
    first | omega | (split <;> omega)
  have r17 : (u7 ≤ (bb + 3)) := hblockq
  have r18 : (k = (2 * kr)) := hs28
  have r19 : (fw = ((wp + R) - g1)) := hs27
  have r20 : (m ≤ (2 * th)) := hs10
  have r21 : ((a + h) = ((2 * o) + yy)) := hs15
  have r22 : (yd ≥ 0) := hs5
  have r23 : (zd ≥ 0) := hs6
  have r24 : (fw = ((sr - o) - g)) := hs26
  have r25 : (bb ≥ 0) := hnonneg
  have r26 : (x = (e2 + wp)) := hs34
  have d8a : (u8 ≥ (((4 * m) + 0) - 1)) := by
    clear * - u8
    unfold u8
    first | omega | (split <;> omega)
  have d9a : (u9 ≥ (a + 0)) := by
    clear * - u9
    unfold u9
    first | omega | (split <;> omega)
  have d9b : (u9 ≥ u8) := by
    clear * - u9
    unfold u9
    first | omega | (split <;> omega)
  have r27 : ((-u9) ≤ (zz + (4 * (R - g1)))) := hs38
  have r29 : (yy ≥ 0) := hs11
  have d1c : ((u1 = po)) ∨ ((u1 = sr)) := by
    clear * - u1
    unfold u1
    first | omega | (split <;> omega)
  have d2c : (((-V) ≤ 0) ∧ (0 = u2)) ∨ ((¬ ((-V) ≤ 0)) ∧ (u2 = (-V))) := by
    clear * - u2
    unfold u2
    first | omega | (split <;> omega)
  have d3c : ((((2 * m) - th) ≤ 0) ∧ (0 = u3)) ∨ ((¬ (((2 * m) - th) ≤ 0)) ∧ (u3 = ((2 * m) - th))) := by
    clear * - u3
    unfold u3
    first | omega | (split <;> omega)
  have d4c : ((u4 = (g + zd))) ∨ ((u4 = (g1 + yd))) := by
    clear * - u4
    unfold u4
    first | omega | (split <;> omega)
  have d6c : ((g1 > 0) ∧ (1 = u6)) ∨ ((¬ (g1 > 0)) ∧ (0 = u6)) := by
    clear * - u6
    unfold u6
    first | omega | (split <;> omega)
  have d7c : ((u7 = (((((((4 * u2) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V))) ∨ ((u7 = (((((((((4 * u2) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V))) := by
    clear * - u7
    unfold u7
    first | omega | (split <;> omega)
  have d8c : ((u8 = (((4 * m) + 0) - 1))) ∨ ((u8 = ((((2 * m) + a) + 0) - h))) := by
    clear * - u8
    unfold u8
    first | omega | (split <;> omega)
  have d9c : ((u9 = (a + 0))) ∨ ((u9 = u8)) := by
    clear * - u9
    unfold u9
    first | omega | (split <;> omega)
  have r28 : ((u5 ≤ (th - m))) ∨ (((((th - m) - 0) - a) = (2 * R))) := by
    clear * - hs20 u5
    first | exact hs20 | (change ((u5 > (th - m)) → ((((th - m) - 0) - a) = (2 * R))) at hs20; omega) | (dsimp only [u5]; omega)
  exact algebraicCut a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc bb u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 d0a r0 r1 d1a d1b r2 r3 r4 r5 r6 r7 r8 r9 r10 d4a d4b r11 d5b r12 r13 r14 r15 r16 d7a d7b r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 d8a d9a d9b r27 r29 d1c d2c d3c d4c d6c d7c d8c d9c r28
#print axioms adaptiveEasyHigh6412
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
