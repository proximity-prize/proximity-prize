import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
private theorem algebraicCut (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc bb u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 : ℤ)
    (d1a : (u1 ≤ (((((((4 * u0) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V)))
    (d1b : (u1 ≤ (((((((((4 * u0) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V)))
    (r0 : (u1 ≤ (bb + 3)))
    (r1 : (th = (o + (2 * g))))
    (r2 : (V = (kr - (2 * x))))
    (d2a : (((m + 1) - (2 * u2)) ≥ 0))
    (d2b : (2 > ((m + 1) - (2 * u2))))
    (d4a : (((u3 + 1) - (2 * u4)) ≥ 0))
    (r3 : ((((g - 0) - R) - u4) ≤ P))
    (r4 : ((a + h) = ((2 * o) + yy)))
    (r5 : (P = (e2 + (2 * wp))))
    (r6 : (zz = u5))
    (r7 : (po = (a + (2 * R))))
    (r8 : (yd ≥ 0))
    (r9 : (u6 ≤ kr))
    (r10 : (yy ≤ 1))
    (r11 : (fw = ((sr - o) - g)))
    (r12 : (x = (e2 + wp)))
    (d7a : (u7 ≥ (((4 * m) + 0) - 1)))
    (d7b : (u7 ≥ ((((2 * m) + a) + 0) - h)))
    (d8a : (u8 ≥ (a + 0)))
    (d8b : (u8 ≥ u7))
    (r13 : ((-u8) ≤ (zz + (4 * (R - g1)))))
    (r14 : (sc = ((k + R) - g1)))
    (r15 : (k ≥ ((2 * u2) - 0)))
    (r16 : (a ≥ 1))
    (r17 : (g ≥ 0))
    (r18 : (k = (2 * kr)))
    (r19 : (o = ((2 * e2) + zz)))
    (r20 : (m ≥ 0))
    (r22 : ((((((4 * u0) + 0) + V) + sc) + zz) ≤ (bb + 3)))
    (r23 : (zd ≥ 0))
    (r24 : (loss ≤ (u9 + 0)))
    (r25 : (h ≥ 0))
    (d10a : (u10 ≤ (g + zd)))
    (d10b : (u10 ≤ (g1 + yd)))
    (r26 : (u10 ≤ wp))
    (r27 : (bb ≥ 0))
    (r28 : (loss = (-(o + (2 * fw)))))
    (d0c : (((-V) ≤ 0) ∧ (0 = u0)) ∨ ((¬ ((-V) ≤ 0)) ∧ (u0 = (-V))))
    (d1c : ((u1 = (((((((4 * u0) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V))) ∨ ((u1 = (((((((((4 * u0) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V))))
    (d3c : (((((th - u2) - h) - 0) ≤ 0) ∧ (0 = u3)) ∨ ((¬ ((((th - u2) - h) - 0) ≤ 0)) ∧ (u3 = (((th - u2) - h) - 0))))
    (d5c : ((g1 > 0) ∧ (1 = u5)) ∨ ((¬ (g1 > 0)) ∧ (0 = u5)))
    (d6c : ((u6 = po)) ∨ ((u6 = sr)))
    (d7c : ((u7 = (((4 * m) + 0) - 1))) ∨ ((u7 = ((((2 * m) + a) + 0) - h))))
    (d8c : ((u8 = (a + 0))) ∨ ((u8 = u7)))
    (r21 : ((u2 ≤ (th - m))) ∨ (((((th - m) - 0) - a) = (2 * R))))
    (d9c : ((((2 * m) - th) ≤ 0) ∧ (0 = u9)) ∨ ((¬ (((2 * m) - th) ≤ 0)) ∧ (u9 = ((2 * m) - th))))
    (d10c : ((u10 = (g + zd))) ∨ ((u10 = (g1 + yd)))) : (((22 * g1) + (40 * u0)) ≤ (((((((((64 * x) + (6 * zz)) + (5 * zd)) + (4 * k)) + (12 * R)) + (10 * bb)) - 0) + 0) + 0)) := by
  by_contra neg
  have d2bz : (((-1:ℤ) * m) + (2 * u2)) ≥ 0 := by clear * - d2b; omega
  have negz : ((-1:ℤ) + (22 * g1) + (40 * u0) + ((-64:ℤ) * x) + ((-6:ℤ) * zz) + ((-5:ℤ) * zd) + ((-4:ℤ) * k) + ((-12:ℤ) * R) + ((-10:ℤ) * bb)) ≥ 0 := by clear * - neg; omega
  rcases d0c with ⟨d0ch0b0,d0ch0b1⟩ | ⟨d0ch1b0,d0ch1b1⟩
  ·
    rcases d3c with ⟨d3ch0b0,d3ch0b1⟩ | ⟨d3ch1b0,d3ch1b1⟩
    ·
      rcases d5c with ⟨d5ch0b0,d5ch0b1⟩ | ⟨d5ch1b0,d5ch1b1⟩
      ·
        have d5ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d5ch0b0; omega
        rcases d1c with d1ch0b0 | d1ch1b0
        ·
          rcases d6c with d6ch0b0 | d6ch1b0
          ·
            rcases d8c with d8ch0b0 | d8ch1b0
            ·
              linarith only [d8ch0b0,d6ch0b0,d1ch0b0,d5ch0b1,d5ch0b0z,d3ch0b1,negz,r25,r23,r19,r18,r17,r16,r14,r13,r12,r10,r9,r7,r6,r5,r4,r3,d4a,r2,r0]
            ·
              rcases d7c with d7ch0b0 | d7ch1b0
              ·
                rcases r21 with r21h0b0 | r21h1b0
                ·
                  have cg1raw : 0 ≤ 2 * ((-1:ℤ) * u4) + (1) := by linarith only [d4a,d3ch0b1]
                  have cg1 : 0 ≤ ((-1:ℤ) * u4) := by clear * - cg1raw; omega
                  have cg2raw : 0 ≤ 2 * (((-4:ℤ) * R) + ((-5:ℤ) * bb) + (9 * g1) + ((-2:ℤ) * k) + ((-2:ℤ) * m) + (20 * u0) + ((-1:ℤ) * u5) + u8 + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-2:ℤ) * zz)) + (1) := by linarith only [r6,r13,r23,negz,d8ch1b0,d5ch0b1,d7ch0b0]
                  have cg2 : 0 ≤ (((-4:ℤ) * R) + ((-5:ℤ) * bb) + (9 * g1) + ((-2:ℤ) * k) + ((-2:ℤ) * m) + (20 * u0) + ((-1:ℤ) * u5) + u8 + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-2:ℤ) * zz)) := by clear * - cg2raw; omega
                  have cg5raw : 0 ≤ 2 * ((-1:ℤ) + ((-1:ℤ) * R) + V + x) + (1) := by linarith only [r2,r7,r9,r16,d0ch0b0,d6ch0b0]
                  have cg5 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + V + x) := by clear * - cg5raw; omega
                  linarith only [cg2,cg1,cg5,d0ch0b1,r14,d8ch1b0,r18,r19,r9,r12,r13,r27,r0,r1,r7,r2,r16,d2bz,r23,r3,r5,r6,d5ch0b1,d1ch0b0,d6ch0b0,r21h0b0,d7ch0b0]
                ·
                  rcases d10c with d10ch0b0 | d10ch1b0
                  ·
                    have cg15raw : 0 ≤ 80 * (((-4:ℤ) * R) + ((-5:ℤ) * bb) + (9 * g1) + ((-2:ℤ) * k) + ((-2:ℤ) * m) + (20 * u0) + ((-1:ℤ) * u5) + u8 + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-2:ℤ) * zz)) + (40) := by linarith only [r6,r13,r23,negz,d8ch1b0,d5ch0b1,d7ch0b0]
                    have cg15 : 0 ≤ (((-4:ℤ) * R) + ((-5:ℤ) * bb) + (9 * g1) + ((-2:ℤ) * k) + ((-2:ℤ) * m) + (20 * u0) + ((-1:ℤ) * u5) + u8 + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-2:ℤ) * zz)) := by clear * - cg15raw; omega
                    have cg16raw : 0 ≤ 80 * ((-1:ℤ) + ((-1:ℤ) * R) + ((-3:ℤ) * bb) + ((-2:ℤ) * e2) + ((-2:ℤ) * g) + (5 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * m) + th + (14 * u0) + ((-1:ℤ) * u5) + u8 + ((-23:ℤ) * x) + ((-2:ℤ) * zd) + ((-2:ℤ) * zz)) + (71) := by linarith only [r1,r21h1b0,d2bz,r6,r12,r13,r15,r16,r19,r23,r26,r27,negz,d8ch1b0,d0ch0b1,d5ch0b0z,d5ch0b1,d7ch0b0,d10ch0b0]
                    have cg16 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + ((-3:ℤ) * bb) + ((-2:ℤ) * e2) + ((-2:ℤ) * g) + (5 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * m) + th + (14 * u0) + ((-1:ℤ) * u5) + u8 + ((-23:ℤ) * x) + ((-2:ℤ) * zd) + ((-2:ℤ) * zz)) := by clear * - cg16raw; omega
                    have cg18raw : 0 ≤ 92 * (((-1:ℤ) * R) + ((-3:ℤ) * bb) + ((-2:ℤ) * e2) + ((-2:ℤ) * g) + (4 * g1) + ((-1:ℤ) * k) + ((-5:ℤ) * m) + th + (13 * u0) + ((-2:ℤ) * u5) + (2 * u8) + ((-21:ℤ) * x) + ((-2:ℤ) * zd) + ((-1:ℤ) * zz)) + (80) := by linarith only [r1,r21h1b0,d2bz,r6,r12,r13,r15,r16,r19,r23,r26,r27,d8ch1b0,d0ch0b1,d5ch0b1,d7ch0b0,d10ch0b0,cg15,cg16]
                    have cg18 : 0 ≤ (((-1:ℤ) * R) + ((-3:ℤ) * bb) + ((-2:ℤ) * e2) + ((-2:ℤ) * g) + (4 * g1) + ((-1:ℤ) * k) + ((-5:ℤ) * m) + th + (13 * u0) + ((-2:ℤ) * u5) + (2 * u8) + ((-21:ℤ) * x) + ((-2:ℤ) * zd) + ((-1:ℤ) * zz)) := by clear * - cg18raw; omega
                    have cg21raw : 0 ≤ 2 * ((-1:ℤ) * u4) + (1) := by linarith only [d4a,d3ch0b1]
                    have cg21 : 0 ≤ ((-1:ℤ) * u4) := by clear * - cg21raw; omega
                    linarith only [r3,d2bz,cg21,r5,r6,r12,r15,r13,r23,r19,r16,r26,r27,cg18,d8ch1b0,r1,d5ch0b1,d10ch0b0,d7ch0b0,d0ch0b1,r21h1b0]
                  ·
                    linarith only [r4,d10ch1b0,r3,r16,r17,negz,r19,r23,r18,d0ch0b1,r6,r8,d4a,r25,d0ch0b0,r27,d3ch0b1,r26,r12,r5,d5ch0b1,d5ch0b0z,r2,r10]
              ·
                have cg30raw : 0 ≤ 24 * (1 + ((-5:ℤ) * R) + V + ((-1:ℤ) * a) + ((-3:ℤ) * bb) + (7 * g1) + h + ((-2:ℤ) * k) + ((-2:ℤ) * m) + ((-1:ℤ) * sc) + (12 * u0) + ((-1:ℤ) * u5) + u8 + ((-19:ℤ) * x) + ((-2:ℤ) * zd) + ((-2:ℤ) * zz)) + (21) := by linarith only [r0,r2,r6,r7,r9,d7a,d7b,d8b,r13,r14,r16,r23,r25,negz,d5ch0b0z,d5ch0b1,d1ch0b0,d6ch0b0]
                have cg30 : 0 ≤ (1 + ((-5:ℤ) * R) + V + ((-1:ℤ) * a) + ((-3:ℤ) * bb) + (7 * g1) + h + ((-2:ℤ) * k) + ((-2:ℤ) * m) + ((-1:ℤ) * sc) + (12 * u0) + ((-1:ℤ) * u5) + u8 + ((-19:ℤ) * x) + ((-2:ℤ) * zd) + ((-2:ℤ) * zz)) := by clear * - cg30raw; omega
                have cg33raw : 0 ≤ 2 * ((-1:ℤ) * u4) + (1) := by linarith only [d4a,d3ch0b1]
                have cg33 : 0 ≤ ((-1:ℤ) * u4) := by clear * - cg33raw; omega
                have cg35raw : 0 ≤ 4 * ((2 * R) + ((-1:ℤ) * e2) + ((-2:ℤ) * g1) + h + ((-1:ℤ) * m) + u8 + ((-1:ℤ) * yy)) + (2) := by linarith only [r4,r10,d7b,d8b,r13,r16,r19,r25]
                have cg35 : 0 ≤ ((2 * R) + ((-1:ℤ) * e2) + ((-2:ℤ) * g1) + h + ((-1:ℤ) * m) + u8 + ((-1:ℤ) * yy)) := by clear * - cg35raw; omega
                linarith only [cg35,d7a,d5ch0b0z,r17,r5,r13,r25,r14,r12,r19,r23,d7ch1b0,r9,cg33,d1ch0b0,d6ch0b0,cg30,d8ch1b0,r6,r18,r7,d5ch0b1,r3,r4,r2,r0]
          ·
            rcases d8c with d8ch0b0 | d8ch1b0
            ·
              rcases d9c with ⟨d9ch0b0,d9ch0b1⟩ | ⟨d9ch1b0,d9ch1b1⟩
              ·
                rcases d10c with d10ch0b0 | d10ch1b0
                ·
                  have cg40raw : 0 ≤ 2 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * u5)) + (1) := by linarith only [r1,r6,d9ch0b0,r19,d5ch0b1]
                  have cg40 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * u5)) := by clear * - cg40raw; omega
                  have cg41raw : 0 ≤ 2 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * u5)) + (1) := by linarith only [r6,r19,r24,r28,d5ch0b1,d9ch0b1]
                  have cg41 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * u5)) := by clear * - cg41raw; omega
                  linarith only [r1,r6,r2,r9,r12,d1ch0b0,r0,r11,r18,d8ch0b0,r14,d10ch0b0,d5ch0b0z,r19,r20,negz,r16,d5ch0b1,r26,cg40,r23,d6ch1b0,r13,cg41]
                ·
                  linarith only [r18,d1b,r16,d10ch1b0,r6,r0,r26,d8ch0b0,r13,d0ch0b0,r12,d1ch0b0,negz,r2,r23,d5ch0b1,r14,d5ch0b0z]
              ·
                have d9ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d9ch1b0; omega
                linarith only [d7a,d7b,r4,d9ch1b0z,r17,r10,r16,d8ch0b0,r1,d8b]
            ·
              rcases d7c with d7ch0b0 | d7ch1b0
              ·
                rcases r21 with r21h0b0 | r21h1b0
                ·
                  rcases d10c with d10ch0b0 | d10ch1b0
                  ·
                    have cg42raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
                    have cg42 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg42raw; omega
                    have cg49raw : 0 ≤ 60 * (((-1:ℤ) * R) + ((-2:ℤ) * bb) + ((-2:ℤ) * e2) + ((-2:ℤ) * g) + (3 * g1) + ((-1:ℤ) * kr) + ((-3:ℤ) * m) + th + (8 * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * u5) + u8 + ((-12:ℤ) * x) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) + (48) := by linarith only [r1,r6,r12,r13,r15,r18,r19,r23,r26,d10ch0b0,d8ch1b0,d7ch0b0,d5ch0b1,r21h0b0,cg42]
                    have cg49 : 0 ≤ (((-1:ℤ) * R) + ((-2:ℤ) * bb) + ((-2:ℤ) * e2) + ((-2:ℤ) * g) + (3 * g1) + ((-1:ℤ) * kr) + ((-3:ℤ) * m) + th + (8 * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * u5) + u8 + ((-12:ℤ) * x) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) := by clear * - cg49raw; omega
                    have cg54raw : 0 ≤ 40 * (1 + ((-1:ℤ) * R) + V + ((-3:ℤ) * e2) + ((-3:ℤ) * g) + g1 + ((-1:ℤ) * kr) + ((-5:ℤ) * m) + (2 * th) + ((-2:ℤ) * u2) + ((-1:ℤ) * u5) + u8 + (2 * x) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) + (38) := by linarith only [r0,r1,r2,d2bz,r6,r12,r14,r15,r16,r18,r19,r23,r26,d10ch0b0,d8ch1b0,d7ch0b0,d0ch0b0,d5ch0b0z,d5ch0b1,d1ch0b0,r21h0b0,cg49]
                    have cg54 : 0 ≤ (1 + ((-1:ℤ) * R) + V + ((-3:ℤ) * e2) + ((-3:ℤ) * g) + g1 + ((-1:ℤ) * kr) + ((-5:ℤ) * m) + (2 * th) + ((-2:ℤ) * u2) + ((-1:ℤ) * u5) + u8 + (2 * x) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) := by clear * - cg54raw; omega
                    linarith only [r15,d8a,d8ch1b0,d7ch0b0,r6,r16,d10ch0b0,r13,r23,r1,r19,d5ch0b0z,r0,d1ch0b0,r18,r14,cg49,r2,d2bz,r12,d5ch0b1,cg54,r26]
                  ·
                    linarith only [negz,r12,d0ch0b1,d4a,r6,r17,r5,r10,r2,d0ch0b0,r16,r19,r8,r26,d5ch0b0z,r27,r25,r18,d10a,d10ch1b0,d3ch0b1,r4,r3,d5ch0b1]
                ·
                  rcases d10c with d10ch0b0 | d10ch1b0
                  ·
                    have cg59raw : 0 ≤ 104 * (V + ((-1:ℤ) * bb) + ((-2:ℤ) * e2) + ((-2:ℤ) * g) + g1 + ((-2:ℤ) * kr) + ((-2:ℤ) * m) + th + (5 * u0) + ((-1:ℤ) * u5) + u8 + ((-7:ℤ) * x) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) + (93) := by linarith only [r1,r2,r6,r12,r13,r16,r18,r19,r23,r26,r27,negz,r21h1b0,d8ch1b0,d7ch0b0,d0ch0b0,d0ch0b1,d5ch0b0z,d5ch0b1,d10ch0b0]
                    have cg59 : 0 ≤ (V + ((-1:ℤ) * bb) + ((-2:ℤ) * e2) + ((-2:ℤ) * g) + g1 + ((-2:ℤ) * kr) + ((-2:ℤ) * m) + th + (5 * u0) + ((-1:ℤ) * u5) + u8 + ((-7:ℤ) * x) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) := by clear * - cg59raw; omega
                    have cg62raw : 0 ≤ 2 * ((-1:ℤ) * u4) + (1) := by linarith only [d4a,d3ch0b1]
                    have cg62 : 0 ≤ ((-1:ℤ) * u4) := by clear * - cg62raw; omega
                    linarith only [d7ch0b0,r13,r5,r6,d5ch0b1,r27,r2,cg59,r23,d0ch0b0,d10ch0b0,r1,r16,r3,r21h1b0,d0ch0b1,r26,cg62,d8ch1b0,r12,r19]
                  ·
                    linarith only [d0ch0b1,d3ch0b1,r4,r8,r26,r10,negz,r6,r17,r3,d5ch0b0z,d4a,r25,r5,d10ch1b0,d0ch0b0,r19,r12,r18,r27,r16,d10a,r2,d5ch0b1]
              ·
                rcases d10c with d10ch0b0 | d10ch1b0
                ·
                  have cg64raw : 0 ≤ 8 * ((2 * R) + ((-2:ℤ) * g1) + h + ((-2:ℤ) * m) + u2 + ((-1:ℤ) * u5) + u8 + zz) + (4) := by linarith only [d2bz,r6,d7a,d7b,d8b,r13,r16,r25,d5ch0b1]
                  have cg64 : 0 ≤ ((2 * R) + ((-2:ℤ) * g1) + h + ((-2:ℤ) * m) + u2 + ((-1:ℤ) * u5) + u8 + zz) := by clear * - cg64raw; omega
                  have cg71raw : 0 ≤ 24 * (1 + ((-4:ℤ) * R) + a + ((-3:ℤ) * bb) + (9 * g1) + h + ((-1:ℤ) * k) + ((-2:ℤ) * kr) + ((-3:ℤ) * m) + sc + (16 * u0) + ((-1:ℤ) * u1) + ((-2:ℤ) * u5) + u8 + ((-25:ℤ) * x) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) + (21) := by linarith only [d1a,r0,r2,r6,d7a,d8b,r13,r14,r15,r16,r18,r23,r25,negz,d5ch0b0z,d5ch0b1,cg64]
                  have cg71 : 0 ≤ (1 + ((-4:ℤ) * R) + a + ((-3:ℤ) * bb) + (9 * g1) + h + ((-1:ℤ) * k) + ((-2:ℤ) * kr) + ((-3:ℤ) * m) + sc + (16 * u0) + ((-1:ℤ) * u1) + ((-2:ℤ) * u5) + u8 + ((-25:ℤ) * x) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) := by clear * - cg71raw; omega
                  have cg79raw : 0 ≤ 4 * ((2 * R) + ((-1:ℤ) * e2) + ((-2:ℤ) * g1) + h + k + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + ((-1:ℤ) * u2) + u8 + ((-1:ℤ) * yy)) + (2) := by linarith only [r4,r10,d7b,d8b,r13,r15,r16,r18,r19,r25]
                  have cg79 : 0 ≤ ((2 * R) + ((-1:ℤ) * e2) + ((-2:ℤ) * g1) + h + k + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + ((-1:ℤ) * u2) + u8 + ((-1:ℤ) * yy)) := by clear * - cg79raw; omega
                  have cg80raw : 0 ≤ 4 * ((-1:ℤ) + (2 * R) + a + ((-1:ℤ) * e2) + ((-2:ℤ) * g1) + (2 * h) + k + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * u2) + u8 + ((-1:ℤ) * yy)) + (2) := by linarith only [r4,r10,d7b,d8b,r13,r15,r16,r18,r19,r25]
                  have cg80 : 0 ≤ ((-1:ℤ) + (2 * R) + a + ((-1:ℤ) * e2) + ((-2:ℤ) * g1) + (2 * h) + k + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * u2) + u8 + ((-1:ℤ) * yy)) := by clear * - cg80raw; omega
                  have cg85raw : 0 ≤ 2 * ((-1:ℤ) * u4) + (1) := by linarith only [d4a,d3ch0b1]
                  have cg85 : 0 ≤ ((-1:ℤ) * u4) := by clear * - cg85raw; omega
                  have cg87raw : 0 ≤ 8 * ((-1:ℤ) + h + k + ((-1:ℤ) * kr) + ((-3:ℤ) * m) + u7) + (4) := by linarith only [d2bz,d7a,d7b,r15,r16,r18,r25]
                  have cg87 : 0 ≤ ((-1:ℤ) + h + k + ((-1:ℤ) * kr) + ((-3:ℤ) * m) + u7) := by clear * - cg87raw; omega
                  have cg90raw : 0 ≤ 166 * ((-1:ℤ) + a + ((-2:ℤ) * e2) + g + (2 * g1) + (3 * h) + k + ((-2:ℤ) * kr) + ((-4:ℤ) * m) + ((-1:ℤ) * o) + (2 * sc) + (4 * u0) + ((-1:ℤ) * u1) + ((-1:ℤ) * u10) + ((-2:ℤ) * u2) + ((-1:ℤ) * u5) + u7 + u8 + ((-5:ℤ) * x) + ((-1:ℤ) * yy) + (2 * zd)) + (126) := by linarith only [d1a,r0,r1,r2,r4,r6,r12,d7b,d8b,r13,r14,r15,r16,r17,r18,r19,r23,d10a,r26,d3ch0b0,d5ch0b0z,d5ch0b1,cg71,cg80,cg87]
                  have cg90 : 0 ≤ ((-1:ℤ) + a + ((-2:ℤ) * e2) + g + (2 * g1) + (3 * h) + k + ((-2:ℤ) * kr) + ((-4:ℤ) * m) + ((-1:ℤ) * o) + (2 * sc) + (4 * u0) + ((-1:ℤ) * u1) + ((-1:ℤ) * u10) + ((-2:ℤ) * u2) + ((-1:ℤ) * u5) + u7 + u8 + ((-5:ℤ) * x) + ((-1:ℤ) * yy) + (2 * zd)) := by clear * - cg90raw; omega
                  have cg104raw : 0 ≤ 4 * ((-1:ℤ) + R + ((-1:ℤ) * g1) + ((-1:ℤ) * u5) + u8 + zz) + (2) := by linarith only [r6,d8a,r13,r16,d5ch0b1]
                  have cg104 : 0 ≤ ((-1:ℤ) + R + ((-1:ℤ) * g1) + ((-1:ℤ) * u5) + u8 + zz) := by clear * - cg104raw; omega
                  have cg105raw : 0 ≤ 4 * ((3 * R) + ((-3:ℤ) * g1) + ((-1:ℤ) * u5) + u8 + zz) + (2) := by linarith only [r6,d8a,r13,r16,d5ch0b1]
                  have cg105 : 0 ≤ ((3 * R) + ((-3:ℤ) * g1) + ((-1:ℤ) * u5) + u8 + zz) := by clear * - cg105raw; omega
                  have cg114raw : 0 ≤ 194 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (97) := by linarith only [r23,negz]
                  have cg114 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg114raw; omega
                  have cg120raw : 0 ≤ 152 * (2 + P + ((-1:ℤ) * R) + (2 * a) + ((-3:ℤ) * e2) + (2 * g) + (5 * g1) + (3 * h) + ((-2:ℤ) * kr) + ((-2:ℤ) * m) + ((-1:ℤ) * o) + (3 * sc) + (8 * u0) + ((-2:ℤ) * u1) + ((-2:ℤ) * u10) + ((-1:ℤ) * u2) + ((-2:ℤ) * u5) + u8 + ((-1:ℤ) * wp) + ((-10:ℤ) * x) + ((-2:ℤ) * yy) + (3 * zd)) + (34) := by linarith only [d1a,r0,r2,r3,r4,r5,r6,r10,r12,d8b,r14,r16,r17,r18,r19,r23,r25,d10a,r26,d5ch0b0z,d5ch0b1,cg85,cg90,cg114]
                  have cg120 : 0 ≤ (2 + P + ((-1:ℤ) * R) + (2 * a) + ((-3:ℤ) * e2) + (2 * g) + (5 * g1) + (3 * h) + ((-2:ℤ) * kr) + ((-2:ℤ) * m) + ((-1:ℤ) * o) + (3 * sc) + (8 * u0) + ((-2:ℤ) * u1) + ((-2:ℤ) * u10) + ((-1:ℤ) * u2) + ((-2:ℤ) * u5) + u8 + ((-1:ℤ) * wp) + ((-10:ℤ) * x) + ((-2:ℤ) * yy) + (3 * zd)) := by clear * - cg120raw; omega
                  have cg121raw : 0 ≤ 152 * (1 + P + ((-2:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-1:ℤ) * e2) + g + (5 * g1) + h + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + (2 * sc) + (8 * u0) + ((-1:ℤ) * u1) + ((-1:ℤ) * u10) + ((-1:ℤ) * u5) + ((-1:ℤ) * wp) + ((-11:ℤ) * x) + ((-1:ℤ) * yy) + zd) + (68) := by linarith only [d1a,r0,r2,r3,r4,r5,r6,r10,r12,r14,r16,r17,r18,r19,r23,r25,d10a,r26,d5ch0b0z,d5ch0b1,cg85,cg114]
                  have cg121 : 0 ≤ (1 + P + ((-2:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-1:ℤ) * e2) + g + (5 * g1) + h + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + (2 * sc) + (8 * u0) + ((-1:ℤ) * u1) + ((-1:ℤ) * u10) + ((-1:ℤ) * u5) + ((-1:ℤ) * wp) + ((-11:ℤ) * x) + ((-1:ℤ) * yy) + zd) := by clear * - cg121raw; omega
                  have cg123raw : 0 ≤ 152 * ((-2:ℤ) + P + ((-5:ℤ) * R) + (2 * a) + ((-4:ℤ) * bb) + ((-3:ℤ) * e2) + (12 * g1) + (2 * h) + ((-1:ℤ) * k) + ((-3:ℤ) * kr) + ((-2:ℤ) * m) + ((-1:ℤ) * o) + (2 * sc) + (20 * u0) + ((-1:ℤ) * u1) + ((-1:ℤ) * u10) + ((-1:ℤ) * u2) + ((-1:ℤ) * u5) + u8 + ((-1:ℤ) * wp) + ((-30:ℤ) * x) + ((-1:ℤ) * yy) + ((-3:ℤ) * zz)) + (118) := by linarith only [d1a,r0,r2,r3,r4,r5,r6,r10,r12,d8b,r14,r16,r17,r18,r19,r23,r25,d10a,r26,d5ch0b0z,d5ch0b1,cg85,cg90,cg114]
                  have cg123 : 0 ≤ ((-2:ℤ) + P + ((-5:ℤ) * R) + (2 * a) + ((-4:ℤ) * bb) + ((-3:ℤ) * e2) + (12 * g1) + (2 * h) + ((-1:ℤ) * k) + ((-3:ℤ) * kr) + ((-2:ℤ) * m) + ((-1:ℤ) * o) + (2 * sc) + (20 * u0) + ((-1:ℤ) * u1) + ((-1:ℤ) * u10) + ((-1:ℤ) * u2) + ((-1:ℤ) * u5) + u8 + ((-1:ℤ) * wp) + ((-30:ℤ) * x) + ((-1:ℤ) * yy) + ((-3:ℤ) * zz)) := by clear * - cg123raw; omega
                  have cg124raw : 0 ≤ 20 * ((-1:ℤ) + (2 * P) + (3 * a) + ((-6:ℤ) * e2) + (2 * g) + (5 * g1) + (4 * h) + k + ((-4:ℤ) * kr) + ((-4:ℤ) * m) + ((-1:ℤ) * o) + (4 * sc) + (8 * u0) + ((-2:ℤ) * u1) + ((-3:ℤ) * u10) + ((-2:ℤ) * u2) + ((-3:ℤ) * u5) + (2 * u8) + ((-2:ℤ) * wp) + ((-9:ℤ) * x) + ((-2:ℤ) * yy) + (4 * zd)) + (14) := by linarith only [d1a,r2,r3,r4,r5,r6,r10,r12,d8b,r14,r16,r17,r18,r19,r25,d10a,r26,d5ch0b0z,d5ch0b1,cg85,cg90,cg120]
                  have cg124 : 0 ≤ ((-1:ℤ) + (2 * P) + (3 * a) + ((-6:ℤ) * e2) + (2 * g) + (5 * g1) + (4 * h) + k + ((-4:ℤ) * kr) + ((-4:ℤ) * m) + ((-1:ℤ) * o) + (4 * sc) + (8 * u0) + ((-2:ℤ) * u1) + ((-3:ℤ) * u10) + ((-2:ℤ) * u2) + ((-3:ℤ) * u5) + (2 * u8) + ((-2:ℤ) * wp) + ((-9:ℤ) * x) + ((-2:ℤ) * yy) + (4 * zd)) := by clear * - cg124raw; omega
                  have cg129raw : 0 ≤ 16 * (1 + (2 * P) + ((-1:ℤ) * R) + (4 * a) + ((-7:ℤ) * e2) + (3 * g) + (7 * g1) + (5 * h) + k + ((-5:ℤ) * kr) + ((-4:ℤ) * m) + ((-2:ℤ) * o) + (5 * sc) + (12 * u0) + ((-3:ℤ) * u1) + ((-3:ℤ) * u10) + ((-2:ℤ) * u2) + ((-4:ℤ) * u5) + (2 * u8) + ((-3:ℤ) * wp) + ((-14:ℤ) * x) + ((-3:ℤ) * yy) + (5 * zd)) + (12) := by linarith only [d1a,r0,r2,r4,r5,r6,r10,r12,d8b,r16,r17,r18,r19,r23,r25,d10a,d5ch0b1,cg90,cg121,cg124]
                  have cg129 : 0 ≤ (1 + (2 * P) + ((-1:ℤ) * R) + (4 * a) + ((-7:ℤ) * e2) + (3 * g) + (7 * g1) + (5 * h) + k + ((-5:ℤ) * kr) + ((-4:ℤ) * m) + ((-2:ℤ) * o) + (5 * sc) + (12 * u0) + ((-3:ℤ) * u1) + ((-3:ℤ) * u10) + ((-2:ℤ) * u2) + ((-4:ℤ) * u5) + (2 * u8) + ((-3:ℤ) * wp) + ((-14:ℤ) * x) + ((-3:ℤ) * yy) + (5 * zd)) := by clear * - cg129raw; omega
                  have cg132raw : 0 ≤ 16 * ((-1:ℤ) + R + ((-1:ℤ) * e2) + ((-1:ℤ) * g1) + (3 * h) + k + ((-1:ℤ) * kr) + ((-5:ℤ) * m) + ((-1:ℤ) * o) + u2 + ((-1:ℤ) * u5) + u7 + u8 + ((-1:ℤ) * yy)) + (14) := by linarith only [d2bz,r4,r6,r10,d7b,d8b,r16,r19,r25,d5ch0b1,cg64,cg79,cg87]
                  have cg132 : 0 ≤ ((-1:ℤ) + R + ((-1:ℤ) * e2) + ((-1:ℤ) * g1) + (3 * h) + k + ((-1:ℤ) * kr) + ((-5:ℤ) * m) + ((-1:ℤ) * o) + u2 + ((-1:ℤ) * u5) + u7 + u8 + ((-1:ℤ) * yy)) := by clear * - cg132raw; omega
                  have cg136raw : 0 ≤ 450 * ((-1:ℤ) + P + ((-6:ℤ) * R) + a + ((-5:ℤ) * bb) + ((-6:ℤ) * e2) + (15 * g1) + (6 * h) + ((-4:ℤ) * kr) + ((-7:ℤ) * m) + ((-2:ℤ) * o) + (3 * sc) + (28 * u0) + ((-2:ℤ) * u1) + ((-2:ℤ) * u10) + ((-1:ℤ) * u2) + ((-3:ℤ) * u5) + u7 + (3 * u8) + ((-2:ℤ) * wp) + ((-41:ℤ) * x) + ((-2:ℤ) * yy) + zd + ((-4:ℤ) * zz)) + (238) := by linarith only [d1a,r0,r1,r2,r4,r5,r6,r12,d7b,d8a,d8b,r14,r15,r17,r18,r19,r23,d10a,r26,d3ch0b0,d5ch0b1,cg104,cg114,cg123,cg129,cg132]
                  have cg136 : 0 ≤ ((-1:ℤ) + P + ((-6:ℤ) * R) + a + ((-5:ℤ) * bb) + ((-6:ℤ) * e2) + (15 * g1) + (6 * h) + ((-4:ℤ) * kr) + ((-7:ℤ) * m) + ((-2:ℤ) * o) + (3 * sc) + (28 * u0) + ((-2:ℤ) * u1) + ((-2:ℤ) * u10) + ((-1:ℤ) * u2) + ((-3:ℤ) * u5) + u7 + (3 * u8) + ((-2:ℤ) * wp) + ((-41:ℤ) * x) + ((-2:ℤ) * yy) + zd + ((-4:ℤ) * zz)) := by clear * - cg136raw; omega
                  have cg138raw : 0 ≤ 450 * ((2 * P) + ((-3:ℤ) * R) + (3 * a) + ((-2:ℤ) * bb) + ((-7:ℤ) * e2) + (2 * g) + (11 * g1) + (7 * h) + k + ((-6:ℤ) * kr) + ((-7:ℤ) * m) + ((-3:ℤ) * o) + (5 * sc) + (20 * u0) + ((-3:ℤ) * u1) + ((-3:ℤ) * u10) + ((-2:ℤ) * u2) + ((-5:ℤ) * u5) + u7 + (3 * u8) + ((-3:ℤ) * wp) + ((-27:ℤ) * x) + ((-3:ℤ) * yy) + (4 * zd) + ((-1:ℤ) * zz)) + (264) := by linarith only [d1a,r0,r1,r2,r4,r5,r6,r12,d7b,d8a,d8b,r14,r15,r17,r18,r19,r23,d10a,r26,d3ch0b0,d5ch0b1,cg104,cg114,cg123,cg129,cg132]
                  have cg138 : 0 ≤ ((2 * P) + ((-3:ℤ) * R) + (3 * a) + ((-2:ℤ) * bb) + ((-7:ℤ) * e2) + (2 * g) + (11 * g1) + (7 * h) + k + ((-6:ℤ) * kr) + ((-7:ℤ) * m) + ((-3:ℤ) * o) + (5 * sc) + (20 * u0) + ((-3:ℤ) * u1) + ((-3:ℤ) * u10) + ((-2:ℤ) * u2) + ((-5:ℤ) * u5) + u7 + (3 * u8) + ((-3:ℤ) * wp) + ((-27:ℤ) * x) + ((-3:ℤ) * yy) + (4 * zd) + ((-1:ℤ) * zz)) := by clear * - cg138raw; omega
                  have cg143raw : 0 ≤ 126 * (1 + (3 * P) + ((-5:ℤ) * R) + (4 * a) + ((-3:ℤ) * bb) + ((-9:ℤ) * e2) + (2 * g) + (16 * g1) + (10 * h) + k + ((-8:ℤ) * kr) + ((-9:ℤ) * m) + ((-5:ℤ) * o) + (8 * sc) + (28 * u0) + ((-4:ℤ) * u1) + ((-4:ℤ) * u10) + ((-2:ℤ) * u2) + ((-7:ℤ) * u5) + u7 + (4 * u8) + ((-5:ℤ) * wp) + ((-37:ℤ) * x) + ((-5:ℤ) * yy) + (6 * zd) + ((-1:ℤ) * zz)) + (88) := by linarith only [d1a,r1,r2,r4,r5,r6,r10,r12,d7b,d8a,d8b,r14,r15,r17,r18,r19,r23,d10a,d3ch0b0,d5ch0b1,cg114,cg121,cg132,cg136,cg138]
                  have cg143 : 0 ≤ (1 + (3 * P) + ((-5:ℤ) * R) + (4 * a) + ((-3:ℤ) * bb) + ((-9:ℤ) * e2) + (2 * g) + (16 * g1) + (10 * h) + k + ((-8:ℤ) * kr) + ((-9:ℤ) * m) + ((-5:ℤ) * o) + (8 * sc) + (28 * u0) + ((-4:ℤ) * u1) + ((-4:ℤ) * u10) + ((-2:ℤ) * u2) + ((-7:ℤ) * u5) + u7 + (4 * u8) + ((-5:ℤ) * wp) + ((-37:ℤ) * x) + ((-5:ℤ) * yy) + (6 * zd) + ((-1:ℤ) * zz)) := by clear * - cg143raw; omega
                  have cg146raw : 0 ≤ 30 * (((-1:ℤ) * bb) + ((-2:ℤ) * e2) + g1 + (2 * h) + k + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + ((-1:ℤ) * o) + (4 * u0) + ((-1:ℤ) * u10) + ((-1:ℤ) * u5) + u8 + ((-6:ℤ) * x) + ((-1:ℤ) * yy) + zd + ((-1:ℤ) * zz)) + (24) := by linarith only [r1,d2bz,r4,r6,r10,r12,d7b,d8b,r13,r15,r17,r18,r19,r23,d10a,r26,d3ch0b0,d5ch0b1,cg79,cg114]
                  have cg146 : 0 ≤ (((-1:ℤ) * bb) + ((-2:ℤ) * e2) + g1 + (2 * h) + k + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + ((-1:ℤ) * o) + (4 * u0) + ((-1:ℤ) * u10) + ((-1:ℤ) * u5) + u8 + ((-6:ℤ) * x) + ((-1:ℤ) * yy) + zd + ((-1:ℤ) * zz)) := by clear * - cg146raw; omega
                  have cg148raw : 0 ≤ 6 * (P + (5 * R) + ((-2:ℤ) * e2) + ((-4:ℤ) * g1) + (2 * h) + k + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * u10) + ((-1:ℤ) * u5) + (2 * u8) + ((-1:ℤ) * wp) + ((-2:ℤ) * yy) + zd + zz) + (4) := by linarith only [r1,d2bz,r3,r4,r5,r6,r10,d7b,d8b,r13,r15,r17,r18,r19,r23,d10a,r26,d3ch0b0,d5ch0b0z,d5ch0b1,cg79,cg85]
                  have cg148 : 0 ≤ (P + (5 * R) + ((-2:ℤ) * e2) + ((-4:ℤ) * g1) + (2 * h) + k + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * u10) + ((-1:ℤ) * u5) + (2 * u8) + ((-1:ℤ) * wp) + ((-2:ℤ) * yy) + zd + zz) := by clear * - cg148raw; omega
                  have cg151raw : 0 ≤ 30 * (2 + P + (2 * R) + a + ((-4:ℤ) * e2) + (4 * h) + k + ((-3:ℤ) * kr) + ((-3:ℤ) * m) + ((-3:ℤ) * o) + (2 * sc) + (4 * u0) + ((-1:ℤ) * u1) + ((-2:ℤ) * u10) + u2 + ((-2:ℤ) * u5) + (2 * u8) + ((-2:ℤ) * wp) + ((-4:ℤ) * x) + ((-3:ℤ) * yy) + (3 * zd)) + (22) := by linarith only [d1a,r0,r1,r2,d2bz,r4,r5,r6,r10,r12,d7b,d8b,r14,r15,r17,r18,r19,r23,d10a,r26,d3ch0b0,d5ch0b1,cg79,cg105,cg146,cg148]
                  have cg151 : 0 ≤ (2 + P + (2 * R) + a + ((-4:ℤ) * e2) + (4 * h) + k + ((-3:ℤ) * kr) + ((-3:ℤ) * m) + ((-3:ℤ) * o) + (2 * sc) + (4 * u0) + ((-1:ℤ) * u1) + ((-2:ℤ) * u10) + u2 + ((-2:ℤ) * u5) + (2 * u8) + ((-2:ℤ) * wp) + ((-4:ℤ) * x) + ((-3:ℤ) * yy) + (3 * zd)) := by clear * - cg151raw; omega
                  have cg155raw : 0 ≤ 60 * ((4 * P) + ((-4:ℤ) * R) + (7 * a) + ((-2:ℤ) * bb) + ((-14:ℤ) * e2) + (4 * g) + (18 * g1) + (14 * h) + (2 * k) + ((-12:ℤ) * kr) + ((-12:ℤ) * m) + ((-7:ℤ) * o) + (12 * sc) + (32 * u0) + ((-6:ℤ) * u1) + ((-6:ℤ) * u10) + ((-2:ℤ) * u2) + ((-10:ℤ) * u5) + u7 + (6 * u8) + ((-7:ℤ) * wp) + ((-39:ℤ) * x) + ((-7:ℤ) * yy) + (10 * zd)) + (54) := by linarith only [d1a,r1,r2,r4,r5,r6,r12,d8a,d8b,r14,r15,r17,r18,r19,r20,r23,d10a,r26,d3ch0b0,d5ch0b1,cg104,cg129,cg132,cg143]
                  have cg155 : 0 ≤ ((4 * P) + ((-4:ℤ) * R) + (7 * a) + ((-2:ℤ) * bb) + ((-14:ℤ) * e2) + (4 * g) + (18 * g1) + (14 * h) + (2 * k) + ((-12:ℤ) * kr) + ((-12:ℤ) * m) + ((-7:ℤ) * o) + (12 * sc) + (32 * u0) + ((-6:ℤ) * u1) + ((-6:ℤ) * u10) + ((-2:ℤ) * u2) + ((-10:ℤ) * u5) + u7 + (6 * u8) + ((-7:ℤ) * wp) + ((-39:ℤ) * x) + ((-7:ℤ) * yy) + (10 * zd)) := by clear * - cg155raw; omega
                  have cg156raw : 0 ≤ 60 * ((3 * P) + ((-2:ℤ) * R) + (5 * a) + ((-1:ℤ) * bb) + ((-10:ℤ) * e2) + (3 * g) + (11 * g1) + (9 * h) + (2 * k) + ((-9:ℤ) * kr) + ((-7:ℤ) * m) + ((-5:ℤ) * o) + (8 * sc) + (20 * u0) + ((-4:ℤ) * u1) + ((-4:ℤ) * u10) + ((-2:ℤ) * u2) + ((-7:ℤ) * u5) + (5 * u8) + ((-5:ℤ) * wp) + ((-24:ℤ) * x) + ((-5:ℤ) * yy) + (7 * zd)) + (48) := by linarith only [d1a,r1,r2,r4,r5,r6,r12,d8a,d8b,r14,r15,r17,r18,r19,r20,r23,d10a,r26,d3ch0b0,d5ch0b1,cg104,cg129,cg132,cg143]
                  have cg156 : 0 ≤ ((3 * P) + ((-2:ℤ) * R) + (5 * a) + ((-1:ℤ) * bb) + ((-10:ℤ) * e2) + (3 * g) + (11 * g1) + (9 * h) + (2 * k) + ((-9:ℤ) * kr) + ((-7:ℤ) * m) + ((-5:ℤ) * o) + (8 * sc) + (20 * u0) + ((-4:ℤ) * u1) + ((-4:ℤ) * u10) + ((-2:ℤ) * u2) + ((-7:ℤ) * u5) + (5 * u8) + ((-5:ℤ) * wp) + ((-24:ℤ) * x) + ((-5:ℤ) * yy) + (7 * zd)) := by clear * - cg156raw; omega
                  have cg159raw : 0 ≤ 98 * (2 + (2 * P) + R + (2 * a) + ((-7:ℤ) * e2) + (3 * g1) + (7 * h) + (2 * k) + ((-5:ℤ) * kr) + ((-5:ℤ) * m) + ((-5:ℤ) * o) + (4 * sc) + (8 * u0) + ((-2:ℤ) * u1) + ((-3:ℤ) * u10) + ((-4:ℤ) * u5) + (3 * u8) + ((-4:ℤ) * wp) + ((-8:ℤ) * x) + ((-4:ℤ) * yy) + (5 * zd)) + (95) := by linarith only [d1a,r0,r1,r2,r4,r5,r6,r10,r12,d7b,d8b,r14,r15,r17,r18,r19,r23,r25,d10a,r26,d3ch0b0,d5ch0b0z,d5ch0b1,cg151,cg155,cg156]
                  have cg159 : 0 ≤ (2 + (2 * P) + R + (2 * a) + ((-7:ℤ) * e2) + (3 * g1) + (7 * h) + (2 * k) + ((-5:ℤ) * kr) + ((-5:ℤ) * m) + ((-5:ℤ) * o) + (4 * sc) + (8 * u0) + ((-2:ℤ) * u1) + ((-3:ℤ) * u10) + ((-4:ℤ) * u5) + (3 * u8) + ((-4:ℤ) * wp) + ((-8:ℤ) * x) + ((-4:ℤ) * yy) + (5 * zd)) := by clear * - cg159raw; omega
                  have cg167raw : 0 ≤ 264 * ((-1:ℤ) + (2 * R) + ((-2:ℤ) * g1) + ((-1:ℤ) * u5) + u8 + zz) + (132) := by linarith only [cg104,cg105]
                  have cg167 : 0 ≤ ((-1:ℤ) + (2 * R) + ((-2:ℤ) * g1) + ((-1:ℤ) * u5) + u8 + zz) := by clear * - cg167raw; omega
                  have cg180raw : 0 ≤ 34 * (1 + P + (2 * R) + a + ((-5:ℤ) * e2) + ((-1:ℤ) * g) + (2 * g1) + (7 * h) + (2 * k) + ((-4:ℤ) * kr) + ((-7:ℤ) * m) + ((-4:ℤ) * o) + (3 * sc) + (8 * u0) + ((-2:ℤ) * u1) + ((-2:ℤ) * u10) + u2 + ((-4:ℤ) * u5) + u7 + (3 * u8) + ((-2:ℤ) * wp) + ((-9:ℤ) * x) + ((-3:ℤ) * yy) + (4 * zd)) + (17) := by linarith only [d1a,r0,r1,r2,d7b,r23,d3ch0b0,d5ch0b0z,d5ch0b1,cg132,cg146,cg159,cg167]
                  have cg180 : 0 ≤ (1 + P + (2 * R) + a + ((-5:ℤ) * e2) + ((-1:ℤ) * g) + (2 * g1) + (7 * h) + (2 * k) + ((-4:ℤ) * kr) + ((-7:ℤ) * m) + ((-4:ℤ) * o) + (3 * sc) + (8 * u0) + ((-2:ℤ) * u1) + ((-2:ℤ) * u10) + u2 + ((-4:ℤ) * u5) + u7 + (3 * u8) + ((-2:ℤ) * wp) + ((-9:ℤ) * x) + ((-3:ℤ) * yy) + (4 * zd)) := by clear * - cg180raw; omega
                  linarith only [cg180,cg159,cg146,cg129,cg132,cg85,d8ch1b0,d5ch0b0z,r23,r18,r6,r2,r12,r14,d10ch0b0,r3,d7ch1b0,r0,d1ch0b0,r19,r17,r15,r4,r5,r26,d5ch0b1]
                ·
                  linarith only [r19,r12,d10a,r27,d10ch1b0,d5ch0b1,d0ch0b1,d5ch0b0z,d0ch0b0,r2,r26,negz,d4a,r3,r4,r16,r8,d3ch0b1,r6,r17,r10,r18,r5,r25]
        ·
          rcases d10c with d10ch0b0 | d10ch1b0
          ·
            rcases d6c with d6ch0b0 | d6ch1b0
            ·
              rcases d8c with d8ch0b0 | d8ch1b0
              ·
                linarith only [r12,d4a,r8,r9,r10,r7,r17,r23,r25,r19,d6ch0b0,d8ch0b0,r5,negz,d1ch1b0,r18,r6,r2,r4,r16,r3,r13,r14,r0,d5ch0b0z,d5ch0b1,d3ch0b1]
              ·
                rcases d7c with d7ch0b0 | d7ch1b0
                ·
                  rcases r21 with r21h0b0 | r21h1b0
                  ·
                    linarith only [r9,d6ch0b0,d5ch0b1,negz,r1,d7ch0b0,r4,r13,r26,r18,r23,r21h0b0,r27,r14,r12,d10ch0b0,r10,r0,d5ch0b0z,r8,r6,d8ch1b0,r19,r16,d0ch0b1,r2,d1ch1b0,r7,d7b,d2bz]
                  ·
                    linarith only [r8,r12,r2,r16,r1,r19,r25,d0ch0b1,d7ch0b0,r26,d5ch0b0z,r6,r14,d8ch1b0,r23,d1ch1b0,negz,d10ch0b0,d5ch0b1,r10,r18,d0ch0b0,d1a,r21h1b0,r27,r4,r13]
                ·
                  have cg181raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
                  have cg181 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg181raw; omega
                  have cg182raw : 0 ≤ 4 * (((-3:ℤ) * R) + ((-5:ℤ) * bb) + (8 * g1) + h + ((-2:ℤ) * k) + ((-4:ℤ) * m) + (20 * u0) + ((-1:ℤ) * u5) + u7 + u8 + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-2:ℤ) * zz)) + (2) := by linarith only [r6,d7a,r13,r16,r23,r25,negz,d8ch1b0,d5ch0b1,d7ch1b0]
                  have cg182 : 0 ≤ (((-3:ℤ) * R) + ((-5:ℤ) * bb) + (8 * g1) + h + ((-2:ℤ) * k) + ((-4:ℤ) * m) + (20 * u0) + ((-1:ℤ) * u5) + u7 + u8 + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-2:ℤ) * zz)) := by clear * - cg182raw; omega
                  have cg183raw : 0 ≤ 4 * ((-1:ℤ) + ((-5:ℤ) * R) + ((-5:ℤ) * bb) + (10 * g1) + h + ((-2:ℤ) * k) + ((-2:ℤ) * m) + (20 * u0) + ((-1:ℤ) * u5) + u8 + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-2:ℤ) * zz)) + (2) := by linarith only [r6,d7a,r13,r16,r23,r25,negz,d8ch1b0,d5ch0b1,d7ch1b0]
                  have cg183 : 0 ≤ ((-1:ℤ) + ((-5:ℤ) * R) + ((-5:ℤ) * bb) + (10 * g1) + h + ((-2:ℤ) * k) + ((-2:ℤ) * m) + (20 * u0) + ((-1:ℤ) * u5) + u8 + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-2:ℤ) * zz)) := by clear * - cg183raw; omega
                  by_cases sp184 : (bb ≤ 1)
                  ·
                    have cg185raw : 0 ≤ 4 * ((2 * R) + a + ((-1:ℤ) * e2) + ((-2:ℤ) * g1) + h + ((-2:ℤ) * m) + ((-1:ℤ) * o) + u8 + ((-1:ℤ) * yy)) + (2) := by linarith only [r4,r10,d7a,r13,r16,r19,r25,d8ch1b0]
                    have cg185 : 0 ≤ ((2 * R) + a + ((-1:ℤ) * e2) + ((-2:ℤ) * g1) + h + ((-2:ℤ) * m) + ((-1:ℤ) * o) + u8 + ((-1:ℤ) * yy)) := by clear * - cg185raw; omega
                    have cg188raw : 0 ≤ 100 * (1 + ((-9:ℤ) * R) + ((-6:ℤ) * bb) + ((-2:ℤ) * e2) + (14 * g1) + (2 * h) + ((-3:ℤ) * k) + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + ((-1:ℤ) * o) + (23 * u0) + ((-1:ℤ) * u5) + u8 + ((-41:ℤ) * x) + ((-1:ℤ) * yy) + ((-3:ℤ) * zd) + ((-5:ℤ) * zz)) + (56) := by linarith only [r0,r2,r4,r6,r7,r8,r9,d7a,r13,r14,r18,r19,r25,negz,d6ch0b0,d0ch0b1,d8ch1b0,d5ch0b0z,d5ch0b1,d7ch1b0,d1ch1b0,cg181,sp184,cg185]
                    have cg188 : 0 ≤ (1 + ((-9:ℤ) * R) + ((-6:ℤ) * bb) + ((-2:ℤ) * e2) + (14 * g1) + (2 * h) + ((-3:ℤ) * k) + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + ((-1:ℤ) * o) + (23 * u0) + ((-1:ℤ) * u5) + u8 + ((-41:ℤ) * x) + ((-1:ℤ) * yy) + ((-3:ℤ) * zd) + ((-5:ℤ) * zz)) := by clear * - cg188raw; omega
                    have cg191raw : 0 ≤ 2 * ((-1:ℤ) * u4) + (1) := by linarith only [d4a,d3ch0b1]
                    have cg191 : 0 ≤ ((-1:ℤ) * u4) := by clear * - cg191raw; omega
                    linarith only [r23,r9,r6,d8ch1b0,r3,d5ch0b0z,r18,r17,d7ch1b0,r7,r25,r2,cg185,cg191,d0ch0b1,cg188,d7a,r12,r13,r19,d1ch1b0,r4,d5ch0b1,d6ch0b0,r8,r14,r27,r5,r0]
                  ·
                    have sp184z : ((-2:ℤ) + bb) ≥ 0 := by clear * - sp184; omega
                    have cg197raw : 0 ≤ 2 * ((-1:ℤ) * u4) + (1) := by linarith only [d4a,d3ch0b1]
                    have cg197 : 0 ≤ ((-1:ℤ) * u4) := by clear * - cg197raw; omega
                    have cg201raw : 0 ≤ 64 * ((-2:ℤ) + ((-4:ℤ) * R) + ((-1:ℤ) * a) + ((-4:ℤ) * bb) + (8 * g1) + h + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + ((-4:ℤ) * m) + (19 * u0) + ((-1:ℤ) * u5) + u7 + u8 + ((-31:ℤ) * x) + ((-2:ℤ) * zd) + ((-2:ℤ) * zz)) + (18) := by linarith only [r6,r7,r9,d7a,r13,r16,r18,r25,negz,d6ch0b0,d0ch0b1,d8ch1b0,d5ch0b0z,d5ch0b1,d7ch1b0,cg181,sp184z]
                    have cg201 : 0 ≤ ((-2:ℤ) + ((-4:ℤ) * R) + ((-1:ℤ) * a) + ((-4:ℤ) * bb) + (8 * g1) + h + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + ((-4:ℤ) * m) + (19 * u0) + ((-1:ℤ) * u5) + u7 + u8 + ((-31:ℤ) * x) + ((-2:ℤ) * zd) + ((-2:ℤ) * zz)) := by clear * - cg201raw; omega
                    have cg202raw : 0 ≤ 4 * ((2 * R) + a + ((-1:ℤ) * e2) + ((-2:ℤ) * g1) + h + ((-2:ℤ) * m) + u8 + ((-1:ℤ) * yy)) + (2) := by linarith only [r4,r10,d7a,r13,r16,r19,r25,d8ch1b0]
                    have cg202 : 0 ≤ ((2 * R) + a + ((-1:ℤ) * e2) + ((-2:ℤ) * g1) + h + ((-2:ℤ) * m) + u8 + ((-1:ℤ) * yy)) := by clear * - cg202raw; omega
                    linarith only [r23,r9,r6,d8ch1b0,r3,d5ch0b0z,r18,r17,r16,d7ch1b0,r7,r25,r2,d0ch0b1,cg201,cg197,r12,cg202,sp184z,r19,d1ch1b0,r4,d5ch0b1,d6ch0b0,r8,r14,r5,r0]
            ·
              rcases d8c with d8ch0b0 | d8ch1b0
              ·
                rcases d9c with ⟨d9ch0b0,d9ch0b1⟩ | ⟨d9ch1b0,d9ch1b1⟩
                ·
                  have cg208raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
                  have cg208 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg208raw; omega
                  have cg209raw : 0 ≤ 2 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * u5)) + (1) := by linarith only [r1,r6,r19,d9ch0b0,d5ch0b1]
                  have cg209 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * u5)) := by clear * - cg209raw; omega
                  have cg210raw : 0 ≤ 2 * (m + ((-1:ℤ) * u2)) + (1) := by linarith only [d2a,r20]
                  have cg210 : 0 ≤ (m + ((-1:ℤ) * u2)) := by clear * - cg210raw; omega
                  have cg211raw : 0 ≤ 2 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * u5)) + (1) := by linarith only [r6,r19,r24,r28,d5ch0b1,d9ch0b1]
                  have cg211 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * u5)) := by clear * - cg211raw; omega
                  linarith only [r4,d10ch0b0,r17,r6,d6ch1b0,d5ch0b1,cg208,d1ch1b0,r13,r18,r12,cg211,r26,r1,cg209,cg210,r0,r2,r19,r23,r20,d8ch0b0,r8,r11,r14,d3ch0b0,r10,r9]
                ·
                  have d9ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d9ch1b0; omega
                  linarith only [d9ch1b0z,r17,d7b,r4,r1,d8b,r10,d8ch0b0,r16,d7a]
              ·
                rcases d7c with d7ch0b0 | d7ch1b0
                ·
                  rcases r21 with r21h0b0 | r21h1b0
                  ·
                    have cg212raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
                    have cg212 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg212raw; omega
                    have cg216raw : 0 ≤ 8 * (((-4:ℤ) * m) + u2 + u8) + (6) := by linarith only [d2bz,d8a,r16,d7ch0b0,d8ch1b0]
                    have cg216 : 0 ≤ (((-4:ℤ) * m) + u2 + u8) := by clear * - cg216raw; omega
                    linarith only [r0,cg212,r12,d10ch0b0,d5ch0b1,r21h0b0,r10,r18,r8,cg216,r15,r6,d8ch1b0,r26,r16,d0ch0b0,r13,d1ch1b0,r19,d3ch0b0,d7ch0b0,r4,r1,r14,r23,r2]
                  ·
                    linarith only [r13,r23,r16,r26,negz,r1,r2,d1ch1b0,d10ch0b0,r8,r10,d5ch0b1,r18,r19,r25,d8ch1b0,d7ch0b0,d5ch0b0z,d0ch0b0,d0ch0b1,r21h1b0,r6,r14,r4,d1a,r27,r12]
                ·
                  rcases r21 with r21h0b0 | r21h1b0
                  ·
                    have cg217raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
                    have cg217 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg217raw; omega
                    have cg219raw : 0 ≤ 4 * (((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * u5) + u8 + ((-1:ℤ) * yy)) + (2) := by linarith only [r4,r6,r10,d7b,d8a,d8b,r16,r19,r20,d5ch0b1]
                    have cg219 : 0 ≤ (((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * u5) + u8 + ((-1:ℤ) * yy)) := by clear * - cg219raw; omega
                    have cg221raw : 0 ≤ 14 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + (2 * h) + ((-1:ℤ) * m) + ((-2:ℤ) * o) + th + ((-1:ℤ) * u2) + ((-1:ℤ) * u5) + u8 + ((-1:ℤ) * yy)) + (8) := by linarith only [r1,d2a,r4,r6,d7b,d8b,r17,r19,r21h0b0,d3ch0b0,d5ch0b1,cg219]
                    have cg221 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + (2 * h) + ((-1:ℤ) * m) + ((-2:ℤ) * o) + th + ((-1:ℤ) * u2) + ((-1:ℤ) * u5) + u8 + ((-1:ℤ) * yy)) := by clear * - cg221raw; omega
                    have cg222raw : 0 ≤ 14 * (((-2:ℤ) * e2) + (2 * h) + k + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * u2) + ((-2:ℤ) * u5) + u8 + ((-1:ℤ) * yy)) + (12) := by linarith only [r1,d2a,r4,r6,d7b,d8b,r15,r17,r18,r19,r21h0b0,d3ch0b0,d5ch0b1,cg219]
                    have cg222 : 0 ≤ (((-2:ℤ) * e2) + (2 * h) + k + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * u2) + ((-2:ℤ) * u5) + u8 + ((-1:ℤ) * yy)) := by clear * - cg222raw; omega
                    have cg223raw : 0 ≤ 14 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + (2 * h) + k + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + ((-2:ℤ) * o) + th + ((-2:ℤ) * u2) + ((-1:ℤ) * u5) + u8 + ((-1:ℤ) * yy)) + (10) := by linarith only [r1,d2a,r4,r6,d7b,d8b,r15,r17,r18,r19,r21h0b0,d3ch0b0,d5ch0b1,cg219]
                    have cg223 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + (2 * h) + k + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + ((-2:ℤ) * o) + th + ((-2:ℤ) * u2) + ((-1:ℤ) * u5) + u8 + ((-1:ℤ) * yy)) := by clear * - cg223raw; omega
                    have cg224raw : 0 ≤ 240 * (((-1:ℤ) * R) + ((-4:ℤ) * bb) + ((-3:ℤ) * e2) + ((-1:ℤ) * g) + (5 * g1) + (5 * h) + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + ((-3:ℤ) * m) + ((-4:ℤ) * o) + th + (16 * u0) + ((-1:ℤ) * u10) + ((-1:ℤ) * u2) + ((-3:ℤ) * u5) + (3 * u8) + ((-25:ℤ) * x) + ((-3:ℤ) * yy) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) + (208) := by linarith only [r0,r1,r2,r4,r6,r8,r10,r12,d7b,d8b,r13,r14,r17,r18,r19,r23,d10a,r26,r21h0b0,d3ch0b0,d5ch0b1,d1ch1b0,cg217,cg221,cg222]
                    have cg224 : 0 ≤ (((-1:ℤ) * R) + ((-4:ℤ) * bb) + ((-3:ℤ) * e2) + ((-1:ℤ) * g) + (5 * g1) + (5 * h) + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + ((-3:ℤ) * m) + ((-4:ℤ) * o) + th + (16 * u0) + ((-1:ℤ) * u10) + ((-1:ℤ) * u2) + ((-3:ℤ) * u5) + (3 * u8) + ((-25:ℤ) * x) + ((-3:ℤ) * yy) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) := by clear * - cg224raw; omega
                    have cg227raw : 0 ≤ 240 * (3 + ((-2:ℤ) * R) + ((-4:ℤ) * e2) + (2 * g1) + (2 * h) + ((-3:ℤ) * kr) + ((-2:ℤ) * m) + ((-1:ℤ) * o) + th + ((-1:ℤ) * u10) + ((-1:ℤ) * u2) + ((-2:ℤ) * u5) + u8 + ((-3:ℤ) * x) + ((-1:ℤ) * yy) + zd + ((-2:ℤ) * zz)) + (32) := by linarith only [r0,r1,r2,r4,r6,r8,r10,r12,d7b,d8b,r13,r14,r17,r18,r19,r23,d10a,r26,r21h0b0,d3ch0b0,d5ch0b1,d1ch1b0,cg217,cg221,cg222]
                    have cg227 : 0 ≤ (3 + ((-2:ℤ) * R) + ((-4:ℤ) * e2) + (2 * g1) + (2 * h) + ((-3:ℤ) * kr) + ((-2:ℤ) * m) + ((-1:ℤ) * o) + th + ((-1:ℤ) * u10) + ((-1:ℤ) * u2) + ((-2:ℤ) * u5) + u8 + ((-3:ℤ) * x) + ((-1:ℤ) * yy) + zd + ((-2:ℤ) * zz)) := by clear * - cg227raw; omega
                    have cg230raw : 0 ≤ 48 * (2 + ((-2:ℤ) * R) + ((-1:ℤ) * bb) + ((-8:ℤ) * e2) + ((-1:ℤ) * g) + (3 * g1) + (6 * h) + k + ((-5:ℤ) * kr) + ((-5:ℤ) * m) + ((-4:ℤ) * o) + (2 * th) + (4 * u0) + ((-2:ℤ) * u10) + ((-5:ℤ) * u5) + (3 * u8) + ((-8:ℤ) * x) + ((-3:ℤ) * yy) + zd + ((-2:ℤ) * zz)) + (45) := by linarith only [r1,d2bz,r4,r6,r12,d7b,d8b,r17,r18,r19,r23,r26,d3ch0b0,d5ch0b1,cg219,cg221,cg222,cg224,cg227]
                    have cg230 : 0 ≤ (2 + ((-2:ℤ) * R) + ((-1:ℤ) * bb) + ((-8:ℤ) * e2) + ((-1:ℤ) * g) + (3 * g1) + (6 * h) + k + ((-5:ℤ) * kr) + ((-5:ℤ) * m) + ((-4:ℤ) * o) + (2 * th) + (4 * u0) + ((-2:ℤ) * u10) + ((-5:ℤ) * u5) + (3 * u8) + ((-8:ℤ) * x) + ((-3:ℤ) * yy) + zd + ((-2:ℤ) * zz)) := by clear * - cg230raw; omega
                    have cg233raw : 0 ≤ 18 * (2 + R + ((-6:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * g1) + (5 * h) + k + ((-3:ℤ) * kr) + ((-5:ℤ) * m) + ((-4:ℤ) * o) + (2 * th) + ((-2:ℤ) * u10) + ((-5:ℤ) * u5) + (3 * u8) + ((-1:ℤ) * x) + ((-3:ℤ) * yy) + zd) + (16) := by linarith only [r0,r1,r2,d2bz,r4,r6,r8,r10,r12,d7b,d8b,r13,r14,r17,r19,d10a,r26,r21h0b0,d5ch0b1,d1ch1b0,cg222,cg223,cg230]
                    have cg233 : 0 ≤ (2 + R + ((-6:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * g1) + (5 * h) + k + ((-3:ℤ) * kr) + ((-5:ℤ) * m) + ((-4:ℤ) * o) + (2 * th) + ((-2:ℤ) * u10) + ((-5:ℤ) * u5) + (3 * u8) + ((-1:ℤ) * x) + ((-3:ℤ) * yy) + zd) := by clear * - cg233raw; omega
                    linarith only [r26,r12,r2,d3ch0b0,d1ch1b0,r23,r4,d5ch0b1,d2bz,r14,cg222,r21h0b0,cg230,r0,cg233,r17,r1,d7ch1b0,d0ch0b0,d10ch0b0,r18,r6,r19,r8,d8ch1b0]
                  ·
                    linarith only [d7ch1b0,d2a,d5ch0b0z,d8ch1b0,r21h1b0,d3ch0b0,d7a,r6,d5ch0b1,r13,r20]
          ·
            linarith only [d4a,r6,d0ch0b0,d5ch0b0z,d10ch1b0,r4,r12,r26,r14,d1ch1b0,r5,r27,d3ch0b1,r19,d5ch0b1,r3,r17,d0ch0b1,r16,r8,r25,r18,d1a,negz,r2,r10]
      ·
        have d5ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d5ch1b0; omega
        rcases d10c with d10ch0b0 | d10ch1b0
        ·
          have cg238raw : 0 ≤ 4 * ((-1:ℤ) + ((-3:ℤ) * R) + ((-2:ℤ) * bb) + (5 * g1) + ((-1:ℤ) * k) + (10 * u0) + ((-1:ℤ) * u5) + ((-16:ℤ) * x) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) + (3) := by linarith only [r6,r23,r27,negz,d5ch1b0z,d5ch1b1]
          have cg238 : 0 ≤ ((-1:ℤ) + ((-3:ℤ) * R) + ((-2:ℤ) * bb) + (5 * g1) + ((-1:ℤ) * k) + (10 * u0) + ((-1:ℤ) * u5) + ((-16:ℤ) * x) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) := by clear * - cg238raw; omega
          have cg242raw : 0 ≤ 2 * ((-1:ℤ) * u4) + (1) := by linarith only [d4a,d3ch0b1]
          have cg242 : 0 ≤ ((-1:ℤ) * u4) := by clear * - cg242raw; omega
          linarith only [r25,r26,r6,cg238,r23,r27,r3,d0ch0b1,d5ch1b0z,r17,d2bz,r5,d5ch1b1,r4,r15,r20,d10ch0b0,r12,r10,r19,r16,cg242]
        ·
          have cg247raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
          have cg247 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg247raw; omega
          have cg248raw : 0 ≤ 12 * ((-1:ℤ) + ((-2:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-1:ℤ) * e2) + (3 * g1) + h + ((-1:ℤ) * o) + (6 * u0) + ((-1:ℤ) * u5) + ((-10:ℤ) * x) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (10) := by linarith only [d2bz,d10ch1b0,r4,r6,r8,r10,r12,r15,r16,r19,r20,r23,r25,r26,r27,negz,d0ch0b1,d5ch1b1]
          have cg248 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-1:ℤ) * e2) + (3 * g1) + h + ((-1:ℤ) * o) + (6 * u0) + ((-1:ℤ) * u5) + ((-10:ℤ) * x) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg248raw; omega
          have cg252raw : 0 ≤ 2 * ((-1:ℤ) * u4) + (1) := by linarith only [d4a,d3ch0b1]
          have cg252 : 0 ≤ ((-1:ℤ) * u4) := by clear * - cg252raw; omega
          have cg253raw : 0 ≤ 64 * (P + ((-2:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-3:ℤ) * e2) + (4 * g1) + h + ((-2:ℤ) * kr) + (5 * u0) + ((-1:ℤ) * u5) + ((-1:ℤ) * wp) + ((-10:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) + (40) := by linarith only [r2,d2bz,r3,r4,r5,r6,r10,r12,r14,r15,r16,r17,r18,r19,r20,r22,r23,r25,d5ch1b1,cg247,cg248,cg252]
          have cg253 : 0 ≤ (P + ((-2:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-3:ℤ) * e2) + (4 * g1) + h + ((-2:ℤ) * kr) + (5 * u0) + ((-1:ℤ) * u5) + ((-1:ℤ) * wp) + ((-10:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) := by clear * - cg253raw; omega
          have cg257raw : 0 ≤ 8 * ((-1:ℤ) + P + ((-2:ℤ) * R) + (2 * a) + ((-1:ℤ) * bb) + ((-3:ℤ) * e2) + (3 * g1) + (2 * h) + k + ((-2:ℤ) * kr) + ((-2:ℤ) * o) + (5 * u0) + ((-2:ℤ) * u5) + ((-1:ℤ) * wp) + ((-10:ℤ) * x) + ((-2:ℤ) * yy) + ((-1:ℤ) * zz)) + (4) := by linarith only [d2bz,d10ch1b0,r4,r5,r6,r8,r10,r15,r16,r18,r19,r20,r25,r26,d0ch0b1,d5ch1b1,cg248,cg253]
          have cg257 : 0 ≤ ((-1:ℤ) + P + ((-2:ℤ) * R) + (2 * a) + ((-1:ℤ) * bb) + ((-3:ℤ) * e2) + (3 * g1) + (2 * h) + k + ((-2:ℤ) * kr) + ((-2:ℤ) * o) + (5 * u0) + ((-2:ℤ) * u5) + ((-1:ℤ) * wp) + ((-10:ℤ) * x) + ((-2:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg257raw; omega
          have cg260raw : 0 ≤ 2 * ((-1:ℤ) + P + ((-1:ℤ) * R) + (2 * a) + ((-2:ℤ) * e2) + g1 + (2 * h) + k + ((-2:ℤ) * kr) + ((-2:ℤ) * o) + (2 * u0) + ((-2:ℤ) * u5) + ((-1:ℤ) * wp) + ((-5:ℤ) * x) + ((-2:ℤ) * yy)) + (1) := by linarith only [d10ch1b0,r4,r5,r6,r8,r10,r16,r18,r25,r26,r27,d0ch0b1,d5ch1b1,cg257]
          have cg260 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + (2 * a) + ((-2:ℤ) * e2) + g1 + (2 * h) + k + ((-2:ℤ) * kr) + ((-2:ℤ) * o) + (2 * u0) + ((-2:ℤ) * u5) + ((-1:ℤ) * wp) + ((-5:ℤ) * x) + ((-2:ℤ) * yy)) := by clear * - cg260raw; omega
          linarith only [r3,r16,d0ch0b1,d5ch1b1,r6,cg252,r14,r25,r15,r19,r18,r12,r8,r10,r22,r4,cg260,cg257,d10ch1b0,r20,r17,r26,d2bz,r5,r2]
    ·
      have d3ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u2) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d3ch1b0; omega
      rcases d1c with d1ch0b0 | d1ch1b0
      ·
        rcases d5c with ⟨d5ch0b0,d5ch0b1⟩ | ⟨d5ch1b0,d5ch1b1⟩
        ·
          have d5ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d5ch0b0; omega
          rcases d10c with d10ch0b0 | d10ch1b0
          ·
            rcases d6c with d6ch0b0 | d6ch1b0
            ·
              rcases d8c with d8ch0b0 | d8ch1b0
              ·
                linarith only [r9,r0,negz,r19,r12,r25,r2,d6ch0b0,r16,d8ch0b0,d5ch0b0z,r17,r10,r13,r6,r4,r14,r26,r23,d1ch0b0,d5ch0b1,d10ch0b0,r18,r7]
              ·
                rcases d7c with d7ch0b0 | d7ch1b0
                ·
                  rcases r21 with r21h0b0 | r21h1b0
                  ·
                    linarith only [d0ch0b1,d8ch1b0,d3ch1b0z,d6ch0b0,r13,r16,r27,d10ch0b0,r18,r9,r25,d2bz,r26,r12,r21h0b0,d5ch0b1,d0ch0b0,r1,r7,d7ch0b0,r23,r2,r6,r19,negz]
                  ·
                    linarith only [d10ch0b0,r16,negz,d0ch0b1,r21h1b0,r26,r23,r25,d5ch0b1,d2bz,d7ch0b0,d0ch0b0,r19,r1,r7,d3ch1b0z,r2,r27,d6ch0b0,r12,r18,r13,d8ch1b0,r6,r9]
                ·
                  linarith only [d3ch1b0z,r16,r23,r14,r7,r1,d7ch1b0,r9,r2,d6ch0b0,r12,r19,d10ch0b0,d8ch1b0,r6,d5ch0b0z,r18,negz,r13,r26,d1ch0b0,r25,r0,d0ch0b1,r27,d2bz,d5ch0b1]
            ·
              rcases d8c with d8ch0b0 | d8ch1b0
              ·
                rcases d9c with ⟨d9ch0b0,d9ch0b1⟩ | ⟨d9ch1b0,d9ch1b1⟩
                ·
                  have cg264raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
                  have cg264 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg264raw; omega
                  have cg265raw : 0 ≤ 2 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * u5)) + (1) := by linarith only [r6,r19,r24,r28,d9ch0b1,d5ch0b1]
                  have cg265 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * u5)) := by clear * - cg265raw; omega
                  linarith only [r13,d3ch1b0z,r19,d2bz,r14,r3,d5ch0b1,cg264,r0,r16,r5,r20,r23,cg265,d10ch0b0,r25,d8ch0b0,d1ch0b0,r11,r2,r12,r18,r26,r9,d6ch1b0,r6,d4a,r1,d3ch1b1]
                ·
                  have d9ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d9ch1b0; omega
                  linarith only [r25,d2bz,d8b,d7b,d3ch1b0z,d9ch1b0z,d8ch0b0]
              ·
                rcases d9c with ⟨d9ch0b0,d9ch0b1⟩ | ⟨d9ch1b0,d9ch1b1⟩
                ·
                  rcases d7c with d7ch0b0 | d7ch1b0
                  ·
                    linarith only [d8ch1b0,d1ch0b0,d5ch0b1,d2bz,r14,negz,r2,r23,d6ch1b0,d9ch0b1,r9,r11,d10ch0b0,r28,r25,r13,d7ch0b0,r16,d9ch0b0,r24,d0ch0b1,r12,r18,r0,r27,d3ch1b0z,r6,r19,r26,r1]
                  ·
                    have cg266raw : 0 ≤ 2 * ((-1:ℤ) + (2 * R) + ((-1:ℤ) * e2) + fw + ((-2:ℤ) * g1) + h + ((-1:ℤ) * m) + o + u8) + (1) := by linarith only [r13,r16,r19,r24,r25,r28,d9ch0b1,d8ch1b0,d7ch1b0]
                    have cg266 : 0 ≤ ((-1:ℤ) + (2 * R) + ((-1:ℤ) * e2) + fw + ((-2:ℤ) * g1) + h + ((-1:ℤ) * m) + o + u8) := by clear * - cg266raw; omega
                    linarith only [negz,r19,r25,r9,r14,r0,r12,r13,d5ch0b0z,d9ch0b1,d6ch1b0,r18,r26,d10ch0b0,r28,d1ch0b0,r1,r6,d0ch0b0,d7ch1b0,d3ch1b0z,r23,r2,cg266,r24,d5ch0b1,r11,d8ch1b0,d2bz]
                ·
                  have d9ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d9ch1b0; omega
                  rcases d7c with d7ch0b0 | d7ch1b0
                  ·
                    rcases r21 with r21h0b0 | r21h1b0
                    ·
                      linarith only [r18,r6,r27,d1ch0b0,r21h0b0,r13,d2bz,d8ch1b0,negz,r19,r16,d0ch0b0,d5ch0b1,d0ch0b1,r1,d9ch1b0z,r12,d7ch0b0,r26,d10ch0b0,r23,r14,r0,r2]
                    ·
                      linarith only [r12,d2bz,negz,r6,r26,r15,d8ch1b0,d10ch0b0,d3ch1b0z,r16,d0ch0b1,r13,d9ch1b0z,r19,r27,r23,d5ch0b1,d7ch0b0,r1,r25,r21h1b0]
                  ·
                    have cg267raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (11 * g1) + ((-2:ℤ) * k) + m + (20 * u0) + ((-1:ℤ) * u5) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r1,r6,r19,r23,negz,d9ch1b0z,d5ch0b1]
                    have cg267 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (11 * g1) + ((-2:ℤ) * k) + m + (20 * u0) + ((-1:ℤ) * u5) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg267raw; omega
                    linarith only [d5ch0b1,r19,r27,r14,r25,r2,d5ch0b0z,d10ch0b0,r0,r18,d9ch1b0z,r26,r23,d7ch1b0,d8ch1b0,d0ch0b1,r15,d3ch1b0z,cg267,d2bz,d1ch0b0,r12,r6,r1,r13]
          ·
            linarith only [negz,r10,d10ch1b0,r6,d0ch0b1,d0ch0b0,r2,r4,r19,d5ch0b1,r8,r16,r26,r23,r12,r3,d4a,r27,r5,r25,d3ch1b1,d2bz,r20,r18,r1,d5ch0b0z]
        ·
          have d5ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d5ch1b0; omega
          have cg273raw : 0 ≤ 4 * ((-1:ℤ) + ((-3:ℤ) * R) + ((-2:ℤ) * bb) + (5 * g1) + ((-1:ℤ) * k) + (10 * u0) + ((-1:ℤ) * u5) + ((-16:ℤ) * x) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) + (3) := by linarith only [r6,r23,r27,negz,d5ch1b1,d5ch1b0z]
          have cg273 : 0 ≤ ((-1:ℤ) + ((-3:ℤ) * R) + ((-2:ℤ) * bb) + (5 * g1) + ((-1:ℤ) * k) + (10 * u0) + ((-1:ℤ) * u5) + ((-16:ℤ) * x) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) := by clear * - cg273raw; omega
          have cg297raw : 0 ≤ 12 * ((-1:ℤ) + ((-1:ℤ) * R) + V + g1 + ((-1:ℤ) * kr) + (3 * u0) + ((-1:ℤ) * u5) + ((-4:ℤ) * x)) + (8) := by linarith only [r2,d2bz,r6,r15,r18,r20,r23,r27,d0ch0b0,d0ch0b1,d5ch1b1,d5ch1b0z,cg273]
          have cg297 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + V + g1 + ((-1:ℤ) * kr) + (3 * u0) + ((-1:ℤ) * u5) + ((-4:ℤ) * x)) := by clear * - cg297raw; omega
          have cg304raw : 0 ≤ 32 * ((-1:ℤ) + P + V + ((-3:ℤ) * e2) + ((-2:ℤ) * g) + h + k + ((-2:ℤ) * kr) + u3 + ((-2:ℤ) * u5) + ((-2:ℤ) * wp) + x) + (28) := by linarith only [r1,r2,d2bz,d4a,r3,r5,r6,r12,r15,r18,r19,r20,r25,d3ch1b1,d0ch0b1,d5ch1b1,d5ch1b0z,cg297]
          have cg304 : 0 ≤ ((-1:ℤ) + P + V + ((-3:ℤ) * e2) + ((-2:ℤ) * g) + h + k + ((-2:ℤ) * kr) + u3 + ((-2:ℤ) * u5) + ((-2:ℤ) * wp) + x) := by clear * - cg304raw; omega
          linarith only [r3,r0,r12,r5,d1ch0b0,d5ch1b1,r6,r20,r25,d0ch0b1,d2bz,r1,r18,d4a,cg297,d5ch1b0z,r2,negz,d3ch1b1,cg304,r23,r16,r19,r14]
      ·
        rcases d5c with ⟨d5ch0b0,d5ch0b1⟩ | ⟨d5ch1b0,d5ch1b1⟩
        ·
          have d5ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d5ch0b0; omega
          rcases d10c with d10ch0b0 | d10ch1b0
          ·
            rcases d6c with d6ch0b0 | d6ch1b0
            ·
              rcases d8c with d8ch0b0 | d8ch1b0
              ·
                linarith only [negz,d8ch0b0,r0,d5ch0b0z,r2,d6ch0b0,r17,d10ch0b0,d5ch0b1,d1ch1b0,r26,r25,r18,r16,r14,r6,r10,r9,r8,r13,r19,r7,r23,r4,r12]
              ·
                rcases d7c with d7ch0b0 | d7ch1b0
                ·
                  have cg307raw : 0 ≤ 2 * ((-1:ℤ) + ((-1:ℤ) * R) + V + x) + (1) := by linarith only [r2,r7,r9,r16,d0ch0b0,d6ch0b0]
                  have cg307 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + V + x) := by clear * - cg307raw; omega
                  linarith only [d0ch0b1,r26,r25,d5ch0b1,r27,r6,d3ch1b0z,r12,d2bz,r23,d8ch1b0,r16,d7ch0b0,negz,r8,r0,d0ch0b0,r2,d10ch0b0,r10,r14,r13,d1ch1b0,r19,r4,r18,r1,cg307]
                ·
                  linarith only [d5ch0b1,r9,r26,r7,d0ch0b1,r18,r1,r20,r16,r12,r25,d10ch0b0,r23,r27,d8ch1b0,d5ch0b0z,d2bz,r19,d6ch0b0,d3ch1b0z,r13,r6,negz,d7ch1b0]
            ·
              rcases d7c with d7ch0b0 | d7ch1b0
              ·
                rcases d8c with d8ch0b0 | d8ch1b0
                ·
                  linarith only [r16,r0,r8,r19,d10ch0b0,r10,r4,d2bz,r12,r6,d1ch1b0,r26,negz,r23,r18,r1,d5ch0b1,d7b,d7ch0b0,r2,r13,d3ch1b0z,r14,d8ch0b0,d0ch0b0,d8b]
                ·
                  have cg312raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + (20 * u0) + ((-1:ℤ) * u2) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r15,r18,r23,negz]
                  have cg312 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + (20 * u0) + ((-1:ℤ) * u2) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg312raw; omega
                  have cg316raw : 0 ≤ 8 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-4:ℤ) * m) + th + ((-1:ℤ) * u5) + u7) + (6) := by linarith only [r1,d2bz,r6,d7b,r16,r19,r25,d5ch0b1,d7ch0b0,d3ch1b0z]
                  have cg316 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-4:ℤ) * m) + th + ((-1:ℤ) * u5) + u7) := by clear * - cg316raw; omega
                  linarith only [r2,r0,r10,r4,cg316,r16,d3ch1b0z,d2bz,d8ch1b0,r15,r1,d1ch1b0,r23,r13,r19,d7ch0b0,r12,d10ch0b0,r25,r18,r26,r8,d5ch0b1,r6,cg312,r14]
              ·
                rcases d8c with d8ch0b0 | d8ch1b0
                ·
                  rcases d9c with ⟨d9ch0b0,d9ch0b1⟩ | ⟨d9ch1b0,d9ch1b1⟩
                  ·
                    have cg317raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
                    have cg317 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg317raw; omega
                    have cg318raw : 0 ≤ 2 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * u5)) + (1) := by linarith only [r6,r19,r24,r28,d5ch0b1,d9ch0b1]
                    have cg318 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * u5)) := by clear * - cg318raw; omega
                    linarith only [r14,cg318,d3ch1b0z,d6ch1b0,d5ch0b1,r12,d8ch0b0,r25,r1,r2,r9,r13,r8,d2bz,r17,r11,r4,r18,r19,cg317,r10,r6,r0,r20,r26,d10ch0b0,r23,d1ch1b0]
                  ·
                    have d9ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d9ch1b0; omega
                    linarith only [d9ch1b0z,d8b,d7b,d2bz,d3ch1b0z,d8ch0b0,r25]
                ·
                  rcases d9c with ⟨d9ch0b0,d9ch0b1⟩ | ⟨d9ch1b0,d9ch1b1⟩
                  ·
                    have cg319raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
                    have cg319 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg319raw; omega
                    have cg320raw : 0 ≤ 2 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * u5)) + (1) := by linarith only [r6,r19,r24,r28,d5ch0b1,d9ch0b1]
                    have cg320 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * u5)) := by clear * - cg320raw; omega
                    linarith only [r23,r10,r6,d5ch0b1,r8,d3ch1b0z,cg320,r20,r2,d8ch1b0,r25,r19,d10ch0b0,r4,r0,d1ch1b0,r9,r17,r11,d7ch1b0,d2bz,r14,d6ch1b0,r18,r12,r1,cg319,r13,r26]
                  ·
                    have d9ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d9ch1b0; omega
                    have cg324raw : 0 ≤ 60 * ((-1:ℤ) + R + V + ((-1:ℤ) * bb) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + (4 * u0) + u2 + ((-1:ℤ) * u5) + u8 + ((-6:ℤ) * x)) + (54) := by linarith only [r1,r2,d2bz,r6,d7a,r13,r18,r19,r23,r25,negz,d5ch0b1,d0ch0b0,d8ch1b0,d3ch1b0z,d9ch1b0z]
                    have cg324 : 0 ≤ ((-1:ℤ) + R + V + ((-1:ℤ) * bb) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + (4 * u0) + u2 + ((-1:ℤ) * u5) + u8 + ((-6:ℤ) * x)) := by clear * - cg324raw; omega
                    have cg326raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (11 * g1) + ((-2:ℤ) * k) + m + (20 * u0) + ((-1:ℤ) * u5) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r1,r6,r19,r23,negz,d5ch0b1,d9ch1b0z]
                    have cg326 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (11 * g1) + ((-2:ℤ) * k) + m + (20 * u0) + ((-1:ℤ) * u5) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg326raw; omega
                    have cg331raw : 0 ≤ 132 * (2 + ((-8:ℤ) * R) + ((-5:ℤ) * bb) + ((-1:ℤ) * e2) + (13 * g1) + ((-3:ℤ) * k) + ((-1:ℤ) * kr) + ((-3:ℤ) * m) + (20 * u0) + u2 + ((-1:ℤ) * u5) + u7 + ((-36:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zd) + ((-4:ℤ) * zz)) + (86) := by linarith only [r0,r2,d2bz,r4,r6,r8,r10,d7a,r14,r18,r19,r23,r25,negz,d7ch1b0,d5ch0b1,d0ch0b0,d1ch1b0,d3ch1b0z,d9ch1b0z]
                    have cg331 : 0 ≤ (2 + ((-8:ℤ) * R) + ((-5:ℤ) * bb) + ((-1:ℤ) * e2) + (13 * g1) + ((-3:ℤ) * k) + ((-1:ℤ) * kr) + ((-3:ℤ) * m) + (20 * u0) + u2 + ((-1:ℤ) * u5) + u7 + ((-36:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zd) + ((-4:ℤ) * zz)) := by clear * - cg331raw; omega
                    have cg334raw : 0 ≤ 156 * (2 + ((-1:ℤ) * R) + V + ((-2:ℤ) * e2) + ((-1:ℤ) * g) + g1 + h + ((-2:ℤ) * kr) + ((-3:ℤ) * m) + u2 + ((-1:ℤ) * u5) + u7 + ((-1:ℤ) * x) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (108) := by linarith only [r0,r1,r2,d2bz,r4,r6,r8,r10,d7a,r14,r18,r19,r23,r25,d7ch1b0,d5ch0b1,d0ch0b0,d1ch1b0,d3ch1b0z,d9ch1b0z,cg331]
                    have cg334 : 0 ≤ (2 + ((-1:ℤ) * R) + V + ((-2:ℤ) * e2) + ((-1:ℤ) * g) + g1 + h + ((-2:ℤ) * kr) + ((-3:ℤ) * m) + u2 + ((-1:ℤ) * u5) + u7 + ((-1:ℤ) * x) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg334raw; omega
                    have cg336raw : 0 ≤ 78 * ((-1:ℤ) + (3 * R) + V + ((-3:ℤ) * e2) + ((-3:ℤ) * g) + ((-3:ℤ) * g1) + (2 * h) + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + ((-2:ℤ) * o) + th + u2 + ((-1:ℤ) * u5) + u7 + u8 + ((-1:ℤ) * yy)) + (76) := by linarith only [r0,r1,r2,d2bz,r4,r6,r8,r12,r13,r14,r18,r19,r23,r25,r26,d7ch1b0,d5ch0b1,d0ch0b0,d10ch0b0,d1ch1b0,d3ch1b0z,d9ch1b0z,cg324,cg334]
                    have cg336 : 0 ≤ ((-1:ℤ) + (3 * R) + V + ((-3:ℤ) * e2) + ((-3:ℤ) * g) + ((-3:ℤ) * g1) + (2 * h) + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + ((-2:ℤ) * o) + th + u2 + ((-1:ℤ) * u5) + u7 + u8 + ((-1:ℤ) * yy)) := by clear * - cg336raw; omega
                    have cg337raw : 0 ≤ 78 * ((2 * R) + V + ((-3:ℤ) * e2) + ((-3:ℤ) * g) + ((-2:ℤ) * g1) + (2 * h) + ((-2:ℤ) * kr) + ((-1:ℤ) * m) + ((-2:ℤ) * o) + u2 + ((-2:ℤ) * u5) + u7 + u8 + ((-1:ℤ) * x) + ((-1:ℤ) * yy)) + (74) := by linarith only [r0,r1,r2,d2bz,r4,r6,r8,r12,r13,r14,r18,r19,r23,r25,r26,d7ch1b0,d5ch0b1,d0ch0b0,d10ch0b0,d1ch1b0,d3ch1b0z,d9ch1b0z,cg324,cg334]
                    have cg337 : 0 ≤ ((2 * R) + V + ((-3:ℤ) * e2) + ((-3:ℤ) * g) + ((-2:ℤ) * g1) + (2 * h) + ((-2:ℤ) * kr) + ((-1:ℤ) * m) + ((-2:ℤ) * o) + u2 + ((-2:ℤ) * u5) + u7 + u8 + ((-1:ℤ) * x) + ((-1:ℤ) * yy)) := by clear * - cg337raw; omega
                    have cg344raw : 0 ≤ 60 * (R + (2 * V) + ((-1:ℤ) * bb) + ((-4:ℤ) * e2) + ((-5:ℤ) * g) + (3 * h) + ((-2:ℤ) * kr) + ((-3:ℤ) * m) + ((-3:ℤ) * o) + (2 * th) + (4 * u0) + (2 * u2) + ((-2:ℤ) * u5) + u7 + u8 + ((-5:ℤ) * x) + ((-2:ℤ) * yy) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) + (23) := by linarith only [r1,r2,d2bz,r4,r6,r10,r12,r18,r19,r23,r25,r26,d7ch1b0,d5ch0b1,d0ch0b0,d10ch0b0,d8ch1b0,d3ch1b0z,d9ch1b0z,cg326,cg336,cg337]
                    have cg344 : 0 ≤ (R + (2 * V) + ((-1:ℤ) * bb) + ((-4:ℤ) * e2) + ((-5:ℤ) * g) + (3 * h) + ((-2:ℤ) * kr) + ((-3:ℤ) * m) + ((-3:ℤ) * o) + (2 * th) + (4 * u0) + (2 * u2) + ((-2:ℤ) * u5) + u7 + u8 + ((-5:ℤ) * x) + ((-2:ℤ) * yy) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) := by clear * - cg344raw; omega
                    have cg352raw : 0 ≤ 6 * ((-1:ℤ) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + th + ((-1:ℤ) * u5)) + (4) := by linarith only [r1,d2bz,r6,r19,r25,d5ch0b1,d3ch1b0z,d9ch1b0z]
                    have cg352 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + th + ((-1:ℤ) * u5)) := by clear * - cg352raw; omega
                    linarith only [r12,r18,r8,r23,r19,cg352,d2bz,d1ch1b0,d5ch0b1,r1,r14,d3ch1b0z,d0ch0b0,d7ch1b0,r2,r4,r17,r6,d8ch1b0,r25,d10ch0b0,r0,r26,cg344]
          ·
            linarith only [r2,negz,d10ch1b0,d0ch0b1,d5ch0b1,d5ch0b0z,r10,d1a,r20,r26,r14,d0ch0b0,d1ch1b0,r4,r8,r3,r19,d3ch1b1,r25,r5,d4a,r1,d2bz,r6,r16,r12,r27,r18]
        ·
          have d5ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d5ch1b0; omega
          rcases d10c with d10ch0b0 | d10ch1b0
          ·
            linarith only [d2bz,r14,d1ch1b0,r8,r10,r23,r27,negz,d5ch1b1,r18,r25,r4,d0ch0b1,r26,r19,r1,r6,r12,d10ch0b0,d3ch1b0z,d0ch0b0,r17,r20,r2,d5ch1b0z,d1a]
          ·
            have cg354raw : 0 ≤ 4 * ((-1:ℤ) + ((-3:ℤ) * R) + ((-2:ℤ) * bb) + (5 * g1) + ((-1:ℤ) * kr) + (10 * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * u5) + ((-16:ℤ) * x) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) + (3) := by linarith only [r6,d5ch1b0z,r15,r18,r23,r27,negz,d5ch1b1]
            have cg354 : 0 ≤ ((-1:ℤ) + ((-3:ℤ) * R) + ((-2:ℤ) * bb) + (5 * g1) + ((-1:ℤ) * kr) + (10 * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * u5) + ((-16:ℤ) * x) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) := by clear * - cg354raw; omega
            have cg357raw : 0 ≤ 12 * ((-1:ℤ) + ((-4:ℤ) * R) + a + ((-3:ℤ) * bb) + ((-2:ℤ) * e2) + (8 * g1) + h + ((-1:ℤ) * k) + ((-1:ℤ) * o) + (13 * u0) + ((-1:ℤ) * u10) + ((-1:ℤ) * u5) + ((-21:ℤ) * x) + yd + ((-1:ℤ) * yy) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) + (8) := by linarith only [d2bz,r4,r6,r8,r10,r12,r15,r16,r19,r20,r23,r25,d10b,r26,r27,negz,d5ch1b1,d0ch0b1]
            have cg357 : 0 ≤ ((-1:ℤ) + ((-4:ℤ) * R) + a + ((-3:ℤ) * bb) + ((-2:ℤ) * e2) + (8 * g1) + h + ((-1:ℤ) * k) + ((-1:ℤ) * o) + (13 * u0) + ((-1:ℤ) * u10) + ((-1:ℤ) * u5) + ((-21:ℤ) * x) + yd + ((-1:ℤ) * yy) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) := by clear * - cg357raw; omega
            have cg358raw : 0 ≤ 8 * ((-1:ℤ) + P + ((-1:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-1:ℤ) * e2) + ((-2:ℤ) * g) + (2 * g1) + h + k + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + (5 * u0) + u2 + u3 + ((-2:ℤ) * u5) + ((-1:ℤ) * wp) + ((-8:ℤ) * x) + ((-1:ℤ) * yy)) + (6) := by linarith only [r1,d2bz,d4a,r3,r4,r5,r6,r10,d5ch1b0z,r15,r16,r18,r19,r20,r23,d5ch1b1,d3ch1b1,cg354]
            have cg358 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + a + ((-1:ℤ) * bb) + ((-1:ℤ) * e2) + ((-2:ℤ) * g) + (2 * g1) + h + k + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + (5 * u0) + u2 + u3 + ((-2:ℤ) * u5) + ((-1:ℤ) * wp) + ((-8:ℤ) * x) + ((-1:ℤ) * yy)) := by clear * - cg358raw; omega
            have cg359raw : 0 ≤ 8 * (a + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + h + k + ((-1:ℤ) * kr) + ((-1:ℤ) * o) + u3 + ((-1:ℤ) * u4) + ((-1:ℤ) * u5) + ((-1:ℤ) * yy)) + (4) := by linarith only [r1,d2bz,d4a,r4,r6,r10,r15,r16,r18,r19,r20,d5ch1b1,d3ch1b1]
            have cg359 : 0 ≤ (a + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + h + k + ((-1:ℤ) * kr) + ((-1:ℤ) * o) + u3 + ((-1:ℤ) * u4) + ((-1:ℤ) * u5) + ((-1:ℤ) * yy)) := by clear * - cg359raw; omega
            have cg364raw : 0 ≤ 24 * ((-1:ℤ) + P + ((-1:ℤ) * R) + a + ((-2:ℤ) * e2) + ((-2:ℤ) * g) + (2 * g1) + (2 * h) + k + ((-1:ℤ) * kr) + ((-2:ℤ) * o) + (3 * u0) + ((-1:ℤ) * u10) + u3 + ((-2:ℤ) * u5) + ((-1:ℤ) * wp) + ((-6:ℤ) * x) + yd + ((-1:ℤ) * yy)) + (12) := by linarith only [r1,d2bz,r4,r5,r6,r8,r15,r18,r19,r20,r23,r25,d10b,r26,r27,d5ch1b1,d3ch1b1,d0ch0b1,cg354,cg358]
            have cg364 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + a + ((-2:ℤ) * e2) + ((-2:ℤ) * g) + (2 * g1) + (2 * h) + k + ((-1:ℤ) * kr) + ((-2:ℤ) * o) + (3 * u0) + ((-1:ℤ) * u10) + u3 + ((-2:ℤ) * u5) + ((-1:ℤ) * wp) + ((-6:ℤ) * x) + yd + ((-1:ℤ) * yy)) := by clear * - cg364raw; omega
            have cg366raw : 0 ≤ 28 * ((-1:ℤ) + P + ((-1:ℤ) * R) + V + (2 * a) + bb + ((-3:ℤ) * e2) + ((-2:ℤ) * g) + (3 * g1) + (3 * h) + k + ((-1:ℤ) * kr) + ((-2:ℤ) * o) + sc + (6 * u0) + ((-1:ℤ) * u1) + ((-2:ℤ) * u10) + u2 + u3 + ((-3:ℤ) * u5) + ((-1:ℤ) * wp) + ((-5:ℤ) * x) + (2 * yd) + ((-2:ℤ) * yy) + zz) + (16) := by linarith only [d1b,r0,r1,r2,d2bz,r4,r5,r6,r10,r12,r14,r15,r16,r19,r20,r25,d10b,r26,r27,d5ch1b1,d3ch1b1,cg364]
            have cg366 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + V + (2 * a) + bb + ((-3:ℤ) * e2) + ((-2:ℤ) * g) + (3 * g1) + (3 * h) + k + ((-1:ℤ) * kr) + ((-2:ℤ) * o) + sc + (6 * u0) + ((-1:ℤ) * u1) + ((-2:ℤ) * u10) + u2 + u3 + ((-3:ℤ) * u5) + ((-1:ℤ) * wp) + ((-5:ℤ) * x) + (2 * yd) + ((-2:ℤ) * yy) + zz) := by clear * - cg366raw; omega
            have cg368raw : 0 ≤ 28 * (P + ((-1:ℤ) * R) + V + a + bb + ((-3:ℤ) * e2) + ((-2:ℤ) * g) + (3 * g1) + (2 * h) + k + ((-1:ℤ) * kr) + ((-1:ℤ) * o) + sc + (4 * u0) + ((-1:ℤ) * u1) + ((-2:ℤ) * u10) + ((-1:ℤ) * u2) + u3 + ((-2:ℤ) * u5) + ((-1:ℤ) * wp) + ((-3:ℤ) * x) + (2 * yd) + ((-1:ℤ) * yy)) + (20) := by linarith only [d1b,r0,r1,r2,d2bz,r4,r5,r6,r10,r12,r14,r15,r16,r19,r20,r25,d10b,r26,r27,d5ch1b1,d3ch1b1,cg364]
            have cg368 : 0 ≤ (P + ((-1:ℤ) * R) + V + a + bb + ((-3:ℤ) * e2) + ((-2:ℤ) * g) + (3 * g1) + (2 * h) + k + ((-1:ℤ) * kr) + ((-1:ℤ) * o) + sc + (4 * u0) + ((-1:ℤ) * u1) + ((-2:ℤ) * u10) + ((-1:ℤ) * u2) + u3 + ((-2:ℤ) * u5) + ((-1:ℤ) * wp) + ((-3:ℤ) * x) + (2 * yd) + ((-1:ℤ) * yy)) := by clear * - cg368raw; omega
            have cg369raw : 0 ≤ 28 * (2 + P + ((-1:ℤ) * R) + V + a + bb + ((-2:ℤ) * e2) + ((-2:ℤ) * g) + (2 * g1) + (2 * h) + ((-1:ℤ) * kr) + ((-2:ℤ) * o) + sc + u0 + ((-1:ℤ) * u1) + ((-1:ℤ) * u10) + u3 + ((-1:ℤ) * u5) + ((-2:ℤ) * wp) + x + yd + ((-1:ℤ) * yy)) + (12) := by linarith only [d1b,r0,r1,r2,d2bz,r4,r5,r6,r10,r12,r14,r15,r16,r19,r20,r25,d10b,r26,r27,d5ch1b1,d3ch1b1,cg364]
            have cg369 : 0 ≤ (2 + P + ((-1:ℤ) * R) + V + a + bb + ((-2:ℤ) * e2) + ((-2:ℤ) * g) + (2 * g1) + (2 * h) + ((-1:ℤ) * kr) + ((-2:ℤ) * o) + sc + u0 + ((-1:ℤ) * u1) + ((-1:ℤ) * u10) + u3 + ((-1:ℤ) * u5) + ((-2:ℤ) * wp) + x + yd + ((-1:ℤ) * yy)) := by clear * - cg369raw; omega
            have cg370raw : 0 ≤ 2 * ((-1:ℤ) + P + ((-1:ℤ) * R) + V + (2 * a) + bb + ((-4:ℤ) * e2) + ((-2:ℤ) * g) + (3 * g1) + (3 * h) + k + ((-1:ℤ) * kr) + ((-2:ℤ) * o) + sc + (5 * u0) + ((-1:ℤ) * u1) + ((-2:ℤ) * u10) + u2 + u3 + ((-3:ℤ) * u5) + ((-1:ℤ) * wp) + ((-4:ℤ) * x) + (2 * yd) + ((-2:ℤ) * yy)) + (1) := by linarith only [d2bz,r4,r19,r20,d5ch1b1,cg366,cg368]
            have cg370 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + V + (2 * a) + bb + ((-4:ℤ) * e2) + ((-2:ℤ) * g) + (3 * g1) + (3 * h) + k + ((-1:ℤ) * kr) + ((-2:ℤ) * o) + sc + (5 * u0) + ((-1:ℤ) * u1) + ((-2:ℤ) * u10) + u2 + u3 + ((-3:ℤ) * u5) + ((-1:ℤ) * wp) + ((-4:ℤ) * x) + (2 * yd) + ((-2:ℤ) * yy)) := by clear * - cg370raw; omega
            have cg378raw : 0 ≤ 42 * (P + ((-2:ℤ) * R) + V + (2 * a) + ((-4:ℤ) * e2) + ((-2:ℤ) * g) + (5 * g1) + (3 * h) + k + ((-2:ℤ) * kr) + ((-3:ℤ) * o) + sc + (5 * u0) + ((-1:ℤ) * u1) + ((-2:ℤ) * u10) + ((-1:ℤ) * u2) + u3 + ((-2:ℤ) * u5) + ((-2:ℤ) * wp) + ((-6:ℤ) * x) + (3 * yd) + ((-2:ℤ) * yy) + ((-1:ℤ) * zz)) + (40) := by linarith only [d1b,r1,d2bz,r4,r5,r6,r8,r12,r15,r18,r19,r20,r23,d10b,d5ch1b1,d3ch1b1,d0ch0b1,cg357,cg368,cg369]
            have cg378 : 0 ≤ (P + ((-2:ℤ) * R) + V + (2 * a) + ((-4:ℤ) * e2) + ((-2:ℤ) * g) + (5 * g1) + (3 * h) + k + ((-2:ℤ) * kr) + ((-3:ℤ) * o) + sc + (5 * u0) + ((-1:ℤ) * u1) + ((-2:ℤ) * u10) + ((-1:ℤ) * u2) + u3 + ((-2:ℤ) * u5) + ((-2:ℤ) * wp) + ((-6:ℤ) * x) + (3 * yd) + ((-2:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg378raw; omega
            have cg379raw : 0 ≤ 160 * (2 + P + ((-4:ℤ) * R) + (2 * V) + (3 * a) + ((-1:ℤ) * bb) + ((-4:ℤ) * e2) + ((-4:ℤ) * g) + (9 * g1) + (5 * h) + ((-3:ℤ) * kr) + ((-5:ℤ) * o) + (2 * sc) + (13 * u0) + ((-2:ℤ) * u1) + ((-2:ℤ) * u10) + (2 * u2) + (3 * u3) + ((-2:ℤ) * u4) + ((-3:ℤ) * u5) + ((-2:ℤ) * wp) + ((-14:ℤ) * x) + (3 * yd) + ((-3:ℤ) * yy) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) + (126) := by linarith only [d1b,r0,r1,r2,d2bz,d4a,r3,r4,r5,r6,r8,r12,r14,r18,r19,r20,r25,d10b,r26,negz,d5ch1b1,d3ch1b1,d0ch0b1,cg359,cg370,cg378]
            have cg379 : 0 ≤ (2 + P + ((-4:ℤ) * R) + (2 * V) + (3 * a) + ((-1:ℤ) * bb) + ((-4:ℤ) * e2) + ((-4:ℤ) * g) + (9 * g1) + (5 * h) + ((-3:ℤ) * kr) + ((-5:ℤ) * o) + (2 * sc) + (13 * u0) + ((-2:ℤ) * u1) + ((-2:ℤ) * u10) + (2 * u2) + (3 * u3) + ((-2:ℤ) * u4) + ((-3:ℤ) * u5) + ((-2:ℤ) * wp) + ((-14:ℤ) * x) + (3 * yd) + ((-3:ℤ) * yy) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) := by clear * - cg379raw; omega
            have cg383raw : 0 ≤ 32 * ((-1:ℤ) + P + ((-1:ℤ) * R) + (2 * V) + (3 * a) + bb + ((-5:ℤ) * e2) + ((-3:ℤ) * g) + (4 * g1) + (5 * h) + (2 * k) + ((-3:ℤ) * kr) + ((-3:ℤ) * o) + (2 * sc) + (8 * u0) + ((-2:ℤ) * u1) + ((-2:ℤ) * u10) + (2 * u2) + (2 * u3) + ((-1:ℤ) * u4) + ((-5:ℤ) * u5) + ((-1:ℤ) * wp) + ((-4:ℤ) * x) + (3 * yd) + ((-3:ℤ) * yy) + zz) + (30) := by linarith only [d1b,r0,r1,r2,d2bz,d4a,r3,r4,r6,r8,r12,r14,r18,r19,r20,r25,d10b,r26,d5ch1b1,d3ch1b1,d0ch0b1,cg359,cg370,cg378]
            have cg383 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + (2 * V) + (3 * a) + bb + ((-5:ℤ) * e2) + ((-3:ℤ) * g) + (4 * g1) + (5 * h) + (2 * k) + ((-3:ℤ) * kr) + ((-3:ℤ) * o) + (2 * sc) + (8 * u0) + ((-2:ℤ) * u1) + ((-2:ℤ) * u10) + (2 * u2) + (2 * u3) + ((-1:ℤ) * u4) + ((-5:ℤ) * u5) + ((-1:ℤ) * wp) + ((-4:ℤ) * x) + (3 * yd) + ((-3:ℤ) * yy) + zz) := by clear * - cg383raw; omega
            have cg387raw : 0 ≤ 108 * ((2 * P) + ((-5:ℤ) * R) + (2 * V) + (4 * a) + ((-2:ℤ) * bb) + ((-7:ℤ) * e2) + ((-4:ℤ) * g) + (12 * g1) + (6 * h) + k + ((-4:ℤ) * kr) + ((-6:ℤ) * o) + (2 * sc) + (17 * u0) + ((-2:ℤ) * u1) + ((-3:ℤ) * u10) + u2 + (3 * u3) + ((-2:ℤ) * u4) + ((-5:ℤ) * u5) + ((-4:ℤ) * wp) + ((-21:ℤ) * x) + (5 * yd) + ((-4:ℤ) * yy) + ((-1:ℤ) * zz)) + (90) := by linarith only [d1b,r1,d2bz,d4a,r3,r4,r5,r6,r8,r12,r18,r19,r20,r23,r25,d10b,r26,d5ch1b1,d3ch1b1,d0ch0b1,cg357,cg359,cg378,cg379]
            have cg387 : 0 ≤ ((2 * P) + ((-5:ℤ) * R) + (2 * V) + (4 * a) + ((-2:ℤ) * bb) + ((-7:ℤ) * e2) + ((-4:ℤ) * g) + (12 * g1) + (6 * h) + k + ((-4:ℤ) * kr) + ((-6:ℤ) * o) + (2 * sc) + (17 * u0) + ((-2:ℤ) * u1) + ((-3:ℤ) * u10) + u2 + (3 * u3) + ((-2:ℤ) * u4) + ((-5:ℤ) * u5) + ((-4:ℤ) * wp) + ((-21:ℤ) * x) + (5 * yd) + ((-4:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg387raw; omega
            linarith only [d5ch1b1,r16,d2bz,r3,r25,r8,r10,r20,d4a,d0ch0b1,d3ch1b1,d10ch1b0,r18,r1,r26,r6,cg383,cg387,r12,r5,d1ch1b0,r19,r4]
  ·
    have d0ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d0ch1b0; omega
    rcases d1c with d1ch0b0 | d1ch1b0
    ·
      rcases d3c with ⟨d3ch0b0,d3ch0b1⟩ | ⟨d3ch1b0,d3ch1b1⟩
      ·
        rcases d5c with ⟨d5ch0b0,d5ch0b1⟩ | ⟨d5ch1b0,d5ch1b1⟩
        ·
          have d5ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d5ch0b0; omega
          rcases d8c with d8ch0b0 | d8ch1b0
          ·
            have cg391raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
            have cg391 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg391raw; omega
            have cg394raw : 0 ≤ 4 * ((-1:ℤ) + k + ((-1:ℤ) * kr) + x) + (2) := by linarith only [r2,d2bz,r15,r18,r20,d0ch1b0z]
            have cg394 : 0 ≤ ((-1:ℤ) + k + ((-1:ℤ) * kr) + x) := by clear * - cg394raw; omega
            linarith only [r15,r6,r0,cg394,r2,d2bz,d5ch0b1,d1ch0b0,d8ch0b0,r18,r20,r23,r16,r14,r13,d5ch0b0z,cg391]
          ·
            rcases d7c with d7ch0b0 | d7ch1b0
            ·
              linarith only [r14,d8ch1b0,r23,d0ch1b0z,r18,d5ch0b0z,r2,d2bz,r0,d1ch0b0,r22,d7ch0b0,d5ch0b1,r15,r16,negz,r13,r6]
            ·
              have cg396raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
              have cg396 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg396raw; omega
              have cg397raw : 0 ≤ 4 * ((-1:ℤ) + k + ((-1:ℤ) * kr) + x) + (2) := by linarith only [r2,d2bz,r15,r18,r20,d0ch1b0z]
              have cg397 : 0 ≤ ((-1:ℤ) + k + ((-1:ℤ) * kr) + x) := by clear * - cg397raw; omega
              have cg398raw : 0 ≤ 4 * ((-1:ℤ) + k + ((-2:ℤ) * kr) + x) + (2) := by linarith only [r2,d2bz,r15,r18,r20,d0ch1b0z]
              have cg398 : 0 ≤ ((-1:ℤ) + k + ((-2:ℤ) * kr) + x) := by clear * - cg398raw; omega
              linarith only [r15,r18,cg398,r6,cg396,r14,r13,d8ch1b0,cg397,r16,d1ch0b0,d5ch0b1,d7ch1b0,r23,r25,r2,d5ch0b0z,r0,d2bz]
        ·
          have d5ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d5ch1b0; omega
          rcases d8c with d8ch0b0 | d8ch1b0
          ·
            have cg399raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
            have cg399 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg399raw; omega
            have cg400raw : 0 ≤ 4 * ((-1:ℤ) + k + ((-1:ℤ) * kr) + ((-1:ℤ) * u2) + x) + (2) := by linarith only [r2,d2bz,r15,r18,r20,d0ch1b0z]
            have cg400 : 0 ≤ ((-1:ℤ) + k + ((-1:ℤ) * kr) + ((-1:ℤ) * u2) + x) := by clear * - cg400raw; omega
            have cg402raw : 0 ≤ 28 * (1 + ((-2:ℤ) * R) + ((-1:ℤ) * V) + a + ((-3:ℤ) * bb) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (7 * g1) + h + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + ((-1:ℤ) * o) + (2 * sc) + (16 * u0) + ((-1:ℤ) * u1) + ((-1:ℤ) * u5) + u8 + ((-27:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) + (10) := by linarith only [d1a,r0,r1,d2bz,r4,r6,r10,d8a,r13,r14,r15,r18,r19,r20,r22,r23,d5ch1b1,d3ch0b0,cg399,cg400]
            have cg402 : 0 ≤ (1 + ((-2:ℤ) * R) + ((-1:ℤ) * V) + a + ((-3:ℤ) * bb) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (7 * g1) + h + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + ((-1:ℤ) * o) + (2 * sc) + (16 * u0) + ((-1:ℤ) * u1) + ((-1:ℤ) * u5) + u8 + ((-27:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) := by clear * - cg402raw; omega
            linarith only [r17,r20,r6,d1ch0b0,r12,cg402,d4a,cg400,r4,r2,r5,r14,r19,r18,d3ch0b1,cg399,r15,d8ch0b0,r22,r0,r3,d5ch1b1,r13,d2bz,r23]
          ·
            rcases d7c with d7ch0b0 | d7ch1b0
            ·
              linarith only [r23,r14,r15,r13,d8a,r18,d2bz,r2,negz,r16,d5ch1b0z,r6,d0ch1b0z,d7ch0b0,d5ch1b1,r22,d8ch1b0]
            ·
              have cg406raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
              have cg406 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg406raw; omega
              have cg408raw : 0 ≤ 12 * ((-1:ℤ) + ((-1:ℤ) * g) + h + k + ((-2:ℤ) * kr) + ((-1:ℤ) * m) + ((-1:ℤ) * o) + u2 + u8 + x + ((-1:ℤ) * yy)) + (6) := by linarith only [r1,r2,d2bz,r4,r10,d8a,r15,r16,r18,d8ch1b0,d0ch1b0z,d3ch0b0,d7ch1b0]
              have cg408 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * g) + h + k + ((-2:ℤ) * kr) + ((-1:ℤ) * m) + ((-1:ℤ) * o) + u2 + u8 + x + ((-1:ℤ) * yy)) := by clear * - cg408raw; omega
              have cg409raw : 0 ≤ 12 * ((-1:ℤ) + (2 * h) + k + ((-2:ℤ) * kr) + ((-2:ℤ) * m) + ((-2:ℤ) * o) + u8 + x + ((-1:ℤ) * yy)) + (6) := by linarith only [r1,r2,d2bz,r4,r10,d8a,r15,r16,r17,r18,d8ch1b0,d0ch1b0z,d3ch0b0,d7ch1b0]
              have cg409 : 0 ≤ ((-1:ℤ) + (2 * h) + k + ((-2:ℤ) * kr) + ((-2:ℤ) * m) + ((-2:ℤ) * o) + u8 + x + ((-1:ℤ) * yy)) := by clear * - cg409raw; omega
              linarith only [r2,d2bz,d3ch0b0,r17,d7ch1b0,r22,r4,r1,cg409,d5ch1b0z,r15,d5ch1b1,r18,d8ch1b0,r10,r6,cg406,r13,r23,r14,cg408]
      ·
        rcases d5c with ⟨d5ch0b0,d5ch0b1⟩ | ⟨d5ch1b0,d5ch1b1⟩
        ·
          have d5ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d5ch0b0; omega
          rcases d8c with d8ch0b0 | d8ch1b0
          ·
            have cg410raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
            have cg410 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg410raw; omega
            have cg413raw : 0 ≤ 68 * (1 + ((-3:ℤ) * R) + ((-1:ℤ) * a) + ((-3:ℤ) * bb) + (6 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + ((-1:ℤ) * sc) + (12 * u0) + ((-1:ℤ) * u5) + u8 + ((-21:ℤ) * x) + ((-2:ℤ) * zd) + ((-2:ℤ) * zz)) + (66) := by linarith only [r0,r2,d8ch0b0,d2bz,r6,r13,r14,r15,r18,r20,r22,d5ch0b0z,d5ch0b1,d0ch1b0z,d1ch0b0,cg410]
            have cg413 : 0 ≤ (1 + ((-3:ℤ) * R) + ((-1:ℤ) * a) + ((-3:ℤ) * bb) + (6 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + ((-1:ℤ) * sc) + (12 * u0) + ((-1:ℤ) * u5) + u8 + ((-21:ℤ) * x) + ((-2:ℤ) * zd) + ((-2:ℤ) * zz)) := by clear * - cg413raw; omega
            have cg420raw : 0 ≤ 12 * ((-1:ℤ) + k + ((-2:ℤ) * kr) + u2 + x) + (6) := by linarith only [r2,d2bz,r15,r18,r20,d0ch1b0z]
            have cg420 : 0 ≤ ((-1:ℤ) + k + ((-2:ℤ) * kr) + u2 + x) := by clear * - cg420raw; omega
            linarith only [d8ch0b0,d5ch0b1,d1ch0b0,r13,r0,r15,r18,d2bz,cg413,r20,r22,r14,cg420,r23,d5ch0b0z,r2,r6]
          ·
            rcases d7c with d7ch0b0 | d7ch1b0
            ·
              linarith only [d5ch0b1,r23,r13,r6,r16,r14,d7ch0b0,r18,negz,r2,r22,r0,d5ch0b0z,d1ch0b0,d8ch1b0,d0ch1b0z,r15,d2bz]
            ·
              have cg422raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
              have cg422 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg422raw; omega
              have cg423raw : 0 ≤ 4 * ((-1:ℤ) + k + ((-2:ℤ) * kr) + x) + (2) := by linarith only [r2,d2bz,r15,r18,r20,d0ch1b0z]
              have cg423 : 0 ≤ ((-1:ℤ) + k + ((-2:ℤ) * kr) + x) := by clear * - cg423raw; omega
              linarith only [d2bz,r6,d8ch1b0,r18,d1ch0b0,d5ch0b0z,d5ch0b1,r2,d7ch1b0,r25,r20,r13,cg423,cg422,r14,r16,r15,r0,r23]
        ·
          have d5ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d5ch1b0; omega
          rcases d8c with d8ch0b0 | d8ch1b0
          ·
            have cg425raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
            have cg425 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg425raw; omega
            have cg426raw : 0 ≤ 4 * ((-1:ℤ) + k + ((-2:ℤ) * kr) + x) + (2) := by linarith only [r2,d2bz,r15,r18,r20,d0ch1b0z]
            have cg426 : 0 ≤ ((-1:ℤ) + k + ((-2:ℤ) * kr) + x) := by clear * - cg426raw; omega
            have cg428raw : 0 ≤ 14 * (((-4:ℤ) * R) + ((-1:ℤ) * V) + ((-3:ℤ) * bb) + (9 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + (2 * sc) + (16 * u0) + ((-1:ℤ) * u1) + ((-1:ℤ) * u2) + ((-1:ℤ) * u5) + u8 + ((-27:ℤ) * x) + ((-2:ℤ) * zz)) + (12) := by linarith only [d1a,r0,d2bz,r6,d8a,r13,r14,r15,r18,r20,r22,r23,d5ch1b1,cg425,cg426]
            have cg428 : 0 ≤ (((-4:ℤ) * R) + ((-1:ℤ) * V) + ((-3:ℤ) * bb) + (9 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + (2 * sc) + (16 * u0) + ((-1:ℤ) * u1) + ((-1:ℤ) * u2) + ((-1:ℤ) * u5) + u8 + ((-27:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg428raw; omega
            have cg429raw : 0 ≤ 14 * (2 + ((-1:ℤ) * R) + ((-1:ℤ) * V) + ((-1:ℤ) * bb) + (4 * g1) + ((-2:ℤ) * kr) + sc + (8 * u0) + ((-1:ℤ) * u1) + ((-1:ℤ) * u5) + u8 + ((-16:ℤ) * x) + ((-1:ℤ) * zz)) + (10) := by linarith only [d1a,r0,d2bz,r6,d8a,r13,r14,r15,r18,r20,r22,r23,d5ch1b1,cg425,cg426]
            have cg429 : 0 ≤ (2 + ((-1:ℤ) * R) + ((-1:ℤ) * V) + ((-1:ℤ) * bb) + (4 * g1) + ((-2:ℤ) * kr) + sc + (8 * u0) + ((-1:ℤ) * u1) + ((-1:ℤ) * u5) + u8 + ((-16:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg429raw; omega
            have cg430raw : 0 ≤ 14 * (4 + (2 * R) + ((-1:ℤ) * V) + bb + ((-1:ℤ) * g1) + ((-1:ℤ) * kr) + ((-1:ℤ) * u1) + u2 + ((-1:ℤ) * u5) + u8 + ((-5:ℤ) * x)) + (8) := by linarith only [d1a,r0,d2bz,r6,d8a,r13,r14,r15,r18,r20,r22,r23,d5ch1b1,cg425,cg426]
            have cg430 : 0 ≤ (4 + (2 * R) + ((-1:ℤ) * V) + bb + ((-1:ℤ) * g1) + ((-1:ℤ) * kr) + ((-1:ℤ) * u1) + u2 + ((-1:ℤ) * u5) + u8 + ((-5:ℤ) * x)) := by clear * - cg430raw; omega
            have cg432raw : 0 ≤ 20 * (2 + P + R + ((-1:ℤ) * V) + ((-1:ℤ) * a) + ((-1:ℤ) * bb) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (4 * g1) + h + k + ((-4:ℤ) * kr) + ((-2:ℤ) * m) + (3 * sc) + (12 * u0) + ((-2:ℤ) * u1) + u3 + ((-1:ℤ) * u4) + ((-2:ℤ) * u5) + (3 * u8) + ((-1:ℤ) * wp) + ((-18:ℤ) * x) + zd) + (10) := by linarith only [d1a,r0,r1,r2,d2bz,d4a,r3,r5,r6,r12,d7b,d8a,d8b,r13,r14,r15,r18,r19,r20,r23,d5ch1b1,d3ch1b1,cg426,cg428]
            have cg432 : 0 ≤ (2 + P + R + ((-1:ℤ) * V) + ((-1:ℤ) * a) + ((-1:ℤ) * bb) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (4 * g1) + h + k + ((-4:ℤ) * kr) + ((-2:ℤ) * m) + (3 * sc) + (12 * u0) + ((-2:ℤ) * u1) + u3 + ((-1:ℤ) * u4) + ((-2:ℤ) * u5) + (3 * u8) + ((-1:ℤ) * wp) + ((-18:ℤ) * x) + zd) := by clear * - cg432raw; omega
            linarith only [cg429,r5,d5ch1b1,d8ch0b0,d3ch1b1,cg432,r1,d1ch0b0,r12,cg426,r18,r13,r15,cg430,r3,r0,r23,r14,r20,r6,d2bz,r2,r19]
          ·
            rcases d7c with d7ch0b0 | d7ch1b0
            ·
              linarith only [d0ch1b0z,negz,d2bz,r22,r16,d5ch1b1,r6,r2,r13,d8a,r23,r14,r18,r15,d8ch1b0,d5ch1b0z,d7ch0b0]
            ·
              have cg435raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
              have cg435 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg435raw; omega
              have cg436raw : 0 ≤ 4 * ((-1:ℤ) + k + ((-2:ℤ) * kr) + x) + (2) := by linarith only [r2,d2bz,r15,r18,r20,d0ch1b0z]
              have cg436 : 0 ≤ ((-1:ℤ) + k + ((-2:ℤ) * kr) + x) := by clear * - cg436raw; omega
              have cg441raw : 0 ≤ 14 * (((-4:ℤ) * R) + ((-1:ℤ) * a) + ((-3:ℤ) * bb) + (7 * g1) + h + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + (12 * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * u5) + u8 + ((-21:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) + (12) := by linarith only [r0,d2bz,r6,d7ch1b0,r13,r14,r15,r18,r20,r22,r23,r25,d8ch1b0,d5ch1b1,d1ch0b0,cg435,cg436]
              have cg441 : 0 ≤ (((-4:ℤ) * R) + ((-1:ℤ) * a) + ((-3:ℤ) * bb) + (7 * g1) + h + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + (12 * u0) + ((-1:ℤ) * u2) + ((-1:ℤ) * u5) + u8 + ((-21:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) := by clear * - cg441raw; omega
              have cg442raw : 0 ≤ 20 * (2 + P + R + V + ((-2:ℤ) * a) + ((-1:ℤ) * bb) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (2 * h) + k + ((-4:ℤ) * kr) + ((-2:ℤ) * m) + ((-1:ℤ) * sc) + (4 * u0) + u3 + ((-1:ℤ) * u4) + ((-2:ℤ) * u5) + (2 * u8) + ((-1:ℤ) * wp) + ((-6:ℤ) * x) + ((-1:ℤ) * zd)) + (10) := by linarith only [r0,r1,r2,d2bz,d4a,r3,r5,r6,d7ch1b0,r12,r13,r14,r15,r18,r19,r20,r23,r25,d8ch1b0,d5ch1b1,d3ch1b1,d1ch0b0,cg436,cg441]
              have cg442 : 0 ≤ (2 + P + R + V + ((-2:ℤ) * a) + ((-1:ℤ) * bb) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (2 * h) + k + ((-4:ℤ) * kr) + ((-2:ℤ) * m) + ((-1:ℤ) * sc) + (4 * u0) + u3 + ((-1:ℤ) * u4) + ((-2:ℤ) * u5) + (2 * u8) + ((-1:ℤ) * wp) + ((-6:ℤ) * x) + ((-1:ℤ) * zd)) := by clear * - cg442raw; omega
              have cg444raw : 0 ≤ 20 * (P + ((-1:ℤ) * R) + V + ((-1:ℤ) * a) + ((-1:ℤ) * bb) + ((-3:ℤ) * e2) + ((-2:ℤ) * g) + (2 * g1) + (2 * h) + ((-2:ℤ) * kr) + ((-1:ℤ) * m) + (4 * u0) + u3 + ((-1:ℤ) * u5) + u8 + ((-2:ℤ) * wp) + ((-5:ℤ) * x) + ((-1:ℤ) * zz)) + (10) := by linarith only [r0,r1,r2,d2bz,d4a,r3,r5,r6,d7ch1b0,r12,r13,r14,r15,r18,r19,r20,r23,r25,d8ch1b0,d5ch1b1,d3ch1b1,d1ch0b0,cg436,cg441]
              have cg444 : 0 ≤ (P + ((-1:ℤ) * R) + V + ((-1:ℤ) * a) + ((-1:ℤ) * bb) + ((-3:ℤ) * e2) + ((-2:ℤ) * g) + (2 * g1) + (2 * h) + ((-2:ℤ) * kr) + ((-1:ℤ) * m) + (4 * u0) + u3 + ((-1:ℤ) * u5) + u8 + ((-2:ℤ) * wp) + ((-5:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg444raw; omega
              linarith only [r0,r25,d8ch1b0,r19,r2,d2bz,r13,r20,r1,r18,cg444,d5ch1b1,r15,r12,r5,r23,cg436,d1ch0b0,cg442,r6,d7ch1b0,r3,r14,r22,d3ch1b1]
    ·
      rcases d3c with ⟨d3ch0b0,d3ch0b1⟩ | ⟨d3ch1b0,d3ch1b1⟩
      ·
        rcases d5c with ⟨d5ch0b0,d5ch0b1⟩ | ⟨d5ch1b0,d5ch1b1⟩
        ·
          have d5ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d5ch0b0; omega
          rcases d8c with d8ch0b0 | d8ch1b0
          ·
            rcases d10c with d10ch0b0 | d10ch1b0
            ·
              have cg445raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
              have cg445 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg445raw; omega
              have cg446raw : 0 ≤ 4 * ((-1:ℤ) + k + ((-2:ℤ) * kr) + x) + (2) := by linarith only [r2,d2bz,r15,r18,r20,d0ch1b0z]
              have cg446 : 0 ≤ ((-1:ℤ) + k + ((-2:ℤ) * kr) + x) := by clear * - cg446raw; omega
              linarith only [r1,cg445,r13,r10,r4,r23,r15,d3ch0b0,d2bz,d8ch0b0,d1ch1b0,r26,d10ch0b0,r20,r2,d5ch0b1,r0,cg446,r6,r14,r8,r17,r12,r19,r18]
            ·
              have cg449raw : 0 ≤ 132 * (1 + ((-8:ℤ) * R) + ((-8:ℤ) * bb) + ((-2:ℤ) * e2) + ((-1:ℤ) * g) + (16 * g1) + h + ((-3:ℤ) * k) + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + (32 * u0) + ((-1:ℤ) * u10) + u2 + ((-1:ℤ) * u5) + u8 + ((-52:ℤ) * x) + ((-1:ℤ) * yy) + ((-4:ℤ) * zd) + ((-5:ℤ) * zz)) + (124) := by linarith only [r0,r1,r2,d2bz,r4,r6,r8,r10,r12,r13,r14,r15,r17,r18,r19,r20,d10a,r26,negz,d3ch0b0,d5ch0b0z,d10ch1b0,d8ch0b0,d5ch0b1,d1ch1b0]
              have cg449 : 0 ≤ (1 + ((-8:ℤ) * R) + ((-8:ℤ) * bb) + ((-2:ℤ) * e2) + ((-1:ℤ) * g) + (16 * g1) + h + ((-3:ℤ) * k) + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + (32 * u0) + ((-1:ℤ) * u10) + u2 + ((-1:ℤ) * u5) + u8 + ((-52:ℤ) * x) + ((-1:ℤ) * yy) + ((-4:ℤ) * zd) + ((-5:ℤ) * zz)) := by clear * - cg449raw; omega
              have cg452raw : 0 ≤ 8 * ((-1:ℤ) + R + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * g1) + h + k + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + u2 + u8 + x + ((-1:ℤ) * yy)) + (4) := by linarith only [r1,r2,d2bz,r4,r8,r10,r12,r13,r15,r16,r17,r18,r19,r20,r26,d3ch0b0,d5ch0b0z,d0ch1b0z,d10ch1b0,d8ch0b0]
              have cg452 : 0 ≤ ((-1:ℤ) + R + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * g1) + h + k + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + u2 + u8 + x + ((-1:ℤ) * yy)) := by clear * - cg452raw; omega
              linarith only [r14,cg452,d10a,d2bz,d5ch0b1,cg449,d0ch1b0z,d10ch1b0,r12,r17,r15,r0,r6,d8ch0b0,d5ch0b0z,r20,r18,r19,r26,r2,r8,d1ch1b0,r4]
          ·
            rcases d7c with d7ch0b0 | d7ch1b0
            ·
              linarith only [r23,r16,d2bz,r13,r0,d5ch0b1,r4,r2,r19,d1ch1b0,r8,d8a,r6,r15,d7b,r14,r18,d8ch1b0,r10,d7ch0b0,negz,d0ch1b0z]
            ·
              have cg459raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
              have cg459 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg459raw; omega
              have cg460raw : 0 ≤ 4 * ((-1:ℤ) + k + ((-2:ℤ) * kr) + u2 + x) + (2) := by linarith only [r2,d2bz,r15,r18,r20,d0ch1b0z]
              have cg460 : 0 ≤ ((-1:ℤ) + k + ((-2:ℤ) * kr) + u2 + x) := by clear * - cg460raw; omega
              have cg461raw : 0 ≤ 4 * ((-1:ℤ) + k + ((-1:ℤ) * kr) + ((-1:ℤ) * u2) + x) + (2) := by linarith only [r2,d2bz,r15,r18,r20,d0ch1b0z]
              have cg461 : 0 ≤ ((-1:ℤ) + k + ((-1:ℤ) * kr) + ((-1:ℤ) * u2) + x) := by clear * - cg461raw; omega
              linarith only [d2bz,cg459,r10,r13,r19,r0,d5ch0b1,d7ch1b0,r25,d1ch1b0,d8ch1b0,r2,r6,r1,r4,r8,r17,r15,cg460,r14,cg461,d3ch0b0,r23,r18]
        ·
          have d5ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d5ch1b0; omega
          rcases d8c with d8ch0b0 | d8ch1b0
          ·
            have cg466raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
            have cg466 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg466raw; omega
            have cg467raw : 0 ≤ 4 * ((-1:ℤ) + k + ((-1:ℤ) * kr) + x) + (2) := by linarith only [r2,d2bz,r15,r18,r20,d0ch1b0z]
            have cg467 : 0 ≤ ((-1:ℤ) + k + ((-1:ℤ) * kr) + x) := by clear * - cg467raw; omega
            have cg471raw : 0 ≤ 44 * (1 + R + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * g1) + h + k + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + ((-1:ℤ) * u5) + u8 + ((-2:ℤ) * x) + ((-1:ℤ) * yy)) + (34) := by linarith only [r1,r2,d2bz,r4,r6,r10,r13,r14,r15,r18,r19,r20,r22,r23,d3ch0b0,d5ch1b0z,d8ch0b0,d5ch1b1,cg466]
            have cg471 : 0 ≤ (1 + R + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * g1) + h + k + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + ((-1:ℤ) * u5) + u8 + ((-2:ℤ) * x) + ((-1:ℤ) * yy)) := by clear * - cg471raw; omega
            linarith only [r4,r8,d5ch1b1,d8ch0b0,d3ch0b1,d4a,cg467,r0,d1ch1b0,r19,r23,d5ch1b0z,negz,r5,r2,r14,d0ch1b0z,cg471,r3,r12,r18,r17]
          ·
            rcases d7c with d7ch0b0 | d7ch1b0
            ·
              linarith only [r16,r6,r15,r13,r14,d8a,d2bz,r2,r8,d1ch1b0,r4,r10,r19,d7ch0b0,negz,d8ch1b0,r22,d1a,d5ch1b1,d5ch1b0z,d7b,r18,d0ch1b0z]
            ·
              have cg473raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
              have cg473 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg473raw; omega
              have cg474raw : 0 ≤ 4 * ((-1:ℤ) + k + ((-1:ℤ) * kr) + x) + (2) := by linarith only [r2,d2bz,r15,r18,r20,d0ch1b0z]
              have cg474 : 0 ≤ ((-1:ℤ) + k + ((-1:ℤ) * kr) + x) := by clear * - cg474raw; omega
              have cg475raw : 0 ≤ 4 * ((-1:ℤ) + k + ((-2:ℤ) * kr) + x) + (2) := by linarith only [r2,d2bz,r15,r18,r20,d0ch1b0z]
              have cg475 : 0 ≤ ((-1:ℤ) + k + ((-2:ℤ) * kr) + x) := by clear * - cg475raw; omega
              linarith only [r10,cg475,r18,r13,d2bz,r14,r15,d5ch1b1,r1,r22,d8ch1b0,cg474,r17,d7ch1b0,d5ch1b0z,d3ch0b0,r23,r6,r2,r4,cg473]
      ·
        have d3ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u2) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d3ch1b0; omega
        rcases d5c with ⟨d5ch0b0,d5ch0b1⟩ | ⟨d5ch1b0,d5ch1b1⟩
        ·
          have d5ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d5ch0b0; omega
          rcases d8c with d8ch0b0 | d8ch1b0
          ·
            rcases d6c with d6ch0b0 | d6ch1b0
            ·
              linarith only [d0ch1b0z,r2,r14,d6ch0b0,r9,r16,r22,r23,r6,r18,d5ch0b0z,d8ch0b0,r13,negz,d5ch0b1,r7]
            ·
              rcases d9c with ⟨d9ch0b0,d9ch0b1⟩ | ⟨d9ch1b0,d9ch1b1⟩
              ·
                linarith only [d9ch0b1,d8ch0b0,r28,d3ch1b0z,r14,r8,d6ch1b0,r25,r2,negz,r19,d1ch1b0,r0,r9,r6,d5ch0b1,r18,d0ch1b0z,r23,r17,r11,r4,r10,d2bz,r20,r1,r24,r13]
              ·
                have d9ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d9ch1b0; omega
                linarith only [d2bz,r25,d8b,d3ch1b0z,d9ch1b0z,d7b,d8ch0b0]
          ·
            rcases d7c with d7ch0b0 | d7ch1b0
            ·
              linarith only [r8,d8a,r16,r15,d5ch0b1,r6,r19,r0,negz,r13,d7ch0b0,r10,d2bz,r18,d0ch1b0z,r4,d1ch1b0,r2,r23,r14,d7b,d8ch1b0]
            ·
              rcases d6c with d6ch0b0 | d6ch1b0
              ·
                linarith only [r10,r14,r15,r2,d6ch0b0,r25,negz,r19,d7ch1b0,r7,d1ch1b0,d8ch1b0,r0,r23,d5ch0b1,r9,d7a,r4,r6,d0ch1b0z,r8,d2bz,r18,d5ch0b0z,r13]
              ·
                rcases d9c with ⟨d9ch0b0,d9ch0b1⟩ | ⟨d9ch1b0,d9ch1b1⟩
                ·
                  linarith only [r8,r14,r10,d2bz,d7ch1b0,r2,r13,d1ch1b0,d9ch0b1,r28,r23,r24,r6,d5ch0b1,d3ch1b0z,d7a,r17,r18,negz,r4,r25,r11,r19,d0ch1b0z,r9,r0,r1,d6ch1b0,d8ch1b0]
                ·
                  have d9ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d9ch1b0; omega
                  have cg476raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
                  have cg476 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg476raw; omega
                  linarith only [r17,d3ch1b0z,cg476,r6,r4,r13,r25,d5ch0b1,r15,r14,r23,d8ch1b0,r10,d2bz,d0ch1b0z,r18,d9ch1b0z,r0,d1ch1b0,d7ch1b0,r2,r8,r1,r19]
        ·
          have d5ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d5ch1b0; omega
          rcases d8c with d8ch0b0 | d8ch1b0
          ·
            rcases d6c with d6ch0b0 | d6ch1b0
            ·
              have cg505raw : 0 ≤ 4 * ((-1:ℤ) + k + ((-1:ℤ) * kr) + x) + (2) := by linarith only [r2,d2bz,r15,r18,r20,d0ch1b0z]
              have cg505 : 0 ≤ ((-1:ℤ) + k + ((-1:ℤ) * kr) + x) := by clear * - cg505raw; omega
              have cg506raw : 0 ≤ 4 * ((-1:ℤ) + k + ((-2:ℤ) * kr) + x) + (2) := by linarith only [r2,d2bz,r15,r18,r20,d0ch1b0z]
              have cg506 : 0 ≤ ((-1:ℤ) + k + ((-2:ℤ) * kr) + x) := by clear * - cg506raw; omega
              have cg511raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + (20 * u0) + ((-1:ℤ) * u2) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r15,r18,r23,negz]
              have cg511 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + (20 * u0) + ((-1:ℤ) * u2) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg511raw; omega
              linarith only [r18,r5,cg506,d5ch1b1,r20,r9,cg511,r22,d4a,d6ch0b0,r1,r12,d3ch1b1,r19,d8ch0b0,r3,r25,r14,d2bz,r7,r2,r6,r23,cg505,r13]
            ·
              rcases d9c with ⟨d9ch0b0,d9ch0b1⟩ | ⟨d9ch1b0,d9ch1b1⟩
              ·
                linarith only [r11,r18,d9ch0b1,r0,d3ch1b0z,r25,r24,d8ch0b0,r4,r17,r14,d0ch1b0z,d5ch1b1,r28,d6ch1b0,d1ch1b0,r2,r19,r13,r1,r23,r8,negz,r6,r10,r9,d2bz,r20]
              ·
                have d9ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d9ch1b0; omega
                linarith only [d2bz,d7b,d9ch1b0z,d8b,r25,d3ch1b0z,d8ch0b0]
          ·
            rcases d7c with d7ch0b0 | d7ch1b0
            ·
              linarith only [r13,d1a,d0ch1b0z,d5ch1b1,r18,r2,d5ch1b0z,negz,r22,d1ch1b0,r16,r14,r6,d2bz,r8,r10,d7ch0b0,r15,d8a,r19,d7b,r4,d8ch1b0]
            ·
              rcases d9c with ⟨d9ch0b0,d9ch0b1⟩ | ⟨d9ch1b0,d9ch1b1⟩
              ·
                rcases d6c with d6ch0b0 | d6ch1b0
                ·
                  have cg517raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r23,negz]
                  have cg517 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u0) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg517raw; omega
                  have cg522raw : 0 ≤ 2 * ((-1:ℤ) + R + ((-1:ℤ) * a) + ((-2:ℤ) * g1) + h + k + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + ((-1:ℤ) * u5) + u8 + x + zz) + (1) := by linarith only [r2,d2bz,r6,r7,r9,r13,r15,r18,r20,r25,d0ch1b0z,d7ch1b0,d5ch1b1,d8ch1b0,d6ch0b0]
                  have cg522 : 0 ≤ ((-1:ℤ) + R + ((-1:ℤ) * a) + ((-2:ℤ) * g1) + h + k + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + ((-1:ℤ) * u5) + u8 + x + zz) := by clear * - cg522raw; omega
                  have cg524raw : 0 ≤ 8 * ((-1:ℤ) + k + ((-2:ℤ) * kr) + u2 + x) + (4) := by linarith only [r2,d2bz,r15,r18,r20,d0ch1b0z]
                  have cg524 : 0 ≤ ((-1:ℤ) + k + ((-2:ℤ) * kr) + u2 + x) := by clear * - cg524raw; omega
                  have cg527raw : 0 ≤ 46 * ((-1:ℤ) + P + ((-3:ℤ) * R) + ((-1:ℤ) * a) + ((-2:ℤ) * bb) + ((-3:ℤ) * e2) + ((-2:ℤ) * g) + (5 * g1) + (2 * h) + k + ((-4:ℤ) * kr) + ((-2:ℤ) * m) + (8 * u0) + (2 * u2) + u3 + ((-2:ℤ) * u5) + u8 + ((-2:ℤ) * wp) + ((-14:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) + (45) := by linarith only [r1,r2,d2bz,d4a,r3,r5,r6,r12,r14,r15,r18,r19,r22,r23,r25,d3ch1b1,d7ch1b0,d5ch1b1,d8ch1b0,cg517,cg522,cg524]
                  have cg527 : 0 ≤ ((-1:ℤ) + P + ((-3:ℤ) * R) + ((-1:ℤ) * a) + ((-2:ℤ) * bb) + ((-3:ℤ) * e2) + ((-2:ℤ) * g) + (5 * g1) + (2 * h) + k + ((-4:ℤ) * kr) + ((-2:ℤ) * m) + (8 * u0) + (2 * u2) + u3 + ((-2:ℤ) * u5) + u8 + ((-2:ℤ) * wp) + ((-14:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) := by clear * - cg527raw; omega
                  have cg528raw : 0 ≤ 46 * ((-1:ℤ) + P + ((-1:ℤ) * a) + ((-3:ℤ) * e2) + ((-2:ℤ) * g) + (2 * h) + (2 * k) + ((-4:ℤ) * kr) + ((-2:ℤ) * m) + (2 * u2) + u3 + ((-2:ℤ) * u5) + u8 + ((-2:ℤ) * wp)) + (44) := by linarith only [r1,r2,d2bz,d4a,r3,r5,r6,r12,r14,r15,r18,r19,r22,r23,r25,d3ch1b1,d7ch1b0,d5ch1b1,d8ch1b0,cg517,cg522,cg524]
                  have cg528 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * a) + ((-3:ℤ) * e2) + ((-2:ℤ) * g) + (2 * h) + (2 * k) + ((-4:ℤ) * kr) + ((-2:ℤ) * m) + (2 * u2) + u3 + ((-2:ℤ) * u5) + u8 + ((-2:ℤ) * wp)) := by clear * - cg528raw; omega
                  linarith only [cg527,r14,d8ch1b0,r3,r1,d5ch1b1,d4a,d3ch1b1,r19,r23,r12,r2,r15,r25,r22,cg528,d7ch1b0,r6,r5,r18,d5ch1b0z]
                ·
                  linarith only [r6,r9,r17,d9ch0b1,d1a,r2,d1ch1b0,d3ch1b0z,r1,d0ch1b0z,d8ch1b0,r18,r10,r19,d5ch1b0z,r28,d5ch1b1,r13,r11,r4,r0,r8,r23,r24,negz,d6ch1b0,r14,d2bz,d7ch1b0,r25]
              ·
                have d9ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d9ch1b0; omega
                have cg534raw : 0 ≤ 6 * ((-2:ℤ) + m) + (4) := by linarith only [d2bz,r25,d3ch1b0z,d9ch1b0z]
                have cg534 : 0 ≤ ((-2:ℤ) + m) := by clear * - cg534raw; omega
                linarith only [d5ch1b0z,r2,r1,r10,d3ch1b1,r15,d2bz,d4a,r0,negz,cg534,r12,r6,r3,r5,d5ch1b1,r25,r18,r14,d1ch1b0,r23,d1a,r4,r8,r19]
theorem adaptiveEasyExc6412 (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc bb : ℤ)
    (hblockq : ((min (((((((4 * (max 0 (-V))) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) (((((((((4 * (max 0 (-V))) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V)) ≤ (bb + 3)))
    (hs17 : (th = (o + (2 * g))))
    (hs35 : (V = (kr - (2 * x))))
    (hs21 : ((((g - 0) - R) - (((max 0 (((th - ((m + 1) / 2)) - h) - 0)) + 1) / 2)) ≤ P))
    (hs15 : ((a + h) = ((2 * o) + yy)))
    (hs22 : (P = (e2 + (2 * wp))))
    (hs44 : (zz = (if (g1 > 0) then 1 else 0)))
    (hs29 : (po = (a + (2 * R))))
    (hs5 : (yd ≥ 0))
    (hs31 : ((min po sr) ≤ kr))
    (hs12 : (yy ≤ 1))
    (hs26 : (fw = ((sr - o) - g)))
    (hs34 : (x = (e2 + wp)))
    (hs38 : ((-(max (a + 0) (max (((4 * m) + 0) - 1) ((((2 * m) + a) + 0) - h)))) ≤ (zz + (4 * (R - g1)))))
    (hs36 : (sc = ((k + R) - g1)))
    (hs18 : (k ≥ ((2 * ((m + 1) / 2)) - 0)))
    (hs46 : (a ≥ 1))
    (hs3 : (g ≥ 0))
    (hs28 : (k = (2 * kr)))
    (hs16 : (o = ((2 * e2) + zz)))
    (hs9 : (m ≥ 0))
    (hs20 : ((((m + 1) / 2) > (th - m)) → ((((th - m) - 0) - a) = (2 * R))))
    (hblockzero : ((((((4 * (max 0 (-V))) + 0) + V) + sc) + zz) ≤ (bb + 3)))
    (hs6 : (zd ≥ 0))
    (hs19 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (hs1 : (h ≥ 0))
    (hs23 : ((min (g + zd) (g1 + yd)) ≤ wp))
    (hnonneg : (bb ≥ 0))
    (hs33 : (loss = (-(o + (2 * fw))))) : (((22 * g1) + (40 * (max 0 (-V)))) ≤ (((((((((64 * x) + (6 * zz)) + (5 * zd)) + (4 * k)) + (12 * R)) + (10 * bb)) - 0) + 0) + 0)) := by
  let u0 : ℤ := (max 0 (-V))
  let u1 : ℤ := (min (((((((4 * u0) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) (((((((((4 * u0) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V))
  let u2 : ℤ := ((m + 1) / 2)
  let u3 : ℤ := (max 0 (((th - u2) - h) - 0))
  let u4 : ℤ := ((u3 + 1) / 2)
  let u5 : ℤ := (if (g1 > 0) then 1 else 0)
  let u6 : ℤ := (min po sr)
  let u7 : ℤ := (max (((4 * m) + 0) - 1) ((((2 * m) + a) + 0) - h))
  let u8 : ℤ := (max (a + 0) u7)
  let u9 : ℤ := (max 0 ((2 * m) - th))
  let u10 : ℤ := (min (g + zd) (g1 + yd))
  have d1a : (u1 ≤ (((((((4 * u0) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V)) := by
    clear * - u1
    unfold u1
    first | omega | (split <;> omega)
  have d1b : (u1 ≤ (((((((((4 * u0) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V)) := by
    clear * - u1
    unfold u1
    first | omega | (split <;> omega)
  have r0 : (u1 ≤ (bb + 3)) := hblockq
  have r1 : (th = (o + (2 * g))) := hs17
  have r2 : (V = (kr - (2 * x))) := hs35
  have d2a : (((m + 1) - (2 * u2)) ≥ 0) := by
    clear * - u2
    unfold u2
    first | omega | (split <;> omega)
  have d2b : (2 > ((m + 1) - (2 * u2))) := by
    clear * - u2
    unfold u2
    first | omega | (split <;> omega)
  have d4a : (((u3 + 1) - (2 * u4)) ≥ 0) := by
    clear * - u4
    unfold u4
    first | omega | (split <;> omega)
  have r3 : ((((g - 0) - R) - u4) ≤ P) := hs21
  have r4 : ((a + h) = ((2 * o) + yy)) := hs15
  have r5 : (P = (e2 + (2 * wp))) := hs22
  have r6 : (zz = u5) := hs44
  have r7 : (po = (a + (2 * R))) := hs29
  have r8 : (yd ≥ 0) := hs5
  have r9 : (u6 ≤ kr) := hs31
  have r10 : (yy ≤ 1) := hs12
  have r11 : (fw = ((sr - o) - g)) := hs26
  have r12 : (x = (e2 + wp)) := hs34
  have d7a : (u7 ≥ (((4 * m) + 0) - 1)) := by
    clear * - u7
    unfold u7
    first | omega | (split <;> omega)
  have d7b : (u7 ≥ ((((2 * m) + a) + 0) - h)) := by
    clear * - u7
    unfold u7
    first | omega | (split <;> omega)
  have d8a : (u8 ≥ (a + 0)) := by
    clear * - u8
    unfold u8
    first | omega | (split <;> omega)
  have d8b : (u8 ≥ u7) := by
    clear * - u8
    unfold u8
    first | omega | (split <;> omega)
  have r13 : ((-u8) ≤ (zz + (4 * (R - g1)))) := hs38
  have r14 : (sc = ((k + R) - g1)) := hs36
  have r15 : (k ≥ ((2 * u2) - 0)) := hs18
  have r16 : (a ≥ 1) := hs46
  have r17 : (g ≥ 0) := hs3
  have r18 : (k = (2 * kr)) := hs28
  have r19 : (o = ((2 * e2) + zz)) := hs16
  have r20 : (m ≥ 0) := hs9
  have r22 : ((((((4 * u0) + 0) + V) + sc) + zz) ≤ (bb + 3)) := hblockzero
  have r23 : (zd ≥ 0) := hs6
  have r24 : (loss ≤ (u9 + 0)) := hs19
  have r25 : (h ≥ 0) := hs1
  have d10a : (u10 ≤ (g + zd)) := by
    clear * - u10
    unfold u10
    first | omega | (split <;> omega)
  have d10b : (u10 ≤ (g1 + yd)) := by
    clear * - u10
    unfold u10
    first | omega | (split <;> omega)
  have r26 : (u10 ≤ wp) := hs23
  have r27 : (bb ≥ 0) := hnonneg
  have r28 : (loss = (-(o + (2 * fw)))) := hs33
  have d0c : (((-V) ≤ 0) ∧ (0 = u0)) ∨ ((¬ ((-V) ≤ 0)) ∧ (u0 = (-V))) := by
    clear * - u0
    unfold u0
    first | omega | (split <;> omega)
  have d1c : ((u1 = (((((((4 * u0) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V))) ∨ ((u1 = (((((((((4 * u0) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V))) := by
    clear * - u1
    unfold u1
    first | omega | (split <;> omega)
  have d3c : (((((th - u2) - h) - 0) ≤ 0) ∧ (0 = u3)) ∨ ((¬ ((((th - u2) - h) - 0) ≤ 0)) ∧ (u3 = (((th - u2) - h) - 0))) := by
    clear * - u3
    unfold u3
    first | omega | (split <;> omega)
  have d5c : ((g1 > 0) ∧ (1 = u5)) ∨ ((¬ (g1 > 0)) ∧ (0 = u5)) := by
    clear * - u5
    unfold u5
    first | omega | (split <;> omega)
  have d6c : ((u6 = po)) ∨ ((u6 = sr)) := by
    clear * - u6
    unfold u6
    first | omega | (split <;> omega)
  have d7c : ((u7 = (((4 * m) + 0) - 1))) ∨ ((u7 = ((((2 * m) + a) + 0) - h))) := by
    clear * - u7
    unfold u7
    first | omega | (split <;> omega)
  have d8c : ((u8 = (a + 0))) ∨ ((u8 = u7)) := by
    clear * - u8
    unfold u8
    first | omega | (split <;> omega)
  have r21 : ((u2 ≤ (th - m))) ∨ (((((th - m) - 0) - a) = (2 * R))) := by
    clear * - hs20 u2
    first | exact hs20 | (change ((u2 > (th - m)) → ((((th - m) - 0) - a) = (2 * R))) at hs20; omega) | (dsimp only [u2]; omega)
  have d9c : ((((2 * m) - th) ≤ 0) ∧ (0 = u9)) ∨ ((¬ (((2 * m) - th) ≤ 0)) ∧ (u9 = ((2 * m) - th))) := by
    clear * - u9
    unfold u9
    first | omega | (split <;> omega)
  have d10c : ((u10 = (g + zd))) ∨ ((u10 = (g1 + yd))) := by
    clear * - u10
    unfold u10
    first | omega | (split <;> omega)
  exact algebraicCut a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc bb u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 d1a d1b r0 r1 r2 d2a d2b d4a r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 d7a d7b d8a d8b r13 r14 r15 r16 r17 r18 r19 r20 r22 r23 r24 r25 d10a d10b r26 r27 r28 d0c d1c d3c d5c d6c d7c d8c r21 d9c d10c
#print axioms adaptiveEasyExc6412
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
