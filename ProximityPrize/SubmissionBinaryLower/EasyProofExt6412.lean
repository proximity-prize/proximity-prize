import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
private theorem algebraicCut (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc bb u0 u1 u2 u3 u4 u5 u6 u7 u8 : ℤ)
    (r0 : (loss ≤ (u0 + 0)))
    (r1 : (wp ≥ 0))
    (r2 : (x = (e2 + wp)))
    (r3 : (th = (o + (2 * g))))
    (r4 : (loss = (-(o + (2 * fw)))))
    (r5 : (fw = ((sr - o) - g)))
    (r6 : (yd ≥ 0))
    (r7 : (zz ≤ 1))
    (r8 : (((((2 * u1) - (2 * x)) + loss) - k) ≤ 0))
    (d2a : (u2 ≤ (((((((4 * u1) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V)))
    (d2b : (u2 ≤ (((((((((4 * u1) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V)))
    (r9 : (u2 ≤ (bb + 3)))
    (r10 : (((4 * u1) - bb) ≤ ((((((7 * x) - g1) - (2 * (loss - k))) + 0) - 0) - 0)))
    (d3b : (u3 ≤ (((a + 0) + zz) + (4 * (R - g1)))))
    (r12 : (a ≥ 0))
    (r13 : (fw = ((wp + R) - g1)))
    (r14 : (k = (2 * kr)))
    (r15 : (h ≥ 0))
    (r16 : (o ≥ 0))
    (r17 : (g ≥ 0))
    (r18 : (bb ≥ 0))
    (r19 : (sc = ((k + R) - g1)))
    (d5a : ((g1 - (16 * u5)) ≥ 0))
    (r20 : ((g1 - (16 * u5)) = 0))
    (d6a : (u6 ≤ kr))
    (r21 : (u6 ≤ sr))
    (d7a : (u7 ≤ po))
    (d7b : (u7 ≤ sr))
    (r22 : (u7 ≤ kr))
    (r23 : (o = ((2 * e2) + zz)))
    (r24 : ((((((4 * u1) + 0) + V) + sc) + zz) ≤ (bb + 3)))
    (r25 : (V = (kr - (2 * x))))
    (r26 : (zd ≥ 0))
    (r27 : (po = (a + (2 * R))))
    (r28 : (m ≤ (2 * th)))
    (d8b : (2 > ((m + 1) - (2 * u8))))
    (r29 : (k ≥ ((2 * u8) - 0)))
    (d0c : ((((2 * m) - th) ≤ 0) ∧ (0 = u0)) ∨ ((¬ (((2 * m) - th) ≤ 0)) ∧ (u0 = ((2 * m) - th))))
    (d1c : (((-V) ≤ 0) ∧ (0 = u1)) ∨ ((¬ ((-V) ≤ 0)) ∧ (u1 = (-V))))
    (d2c : ((u2 = (((((((4 * u1) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V))) ∨ ((u2 = (((((((((4 * u1) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V))))
    (d3c : ((u3 = (((h + 0) + 0) - (2 * m)))) ∨ ((u3 = (((a + 0) + zz) + (4 * (R - g1))))))
    (d4c : ((u3 ≥ 0) ∧ (0 = u4)) ∨ ((¬ (u3 ≥ 0)) ∧ (u4 = u3)))
    (r11 : ((0 ≥ m)) ∨ ((u4 ≤ ((a + 0) - (4 * m)))))
    (d6c : ((u6 = kr)) ∨ ((u6 = po)))
    (d7c : ((u7 = po)) ∨ ((u7 = sr))) : (((22 * g1) + (40 * u1)) ≤ (((((((((64 * x) + (6 * zz)) + (5 * zd)) + (4 * k)) + (12 * R)) + (10 * bb)) - 0) + 0) + 0)) := by
  by_contra neg
  have d8bz : (((-1:ℤ) * m) + (2 * u8)) ≥ 0 := by clear * - d8b; omega
  have negz : ((-1:ℤ) + (22 * g1) + (40 * u1) + ((-64:ℤ) * x) + ((-6:ℤ) * zz) + ((-5:ℤ) * zd) + ((-4:ℤ) * k) + ((-12:ℤ) * R) + ((-10:ℤ) * bb)) ≥ 0 := by clear * - neg; omega
  rcases d0c with ⟨d0ch0b0,d0ch0b1⟩ | ⟨d0ch1b0,d0ch1b1⟩
  ·
    rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
    ·
      rcases d2c with d2ch0b0 | d2ch1b0
      ·
        have cg1raw : 0 ≤ 480 * ((-1:ℤ) + ((-1:ℤ) * R) + V + ((-2:ℤ) * e2) + fw + (2 * g1) + k + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + o + ((-1:ℤ) * u1) + ((-13:ℤ) * u5) + ((-1:ℤ) * wp) + x + ((-1:ℤ) * zz)) + (471) := by linarith only [r0,r2,r4,r8,r13,r14,r18,d5a,r23,r25,r26,negz,d0ch0b1,d1ch0b0,d1ch0b1]
        have cg1 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + V + ((-2:ℤ) * e2) + fw + (2 * g1) + k + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + o + ((-1:ℤ) * u1) + ((-13:ℤ) * u5) + ((-1:ℤ) * wp) + x + ((-1:ℤ) * zz)) := by clear * - cg1raw; omega
        have cg3raw : 0 ≤ 480 * ((-1:ℤ) + ((-1:ℤ) * R) + V + ((-2:ℤ) * e2) + fw + (2 * g1) + ((-1:ℤ) * kr) + o + u1 + ((-7:ℤ) * u5) + ((-1:ℤ) * wp) + ((-1:ℤ) * x) + ((-1:ℤ) * zz)) + (453) := by linarith only [r0,r2,r4,r8,r13,r14,r18,d5a,r23,r25,r26,negz,d0ch0b1,d1ch0b0,d1ch0b1]
        have cg3 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + V + ((-2:ℤ) * e2) + fw + (2 * g1) + ((-1:ℤ) * kr) + o + u1 + ((-7:ℤ) * u5) + ((-1:ℤ) * wp) + ((-1:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg3raw; omega
        have cg4raw : 0 ≤ 480 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u1) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (240) := by linarith only [r26,negz]
        have cg4 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u1) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg4raw; omega
        have cg10raw : 0 ≤ 182 * (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) + (91) := by linarith only [r7,r16,r23]
        have cg10 : 0 ≤ (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) := by clear * - cg10raw; omega
        have cg13raw : 0 ≤ 126 * (1 + ((-3:ℤ) * R) + (2 * V) + ((-4:ℤ) * e2) + (3 * fw) + (4 * g1) + ((-2:ℤ) * kr) + (3 * o) + ((-1:ℤ) * sc) + ((-1:ℤ) * u1) + ((-24:ℤ) * u5) + ((-1:ℤ) * wp) + x + ((-1:ℤ) * zd) + ((-3:ℤ) * zz)) + (51) := by linarith only [r1,r4,r7,r9,r12,r13,r14,r19,d5a,r23,r25,d1ch0b0,d1ch0b1,d2ch0b0,cg1,cg3,cg4,cg10]
        have cg13 : 0 ≤ (1 + ((-3:ℤ) * R) + (2 * V) + ((-4:ℤ) * e2) + (3 * fw) + (4 * g1) + ((-2:ℤ) * kr) + (3 * o) + ((-1:ℤ) * sc) + ((-1:ℤ) * u1) + ((-24:ℤ) * u5) + ((-1:ℤ) * wp) + x + ((-1:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg13raw; omega
        have cg15raw : 0 ≤ 126 * ((-1:ℤ) + ((-1:ℤ) * R) + (2 * V) + ((-3:ℤ) * e2) + (2 * fw) + (2 * g1) + k + ((-3:ℤ) * kr) + (2 * o) + ((-10:ℤ) * u5) + ((-1:ℤ) * wp) + x + ((-2:ℤ) * zz)) + (63) := by linarith only [r4,r7,r14,r23,r25,d1ch0b0,cg1,cg3]
        have cg15 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + (2 * V) + ((-3:ℤ) * e2) + (2 * fw) + (2 * g1) + k + ((-3:ℤ) * kr) + (2 * o) + ((-10:ℤ) * u5) + ((-1:ℤ) * wp) + x + ((-2:ℤ) * zz)) := by clear * - cg15raw; omega
        linarith only [cg15,cg13,cg10,cg3,d1ch0b1,d1ch0b0,r26,r25,r23,r20,r19,r13,r2,r1]
      ·
        rcases d7c with d7ch0b0 | d7ch1b0
        ·
          have cg17raw : 0 ≤ 68 * ((-1:ℤ) + ((-4:ℤ) * R) + ((-2:ℤ) * bb) + ((-1:ℤ) * e2) + fw + (6 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + o + sc + (8 * u1) + ((-14:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) + (52) := by linarith only [r0,r4,r6,d2a,r10,r14,r16,r18,r19,r22,r23,r25,r27,negz,d2ch1b0,d0ch0b1,d1ch0b1,d7ch0b0]
          have cg17 : 0 ≤ ((-1:ℤ) + ((-4:ℤ) * R) + ((-2:ℤ) * bb) + ((-1:ℤ) * e2) + fw + (6 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + o + sc + (8 * u1) + ((-14:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) := by clear * - cg17raw; omega
          have cg23raw : 0 ≤ 128 * ((-1:ℤ) + ((-2:ℤ) * R) + bb + ((-2:ℤ) * e2) + fw + (2 * g1) + (2 * k) + ((-2:ℤ) * kr) + ((-2:ℤ) * loss) + o + sc + ((-4:ℤ) * u1) + ((-11:ℤ) * u5) + ((-1:ℤ) * wp) + (6 * x) + ((-1:ℤ) * zz)) + (126) := by linarith only [r0,r2,r4,r8,r10,r13,r14,r18,r19,d5a,r23,r26,d0ch0b1,d1ch0b1,cg17]
          have cg23 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * R) + bb + ((-2:ℤ) * e2) + fw + (2 * g1) + (2 * k) + ((-2:ℤ) * kr) + ((-2:ℤ) * loss) + o + sc + ((-4:ℤ) * u1) + ((-11:ℤ) * u5) + ((-1:ℤ) * wp) + (6 * x) + ((-1:ℤ) * zz)) := by clear * - cg23raw; omega
          have cg24raw : 0 ≤ 194 * (((-2:ℤ) * R) + bb + ((-2:ℤ) * e2) + (2 * fw) + (2 * g1) + ((-1:ℤ) * kr) + ((-1:ℤ) * loss) + (2 * o) + sc + ((-3:ℤ) * u1) + ((-7:ℤ) * u5) + ((-1:ℤ) * wp) + (3 * x) + ((-1:ℤ) * zz)) + (29) := by linarith only [r0,r1,r2,r4,r6,r7,r9,r13,r14,r16,r18,r19,d5a,r23,r25,d2ch1b0,d0ch0b1,d1ch0b1,cg23]
          have cg24 : 0 ≤ (((-2:ℤ) * R) + bb + ((-2:ℤ) * e2) + (2 * fw) + (2 * g1) + ((-1:ℤ) * kr) + ((-1:ℤ) * loss) + (2 * o) + sc + ((-3:ℤ) * u1) + ((-7:ℤ) * u5) + ((-1:ℤ) * wp) + (3 * x) + ((-1:ℤ) * zz)) := by clear * - cg24raw; omega
          have cg28raw : 0 ≤ 194 * (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) + (97) := by linarith only [r7,r16,r23]
          have cg28 : 0 ≤ (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) := by clear * - cg28raw; omega
          linarith only [r0,r2,r1,r6,r4,r7,d2a,r18,r12,r14,r13,r19,r20,r25,r23,r27,negz,d2ch1b0,d1ch0b1,d0ch0b1,d7ch0b0,r22,cg28,cg24]
        ·
          have cg29raw : 0 ≤ 6 * ((-1:ℤ) + ((-2:ℤ) * R) + ((-1:ℤ) * bb) + fw + g + (3 * g1) + k + ((-1:ℤ) * loss) + o + ((-1:ℤ) * sr) + (4 * u1) + ((-6:ℤ) * x) + ((-1:ℤ) * zz)) + (5) := by linarith only [r4,r5,r10,r14,r16,r17,r22,r26,negz,d7ch1b0]
          have cg29 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * R) + ((-1:ℤ) * bb) + fw + g + (3 * g1) + k + ((-1:ℤ) * loss) + o + ((-1:ℤ) * sr) + (4 * u1) + ((-6:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg29raw; omega
          have cg30raw : 0 ≤ 6 * ((-1:ℤ) + ((-4:ℤ) * R) + ((-3:ℤ) * bb) + (2 * fw) + g + (7 * g1) + ((-1:ℤ) * kr) + (2 * o) + ((-1:ℤ) * sr) + (12 * u1) + ((-19:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) + (4) := by linarith only [r4,r5,r10,r14,r16,r17,r22,r26,negz,d7ch1b0]
          have cg30 : 0 ≤ ((-1:ℤ) + ((-4:ℤ) * R) + ((-3:ℤ) * bb) + (2 * fw) + g + (7 * g1) + ((-1:ℤ) * kr) + (2 * o) + ((-1:ℤ) * sr) + (12 * u1) + ((-19:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) := by clear * - cg30raw; omega
          have cg31raw : 0 ≤ 6 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u1) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (3) := by linarith only [r26,negz]
          have cg31 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u1) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg31raw; omega
          have cg32raw : 0 ≤ 6 * ((-1:ℤ) + ((-10:ℤ) * R) + ((-8:ℤ) * bb) + (2 * fw) + g + (18 * g1) + ((-2:ℤ) * k) + ((-1:ℤ) * kr) + (2 * o) + ((-1:ℤ) * sr) + (32 * u1) + ((-51:ℤ) * x) + ((-4:ℤ) * zd) + ((-5:ℤ) * zz)) + (1) := by linarith only [r4,r5,r10,r14,r16,r17,r22,r26,negz,d7ch1b0]
          have cg32 : 0 ≤ ((-1:ℤ) + ((-10:ℤ) * R) + ((-8:ℤ) * bb) + (2 * fw) + g + (18 * g1) + ((-2:ℤ) * k) + ((-1:ℤ) * kr) + (2 * o) + ((-1:ℤ) * sr) + (32 * u1) + ((-51:ℤ) * x) + ((-4:ℤ) * zd) + ((-5:ℤ) * zz)) := by clear * - cg32raw; omega
          by_cases sp33 : (sc ≤ 0)
          ·
            have cg37raw : 0 ≤ 26 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) + (13) := by linarith only [r0,r4,r7,r23,d0ch0b1]
            have cg37 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) := by clear * - cg37raw; omega
            linarith only [r5,r14,r10,r2,d1ch0b0,r4,cg29,r22,r17,r16,d7ch1b0,sp33,r25,r23,cg37,r19,r13]
          ·
            have sp33z : ((-1:ℤ) + sc) ≥ 0 := by clear * - sp33; omega
            have cg40raw : 0 ≤ 4 * ((-1:ℤ) + ((-1:ℤ) * R) + fw + g1 + ((-1:ℤ) * kr) + o + sc) + (2) := by linarith only [r0,r1,r4,r13,r14,r16,r19,d0ch0b1,sp33z]
            have cg40 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + fw + g1 + ((-1:ℤ) * kr) + o + sc) := by clear * - cg40raw; omega
            have cg41raw : 0 ≤ 4 * ((-1:ℤ) + ((-4:ℤ) * R) + ((-2:ℤ) * bb) + ((-1:ℤ) * e2) + fw + g + (6 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + o + sc + ((-1:ℤ) * sr) + (8 * u1) + ((-14:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) + (3) := by linarith only [r1,r2,r5,r6,r9,r14,r17,r19,r22,r25,d7ch1b0,d2ch1b0,cg31,sp33z,cg40]
            have cg41 : 0 ≤ ((-1:ℤ) + ((-4:ℤ) * R) + ((-2:ℤ) * bb) + ((-1:ℤ) * e2) + fw + g + (6 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + o + sc + ((-1:ℤ) * sr) + (8 * u1) + ((-14:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) := by clear * - cg41raw; omega
            have cg45raw : 0 ≤ 6 * ((-1:ℤ) + ((-1:ℤ) * R) + fw + g + g1 + ((-1:ℤ) * kr) + o + sc + ((-1:ℤ) * sr)) + (3) := by linarith only [r5,r14,r17,r19,r22,d7ch1b0,cg40]
            have cg45 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + fw + g + g1 + ((-1:ℤ) * kr) + o + sc + ((-1:ℤ) * sr)) := by clear * - cg45raw; omega
            linarith only [r6,r5,r14,r7,r2,r1,r9,cg40,r26,r16,d2ch1b0,r25,cg41,r23,r19,r13,cg45]
    ·
      have d1ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d1ch1b0; omega
      rcases d7c with d7ch0b0 | d7ch1b0
      ·
        have cg47raw : 0 ≤ 2 * ((-1:ℤ) + ((-1:ℤ) * R) + x) + (1) := by linarith only [r12,r22,r25,r27,d1ch1b0z,d7ch0b0]
        have cg47 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + x) := by clear * - cg47raw; omega
        have cg50raw : 0 ≤ 288 * ((-1:ℤ) + ((-3:ℤ) * R) + V + ((-2:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (5 * g1) + ((-2:ℤ) * kr) + o + (8 * u1) + ((-1:ℤ) * u5) + ((-1:ℤ) * wp) + ((-10:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) + (134) := by linarith only [r2,r4,r7,r8,r12,r13,r14,r19,d5a,r22,r23,r24,r25,r26,r27,negz,d1ch1b1,d1ch1b0z,d7ch0b0]
        have cg50 : 0 ≤ ((-1:ℤ) + ((-3:ℤ) * R) + V + ((-2:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (5 * g1) + ((-2:ℤ) * kr) + o + (8 * u1) + ((-1:ℤ) * u5) + ((-1:ℤ) * wp) + ((-10:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) := by clear * - cg50raw; omega
        have cg54raw : 0 ≤ 452 * (((-1:ℤ) * R) + ((-2:ℤ) * e2) + fw + (2 * g1) + ((-1:ℤ) * kr) + o + ((-16:ℤ) * u5) + ((-1:ℤ) * wp) + x + ((-2:ℤ) * zz)) + (321) := by linarith only [r0,r2,r4,r7,r13,r14,r19,d5a,r23,r24,r25,r26,d0ch0b1,d1ch1b0z,cg47,cg50]
        have cg54 : 0 ≤ (((-1:ℤ) * R) + ((-2:ℤ) * e2) + fw + (2 * g1) + ((-1:ℤ) * kr) + o + ((-16:ℤ) * u5) + ((-1:ℤ) * wp) + x + ((-2:ℤ) * zz)) := by clear * - cg54raw; omega
        have cg62raw : 0 ≤ 96 * (((-2:ℤ) * R) + ((-1:ℤ) * V) + bb + ((-1:ℤ) * e2) + (2 * fw) + (2 * g1) + k + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + o + ((-5:ℤ) * u1) + ((-15:ℤ) * u5) + ((-1:ℤ) * wp) + (4 * x) + ((-1:ℤ) * zz)) + (94) := by linarith only [r0,r2,r4,r8,r13,r14,r18,r19,d5a,r23,r24,r25,d1ch1b1,d0ch0b1,d1ch1b0z,cg47]
        have cg62 : 0 ≤ (((-2:ℤ) * R) + ((-1:ℤ) * V) + bb + ((-1:ℤ) * e2) + (2 * fw) + (2 * g1) + k + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + o + ((-5:ℤ) * u1) + ((-15:ℤ) * u5) + ((-1:ℤ) * wp) + (4 * x) + ((-1:ℤ) * zz)) := by clear * - cg62raw; omega
        have cg64raw : 0 ≤ 238 * (((-3:ℤ) * R) + V + ((-5:ℤ) * e2) + (3 * fw) + (5 * g1) + k + ((-4:ℤ) * kr) + (3 * o) + ((-1:ℤ) * u1) + ((-32:ℤ) * u5) + ((-2:ℤ) * wp) + (3 * x) + ((-4:ℤ) * zz)) + (120) := by linarith only [r2,r4,r8,r13,r14,r19,d5a,r23,r24,r25,r26,d1ch1b1,d1ch1b0z,cg47,cg50,cg54]
        have cg64 : 0 ≤ (((-3:ℤ) * R) + V + ((-5:ℤ) * e2) + (3 * fw) + (5 * g1) + k + ((-4:ℤ) * kr) + (3 * o) + ((-1:ℤ) * u1) + ((-32:ℤ) * u5) + ((-2:ℤ) * wp) + (3 * x) + ((-4:ℤ) * zz)) := by clear * - cg64raw; omega
        have cg65raw : 0 ≤ 238 * (((-4:ℤ) * R) + ((-3:ℤ) * e2) + (2 * fw) + (5 * g1) + ((-3:ℤ) * kr) + (2 * o) + ((-16:ℤ) * u5) + ((-2:ℤ) * wp) + ((-1:ℤ) * x) + ((-3:ℤ) * zz)) + (180) := by linarith only [r2,r4,r8,r13,r14,r16,r19,d5a,r23,r24,r25,r26,d1ch1b1,d1ch1b0z,cg47,cg50,cg54]
        have cg65 : 0 ≤ (((-4:ℤ) * R) + ((-3:ℤ) * e2) + (2 * fw) + (5 * g1) + ((-3:ℤ) * kr) + (2 * o) + ((-16:ℤ) * u5) + ((-2:ℤ) * wp) + ((-1:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg65raw; omega
        linarith only [r23,r1,r4,r25,r26,cg47,cg64,r24,cg50,r8,r2,r14,r13,d1ch1b1,r19,r20,cg62,cg65]
      ·
        rcases d2c with d2ch0b0 | d2ch1b0
        ·
          have cg67raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + fw + (11 * g1) + ((-2:ℤ) * k) + o + (20 * u1) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r0,r4,r16,r26,negz,d0ch0b1]
          have cg67 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + fw + (11 * g1) + ((-2:ℤ) * k) + o + (20 * u1) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg67raw; omega
          have cg69raw : 0 ≤ 960 * ((-1:ℤ) + ((-5:ℤ) * R) + V + ((-2:ℤ) * bb) + ((-2:ℤ) * e2) + (2 * fw) + g + (6 * g1) + k + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + (2 * o) + po + (7 * u1) + ((-14:ℤ) * u5) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-10:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) + (640) := by linarith only [r0,r1,r2,r4,r5,r8,r12,r13,r14,r16,r17,d5a,d7a,d7b,r23,r25,r27,negz,d1ch1b1,d0ch0b1,d1ch1b0z]
          have cg69 : 0 ≤ ((-1:ℤ) + ((-5:ℤ) * R) + V + ((-2:ℤ) * bb) + ((-2:ℤ) * e2) + (2 * fw) + g + (6 * g1) + k + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + (2 * o) + po + (7 * u1) + ((-14:ℤ) * u5) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-10:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) := by clear * - cg69raw; omega
          have cg72raw : 0 ≤ 12 * ((-1:ℤ) + V + fw + k + ((-2:ℤ) * kr) + o + (2 * x)) + (8) := by linarith only [r0,r4,r8,r14,r16,r25,d1ch1b1,d0ch0b1,d1ch1b0z]
          have cg72 : 0 ≤ ((-1:ℤ) + V + fw + k + ((-2:ℤ) * kr) + o + (2 * x)) := by clear * - cg72raw; omega
          have cg75raw : 0 ≤ 90 * (1 + ((-4:ℤ) * R) + ((-3:ℤ) * e2) + (3 * fw) + g + (5 * g1) + ((-2:ℤ) * kr) + (3 * o) + po + (2 * sc) + (3 * u1) + ((-1:ℤ) * u2) + ((-12:ℤ) * u5) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-5:ℤ) * x) + zd + ((-2:ℤ) * zz)) + (66) := by linarith only [r0,r2,r4,r5,r8,d2a,r9,r13,r14,r17,r19,d5a,d7b,r22,r23,r24,r25,r26,r27,d1ch1b1,d0ch0b1,cg67,cg69]
          have cg75 : 0 ≤ (1 + ((-4:ℤ) * R) + ((-3:ℤ) * e2) + (3 * fw) + g + (5 * g1) + ((-2:ℤ) * kr) + (3 * o) + po + (2 * sc) + (3 * u1) + ((-1:ℤ) * u2) + ((-12:ℤ) * u5) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-5:ℤ) * x) + zd + ((-2:ℤ) * zz)) := by clear * - cg75raw; omega
          have cg77raw : 0 ≤ 90 * (((-7:ℤ) * R) + V + ((-3:ℤ) * bb) + ((-2:ℤ) * e2) + (2 * fw) + g + (10 * g1) + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + (2 * o) + po + sc + (16 * u1) + ((-1:ℤ) * u2) + ((-7:ℤ) * u5) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-23:ℤ) * x) + ((-1:ℤ) * zd) + ((-3:ℤ) * zz)) + (45) := by linarith only [r0,d2a,r9,r13,r14,r17,r22,r23,r25,r27,d1ch1b1,d0ch0b1,cg67,cg69]
          have cg77 : 0 ≤ (((-7:ℤ) * R) + V + ((-3:ℤ) * bb) + ((-2:ℤ) * e2) + (2 * fw) + g + (10 * g1) + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + (2 * o) + po + sc + (16 * u1) + ((-1:ℤ) * u2) + ((-7:ℤ) * u5) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-23:ℤ) * x) + ((-1:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg77raw; omega
          have cg79raw : 0 ≤ 2 * (((-3:ℤ) * R) + ((-2:ℤ) * e2) + (2 * fw) + g + (4 * g1) + ((-1:ℤ) * kr) + (2 * o) + po + (2 * sc) + (4 * u1) + ((-1:ℤ) * u2) + ((-14:ℤ) * u5) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-5:ℤ) * x) + zd + ((-1:ℤ) * zz)) + (1) := by linarith only [r2,r5,d2a,d5a,d7b,r27,d1ch1b1,cg75]
          have cg79 : 0 ≤ (((-3:ℤ) * R) + ((-2:ℤ) * e2) + (2 * fw) + g + (4 * g1) + ((-1:ℤ) * kr) + (2 * o) + po + (2 * sc) + (4 * u1) + ((-1:ℤ) * u2) + ((-14:ℤ) * u5) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-5:ℤ) * x) + zd + ((-1:ℤ) * zz)) := by clear * - cg79raw; omega
          linarith only [cg79,cg77,r25,d7ch1b0,r9,r23,r19,d1ch1b0z,d2ch0b0,r0,r7,r20,r2,r26,r17,r12,r14,r4,r5,d0ch0b1,r22,r27,cg72,r13]
        ·
          have cg87raw : 0 ≤ 30 * ((-1:ℤ) + ((-3:ℤ) * R) + V + ((-2:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (5 * g1) + ((-1:ℤ) * kr) + ((-1:ℤ) * loss) + o + (8 * u1) + ((-1:ℤ) * wp) + ((-11:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) + (20) := by linarith only [r0,r2,r4,r8,r13,r14,r23,r25,negz,d1ch1b1,d0ch0b1,d1ch1b0z]
          have cg87 : 0 ≤ ((-1:ℤ) + ((-3:ℤ) * R) + V + ((-2:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (5 * g1) + ((-1:ℤ) * kr) + ((-1:ℤ) * loss) + o + (8 * u1) + ((-1:ℤ) * wp) + ((-11:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) := by clear * - cg87raw; omega
          have cg93raw : 0 ≤ 12 * ((-2:ℤ) + ((-2:ℤ) * R) + V + ((-1:ℤ) * bb) + ((-1:ℤ) * e2) + fw + (3 * g1) + k + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + o + (4 * u1) + ((-1:ℤ) * wp) + ((-4:ℤ) * x) + ((-1:ℤ) * zz)) + (10) := by linarith only [r0,r8,r13,r14,r16,r25,r26,d1ch1b1,d0ch0b1,d1ch1b0z,cg87]
          have cg93 : 0 ≤ ((-2:ℤ) + ((-2:ℤ) * R) + V + ((-1:ℤ) * bb) + ((-1:ℤ) * e2) + fw + (3 * g1) + k + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + o + (4 * u1) + ((-1:ℤ) * wp) + ((-4:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg93raw; omega
          have cg94raw : 0 ≤ 10 * ((-1:ℤ) + fw + g + k + ((-2:ℤ) * kr) + o + ((-1:ℤ) * sr) + x) + (4) := by linarith only [r4,r5,r8,r14,r16,r17,r22,r25,d7ch1b0,d1ch1b1,d1ch1b0z]
          have cg94 : 0 ≤ ((-1:ℤ) + fw + g + k + ((-2:ℤ) * kr) + o + ((-1:ℤ) * sr) + x) := by clear * - cg94raw; omega
          linarith only [r2,r8,r9,r14,r13,r4,r22,r19,r23,r17,cg94,r16,d1ch1b1,d2ch1b0,r6,r25,r5,cg93,d7ch1b0]
  ·
    have d0ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d0ch1b0; omega
    rcases r11 with r11h0b0 | r11h1b0
    ·
      linarith only [r28,r11h0b0,d0ch1b0z]
    ·
      rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
      ·
        rcases d2c with d2ch0b0 | d2ch1b0
        ·
          rcases d4c with ⟨d4ch0b0,d4ch0b1⟩ | ⟨d4ch1b0,d4ch1b1⟩
          ·
            have cg98raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u1) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r26,negz]
            have cg98 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u1) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg98raw; omega
            have cg101raw : 0 ≤ 30 * ((-1:ℤ) + ((-2:ℤ) * R) + ((-1:ℤ) * bb) + ((-1:ℤ) * e2) + (2 * fw) + (3 * g1) + k + ((-1:ℤ) * kr) + o + (2 * u1) + ((-1:ℤ) * wp) + ((-5:ℤ) * x) + ((-1:ℤ) * zz)) + (21) := by linarith only [r2,r4,r8,r13,r14,r23,r26,r28,d8bz,r29,negz,d1ch0b1,d0ch1b0z]
            have cg101 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * R) + ((-1:ℤ) * bb) + ((-1:ℤ) * e2) + (2 * fw) + (3 * g1) + k + ((-1:ℤ) * kr) + o + (2 * u1) + ((-1:ℤ) * wp) + ((-5:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg101raw; omega
            have cg104raw : 0 ≤ 2 * (((-1:ℤ) * e2) + fw + k + ((-1:ℤ) * kr) + o + ((-1:ℤ) * u1) + x + ((-1:ℤ) * zz)) + (1) := by linarith only [r4,r7,r8,r14,r23]
            have cg104 : 0 ≤ (((-1:ℤ) * e2) + fw + k + ((-1:ℤ) * kr) + o + ((-1:ℤ) * u1) + x + ((-1:ℤ) * zz)) := by clear * - cg104raw; omega
            linarith only [d0ch1b0z,d2ch0b0,r11h1b0,cg104,d1ch0b1,r13,r23,r4,d4ch0b1,r28,r2,r14,r9,r26,cg101,r19,r8,r18,cg98,r25]
          ·
            have d4ch1b0z : ((-1:ℤ) + ((-1:ℤ) * u3)) ≥ 0 := by clear * - d4ch1b0; omega
            rcases d3c with d3ch0b0 | d3ch1b0
            ·
              have cg112raw : 0 ≤ 6 * ((-1:ℤ) + m) + (2) := by linarith only [r28,d0ch1b0z]
              have cg112 : 0 ≤ ((-1:ℤ) + m) := by clear * - cg112raw; omega
              have cg118raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + fw + ((-1:ℤ) * g) + (11 * g1) + ((-2:ℤ) * k) + ((-1:ℤ) * m) + th + u0 + (20 * u1) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r0,r3,r4,r26,negz,d0ch1b1]
              have cg118 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + fw + ((-1:ℤ) * g) + (11 * g1) + ((-2:ℤ) * k) + ((-1:ℤ) * m) + th + u0 + (20 * u1) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg118raw; omega
              have cg124raw : 0 ≤ 160 * ((-1:ℤ) + th) + (80) := by linarith only [r28,cg112]
              have cg124 : 0 ≤ ((-1:ℤ) + th) := by clear * - cg124raw; omega
              have cg131raw : 0 ≤ 2 * ((-1:ℤ) + u8) + (1) := by linarith only [d8bz,cg112]
              have cg131 : 0 ≤ ((-1:ℤ) + u8) := by clear * - cg131raw; omega
              have cg140raw : 0 ≤ 2 * (((-1:ℤ) * e2) + fw + k + o + ((-1:ℤ) * u1) + ((-1:ℤ) * u8) + x + ((-1:ℤ) * zz)) + (1) := by linarith only [r4,r7,r8,r23,r29]
              have cg140 : 0 ≤ (((-1:ℤ) * e2) + fw + k + o + ((-1:ℤ) * u1) + ((-1:ℤ) * u8) + x + ((-1:ℤ) * zz)) := by clear * - cg140raw; omega
              have cg144raw : 0 ≤ 2 * ((-1:ℤ) + fw + ((-1:ℤ) * g) + k + ((-1:ℤ) * kr) + th + ((-1:ℤ) * u1) + x) + (1) := by linarith only [r3,r4,r8,r14,cg124]
              have cg144 : 0 ≤ ((-1:ℤ) + fw + ((-1:ℤ) * g) + k + ((-1:ℤ) * kr) + th + ((-1:ℤ) * u1) + x) := by clear * - cg144raw; omega
              linarith only [cg140,cg144,r26,r15,r16,r18,d4ch1b1,d1ch0b1,r4,cg112,d2ch0b0,r23,r19,r11h1b0,r9,r3,cg118,r7,r2,d3ch0b0,r13,cg131,r25,r1,d0ch1b1,r14,r0]
            ·
              have cg150raw : 0 ≤ 2 * ((-1:ℤ) + a + fw + ((-1:ℤ) * g) + ((-3:ℤ) * m) + th + u0 + ((-1:ℤ) * u3)) + (1) := by linarith only [r0,r3,r4,r12,d4ch1b0z,r11h1b0,d4ch1b1,d0ch1b1]
              have cg150 : 0 ≤ ((-1:ℤ) + a + fw + ((-1:ℤ) * g) + ((-3:ℤ) * m) + th + u0 + ((-1:ℤ) * u3)) := by clear * - cg150raw; omega
              have cg152raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u1) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r26,negz]
              have cg152 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u1) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg152raw; omega
              have cg162raw : 0 ≤ 4 * ((3 * R) + a + ((-3:ℤ) * g1) + ((-1:ℤ) * m) + ((-1:ℤ) * u3)) + (3) := by linarith only [r7,d3b,r11h1b0,d4ch1b1]
              have cg162 : 0 ≤ ((3 * R) + a + ((-3:ℤ) * g1) + ((-1:ℤ) * m) + ((-1:ℤ) * u3)) := by clear * - cg162raw; omega
              have cg178raw : 0 ≤ 48 * ((-1:ℤ) + (3 * R) + a + ((-1:ℤ) * e2) + fw + ((-2:ℤ) * g) + ((-3:ℤ) * g1) + ((-2:ℤ) * m) + (2 * th) + u0 + ((-1:ℤ) * u3)) + (42) := by linarith only [r0,r3,r4,d3b,r23,r28,r11h1b0,d4ch1b1,d0ch1b1,cg150,cg162]
              have cg178 : 0 ≤ ((-1:ℤ) + (3 * R) + a + ((-1:ℤ) * e2) + fw + ((-2:ℤ) * g) + ((-3:ℤ) * g1) + ((-2:ℤ) * m) + (2 * th) + u0 + ((-1:ℤ) * u3)) := by clear * - cg178raw; omega
              have cg179raw : 0 ≤ 66 * ((3 * R) + (2 * V) + (2 * a) + ((-1:ℤ) * bb) + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + ((-2:ℤ) * g1) + ((-1:ℤ) * k) + ((-2:ℤ) * kr) + ((-3:ℤ) * m) + (2 * th) + u0 + (5 * u1) + ((-2:ℤ) * u3) + ((-1:ℤ) * wp) + ((-7:ℤ) * x) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) + (33) := by linarith only [r2,r3,r9,d3b,r12,r13,r14,r18,r19,r23,r25,r26,r11h1b0,d2ch0b0,d1ch0b1,d4ch1b1,d0ch1b1,d1ch0b0,cg152,cg162,cg178]
              have cg179 : 0 ≤ ((3 * R) + (2 * V) + (2 * a) + ((-1:ℤ) * bb) + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + ((-2:ℤ) * g1) + ((-1:ℤ) * k) + ((-2:ℤ) * kr) + ((-3:ℤ) * m) + (2 * th) + u0 + (5 * u1) + ((-2:ℤ) * u3) + ((-1:ℤ) * wp) + ((-7:ℤ) * x) + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) := by clear * - cg179raw; omega
              have cg182raw : 0 ≤ 66 * (1 + V + bb + ((-1:ℤ) * g1) + ((-1:ℤ) * sc) + ((-2:ℤ) * u1) + (3 * x)) + (33) := by linarith only [r9,r12,r18,r26,d2ch0b0,d1ch0b0]
              have cg182 : 0 ≤ (1 + V + bb + ((-1:ℤ) * g1) + ((-1:ℤ) * sc) + ((-2:ℤ) * u1) + (3 * x)) := by clear * - cg182raw; omega
              have cg184raw : 0 ≤ 54 * ((-1:ℤ) + (2 * R) + (2 * V) + (2 * a) + ((-1:ℤ) * bb) + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + ((-1:ℤ) * g1) + ((-3:ℤ) * kr) + ((-5:ℤ) * m) + (2 * th) + u0 + (4 * u1) + ((-2:ℤ) * u3) + ((-1:ℤ) * wp) + ((-5:ℤ) * x) + ((-1:ℤ) * zz)) + (42) := by linarith only [r2,r3,d3b,r13,r14,r23,r25,r26,r11h1b0,d1ch0b1,d4ch1b1,d0ch1b1,d1ch0b0,cg152,cg162,cg178,cg179]
              have cg184 : 0 ≤ ((-1:ℤ) + (2 * R) + (2 * V) + (2 * a) + ((-1:ℤ) * bb) + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + ((-1:ℤ) * g1) + ((-3:ℤ) * kr) + ((-5:ℤ) * m) + (2 * th) + u0 + (4 * u1) + ((-2:ℤ) * u3) + ((-1:ℤ) * wp) + ((-5:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg184raw; omega
              linarith only [cg184,r2,r3,r4,r14,r13,r23,r19,r25,d3ch1b0,d1ch0b1,d0ch1b1,d1ch0b0,r28,cg162,r10,cg182,r0]
        ·
          rcases d6c with d6ch0b0 | d6ch1b0
          ·
            have cg187raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u1) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r26,negz]
            have cg187 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u1) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg187raw; omega
            have cg189raw : 0 ≤ 6 * ((-1:ℤ) + ((-1:ℤ) * g) + th) + (5) := by linarith only [r3,r16,r28,d0ch1b0z]
            have cg189 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * g) + th) := by clear * - cg189raw; omega
            have cg191raw : 0 ≤ 6 * ((-1:ℤ) + ((-1:ℤ) * g) + m) + (3) := by linarith only [r3,r16,d0ch1b0z]
            have cg191 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * g) + m) := by clear * - cg191raw; omega
            have cg195raw : 0 ≤ 30 * (((-4:ℤ) * R) + V + ((-2:ℤ) * bb) + fw + (7 * g1) + ((-1:ℤ) * k) + m + sc + (12 * u1) + ((-1:ℤ) * u2) + ((-1:ℤ) * u6) + ((-1:ℤ) * u8) + ((-1:ℤ) * wp) + ((-15:ℤ) * x) + yd + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) + (15) := by linarith only [r2,r3,r5,r6,d2b,r9,r13,r17,r19,d6a,r21,r25,r29,d0ch1b0z,cg187]
            have cg195 : 0 ≤ (((-4:ℤ) * R) + V + ((-2:ℤ) * bb) + fw + (7 * g1) + ((-1:ℤ) * k) + m + sc + (12 * u1) + ((-1:ℤ) * u2) + ((-1:ℤ) * u6) + ((-1:ℤ) * u8) + ((-1:ℤ) * wp) + ((-15:ℤ) * x) + yd + ((-1:ℤ) * zd) + ((-1:ℤ) * zz)) := by clear * - cg195raw; omega
            have cg197raw : 0 ≤ 8 * ((-1:ℤ) + ((-2:ℤ) * R) + V + ((-1:ℤ) * bb) + fw + ((-1:ℤ) * g) + (4 * g1) + ((-1:ℤ) * kr) + (2 * m) + sc + (8 * u1) + ((-1:ℤ) * u2) + ((-1:ℤ) * u6) + ((-8:ℤ) * x) + yd + ((-1:ℤ) * zz)) + (6) := by linarith only [r1,r3,r5,r7,d2b,r14,r17,r21,r23,r26,d8bz,d0ch1b0z,cg189,cg195]
            have cg197 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * R) + V + ((-1:ℤ) * bb) + fw + ((-1:ℤ) * g) + (4 * g1) + ((-1:ℤ) * kr) + (2 * m) + sc + (8 * u1) + ((-1:ℤ) * u2) + ((-1:ℤ) * u6) + ((-8:ℤ) * x) + yd + ((-1:ℤ) * zz)) := by clear * - cg197raw; omega
            linarith only [r3,r7,r5,cg197,r19,r9,cg195,r14,cg189,d6ch0b0,r29,d2ch1b0,r25,r2,cg191,r21,r23,r1,r13,r26,r6,d8bz]
          ·
            rcases d4c with ⟨d4ch0b0,d4ch0b1⟩ | ⟨d4ch1b0,d4ch1b1⟩
            ·
              have cg201raw : 0 ≤ 2 * ((-1:ℤ) + fw + ((-1:ℤ) * g) + k + ((-1:ℤ) * kr) + m + ((-1:ℤ) * u1) + x) + (1) := by linarith only [r3,r4,r8,r14,d0ch1b0z]
              have cg201 : 0 ≤ ((-1:ℤ) + fw + ((-1:ℤ) * g) + k + ((-1:ℤ) * kr) + m + ((-1:ℤ) * u1) + x) := by clear * - cg201raw; omega
              linarith only [r1,r3,r14,r27,r25,r13,r24,r21,r23,r26,r16,negz,d1ch0b1,d6ch1b0,r11h1b0,r2,r18,r19,r7,d0ch1b0z,r28,d4ch0b1,r5,cg201]
            ·
              rcases d3c with d3ch0b0 | d3ch1b0
              ·
                have cg206raw : 0 ≤ 2 * ((-1:ℤ) + ((-1:ℤ) * g) + m) + (1) := by linarith only [r3,r16,d0ch1b0z]
                have cg206 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * g) + m) := by clear * - cg206raw; omega
                have cg211raw : 0 ≤ 240 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u1) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (120) := by linarith only [r26,negz]
                have cg211 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u1) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg211raw; omega
                have cg233raw : 0 ≤ 436 * (((-1:ℤ) * e2) + fw + k + ((-1:ℤ) * kr) + o + ((-1:ℤ) * u1) + x + ((-1:ℤ) * zz)) + (218) := by linarith only [r4,r7,r8,r14,r23]
                have cg233 : 0 ≤ (((-1:ℤ) * e2) + fw + k + ((-1:ℤ) * kr) + o + ((-1:ℤ) * u1) + x + ((-1:ℤ) * zz)) := by clear * - cg233raw; omega
                linarith only [r3,d6ch1b0,r27,d4ch1b1,r2,r13,r25,r24,r19,r15,d1ch0b1,r5,r23,r4,cg211,d3ch0b0,r28,cg206,r21,r26,r11h1b0,r0,d0ch1b1,r14,r16,r1,cg233,r18]
              ·
                have cg234raw : 0 ≤ 2 * (((-2:ℤ) * R) + (2 * g1) + ((-3:ℤ) * m) + th + u8 + ((-1:ℤ) * zz)) + (1) := by linarith only [r7,r28,d8bz,d3ch1b0,r11h1b0,d4ch1b1]
                have cg234 : 0 ≤ (((-2:ℤ) * R) + (2 * g1) + ((-3:ℤ) * m) + th + u8 + ((-1:ℤ) * zz)) := by clear * - cg234raw; omega
                have cg235raw : 0 ≤ 2 * (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) + (1) := by linarith only [r7,r16,r23]
                have cg235 : 0 ≤ (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) := by clear * - cg235raw; omega
                have cg238raw : 0 ≤ 6 * ((-1:ℤ) + ((-13:ℤ) * R) + ((-6:ℤ) * bb) + ((-1:ℤ) * e2) + (2 * fw) + (19 * g1) + ((-2:ℤ) * k) + ((-2:ℤ) * kr) + ((-3:ℤ) * m) + o + sc + th + (25 * u1) + ((-1:ℤ) * wp) + ((-40:ℤ) * x) + ((-3:ℤ) * zd) + ((-6:ℤ) * zz)) + (4) := by linarith only [r2,r3,r4,r5,r6,r7,d2a,r10,r13,r14,r16,r18,r19,r21,r25,r27,r28,negz,d3ch1b0,r11h1b0,d1ch0b1,d0ch1b0z,d6ch1b0,d4ch1b1,d2ch1b0]
                have cg238 : 0 ≤ ((-1:ℤ) + ((-13:ℤ) * R) + ((-6:ℤ) * bb) + ((-1:ℤ) * e2) + (2 * fw) + (19 * g1) + ((-2:ℤ) * k) + ((-2:ℤ) * kr) + ((-3:ℤ) * m) + o + sc + th + (25 * u1) + ((-1:ℤ) * wp) + ((-40:ℤ) * x) + ((-3:ℤ) * zd) + ((-6:ℤ) * zz)) := by clear * - cg238raw; omega
                have cg243raw : 0 ≤ 36 * (((-2:ℤ) * R) + (2 * g1) + ((-2:ℤ) * m) + ((-1:ℤ) * zz)) + (18) := by linarith only [r7,d3ch1b0,r11h1b0,d4ch1b1]
                have cg243 : 0 ≤ (((-2:ℤ) * R) + (2 * g1) + ((-2:ℤ) * m) + ((-1:ℤ) * zz)) := by clear * - cg243raw; omega
                linarith only [cg235,d0ch1b1,r25,r4,d2a,r21,r27,r12,d6ch1b0,r28,d2ch1b0,r23,r29,r0,r14,r3,cg238,r6,cg234,r18,cg243,r2,r5,d0ch1b0z,r19,d1ch0b1,r13]
      ·
        have d1ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d1ch1b0; omega
        rcases d2c with d2ch0b0 | d2ch1b0
        ·
          have cg244raw : 0 ≤ 2 * ((-1:ℤ) + fw + ((-1:ℤ) * g) + k + ((-1:ℤ) * kr) + th + ((-1:ℤ) * u1) + u8 + x) + (1) := by linarith only [r3,r4,r8,r14,r28,d8bz,d0ch1b0z]
          have cg244 : 0 ≤ ((-1:ℤ) + fw + ((-1:ℤ) * g) + k + ((-1:ℤ) * kr) + th + ((-1:ℤ) * u1) + u8 + x) := by clear * - cg244raw; omega
          have cg245raw : 0 ≤ 2 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u1) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (1) := by linarith only [r26,negz]
          have cg245 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u1) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg245raw; omega
          have cg252raw : 0 ≤ 480 * ((-1:ℤ) + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + (2 * g1) + k + ((-2:ℤ) * kr) + m + (2 * th) + ((-15:ℤ) * u5) + ((-1:ℤ) * wp) + ((-2:ℤ) * zz)) + (443) := by linarith only [r2,r3,r4,r7,r8,r13,r14,r19,d5a,r23,r24,r25,r26,r28,r29,d1ch1b0z,d0ch1b0z,d1ch1b1,cg244,cg245]
          have cg252 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + (2 * g1) + k + ((-2:ℤ) * kr) + m + (2 * th) + ((-15:ℤ) * u5) + ((-1:ℤ) * wp) + ((-2:ℤ) * zz)) := by clear * - cg252raw; omega
          have cg255raw : 0 ≤ 480 * (((-1:ℤ) * e2) + fw + k + ((-1:ℤ) * kr) + o + ((-1:ℤ) * u1) + x + ((-1:ℤ) * zz)) + (240) := by linarith only [r4,r7,r8,r14,r23]
          have cg255 : 0 ≤ (((-1:ℤ) * e2) + fw + k + ((-1:ℤ) * kr) + o + ((-1:ℤ) * u1) + x + ((-1:ℤ) * zz)) := by clear * - cg255raw; omega
          have cg258raw : 0 ≤ 2176 * (((-4:ℤ) * R) + ((-2:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (7 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + o + (8 * u1) + ((-8:ℤ) * u5) + ((-1:ℤ) * wp) + ((-14:ℤ) * x) + ((-1:ℤ) * zd) + ((-3:ℤ) * zz)) + (1088) := by linarith only [r2,r13,r19,d5a,r23,r24,r25,d1ch1b0z,d1ch1b1,cg245,cg255]
          have cg258 : 0 ≤ (((-4:ℤ) * R) + ((-2:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (7 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + o + (8 * u1) + ((-8:ℤ) * u5) + ((-1:ℤ) * wp) + ((-14:ℤ) * x) + ((-1:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg258raw; omega
          have cg260raw : 0 ≤ 2176 * (1 + ((-2:ℤ) * R) + ((-1:ℤ) * V) + a + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + (5 * g1) + ((-1:ℤ) * kr) + sc + th + (4 * u1) + ((-1:ℤ) * u2) + ((-16:ℤ) * u5) + ((-1:ℤ) * wp) + ((-8:ℤ) * x) + zd + ((-2:ℤ) * zz)) + (2082) := by linarith only [r2,r3,d2a,r9,r12,r13,r14,r19,d5a,r23,r24,r25,r26,d8bz,r29,d1ch1b0z,d0ch1b0z,d1ch1b1,cg245,cg252,cg255]
          have cg260 : 0 ≤ (1 + ((-2:ℤ) * R) + ((-1:ℤ) * V) + a + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + (5 * g1) + ((-1:ℤ) * kr) + sc + th + (4 * u1) + ((-1:ℤ) * u2) + ((-16:ℤ) * u5) + ((-1:ℤ) * wp) + ((-8:ℤ) * x) + zd + ((-2:ℤ) * zz)) := by clear * - cg260raw; omega
          have cg267raw : 0 ≤ 120 * ((-1:ℤ) + ((-2:ℤ) * R) + ((-1:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (4 * g1) + ((-1:ℤ) * kr) + o + (4 * u1) + ((-12:ℤ) * u5) + ((-1:ℤ) * wp) + ((-6:ℤ) * x) + ((-2:ℤ) * zz)) + (60) := by linarith only [r2,d5a,r26,d1ch1b0z,d1ch1b1,cg255,cg258]
          have cg267 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * R) + ((-1:ℤ) * bb) + ((-2:ℤ) * e2) + fw + (4 * g1) + ((-1:ℤ) * kr) + o + (4 * u1) + ((-12:ℤ) * u5) + ((-1:ℤ) * wp) + ((-6:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg267raw; omega
          have cg268raw : 0 ≤ 2 * ((-1:ℤ) + fw + ((-1:ℤ) * g) + k + m + ((-1:ℤ) * u1) + ((-1:ℤ) * u8) + x) + (1) := by linarith only [r3,r4,r8,r29,d0ch1b0z]
          have cg268 : 0 ≤ ((-1:ℤ) + fw + ((-1:ℤ) * g) + k + m + ((-1:ℤ) * u1) + ((-1:ℤ) * u8) + x) := by clear * - cg268raw; omega
          have cg288raw : 0 ≤ 360 * ((-1:ℤ) + ((-3:ℤ) * R) + ((-2:ℤ) * bb) + ((-1:ℤ) * e2) + fw + (6 * g1) + ((-1:ℤ) * kr) + o + (9 * u1) + ((-8:ℤ) * u5) + ((-15:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) + (180) := by linarith only [r4,r8,r14,r18,d5a,r23,cg245]
          have cg288 : 0 ≤ ((-1:ℤ) + ((-3:ℤ) * R) + ((-2:ℤ) * bb) + ((-1:ℤ) * e2) + fw + (6 * g1) + ((-1:ℤ) * kr) + o + (9 * u1) + ((-8:ℤ) * u5) + ((-15:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) := by clear * - cg288raw; omega
          have cg297raw : 0 ≤ 72 * ((-1:ℤ) + ((-2:ℤ) * R) + V + ((-1:ℤ) * bb) + ((-1:ℤ) * e2) + (2 * fw) + (4 * g1) + k + ((-2:ℤ) * kr) + o + (4 * u1) + ((-12:ℤ) * u5) + ((-1:ℤ) * wp) + ((-5:ℤ) * x) + ((-1:ℤ) * zz)) + (36) := by linarith only [r2,r4,r8,r13,r14,d5a,r25,r26,d1ch1b1,cg288]
          have cg297 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * R) + V + ((-1:ℤ) * bb) + ((-1:ℤ) * e2) + (2 * fw) + (4 * g1) + k + ((-2:ℤ) * kr) + o + (4 * u1) + ((-12:ℤ) * u5) + ((-1:ℤ) * wp) + ((-5:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg297raw; omega
          have cg309raw : 0 ≤ 4 * ((-1:ℤ) + ((-2:ℤ) * R) + ((-2:ℤ) * e2) + fw + (4 * g1) + ((-2:ℤ) * kr) + o + (2 * u1) + ((-17:ℤ) * u5) + ((-1:ℤ) * wp) + ((-3:ℤ) * x) + ((-2:ℤ) * zz)) + (2) := by linarith only [r13,r14,r18,r19,d5a,r23,r24,r25,d1ch1b0z,cg267]
          have cg309 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * R) + ((-2:ℤ) * e2) + fw + (4 * g1) + ((-2:ℤ) * kr) + o + (2 * u1) + ((-17:ℤ) * u5) + ((-1:ℤ) * wp) + ((-3:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg309raw; omega
          have cg314raw : 0 ≤ 6 * ((-1:ℤ) + ((-3:ℤ) * R) + a + ((-5:ℤ) * e2) + (3 * fw) + (7 * g1) + k + ((-3:ℤ) * kr) + (3 * o) + sc + (5 * u1) + ((-1:ℤ) * u2) + ((-28:ℤ) * u5) + ((-2:ℤ) * wp) + ((-6:ℤ) * x) + zd + ((-4:ℤ) * zz)) + (4) := by linarith only [r2,r4,r8,d2a,r9,r12,r13,d5a,r23,r25,r26,d1ch1b0z,d1ch1b1,cg255,cg267,cg309]
          have cg314 : 0 ≤ ((-1:ℤ) + ((-3:ℤ) * R) + a + ((-5:ℤ) * e2) + (3 * fw) + (7 * g1) + k + ((-3:ℤ) * kr) + (3 * o) + sc + (5 * u1) + ((-1:ℤ) * u2) + ((-28:ℤ) * u5) + ((-2:ℤ) * wp) + ((-6:ℤ) * x) + zd + ((-4:ℤ) * zz)) := by clear * - cg314raw; omega
          linarith only [cg314,cg297,r20,r3,r4,r8,cg268,r14,r25,r28,d1ch1b1,r2,r9,r13,d2ch0b0,r18,r12,cg260,r29,r26,r19,d8bz,r23]
        ·
          rcases d6c with d6ch0b0 | d6ch1b0
          ·
            have cg320raw : 0 ≤ 2 * ((-1:ℤ) + ((-1:ℤ) * g) + th + u8) + (1) := by linarith only [r3,r16,r28,d8bz,d0ch1b0z]
            have cg320 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * g) + th + u8) := by clear * - cg320raw; omega
            have cg321raw : 0 ≤ 60 * ((-2:ℤ) + ((-10:ℤ) * R) + ((-8:ℤ) * bb) + ((-1:ℤ) * e2) + fw + ((-1:ℤ) * g) + (18 * g1) + ((-3:ℤ) * k) + ((-1:ℤ) * kr) + th + (32 * u1) + ((-1:ℤ) * wp) + ((-50:ℤ) * x) + ((-4:ℤ) * zd) + ((-5:ℤ) * zz)) + (44) := by linarith only [r2,r3,r5,r13,r14,r21,r23,r25,r28,d8bz,r29,negz,d1ch1b0z,d0ch1b0z,d6ch0b0]
            have cg321 : 0 ≤ ((-2:ℤ) + ((-10:ℤ) * R) + ((-8:ℤ) * bb) + ((-1:ℤ) * e2) + fw + ((-1:ℤ) * g) + (18 * g1) + ((-3:ℤ) * k) + ((-1:ℤ) * kr) + th + (32 * u1) + ((-1:ℤ) * wp) + ((-50:ℤ) * x) + ((-4:ℤ) * zd) + ((-5:ℤ) * zz)) := by clear * - cg321raw; omega
            have cg325raw : 0 ≤ 66 * (1 + ((-3:ℤ) * R) + ((-1:ℤ) * V) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + (3 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + m + o + ((-1:ℤ) * wp) + ((-4:ℤ) * x) + ((-2:ℤ) * zz)) + (35) := by linarith only [r2,r3,r5,r6,r9,r13,r14,r16,r19,r21,r23,r25,r26,d8bz,r29,d1ch1b0z,d0ch1b0z,d6ch0b0,d2ch1b0,cg321]
            have cg325 : 0 ≤ (1 + ((-3:ℤ) * R) + ((-1:ℤ) * V) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + (3 * g1) + ((-1:ℤ) * k) + ((-1:ℤ) * kr) + m + o + ((-1:ℤ) * wp) + ((-4:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg325raw; omega
            linarith only [r3,r9,r13,r23,r19,r25,d8bz,d1ch1b0z,d6ch0b0,d0ch1b0z,d2ch1b0,r26,cg320,cg321,r14,r29,cg325,r21,r2,r6,r5]
          ·
            have cg330raw : 0 ≤ 2 * ((-1:ℤ) + fw + ((-1:ℤ) * g) + k + ((-1:ℤ) * kr) + th + ((-1:ℤ) * u1) + u8 + x) + (1) := by linarith only [r3,r4,r8,r14,r28,d8bz,d0ch1b0z]
            have cg330 : 0 ≤ ((-1:ℤ) + fw + ((-1:ℤ) * g) + k + ((-1:ℤ) * kr) + th + ((-1:ℤ) * u1) + u8 + x) := by clear * - cg330raw; omega
            have cg342raw : 0 ≤ 3104 * ((-1:ℤ) + fw + o + u0) + (1552) := by linarith only [r0,r4,r16,d0ch1b0z,d0ch1b1]
            have cg342 : 0 ≤ ((-1:ℤ) + fw + o + u0) := by clear * - cg342raw; omega
            have cg348raw : 0 ≤ 8 * ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u1) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) + (4) := by linarith only [r26,negz]
            have cg348 : 0 ≤ ((-1:ℤ) + ((-6:ℤ) * R) + ((-5:ℤ) * bb) + (11 * g1) + ((-2:ℤ) * k) + (20 * u1) + ((-32:ℤ) * x) + ((-2:ℤ) * zd) + ((-3:ℤ) * zz)) := by clear * - cg348raw; omega
            have cg350raw : 0 ≤ 96 * ((-1:ℤ) + ((-3:ℤ) * R) + ((-3:ℤ) * e2) + (3 * fw) + ((-1:ℤ) * g) + (4 * g1) + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + (2 * o) + sc + th + u0 + (2 * u1) + ((-9:ℤ) * u5) + ((-1:ℤ) * wp) + ((-4:ℤ) * x) + ((-2:ℤ) * zz)) + (63) := by linarith only [r0,r2,r3,r4,r5,r6,r8,d2a,r9,r13,r14,r18,r19,d5a,r21,r23,r25,r26,r27,d8bz,r29,negz,d1ch1b0z,d6ch1b0,d0ch1b1,d2ch1b0,cg342]
            have cg350 : 0 ≤ ((-1:ℤ) + ((-3:ℤ) * R) + ((-3:ℤ) * e2) + (3 * fw) + ((-1:ℤ) * g) + (4 * g1) + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + (2 * o) + sc + th + u0 + (2 * u1) + ((-9:ℤ) * u5) + ((-1:ℤ) * wp) + ((-4:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg350raw; omega
            have cg354raw : 0 ≤ 2 * ((-1:ℤ) + ((-3:ℤ) * R) + ((-2:ℤ) * bb) + ((-1:ℤ) * e2) + (6 * g1) + ((-1:ℤ) * k) + o + (10 * u1) + ((-8:ℤ) * u5) + ((-16:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) + (1) := by linarith only [r16,r18,d5a,r23,cg348]
            have cg354 : 0 ≤ ((-1:ℤ) + ((-3:ℤ) * R) + ((-2:ℤ) * bb) + ((-1:ℤ) * e2) + (6 * g1) + ((-1:ℤ) * k) + o + (10 * u1) + ((-8:ℤ) * u5) + ((-16:ℤ) * x) + ((-1:ℤ) * zd) + ((-2:ℤ) * zz)) := by clear * - cg354raw; omega
            have cg359raw : 0 ≤ 36 * (((-2:ℤ) * R) + ((-1:ℤ) * V) + bb + ((-3:ℤ) * e2) + (3 * fw) + ((-2:ℤ) * g) + (2 * g1) + k + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + (2 * o) + (2 * th) + u0 + ((-2:ℤ) * u1) + ((-5:ℤ) * u5) + ((-1:ℤ) * wp) + ((-2:ℤ) * zz)) + (10) := by linarith only [r2,r3,r4,r6,r8,r9,r13,r14,r16,r18,r23,r25,r28,d8bz,r29,d1ch1b0z,d0ch1b1,d1ch1b1,d2ch1b0,cg350]
            have cg359 : 0 ≤ (((-2:ℤ) * R) + ((-1:ℤ) * V) + bb + ((-3:ℤ) * e2) + (3 * fw) + ((-2:ℤ) * g) + (2 * g1) + k + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + (2 * o) + (2 * th) + u0 + ((-2:ℤ) * u1) + ((-5:ℤ) * u5) + ((-1:ℤ) * wp) + ((-2:ℤ) * zz)) := by clear * - cg359raw; omega
            have cg360raw : 0 ≤ 260 * ((-1:ℤ) + ((-5:ℤ) * R) + ((-5:ℤ) * e2) + (4 * fw) + ((-2:ℤ) * g) + (7 * g1) + k + ((-3:ℤ) * kr) + ((-3:ℤ) * m) + (3 * o) + (2 * sc) + (3 * th) + (2 * u0) + (6 * u1) + ((-1:ℤ) * u2) + ((-14:ℤ) * u5) + ((-2:ℤ) * wp) + ((-8:ℤ) * x) + ((-3:ℤ) * zz)) + (50) := by linarith only [r2,r3,r5,r6,d2a,r9,r13,r14,r19,d5a,r21,r23,r25,r27,d8bz,r29,d1ch1b0z,d6ch1b0,d0ch1b1,d1ch1b1,d2ch1b0,cg330,cg342,cg350,cg354,cg359]
            have cg360 : 0 ≤ ((-1:ℤ) + ((-5:ℤ) * R) + ((-5:ℤ) * e2) + (4 * fw) + ((-2:ℤ) * g) + (7 * g1) + k + ((-3:ℤ) * kr) + ((-3:ℤ) * m) + (3 * o) + (2 * sc) + (3 * th) + (2 * u0) + (6 * u1) + ((-1:ℤ) * u2) + ((-14:ℤ) * u5) + ((-2:ℤ) * wp) + ((-8:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg360raw; omega
            linarith only [d1ch1b0z,r20,r19,r14,d1ch1b1,cg354,r16,r4,d0ch1b1,r13,d6ch1b0,r21,d2ch1b0,r3,r9,r29,d2a,r6,cg342,r8,r27,cg359,r25,r2,cg360,r23,d8bz,r5]
theorem adaptiveEasyExt6412 (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc bb : ℤ)
    (hs19 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (hs8 : (wp ≥ 0))
    (hs34 : (x = (e2 + wp)))
    (hs17 : (th = (o + (2 * g))))
    (hs33 : (loss = (-(o + (2 * fw)))))
    (hs26 : (fw = ((sr - o) - g)))
    (hs5 : (yd ≥ 0))
    (hs14 : (zz ≤ 1))
    (hden : (((((2 * (max 0 (-V))) - (2 * x)) + loss) - k) ≤ 0))
    (hblockq : ((min (((((((4 * (max 0 (-V))) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) (((((((((4 * (max 0 (-V))) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V)) ≤ (bb + 3)))
    (hcomb : (((4 * (max 0 (-V))) - bb) ≤ ((((((7 * x) - g1) - (2 * (loss - k))) + 0) - 0) - 0)))
    (hs39 : ((m > 0) → ((min 0 (min (((h + 0) + 0) - (2 * m)) (((a + 0) + zz) + (4 * (R - g1))))) ≤ ((a + 0) - (4 * m)))))
    (hs0 : (a ≥ 0))
    (hs27 : (fw = ((wp + R) - g1)))
    (hs28 : (k = (2 * kr)))
    (hs1 : (h ≥ 0))
    (hs2 : (o ≥ 0))
    (hs3 : (g ≥ 0))
    (hnonneg : (bb ≥ 0))
    (hs36 : (sc = ((k + R) - g1)))
    (hs41 : ((g1 % 16) = 0))
    (hs32 : ((min kr po) ≤ sr))
    (hs31 : ((min po sr) ≤ kr))
    (hs16 : (o = ((2 * e2) + zz)))
    (hblockzero : ((((((4 * (max 0 (-V))) + 0) + V) + sc) + zz) ≤ (bb + 3)))
    (hs35 : (V = (kr - (2 * x))))
    (hs6 : (zd ≥ 0))
    (hs29 : (po = (a + (2 * R))))
    (hs10 : (m ≤ (2 * th)))
    (hs18 : (k ≥ ((2 * ((m + 1) / 2)) - 0))) : (((22 * g1) + (40 * (max 0 (-V)))) ≤ (((((((((64 * x) + (6 * zz)) + (5 * zd)) + (4 * k)) + (12 * R)) + (10 * bb)) - 0) + 0) + 0)) := by
  let u0 : ℤ := (max 0 ((2 * m) - th))
  let u1 : ℤ := (max 0 (-V))
  let u2 : ℤ := (min (((((((4 * u1) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) (((((((((4 * u1) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V))
  let u3 : ℤ := (min (((h + 0) + 0) - (2 * m)) (((a + 0) + zz) + (4 * (R - g1))))
  let u4 : ℤ := (min 0 u3)
  let u5 : ℤ := (g1 / 16)
  let u6 : ℤ := (min kr po)
  let u7 : ℤ := (min po sr)
  let u8 : ℤ := ((m + 1) / 2)
  have r0 : (loss ≤ (u0 + 0)) := hs19
  have r1 : (wp ≥ 0) := hs8
  have r2 : (x = (e2 + wp)) := hs34
  have r3 : (th = (o + (2 * g))) := hs17
  have r4 : (loss = (-(o + (2 * fw)))) := hs33
  have r5 : (fw = ((sr - o) - g)) := hs26
  have r6 : (yd ≥ 0) := hs5
  have r7 : (zz ≤ 1) := hs14
  have r8 : (((((2 * u1) - (2 * x)) + loss) - k) ≤ 0) := hden
  have d2a : (u2 ≤ (((((((4 * u1) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V)) := by
    clear * - u2
    unfold u2
    first | omega | (split <;> omega)
  have d2b : (u2 ≤ (((((((((4 * u1) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V)) := by
    clear * - u2
    unfold u2
    first | omega | (split <;> omega)
  have r9 : (u2 ≤ (bb + 3)) := hblockq
  have r10 : (((4 * u1) - bb) ≤ ((((((7 * x) - g1) - (2 * (loss - k))) + 0) - 0) - 0)) := hcomb
  have d3b : (u3 ≤ (((a + 0) + zz) + (4 * (R - g1)))) := by
    clear * - u3
    unfold u3
    first | omega | (split <;> omega)
  have r12 : (a ≥ 0) := hs0
  have r13 : (fw = ((wp + R) - g1)) := hs27
  have r14 : (k = (2 * kr)) := hs28
  have r15 : (h ≥ 0) := hs1
  have r16 : (o ≥ 0) := hs2
  have r17 : (g ≥ 0) := hs3
  have r18 : (bb ≥ 0) := hnonneg
  have r19 : (sc = ((k + R) - g1)) := hs36
  have d5a : ((g1 - (16 * u5)) ≥ 0) := by
    clear * - u5
    unfold u5
    first | omega | (split <;> omega)
  have r20 : ((g1 - (16 * u5)) = 0) := by
    clear * - hs41 u5
    first | exact hs41 | (change ((g1 - (16 * u5)) = 0) at hs41; omega) | (dsimp only [u5]; omega)
  have d6a : (u6 ≤ kr) := by
    clear * - u6
    unfold u6
    first | omega | (split <;> omega)
  have r21 : (u6 ≤ sr) := hs32
  have d7a : (u7 ≤ po) := by
    clear * - u7
    unfold u7
    first | omega | (split <;> omega)
  have d7b : (u7 ≤ sr) := by
    clear * - u7
    unfold u7
    first | omega | (split <;> omega)
  have r22 : (u7 ≤ kr) := hs31
  have r23 : (o = ((2 * e2) + zz)) := hs16
  have r24 : ((((((4 * u1) + 0) + V) + sc) + zz) ≤ (bb + 3)) := hblockzero
  have r25 : (V = (kr - (2 * x))) := hs35
  have r26 : (zd ≥ 0) := hs6
  have r27 : (po = (a + (2 * R))) := hs29
  have r28 : (m ≤ (2 * th)) := hs10
  have d8b : (2 > ((m + 1) - (2 * u8))) := by
    clear * - u8
    unfold u8
    first | omega | (split <;> omega)
  have r29 : (k ≥ ((2 * u8) - 0)) := hs18
  have d0c : ((((2 * m) - th) ≤ 0) ∧ (0 = u0)) ∨ ((¬ (((2 * m) - th) ≤ 0)) ∧ (u0 = ((2 * m) - th))) := by
    clear * - u0
    unfold u0
    first | omega | (split <;> omega)
  have d1c : (((-V) ≤ 0) ∧ (0 = u1)) ∨ ((¬ ((-V) ≤ 0)) ∧ (u1 = (-V))) := by
    clear * - u1
    unfold u1
    first | omega | (split <;> omega)
  have d2c : ((u2 = (((((((4 * u1) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V))) ∨ ((u2 = (((((((((4 * u1) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V))) := by
    clear * - u2
    unfold u2
    first | omega | (split <;> omega)
  have d3c : ((u3 = (((h + 0) + 0) - (2 * m)))) ∨ ((u3 = (((a + 0) + zz) + (4 * (R - g1))))) := by
    clear * - u3
    unfold u3
    first | omega | (split <;> omega)
  have d4c : ((u3 ≥ 0) ∧ (0 = u4)) ∨ ((¬ (u3 ≥ 0)) ∧ (u4 = u3)) := by
    clear * - u4
    unfold u4
    first | omega | (split <;> omega)
  have r11 : ((0 ≥ m)) ∨ ((u4 ≤ ((a + 0) - (4 * m)))) := by
    clear * - hs39 u4
    first | exact hs39 | (change ((m > 0) → (u4 ≤ ((a + 0) - (4 * m)))) at hs39; omega) | (dsimp only [u4]; omega)
  have d6c : ((u6 = kr)) ∨ ((u6 = po)) := by
    clear * - u6
    unfold u6
    first | omega | (split <;> omega)
  have d7c : ((u7 = po)) ∨ ((u7 = sr)) := by
    clear * - u7
    unfold u7
    first | omega | (split <;> omega)
  exact algebraicCut a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc bb u0 u1 u2 u3 u4 u5 u6 u7 u8 r0 r1 r2 r3 r4 r5 r6 r7 r8 d2a d2b r9 r10 d3b r12 r13 r14 r15 r16 r17 r18 r19 d5a r20 d6a r21 d7a d7b r22 r23 r24 r25 r26 r27 r28 d8b r29 d0c d1c d2c d3c d4c r11 d6c d7c
#print axioms adaptiveEasyExt6412
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
