import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
private theorem algebraicCut (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc bb u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 : ℤ)
    (d0a : (((m + 1) - (2 * u0)) ≥ 0))
    (d0b : (2 > ((m + 1) - (2 * u0))))
    (d1a : (u1 ≤ u0))
    (d1b : (u1 ≤ (th - m)))
    (r0 : ((u1 - 0) ≤ (a + (2 * R))))
    (d3a : ((g1 - (16 * u3)) ≥ 0))
    (r2 : ((g1 - (16 * u3)) = 0))
    (r3 : (o = ((2 * e2) + zz)))
    (r4 : ((a + h) = ((2 * o) + yy)))
    (r5 : (zz ≤ 1))
    (d4a : (u4 ≤ (((h + 0) + 0) - (2 * m))))
    (d4b : (u4 ≤ (((a + 0) + zz) + (4 * (R - g1)))))
    (r7 : (zz ≥ 0))
    (r8 : (yy ≤ 1))
    (r10 : (m ≤ (2 * th)))
    (r12 : (sc = ((k + R) - g1)))
    (r13 : (m ≥ 0))
    (r14 : (((4 * u8) - bb) ≤ ((((((7 * x) - g1) - (2 * (loss - k))) + 0) - 0) - 0)))
    (r15 : (x = (e2 + wp)))
    (r16 : (V = (kr - (2 * x))))
    (r17 : (wp ≥ 0))
    (r18 : (loss = (-(o + (2 * fw)))))
    (r19 : (P ≥ 0))
    (d9a : (u9 ≤ kr))
    (d9b : (u9 ≤ po))
    (r20 : (u9 ≤ sr))
    (r22 : (bb ≥ 0))
    (r23 : (((((2 * u8) - (2 * x)) + loss) - k) ≤ 0))
    (r25 : (yd ≥ 0))
    (r26 : (po = (a + (2 * R))))
    (r27 : (k = (2 * kr)))
    (r28 : (fw = ((wp + R) - g1)))
    (r29 : (g ≥ 0))
    (r30 : (fw = ((sr - o) - g)))
    (r31 : (o ≥ 0))
    (r33 : (h ≥ 0))
    (r34 : ((((((4 * u8) + 0) + V) + sc) + zz) ≤ (bb + 3)))
    (d12a : (u12 ≤ (g + zd)))
    (r35 : (u12 ≤ wp))
    (r36 : (P = (e2 + (2 * wp))))
    (d14a : (((u13 + 1) - (2 * u14)) ≥ 0))
    (d14b : (2 > ((u13 + 1) - (2 * u14))))
    (r37 : ((((g - 0) - R) - u14) ≤ P))
    (r38 : (loss ≤ (u15 + 0)))
    (r40 : (a ≥ 0))
    (r41 : (th = (o + (2 * g))))
    (r42 : (k ≥ ((2 * u0) - 0)))
    (d16a : (u16 ≤ (((((((4 * u8) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V)))
    (d16b : (u16 ≤ (((((((((4 * u8) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V)))
    (r43 : (u16 ≤ (bb + 3)))
    (d17a : ((bb - (4 * u17)) ≥ 0))
    (r44 : ((bb - (4 * u17)) = 0))
    (d1c : ((u1 = u0)) ∨ ((u1 = (th - m))))
    (d4c : ((u4 = (((h + 0) + 0) - (2 * m)))) ∨ ((u4 = (((a + 0) + zz) + (4 * (R - g1))))))
    (d5c : ((u4 ≥ 0) ∧ (0 = u5)) ∨ ((¬ (u4 ≥ 0)) ∧ (u5 = u4)))
    (r6 : ((0 ≥ m)) ∨ ((u5 ≤ ((a + 0) - (4 * m)))))
    (r11 : ((g1 = 0)) ∨ ((zd = 0)))
    (d8c : (((-V) ≤ 0) ∧ (0 = u8)) ∨ ((¬ ((-V) ≤ 0)) ∧ (u8 = (-V))))
    (d9c : ((u9 = kr)) ∨ ((u9 = po)))
    (d12c : ((u12 = (g + zd))) ∨ ((u12 = (g1 + yd))))
    (d13c : (((((th - u0) - h) - 0) ≤ 0) ∧ (0 = u13)) ∨ ((¬ ((((th - u0) - h) - 0) ≤ 0)) ∧ (u13 = (((th - u0) - h) - 0))))
    (d15c : ((((2 * m) - th) ≤ 0) ∧ (0 = u15)) ∨ ((¬ (((2 * m) - th) ≤ 0)) ∧ (u15 = ((2 * m) - th))))
    (d16c : ((u16 = (((((((4 * u8) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V))) ∨ ((u16 = (((((((((4 * u8) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V)))) : (((15 * g1) + (44 * u8)) ≤ (((((52 * x) + (4 * R)) + (11 * bb)) + 0) - 0)) := by
  by_contra neg
  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
  have d14bz : (((-1:ℤ) * u13) + (2 * u14)) ≥ 0 := by clear * - d14b; omega
  have negz : ((-1:ℤ) + (15 * g1) + (44 * u8) + ((-52:ℤ) * x) + ((-4:ℤ) * R) + ((-11:ℤ) * bb)) ≥ 0 := by clear * - neg; omega
  rcases d8c with ⟨d8ch0b0,d8ch0b1⟩ | ⟨d8ch1b0,d8ch1b1⟩
  ·
    rcases r11 with r11h0b0 | r11h1b0
    ·
      rcases d15c with ⟨d15ch0b0,d15ch0b1⟩ | ⟨d15ch1b0,d15ch1b1⟩
      ·
        have cg1raw : 0 ≤ 4 * ((-1:ℤ) + ((-2:ℤ) * bb) + (4 * g1) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) + (3) := by linarith only [r22,negz,r11h0b0]
        have cg1 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * bb) + (4 * g1) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) := by clear * - cg1raw; omega
        have cg5raw : 0 ≤ 24 * ((-1:ℤ) + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-2:ℤ) * x) + ((-1:ℤ) * wp) + fw + ((-1:ℤ) * R) + (2 * g1) + u8) + (22) := by linarith only [r3,r5,r15,r18,r22,r28,r38,d8ch0b1,r11h0b0,d15ch0b1,cg1]
        have cg5 : 0 ≤ ((-1:ℤ) + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-2:ℤ) * x) + ((-1:ℤ) * wp) + fw + ((-1:ℤ) * R) + (2 * g1) + u8) := by clear * - cg5raw; omega
        linarith only [cg5,r11h0b0,d8ch0b1,r36,r31,r28,r19,r15,r5,r3]
      ·
        have d15ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d15ch1b0; omega
        rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
        ·
          have cg9raw : 0 ≤ 4 * ((-1:ℤ) + ((-2:ℤ) * bb) + (4 * g1) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) + (3) := by linarith only [r22,negz,r11h0b0]
          have cg9 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * bb) + (4 * g1) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) := by clear * - cg9raw; omega
          have cg13raw : 0 ≤ 13 * ((-1:ℤ) + P + u8 + g1 + ((-2:ℤ) * x)) + (12) := by linarith only [r19,r22,r29,d14a,r37,d8ch0b1,r11h0b0,d13ch0b1,cg9]
          have cg13 : 0 ≤ ((-1:ℤ) + P + u8 + g1 + ((-2:ℤ) * x)) := by clear * - cg13raw; omega
          linarith only [cg13,r11h0b0,d8ch0b1,r36,r31,r15,r5,r3]
        ·
          have d13ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d13ch1b0; omega
          have cg20raw : 0 ≤ 6 * ((-1:ℤ) + u0) + (2) := by linarith only [d0bz,r33,d15ch1b0z,d13ch1b0z]
          have cg20 : 0 ≤ ((-1:ℤ) + u0) := by clear * - cg20raw; omega
          linarith only [d13ch1b1,r42,r41,r33,cg20,r37,d14a,r34,r27,r16,r12,r11h0b0,negz,d8ch0b1,r36,r31,r22,r19,r15,r3]
    ·
      rcases d1c with d1ch0b0 | d1ch1b0
      ·
        rcases d9c with d9ch0b0 | d9ch1b0
        ·
          rcases d16c with d16ch0b0 | d16ch1b0
          ·
            have cg23raw : 0 ≤ 4 * ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) + (3) := by linarith only [d3a,r22,negz]
            have cg23 : 0 ≤ ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) := by clear * - cg23raw; omega
            by_cases sp27 : (e2 ≤ (-1:ℤ))
            ·
              linarith only [sp27,r31,r5,r3]
            ·
              have sp27z : e2 ≥ 0 := by clear * - sp27; omega
              have cg43raw : 0 ≤ 4 * (((-2:ℤ) * R) + V + ((-1:ℤ) * kr) + (3 * x) + ((-1:ℤ) * u9) + po + ((-1:ℤ) * a) + bb + ((-3:ℤ) * u17) + ((-1:ℤ) * u8)) + (3) := by linarith only [r12,r16,d9a,d9b,r26,r27,r43,d17a,r11h1b0,d16ch0b0]
              have cg43 : 0 ≤ (((-2:ℤ) * R) + V + ((-1:ℤ) * kr) + (3 * x) + ((-1:ℤ) * u9) + po + ((-1:ℤ) * a) + bb + ((-3:ℤ) * u17) + ((-1:ℤ) * u8)) := by clear * - cg43raw; omega
              have cg44raw : 0 ≤ 4 * ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + ((-3:ℤ) * u17) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) + (3) := by linarith only [d3a,d17a,negz]
              have cg44 : 0 ≤ ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + ((-3:ℤ) * u17) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) := by clear * - cg44raw; omega
              have cg53raw : 0 ≤ 2 * (1 + bb + V + ((-2:ℤ) * u8) + ((-1:ℤ) * g1) + (3 * x) + ((-1:ℤ) * sc)) + (1) := by linarith only [r22,r40,r43,r11h1b0,d8ch0b0,d16ch0b0]
              have cg53 : 0 ≤ (1 + bb + V + ((-2:ℤ) * u8) + ((-1:ℤ) * g1) + (3 * x) + ((-1:ℤ) * sc)) := by clear * - cg53raw; omega
              have cg54raw : 0 ≤ 24 * (2 + ((-11:ℤ) * u3) + ((-1:ℤ) * sc) + ((-1:ℤ) * R) + (2 * V) + ((-2:ℤ) * kr) + (5 * x) + bb + ((-3:ℤ) * u8)) + (19) := by linarith only [d3a,r12,r16,r22,r27,r40,r43,r11h1b0,d8ch0b0,d8ch0b1,d16ch0b0,cg23]
              have cg54 : 0 ≤ (2 + ((-11:ℤ) * u3) + ((-1:ℤ) * sc) + ((-1:ℤ) * R) + (2 * V) + ((-2:ℤ) * kr) + (5 * x) + bb + ((-3:ℤ) * u8)) := by clear * - cg54raw; omega
              have cg60raw : 0 ≤ 60 * ((-1:ℤ) + (4 * g1) + ((-7:ℤ) * u3) + ((-1:ℤ) * R) + ((-10:ℤ) * x) + V + ((-1:ℤ) * kr) + ((-1:ℤ) * bb) + (10 * u8)) + (6) := by linarith only [d3a,r12,r15,r16,r17,r22,r27,d8ch0b0,d8ch0b1,cg23,sp27z,cg53]
              have cg60 : 0 ≤ ((-1:ℤ) + (4 * g1) + ((-7:ℤ) * u3) + ((-1:ℤ) * R) + ((-10:ℤ) * x) + V + ((-1:ℤ) * kr) + ((-1:ℤ) * bb) + (10 * u8)) := by clear * - cg60raw; omega
              have cg63raw : 0 ≤ 1061 * ((-1:ℤ) + (2 * g1) + ((-5:ℤ) * u3) + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + x + k + (2 * u8) + bb + ((-1:ℤ) * wp) + (2 * V) + ((-3:ℤ) * kr) + fw + ((-1:ℤ) * u9) + po + ((-1:ℤ) * a) + ((-3:ℤ) * R) + ((-6:ℤ) * u17)) + (915) := by linarith only [d3a,r3,r5,r14,r15,r16,r18,d9a,r26,r27,r28,d17a,d8ch0b0,d8ch0b1,cg43,cg44,cg60]
              have cg63 : 0 ≤ ((-1:ℤ) + (2 * g1) + ((-5:ℤ) * u3) + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + x + k + (2 * u8) + bb + ((-1:ℤ) * wp) + (2 * V) + ((-3:ℤ) * kr) + fw + ((-1:ℤ) * u9) + po + ((-1:ℤ) * a) + ((-3:ℤ) * R) + ((-6:ℤ) * u17)) := by clear * - cg63raw; omega
              linarith only [cg63,cg54,sp27z,d9ch0b0,r26,r14,r17,r2,r27,r16,r12,d8ch0b1,r44,r28,r22,r18,r15,r5,r3]
          ·
            rcases d12c with d12ch0b0 | d12ch1b0
            ·
              have cg68raw : 0 ≤ 4 * ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + ((-3:ℤ) * u17) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) + (3) := by linarith only [d3a,d17a,negz]
              have cg68 : 0 ≤ ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + ((-3:ℤ) * u17) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) := by clear * - cg68raw; omega
              by_cases sp71 : (e2 ≤ (-1:ℤ))
              ·
                linarith only [sp71,r31,r5,r3]
              ·
                have sp71z : e2 ≥ 0 := by clear * - sp71; omega
                have cg72raw : 0 ≤ 80 * ((-1:ℤ) + (2 * g1) + ((-16:ℤ) * u3) + o + ((-1:ℤ) * e2) + x + k + bb + ((-1:ℤ) * wp) + V + ((-1:ℤ) * kr) + (2 * fw) + ((-1:ℤ) * R) + ((-4:ℤ) * u17)) + (72) := by linarith only [d3a,r3,r7,r14,r15,r16,r17,r18,r27,r28,r31,d17a,d8ch0b0,cg68]
                have cg72 : 0 ≤ ((-1:ℤ) + (2 * g1) + ((-16:ℤ) * u3) + o + ((-1:ℤ) * e2) + x + k + bb + ((-1:ℤ) * wp) + V + ((-1:ℤ) * kr) + (2 * fw) + ((-1:ℤ) * R) + ((-4:ℤ) * u17)) := by clear * - cg72raw; omega
                have cg77raw : 0 ≤ 11 * ((-1:ℤ) + (2 * g1) + ((-12:ℤ) * u3) + ((-1:ℤ) * e2) + ((-1:ℤ) * wp) + V + ((-2:ℤ) * kr) + k + fw + ((-1:ℤ) * R) + o + ((-1:ℤ) * u17) + u8) + (9) := by linarith only [d3a,r15,r16,r17,r27,r28,r31,d17a,d8ch0b0,cg68,cg72]
                have cg77 : 0 ≤ ((-1:ℤ) + (2 * g1) + ((-12:ℤ) * u3) + ((-1:ℤ) * e2) + ((-1:ℤ) * wp) + V + ((-2:ℤ) * kr) + k + fw + ((-1:ℤ) * R) + o + ((-1:ℤ) * u17) + u8) := by clear * - cg77raw; omega
                have cg80raw : 0 ≤ 11 * ((-2:ℤ) + (6 * g1) + ((-28:ℤ) * u3) + ((-8:ℤ) * x) + ((-1:ℤ) * e2) + ((-1:ℤ) * wp) + (2 * V) + ((-2:ℤ) * kr) + k + (2 * fw) + ((-2:ℤ) * R) + o + ((-9:ℤ) * u17) + (9 * u8)) + (4) := by linarith only [d3a,r15,r16,r17,r27,r28,r31,d17a,d8ch0b0,cg68,cg72]
                have cg80 : 0 ≤ ((-2:ℤ) + (6 * g1) + ((-28:ℤ) * u3) + ((-8:ℤ) * x) + ((-1:ℤ) * e2) + ((-1:ℤ) * wp) + (2 * V) + ((-2:ℤ) * kr) + k + (2 * fw) + ((-2:ℤ) * R) + o + ((-9:ℤ) * u17) + (9 * u8)) := by clear * - cg80raw; omega
                have cg83raw : 0 ≤ 31 * ((-1:ℤ) + (2 * g1) + ((-12:ℤ) * u3) + o + ((-3:ℤ) * e2) + ((-1:ℤ) * zz) + x + ((-2:ℤ) * wp) + V + ((-3:ℤ) * kr) + P + k + fw + ((-1:ℤ) * R) + g + zd + ((-1:ℤ) * u12) + ((-1:ℤ) * u17) + u8) + (30) := by linarith only [d3a,r3,r5,r15,r16,r17,r19,r20,r27,r28,r30,d12a,r35,r36,d17a,r11h1b0,d9ch0b0,cg68,cg80]
                have cg83 : 0 ≤ ((-1:ℤ) + (2 * g1) + ((-12:ℤ) * u3) + o + ((-3:ℤ) * e2) + ((-1:ℤ) * zz) + x + ((-2:ℤ) * wp) + V + ((-3:ℤ) * kr) + P + k + fw + ((-1:ℤ) * R) + g + zd + ((-1:ℤ) * u12) + ((-1:ℤ) * u17) + u8) := by clear * - cg83raw; omega
                linarith only [r35,cg77,r30,d12ch0b0,d16ch1b0,sp71z,r25,r20,cg83,d8ch0b0,r11h1b0,d9ch0b0,r43,r14,r2,r27,r16,r12,r44,r36,r28,r18,r15,r3]
            ·
              rcases d15c with ⟨d15ch0b0,d15ch0b1⟩ | ⟨d15ch1b0,d15ch1b1⟩
              ·
                have cg87raw : 0 ≤ 4 * ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) + (3) := by linarith only [d3a,r22,negz]
                have cg87 : 0 ≤ ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) := by clear * - cg87raw; omega
                have cg91raw : 0 ≤ 8 * ((-1:ℤ) + (3 * g1) + ((-10:ℤ) * u3) + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-6:ℤ) * x) + ((-1:ℤ) * wp) + fw + ((-1:ℤ) * R) + (5 * u8) + ((-1:ℤ) * bb)) + (6) := by linarith only [d3a,r3,r5,r15,r18,r28,r38,d8ch0b1,d15ch0b1,cg87]
                have cg91 : 0 ≤ ((-1:ℤ) + (3 * g1) + ((-10:ℤ) * u3) + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-6:ℤ) * x) + ((-1:ℤ) * wp) + fw + ((-1:ℤ) * R) + (5 * u8) + ((-1:ℤ) * bb)) := by clear * - cg91raw; omega
                have cg95raw : 0 ≤ 2 * (o + ((-1:ℤ) * e2) + ((-1:ℤ) * zz)) + (1) := by linarith only [r3,r5,r31]
                have cg95 : 0 ≤ (o + ((-1:ℤ) * e2) + ((-1:ℤ) * zz)) := by clear * - cg95raw; omega
                linarith only [cg91,d12ch1b0,r35,r25,cg95,r17,r2,d8ch0b1,r28,r22,r15,r3]
              ·
                have d15ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d15ch1b0; omega
                rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                ·
                  linarith only [d1b,d12ch1b0,r35,r25,d13ch0b1,d1ch0b0,d15ch1b0z,r42,r41,d0bz,r37,d14a,r34,r27,r16,r12,negz,d8ch0b1,r36,r31,r22,r15,r5,r3]
                ·
                  have cg100raw : 0 ≤ 4 * ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + ((-3:ℤ) * u17) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) + (3) := by linarith only [d3a,d17a,negz]
                  have cg100 : 0 ≤ ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + ((-3:ℤ) * u17) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) := by clear * - cg100raw; omega
                  linarith only [d1b,d12ch1b0,r35,r25,d1ch0b0,d13ch1b1,d15ch1b0z,r42,r41,r33,d0bz,r4,r8,r2,r37,cg100,d14a,r34,r0,r27,r16,r12,r44,r36,r15,r5,r3]
        ·
          rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
          ·
            have cg105raw : 0 ≤ 4 * ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) + (3) := by linarith only [d3a,r22,negz]
            have cg105 : 0 ≤ ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) := by clear * - cg105raw; omega
            by_cases sp108 : (e2 ≤ (-1:ℤ))
            ·
              linarith only [sp108,r31,r5,r3]
            ·
              have sp108z : e2 ≥ 0 := by clear * - sp108; omega
              have cg109raw : 0 ≤ 240 * ((-1:ℤ) + u0 + ((-1:ℤ) * u1) + a + g1 + ((-15:ℤ) * u3) + ((-1:ℤ) * e2) + ((-1:ℤ) * wp) + P) + (236) := by linarith only [d0bz,d1a,r0,d3a,r13,r15,r17,r19,r22,r36,r40,d8ch0b1,cg105]
              have cg109 : 0 ≤ ((-1:ℤ) + u0 + ((-1:ℤ) * u1) + a + g1 + ((-15:ℤ) * u3) + ((-1:ℤ) * e2) + ((-1:ℤ) * wp) + P) := by clear * - cg109raw; omega
              have cg112raw : 0 ≤ 240 * ((-1:ℤ) + (2 * u0) + ((-1:ℤ) * u1) + a + R + (4 * g1) + ((-6:ℤ) * u3) + ((-12:ℤ) * x) + ((-1:ℤ) * e2) + ((-1:ℤ) * wp) + P + ((-1:ℤ) * bb) + (10 * u8)) + (8) := by linarith only [d0bz,d1a,r0,d3a,r13,r15,r17,r19,r22,r36,r40,d8ch0b1,cg105]
              have cg112 : 0 ≤ ((-1:ℤ) + (2 * u0) + ((-1:ℤ) * u1) + a + R + (4 * g1) + ((-6:ℤ) * u3) + ((-12:ℤ) * x) + ((-1:ℤ) * e2) + ((-1:ℤ) * wp) + P + ((-1:ℤ) * bb) + (10 * u8)) := by clear * - cg112raw; omega
              have cg114raw : 0 ≤ 2 * ((-1:ℤ) * u14) + (1) := by linarith only [d14a,d13ch0b1]
              have cg114 : 0 ≤ ((-1:ℤ) * u14) := by clear * - cg114raw; omega
              have cg116raw : 0 ≤ 204 * ((-1:ℤ) + (3 * u0) + ((-1:ℤ) * u1) + (2 * g1) + ((-14:ℤ) * u3) + o + ((-3:ℤ) * e2) + ((-1:ℤ) * zz) + ((-2:ℤ) * wp) + P + po + ((-1:ℤ) * u9) + ((-1:ℤ) * R) + fw) + (202) := by linarith only [d0bz,d1a,d3a,r3,r5,r13,r15,r17,r19,d9b,r20,r22,r26,r28,r30,r36,d14a,r37,d13ch0b1,d8ch0b1,cg105,cg112]
              have cg116 : 0 ≤ ((-1:ℤ) + (3 * u0) + ((-1:ℤ) * u1) + (2 * g1) + ((-14:ℤ) * u3) + o + ((-3:ℤ) * e2) + ((-1:ℤ) * zz) + ((-2:ℤ) * wp) + P + po + ((-1:ℤ) * u9) + ((-1:ℤ) * R) + fw) := by clear * - cg116raw; omega
              have cg119raw : 0 ≤ 25 * ((-1:ℤ) + (3 * u0) + ((-2:ℤ) * u1) + a + ((-1:ℤ) * R) + ((-4:ℤ) * e2) + ((-1:ℤ) * zz) + h + ((-1:ℤ) * yy) + ((-1:ℤ) * x) + ((-4:ℤ) * wp) + po + ((-1:ℤ) * u9) + fw + (2 * g1) + ((-1:ℤ) * g) + (2 * P) + u8 + ((-16:ℤ) * u3)) + (22) := by linarith only [d0bz,d1a,r0,r3,r4,r5,r8,r13,r15,d9b,r20,r22,r26,r28,r30,r36,r41,d8ch0b1,d13ch0b0,cg105,cg109,cg116]
              have cg119 : 0 ≤ ((-1:ℤ) + (3 * u0) + ((-2:ℤ) * u1) + a + ((-1:ℤ) * R) + ((-4:ℤ) * e2) + ((-1:ℤ) * zz) + h + ((-1:ℤ) * yy) + ((-1:ℤ) * x) + ((-4:ℤ) * wp) + po + ((-1:ℤ) * u9) + fw + (2 * g1) + ((-1:ℤ) * g) + (2 * P) + u8 + ((-16:ℤ) * u3)) := by clear * - cg119raw; omega
              linarith only [r30,r20,cg114,cg109,sp108z,cg119,cg105,d9ch1b0,d1ch0b0,r26,cg116,r4,r2,r37,r0,d8ch0b1,r36,r28,r22,r15,r5,r3]
          ·
            rcases d15c with ⟨d15ch0b0,d15ch0b1⟩ | ⟨d15ch1b0,d15ch1b1⟩
            ·
              have cg125raw : 0 ≤ 4 * ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) + (3) := by linarith only [d3a,r22,negz]
              have cg125 : 0 ≤ ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) := by clear * - cg125raw; omega
              by_cases sp129 : (e2 ≤ (-1:ℤ))
              ·
                linarith only [sp129,r31,r5,r3]
              ·
                have sp129z : e2 ≥ 0 := by clear * - sp129; omega
                have cg131raw : 0 ≤ 88 * ((-1:ℤ) + (2 * g1) + ((-15:ℤ) * u3) + ((-1:ℤ) * e2) + ((-2:ℤ) * wp) + o + (2 * fw) + P + ((-1:ℤ) * R)) + (86) := by linarith only [d3a,r15,r17,r18,r19,r22,r28,r31,r36,r38,d8ch0b1,d15ch0b1,cg125]
                have cg131 : 0 ≤ ((-1:ℤ) + (2 * g1) + ((-15:ℤ) * u3) + ((-1:ℤ) * e2) + ((-2:ℤ) * wp) + o + (2 * fw) + P + ((-1:ℤ) * R)) := by clear * - cg131raw; omega
                have cg135raw : 0 ≤ 359 * ((2 * g1) + ((-15:ℤ) * u3) + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-2:ℤ) * R) + x + ((-1:ℤ) * wp) + ((-1:ℤ) * kr) + P + ((-1:ℤ) * u9) + po + bb + fw + ((-2:ℤ) * u8)) + (355) := by linarith only [d3a,r3,r12,r15,r16,r17,r19,d9a,d9b,r22,r26,r27,r28,r34,r36,r40,d8ch0b1,cg125,cg131]
                have cg135 : 0 ≤ ((2 * g1) + ((-15:ℤ) * u3) + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-2:ℤ) * R) + x + ((-1:ℤ) * wp) + ((-1:ℤ) * kr) + P + ((-1:ℤ) * u9) + po + bb + fw + ((-2:ℤ) * u8)) := by clear * - cg135raw; omega
                linarith only [sp129z,cg135,d9ch1b0,r40,r26,d9a,cg125,r17,r2,cg131,d8ch0b1,r36,r28,r22,r15,r5,r3]
            ·
              have d15ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d15ch1b0; omega
              by_cases sp146 : (u3 ≤ 0)
              ·
                linarith only [d1b,sp146,r27,r12,r34,d9ch1b0,d1ch0b0,d13ch1b1,r26,d9a,r41,r17,d0bz,r2,r37,d14a,r0,r16,r33,d15ch1b0z,negz,d8ch0b1,r36,r31,r22,r15,r3]
              ·
                have sp146z : ((-1:ℤ) + u3) ≥ 0 := by clear * - sp146; omega
                linarith only [r18,sp146z,r27,r30,r12,r38,r34,r20,d9ch1b0,d15ch1b1,d1ch0b0,r40,r26,d9a,r41,d3a,d0bz,r0,r16,negz,d8ch0b1,r28,r22,r15,r5,r3]
      ·
        rcases d9c with d9ch0b0 | d9ch1b0
        ·
          rcases d16c with d16ch0b0 | d16ch1b0
          ·
            have cg147raw : 0 ≤ 4 * ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) + (3) := by linarith only [d3a,r22,negz]
            have cg147 : 0 ≤ ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) := by clear * - cg147raw; omega
            by_cases sp152 : (e2 ≤ (-1:ℤ))
            ·
              linarith only [sp152,r31,r5,r3]
            ·
              have sp152z : e2 ≥ 0 := by clear * - sp152; omega
              have cg158raw : 0 ≤ 4 * ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + ((-3:ℤ) * u17) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) + (3) := by linarith only [d3a,d17a,negz]
              have cg158 : 0 ≤ ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + ((-3:ℤ) * u17) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) := by clear * - cg158raw; omega
              have cg164raw : 0 ≤ 8 * (1 + ((-1:ℤ) * m) + ((-1:ℤ) * u1) + th + ((-2:ℤ) * kr) + ((-2:ℤ) * x) + bb + k + a + (2 * u8) + zd + g1 + sc + ((-1:ℤ) * u16)) + (4) := by linarith only [d0bz,d1a,d1b,r10,r16,r22,r27,r40,r42,d16a,r43,r11h1b0]
              have cg164 : 0 ≤ (1 + ((-1:ℤ) * m) + ((-1:ℤ) * u1) + th + ((-2:ℤ) * kr) + ((-2:ℤ) * x) + bb + k + a + (2 * u8) + zd + g1 + sc + ((-1:ℤ) * u16)) := by clear * - cg164raw; omega
              have cg168raw : 0 ≤ 240 * (((-2:ℤ) * m) + ((-2:ℤ) * u1) + (2 * th) + (3 * g1) + ((-15:ℤ) * u3) + (2 * sc) + k + ((-1:ℤ) * R) + ((-2:ℤ) * x) + ((-1:ℤ) * e2) + ((-1:ℤ) * wp) + ((-3:ℤ) * kr) + P + bb + (2 * u8) + zd + a + ((-1:ℤ) * u16)) + (232) := by linarith only [d0bz,d1a,d1b,d3a,r10,r12,r15,r16,r17,r19,r22,r27,r36,r42,d16a,d8ch0b1,cg147,cg164]
              have cg168 : 0 ≤ (((-2:ℤ) * m) + ((-2:ℤ) * u1) + (2 * th) + (3 * g1) + ((-15:ℤ) * u3) + (2 * sc) + k + ((-1:ℤ) * R) + ((-2:ℤ) * x) + ((-1:ℤ) * e2) + ((-1:ℤ) * wp) + ((-3:ℤ) * kr) + P + bb + (2 * u8) + zd + a + ((-1:ℤ) * u16)) := by clear * - cg168raw; omega
              have cg183raw : 0 ≤ 4 * ((2 * sc) + ((-2:ℤ) * R) + (2 * g1) + ((-1:ℤ) * kr) + ((-3:ℤ) * x) + ((-1:ℤ) * u9) + po + bb + (3 * u8) + zd + ((-1:ℤ) * u16)) + (3) := by linarith only [r12,r16,d9a,d9b,r22,r26,r27,d16a,r43,r11h1b0]
              have cg183 : 0 ≤ ((2 * sc) + ((-2:ℤ) * R) + (2 * g1) + ((-1:ℤ) * kr) + ((-3:ℤ) * x) + ((-1:ℤ) * u9) + po + bb + (3 * u8) + zd + ((-1:ℤ) * u16)) := by clear * - cg183raw; omega
              have cg185raw : 0 ≤ 59 * ((-1:ℤ) + (2 * th) + ((-2:ℤ) * m) + ((-2:ℤ) * u1) + (4 * g1) + ((-30:ℤ) * u3) + ((-2:ℤ) * x) + ((-2:ℤ) * e2) + ((-2:ℤ) * wp) + ((-3:ℤ) * kr) + (2 * P) + bb + k + (2 * u8) + zd + a + (2 * sc) + ((-1:ℤ) * u16) + ((-1:ℤ) * R)) + (58) := by linarith only [d1b,d3a,r15,r16,r17,r19,r22,r27,r36,d16a,d8ch0b1,cg147,cg168]
              have cg185 : 0 ≤ ((-1:ℤ) + (2 * th) + ((-2:ℤ) * m) + ((-2:ℤ) * u1) + (4 * g1) + ((-30:ℤ) * u3) + ((-2:ℤ) * x) + ((-2:ℤ) * e2) + ((-2:ℤ) * wp) + ((-3:ℤ) * kr) + (2 * P) + bb + k + (2 * u8) + zd + a + (2 * sc) + ((-1:ℤ) * u16) + ((-1:ℤ) * R)) := by clear * - cg185raw; omega
              have cg188raw : 0 ≤ 2 * (1 + a + (2 * u8) + zd + g1 + ((-3:ℤ) * x) + sc + ((-1:ℤ) * u16) + bb + ((-2:ℤ) * u17)) + (1) := by linarith only [r40,d16a,r43,d17a,r11h1b0,d8ch0b0]
              have cg188 : 0 ≤ (1 + a + (2 * u8) + zd + g1 + ((-3:ℤ) * x) + sc + ((-1:ℤ) * u16) + bb + ((-2:ℤ) * u17)) := by clear * - cg188raw; omega
              have cg193raw : 0 ≤ 14 * ((-1:ℤ) + (2 * th) + ((-2:ℤ) * m) + ((-2:ℤ) * u1) + (4 * sc) + ((-4:ℤ) * R) + (7 * g1) + ((-11:ℤ) * x) + ((-2:ℤ) * e2) + ((-3:ℤ) * wp) + ((-2:ℤ) * kr) + ((-1:ℤ) * u9) + po + a + (2 * P) + (9 * u8) + (2 * zd) + ((-2:ℤ) * u16) + bb + ((-4:ℤ) * u17) + ((-21:ℤ) * u3)) + (12) := by linarith only [d1b,r12,r15,r16,d9a,r26,r27,r36,d16a,d17a,d8ch0b1,sp152z,cg158,cg183,cg185,cg188]
              have cg193 : 0 ≤ ((-1:ℤ) + (2 * th) + ((-2:ℤ) * m) + ((-2:ℤ) * u1) + (4 * sc) + ((-4:ℤ) * R) + (7 * g1) + ((-11:ℤ) * x) + ((-2:ℤ) * e2) + ((-3:ℤ) * wp) + ((-2:ℤ) * kr) + ((-1:ℤ) * u9) + po + a + (2 * P) + (9 * u8) + (2 * zd) + ((-2:ℤ) * u16) + bb + ((-4:ℤ) * u17) + ((-21:ℤ) * u3)) := by clear * - cg193raw; omega
              linarith only [r43,d1a,r27,r42,r30,r12,cg147,cg193,r20,d1ch1b0,d9ch0b0,sp152z,r26,r41,r17,d0bz,r2,r0,r16,r11h1b0,d8ch0b1,r44,d16ch0b0,r36,r28,r22,r15,r5,r3]
          ·
            rcases d5c with ⟨d5ch0b0,d5ch0b1⟩ | ⟨d5ch1b0,d5ch1b1⟩
            ·
              have cg198raw : 0 ≤ 4 * ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + ((-3:ℤ) * u17) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) + (3) := by linarith only [d3a,d17a,negz]
              have cg198 : 0 ≤ ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + ((-3:ℤ) * u17) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) := by clear * - cg198raw; omega
              by_cases sp201 : (e2 ≤ (-1:ℤ))
              ·
                linarith only [sp201,r31,r5,r3]
              ·
                have sp201z : e2 ≥ 0 := by clear * - sp201; omega
                have cg207raw : 0 ≤ 80 * ((-1:ℤ) + (2 * g1) + ((-16:ℤ) * u3) + o + ((-1:ℤ) * e2) + x + k + bb + ((-1:ℤ) * wp) + V + ((-1:ℤ) * kr) + (2 * fw) + ((-1:ℤ) * R) + ((-4:ℤ) * u17)) + (72) := by linarith only [d3a,r3,r7,r14,r15,r16,r17,r18,r27,r28,r31,d17a,d8ch0b0,cg198]
                have cg207 : 0 ≤ ((-1:ℤ) + (2 * g1) + ((-16:ℤ) * u3) + o + ((-1:ℤ) * e2) + x + k + bb + ((-1:ℤ) * wp) + V + ((-1:ℤ) * kr) + (2 * fw) + ((-1:ℤ) * R) + ((-4:ℤ) * u17)) := by clear * - cg207raw; omega
                have cg217raw : 0 ≤ 11 * ((-1:ℤ) + (2 * g1) + ((-12:ℤ) * u3) + ((-1:ℤ) * e2) + ((-1:ℤ) * wp) + V + ((-2:ℤ) * kr) + k + fw + ((-1:ℤ) * R) + o + ((-1:ℤ) * u17) + u8) + (9) := by linarith only [d3a,r15,r16,r17,r27,r28,r31,d17a,d8ch0b0,cg198,cg207]
                have cg217 : 0 ≤ ((-1:ℤ) + (2 * g1) + ((-12:ℤ) * u3) + ((-1:ℤ) * e2) + ((-1:ℤ) * wp) + V + ((-2:ℤ) * kr) + k + fw + ((-1:ℤ) * R) + o + ((-1:ℤ) * u17) + u8) := by clear * - cg217raw; omega
                have cg222raw : 0 ≤ 2 * (a + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy) + ((-1:ℤ) * m)) + (1) := by linarith only [r4,d4a,r8,r40,d5ch0b0]
                have cg222 : 0 ≤ (a + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy) + ((-1:ℤ) * m)) := by clear * - cg222raw; omega
                have cg224raw : 0 ≤ 204 * (m + ((-1:ℤ) * u0) + (5 * g1) + ((-24:ℤ) * u3) + ((-2:ℤ) * e2) + a + h + ((-1:ℤ) * yy) + sc + k + ((-2:ℤ) * R) + ((-2:ℤ) * x) + ((-2:ℤ) * wp) + (2 * V) + ((-3:ℤ) * kr) + yd + (2 * fw) + ((-1:ℤ) * g) + (6 * u8) + ((-1:ℤ) * u16) + ((-2:ℤ) * u17)) + (116) := by linarith only [d0a,d1a,d3a,r3,r4,d4a,r8,r12,r15,r16,r17,r20,r25,r27,r28,r30,r40,r41,d16b,r43,d17a,d5ch0b0,d1ch1b0,d9ch0b0,cg198,sp201z,cg217]
                have cg224 : 0 ≤ (m + ((-1:ℤ) * u0) + (5 * g1) + ((-24:ℤ) * u3) + ((-2:ℤ) * e2) + a + h + ((-1:ℤ) * yy) + sc + k + ((-2:ℤ) * R) + ((-2:ℤ) * x) + ((-2:ℤ) * wp) + (2 * V) + ((-3:ℤ) * kr) + yd + (2 * fw) + ((-1:ℤ) * g) + (6 * u8) + ((-1:ℤ) * u16) + ((-2:ℤ) * u17)) := by clear * - cg224raw; omega
                have cg227raw : 0 ≤ 28 * ((-1:ℤ) + ((-1:ℤ) * u0) + (4 * g1) + ((-16:ℤ) * u3) + ((-1:ℤ) * e2) + a + h + ((-1:ℤ) * yy) + sc + (2 * k) + ((-2:ℤ) * R) + ((-1:ℤ) * wp) + (2 * V) + ((-4:ℤ) * kr) + yd + (2 * fw) + (4 * u8) + ((-1:ℤ) * u16) + bb + ((-4:ℤ) * u17)) + (23) := by linarith only [d1a,d3a,r3,r4,r12,r15,r16,r17,r20,r25,r27,r28,r30,r41,r42,d16b,r43,d17a,d1ch1b0,d9ch0b0,sp201z,cg217,cg222,cg224]
                have cg227 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * u0) + (4 * g1) + ((-16:ℤ) * u3) + ((-1:ℤ) * e2) + a + h + ((-1:ℤ) * yy) + sc + (2 * k) + ((-2:ℤ) * R) + ((-1:ℤ) * wp) + (2 * V) + ((-4:ℤ) * kr) + yd + (2 * fw) + (4 * u8) + ((-1:ℤ) * u16) + bb + ((-4:ℤ) * u17)) := by clear * - cg227raw; omega
                have cg237raw : 0 ≤ 4 * ((2 * g1) + ((-4:ℤ) * u3) + o + ((-1:ℤ) * e2) + sc + ((-1:ℤ) * R) + ((-1:ℤ) * wp) + V + ((-1:ℤ) * kr) + yd + fw + g + (3 * u8) + ((-1:ℤ) * u16) + bb + ((-3:ℤ) * u17)) + (3) := by linarith only [d3a,r3,r12,r15,r16,r20,r25,r27,r28,r29,r30,d16b,r43,d17a,d9ch0b0]
                have cg237 : 0 ≤ ((2 * g1) + ((-4:ℤ) * u3) + o + ((-1:ℤ) * e2) + sc + ((-1:ℤ) * R) + ((-1:ℤ) * wp) + V + ((-1:ℤ) * kr) + yd + fw + g + (3 * u8) + ((-1:ℤ) * u16) + bb + ((-3:ℤ) * u17)) := by clear * - cg237raw; omega
                linarith only [cg237,cg198,d1a,d4a,r27,d8ch0b0,d1ch1b0,d4b,cg227,d5ch0b0,r40,d16ch1b0,r41,r17,d0bz,r4,r8,r2,r16,r44,r28,r15,r5,r3]
            ·
              have d5ch1b0z : ((-1:ℤ) + ((-1:ℤ) * u4)) ≥ 0 := by clear * - d5ch1b0; omega
              rcases r6 with r6h0b0 | r6h1b0
              ·
                have cg242raw : 0 ≤ 4 * ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + ((-3:ℤ) * u17) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) + (3) := by linarith only [d3a,d17a,negz]
                have cg242 : 0 ≤ ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + ((-3:ℤ) * u17) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) := by clear * - cg242raw; omega
                have cg248raw : 0 ≤ 11 * ((-1:ℤ) + ((-1:ℤ) * u0) + ((-1:ℤ) * u1) + th + (2 * g1) + ((-12:ℤ) * u3) + ((-1:ℤ) * x) + ((-1:ℤ) * e2) + ((-2:ℤ) * wp) + P + k + ((-1:ℤ) * kr) + fw + ((-1:ℤ) * R) + ((-1:ℤ) * u17) + u8) + (10) := by linarith only [d1a,d1b,d3a,r13,r15,r17,r19,r20,r27,r28,r29,r30,r36,r41,r42,d17a,d9ch0b0,cg242]
                have cg248 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * u0) + ((-1:ℤ) * u1) + th + (2 * g1) + ((-12:ℤ) * u3) + ((-1:ℤ) * x) + ((-1:ℤ) * e2) + ((-2:ℤ) * wp) + P + k + ((-1:ℤ) * kr) + fw + ((-1:ℤ) * R) + ((-1:ℤ) * u17) + u8) := by clear * - cg248raw; omega
                have cg252raw : 0 ≤ 12 * (g1 + ((-4:ℤ) * u3) + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-1:ℤ) * R) + x + ((-1:ℤ) * wp) + ((-1:ℤ) * kr) + fw + g + bb + ((-3:ℤ) * u17) + ((-1:ℤ) * u8)) + (9) := by linarith only [d3a,r3,r12,r15,r16,r20,r25,r27,r28,r29,r30,r43,d17a,d16ch1b0,d9ch0b0]
                have cg252 : 0 ≤ (g1 + ((-4:ℤ) * u3) + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-1:ℤ) * R) + x + ((-1:ℤ) * wp) + ((-1:ℤ) * kr) + fw + g + bb + ((-3:ℤ) * u17) + ((-1:ℤ) * u8)) := by clear * - cg252raw; omega
                linarith only [cg252,r6h0b0,d1a,r27,r30,d8ch0b0,r20,d1ch1b0,cg248,d9ch0b0,r41,d0bz,r2,r16,negz,r44,r36,r31,r28,r15,r5,r3]
              ·
                rcases d4c with d4ch0b0 | d4ch1b0
                ·
                  have cg260raw : 0 ≤ 4 * ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + ((-3:ℤ) * u17) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) + (3) := by linarith only [d3a,d17a,negz]
                  have cg260 : 0 ≤ ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + ((-3:ℤ) * u17) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) := by clear * - cg260raw; omega
                  have cg262raw : 0 ≤ 4 * ((-1:ℤ) + u0) + (3) := by linarith only [d0bz,r33,d5ch1b0z,d4ch0b0]
                  have cg262 : 0 ≤ ((-1:ℤ) + u0) := by clear * - cg262raw; omega
                  linarith only [cg260,d5ch1b1,r25,r43,d1a,r27,r42,r30,d4ch0b0,r12,r20,d1ch1b0,r6h1b0,d9ch0b0,d16ch1b0,r41,d0bz,r4,r8,r2,r16,r33,cg262,r44,r36,r28,r19,r15,r5,r3]
                ·
                  have cg271raw : 0 ≤ 4 * (((-1:ℤ) * zz) + ((-1:ℤ) * R) + g1) + (2) := by linarith only [r5,r40,d5ch1b0z,d4ch1b0]
                  have cg271 : 0 ≤ (((-1:ℤ) * zz) + ((-1:ℤ) * R) + g1) := by clear * - cg271raw; omega
                  linarith only [d5ch1b1,d5ch1b0z,d1a,r27,d4ch1b0,r42,r30,d8ch0b0,r20,d1ch1b0,r6h1b0,d9ch0b0,r40,r41,r16,r28,r15,cg271,r3]
        ·
          rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
          ·
            have cg276raw : 0 ≤ 4 * ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) + (3) := by linarith only [d3a,r22,negz]
            have cg276 : 0 ≤ ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) := by clear * - cg276raw; omega
            by_cases sp279 : (e2 ≤ (-1:ℤ))
            ·
              linarith only [sp279,r31,r5,r3]
            ·
              have sp279z : e2 ≥ 0 := by clear * - sp279; omega
              have cg280raw : 0 ≤ 2 * ((-1:ℤ) * u14) + (1) := by linarith only [d14a,d13ch0b1]
              have cg280 : 0 ≤ ((-1:ℤ) * u14) := by clear * - cg280raw; omega
              have cg285raw : 0 ≤ 120 * ((-1:ℤ) + g1 + ((-2:ℤ) * u3) + ((-3:ℤ) * x) + ((-1:ℤ) * e2) + ((-2:ℤ) * wp) + (2 * P) + ((-1:ℤ) * u13) + u14 + (2 * u8)) + (92) := by linarith only [d3a,r15,r19,r22,r29,r36,d14bz,r37,d8ch0b1,d13ch0b1,cg276,sp279z]
              have cg285 : 0 ≤ ((-1:ℤ) + g1 + ((-2:ℤ) * u3) + ((-3:ℤ) * x) + ((-1:ℤ) * e2) + ((-2:ℤ) * wp) + (2 * P) + ((-1:ℤ) * u13) + u14 + (2 * u8)) := by clear * - cg285raw; omega
              have cg291raw : 0 ≤ 22 * ((-1:ℤ) + (2 * g1) + ((-13:ℤ) * u3) + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-3:ℤ) * x) + ((-3:ℤ) * wp) + po + ((-1:ℤ) * u9) + ((-1:ℤ) * R) + fw + (3 * P) + ((-2:ℤ) * u13) + (3 * u14) + (2 * u8)) + (18) := by linarith only [d3a,r3,r5,r15,d9b,r20,r22,r26,r28,r29,r30,r36,d14bz,r37,r40,d8ch0b1,d13ch0b1,cg276,cg285]
              have cg291 : 0 ≤ ((-1:ℤ) + (2 * g1) + ((-13:ℤ) * u3) + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-3:ℤ) * x) + ((-3:ℤ) * wp) + po + ((-1:ℤ) * u9) + ((-1:ℤ) * R) + fw + (3 * P) + ((-2:ℤ) * u13) + (3 * u14) + (2 * u8)) := by clear * - cg291raw; omega
              have cg293raw : 0 ≤ 22 * ((-1:ℤ) + (5 * g1) + ((-19:ℤ) * u3) + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-11:ℤ) * x) + ((-2:ℤ) * wp) + po + ((-1:ℤ) * u9) + ((-1:ℤ) * bb) + ((-2:ℤ) * R) + fw + g + P + ((-1:ℤ) * u13) + u14 + (9 * u8)) + (12) := by linarith only [d3a,r3,r5,r15,d9b,r20,r22,r26,r28,r29,r30,r36,d14bz,r37,r40,d8ch0b1,d13ch0b1,cg276,cg285]
              have cg293 : 0 ≤ ((-1:ℤ) + (5 * g1) + ((-19:ℤ) * u3) + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-11:ℤ) * x) + ((-2:ℤ) * wp) + po + ((-1:ℤ) * u9) + ((-1:ℤ) * bb) + ((-2:ℤ) * R) + fw + g + P + ((-1:ℤ) * u13) + u14 + (9 * u8)) := by clear * - cg293raw; omega
              have cg295raw : 0 ≤ 94 * ((2 * g1) + ((-15:ℤ) * u3) + (2 * o) + ((-3:ℤ) * e2) + ((-2:ℤ) * zz) + ((-3:ℤ) * wp) + (2 * po) + ((-2:ℤ) * u9) + ((-3:ℤ) * R) + (2 * fw) + g + P + ((-2:ℤ) * u13) + (2 * u14)) + (81) := by linarith only [d3a,r3,r5,r15,d9b,r20,r22,r26,r28,r30,r36,d14bz,r40,d8ch0b1,d13ch0b1,sp279z,cg291,cg293]
              have cg295 : 0 ≤ ((2 * g1) + ((-15:ℤ) * u3) + (2 * o) + ((-3:ℤ) * e2) + ((-2:ℤ) * zz) + ((-3:ℤ) * wp) + (2 * po) + ((-2:ℤ) * u9) + ((-3:ℤ) * R) + (2 * fw) + g + P + ((-2:ℤ) * u13) + (2 * u14)) := by clear * - cg295raw; omega
              linarith only [r30,r20,d1ch1b0,d13ch0b1,cg295,r10,d9ch1b0,cg276,r26,r13,r41,cg280,r2,r37,r0,d8ch0b1,r36,r28,r22,r15,r5,r3]
          ·
            have d13ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d13ch1b0; omega
            have cg300raw : 0 ≤ 4 * ((-1:ℤ) + ((-1:ℤ) * m) + (2 * u0) + ((-1:ℤ) * u1) + th + ((-1:ℤ) * g)) + (3) := by linarith only [d0bz,d1a,d1b,r31,r33,r41,d13ch1b0z]
            have cg300 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * m) + (2 * u0) + ((-1:ℤ) * u1) + th + ((-1:ℤ) * g)) := by clear * - cg300raw; omega
            have cg301raw : 0 ≤ 4 * ((-1:ℤ) + ((-1:ℤ) * m) + u0 + ((-1:ℤ) * u1) + th) + (2) := by linarith only [d0bz,d1a,d1b,r33,d13ch1b0z]
            have cg301 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * m) + u0 + ((-1:ℤ) * u1) + th) := by clear * - cg301raw; omega
            have cg302raw : 0 ≤ 4 * ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) + (3) := by linarith only [d3a,r22,negz]
            have cg302 : 0 ≤ ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) := by clear * - cg302raw; omega
            have cg305raw : 0 ≤ 2 * ((-1:ℤ) + u14) + (1) := by linarith only [d14bz,d13ch1b1,d13ch1b0z]
            have cg305 : 0 ≤ ((-1:ℤ) + u14) := by clear * - cg305raw; omega
            have cg310raw : 0 ≤ 6 * ((-1:ℤ) + (2 * th) + ((-1:ℤ) * m) + ((-1:ℤ) * u1) + ((-1:ℤ) * e2) + ((-1:ℤ) * zz) + ((-1:ℤ) * g)) + (3) := by linarith only [d1b,r3,r5,r33,r41,d13ch1b0z,cg301]
            have cg310 : 0 ≤ ((-1:ℤ) + (2 * th) + ((-1:ℤ) * m) + ((-1:ℤ) * u1) + ((-1:ℤ) * e2) + ((-1:ℤ) * zz) + ((-1:ℤ) * g)) := by clear * - cg310raw; omega
            have cg320raw : 0 ≤ 64 * ((-1:ℤ) + g1 + ((-14:ℤ) * u3) + ((-1:ℤ) * u9) + po + ((-2:ℤ) * R) + k + fw + ((-1:ℤ) * g) + th + ((-2:ℤ) * u0)) + (60) := by linarith only [d3a,r17,d9a,d9b,r20,r26,r27,r28,r30,r31,r33,r40,r41,r42,d13ch1b0z]
            have cg320 : 0 ≤ ((-1:ℤ) + g1 + ((-14:ℤ) * u3) + ((-1:ℤ) * u9) + po + ((-2:ℤ) * R) + k + fw + ((-1:ℤ) * g) + th + ((-2:ℤ) * u0)) := by clear * - cg320raw; omega
            have cg325raw : 0 ≤ 236 * ((2 * th) + ((-1:ℤ) * m) + ((-1:ℤ) * u1) + (3 * g1) + ((-28:ℤ) * u3) + ((-1:ℤ) * e2) + ((-1:ℤ) * zz) + ((-3:ℤ) * R) + (2 * x) + ((-1:ℤ) * wp) + P + ((-2:ℤ) * u9) + po + bb + fw + ((-2:ℤ) * g) + ((-4:ℤ) * u8)) + (228) := by linarith only [d1b,d3a,r3,r12,r15,r16,r17,r19,d9a,d9b,r20,r22,r28,r30,r34,r36,r41,r42,d8ch0b1,cg300,cg302,cg320]
            have cg325 : 0 ≤ ((2 * th) + ((-1:ℤ) * m) + ((-1:ℤ) * u1) + (3 * g1) + ((-28:ℤ) * u3) + ((-1:ℤ) * e2) + ((-1:ℤ) * zz) + ((-3:ℤ) * R) + (2 * x) + ((-1:ℤ) * wp) + P + ((-2:ℤ) * u9) + po + bb + fw + ((-2:ℤ) * g) + ((-4:ℤ) * u8)) := by clear * - cg325raw; omega
            by_cases sp350 : (V ≤ 0)
            ·
              linarith only [sp350,d13ch1b1,r27,r42,r30,cg310,r20,d1ch1b0,cg302,d9ch1b0,cg305,r40,r26,r41,d0bz,r2,d14a,r0,r16,r33,d8ch0b1,r28,r22,r15,r5,r3]
            ·
              have sp350z : ((-1:ℤ) + V) ≥ 0 := by clear * - sp350; omega
              have cg356raw : 0 ≤ 4 * ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + ((-3:ℤ) * u17) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) + (3) := by linarith only [d3a,d17a,negz]
              have cg356 : 0 ≤ ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + ((-3:ℤ) * u17) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) := by clear * - cg356raw; omega
              have cg361raw : 0 ≤ 4 * (((-1:ℤ) * e2) + ((-1:ℤ) * zz) + V + ((-2:ℤ) * kr) + x + k + h + u13 + ((-1:ℤ) * u14) + ((-1:ℤ) * g)) + (2) := by linarith only [r3,r5,r16,r27,r33,d14a,r41,r42,d13ch1b1,sp350z]
              have cg361 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * zz) + V + ((-2:ℤ) * kr) + x + k + h + u13 + ((-1:ℤ) * u14) + ((-1:ℤ) * g)) := by clear * - cg361raw; omega
              have cg366raw : 0 ≤ 48 * ((-1:ℤ) + g1 + ((-11:ℤ) * u3) + ((-3:ℤ) * e2) + x + ((-2:ℤ) * wp) + V + ((-1:ℤ) * kr) + k + h + P + u13 + ((-2:ℤ) * g) + ((-1:ℤ) * u0)) + (44) := by linarith only [d3a,r3,r7,r15,r16,r22,r27,r33,r36,d14a,r37,r41,r42,d13ch1b1,d8ch0b1,cg302,sp350z]
              have cg366 : 0 ≤ ((-1:ℤ) + g1 + ((-11:ℤ) * u3) + ((-3:ℤ) * e2) + x + ((-2:ℤ) * wp) + V + ((-1:ℤ) * kr) + k + h + P + u13 + ((-2:ℤ) * g) + ((-1:ℤ) * u0)) := by clear * - cg366raw; omega
              have cg371raw : 0 ≤ 2 * ((-1:ℤ) + g1 + ((-15:ℤ) * u3) + ((-1:ℤ) * u9) + po + ((-2:ℤ) * R) + k + ((-1:ℤ) * kr) + fw + ((-1:ℤ) * g) + th + ((-1:ℤ) * u0)) + (1) := by linarith only [d3a,r20,r26,r27,r30,r40,r41,cg320]
              have cg371 : 0 ≤ ((-1:ℤ) + g1 + ((-15:ℤ) * u3) + ((-1:ℤ) * u9) + po + ((-2:ℤ) * R) + k + ((-1:ℤ) * kr) + fw + ((-1:ℤ) * g) + th + ((-1:ℤ) * u0)) := by clear * - cg371raw; omega
              have cg372raw : 0 ≤ 458 * ((-2:ℤ) + ((-1:ℤ) * m) + ((-1:ℤ) * u0) + th + ((-1:ℤ) * u1) + a + (4 * g1) + ((-37:ℤ) * u3) + ((-5:ℤ) * e2) + ((-1:ℤ) * zz) + (3 * k) + ((-2:ℤ) * x) + ((-3:ℤ) * wp) + V + ((-3:ℤ) * kr) + po + ((-1:ℤ) * u9) + fw + ((-5:ℤ) * g) + (2 * h) + (2 * u8) + (2 * P) + (2 * u13) + ((-2:ℤ) * u17)) + (392) := by linarith only [d0bz,d1b,r0,d3a,r3,r12,r15,r16,d9b,r20,r26,r27,r28,r30,r33,r34,r36,d14a,r37,r40,r41,r42,d17a,d13ch1b1,cg320,cg356,cg366]
              have cg372 : 0 ≤ ((-2:ℤ) + ((-1:ℤ) * m) + ((-1:ℤ) * u0) + th + ((-1:ℤ) * u1) + a + (4 * g1) + ((-37:ℤ) * u3) + ((-5:ℤ) * e2) + ((-1:ℤ) * zz) + (3 * k) + ((-2:ℤ) * x) + ((-3:ℤ) * wp) + V + ((-3:ℤ) * kr) + po + ((-1:ℤ) * u9) + fw + ((-5:ℤ) * g) + (2 * h) + (2 * u8) + (2 * P) + (2 * u13) + ((-2:ℤ) * u17)) := by clear * - cg372raw; omega
              have cg376raw : 0 ≤ 260 * ((-2:ℤ) + ((-1:ℤ) * m) + ((-2:ℤ) * u0) + th + ((-1:ℤ) * u1) + ((-2:ℤ) * R) + (3 * g1) + ((-23:ℤ) * u3) + (2 * o) + ((-5:ℤ) * e2) + ((-1:ℤ) * zz) + (4 * k) + (3 * x) + ((-1:ℤ) * loss) + bb + ((-3:ℤ) * wp) + V + ((-2:ℤ) * kr) + (3 * fw) + po + ((-1:ℤ) * u9) + ((-2:ℤ) * g) + P + ((-4:ℤ) * u17) + u13 + h) + (240) := by linarith only [d0bz,d1b,r0,d3a,r3,r12,r14,r15,r16,r18,d9b,r20,r26,r27,r28,r30,r34,r36,r40,r41,r42,d17a,d13ch1b1,cg356,cg366,cg371]
              have cg376 : 0 ≤ ((-2:ℤ) + ((-1:ℤ) * m) + ((-2:ℤ) * u0) + th + ((-1:ℤ) * u1) + ((-2:ℤ) * R) + (3 * g1) + ((-23:ℤ) * u3) + (2 * o) + ((-5:ℤ) * e2) + ((-1:ℤ) * zz) + (4 * k) + (3 * x) + ((-1:ℤ) * loss) + bb + ((-3:ℤ) * wp) + V + ((-2:ℤ) * kr) + (3 * fw) + po + ((-1:ℤ) * u9) + ((-2:ℤ) * g) + P + ((-4:ℤ) * u17) + u13 + h) := by clear * - cg376raw; omega
              have cg383raw : 0 ≤ 13 * ((-1:ℤ) + ((-1:ℤ) * m) + u0 + th + ((-1:ℤ) * u1) + ((-1:ℤ) * R) + (2 * g1) + ((-21:ℤ) * u3) + o + ((-3:ℤ) * e2) + ((-1:ℤ) * zz) + (3 * x) + ((-2:ℤ) * wp) + V + ((-2:ℤ) * kr) + (2 * fw) + (2 * po) + ((-2:ℤ) * u9) + k + ((-2:ℤ) * g) + h + P + u13 + bb + ((-4:ℤ) * u17)) + (12) := by linarith only [d0bz,d1b,r0,d3a,r3,r5,r15,r16,r18,d9b,r20,r26,r27,r28,r30,r33,r36,d14a,r37,r40,r41,d17a,d13ch1b1,cg371,cg376]
              have cg383 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * m) + u0 + th + ((-1:ℤ) * u1) + ((-1:ℤ) * R) + (2 * g1) + ((-21:ℤ) * u3) + o + ((-3:ℤ) * e2) + ((-1:ℤ) * zz) + (3 * x) + ((-2:ℤ) * wp) + V + ((-2:ℤ) * kr) + (2 * fw) + (2 * po) + ((-2:ℤ) * u9) + k + ((-2:ℤ) * g) + h + P + u13 + bb + ((-4:ℤ) * u17)) := by clear * - cg383raw; omega
              by_cases sp401 : (sc ≤ 1)
              ·
                linarith only [sp401,cg383,cg356,sp350z,d13ch1b1,d1a,cg361,r27,r12,d1ch1b0,d9ch1b0,cg305,r41,d0bz,r2,r37,r16,d8ch0b1,r44,r36,r28,r22,r15,r5,r3]
              ·
                have sp401z : ((-2:ℤ) + sc) ≥ 0 := by clear * - sp401; omega
                have cg402raw : 0 ≤ 2545 * ((-1:ℤ) + ((-1:ℤ) * m) + u0 + th + ((-1:ℤ) * u1) + ((-3:ℤ) * R) + (5 * g1) + ((-27:ℤ) * u3) + o + ((-4:ℤ) * e2) + ((-2:ℤ) * zz) + k + ((-5:ℤ) * x) + ((-3:ℤ) * wp) + ((-2:ℤ) * kr) + (2 * po) + ((-2:ℤ) * u9) + (2 * fw) + ((-2:ℤ) * g) + (3 * u8) + P + ((-3:ℤ) * u17) + u13 + h) + (1420) := by linarith only [d0bz,d1b,r0,d3a,r3,r12,r15,r16,d9b,r20,r26,r27,r28,r30,r34,r36,r41,d17a,d13ch1b1,cg325,cg356,cg371,cg372,cg383,sp401z]
                have cg402 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * m) + u0 + th + ((-1:ℤ) * u1) + ((-3:ℤ) * R) + (5 * g1) + ((-27:ℤ) * u3) + o + ((-4:ℤ) * e2) + ((-2:ℤ) * zz) + k + ((-5:ℤ) * x) + ((-3:ℤ) * wp) + ((-2:ℤ) * kr) + (2 * po) + ((-2:ℤ) * u9) + (2 * fw) + ((-2:ℤ) * g) + (3 * u8) + P + ((-3:ℤ) * u17) + u13 + h) := by clear * - cg402raw; omega
                linarith only [cg402,sp401z,cg383,cg371,cg356,d13ch1b1,r27,r42,r30,r12,r34,r20,d1ch1b0,d9ch1b0,r26,r41,d0bz,r2,r0,r16,r44,r36,r28,r15,r5,r3]
  ·
    have d8ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d8ch1b0; omega
    rcases d16c with d16ch0b0 | d16ch1b0
    ·
      rcases r11 with r11h0b0 | r11h1b0
      ·
        have cg407raw : 0 ≤ 4 * ((-1:ℤ) + (4 * g1) + ((-2:ℤ) * bb) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) + (3) := by linarith only [r11h0b0,r22,negz]
        have cg407 : 0 ≤ ((-1:ℤ) + (4 * g1) + ((-2:ℤ) * bb) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) := by clear * - cg407raw; omega
        have cg412raw : 0 ≤ 18 * ((-1:ℤ) + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-1:ℤ) * x) + ((-1:ℤ) * wp) + V + ((-2:ℤ) * kr) + (2 * g1) + fw + (2 * u8) + k + ((-1:ℤ) * R)) + (17) := by linarith only [r3,r5,r15,r16,r11h0b0,r18,r22,r23,r27,r28,d8ch1b1,cg407]
        have cg412 : 0 ≤ ((-1:ℤ) + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-1:ℤ) * x) + ((-1:ℤ) * wp) + V + ((-2:ℤ) * kr) + (2 * g1) + fw + (2 * u8) + k + ((-1:ℤ) * R)) := by clear * - cg412raw; omega
        have cg415raw : 0 ≤ 4 * (1 + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-1:ℤ) * R) + g1 + x + ((-1:ℤ) * wp) + fw + ((-2:ℤ) * u8) + bb + ((-2:ℤ) * u17)) + (2) := by linarith only [d0bz,r3,r7,r12,r13,r15,r18,r23,r28,r34,r42,d17a,d8ch1b1]
        have cg415 : 0 ≤ (1 + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-1:ℤ) * R) + g1 + x + ((-1:ℤ) * wp) + fw + ((-2:ℤ) * u8) + bb + ((-2:ℤ) * u17)) := by clear * - cg415raw; omega
        linarith only [cg412,d8ch1b1,r23,r18,r27,r42,cg415,r11h0b0,r13,d0bz,r16,negz,r44,r28,r15,r5,r3]
      ·
        have cg420raw : 0 ≤ 4 * ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) + (3) := by linarith only [d3a,r22,negz]
        have cg420 : 0 ≤ ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) := by clear * - cg420raw; omega
        have cg421raw : 0 ≤ 880 * ((-2:ℤ) + (4 * g1) + ((-7:ℤ) * u3) + o + ((-2:ℤ) * e2) + k + ((-1:ℤ) * R) + ((-10:ℤ) * x) + ((-1:ℤ) * wp) + ((-1:ℤ) * V) + ((-1:ℤ) * kr) + fw + ((-2:ℤ) * bb) + (9 * u8)) + (845) := by linarith only [d0bz,d3a,r3,r7,r12,r13,r15,r16,r18,r22,r23,r27,r28,r34,r42,negz,d8ch1b0z]
        have cg421 : 0 ≤ ((-2:ℤ) + (4 * g1) + ((-7:ℤ) * u3) + o + ((-2:ℤ) * e2) + k + ((-1:ℤ) * R) + ((-10:ℤ) * x) + ((-1:ℤ) * wp) + ((-1:ℤ) * V) + ((-1:ℤ) * kr) + fw + ((-2:ℤ) * bb) + (9 * u8)) := by clear * - cg421raw; omega
        have cg425raw : 0 ≤ 85 * ((-1:ℤ) + (2 * g1) + ((-6:ℤ) * u3) + o + ((-1:ℤ) * e2) + k + ((-1:ℤ) * R) + x + ((-1:ℤ) * wp) + ((-2:ℤ) * kr) + (2 * fw)) + (65) := by linarith only [d3a,r3,r7,r12,r15,r16,r18,r22,r23,r27,r28,r34,d8ch1b0z,cg420,cg421]
        have cg425 : 0 ≤ ((-1:ℤ) + (2 * g1) + ((-6:ℤ) * u3) + o + ((-1:ℤ) * e2) + k + ((-1:ℤ) * R) + x + ((-1:ℤ) * wp) + ((-2:ℤ) * kr) + (2 * fw)) := by clear * - cg425raw; omega
        have cg426raw : 0 ≤ 85 * ((2 * g1) + ((-11:ℤ) * u3) + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-1:ℤ) * R) + x + ((-1:ℤ) * wp) + ((-1:ℤ) * V) + ((-1:ℤ) * kr) + fw + bb + ((-2:ℤ) * u8)) + (75) := by linarith only [d3a,r3,r7,r12,r15,r16,r18,r22,r23,r27,r28,r34,d8ch1b0z,cg420,cg421]
        have cg426 : 0 ≤ ((2 * g1) + ((-11:ℤ) * u3) + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-1:ℤ) * R) + x + ((-1:ℤ) * wp) + ((-1:ℤ) * V) + ((-1:ℤ) * kr) + fw + bb + ((-2:ℤ) * u8)) := by clear * - cg426raw; omega
        have cg430raw : 0 ≤ 4 * ((-1:ℤ) + ((-1:ℤ) * kr) + x + k) + (2) := by linarith only [d0bz,r13,r16,r27,r42,d8ch1b0z]
        have cg430 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * kr) + x + k) := by clear * - cg430raw; omega
        have cg431raw : 0 ≤ 4 * ((-1:ℤ) + ((-2:ℤ) * kr) + x + k) + (2) := by linarith only [d0bz,r13,r16,r27,r42,d8ch1b0z]
        have cg431 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * kr) + x + k) := by clear * - cg431raw; omega
        have cg432raw : 0 ≤ 8 * (1 + ((-1:ℤ) * kr) + ((-2:ℤ) * x) + k + a + (2 * u8) + zd + g1 + sc + ((-1:ℤ) * u16) + bb + ((-2:ℤ) * u17)) + (4) := by linarith only [d0bz,r13,r16,r27,r40,r42,d16a,r43,d17a,r11h1b0]
        have cg432 : 0 ≤ (1 + ((-1:ℤ) * kr) + ((-2:ℤ) * x) + k + a + (2 * u8) + zd + g1 + sc + ((-1:ℤ) * u16) + bb + ((-2:ℤ) * u17)) := by clear * - cg432raw; omega
        have cg433raw : 0 ≤ 8 * (1 + ((-2:ℤ) * kr) + ((-2:ℤ) * x) + k + a + (2 * u8) + zd + g1 + sc + ((-1:ℤ) * u16) + bb + ((-2:ℤ) * u17)) + (4) := by linarith only [d0bz,r13,r16,r27,r40,r42,d16a,r43,d17a,r11h1b0]
        have cg433 : 0 ≤ (1 + ((-2:ℤ) * kr) + ((-2:ℤ) * x) + k + a + (2 * u8) + zd + g1 + sc + ((-1:ℤ) * u16) + bb + ((-2:ℤ) * u17)) := by clear * - cg433raw; omega
        have cg435raw : 0 ≤ 8 * (1 + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + k + ((-1:ℤ) * R) + g1 + (2 * x) + ((-1:ℤ) * wp) + fw + ((-3:ℤ) * u8) + ((-2:ℤ) * kr) + bb + ((-1:ℤ) * u17)) + (6) := by linarith only [d0bz,r3,r7,r12,r13,r15,r18,r23,r27,r28,r34,r42,d17a,d8ch1b1,cg430]
        have cg435 : 0 ≤ (1 + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + k + ((-1:ℤ) * R) + g1 + (2 * x) + ((-1:ℤ) * wp) + fw + ((-3:ℤ) * u8) + ((-2:ℤ) * kr) + bb + ((-1:ℤ) * u17)) := by clear * - cg435raw; omega
        have cg439raw : 0 ≤ 64 * ((3 * g1) + ((-14:ℤ) * u3) + o + ((-1:ℤ) * e2) + (2 * sc) + (2 * k) + ((-1:ℤ) * R) + x + ((-1:ℤ) * wp) + V + ((-3:ℤ) * kr) + (2 * fw) + u8 + bb + zd + a + ((-1:ℤ) * u16) + ((-2:ℤ) * u17)) + (60) := by linarith only [d0bz,d3a,r3,r7,r12,r13,r15,r16,r18,r23,r27,r28,r34,r42,d16a,d17a,d8ch1b1,cg430,cg432]
        have cg439 : 0 ≤ ((3 * g1) + ((-14:ℤ) * u3) + o + ((-1:ℤ) * e2) + (2 * sc) + (2 * k) + ((-1:ℤ) * R) + x + ((-1:ℤ) * wp) + V + ((-3:ℤ) * kr) + (2 * fw) + u8 + bb + zd + a + ((-1:ℤ) * u16) + ((-2:ℤ) * u17)) := by clear * - cg439raw; omega
        have cg445raw : 0 ≤ 2 * (o + ((-1:ℤ) * e2) + ((-1:ℤ) * zz) + fw + ((-1:ℤ) * u8) + x + k + ((-1:ℤ) * kr)) + (1) := by linarith only [r3,r5,r18,r23,r27]
        have cg445 : 0 ≤ (o + ((-1:ℤ) * e2) + ((-1:ℤ) * zz) + fw + ((-1:ℤ) * u8) + x + k + ((-1:ℤ) * kr)) := by clear * - cg445raw; omega
        have cg446raw : 0 ≤ 4 * ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + ((-3:ℤ) * u17) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) + (3) := by linarith only [d3a,d17a,negz]
        have cg446 : 0 ≤ ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + ((-3:ℤ) * u17) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) := by clear * - cg446raw; omega
        have cg448raw : 0 ≤ 696 * ((-1:ℤ) + (5 * g1) + ((-28:ℤ) * u3) + (2 * o) + ((-3:ℤ) * e2) + ((-1:ℤ) * zz) + x + ((-2:ℤ) * wp) + V + ((-5:ℤ) * kr) + (3 * fw) + u8 + (3 * k) + ((-2:ℤ) * R) + zd + a + (2 * sc) + ((-1:ℤ) * u16) + (2 * bb) + ((-6:ℤ) * u17)) + (642) := by linarith only [d3a,r3,r15,r16,r18,r23,r27,r28,d16a,d17a,negz,d8ch1b1,cg431,cg435,cg439]
        have cg448 : 0 ≤ ((-1:ℤ) + (5 * g1) + ((-28:ℤ) * u3) + (2 * o) + ((-3:ℤ) * e2) + ((-1:ℤ) * zz) + x + ((-2:ℤ) * wp) + V + ((-5:ℤ) * kr) + (3 * fw) + u8 + (3 * k) + ((-2:ℤ) * R) + zd + a + (2 * sc) + ((-1:ℤ) * u16) + (2 * bb) + ((-6:ℤ) * u17)) := by clear * - cg448raw; omega
        have cg451raw : 0 ≤ 6 * ((-1:ℤ) + (3 * g1) + ((-10:ℤ) * u3) + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-4:ℤ) * x) + ((-1:ℤ) * wp) + V + ((-2:ℤ) * kr) + k + fw + ((-1:ℤ) * R) + ((-5:ℤ) * u17) + (5 * u8)) + (3) := by linarith only [d3a,r3,r15,r16,r27,r28,d17a,d8ch1b1,cg431,cg435,cg445,cg446]
        have cg451 : 0 ≤ ((-1:ℤ) + (3 * g1) + ((-10:ℤ) * u3) + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-4:ℤ) * x) + ((-1:ℤ) * wp) + V + ((-2:ℤ) * kr) + k + fw + ((-1:ℤ) * R) + ((-5:ℤ) * u17) + (5 * u8)) := by clear * - cg451raw; omega
        have cg453raw : 0 ≤ 110 * ((-2:ℤ) + (7 * g1) + ((-43:ℤ) * u3) + (3 * o) + ((-5:ℤ) * e2) + ((-2:ℤ) * zz) + x + ((-3:ℤ) * wp) + V + ((-7:ℤ) * kr) + (4 * k) + (4 * fw) + ((-3:ℤ) * R) + u8 + zd + a + (2 * sc) + ((-1:ℤ) * u16) + (3 * bb) + ((-10:ℤ) * u17)) + (106) := by linarith only [d3a,r3,r15,r16,r27,r28,d16a,d17a,d8ch1b1,cg425,cg431,cg435,cg445,cg446,cg448]
        have cg453 : 0 ≤ ((-2:ℤ) + (7 * g1) + ((-43:ℤ) * u3) + (3 * o) + ((-5:ℤ) * e2) + ((-2:ℤ) * zz) + x + ((-3:ℤ) * wp) + V + ((-7:ℤ) * kr) + (4 * k) + (4 * fw) + ((-3:ℤ) * R) + u8 + zd + a + (2 * sc) + ((-1:ℤ) * u16) + (3 * bb) + ((-10:ℤ) * u17)) := by clear * - cg453raw; omega
        have cg455raw : 0 ≤ 10 * (1 + (5 * g1) + ((-15:ℤ) * u3) + (2 * o) + ((-4:ℤ) * e2) + ((-2:ℤ) * zz) + (3 * sc) + k + ((-2:ℤ) * R) + ((-3:ℤ) * x) + ((-2:ℤ) * wp) + ((-3:ℤ) * kr) + (2 * fw) + (2 * a) + (4 * u8) + (2 * zd) + ((-2:ℤ) * u16) + (2 * bb) + ((-4:ℤ) * u17)) + (8) := by linarith only [d3a,r3,r5,r12,r15,r16,r28,r40,d16a,r43,d17a,d8ch1b0z,d8ch1b1,r11h1b0,cg431,cg445,cg453]
        have cg455 : 0 ≤ (1 + (5 * g1) + ((-15:ℤ) * u3) + (2 * o) + ((-4:ℤ) * e2) + ((-2:ℤ) * zz) + (3 * sc) + k + ((-2:ℤ) * R) + ((-3:ℤ) * x) + ((-2:ℤ) * wp) + ((-3:ℤ) * kr) + (2 * fw) + (2 * a) + (4 * u8) + (2 * zd) + ((-2:ℤ) * u16) + (2 * bb) + ((-4:ℤ) * u17)) := by clear * - cg455raw; omega
        by_cases sp470 : (u17 ≤ 0)
        ·
          linarith only [d8ch1b0z,cg426,sp470,cg445,d8ch1b1,r43,r27,r42,r12,r40,r13,d0bz,r2,r16,r11h1b0,r44,d16ch0b0,r28,r15,r3]
        ·
          have sp470z : ((-1:ℤ) + u17) ≥ 0 := by clear * - sp470; omega
          have cg476raw : 0 ≤ 55 * (1 + (7 * g1) + ((-19:ℤ) * u3) + (2 * o) + ((-4:ℤ) * e2) + ((-2:ℤ) * zz) + sc + k + ((-3:ℤ) * R) + ((-9:ℤ) * x) + ((-2:ℤ) * wp) + (2 * V) + ((-4:ℤ) * kr) + (2 * fw) + a + ((-1:ℤ) * u16) + ((-7:ℤ) * u17) + (11 * u8) + zd) + (40) := by linarith only [d3a,r3,r12,r15,r16,r27,r28,r40,r43,d17a,d8ch1b1,r11h1b0,cg445,cg446,cg451,cg455]
          have cg476 : 0 ≤ (1 + (7 * g1) + ((-19:ℤ) * u3) + (2 * o) + ((-4:ℤ) * e2) + ((-2:ℤ) * zz) + sc + k + ((-3:ℤ) * R) + ((-9:ℤ) * x) + ((-2:ℤ) * wp) + (2 * V) + ((-4:ℤ) * kr) + (2 * fw) + a + ((-1:ℤ) * u16) + ((-7:ℤ) * u17) + (11 * u8) + zd) := by clear * - cg476raw; omega
          have cg481raw : 0 ≤ 6 * (1 + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-1:ℤ) * R) + g1 + (2 * x) + ((-1:ℤ) * wp) + ((-1:ℤ) * kr) + fw + ((-3:ℤ) * u8) + bb + ((-1:ℤ) * u17)) + (4) := by linarith only [r3,r7,r12,r15,r16,r18,r23,r27,r28,r34,d17a,d8ch1b1,sp470z]
          have cg481 : 0 ≤ (1 + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-1:ℤ) * R) + g1 + (2 * x) + ((-1:ℤ) * wp) + ((-1:ℤ) * kr) + fw + ((-3:ℤ) * u8) + bb + ((-1:ℤ) * u17)) := by clear * - cg481raw; omega
          linarith only [cg476,cg481,sp470z,cg445,cg433,d8ch1b1,r43,r27,r12,r40,r2,r16,r11h1b0,r44,d16ch0b0,r28,r15,r3]
    ·
      have cg486raw : 0 ≤ 2 * (o + ((-1:ℤ) * e2) + ((-1:ℤ) * zz)) + (1) := by linarith only [r3,r5,r31]
      have cg486 : 0 ≤ (o + ((-1:ℤ) * e2) + ((-1:ℤ) * zz)) := by clear * - cg486raw; omega
      have cg487raw : 0 ≤ 2 * (o + ((-1:ℤ) * e2) + ((-1:ℤ) * zz) + fw + ((-1:ℤ) * u8) + x + k + ((-1:ℤ) * kr)) + (1) := by linarith only [r3,r5,r18,r23,r27]
      have cg487 : 0 ≤ (o + ((-1:ℤ) * e2) + ((-1:ℤ) * zz) + fw + ((-1:ℤ) * u8) + x + k + ((-1:ℤ) * kr)) := by clear * - cg487raw; omega
      have cg489raw : 0 ≤ 4 * ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + ((-3:ℤ) * u17) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) + (3) := by linarith only [d3a,d17a,negz]
      have cg489 : 0 ≤ ((-1:ℤ) + (4 * g1) + ((-4:ℤ) * u3) + ((-2:ℤ) * bb) + ((-3:ℤ) * u17) + (11 * u8) + ((-13:ℤ) * x) + ((-1:ℤ) * R)) := by clear * - cg489raw; omega
      have cg491raw : 0 ≤ 4 * ((-1:ℤ) + ((-1:ℤ) * kr) + x + k) + (2) := by linarith only [d0bz,r13,r16,r27,r42,d8ch1b0z]
      have cg491 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * kr) + x + k) := by clear * - cg491raw; omega
      have cg492raw : 0 ≤ 4 * ((-1:ℤ) + ((-2:ℤ) * kr) + x + k) + (2) := by linarith only [d0bz,r13,r16,r27,r42,d8ch1b0z]
      have cg492 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * kr) + x + k) := by clear * - cg492raw; omega
      have cg494raw : 0 ≤ 44 * ((-1:ℤ) + (2 * g1) + ((-8:ℤ) * u3) + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-2:ℤ) * x) + ((-1:ℤ) * wp) + k + ((-1:ℤ) * kr) + fw + ((-1:ℤ) * R) + ((-2:ℤ) * u17) + (2 * u8)) + (28) := by linarith only [d0bz,d3a,r3,r13,r15,r27,r28,r42,d17a,d8ch1b0z,d8ch1b1,cg487,cg489]
      have cg494 : 0 ≤ ((-1:ℤ) + (2 * g1) + ((-8:ℤ) * u3) + o + ((-2:ℤ) * e2) + ((-1:ℤ) * zz) + ((-2:ℤ) * x) + ((-1:ℤ) * wp) + k + ((-1:ℤ) * kr) + fw + ((-1:ℤ) * R) + ((-2:ℤ) * u17) + (2 * u8)) := by clear * - cg494raw; omega
      have cg496raw : 0 ≤ 8 * ((2 * g1) + ((-4:ℤ) * u3) + o + zz + sc + k + ((-1:ℤ) * R) + ((-1:ℤ) * wp) + fw + (3 * u8) + yd + ((-2:ℤ) * kr) + V + ((-1:ℤ) * u16) + bb + ((-3:ℤ) * u17)) + (4) := by linarith only [d3a,r3,r7,r12,r15,r18,r23,r25,r27,r28,r31,d16b,r43,d17a,d8ch1b1,cg491]
      have cg496 : 0 ≤ ((2 * g1) + ((-4:ℤ) * u3) + o + zz + sc + k + ((-1:ℤ) * R) + ((-1:ℤ) * wp) + fw + (3 * u8) + yd + ((-2:ℤ) * kr) + V + ((-1:ℤ) * u16) + bb + ((-3:ℤ) * u17)) := by clear * - cg496raw; omega
      have cg499raw : 0 ≤ 23 * ((-1:ℤ) + (3 * g1) + ((-12:ℤ) * u3) + o + zz + sc + k + ((-1:ℤ) * R) + ((-1:ℤ) * x) + ((-1:ℤ) * wp) + V + ((-1:ℤ) * kr) + (2 * fw) + (4 * u8) + yd + ((-1:ℤ) * u16) + ((-1:ℤ) * u17)) + (22) := by linarith only [d3a,r3,r7,r12,r15,r16,r18,r23,r25,r27,r28,d16b,r43,d17a,d8ch1b0z,d8ch1b1,cg489,cg496]
      have cg499 : 0 ≤ ((-1:ℤ) + (3 * g1) + ((-12:ℤ) * u3) + o + zz + sc + k + ((-1:ℤ) * R) + ((-1:ℤ) * x) + ((-1:ℤ) * wp) + V + ((-1:ℤ) * kr) + (2 * fw) + (4 * u8) + yd + ((-1:ℤ) * u16) + ((-1:ℤ) * u17)) := by clear * - cg499raw; omega
      linarith only [cg494,cg486,cg487,cg492,cg499,d8ch1b1,r25,r43,r27,r12,d16ch1b0,r2,r16,negz,r44,r28,r15,r3]
theorem improvedEasyExt6419 (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc bb : ℤ)
    (hs40 : (((min ((m + 1) / 2) (th - m)) - 0) ≤ (a + (2 * R))))
    (hs42 : ((zd % 16) = 0))
    (hs41 : ((g1 % 16) = 0))
    (hs16 : (o = ((2 * e2) + zz)))
    (hs15 : ((a + h) = ((2 * o) + yy)))
    (hs14 : (zz ≤ 1))
    (hs39 : ((m > 0) → ((min 0 (min (((h + 0) + 0) - (2 * m)) (((a + 0) + zz) + (4 * (R - g1))))) ≤ ((a + 0) - (4 * m)))))
    (hs13 : (zz ≥ 0))
    (hs12 : (yy ≤ 1))
    (hs38 : ((-(max (a + 0) (max (((4 * m) + 0) - 0) ((((2 * m) + a) + 0) - h)))) ≤ (zz + (4 * (R - g1)))))
    (hs10 : (m ≤ (2 * th)))
    (hs37 : ((g1 = 0) ∨ (zd = 0)))
    (hs36 : (sc = ((k + R) - g1)))
    (hs9 : (m ≥ 0))
    (hcomb : (((4 * (max 0 (-V))) - bb) ≤ ((((((7 * x) - g1) - (2 * (loss - k))) + 0) - 0) - 0)))
    (hs34 : (x = (e2 + wp)))
    (hs35 : (V = (kr - (2 * x))))
    (hs8 : (wp ≥ 0))
    (hs33 : (loss = (-(o + (2 * fw)))))
    (hs7 : (P ≥ 0))
    (hs32 : ((min kr po) ≤ sr))
    (hs31 : ((min po sr) ≤ kr))
    (hnonneg : (bb ≥ 0))
    (hden : (((((2 * (max 0 (-V))) - (2 * x)) + loss) - k) ≤ 0))
    (hs30 : ((min kr sr) ≤ po))
    (hs5 : (yd ≥ 0))
    (hs29 : (po = (a + (2 * R))))
    (hs28 : (k = (2 * kr)))
    (hs27 : (fw = ((wp + R) - g1)))
    (hs3 : (g ≥ 0))
    (hs26 : (fw = ((sr - o) - g)))
    (hs2 : (o ≥ 0))
    (hs43 : ((g1 > 0) → (zz = 0)))
    (hs1 : (h ≥ 0))
    (hblockzero : ((((((4 * (max 0 (-V))) + 0) + V) + sc) + zz) ≤ (bb + 3)))
    (hs23 : ((min (g + zd) (g1 + yd)) ≤ wp))
    (hs22 : (P = (e2 + (2 * wp))))
    (hs21 : ((((g - 0) - R) - (((max 0 (((th - ((m + 1) / 2)) - h) - 0)) + 1) / 2)) ≤ P))
    (hs19 : (loss ≤ ((max 0 ((2 * m) - th)) + 0)))
    (hs20 : ((((m + 1) / 2) > (th - m)) → ((((th - m) - 0) - a) = (2 * R))))
    (hs0 : (a ≥ 0))
    (hs17 : (th = (o + (2 * g))))
    (hs18 : (k ≥ ((2 * ((m + 1) / 2)) - 0)))
    (hblockq : ((min (((((((4 * (max 0 (-V))) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) (((((((((4 * (max 0 (-V))) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V)) ≤ (bb + 3)))
    (hdiv4 : ((bb % 4) = 0)) : (((15 * g1) + (44 * (max 0 (-V)))) ≤ (((((52 * x) + (4 * R)) + (11 * bb)) + 0) - 0)) := by
  let u0 : ℤ := ((m + 1) / 2)
  let u1 : ℤ := (min u0 (th - m))
  let u2 : ℤ := (zd / 16)
  let u3 : ℤ := (g1 / 16)
  let u4 : ℤ := (min (((h + 0) + 0) - (2 * m)) (((a + 0) + zz) + (4 * (R - g1))))
  let u5 : ℤ := (min 0 u4)
  let u6 : ℤ := (max (((4 * m) + 0) - 0) ((((2 * m) + a) + 0) - h))
  let u7 : ℤ := (max (a + 0) u6)
  let u8 : ℤ := (max 0 (-V))
  let u9 : ℤ := (min kr po)
  let u10 : ℤ := (min po sr)
  let u11 : ℤ := (min kr sr)
  let u12 : ℤ := (min (g + zd) (g1 + yd))
  let u13 : ℤ := (max 0 (((th - u0) - h) - 0))
  let u14 : ℤ := ((u13 + 1) / 2)
  let u15 : ℤ := (max 0 ((2 * m) - th))
  let u16 : ℤ := (min (((((((4 * u8) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) (((((((((4 * u8) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V))
  let u17 : ℤ := (bb / 4)
  have d0a : (((m + 1) - (2 * u0)) ≥ 0) := by
    clear * - u0
    unfold u0
    first | omega | (split <;> omega)
  have d0b : (2 > ((m + 1) - (2 * u0))) := by
    clear * - u0
    unfold u0
    first | omega | (split <;> omega)
  have d1a : (u1 ≤ u0) := by
    clear * - u1
    unfold u1
    first | omega | (split <;> omega)
  have d1b : (u1 ≤ (th - m)) := by
    clear * - u1
    unfold u1
    first | omega | (split <;> omega)
  have r0 : ((u1 - 0) ≤ (a + (2 * R))) := hs40
  have d3a : ((g1 - (16 * u3)) ≥ 0) := by
    clear * - u3
    unfold u3
    first | omega | (split <;> omega)
  have r2 : ((g1 - (16 * u3)) = 0) := by
    clear * - hs41 u3
    first | exact hs41 | (change ((g1 - (16 * u3)) = 0) at hs41; omega) | (dsimp only [u3]; omega)
  have r3 : (o = ((2 * e2) + zz)) := hs16
  have r4 : ((a + h) = ((2 * o) + yy)) := hs15
  have r5 : (zz ≤ 1) := hs14
  have d4a : (u4 ≤ (((h + 0) + 0) - (2 * m))) := by
    clear * - u4
    unfold u4
    first | omega | (split <;> omega)
  have d4b : (u4 ≤ (((a + 0) + zz) + (4 * (R - g1)))) := by
    clear * - u4
    unfold u4
    first | omega | (split <;> omega)
  have r7 : (zz ≥ 0) := hs13
  have r8 : (yy ≤ 1) := hs12
  have r10 : (m ≤ (2 * th)) := hs10
  have r12 : (sc = ((k + R) - g1)) := hs36
  have r13 : (m ≥ 0) := hs9
  have r14 : (((4 * u8) - bb) ≤ ((((((7 * x) - g1) - (2 * (loss - k))) + 0) - 0) - 0)) := hcomb
  have r15 : (x = (e2 + wp)) := hs34
  have r16 : (V = (kr - (2 * x))) := hs35
  have r17 : (wp ≥ 0) := hs8
  have r18 : (loss = (-(o + (2 * fw)))) := hs33
  have r19 : (P ≥ 0) := hs7
  have d9a : (u9 ≤ kr) := by
    clear * - u9
    unfold u9
    first | omega | (split <;> omega)
  have d9b : (u9 ≤ po) := by
    clear * - u9
    unfold u9
    first | omega | (split <;> omega)
  have r20 : (u9 ≤ sr) := hs32
  have r22 : (bb ≥ 0) := hnonneg
  have r23 : (((((2 * u8) - (2 * x)) + loss) - k) ≤ 0) := hden
  have r25 : (yd ≥ 0) := hs5
  have r26 : (po = (a + (2 * R))) := hs29
  have r27 : (k = (2 * kr)) := hs28
  have r28 : (fw = ((wp + R) - g1)) := hs27
  have r29 : (g ≥ 0) := hs3
  have r30 : (fw = ((sr - o) - g)) := hs26
  have r31 : (o ≥ 0) := hs2
  have r33 : (h ≥ 0) := hs1
  have r34 : ((((((4 * u8) + 0) + V) + sc) + zz) ≤ (bb + 3)) := hblockzero
  have d12a : (u12 ≤ (g + zd)) := by
    clear * - u12
    unfold u12
    first | omega | (split <;> omega)
  have r35 : (u12 ≤ wp) := hs23
  have r36 : (P = (e2 + (2 * wp))) := hs22
  have d14a : (((u13 + 1) - (2 * u14)) ≥ 0) := by
    clear * - u14
    unfold u14
    first | omega | (split <;> omega)
  have d14b : (2 > ((u13 + 1) - (2 * u14))) := by
    clear * - u14
    unfold u14
    first | omega | (split <;> omega)
  have r37 : ((((g - 0) - R) - u14) ≤ P) := hs21
  have r38 : (loss ≤ (u15 + 0)) := hs19
  have r40 : (a ≥ 0) := hs0
  have r41 : (th = (o + (2 * g))) := hs17
  have r42 : (k ≥ ((2 * u0) - 0)) := hs18
  have d16a : (u16 ≤ (((((((4 * u8) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V)) := by
    clear * - u16
    unfold u16
    first | omega | (split <;> omega)
  have d16b : (u16 ≤ (((((((((4 * u8) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V)) := by
    clear * - u16
    unfold u16
    first | omega | (split <;> omega)
  have r43 : (u16 ≤ (bb + 3)) := hblockq
  have d17a : ((bb - (4 * u17)) ≥ 0) := by
    clear * - u17
    unfold u17
    first | omega | (split <;> omega)
  have r44 : ((bb - (4 * u17)) = 0) := by
    clear * - hdiv4 u17
    first | exact hdiv4 | (change ((bb - (4 * u17)) = 0) at hdiv4; omega) | (dsimp only [u17]; omega)
  have d1c : ((u1 = u0)) ∨ ((u1 = (th - m))) := by
    clear * - u1
    unfold u1
    first | omega | (split <;> omega)
  have d4c : ((u4 = (((h + 0) + 0) - (2 * m)))) ∨ ((u4 = (((a + 0) + zz) + (4 * (R - g1))))) := by
    clear * - u4
    unfold u4
    first | omega | (split <;> omega)
  have d5c : ((u4 ≥ 0) ∧ (0 = u5)) ∨ ((¬ (u4 ≥ 0)) ∧ (u5 = u4)) := by
    clear * - u5
    unfold u5
    first | omega | (split <;> omega)
  have r6 : ((0 ≥ m)) ∨ ((u5 ≤ ((a + 0) - (4 * m)))) := by
    clear * - hs39 u5
    first | exact hs39 | (change ((m > 0) → (u5 ≤ ((a + 0) - (4 * m)))) at hs39; omega) | (dsimp only [u5]; omega)
  have r11 : ((g1 = 0)) ∨ ((zd = 0)) := by
    clear * - hs37
    first | exact hs37 | (change ((g1 = 0) ∨ (zd = 0)) at hs37; omega) | (dsimp only []; omega)
  have d8c : (((-V) ≤ 0) ∧ (0 = u8)) ∨ ((¬ ((-V) ≤ 0)) ∧ (u8 = (-V))) := by
    clear * - u8
    unfold u8
    first | omega | (split <;> omega)
  have d9c : ((u9 = kr)) ∨ ((u9 = po)) := by
    clear * - u9
    unfold u9
    first | omega | (split <;> omega)
  have d12c : ((u12 = (g + zd))) ∨ ((u12 = (g1 + yd))) := by
    clear * - u12
    unfold u12
    first | omega | (split <;> omega)
  have d13c : (((((th - u0) - h) - 0) ≤ 0) ∧ (0 = u13)) ∨ ((¬ ((((th - u0) - h) - 0) ≤ 0)) ∧ (u13 = (((th - u0) - h) - 0))) := by
    clear * - u13
    unfold u13
    first | omega | (split <;> omega)
  have d15c : ((((2 * m) - th) ≤ 0) ∧ (0 = u15)) ∨ ((¬ (((2 * m) - th) ≤ 0)) ∧ (u15 = ((2 * m) - th))) := by
    clear * - u15
    unfold u15
    first | omega | (split <;> omega)
  have d16c : ((u16 = (((((((4 * u8) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V))) ∨ ((u16 = (((((((((4 * u8) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V))) := by
    clear * - u16
    unfold u16
    first | omega | (split <;> omega)
  exact algebraicCut a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc bb u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 d0a d0b d1a d1b r0 d3a r2 r3 r4 r5 d4a d4b r7 r8 r10 r12 r13 r14 r15 r16 r17 r18 r19 d9a d9b r20 r22 r23 r25 r26 r27 r28 r29 r30 r31 r33 r34 d12a r35 r36 d14a d14b r37 r38 r40 r41 r42 d16a d16b r43 d17a r44 d1c d4c d5c r6 r11 d8c d9c d12c d13c d15c d16c
#print axioms improvedEasyExt6419
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
