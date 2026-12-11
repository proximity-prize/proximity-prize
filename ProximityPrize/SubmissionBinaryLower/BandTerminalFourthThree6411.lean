import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
private theorem algebraicCut (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc block u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 : ℤ)
    (r2 : (o ≥ 0))
    (r3 : (g ≥ 0))
    (r4 : (g1 ≥ 0))
    (r5 : (yd ≥ 0))
    (r6 : (zd ≥ 0))
    (r7 : (P ≥ 0))
    (r8 : (wp ≥ 0))
    (r9 : (m ≥ 0))
    (r10 : (m ≤ (2 * th)))
    (r11 : (yy ≥ 0))
    (r12 : (yy ≤ 1))
    (r13 : (zz ≥ 0))
    (r14 : (zz ≤ 1))
    (r15 : ((a + h) = ((2 * o) + yy)))
    (r16 : (o = ((2 * e2) + zz)))
    (r17 : (th = (o + (2 * g))))
    (d0a : (((m + 1) - (2 * u0)) ≥ 0))
    (d0b : (2 > ((m + 1) - (2 * u0))))
    (r18 : (k ≥ ((2 * u0) - 0)))
    (r19 : (loss ≤ (u1 + 0)))
    (d3a : (((u2 + 1) - (2 * u3)) ≥ 0))
    (d3b : (2 > ((u2 + 1) - (2 * u3))))
    (r21 : ((((g - 0) - R) - u3) ≤ P))
    (r22 : (P = (e2 + (2 * wp))))
    (d4a : (u4 ≤ (g + zd)))
    (r23 : (u4 ≤ wp))
    (d5a : (u5 ≤ wp))
    (r24 : (u5 ≤ (g + zd)))
    (d6a : (u6 ≤ wp))
    (r26 : (fw = ((sr - o) - g)))
    (r27 : (fw = ((wp + R) - g1)))
    (r28 : (k = (2 * kr)))
    (r29 : (po = (a + (2 * R))))
    (d7a : (u7 ≤ kr))
    (d7b : (u7 ≤ sr))
    (r30 : (u7 ≤ po))
    (d8a : (u8 ≤ po))
    (d8b : (u8 ≤ sr))
    (r31 : (u8 ≤ kr))
    (d9a : (u9 ≤ kr))
    (d9b : (u9 ≤ po))
    (r32 : (u9 ≤ sr))
    (r33 : (loss = (-(o + (2 * fw)))))
    (r34 : (x = (e2 + wp)))
    (r35 : (V = (kr - (2 * x))))
    (r36 : (sc = ((k + R) - g1)))
    (d10a : (u10 ≥ (((4 * m) + 0) - 1)))
    (d10b : (u10 ≥ ((((2 * m) + a) + 0) - h)))
    (d11a : (u11 ≥ (a + 0)))
    (d11b : (u11 ≥ u10))
    (r38 : ((-u11) ≤ (zz + (4 * (R - g1)))))
    (d12a : (u12 ≤ (((h + 1) + 2) - (2 * m))))
    (d12b : (u12 ≤ (((a + 3) + zz) + (4 * (R - g1)))))
    (d14a : (u14 ≤ u0))
    (r40 : ((u14 - 0) ≤ (a + (2 * R))))
    (d15a : ((g1 - (16 * u15)) ≥ 0))
    (r41 : ((g1 - (16 * u15)) = 0))
    (d16a : ((zd - (16 * u16)) ≥ 0))
    (r42 : ((zd - (16 * u16)) = 0))
    (r43 : (yy = u17))
    (r44 : (zz = u18))
    (r46 : (a = 1))
    (r47 : (h ≥ 2))
    (r48 : (((a + zz) + (4 * sc)) ≥ 18))
    (r49 : (((((2 * u19) - (2 * x)) + loss) - k) ≤ (-5:ℤ)))
    (r50 : (((4 * u19) - block) ≤ ((((((7 * x) - g1) - (2 * (loss - k))) + 0) - 0) - 10)))
    (r51 : (block ≥ 0))
    (d20a : (u20 ≤ ((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V)))
    (d21a : (u21 ≥ (((4 * u19) + 0) + u20)))
    (d22b : (4 > (u21 - (4 * u22))))
    (r52 : (block = u23))
    (d1c : ((((2 * m) - th) ≤ 0) ∧ (0 = u1)) ∨ ((¬ (((2 * m) - th) ≤ 0)) ∧ (u1 = ((2 * m) - th))))
    (r20 : ((u0 ≤ (th - m))) ∨ (((((th - m) - 0) - a) = (2 * R))))
    (d2c : (((((th - u0) - h) - 0) ≤ 0) ∧ (0 = u2)) ∨ ((¬ ((((th - u0) - h) - 0) ≤ 0)) ∧ (u2 = (((th - u0) - h) - 0))))
    (d4c : ((u4 = (g + zd))) ∨ ((u4 = (g1 + yd))))
    (d5c : ((u5 = wp)) ∨ ((u5 = (g1 + yd))))
    (d6c : ((u6 = wp)) ∨ ((u6 = (g + zd))))
    (d7c : ((u7 = kr)) ∨ ((u7 = sr)))
    (d8c : ((u8 = po)) ∨ ((u8 = sr)))
    (d9c : ((u9 = kr)) ∨ ((u9 = po)))
    (r37 : ((g1 = 0)) ∨ ((zd = 0)))
    (d10c : ((u10 = (((4 * m) + 0) - 1))) ∨ ((u10 = ((((2 * m) + a) + 0) - h))))
    (d11c : ((u11 = (a + 0))) ∨ ((u11 = u10)))
    (d12c : ((u12 = (((h + 1) + 2) - (2 * m)))) ∨ ((u12 = (((a + 3) + zz) + (4 * (R - g1))))))
    (d13c : ((u12 ≥ 3) ∧ (3 = u13)) ∨ ((¬ (u12 ≥ 3)) ∧ (u13 = u12)))
    (r39 : ((0 ≥ m)) ∨ ((u13 ≤ ((a + 4) - (4 * m)))))
    (d14c : ((u14 = u0)) ∨ ((u14 = (th - m))))
    (d17c : ((g > 0) ∧ (1 = u17)) ∨ ((¬ (g > 0)) ∧ (0 = u17)))
    (d18c : ((g1 > 0) ∧ (1 = u18)) ∨ ((¬ (g1 > 0)) ∧ (0 = u18)))
    (d19c : (((-V) ≤ 0) ∧ (0 = u19)) ∨ ((¬ ((-V) ≤ 0)) ∧ (u19 = (-V))))
    (d20c : ((u20 = ((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V))) ∨ ((u20 = ((((((g1 - x) + sc) + zz) + yd) + e2) + V))))
    (d23c : ((g1 > (3 * x)) ∧ (u23 = (4 * u22))) ∨ ((¬ (g1 > (3 * x))) ∧ (0 = u23))) : ((((((109 * x) + (16 * zz)) + (19 * R)) + (10 * block)) + (-63:ℤ)) ≥ ((29 * g1) + (40 * u19))) := by
  by_contra neg
  rcases d8c with d8ch0b0 | d8ch1b0
  ·
    rcases d7c with d7ch0b0 | d7ch1b0
    ·
      rcases d9c with d9ch0b0 | d9ch1b0
      ·
        rcases d10c with d10ch0b0 | d10ch1b0
        ·
          rcases d12c with d12ch0b0 | d12ch1b0
          ·
            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
            ·
              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
              ·
                rcases d4c with d4ch0b0 | d4ch1b0
                ·
                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  linarith only [d4ch0b0,d18ch0b0z,d19ch0b1,d7ch0b0,d8ch0b0,negz,r51,r48,r46,r36,r34,d8b,d7b,r29,r28,r27,r26,r23,r16,r14,r6]
                ·
                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                  linarith only [r30,r46,r29,r33,r47,r5,r34,r12,r14,r15,r49,r16,r23,r27,negz,r51,r28,d19ch0b1,d7ch0b0,d18ch0b0z,d4ch1b0]
              ·
                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                linarith only [r28,r15,r51,r12,d19ch0b1,d18ch1b0z,d7ch0b0,r16,r48,r34,r30,d18ch1b1,r44,negz,r36,r29,r46,r8,r47]
            ·
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
              linarith only [r46,d8ch0b0,d12b,r51,d19ch1b1,r13,d0bz,r29,negz,r34,r35,r27,d19ch1b0z,r47,r31,r33,r18,r28,r49,d12ch0b0,r16]
          ·
            rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
            ·
              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
              ·
                rcases d4c with d4ch0b0 | d4ch1b0
                ·
                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have cg1raw : 0 ≤ 2248 * (46 + ((-19:ℤ) * R) + (2 * a) + ((-9:ℤ) * block) + ((-2:ℤ) * e2) + (28 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + po + (3 * sc) + (36 * u19) + ((-100:ℤ) * x) + ((-1:ℤ) * yy) + ((-16:ℤ) * zz)) + (1344) := by linarith only [r8,r9,r12,r14,r15,r16,r28,r29,r30,r34,r36,d12a,r46,r48,r51,negz,d12ch1b0,d7ch0b0,d19ch0b1]
                  have cg1 : 0 ≤ (46 + ((-19:ℤ) * R) + (2 * a) + ((-9:ℤ) * block) + ((-2:ℤ) * e2) + (28 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + po + (3 * sc) + (36 * u19) + ((-100:ℤ) * x) + ((-1:ℤ) * yy) + ((-16:ℤ) * zz)) := by clear * - cg1raw; omega
                  have cg4raw : 0 ≤ 2248 * ((-2:ℤ) + ((-7:ℤ) * R) + ((-1:ℤ) * a) + ((-1:ℤ) * e2) + (6 * g1) + h + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + po + (2 * sc) + (3 * u19) + ((-8:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) + (904) := by linarith only [r8,r9,r12,r14,r15,r16,r28,r29,r30,r34,r36,d12a,r46,r48,r51,negz,d12ch1b0,d7ch0b0,d19ch0b1]
                  have cg4 : 0 ≤ ((-2:ℤ) + ((-7:ℤ) * R) + ((-1:ℤ) * a) + ((-1:ℤ) * e2) + (6 * g1) + h + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + po + (2 * sc) + (3 * u19) + ((-8:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) := by clear * - cg4raw; omega
                  have cg7raw : 0 ≤ 504 * (((-10:ℤ) * R) + a + ((-3:ℤ) * block) + ((-1:ℤ) * e2) + fw + (12 * g1) + h + ((-3:ℤ) * kr) + po + (5 * sc) + (12 * u19) + wp + ((-33:ℤ) * x) + ((-1:ℤ) * yy) + ((-5:ℤ) * zz)) + (360) := by linarith only [r6,r8,r9,r12,r14,r15,r23,r26,r27,r28,r29,d7b,r30,r34,r36,d12a,r46,r48,d12ch1b0,d7ch0b0,d4ch0b0,cg1]
                  have cg7 : 0 ≤ (((-10:ℤ) * R) + a + ((-3:ℤ) * block) + ((-1:ℤ) * e2) + fw + (12 * g1) + h + ((-3:ℤ) * kr) + po + (5 * sc) + (12 * u19) + wp + ((-33:ℤ) * x) + ((-1:ℤ) * yy) + ((-5:ℤ) * zz)) := by clear * - cg7raw; omega
                  have cg11raw : 0 ≤ 168 * ((-10:ℤ) + ((-5:ℤ) * R) + ((-1:ℤ) * e2) + fw + (4 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * m) + o + po + (3 * sc) + ((-1:ℤ) * u7) + wp + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (96) := by linarith only [r6,r8,r9,r12,r14,r15,r16,r23,r26,r27,r28,r29,d7b,r30,r36,d12a,r46,r48,d12ch1b0,d7ch0b0,d4ch0b0]
                  have cg11 : 0 ≤ ((-10:ℤ) + ((-5:ℤ) * R) + ((-1:ℤ) * e2) + fw + (4 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * m) + o + po + (3 * sc) + ((-1:ℤ) * u7) + wp + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg11raw; omega
                  have cg12raw : 0 ≤ 168 * ((-9:ℤ) + ((-9:ℤ) * R) + (2 * a) + ((-2:ℤ) * block) + ((-1:ℤ) * e2) + (2 * fw) + (10 * g1) + h + ((-4:ℤ) * kr) + po + (6 * sc) + (8 * u19) + wp + ((-22:ℤ) * x) + ((-1:ℤ) * yy) + ((-4:ℤ) * zz)) + (80) := by linarith only [r6,r8,r9,r12,r14,r15,r16,r23,r26,r27,r28,r29,d7b,r30,r36,d12a,r46,r48,d12ch1b0,d7ch0b0,d4ch0b0,cg7]
                  have cg12 : 0 ≤ ((-9:ℤ) + ((-9:ℤ) * R) + (2 * a) + ((-2:ℤ) * block) + ((-1:ℤ) * e2) + (2 * fw) + (10 * g1) + h + ((-4:ℤ) * kr) + po + (6 * sc) + (8 * u19) + wp + ((-22:ℤ) * x) + ((-1:ℤ) * yy) + ((-4:ℤ) * zz)) := by clear * - cg12raw; omega
                  have cg16raw : 0 ≤ 1436 * ((-7:ℤ) + ((-7:ℤ) * R) + ((-2:ℤ) * e2) + fw + (6 * g1) + h + ((-3:ℤ) * kr) + ((-1:ℤ) * m) + o + po + (3 * sc) + u19 + ((-4:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) + (718) := by linarith only [r16,r27,r28,r36,r46,d7ch0b0,d19ch0b1,cg4,cg11]
                  have cg16 : 0 ≤ ((-7:ℤ) + ((-7:ℤ) * R) + ((-2:ℤ) * e2) + fw + (6 * g1) + h + ((-3:ℤ) * kr) + ((-1:ℤ) * m) + o + po + (3 * sc) + u19 + ((-4:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) := by clear * - cg16raw; omega
                  have cg18raw : 0 ≤ 240 * ((-13:ℤ) + ((-9:ℤ) * R) + (2 * a) + ((-1:ℤ) * block) + ((-3:ℤ) * e2) + (2 * fw) + (8 * g1) + h + ((-5:ℤ) * kr) + (2 * po) + (6 * sc) + (5 * u19) + ((-1:ℤ) * wp) + ((-13:ℤ) * x) + ((-1:ℤ) * yy) + ((-3:ℤ) * zz)) + (208) := by linarith only [r6,r14,r15,r16,r23,r26,r27,r28,r29,d7b,r30,r34,r36,r46,r48,r51,d7ch0b0,d19ch0b1,d4ch0b0,cg12]
                  have cg18 : 0 ≤ ((-13:ℤ) + ((-9:ℤ) * R) + (2 * a) + ((-1:ℤ) * block) + ((-3:ℤ) * e2) + (2 * fw) + (8 * g1) + h + ((-5:ℤ) * kr) + (2 * po) + (6 * sc) + (5 * u19) + ((-1:ℤ) * wp) + ((-13:ℤ) * x) + ((-1:ℤ) * yy) + ((-3:ℤ) * zz)) := by clear * - cg18raw; omega
                  have cg22raw : 0 ≤ 104 * ((-4:ℤ) + ((-4:ℤ) * R) + a + ((-2:ℤ) * e2) + fw + (3 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + po + (2 * sc) + u19 + ((-1:ℤ) * wp) + ((-3:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) + (65) := by linarith only [r6,r8,r9,r14,r15,r16,r23,r26,r27,r28,r29,d7b,r30,r34,r36,r46,r51,d7ch0b0,d19ch0b1,d4ch0b0,cg16,cg18]
                  have cg22 : 0 ≤ ((-4:ℤ) + ((-4:ℤ) * R) + a + ((-2:ℤ) * e2) + fw + (3 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + po + (2 * sc) + u19 + ((-1:ℤ) * wp) + ((-3:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) := by clear * - cg22raw; omega
                  linarith only [cg22,d8ch0b0,r16,d7ch0b0,r46,d7b,r36,r15,r29,d12a,d19ch0b1,r12,r14,d4ch0b0,r9,r51,negz,r23,r8,r34,r26,d12ch1b0,r27,r28,d8b,r6]
                ·
                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  linarith only [r5,r28,r16,r15,r30,r29,r46,r48,r47,negz,d7ch0b0,d12ch1b0,d19ch0b1,d4ch1b0,d12a,r51,r14,r9,r34,r23,r36,r12]
              ·
                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                linarith only [r31,r19,r16,d1ch0b1,r13,r49,d19ch1b1,negz,r27,r35,d19ch1b0z,r29,r51,r46,r33,r34,r28,d8ch0b0]
            ·
              rcases r39 with r39h0b0 | r39h1b0
              ·
                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                linarith only [r39h0b0,r12,r15,d1ch1b0z,r17,r47,r46,r3]
              ·
                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                ·
                  rcases d4c with d4ch0b0 | d4ch1b0
                  ·
                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    linarith only [r48,r34,r12,r26,r36,r6,d7ch0b0,d4ch0b0,r23,r15,d1ch1b0z,r51,r27,r16,d7b,negz,d8b,d12ch1b0,r17,r29,r46,d19ch0b1,r14,d12a,r3,d8ch0b0,r28]
                  ·
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                    linarith only [r29,r5,r27,d12a,d4ch1b0,negz,d7ch0b0,r26,r16,d7b,r15,r46,r14,r28,r34,r30,d1ch1b0z,r33,r49,r17,r12,d12ch1b0,r23,r51,d19ch0b1,r3]
                ·
                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  linarith only [d0bz,r46,r27,r16,r51,d8b,d19ch1b1,d19ch1b0z,r17,r33,negz,r28,r18,d1ch1b1,r19,r35,r26,r31,r49,r34,d8ch0b0,r13,r29]
        ·
          rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
          ·
            rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
            ·
              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
              linarith only [r12,d2ch0b0,r15,d10a,r9,d0a,r17,d10ch1b0,d17ch0b0z]
            ·
              have cg27raw : 0 ≤ 2 * ((-2:ℤ) + a + h + ((-1:ℤ) * o)) + (1) := by linarith only [r11,r15,r46,r47]
              have cg27 : 0 ≤ ((-2:ℤ) + a + h + ((-1:ℤ) * o)) := by clear * - cg27raw; omega
              linarith only [d17ch1b1,d10a,r9,r46,cg27,r15,r43,d10ch1b0]
          ·
            rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
            ·
              rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
              ·
                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                ·
                  rcases d4c with d4ch0b0 | d4ch1b0
                  ·
                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    linarith only [d19ch0b1,d8ch0b0,d1ch0b1,r19,r33,r23,r16,d2ch1b0z,r29,d8b,r47,negz,r46,r6,r51,r14,r34,r9,d0bz,r27,d4ch0b0,r26,r17]
                  ·
                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    linarith only [r23,d19ch0b1,r34,d1ch0b1,r47,r5,r27,r46,d18ch0b0z,r15,r16,d4ch1b0,negz,r19,r33,r12,r14,r51]
                ·
                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  linarith only [d8ch0b0,r16,r34,d19ch1b0z,r33,r51,r27,negz,r28,r44,r46,r29,r31,r19,d19ch1b1,d1ch0b1,d18ch0b1,r49,r35]
              ·
                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                linarith only [d1ch1b0z,d2ch1b0z,d10ch1b0,d10a,d0bz,r46,r47]
            ·
              have cg29raw : 0 ≤ 4 * ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy)) + (2) := by linarith only [r12,r13,r15,r16,r46,r47]
              have cg29 : 0 ≤ ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy)) := by clear * - cg29raw; omega
              linarith only [r15,r46,cg29,r11,d18ch1b1,r9,d10a,r16,d10ch1b0,r44]
      ·
        rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
        ·
          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
          ·
            rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
            ·
              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
              have cg30raw : 0 ≤ 48 * ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + fw + (2 * g1) + o + ((-13:ℤ) * u15) + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) + (31) := by linarith only [r14,r16,d3a,r21,r22,r26,r27,r29,d8b,d15a,r46,d8ch0b0,d2ch0b1,d18ch0b0z]
              have cg30 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + fw + (2 * g1) + o + ((-13:ℤ) * u15) + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg30raw; omega
              have cg31raw : 0 ≤ 48 * (P + ((-1:ℤ) * R) + ((-1:ℤ) * e2) + fw + g1 + o + ((-10:ℤ) * u15) + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) + (14) := by linarith only [r14,r16,d3a,r21,r22,r26,r27,r29,d8b,d15a,r46,d8ch0b0,d2ch0b1,d18ch0b0z]
              have cg31 : 0 ≤ (P + ((-1:ℤ) * R) + ((-1:ℤ) * e2) + fw + g1 + o + ((-10:ℤ) * u15) + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg31raw; omega
              have cg32raw : 0 ≤ 48 * ((-1:ℤ) + g1 + ((-7:ℤ) * u15) + ((-1:ℤ) * u3)) + (45) := by linarith only [d3a,d15a,d2ch0b1,d18ch0b0z]
              have cg32 : 0 ≤ ((-1:ℤ) + g1 + ((-7:ℤ) * u15) + ((-1:ℤ) * u3)) := by clear * - cg32raw; omega
              have cg37raw : 0 ≤ 16 * ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + fw + (2 * g1) + o + ((-19:ℤ) * u15) + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) + (12) := by linarith only [r16,r22,r27,d15a,cg30,cg31]
              have cg37 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + fw + (2 * g1) + o + ((-19:ℤ) * u15) + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg37raw; omega
              have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              linarith only [d2ch0b1,r27,r46,d3a,r41,cg37,d19ch0b0,r22,r29,negz,r21,d7ch0b0,cg32,d8ch0b0,r51,d7b,r16,r35,d8b,r34,r26,d19ch0b1]
            ·
              have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
              linarith only [r44,r30,r15,d7ch0b0,r46,negz,d18ch1b0z,r36,r16,r51,r29,r12,d18ch1b1,d19ch0b1,r34,r47,r8,r48,r28]
          ·
            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
            linarith only [r12,d7ch0b0,r18,r14,r17,r15,d7b,r34,d8ch0b0,d2ch0b0,r27,r31,r48,d19ch1b0z,r8,r51,r26,d19ch1b1,r36,r16,negz,r29,r46,r35,r28]
        ·
          rcases d10c with d10ch0b0 | d10ch1b0
          ·
            rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
            ·
              rcases d4c with d4ch0b0 | d4ch1b0
              ·
                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                ·
                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                  linarith only [r33,r15,r31,d19ch0b1,negz,r26,r29,r14,r34,r27,r6,r12,r51,d7ch0b0,r28,d4ch0b0,r46,r47,d7b,r16,d17ch0b0z,d8ch0b0,r23,r49]
                ·
                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                  linarith only [r15,r35,r46,r27,r26,d4ch0b0,negz,d19ch1b1,r47,r12,r6,d7b,d8b,d8ch0b0,r23,r14,r34,r49,d7ch0b0,r51,r28,r16,r29,d17ch0b0z,r33]
              ·
                rcases d12c with d12ch0b0 | d12ch1b0
                ·
                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                  ·
                    rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                    ·
                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                      linarith only [r21,d12ch0b0,r14,r12,r51,r22,d4ch1b0,d2ch1b1,r46,d12b,r34,r16,r15,negz,r17,d0bz,d18ch0b0z,r5,r23,d19ch0b1,d3a,r47]
                    ·
                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                      linarith only [r51,r12,r28,d18ch1b1,r16,d7ch0b0,negz,r30,r46,d18ch1b0z,r29,r15,d19ch0b1,r36,r44,r48,r8,r34,r47]
                  ·
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    linarith only [r35,r29,r27,negz,r33,r51,r16,d8ch0b0,r47,d19ch1b0z,r13,d19ch1b1,r18,d12ch0b0,r28,r46,r49,d0bz,d12b,r31,r34]
                ·
                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                  ·
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    linarith only [r48,r14,d7ch0b0,r15,r9,d4ch1b0,r34,r28,d19ch0b1,r23,r30,r36,d12a,d12ch1b0,r5,r29,r46,r47,r12,negz,r16,r51]
                  ·
                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    linarith only [r33,r12,d19ch1b0z,r27,r5,r49,r34,r13,d4ch1b0,r47,r23,r15,r35,r51,r28,r46,r29,d8ch0b0,d19ch1b1,r16,negz,r31]
            ·
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
              linarith only [r46,r17,d0bz,r9,r15,r47,d17ch1b0z,r11,d2ch1b0z]
          ·
            rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
            ·
              rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
              ·
                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                ·
                  rcases d4c with d4ch0b0 | d4ch1b0
                  ·
                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    linarith only [d2ch1b0z,d8ch0b0,d0bz,negz,d19ch0b1,r33,r29,r19,d8b,r34,r17,r9,r14,r6,r26,r27,r51,d4ch0b0,r46,r23,r16,d1ch0b1,r47]
                  ·
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                    linarith only [d19ch0b1,d4ch1b0,r12,r33,r47,r51,d1ch0b1,r14,negz,r16,r46,r15,r23,r5,r19,r27,r34,d18ch0b0z]
                ·
                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  linarith only [d1ch0b1,r16,r34,r51,r31,d19ch1b0z,r28,r33,r44,r27,r29,r19,r49,d8ch0b0,d18ch0b1,r46,negz,r35,d19ch1b1]
              ·
                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                linarith only [d1ch1b0z,d10ch1b0,d2ch1b0z,d0bz,r47,d10a,r46]
            ·
              have cg40raw : 0 ≤ 4 * ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy)) + (2) := by linarith only [r12,r13,r15,r16,r46,r47]
              have cg40 : 0 ≤ ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy)) := by clear * - cg40raw; omega
              linarith only [d10a,d10ch1b0,r9,r11,r44,r46,cg40,r15,d18ch1b1,r16]
    ·
      rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
      ·
        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
        ·
          rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
          ·
            rcases d4c with d4ch0b0 | d4ch1b0
            ·
              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
              have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              linarith only [r12,r46,d8b,d8ch0b0,r47,d17ch0b0z,r16,r29,r51,r19,d1ch0b1,d4ch0b0,r15,r33,negz,r6,r34,r23,d19ch0b1,r26,r14,r27]
            ·
              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
              ·
                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                linarith only [r51,r16,r47,d7ch1b0,r34,d18ch0b0z,r46,d19ch0b1,d4ch1b0,d17ch0b0z,r15,r29,r30,r23,r14,r12,negz,r5,r27,r26]
              ·
                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                linarith only [r27,r47,r29,r46,d18ch1b0z,d7ch1b0,d18ch1b1,d17ch0b0z,r30,r34,r8,r12,r44,negz,r15,r51,r26,d19ch0b1,r16]
          ·
            have cg42raw : 0 ≤ 4 * ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * u17) + ((-1:ℤ) * zz)) + (3) := by linarith only [r14,r15,r16,r43,r46,r47,d17ch1b1]
            have cg42 : 0 ≤ ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * u17) + ((-1:ℤ) * zz)) := by clear * - cg42raw; omega
            have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
            linarith only [r15,r26,r34,r33,r8,d1ch0b1,d17ch1b0z,r27,negz,r14,r46,r51,r29,r19,d19ch0b1,r43,d8ch0b0,cg42,d8b,r16]
        ·
          have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
          have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
          linarith only [d7ch1b0,d8b,r51,negz,r29,r28,r35,d1ch0b1,r27,d19ch1b1,r13,r19,r46,d8ch0b0,d7a,r33,r16,r49,r34,d19ch1b0z]
      ·
        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
        ·
          rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
          ·
            rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
            ·
              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
              have cg48raw : 0 ≤ 16 * ((-1:ℤ) + g1 + ((-8:ℤ) * u15)) + (8) := by linarith only [d15a,d18ch0b0z]
              have cg48 : 0 ≤ ((-1:ℤ) + g1 + ((-8:ℤ) * u15)) := by clear * - cg48raw; omega
              have d3bz : (((-1:ℤ) * u2) + (2 * u3)) ≥ 0 := by clear * - d3b; omega
              have cg50raw : 0 ≤ 8 * ((-1:ℤ) + g1 + ((-15:ℤ) * u15) + ((-1:ℤ) * u2) + u3) + (7) := by linarith only [d3bz,d15a,d2ch0b1,cg48]
              have cg50 : 0 ≤ ((-1:ℤ) + g1 + ((-15:ℤ) * u15) + ((-1:ℤ) * u2) + u3) := by clear * - cg50raw; omega
              have cg55raw : 0 ≤ 2 * ((-1:ℤ) * u3) + (1) := by linarith only [d3a,d2ch0b1]
              have cg55 : 0 ≤ ((-1:ℤ) * u3) := by clear * - cg55raw; omega
              have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have cg59raw : 0 ≤ 114 * (45 + P + ((-15:ℤ) * R) + ((-7:ℤ) * block) + ((-1:ℤ) * e2) + fw + (23 * g1) + o + po + ((-22:ℤ) * u15) + (29 * u19) + ((-2:ℤ) * u2) + (3 * u3) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-80:ℤ) * x) + ((-13:ℤ) * zz)) + (50) := by linarith only [r14,r16,d3bz,r21,r22,r26,r27,r29,d7b,r30,r34,d15a,r46,r51,negz,d2ch0b1,d19ch0b1,cg50]
              have cg59 : 0 ≤ (45 + P + ((-15:ℤ) * R) + ((-7:ℤ) * block) + ((-1:ℤ) * e2) + fw + (23 * g1) + o + po + ((-22:ℤ) * u15) + (29 * u19) + ((-2:ℤ) * u2) + (3 * u3) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-80:ℤ) * x) + ((-13:ℤ) * zz)) := by clear * - cg59raw; omega
              have cg63raw : 0 ≤ 42 * (18 + P + ((-7:ℤ) * R) + ((-3:ℤ) * block) + ((-1:ℤ) * e2) + fw + (11 * g1) + o + po + ((-26:ℤ) * u15) + (12 * u19) + ((-2:ℤ) * u2) + (2 * u3) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-34:ℤ) * x) + ((-6:ℤ) * zz)) + (40) := by linarith only [r14,r16,d3bz,r21,r22,r26,r27,r29,d7b,r30,r34,d15a,r46,d2ch0b1,d19ch0b1,cg50,cg59]
              have cg63 : 0 ≤ (18 + P + ((-7:ℤ) * R) + ((-3:ℤ) * block) + ((-1:ℤ) * e2) + fw + (11 * g1) + o + po + ((-26:ℤ) * u15) + (12 * u19) + ((-2:ℤ) * u2) + (2 * u3) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-34:ℤ) * x) + ((-6:ℤ) * zz)) := by clear * - cg63raw; omega
              have cg67raw : 0 ≤ 18 * (9 + P + ((-4:ℤ) * R) + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + fw + (6 * g1) + o + po + ((-13:ℤ) * u15) + (6 * u19) + ((-1:ℤ) * u2) + u3 + ((-1:ℤ) * u7) + ((-2:ℤ) * wp) + ((-17:ℤ) * x) + ((-4:ℤ) * zz)) + (9) := by linarith only [r14,r16,r22,r27,r30,r51,cg63]
              have cg67 : 0 ≤ (9 + P + ((-4:ℤ) * R) + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + fw + (6 * g1) + o + po + ((-13:ℤ) * u15) + (6 * u19) + ((-1:ℤ) * u2) + u3 + ((-1:ℤ) * u7) + ((-2:ℤ) * wp) + ((-17:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg67raw; omega
              have cg70raw : 0 ≤ 6 * ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + fw + g1 + o + po + ((-5:ℤ) * u15) + ((-1:ℤ) * u2) + (2 * u3) + ((-1:ℤ) * u7) + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) + (4) := by linarith only [r14,r16,d3bz,r21,r22,r26,r27,r29,d7b,r30,r46,cg50]
              have cg70 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + fw + g1 + o + po + ((-5:ℤ) * u15) + ((-1:ℤ) * u2) + (2 * u3) + ((-1:ℤ) * u7) + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg70raw; omega
              have cg75raw : 0 ≤ 28 * (5 + P + ((-5:ℤ) * R) + ((-2:ℤ) * e2) + (3 * fw) + ((-1:ℤ) * g) + (6 * g1) + ((-2:ℤ) * m) + o + (2 * po) + (3 * th) + u1 + ((-23:ℤ) * u15) + (4 * u19) + ((-1:ℤ) * u2) + u3 + ((-2:ℤ) * u7) + ((-3:ℤ) * wp) + ((-12:ℤ) * x) + ((-3:ℤ) * zz)) + (24) := by linarith only [r10,r14,r16,r17,r19,d3bz,r22,r26,r27,r29,d7b,r30,r33,r34,d15a,r46,r51,d2ch0b1,d19ch0b1,d1ch1b1,cg67]
              have cg75 : 0 ≤ (5 + P + ((-5:ℤ) * R) + ((-2:ℤ) * e2) + (3 * fw) + ((-1:ℤ) * g) + (6 * g1) + ((-2:ℤ) * m) + o + (2 * po) + (3 * th) + u1 + ((-23:ℤ) * u15) + (4 * u19) + ((-1:ℤ) * u2) + u3 + ((-2:ℤ) * u7) + ((-3:ℤ) * wp) + ((-12:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg75raw; omega
              linarith only [r34,r22,cg55,r21,d8ch0b0,d1ch1b1,r26,d8b,d2ch0b1,r16,r46,d19ch0b1,r51,r29,d7ch1b0,r27,r44,cg70,d18ch0b1,cg67,r41,cg75,r17]
            ·
              rcases d4c with d4ch0b0 | d4ch1b0
              ·
                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                linarith only [r46,negz,d0bz,r51,r27,r33,r47,d2ch1b0z,d4ch0b0,d1ch1b0z,r34,r23,r19,r16,r17,d1ch1b1,d8b,d8ch0b0,r26,d19ch0b1,r14,r29,r6]
              ·
                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                linarith only [r15,d0bz,r16,r51,d19ch0b1,r17,d7ch1b0,r46,r29,negz,r23,r47,d1ch1b0z,r5,r34,r12,d4ch1b0,r14,r27,d18ch0b0z,r30,r26,d2ch1b0z]
          ·
            have cg76raw : 0 ≤ 4 * ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy)) + (2) := by linarith only [r12,r13,r15,r16,r46,r47]
            have cg76 : 0 ≤ ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy)) := by clear * - cg76raw; omega
            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
            linarith only [r51,r16,d18ch1b0z,r30,r46,negz,r26,d19ch0b1,r8,cg76,r34,r15,r44,d7ch1b0,r29,r27,r3,d18ch1b1]
        ·
          have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
          have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
          linarith only [d8b,r19,d19ch1b0z,r35,d1ch1b1,r29,r34,r13,r33,r27,r28,d8ch0b0,negz,r18,r51,d7a,d7ch1b0,d0bz,r26,r49,r46,d19ch1b1,r17,r16]
  ·
    rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
    ·
      rcases d7c with d7ch0b0 | d7ch1b0
      ·
        rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
        ·
          rcases d9c with d9ch0b0 | d9ch1b0
          ·
            rcases d12c with d12ch0b0 | d12ch1b0
            ·
              rcases d5c with d5ch0b0 | d5ch1b0
              ·
                rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                ·
                  rcases r39 with r39h0b0 | r39h1b0
                  ·
                    rcases d4c with d4ch0b0 | d4ch1b0
                    ·
                      rcases d10c with d10ch0b0 | d10ch1b0
                      ·
                        rcases d6c with d6ch0b0 | d6ch1b0
                        ·
                          rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [r26,r34,r6,d2ch0b0,d12b,r14,r17,r27,r35,d23ch0b1,r23,d12ch0b0,r39h0b0,d17ch0b0z,r31,d8ch1b0,r28,r16,negz,d19ch0b1,r52,d22bz,r51,d4ch0b0,r36,r46,d20ch0b0,r15,r12,d0a,d21a]
                                  ·
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    linarith only [negz,r35,d20ch1b0,d12b,d22bz,r14,d23ch0b1,r12,d0a,r36,r6,d4ch0b0,r27,r39h0b0,r52,d12ch0b0,r26,d8ch1b0,d17ch0b0z,r46,r15,r28,d2ch0b0,r31,r17,r5,r16,r34,d21a,r23]
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d12b,d17ch0b0z,d23ch1b0z,d19ch0b1,r34,r23,r46,r17,r12,r6,d0a,r39h0b0,negz,r51,d2ch0b0,d4ch0b0,d12ch0b0,r14,r16,r15]
                              ·
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                linarith only [r6,r34,d8a,r46,negz,r39h0b0,d17ch0b0z,r51,d18ch1b0z,r29,d2ch0b0,r44,d19ch0b1,r23,r12,r27,r15,r17,d4ch0b0,d8ch1b0,r16,d0a,r26,d18ch1b1]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [r39h0b0,negz,d17ch0b0z,r35,d8a,r51,r15,r23,r31,r27,d19ch1b1,r34,r16,r12,r17,r29,r37h0b0,r26,d2ch0b0,d0a,r13,r46,d4ch0b0,d8ch1b0,r6]
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [d19ch1b0z,r16,r35,r31,d5ch0b0,r24,r34,d17ch0b0z,r26,r13,d0a,r15,d8ch1b0,r27,d12b,r37h1b0,r39h0b0,r17,d2ch0b0,r12,d12ch0b0]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                                    linarith only [d20ch0b0,r27,r35,r14,r33,r6,r52,d17ch1b1,r46,d22bz,r28,negz,r16,r36,d21a,r15,r43,r19,d23ch0b1,d1ch0b1,r34,r47,d23ch0b0z,r8,r48]
                                  ·
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [r27,r5,r48,d23ch0b1,r8,negz,d20ch1b0,r34,d17ch1b1,r19,r33,r52,d22bz,r35,r36,r47,r14,r28,d1ch0b1,r16,r15,r46,d21a,r43]
                                ·
                                  have cg81raw : 0 ≤ 4 * (R + ((-1:ℤ) * g1) + h + ((-2:ℤ) * m) + ((-1:ℤ) * o) + u10) + (2) := by linarith only [r11,r14,r15,d10b,d12b,d10ch0b0,d12ch0b0]
                                  have cg81 : 0 ≤ (R + ((-1:ℤ) * g1) + h + ((-2:ℤ) * m) + ((-1:ℤ) * o) + u10) := by clear * - cg81raw; omega
                                  have cg83raw : 0 ≤ 4 * (a + ((-1:ℤ) * e2) + h + ((-4:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * zz)) + (3) := by linarith only [r11,r14,r15,r16,d10b,r46,d10ch0b0,r39h0b0]
                                  have cg83 : 0 ≤ (a + ((-1:ℤ) * e2) + h + ((-4:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * zz)) := by clear * - cg83raw; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r51,r16,d17ch1b1,cg81,r8,d23ch1b0z,r44,d10ch0b0,d18ch0b1,r34,cg83,negz,r43,r46,r39h0b0,r15,d19ch0b1]
                              ·
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r34,r26,r8,r29,d8ch1b0,r51,d18ch1b1,d18ch1b0z,d19ch0b1,r15,r47,d8a,r27,r43,r16,d17ch1b1,r46,negz,r3,r44]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [r43,r46,r26,d17ch1b1,r34,r35,r16,r29,d19ch1b0z,d8ch1b0,r37h0b0,r13,r30,r15,d7ch0b0,r31,r47,r27,r3]
                              ·
                                have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [r46,r49,r39h0b0,d19ch1b1,r11,d5ch0b0,d12ch0b0,r13,r33,r24,r31,d8ch1b0,d17ch1b0z,r15,r37h1b0,r16,r35,r28,d19ch1b0z,r26,d12b,r27,r34]
                        ·
                          rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                          ·
                            rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d12b,d4ch0b0,r15,r28,d19ch0b1,r17,r35,r14,d22bz,d17ch0b0z,d12ch0b0,r39h0b0,d0a,r46,r16,r34,r6,d8ch1b0,r52,d2ch0b0,r27,r26,d20ch0b0,r31,negz,r12,r36,d23ch0b1,r23,r51,d21a]
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [r34,r36,r12,d8ch1b0,d17ch0b0z,r28,d2ch0b0,r15,r17,r35,r16,d0a,d20ch1b0,r5,d23ch0b1,d4ch0b0,r52,r27,r23,r6,r14,d12b,r46,d21a,negz,r39h0b0,r31,d22bz,r26,d12ch0b0]
                                ·
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d12b,r16,r6,r39h0b0,d23ch1b0z,r17,r14,d17ch0b0z,d0a,d19ch0b1,d12ch0b0,r15,r34,r12,r23,d2ch0b0,negz,r51,d4ch0b0,r46]
                              ·
                                rcases r37 with r37h0b0 | r37h1b0
                                ·
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  linarith only [r37h0b0,d18ch0b0z]
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [r39h0b0,r31,r27,d0a,d12ch0b0,r44,d8ch1b0,d12b,r34,d19ch1b0z,r26,d18ch0b1,r15,d5ch0b0,r12,d17ch0b0z,r16,r17,r35,d2ch0b0,r37h1b0,r24]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [r51,d4ch0b0,negz,r17,r46,r26,r15,d8ch1b0,r39h0b0,d2ch0b0,r29,d8a,d18ch1b1,r6,d19ch0b1,d0a,r34,r27,d18ch1b0z,r23,r44,r12,r16,d17ch0b0z]
                              ·
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                linarith only [r17,d19ch1b1,r51,r35,r39h0b0,r46,d17ch0b0z,r26,r29,r12,negz,d8ch1b0,d2ch0b0,r13,r34,d8a,d0a,d18ch1b0z,r16,d4ch0b0,r31,r27,r15,r6,r23]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d23ch0b1,r36,d21a,r28,r19,r47,d22bz,r15,d17ch1b1,r35,d1ch0b1,r6,d20ch0b0,r27,d23ch0b0z,r16,r48,r52,r43,r14,r34,r8,r33,negz,r46]
                                  ·
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [r14,r27,d21a,r36,d17ch1b1,r47,negz,r34,d22bz,r28,d20ch1b0,r8,r5,d23ch0b1,r43,r19,r52,r35,r33,d1ch0b1,r46,r48,r16,r15]
                                ·
                                  have cg87raw : 0 ≤ 4 * (R + ((-1:ℤ) * g1) + h + ((-2:ℤ) * m) + ((-1:ℤ) * o) + u10) + (2) := by linarith only [r11,r14,r15,d10b,d12b,d10ch0b0,d12ch0b0]
                                  have cg87 : 0 ≤ (R + ((-1:ℤ) * g1) + h + ((-2:ℤ) * m) + ((-1:ℤ) * o) + u10) := by clear * - cg87raw; omega
                                  have cg89raw : 0 ≤ 4 * (a + ((-1:ℤ) * e2) + h + ((-4:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * zz)) + (3) := by linarith only [r11,r14,r15,r16,d10b,r46,d10ch0b0,r39h0b0]
                                  have cg89 : 0 ≤ (a + ((-1:ℤ) * e2) + h + ((-4:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * zz)) := by clear * - cg89raw; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  linarith only [r15,r34,negz,d18ch0b1,r46,r44,r16,r8,r51,r43,r39h0b0,d23ch1b0z,d10ch0b0,cg89,cg87,d19ch0b1,d17ch1b1]
                              ·
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                linarith only [r26,negz,r8,d8ch1b0,r27,d18ch1b0z,r29,r16,r44,r47,d17ch1b1,r51,d18ch1b1,d8a,r43,r34,r3,r15,d19ch0b1,r46]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [d17ch1b1,r47,r15,r16,r26,d19ch1b0z,r35,r30,d8ch1b0,r29,r43,r34,r31,r27,r37h0b0,d7ch0b0,r13,r3,r46]
                              ·
                                have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [r26,d17ch1b0z,r15,r39h0b0,r49,r28,r46,r35,d19ch1b0z,r31,d19ch1b1,r24,d5ch0b0,r16,r11,d12b,d12ch0b0,r37h1b0,r13,r33,d8ch1b0,r34,r27]
                      ·
                        rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                        ·
                          have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                          linarith only [d10ch1b0,r17,d0a,d10a,r15,r9,r12,d2ch0b0,d17ch0b0z]
                        ·
                          have cg90raw : 0 ≤ 2 * ((-2:ℤ) + a + h + ((-1:ℤ) * o)) + (1) := by linarith only [r11,r15,r46,r47]
                          have cg90 : 0 ≤ ((-2:ℤ) + a + h + ((-1:ℤ) * o)) := by clear * - cg90raw; omega
                          linarith only [r46,d17ch1b1,d10a,r43,cg90,d10ch1b0,r15,r9]
                    ·
                      rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                      ·
                        rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                        ·
                          have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                          linarith only [r8,negz,d2ch0b0,r15,r14,d0a,r27,r23,r51,r16,d8ch1b0,r17,d4ch1b0,r5,r46,d8a,r39h0b0,r26,r29,r12,r34,d17ch0b0z,d19ch0b1]
                        ·
                          have cg91raw : 0 ≤ 4 * ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * u17) + ((-1:ℤ) * zz)) + (3) := by linarith only [r14,r15,r16,r43,r46,r47,d17ch1b1]
                          have cg91 : 0 ≤ ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * u17) + ((-1:ℤ) * zz)) := by clear * - cg91raw; omega
                          have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          linarith only [r27,r16,d17ch1b1,d19ch0b1,r43,r47,r5,r15,negz,d8ch1b0,r29,r46,d4ch1b0,r26,cg91,r34,d8a,r51,r3,r8,r23]
                      ·
                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                        linarith only [d12b,d12ch0b0,r15,r16,r47,r34,r23,r31,d19ch1b1,r13,r5,r39h0b0,r12,negz,r46,r51,d4ch1b0,d19ch1b0z,r26,r27,d8ch1b0,r35,r3]
                  ·
                    rcases d6c with d6ch0b0 | d6ch1b0
                    ·
                      rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          rcases d4c with d4ch0b0 | d4ch1b0
                          ·
                            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                linarith only [r46,d17ch0b0z,r34,d8ch1b0,r31,r26,r17,d12b,r52,d21a,r6,r36,r23,r15,r14,d12ch0b0,negz,d0a,d20ch0b0,r4,d23ch0b1,d2ch0b0,d4ch0b0,d22bz,r28,d13ch0b1,r39h1b0,r35,r16,r12,r27]
                              ·
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [d8ch1b0,r46,d23ch0b1,r27,r15,d12b,r14,d4ch0b0,d20ch1b0,r17,r12,d21a,d17ch0b0z,r34,d0a,r6,d22bz,d2ch0b0,r31,r36,r5,r52,r26,r28,r39h1b0,r35,r16,negz,r23,d13ch0b1,d12ch0b0]
                            ·
                              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                              have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              linarith only [r12,d19ch0b1,d23ch1b0z,r34,d13ch0b1,r6,d0a,d2ch0b0,r39h1b0,d4ch0b0,r23,r51,d12ch0b0,r15,r16,negz,r17,r14,d12b,r46,d17ch0b0z]
                          ·
                            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                            have cg93raw : 0 ≤ 616 * (6 + ((-2:ℤ) * R) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + g1 + h + po + ((-1:ℤ) * sr) + ((-1:ℤ) * u0) + ((-1:ℤ) * u13) + u19 + ((-1:ℤ) * wp) + ((-2:ℤ) * x) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (138) := by linarith only [r5,r8,r12,r15,r16,r17,d0a,r23,r26,r27,r29,d8a,r34,r46,r51,negz,r39h1b0,d19ch0b1,d2ch0b0,d13ch0b1,d8ch1b0,d17ch0b0z,d4ch1b0]
                            have cg93 : 0 ≤ (6 + ((-2:ℤ) * R) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + g1 + h + po + ((-1:ℤ) * sr) + ((-1:ℤ) * u0) + ((-1:ℤ) * u13) + u19 + ((-1:ℤ) * wp) + ((-2:ℤ) * x) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg93raw; omega
                            have cg100raw : 0 ≤ 16 * (3 + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + h + ((-1:ℤ) * o) + ((-1:ℤ) * u13) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (14) := by linarith only [r12,r14,r15,r16,r17,d0a,r46,r39h1b0,d2ch0b0,d13ch0b1]
                            have cg100 : 0 ≤ (3 + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + h + ((-1:ℤ) * o) + ((-1:ℤ) * u13) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg100raw; omega
                            linarith only [d19ch0b1,negz,r27,r5,r16,d13ch0b1,r46,d8ch1b0,r15,cg100,r29,d4ch1b0,r51,r23,r12,d8a,r8,r34,r26,r17,d17ch0b0z,cg93,d2ch0b0]
                        ·
                          rcases r37 with r37h0b0 | r37h1b0
                          ·
                            have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                            linarith only [r31,r12,d17ch0b0z,d8ch1b0,r16,r39h1b0,r26,r29,d2ch0b0,r35,r27,r46,d13ch0b1,r13,r15,d8a,d0a,d19ch1b0z,r37h0b0,r17,r34]
                          ·
                            have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                            linarith only [r39h1b0,r16,d12b,r26,d0a,r15,d12ch0b0,r35,r46,r37h1b0,d5ch0b0,d17ch0b0z,r34,d2ch0b0,r31,r24,r13,r17,d8ch1b0,d13ch0b1,r27,r12,d19ch1b0z]
                      ·
                        rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            rcases d4c with d4ch0b0 | d4ch1b0
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                                  linarith only [d20ch0b0,d17ch1b1,d21a,r15,r43,r19,d23ch0b1,r35,r52,r34,r47,r33,r6,r48,r46,r27,r16,d1ch0b1,d22bz,negz,r36,r14,r8,d23ch0b0z,r28]
                                ·
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [r5,d23ch0b1,r33,r48,r27,r36,r34,r47,r28,r14,r46,negz,d17ch1b1,r8,r15,d21a,d22bz,r16,d1ch0b1,r43,r19,r52,d20ch1b0,r35]
                              ·
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have cg101raw : 0 ≤ 12 * ((-1:ℤ) + R + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g1) + m + x + ((-1:ℤ) * zz)) + (11) := by linarith only [r9,r11,r14,r15,r16,d12b,r46,d12ch0b0,d18ch0b0z,d23ch1b0z]
                                have cg101 : 0 ≤ ((-1:ℤ) + R + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g1) + m + x + ((-1:ℤ) * zz)) := by clear * - cg101raw; omega
                                have cg110raw : 0 ≤ 240 * ((-2:ℤ) + a + h + ((-1:ℤ) * o)) + (120) := by linarith only [r11,r15,r46,r47]
                                have cg110 : 0 ≤ ((-2:ℤ) + a + h + ((-1:ℤ) * o)) := by clear * - cg110raw; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [d17ch1b1,negz,r15,r51,r16,d18ch0b1,d19ch0b1,r44,r39h1b0,r34,cg101,r43,d13ch0b1,r46,r8,d23ch1b0z,cg110]
                            ·
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                              linarith only [r43,d18ch0b0z,d19ch0b1,d12b,d17ch1b1,d4ch1b0,negz,r34,r51,d17ch1b0z,r17,r46,d12ch0b0,r16,r47,r14,r10,r23,r5,r15]
                          ·
                            rcases r37 with r37h0b0 | r37h1b0
                            ·
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              linarith only [r37h0b0,d18ch0b0z]
                            ·
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              linarith only [d8ch1b0,r24,r31,r46,r44,d19ch1b0z,d12b,r27,r26,d5ch0b0,d13ch0b0,d18ch0b1,r35,r34,r16,r37h1b0]
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r15,r51,r44,r8,d8a,r34,r43,d18ch1b0z,r29,d8ch1b0,r26,negz,d19ch0b1,d17ch1b1,r46,r47,d18ch1b1,r27,r16,r3]
                          ·
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                            linarith only [d17ch1b1,d7ch0b0,r46,d18ch1b0z,r13,r30,d8ch1b0,r47,r15,r26,r27,r35,r31,d19ch1b0z,r43,r29,r16,r34,r3]
                    ·
                      rcases d4c with d4ch0b0 | d4ch1b0
                      ·
                        rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r34,d13ch0b1,r16,r4,d22bz,d20ch0b0,r26,d23ch0b1,d0a,r31,r46,r27,r14,d6ch1b0,r6,d12ch0b0,d17ch0b0z,r15,d8ch1b0,negz,d6a,r36,d2ch0b0,r12,r39h1b0,r52,r28,d12b,r17,r35,d21a]
                              ·
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                linarith only [r17,d0a,d19ch0b1,r16,r51,r6,r15,r12,r39h1b0,negz,d2ch0b0,d17ch0b0z,d13ch0b1,d12b,r46,d6a,d6ch1b0,r14,d12ch0b0,d23ch1b0z,r34]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                linarith only [r31,r5,d0a,r17,d6ch1b0,r12,r34,d17ch0b0z,negz,d22bz,r36,r16,r52,d20ch1b0,d8ch1b0,d12b,r6,r35,r28,r27,d23ch0b1,d12ch0b0,d21a,r15,d13ch0b1,r46,r39h1b0,d6a,r14,r26,d2ch0b0]
                              ·
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [d0a,r12,r39h1b0,r14,d12b,d13ch0b1,d23ch1b0z,negz,r51,d17ch0b0z,r6,r46,r17,d2ch0b0,d12ch0b0,r34,d6a,r15,d19ch0b1,d6ch1b0,r16]
                          ·
                            rcases r37 with r37h0b0 | r37h1b0
                            ·
                              have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              linarith only [r51,r35,r26,r13,r46,d8ch1b0,r15,r29,r39h1b0,d2ch0b0,d13ch0b1,r17,d8a,r27,d19ch1b1,r16,r34,d6ch1b0,d6a,r31,r37h0b0,negz,d17ch0b0z,r12,r6,d0a]
                            ·
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              linarith only [r16,d5ch0b0,d8ch1b0,r46,d0a,r26,d12b,r27,r17,r34,r24,r15,r13,d19ch1b0z,r37h1b0,d13ch0b1,r12,r35,r31,r39h1b0,d17ch0b0z,d2ch0b0,d12ch0b0]
                        ·
                          rcases r37 with r37h0b0 | r37h1b0
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have cg111raw : 0 ≤ 4 * ((-2:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * u17) + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r15,r16,r43,r46,r47,d17ch1b1]
                              have cg111 : 0 ≤ ((-2:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * u17) + ((-1:ℤ) * zz)) := by clear * - cg111raw; omega
                              have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r26,cg111,r34,r37h0b0,r27,d19ch0b1,r8,d8ch1b0,negz,r46,r15,r16,r29,r14,r3,r51,d8a,r43]
                            ·
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              linarith only [r29,r43,d7ch0b0,r30,r35,r47,r37h0b0,r13,d19ch1b0z,r26,r16,r15,r34,d8ch1b0,r31,r27,r46,d17ch1b1,r3]
                          ·
                            rcases d10c with d10ch0b0 | d10ch1b0
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [d23ch0b1,r28,r15,r14,r16,d21a,d23ch0b0z,r36,r27,d20ch0b0,r47,r35,r8,r48,negz,d17ch1b1,d1ch0b1,r6,r52,r33,r19,r46,d22bz,r34,r43]
                                    ·
                                      have cg113raw : 0 ≤ 2 * (h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + u10) + (1) := by linarith only [r11,r15,d10b,d10ch0b0]
                                      have cg113 : 0 ≤ (h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + u10) := by clear * - cg113raw; omega
                                      have cg114raw : 0 ≤ 8 * (3 + a + ((-1:ℤ) * e2) + h + ((-4:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * u13) + ((-1:ℤ) * zz)) + (6) := by linarith only [r11,r14,r15,r16,r46,r39h1b0,d13ch0b1,d10ch0b0,cg113]
                                      have cg114 : 0 ≤ (3 + a + ((-1:ℤ) * e2) + h + ((-4:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * u13) + ((-1:ℤ) * zz)) := by clear * - cg114raw; omega
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [d19ch0b1,d17ch1b1,r8,negz,d23ch1b0z,r43,r15,d18ch0b1,r44,cg114,r16,r51,d12b,d13ch0b1,r34,d10ch0b0,r46,r39h1b0,d12ch0b0]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [d17ch1b1,d1ch0b1,negz,r43,r34,r48,r14,r46,r5,r36,d23ch0b1,r33,d21a,r52,r8,r35,d20ch1b0,r16,r19,r27,r15,r47,d22bz,r28]
                                    ·
                                      have cg118raw : 0 ≤ 2 * (h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + u10) + (1) := by linarith only [r11,r15,d10b,d10ch0b0]
                                      have cg118 : 0 ≤ (h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + u10) := by clear * - cg118raw; omega
                                      have cg119raw : 0 ≤ 8 * (3 + a + ((-1:ℤ) * e2) + h + ((-4:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * u13) + ((-1:ℤ) * zz)) + (6) := by linarith only [r11,r14,r15,r16,r46,r39h1b0,d13ch0b1,d10ch0b0,cg118]
                                      have cg119 : 0 ≤ (3 + a + ((-1:ℤ) * e2) + h + ((-4:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * u13) + ((-1:ℤ) * zz)) := by clear * - cg119raw; omega
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [r51,negz,r43,d23ch1b0z,r39h1b0,d19ch0b1,r46,d12b,r8,d17ch1b1,d18ch0b1,d13ch0b1,cg119,r15,r44,r16,d12ch0b0,r34,d10ch0b0]
                                ·
                                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r26,d18ch1b0z,r15,r16,r51,d18ch1b1,r47,r44,d8ch1b0,negz,r27,d8a,r43,d17ch1b1,r46,r34,d19ch0b1,r29,r8,r3]
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [r34,d13ch0b0,r26,r13,d19ch1b0z,r46,r35,r31,r16,d8ch1b0,r27,r24,r37h1b0,d5ch0b0,d12b]
                            ·
                              have cg123raw : 0 ≤ 2 * ((-2:ℤ) + a + h + ((-1:ℤ) * o)) + (1) := by linarith only [r11,r15,r46,r47]
                              have cg123 : 0 ≤ ((-2:ℤ) + a + h + ((-1:ℤ) * o)) := by clear * - cg123raw; omega
                              linarith only [cg123,d10ch1b0,r43,r15,r46,d17ch1b1,r9,d10a]
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                          ·
                            have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r5,d0a,r27,r29,d8a,d17ch0b0z,d2ch0b0,r39h1b0,d6ch1b0,r15,negz,d6a,r34,r16,r26,d19ch0b1,r14,r6,d4ch1b0,d8ch1b0,r17,r46,d4a,d13ch0b1,r51,r12]
                          ·
                            have cg124raw : 0 ≤ 4 * ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * u17) + ((-1:ℤ) * zz)) + (3) := by linarith only [r14,r15,r16,r43,r46,r47,d17ch1b1]
                            have cg124 : 0 ≤ ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * u17) + ((-1:ℤ) * zz)) := by clear * - cg124raw; omega
                            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r29,negz,cg124,r5,r15,d8a,r8,r47,r23,r16,d8ch1b0,d19ch0b1,d4ch1b0,r46,r34,r51,r43,d17ch1b1,r26,r27,r3]
                        ·
                          have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                          linarith only [r47,d4ch1b0,r23,r27,r13,d19ch1b1,negz,r35,r46,r12,d8ch1b0,r16,r5,r31,r15,d12b,d19ch1b0z,r51,d13ch0b0,r26,r3,r34]
                ·
                  rcases r39 with r39h0b0 | r39h1b0
                  ·
                    have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                    linarith only [d12ch0b0,r39h0b0,d13ch1b0z,r47]
                  ·
                    have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                    linarith only [r47,d12ch0b0,r39h1b0,r46,d13ch1b0z,d13ch1b1]
              ·
                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                ·
                  rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                  ·
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                    linarith only [r46,negz,r33,d19ch0b1,r16,r19,d18ch0b0z,r15,d5ch1b0,d1ch0b1,r12,r47,r14,d5a,r27,r5,r51,r34]
                  ·
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                    linarith only [negz,r16,r8,r34,r51,r46,r30,r29,r47,r44,r12,r15,d7ch0b0,r48,d19ch0b1,d18ch1b1,r36,r28,d18ch1b0z]
                ·
                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  linarith only [d5a,r28,r27,d19ch1b1,r46,d8ch1b0,r34,r49,r12,d5ch1b0,d19ch1b0z,r15,r31,r33,r4,r35,r51,r16,r5,negz,r26,r47,r3]
            ·
              rcases d5c with d5ch0b0 | d5ch1b0
              ·
                rcases r37 with r37h0b0 | r37h1b0
                ·
                  have cg126raw : 0 ≤ 18 * ((-2:ℤ) + ((-2:ℤ) * R) + a + fw + g + (2 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + po + sc + ((-1:ℤ) * sr) + ((-1:ℤ) * yy)) + (10) := by linarith only [r3,r8,r9,r12,r15,r26,r27,r28,r29,d7b,d8a,r36,d12a,r46,r48,d12ch1b0,r37h0b0,d7ch0b0,d8ch1b0]
                  have cg126 : 0 ≤ ((-2:ℤ) + ((-2:ℤ) * R) + a + fw + g + (2 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + po + sc + ((-1:ℤ) * sr) + ((-1:ℤ) * yy)) := by clear * - cg126raw; omega
                  linarith only [cg126,r9,r13,d8ch1b0,d8a,d12ch1b0,r37h0b0,r36,r29,r12,r27,r15,r26,r28,r46,d12a,r8,r3]
                ·
                  rcases d4c with d4ch0b0 | d4ch1b0
                  ·
                    rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                    ·
                      rcases d11c with d11ch0b0 | d11ch1b0
                      ·
                        rcases d10c with d10ch0b0 | d10ch1b0
                        ·
                          rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d6c with d6ch0b0 | d6ch1b0
                              ·
                                rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [r26,r17,r15,r36,r35,negz,r27,r34,d21a,d8ch1b0,r14,d20ch0b0,d13ch0b0,d11ch0b0,d11b,d10a,d12b,r16,d22bz,r28,r46,r6,d19ch0b1,d0a,r52,d2ch0b0,d23ch0b1,r51,d4ch0b0,r31,r23,r12,d17ch0b0z]
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [r6,r46,d23ch0b1,r17,r12,r5,d11ch0b0,d8ch1b0,r16,r52,d21a,r15,d4ch0b0,d0a,r36,r27,d12b,r14,r35,d13ch0b0,d22bz,d10a,r23,negz,d20ch1b0,d2ch0b0,r31,r34,d11b,r26,r28,d17ch0b0z]
                                  ·
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [r23,negz,r12,d11b,r6,d2ch0b0,r46,r16,d13ch0b0,d4ch0b0,d17ch0b0z,d19ch0b1,d11ch0b0,d0a,r14,d23ch1b0z,r34,r17,r15,d10a,r51,d12b]
                                ·
                                  rcases d14c with d14ch0b0 | d14ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      rcases d20c with d20ch0b0 | d20ch1b0
                                      ·
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                        linarith only [d17ch1b0z,d20ch0b0,d12a,d17ch1b1,r16,r34,d21a,d12ch1b0,r52,r26,r48,r46,r15,r9,r36,r14,negz,r43,d7ch0b0,r7,d22bz,r35,r22,r6,d18ch0b0z,d7b,r28,d23ch0b1,r27]
                                      ·
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        linarith only [r52,r5,r22,r46,r48,r43,d7b,r28,r34,d23ch0b1,d21a,r9,r27,d7ch0b0,r7,r15,d22bz,r14,d17ch1b1,r16,negz,r26,r35,d12ch1b0,r36,d12a,d20ch1b0,d17ch1b0z]
                                    ·
                                      have cg130raw : 0 ≤ 4 * ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * u17) + ((-1:ℤ) * zz)) + (3) := by linarith only [r14,r15,r16,r43,r46,r47,d17ch1b1]
                                      have cg130 : 0 ≤ ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * u17) + ((-1:ℤ) * zz)) := by clear * - cg130raw; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [cg130,r16,r51,r38,d11ch0b0,d23ch1b0z,negz,d18ch0b1,r34,r43,r8,r15,d19ch0b1,r46,r44]
                                  ·
                                    linarith only [r17,r43,d10ch0b0,d14a,d0a,d11b,r47,d11ch0b0,d14ch1b0,r15,r46,d17ch1b1,r3]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    linarith only [r46,r47,r14,r35,negz,d21a,d22bz,r26,r48,r28,r27,r6,d23ch0b1,r23,r36,r7,r16,d7b,d7ch0b0,d4ch0b0,r52,d20ch0b0,r34,r22,d18ch0b0z,r15,r12]
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r28,r15,r12,r14,r23,d20ch1b0,d22bz,r16,r26,d4ch0b0,r27,d12a,r46,r34,r6,r52,r9,d7b,negz,d12ch1b0,d7ch0b0,d21a,r35,r3,d23ch0b1,r5,r48,r36]
                                ·
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have cg135raw : 0 ≤ 48 * ((-1:ℤ) + (2 * R) + ((-2:ℤ) * g1) + u11 + ((-2:ℤ) * u15) + x) + (38) := by linarith only [r14,d11a,r38,d15a,r46,d18ch0b0z,d23ch1b0z]
                                  have cg135 : 0 ≤ ((-1:ℤ) + (2 * R) + ((-2:ℤ) * g1) + u11 + ((-2:ℤ) * u15) + x) := by clear * - cg135raw; omega
                                  have cg138raw : 0 ≤ 48 * ((-1:ℤ) + g1 + ((-8:ℤ) * u15)) + (24) := by linarith only [d15a,d18ch0b0z]
                                  have cg138 : 0 ≤ ((-1:ℤ) + g1 + ((-8:ℤ) * u15)) := by clear * - cg138raw; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d11ch0b0,r41,r46,r44,cg135,d18ch0b1,negz,cg138,d23ch1b0z,d19ch0b1,r51]
                            ·
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              linarith only [r46,r35,r38,d5ch0b0,d8ch1b0,r44,r16,r26,r34,r37h1b0,r27,d19ch1b0z,d18ch0b1,r24,r31,d11ch0b0]
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [d13ch1b0z,d11ch0b0,d12ch1b0,r38]
                        ·
                          have cg139raw : 0 ≤ 2 * (m + ((-1:ℤ) * u0)) + (1) := by linarith only [r9,d0a]
                          have cg139 : 0 ≤ (m + ((-1:ℤ) * u0)) := by clear * - cg139raw; omega
                          have cg145raw : 0 ≤ 16 * ((-15:ℤ) + ((-3:ℤ) * R) + a + fw + g + (3 * g1) + h + ((-2:ℤ) * kr) + ((-4:ℤ) * m) + (4 * sc) + u10 + ((-1:ℤ) * u18) + ((-1:ℤ) * wp) + zd + zz) + (12) := by linarith only [r6,r9,r11,r15,r24,r26,r27,r28,d7b,r36,d10a,d12a,r44,r46,r48,d12ch1b0,d7ch0b0,d5ch0b0,d10ch1b0,d18ch0b1]
                          have cg145 : 0 ≤ ((-15:ℤ) + ((-3:ℤ) * R) + a + fw + g + (3 * g1) + h + ((-2:ℤ) * kr) + ((-4:ℤ) * m) + (4 * sc) + u10 + ((-1:ℤ) * u18) + ((-1:ℤ) * wp) + zd + zz) := by clear * - cg145raw; omega
                          linarith only [r24,r44,cg145,d12ch1b0,d10a,r12,r9,r36,r37h1b0,r15,d5ch0b0,d7ch0b0,cg139,r46,d10ch1b0,d7b,d2ch0b0,r17,r28,r26,d18ch0b1,d12a,r27]
                      ·
                        rcases d14c with d14ch0b0 | d14ch1b0
                        ·
                          rcases d10c with d10ch0b0 | d10ch1b0
                          ·
                            rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                            ·
                              rcases r39 with r39h0b0 | r39h1b0
                              ·
                                linarith only [d11ch1b0,d11a,d10ch0b0,r39h0b0,r46]
                              ·
                                have cg147raw : 0 ≤ 4 * ((-1:ℤ) + ((-1:ℤ) * m) + u11) + (2) := by linarith only [d11a,d11b,r46,d10ch0b0]
                                have cg147 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * m) + u11) := by clear * - cg147raw; omega
                                linarith only [d10ch0b0,cg147,d13ch0b1,d11ch1b0,r46,r39h1b0]
                            ·
                              rcases r39 with r39h0b0 | r39h1b0
                              ·
                                linarith only [d10ch0b0,r46,d11a,r39h0b0,d11ch1b0]
                              ·
                                rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                                ·
                                  rcases d6c with d6ch0b0 | d6ch1b0
                                  ·
                                    rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                    ·
                                      rcases d20c with d20ch0b0 | d20ch1b0
                                      ·
                                        rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                        ·
                                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                          have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                          have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                          linarith only [d7ch0b0,d0a,r27,r15,r52,d21a,d23ch0b1,r17,d13ch1b1,r16,d22bz,d2ch0b0,d12ch1b0,r35,d20ch0b0,r12,r14,d7b,r22,r48,negz,r6,r28,r46,r36,r8,r26,r7,r39h1b0,d18ch0b0z,r34]
                                        ·
                                          have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                          have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                          have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                          linarith only [r12,d17ch0b0z,r16,d4ch0b0,r34,r51,r14,r33,r47,r15,r46,negz,r19,d1ch0b1,d19ch0b1,r27,d23ch1b0z,r23,r6]
                                      ·
                                        rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                        ·
                                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                          have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                          linarith only [r39h1b0,d2ch0b0,r16,d13ch1b0z,d22bz,d7b,r22,d21a,r48,r27,d20ch1b0,r34,d13ch1b1,r14,d12ch1b0,r46,r36,r7,r28,d7ch0b0,r12,r17,r35,d0a,r5,d23ch0b1,r26,r52,r15,negz]
                                        ·
                                          have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                          have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                          have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                          linarith only [r6,r33,r19,r14,d1ch0b1,r51,d17ch0b0z,r27,r47,negz,d23ch1b0z,r16,r34,d19ch0b1,r23,d4ch0b0,r46,r15,r12]
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        rcases d20c with d20ch0b0 | d20ch1b0
                                        ·
                                          have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                          have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                          linarith only [d18ch0b1,d19ch1b0z,r26,d20ch0b0,r24,r44,r31,d5ch0b0,r51,d21a,d8ch1b0,r34,r46,r52,r16,r48,d22bz,r6,r35,r36,d23ch0b1,negz,r27,d19ch1b1,r28]
                                        ·
                                          have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                          have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                          linarith only [d4ch0b0,r19,r35,r5,d23ch0b1,r15,r36,d20ch1b0,r33,d21a,r23,r48,r6,d17ch0b0z,r12,r14,d22bz,d1ch0b1,r28,r47,r46,r52,r16,r34,r27,negz]
                                      ·
                                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [r36,r16,d19ch1b0z,r37h1b0,d8ch1b0,d19ch1b1,d5ch0b0,r28,d18ch0b1,d23ch1b0z,r46,negz,r44,r31,r48,r24,r26,r35,r51,r34,r27]
                                  ·
                                    rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                    ·
                                      rcases d20c with d20ch0b0 | d20ch1b0
                                      ·
                                        rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                        ·
                                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                          have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                          have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                          linarith only [r36,r12,d20ch0b0,r46,d22bz,d0a,d2ch0b0,d13ch1b1,r16,r7,d12ch1b0,r6,r48,r35,r28,d21a,r39h1b0,r52,r8,r17,negz,d7b,r34,r14,r26,r22,d18ch0b0z,r27,d7ch0b0,d23ch0b1,r15]
                                        ·
                                          have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                          have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                          have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                          linarith only [d23ch1b0z,r14,r16,r15,d4ch0b0,r34,d1ch0b1,d19ch0b1,r46,r27,r6,negz,r19,d17ch0b0z,r33,r47,r12,r51,r23]
                                      ·
                                        rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                        ·
                                          have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                          linarith only [d7b,r35,r52,negz,r36,r15,d13ch1b0z,r39h1b0,r12,r27,r5,d22bz,r17,d20ch1b0,d21a,r26,r14,r48,r16,d0a,r7,r34,d13ch1b1,r28,d12ch1b0,d23ch0b1,r22,d7ch0b0,r46,d2ch0b0]
                                        ·
                                          have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                          have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                          have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                          linarith only [d4ch0b0,d19ch0b1,r15,r6,r51,r12,r33,r23,r27,d17ch0b0z,d23ch1b0z,r47,r16,r34,r46,negz,r14,r19,d1ch0b1]
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        rcases d20c with d20ch0b0 | d20ch1b0
                                        ·
                                          have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                          have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                          linarith only [d21a,r35,r6,r51,d18ch0b1,d23ch0b1,r52,negz,r46,d5ch0b0,r48,r34,r31,d8ch1b0,r27,r16,d20ch0b0,d19ch1b0z,r44,r24,r28,d22bz,r36,d19ch1b1,r26]
                                        ·
                                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                          have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                          have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                          linarith only [r47,d22bz,negz,d23ch0b1,r52,d21a,r28,r46,r35,d17ch0b0z,r15,d1ch0b1,r27,r14,r33,r23,r6,r48,d4ch0b0,r12,d20ch1b0,r19,r34,r36,r16,r5]
                                      ·
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                        linarith only [r48,r31,r37h1b0,d23ch1b0z,r27,r44,d19ch1b1,r46,r28,r36,negz,d18ch0b1,r16,r35,d5ch0b0,d19ch1b0z,d8ch1b0,r26,r34,r24,r51]
                                ·
                                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                        linarith only [r22,d17ch1b0z,d7ch0b0,r52,r28,d7b,r35,r48,r6,d21a,d22bz,r26,r34,d12ch1b0,r27,d20ch0b0,d13ch1b0z,r46,negz,r16,d23ch0b1,r36,r7,r14,d18ch0b0z]
                                      ·
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        linarith only [r8,r27,d17ch1b0z,r48,r14,negz,r51,d13ch1b0z,r46,d7b,d23ch1b0z,r34,d7ch0b0,r26,d12ch1b0,r16,r36,r28,d19ch0b1]
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        linarith only [d12ch1b0,r5,d20ch1b0,r28,r27,d17ch1b0z,d7b,d23ch0b1,negz,r35,r48,r52,r34,r36,r16,d13ch1b0z,r14,d22bz,d21a,r22,r7,r46,d7ch0b0,r26]
                                      ·
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        linarith only [d17ch1b0z,r28,r46,r16,d23ch1b0z,r35,negz,r36,d13ch1b0z,r5,d19ch0b1,d20a,r51,d20ch1b0,r48,r26,r44,r27,d18ch0b1,d12ch1b0,r34,d7ch0b0,r37h1b0,d7b]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      rcases d20c with d20ch0b0 | d20ch1b0
                                      ·
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                        linarith only [d5ch0b0,r6,d22bz,r51,r16,d20ch0b0,negz,r35,r36,d21a,r34,r52,r48,d8ch1b0,d23ch0b1,r27,r24,d18ch0b1,d19ch1b1,r28,r46,r44,r31,r26,d19ch1b0z]
                                      ·
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        linarith only [r44,r34,d18ch0b1,r26,r5,d23ch0b1,d17ch1b0z,negz,d19ch1b0z,r27,r28,r46,d8ch1b0,r35,r24,r36,r37h1b0,d22bz,r31,r48,r52,d5ch0b0,d21a,d20ch1b0,r16]
                                    ·
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [r28,d5ch0b0,r51,r46,negz,r31,r35,r27,r16,r24,r36,r48,r37h1b0,r26,r34,d19ch1b0z,r44,d19ch1b1,d23ch1b0z,d8ch1b0,d18ch0b1]
                          ·
                            linarith only [d10a,d10ch1b0,r47,d11ch1b0,d11a,r46]
                        ·
                          have cg149raw : 0 ≤ 2 * (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) + (1) := by linarith only [r2,r14,r16]
                          have cg149 : 0 ≤ (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) := by clear * - cg149raw; omega
                          have cg150raw : 0 ≤ 3 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + m + ((-1:ℤ) * zz)) + (2) := by linarith only [r3,r14,r16,r17,d0a,d14a,d14ch1b0,cg149]
                          have cg150 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + m + ((-1:ℤ) * zz)) := by clear * - cg150raw; omega
                          linarith only [cg150,d18ch0b1,r17,r44,d1ch0b0,r16]
                    ·
                      have cg152raw : 0 ≤ 56 * ((-2:ℤ) + ((-2:ℤ) * R) + a + fw + g + g1 + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + po + sc + ((-1:ℤ) * sr) + ((-1:ℤ) * yy) + zz) + (31) := by linarith only [r3,r8,r9,r12,r13,r15,r26,r27,r28,r29,d7b,d8a,r36,d12a,r46,r48,d12ch1b0,d7ch0b0,d8ch1b0]
                      have cg152 : 0 ≤ ((-2:ℤ) + ((-2:ℤ) * R) + a + fw + g + g1 + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + po + sc + ((-1:ℤ) * sr) + ((-1:ℤ) * yy) + zz) := by clear * - cg152raw; omega
                      have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                      linarith only [d12a,r26,d8a,r48,r28,r12,r27,r9,d18ch1b0z,r8,r46,d7ch0b0,d12ch1b0,cg152,r3,d8ch1b0,r15,r29,d7b,r36]
                  ·
                    have cg157raw : 0 ≤ 36 * ((-1:ℤ) + ((-4:ℤ) * R) + ((-1:ℤ) * e2) + fw + g + (3 * g1) + h + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + po + sc + ((-1:ℤ) * sr) + ((-1:ℤ) * u8) + ((-1:ℤ) * yy) + zd + ((-1:ℤ) * zz)) + (28) := by linarith only [r5,r8,r9,r12,r15,r16,d4a,r26,r27,r28,r29,d8a,r31,r36,d12a,r46,r48,d4ch1b0,d12ch1b0,r37h1b0,d8ch1b0]
                    have cg157 : 0 ≤ ((-1:ℤ) + ((-4:ℤ) * R) + ((-1:ℤ) * e2) + fw + g + (3 * g1) + h + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + po + sc + ((-1:ℤ) * sr) + ((-1:ℤ) * u8) + ((-1:ℤ) * yy) + zd + ((-1:ℤ) * zz)) := by clear * - cg157raw; omega
                    have cg158raw : 0 ≤ 36 * ((-2:ℤ) + ((-2:ℤ) * R) + a + fw + g + g1 + h + ((-1:ℤ) * kr) + ((-1:ℤ) * o) + po + sc + ((-1:ℤ) * sr) + ((-1:ℤ) * u8) + ((-1:ℤ) * yy) + zd) + (20) := by linarith only [r5,r8,r9,r12,r15,d4a,r26,r27,r28,r29,d8a,r31,r36,d12a,r46,r48,d4ch1b0,d12ch1b0,r37h1b0,d8ch1b0]
                    have cg158 : 0 ≤ ((-2:ℤ) + ((-2:ℤ) * R) + a + fw + g + g1 + h + ((-1:ℤ) * kr) + ((-1:ℤ) * o) + po + sc + ((-1:ℤ) * sr) + ((-1:ℤ) * u8) + ((-1:ℤ) * yy) + zd) := by clear * - cg158raw; omega
                    have cg161raw : 0 ≤ 6 * ((-2:ℤ) + ((-5:ℤ) * R) + ((-2:ℤ) * e2) + (2 * fw) + (2 * g) + (2 * g1) + h + ((-1:ℤ) * kr) + o + (2 * po) + sc + ((-2:ℤ) * sr) + ((-1:ℤ) * u0) + ((-1:ℤ) * u8) + ((-1:ℤ) * yy) + (2 * zd) + ((-1:ℤ) * zz)) + (5) := by linarith only [r5,r9,r13,r16,d0a,d4a,r23,r26,r27,r29,d8a,r46,d4ch1b0,r37h1b0,d8ch1b0,cg157,cg158]
                    have cg161 : 0 ≤ ((-2:ℤ) + ((-5:ℤ) * R) + ((-2:ℤ) * e2) + (2 * fw) + (2 * g) + (2 * g1) + h + ((-1:ℤ) * kr) + o + (2 * po) + sc + ((-2:ℤ) * sr) + ((-1:ℤ) * u0) + ((-1:ℤ) * u8) + ((-1:ℤ) * yy) + (2 * zd) + ((-1:ℤ) * zz)) := by clear * - cg161raw; omega
                    linarith only [r13,d7ch0b0,d12a,r17,d4ch1b0,r26,r27,cg157,d4a,r5,r30,r15,d12ch1b0,d8ch1b0,r37h1b0,r16,r36,r9,r12,r29,d2ch0b0,r46,r28,cg161,r23]
              ·
                rcases r37 with r37h0b0 | r37h1b0
                ·
                  have cg165raw : 0 ≤ 18 * ((-8:ℤ) + ((-3:ℤ) * R) + a + fw + g + (3 * g1) + h + ((-1:ℤ) * kr) + ((-1:ℤ) * o) + po + (2 * sc) + ((-1:ℤ) * sr) + ((-1:ℤ) * yy)) + (16) := by linarith only [r3,r8,r9,r12,r15,r26,r27,r28,r29,d7b,d8a,r36,d12a,r46,r48,d12ch1b0,d7ch0b0,d8ch1b0,r37h0b0]
                  have cg165 : 0 ≤ ((-8:ℤ) + ((-3:ℤ) * R) + a + fw + g + (3 * g1) + h + ((-1:ℤ) * kr) + ((-1:ℤ) * o) + po + (2 * sc) + ((-1:ℤ) * sr) + ((-1:ℤ) * yy)) := by clear * - cg165raw; omega
                  linarith only [r13,r29,r36,r46,r26,r9,r27,r15,r8,d12a,d8a,cg165,r28,d7b,d7ch0b0,d12ch1b0,d8ch1b0,r3,r12,r37h0b0]
                ·
                  have cg170raw : 0 ≤ 36 * ((-2:ℤ) + ((-2:ℤ) * R) + a + fw + g + g1 + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + po + sc + ((-1:ℤ) * u8) + ((-1:ℤ) * yy) + zd) + (20) := by linarith only [r5,r8,r9,r12,r15,r24,r26,r27,r28,r29,d7b,d8a,r31,r36,d12a,r46,r48,d12ch1b0,d7ch0b0,r37h1b0,d5ch1b0]
                  have cg170 : 0 ≤ ((-2:ℤ) + ((-2:ℤ) * R) + a + fw + g + g1 + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + po + sc + ((-1:ℤ) * u8) + ((-1:ℤ) * yy) + zd) := by clear * - cg170raw; omega
                  have cg174raw : 0 ≤ 4 * ((-1:ℤ) + ((-2:ℤ) * R) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (2 * g1) + h + ((-1:ℤ) * zz)) + (3) := by linarith only [r9,r16,r17,d0a,d12a,r46,d12ch1b0,d2ch0b0]
                  have cg174 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * R) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (2 * g1) + h + ((-1:ℤ) * zz)) := by clear * - cg174raw; omega
                  linarith only [d12a,d5ch1b0,r27,r37h1b0,r13,r9,cg174,d8ch1b0,r36,r24,d8a,r29,r5,r12,cg170,r15,r28,d5a,r16,d12ch1b0,r26,r46]
          ·
            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
            ·
              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
              ·
                have cg177raw : 0 ≤ 2 * ((-1:ℤ) * u3) + (1) := by linarith only [d2ch0b1,d3a]
                have cg177 : 0 ≤ ((-1:ℤ) * u3) := by clear * - cg177raw; omega
                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                have cg182raw : 0 ≤ 240 * ((-1:ℤ) + g1 + ((-8:ℤ) * u15)) + (120) := by linarith only [r41,d18ch0b0z]
                have cg182 : 0 ≤ ((-1:ℤ) + g1 + ((-8:ℤ) * u15)) := by clear * - cg182raw; omega
                have cg190raw : 0 ≤ 40 * ((-1:ℤ) + g1 + ((-12:ℤ) * u15)) + (20) := by linarith only [r41,cg182]
                have cg190 : 0 ≤ ((-1:ℤ) + g1 + ((-12:ℤ) * u15)) := by clear * - cg190raw; omega
                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                linarith only [r41,d7ch0b0,cg190,cg177,r34,r26,d1ch0b1,r51,d9ch1b0,d19ch0b1,r19,d7b,negz,r14,r22,d9a,r16,r29,r33,r27,r46,r21]
              ·
                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                linarith only [r51,r8,d18ch1b1,r46,negz,r48,r29,r36,r47,r30,r15,d7ch0b0,d18ch1b0z,r16,r44,r28,d19ch0b1,r12,r34]
            ·
              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
              have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              linarith only [r34,r29,r35,d19ch1b1,r28,d19ch1b0z,d9ch1b0,r13,r51,r49,r33,r46,r16,r27,d1ch0b1,r19,negz,d9a]
        ·
          rcases d4c with d4ch0b0 | d4ch1b0
          ·
            rcases d5c with d5ch0b0 | d5ch1b0
            ·
              rcases d6c with d6ch0b0 | d6ch1b0
              ·
                rcases d9c with d9ch0b0 | d9ch1b0
                ·
                  rcases d10c with d10ch0b0 | d10ch1b0
                  ·
                    rcases d12c with d12ch0b0 | d12ch1b0
                    ·
                      rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                      ·
                        rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [d20ch0b0,r26,r16,r9,r47,d22bz,r31,d19ch0b1,d12b,r27,r35,r34,r36,r6,d12ch0b0,d23ch0b1,d4ch0b0,d0bz,r52,d21a,d2ch1b0z,r28,r17,r14,r51,r23,d8ch1b0,negz,r46]
                              ·
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                linarith only [d23ch1b0z,r34,r23,r47,r51,r9,negz,r14,d19ch0b1,d12ch0b0,d0bz,r17,r6,d2ch1b0z,d4ch0b0,d12b,r16,r46]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                linarith only [d20ch1b0,negz,d23ch0b1,r28,r47,r14,d12b,r34,r31,r16,r36,d21a,r6,d12ch0b0,d4ch0b0,r35,r12,r46,d0bz,d22bz,r52,d8ch1b0,r5,r17,r9,r15,r26,r27,r23,d2ch1b0z]
                              ·
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                linarith only [d4ch0b0,r46,d12ch0b0,r16,negz,d12b,r23,d19ch0b1,r51,r9,r14,r47,r34,d0bz,d2ch1b0z,d23ch1b0z,r17,r6]
                          ·
                            rcases r37 with r37h0b0 | r37h1b0
                            ·
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              linarith only [d18ch0b0z,r37h0b0]
                            ·
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              linarith only [r34,r24,r27,r37h1b0,r31,d13ch0b0,r46,r26,d8ch1b0,r16,d19ch1b0z,r35,d5ch0b0,d12b,r44,d18ch0b1]
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            linarith only [d2ch1b0z,d19ch0b1,d8a,negz,d18ch1b0z,r26,r51,r47,r17,r34,d0bz,d18ch1b1,d4ch0b0,r44,r27,d8ch1b0,r16,r23,r29,r46,r9,r6]
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            linarith only [r6,d0bz,negz,r17,r26,d8ch1b0,r34,d2ch1b0z,r35,r27,r51,r16,d8a,d18ch1b0z,r23,r46,d19ch1b1,r29,r13,r31,d4ch0b0,r47,r9]
                      ·
                        rcases r39 with r39h0b0 | r39h1b0
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          linarith only [r47,d13ch1b0z,d12ch0b0,r39h0b0]
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          linarith only [r46,d12ch0b0,d13ch1b1,r39h1b0,r47,d13ch1b0z]
                    ·
                      rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                          ·
                            rcases d14c with d14ch0b0 | d14ch1b0
                            ·
                              rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    linarith only [r46,d19ch0b1,d4ch0b0,negz,r34,r14,r36,r28,d12b,r51,d22bz,d20ch0b0,r6,r12,r26,r47,r23,d8ch1b0,r27,d21a,r35,r16,d23ch0b1,r52,r31,d13ch0b0,r15,d17ch0b0z]
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d23ch0b1,r26,d20ch1b0,d4ch0b0,r52,r34,r14,r35,d12b,r28,d21a,d8ch1b0,d22bz,r23,d13ch0b0,r6,r15,r16,r27,d17ch0b0z,r31,r36,r5,r46,r12,r47,negz]
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r6,d19ch0b1,d13ch0b0,r12,r47,r51,r46,d17ch0b0z,r14,r23,r15,r16,d4ch0b0,r34,d12b,d23ch1b0z,negz]
                              ·
                                have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                linarith only [r47,r9,r11,d17ch1b0z,d0bz,r46,d2ch1b0z,r17,r15]
                            ·
                              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                              linarith only [d14ch1b0,d12a,r47,d2ch1b0z,d14a,d13ch0b0]
                          ·
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            linarith only [d2ch1b0z,d4ch0b0,d18ch1b0z,r17,r26,r47,d8ch1b0,r29,d8a,d12ch1b0,d0bz,r46,r6,d12a,r23,r27,r9,r13]
                        ·
                          rcases r37 with r37h0b0 | r37h1b0
                          ·
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            linarith only [r6,d8ch1b0,d4ch0b0,d12a,r17,d12ch1b0,r9,r47,r27,r37h0b0,d2ch1b0z,d8a,d0bz,r29,r23,r26,r13,r46]
                          ·
                            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                            linarith only [r37h1b0,r26,r35,r27,r24,d13ch0b0,d8ch1b0,d19ch1b0z,d5ch0b0,d12ch1b0,r34,r13,r46,r16,r31]
                      ·
                        rcases r37 with r37h0b0 | r37h1b0
                        ·
                          have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          linarith only [r17,r6,r37h0b0,r29,r26,d8ch1b0,r9,r27,r13,r46,d12ch1b0,d2ch1b0z,d8a,r47,d0bz,r23,d13ch1b0z,d4ch0b0]
                        ·
                          rcases d11c with d11ch0b0 | d11ch1b0
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [r38,d11ch0b0,d13ch1b0z,d12ch1b0]
                          ·
                            rcases d14c with d14ch0b0 | d14ch1b0
                            ·
                              rcases r39 with r39h0b0 | r39h1b0
                              ·
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                linarith only [d10ch0b0,d12ch1b0,r39h0b0,r46,d13ch1b0z,d11ch1b0,r38]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [d2ch1b0z,r34,d23ch0b1,r17,d8ch1b0,r36,r6,r46,d4ch0b0,r35,r52,r47,d10ch0b0,r14,d19ch0b1,r28,negz,r38,d20ch0b0,d11ch1b0,d0bz,d21a,r23,d22bz,r18,r26,r16,r51,r27,r31]
                                    ·
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [negz,r6,d4ch0b0,r46,d11ch1b0,d19ch0b1,r16,r14,r47,r34,d13ch1b0z,d2ch1b0z,d12ch1b0,r17,d0bz,r51,r38,d23ch1b0z,d10ch0b0,r23]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      linarith only [d12ch1b0,r34,r36,d0bz,r28,r23,d21a,r16,negz,r38,r18,r46,r47,r15,d13ch1b0z,r5,d22bz,r6,d23ch0b1,d11ch1b0,r52,r12,d10ch0b0,d20ch1b0,r17,d4ch0b0,r14,d2ch1b0z,r35]
                                    ·
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [d19ch0b1,negz,r14,d23ch1b0z,r34,r46,r17,r23,d11ch1b0,r51,d10ch0b0,d12ch1b0,d2ch1b0z,r16,r38,r47,d13ch1b0z,d0bz,r6,d4ch0b0]
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [d4ch0b0,d23ch0b1,r16,r6,r52,r27,r35,d10ch0b0,r47,d21a,d8a,d0bz,r34,d20ch0b0,r23,r48,r26,d2ch1b0z,d11ch1b0,d22bz,r17,d19ch1b0z,r38,negz,d8ch1b0,r31,r14,r29]
                                    ·
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      linarith only [r38,r31,r51,d8ch1b0,r35,r17,r36,negz,r24,d11ch1b0,r46,d23ch1b0z,r16,r13,d0bz,r26,d5ch0b0,r28,r47,d19ch1b1,r48,r37h1b0,r27,r34,d2ch1b0z,d10ch0b0]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [r35,r26,d10ch0b0,r33,d23ch0b1,r12,r15,d22bz,r38,r6,r47,d4ch0b0,d20ch1b0,d0bz,r19,d11ch1b0,r14,d1ch0b1,r16,r31,d8ch1b0,r27,d2ch1b0z,d21a,r52,r17,r34,r48,r5,negz,r23]
                                    ·
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [d5ch0b0,d2ch1b0z,d8ch1b0,d19ch1b1,r48,r16,r36,d11ch1b0,r47,r38,r17,r46,r35,r27,d10ch0b0,negz,r37h1b0,r31,r26,r28,r13,r51,d23ch1b0z,r24,d0bz,r34]
                            ·
                              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                              linarith only [d0a,d1ch0b0,d2ch1b0z,d14a,r47,d14ch1b0]
                  ·
                    rcases d11c with d11ch0b0 | d11ch1b0
                    ·
                      rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                      ·
                        rcases d12c with d12ch0b0 | d12ch1b0
                        ·
                          rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d23ch0b1,r27,d4ch0b0,r51,r46,r28,r52,d12b,d12ch0b0,r23,d2ch1b0z,d22bz,r9,d0bz,r6,r17,r35,r36,d19ch0b1,r47,negz,r26,d21a,d20ch0b0,r31,r34,r14,r16,d8ch1b0]
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  linarith only [r17,r14,r6,r16,d0bz,r23,d12b,r46,d12ch0b0,negz,d19ch0b1,d23ch1b0z,d4ch0b0,r51,r34,d2ch1b0z,r9,r47]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [d2ch1b0z,r26,r36,d12b,d8ch1b0,r27,d0bz,r9,r35,r6,r14,r5,r47,r52,r46,d4ch0b0,r17,d20ch1b0,r23,d23ch0b1,negz,d12ch0b0,r16,r34,r28,r12,d21a,r15,d22bz,r31]
                                ·
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [negz,d2ch1b0z,r9,d19ch0b1,r16,d23ch1b0z,r47,d4ch0b0,r51,r46,d0bz,r17,r6,r23,d12ch0b0,d12b,r34,r14]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                linarith only [d18ch0b0z,r37h0b0]
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [r47,r26,d8ch1b0,d12ch0b0,r24,r31,r35,r27,d5ch0b0,d12b,d18ch0b1,r46,r16,r34,d19ch1b0z,d10ch1b0,r44,r37h1b0,d10a]
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [d13ch1b0z,d10a,d10ch1b0,r46,r47,d12ch0b0]
                        ·
                          rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [r26,r31,r35,d21a,d13ch0b0,r47,r34,r23,r51,r52,r16,r9,r36,r46,r14,d12b,r27,d0bz,negz,d20ch0b0,r28,d23ch0b1,d2ch1b0z,d19ch0b1,r17,d8ch1b0,d22bz,d4ch0b0,r6]
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d20ch1b0,d0bz,d8ch1b0,r14,d21a,r28,d13ch0b0,r16,r31,d22bz,r47,r12,r17,r23,d4ch0b0,d2ch1b0z,d12b,r5,r36,r26,r6,r34,r9,r35,r15,negz,r52,r46,r27,d23ch0b1]
                              ·
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                linarith only [d19ch0b1,r47,r46,r9,negz,r51,r23,d13ch0b0,r34,r17,r16,r6,d23ch1b0z,d2ch1b0z,r14,d12b,d0bz,d4ch0b0]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                linarith only [d18ch0b0z,r37h0b0]
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [r24,r44,r26,r16,r34,r38,r37h1b0,r35,d5ch0b0,r27,r46,d19ch1b0z,d11ch0b0,r31,d8ch1b0,d18ch0b1]
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [d12ch1b0,d11ch0b0,d13ch1b0z,r38]
                      ·
                        have cg191raw : 0 ≤ 4 * ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy)) + (2) := by linarith only [r12,r13,r15,r16,r46,r47]
                        have cg191 : 0 ≤ ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy)) := by clear * - cg191raw; omega
                        linarith only [r9,r16,d18ch1b1,r15,d10a,d10ch1b0,r44,r11,r46,cg191]
                    ·
                      linarith only [d10a,r46,r47,d10ch1b0,d11ch1b0,d11a]
                ·
                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                  ·
                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    linarith only [r33,d19ch0b1,d7ch0b0,d7b,d4ch0b0,r23,r27,r34,r16,r9,d9ch1b0,d2ch1b0z,r6,d0bz,r49,r28,r29,r46,r51,r26,r14,r17,r47,negz,d9a]
                  ·
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    linarith only [d0bz,r9,r47,d9ch1b0,r35,r46,r14,r23,d9a,r27,d7ch0b0,d2ch1b0z,r33,r28,r6,r29,d7b,r51,r26,r34,negz,r49,r16,d4ch0b0,r17,d19ch1b1]
              ·
                rcases d9c with d9ch0b0 | d9ch1b0
                ·
                  rcases d10c with d10ch0b0 | d10ch1b0
                  ·
                    rcases d12c with d12ch0b0 | d12ch1b0
                    ·
                      rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                      ·
                        rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                linarith only [r26,d12b,negz,d12ch0b0,r46,r36,r16,d8ch1b0,r17,d23ch0b1,r6,r51,r28,d22bz,r23,r31,d2ch1b0z,d21a,r52,d20ch0b0,r14,r27,r34,d19ch0b1,r9,r47,d4ch0b0,r35,d0bz]
                              ·
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                linarith only [negz,d2ch1b0z,r47,r34,d12b,r14,r16,d19ch0b1,r51,r6,d12ch0b0,r9,d0bz,d4ch0b0,r23,r17,r46,d23ch1b0z]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r12,d21a,r5,r28,d23ch0b1,d12b,d0bz,r14,d12ch0b0,d20ch1b0,r36,r23,r16,r15,r47,r6,r35,d2ch1b0z,r31,d22bz,d4ch0b0,r9,r52,r34,r26,r27,negz,r17,d8ch1b0,r46]
                              ·
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                linarith only [d2ch1b0z,d4ch0b0,r9,negz,r23,d12b,d23ch1b0z,r46,r16,r6,d19ch0b1,r51,r47,r34,d0bz,r14,r17,d12ch0b0]
                          ·
                            rcases r37 with r37h0b0 | r37h1b0
                            ·
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              linarith only [r37h0b0,d18ch0b0z]
                            ·
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              linarith only [d5ch0b0,d8ch1b0,r35,d12b,r27,d18ch0b1,r44,r16,r24,r31,r37h1b0,r34,d19ch1b0z,d13ch0b0,r46,r26]
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            linarith only [d4ch0b0,r16,d8ch1b0,d18ch1b0z,r26,r29,negz,r23,r51,d0bz,r47,r44,r6,r46,r9,r27,d18ch1b1,d19ch0b1,d2ch1b0z,d8a,r34,r17]
                          ·
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r23,d8ch1b0,r17,r47,r16,r27,r6,r46,r29,d18ch1b0z,d0bz,r9,d19ch1b1,r26,r34,r31,d4ch0b0,r13,r35,d8a,d2ch1b0z,negz,r51]
                      ·
                        rcases r39 with r39h0b0 | r39h1b0
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          linarith only [r47,r39h0b0,d12ch0b0,d13ch1b0z]
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          linarith only [r39h1b0,r47,d12ch0b0,d13ch1b0z,d13ch1b1,r46]
                    ·
                      rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          rcases r37 with r37h0b0 | r37h1b0
                          ·
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            linarith only [r26,r23,r29,r46,d2ch1b0z,d0bz,r17,r9,d8ch1b0,d8a,r37h0b0,d4ch0b0,d12a,r13,d12ch1b0,r6,r47,r27]
                          ·
                            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r34,r9,r30,d20ch0b0,d0bz,d21a,r28,d22bz,r52,r35,d23ch0b1,r36,r27,r17,r6,d2ch1b0z,r16,r14,r31,r33,d8ch1b0,r26,d7ch0b0,d1ch0b1,r47,r19,negz,r46,r29,d4ch0b0,r23]
                              ·
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                linarith only [d0bz,d23ch0b1,r52,r26,d8ch1b0,r16,r34,r35,r5,r47,d1ch0b1,r23,negz,r9,r17,d2ch1b0z,r31,r36,r6,r19,r27,r46,d21a,r33,r12,d4ch0b0,r14,r15,d22bz,r28,d20ch1b0]
                            ·
                              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                              have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r51,r16,d2ch1b0z,d19ch0b1,r6,r17,r27,r47,d1ch0b1,d4ch0b0,r14,r19,d0bz,d23ch1b0z,r34,r9,negz,r23,r33]
                        ·
                          rcases r37 with r37h0b0 | r37h1b0
                          ·
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            linarith only [r29,r6,r17,r23,r37h0b0,d12ch1b0,r27,d8a,d2ch1b0z,r47,r26,r9,r13,d0bz,r46,d12a,d4ch0b0,d8ch1b0]
                          ·
                            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                            linarith only [d19ch1b0z,r27,r34,r16,r31,r24,r46,r13,d5ch0b0,r35,r37h1b0,d13ch0b0,d8ch1b0,r26,d12ch1b0]
                      ·
                        rcases r37 with r37h0b0 | r37h1b0
                        ·
                          have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          linarith only [r27,r46,d4ch0b0,r17,r13,r29,r23,d2ch1b0z,d8a,d8ch1b0,r47,r9,d13ch1b0z,r6,r26,d12ch1b0,r37h0b0,d0bz]
                        ·
                          rcases d11c with d11ch0b0 | d11ch1b0
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [r38,d13ch1b0z,d11ch0b0,d12ch1b0]
                          ·
                            rcases d14c with d14ch0b0 | d14ch1b0
                            ·
                              rcases r39 with r39h0b0 | r39h1b0
                              ·
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                linarith only [d10ch0b0,d12ch1b0,d13ch1b0z,r39h0b0,d11ch1b0,r38,r46]
                              ·
                                rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                                ·
                                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        linarith only [r52,negz,d2ch1b0z,r6,d23ch0b1,r26,r27,d4ch0b0,d20ch0b0,r46,r51,r16,d11ch1b0,r36,d8ch1b0,r17,d21a,r18,r23,r34,r35,d19ch0b1,r14,r38,r47,r31,d10ch0b0,d0bz,d22bz,r28]
                                      ·
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                        linarith only [r6,d10ch0b0,r16,d0bz,r46,r51,r38,negz,r14,d11ch1b0,d13ch1b0z,d23ch1b0z,r34,d4ch0b0,r23,r47,d19ch0b1,d12ch1b0,d2ch1b0z,r17]
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        linarith only [r35,negz,d21a,r36,r46,r15,r28,r14,d10ch0b0,r18,d22bz,d4ch0b0,r38,r17,r52,d0bz,r23,d2ch1b0z,r47,d12ch1b0,d11ch1b0,r34,r16,d20ch1b0,r12,r6,d23ch0b1,r5,d13ch1b0z]
                                      ·
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        linarith only [d10ch0b0,r16,d4ch0b0,d19ch0b1,d11ch1b0,r17,d0bz,d2ch1b0z,r38,r34,r46,r6,r47,r51,d23ch1b0z,negz,d13ch1b0z,d12ch1b0,r23,r14]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      rcases d20c with d20ch0b0 | d20ch1b0
                                      ·
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                        linarith only [r27,r52,d8a,r10,r26,r47,r17,d21a,d23ch0b1,d8ch1b0,r49,r28,r35,r16,d22bz,d11ch1b0,d19ch1b1,r46,r13,r38,negz,d19ch1b0z,r34,r12,r6,r33,r29,d10ch0b0,r8,d20ch0b0,r48,r15]
                                      ·
                                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        linarith only [r31,d8ch1b0,r19,r34,r17,r23,r16,d10ch0b0,r27,d4ch0b0,r6,r12,r48,r47,r15,d2ch1b0z,r38,r35,d11ch1b0,negz,d20ch1b0,d22bz,r26,d0bz,r5,d21a,r14,d1ch0b1,r33,r52,d23ch0b1]
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [d11ch1b0,r24,d10ch0b0,r46,d8ch1b0,r38,r28,r16,r47,r51,r27,d19ch1b1,r36,r31,r13,r37h1b0,r35,d5ch0b0,d0bz,negz,r17,r34,d2ch1b0z,d23ch1b0z,r26,r48]
                                ·
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [r11,r47,d2ch1b0z,d17ch1b0z,d0bz,r46,r15,r9,r17]
                            ·
                              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                              linarith only [d2ch1b0z,d0a,d14a,d1ch0b0,r47,d14ch1b0]
                  ·
                    rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                    ·
                      rcases d11c with d11ch0b0 | d11ch1b0
                      ·
                        rcases d12c with d12ch0b0 | d12ch1b0
                        ·
                          rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  linarith only [r6,d23ch0b1,d8ch1b0,r31,negz,d0bz,d12ch0b0,r36,d22bz,d2ch1b0z,r28,r46,d4ch0b0,d12b,d20ch0b0,r23,r51,d21a,r47,r34,d19ch0b1,r26,r17,r14,r52,r9,r16,r35,r27]
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  linarith only [r51,r46,r16,d12b,r47,r6,d4ch0b0,r23,d0bz,r14,negz,d19ch0b1,r17,d23ch1b0z,d12ch0b0,d2ch1b0z,r9,r34]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  linarith only [d0bz,d12ch0b0,r47,r6,negz,r35,d12b,r23,d22bz,d8ch1b0,r52,r36,r17,r14,d21a,d4ch0b0,d23ch0b1,r31,r46,r12,d20ch1b0,r28,r26,r9,r15,r34,r5,d2ch1b0z,r16,r27]
                                ·
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  linarith only [d2ch1b0z,d0bz,r23,d19ch0b1,r16,r51,negz,r17,d12ch0b0,d12b,r46,r14,r47,r34,d4ch0b0,r6,d23ch1b0z,r9]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                linarith only [r37h0b0,d18ch0b0z]
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [d5ch0b0,d10a,r31,d19ch1b0z,r46,r35,r47,d10ch1b0,r16,r44,r24,r34,r27,d12b,r26,r37h1b0,d12ch0b0,d18ch0b1,d8ch1b0]
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [r46,d12ch0b0,d10ch1b0,r47,d10a,d13ch1b0z]
                        ·
                          rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  linarith only [r26,r36,r46,d0bz,r16,r47,d19ch0b1,d20ch0b0,r23,r6,r17,d4ch0b0,r51,d12b,negz,d13ch0b0,d8ch1b0,d22bz,r9,d23ch0b1,d2ch1b0z,r14,r35,r52,r28,d21a,r31,r34,r27]
                                ·
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d22bz,r16,r35,d2ch1b0z,r28,r34,r17,r52,d0bz,d8ch1b0,r26,r12,d20ch1b0,r23,r36,r46,r14,d13ch0b0,d21a,r27,r5,r9,r31,negz,d12b,r47,d23ch0b1,r15,d4ch0b0,r6]
                              ·
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                linarith only [r23,r34,negz,r6,r51,r16,d2ch1b0z,d19ch0b1,r9,d23ch1b0z,r14,d0bz,d4ch0b0,r46,r47,d12b,d13ch0b0,r17]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                linarith only [r37h0b0,d18ch0b0z]
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [r34,r46,r35,d8ch1b0,r16,d19ch1b0z,r44,d18ch0b1,r37h1b0,r24,r27,r26,r38,d11ch0b0,r31,d5ch0b0]
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [d11ch0b0,d13ch1b0z,d12ch1b0,r38]
                      ·
                        linarith only [d10a,d11ch1b0,r46,d11a,r47,d10ch1b0]
                    ·
                      have cg193raw : 0 ≤ 4 * ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy)) + (2) := by linarith only [r12,r13,r15,r16,r46,r47]
                      have cg193 : 0 ≤ ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy)) := by clear * - cg193raw; omega
                      linarith only [r9,d10a,cg193,r11,d18ch1b1,r44,r46,d10ch1b0,r16,r15]
                ·
                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                  ·
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    linarith only [r9,d0bz,r6,r14,r29,d19ch0b1,r34,d7b,r46,r26,r49,d4ch0b0,r23,d2ch1b0z,r16,r28,r51,negz,r33,d7ch0b0,d9ch1b0,r27,r17,r47,d9a]
                  ·
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                    linarith only [d19ch1b1,r51,negz,r16,r35,r14,r6,d7ch0b0,r49,d4ch0b0,r46,r47,d9ch1b0,r33,d9a,d7b,r27,r17,r28,r23,d0bz,d2ch1b0z,r34,r26,r9,r29]
            ·
              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
              ·
                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                linarith only [r29,d4ch0b0,d5a,r26,r51,d8a,d2ch1b0z,d8ch1b0,r6,d0bz,r12,r15,d5ch1b0,r46,r17,d19ch0b1,r47,r16,r27,r5,r14,r23,negz,r34,r9]
              ·
                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                linarith only [r26,d19ch1b1,r27,r51,r17,r34,d5a,r5,r16,r47,r15,negz,r12,r29,r13,r31,r35,r9,d8ch1b0,r46,d5ch1b0,d8a,d0bz,d2ch1b0z]
          ·
            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
            ·
              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
              ·
                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                linarith only [r12,d8ch1b0,negz,r16,r15,d0bz,r26,r34,r51,r17,r27,r14,r23,r9,d8a,d4ch1b0,r29,d19ch0b1,r46,d2ch1b0z,d18ch0b0z,r47,r5]
              ·
                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                linarith only [r26,d18ch1b0z,d19ch0b1,r51,negz,r46,r17,d8ch1b0,r12,r15,d2ch1b0z,d18ch1b1,r9,r44,r34,r47,r27,r8,d8a,r16,r29,d0bz]
            ·
              have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              linarith only [d8ch1b0,r27,r34,r16,r26,d8a,r15,r47,r35,r46,r23,d4ch1b0,r29,r5,r51,r12,negz,r31,r17,r9,r13,d2ch1b0z,d19ch1b1,d0bz]
      ·
        rcases d9c with d9ch0b0 | d9ch1b0
        ·
          rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
          ·
            rcases d4c with d4ch0b0 | d4ch1b0
            ·
              rcases d12c with d12ch0b0 | d12ch1b0
              ·
                rcases d5c with d5ch0b0 | d5ch1b0
                ·
                  rcases d10c with d10ch0b0 | d10ch1b0
                  ·
                    rcases d6c with d6ch0b0 | d6ch1b0
                    ·
                      rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                      ·
                        rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                        ·
                          rcases d14c with d14ch0b0 | d14ch1b0
                          ·
                            rcases r39 with r39h0b0 | r39h1b0
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    linarith only [d23ch0b1,d7a,r17,d21a,d2ch0b0,r34,r35,r14,r39h0b0,r15,d4ch0b0,r23,r36,d0a,r27,negz,d12ch0b0,d7ch1b0,d22bz,r12,r6,d12b,r28,d17ch0b0z,d20ch0b0,r52,r4,r46,r26,r16]
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d2ch0b0,d22bz,d12ch0b0,r5,r6,r12,d0a,r15,d7a,r26,d17ch0b0z,r14,r23,d23ch0b1,d4ch0b0,d21a,r52,r36,r28,r34,r35,r27,r46,negz,r17,d20ch1b0,r39h0b0,r16,d7ch1b0,d12b]
                                ·
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  linarith only [d4ch0b0,r6,d2ch0b0,r23,r12,r34,r15,d12b,d19ch0b1,r51,r14,d12ch0b0,negz,r17,d0a,d17ch0b0z,r16,d23ch1b0z,r39h0b0,r46]
                              ·
                                rcases r37 with r37h0b0 | r37h1b0
                                ·
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [r6,r34,r16,r46,r37h0b0,r29,negz,d9b,d17ch0b0z,r23,r15,r35,r17,r26,d2ch0b0,r13,r51,d7ch1b0,d9ch0b0,r27,d4ch0b0,r39h0b0,r12,d0a,d19ch1b1,d7a]
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [d12ch0b0,d12b,r24,r13,r26,d7a,d19ch1b0z,d2ch0b0,r17,d17ch0b0z,d7ch1b0,r12,r35,r37h1b0,r16,r27,r34,d0a,r39h0b0,d5ch0b0,r15]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                                ·
                                  rcases r37 with r37h0b0 | r37h1b0
                                  ·
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    linarith only [r37h0b0,d18ch0b0z]
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [d0a,d4ch0b0,d12b,r34,r28,r46,d13ch0b1,d19ch0b1,r23,r26,d21a,d22bz,r15,d23ch0b1,r6,r51,d12ch0b0,d17ch0b0z,negz,r12,d20ch0b0,r52,r39h1b0,d7a,r27,d7ch1b0,d2ch0b0,r16,r17,r36,r14,r35]
                                      ·
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                        linarith only [r17,d2ch0b0,r46,r39h1b0,r23,r34,d4ch0b0,r14,d23ch1b0z,d0a,r15,r16,r51,d13ch0b1,negz,d12ch0b0,r6,d19ch0b1,r12,d12b,d17ch0b0z]
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        linarith only [d12b,r52,r5,r36,d7ch1b0,d0a,r16,d13ch0b1,d23ch0b1,r6,r35,d12ch0b0,r46,negz,r14,d4ch0b0,d17ch0b0z,r15,d21a,r27,r28,d7a,r26,r34,r39h1b0,r17,d2ch0b0,d20ch1b0,d22bz,r23,r12]
                                      ·
                                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        linarith only [r39h1b0,r14,d2ch0b0,r51,d13ch0b1,d0a,d4ch0b0,r17,r23,r12,r15,d12b,r34,r16,d12ch0b0,r6,d17ch0b0z,negz,d19ch0b1,r46,d23ch1b0z]
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r17,d17ch0b0z,r27,r39h1b0,r6,d9b,r44,d2ch0b0,d19ch0b1,r15,r23,d7ch1b0,d9ch0b0,r51,r34,r46,d13ch0b1,r16,r29,d18ch1b1,r12,d18ch1b0z,d4ch0b0,negz,d7a,d0a,r26]
                              ·
                                rcases r37 with r37h0b0 | r37h1b0
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d7ch1b0,r27,r46,r17,d17ch0b0z,d9ch0b0,r12,r6,r51,d0a,r39h1b0,d7a,d19ch1b1,r37h0b0,r23,d9b,r34,r15,negz,d4ch0b0,d2ch0b0,r16,r29,r26,r35,r13,d13ch0b1]
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [r35,d7a,r13,r26,r37h1b0,d12b,r12,r27,d2ch0b0,r15,r46,d5ch0b0,r16,r39h1b0,d19ch1b0z,d7ch1b0,r24,d13ch0b1,d17ch0b0z,r17,d12ch0b0,d0a,r34]
                          ·
                            have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                            linarith only [r17,d13ch0b0,r12,d17ch0b0z,r46,r15,d12a,d1ch0b0,d0a,d14a,d14ch1b0]
                        ·
                          rcases r39 with r39h0b0 | r39h1b0
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r52,d21a,r15,r16,r27,r14,d22bz,d17ch1b0z,r26,d23ch0b0z,d20ch0b0,r34,r8,r47,r48,r28,r46,r32,r36,d23ch0b1,r6,negz,r35,d9ch0b0,r43,d17ch1b1]
                                ·
                                  have cg195raw : 0 ≤ 4 * (R + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g1) + ((-1:ℤ) * zz)) + (1) := by linarith only [r11,r14,r15,r16,d12b,r46,d12ch0b0,r39h0b0]
                                  have cg195 : 0 ≤ (R + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g1) + ((-1:ℤ) * zz)) := by clear * - cg195raw; omega
                                  have cg202raw : 0 ≤ 94 * (h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + u10) + (47) := by linarith only [r11,r15,d10b,d10ch0b0]
                                  have cg202 : 0 ≤ (h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + u10) := by clear * - cg202raw; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d17ch1b1,d23ch1b0z,r43,r8,r46,cg195,r16,r14,cg202,r51,negz,r39h0b0,d19ch0b1,r34,d10ch0b0,r15]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [r36,r43,r32,r26,d17ch1b0z,r16,r34,negz,d17ch1b1,r52,r27,r47,r5,r28,d21a,r8,d23ch0b1,d20ch1b0,d9ch0b0,r15,r48,r35,r14,d22bz,r46]
                                ·
                                  have cg206raw : 0 ≤ 4 * ((-1:ℤ) + (3 * R) + (2 * a) + ((-1:ℤ) * e2) + ((-3:ℤ) * g1) + (2 * m) + ((-1:ℤ) * o)) + (3) := by linarith only [r9,r11,r14,r15,r16,d12b,r46,d12ch0b0]
                                  have cg206 : 0 ≤ ((-1:ℤ) + (3 * R) + (2 * a) + ((-1:ℤ) * e2) + ((-3:ℤ) * g1) + (2 * m) + ((-1:ℤ) * o)) := by clear * - cg206raw; omega
                                  have cg211raw : 0 ≤ 8 * (h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + u10) + (4) := by linarith only [r11,r15,d10b,d10ch0b0]
                                  have cg211 : 0 ≤ (h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + u10) := by clear * - cg211raw; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [cg206,d10ch0b0,r14,r43,r46,r8,d23ch1b0z,r34,r51,cg211,r16,r39h0b0,d19ch0b1,d17ch1b1,r15,negz]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [d19ch1b0z,d17ch1b1,r46,r16,r15,r30,r27,r47,d7a,r29,r26,r37h0b0,r13,d7ch1b0,r34,r35,r43,r3]
                              ·
                                have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [r15,r35,r16,r28,r34,r24,r13,r37h1b0,r46,d5ch0b0,d19ch1b1,r49,d17ch1b0z,r26,d19ch1b0z,r33,d7ch1b0,d7a,d12ch0b0,r11,d12b,r27,r39h0b0]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [d20ch0b0,r33,negz,r46,r35,r47,r34,r27,d21a,r14,r6,r15,r36,d23ch0b1,d1ch0b1,r28,d23ch0b0z,r52,r43,r8,r16,r48,d22bz,d17ch1b1,r19]
                                  ·
                                    have cg213raw : 0 ≤ 2 * (h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + u10) + (1) := by linarith only [r11,r15,d10b,d10ch0b0]
                                    have cg213 : 0 ≤ (h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + u10) := by clear * - cg213raw; omega
                                    have cg214raw : 0 ≤ 8 * (3 + a + ((-1:ℤ) * e2) + h + ((-4:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * u13) + ((-1:ℤ) * zz)) + (6) := by linarith only [r11,r14,r15,r16,r39h1b0,r46,d10ch0b0,d13ch0b1,cg213]
                                    have cg214 : 0 ≤ (3 + a + ((-1:ℤ) * e2) + h + ((-4:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * u13) + ((-1:ℤ) * zz)) := by clear * - cg214raw; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r15,r39h1b0,d12ch0b0,d13ch0b1,r34,d18ch0b1,r8,d19ch0b1,d23ch1b0z,r51,r16,r43,r44,negz,cg214,d10ch0b0,d17ch1b1,d12b,r46]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d1ch0b1,d20ch1b0,r28,d22bz,r52,r5,r36,negz,r35,d23ch0b1,r15,r48,r27,r14,r34,r33,d21a,r46,r16,r19,r8,r47,r43,d17ch1b1]
                                  ·
                                    have cg218raw : 0 ≤ 2 * (h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + u10) + (1) := by linarith only [r11,r15,d10b,d10ch0b0]
                                    have cg218 : 0 ≤ (h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + u10) := by clear * - cg218raw; omega
                                    have cg219raw : 0 ≤ 8 * (3 + a + ((-1:ℤ) * e2) + h + ((-4:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * u13) + ((-1:ℤ) * zz)) + (6) := by linarith only [r11,r14,r15,r16,r39h1b0,r46,d10ch0b0,d13ch0b1,cg218]
                                    have cg219 : 0 ≤ (3 + a + ((-1:ℤ) * e2) + h + ((-4:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * u13) + ((-1:ℤ) * zz)) := by clear * - cg219raw; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r39h1b0,d13ch0b1,r34,r16,d10ch0b0,d12ch0b0,r44,cg219,d17ch1b1,d23ch1b0z,r43,negz,d19ch0b1,r51,r46,r15,d12b,r8,d18ch0b1]
                              ·
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                linarith only [r30,r15,r47,d19ch0b1,r8,d17ch1b1,d7ch1b0,r16,r51,r34,r46,negz,d18ch1b1,d18ch1b0z,r44,r26,r27,r3,r43,r29]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [d7ch1b0,r27,d17ch1b1,r34,r13,d19ch1b0z,r46,r26,r15,r16,r29,r47,r43,r37h0b0,r30,d7a,r35,r3]
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [r37h1b0,r24,r27,r35,r13,d19ch1b0z,d7ch1b0,d12b,r34,d13ch0b0,r26,d5ch0b0,d7a,r16,r46]
                      ·
                        rcases r39 with r39h0b0 | r39h1b0
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          linarith only [d13ch1b0z,r39h0b0,r47,d12ch0b0]
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          linarith only [d12ch0b0,r39h1b0,d13ch1b0z,d13ch1b1,r46,r47]
                    ·
                      rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                      ·
                        rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                        ·
                          rcases d14c with d14ch0b0 | d14ch1b0
                          ·
                            rcases r39 with r39h0b0 | r39h1b0
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [negz,r34,d21a,d12b,r16,r23,d4ch0b0,r46,d2ch0b0,r17,d20ch0b0,d19ch0b1,d17ch0b0z,r39h0b0,r26,d23ch0b1,r51,r36,r6,r52,r12,r15,r27,d12ch0b0,d0a,r14,r35,d22bz,d7a,d7ch1b0,r28]
                                    ·
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [d0a,d23ch1b0z,r23,r6,d17ch0b0z,r46,r14,r17,r15,d4ch0b0,d2ch0b0,r51,r16,negz,r34,d12ch0b0,d19ch0b1,r12,r39h0b0,d12b]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [r28,d21a,r26,d12ch0b0,r35,r15,r17,r27,d23ch0b1,d4ch0b0,r23,r46,r16,d7ch1b0,d20ch1b0,d22bz,r12,r6,r5,d2ch0b0,r39h0b0,d0a,d17ch0b0z,r34,d7a,r52,d12b,negz,r14,r36]
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [r23,d0a,r17,d19ch0b1,r46,d12b,d4ch0b0,d17ch0b0z,r34,d2ch0b0,r39h0b0,r15,r51,d12ch0b0,negz,r6,r12,r16,d23ch1b0z,r14]
                                ·
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                  linarith only [r16,d18ch1b1,r26,d9ch0b0,d9b,r23,d19ch0b1,r39h0b0,d4ch0b0,negz,d7ch1b0,r15,d17ch0b0z,r6,r46,r17,r44,d7a,r34,d2ch0b0,d0a,r12,r29,r27,r51,d18ch1b0z]
                              ·
                                rcases r37 with r37h0b0 | r37h1b0
                                ·
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [d9b,r16,r12,negz,r23,r29,r37h0b0,d7ch1b0,r27,r13,r51,d19ch1b1,d2ch0b0,r15,r39h0b0,r35,d7a,r26,r6,d0a,d4ch0b0,r46,d9ch0b0,r17,d17ch0b0z,r34]
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [r24,r17,d5ch0b0,r13,r16,d0a,r35,r39h0b0,d12b,r12,d12ch0b0,d7ch1b0,d19ch1b0z,r37h1b0,r27,r15,d2ch0b0,r26,r34,d7a,d17ch0b0z]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [r28,r51,r17,d19ch0b1,r34,r15,r36,d17ch0b0z,d4ch0b0,r23,d7a,r35,d23ch0b1,d13ch0b1,r46,r39h1b0,d2ch0b0,r16,r52,d22bz,d12ch0b0,d21a,d12b,d20ch0b0,d0a,r6,d7ch1b0,r14,r12,r26,negz,r27]
                                    ·
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [d12b,negz,r14,r15,d23ch1b0z,r17,d2ch0b0,r12,r34,r16,r23,r6,r46,d12ch0b0,d17ch0b0z,d13ch0b1,d4ch0b0,r39h1b0,d0a,d19ch0b1,r51]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [d13ch0b1,d4ch0b0,d23ch0b1,d12ch0b0,d12b,d7a,r39h1b0,d20ch1b0,r36,d21a,d2ch0b0,r26,r5,r35,d7ch1b0,r28,r27,r52,r23,r34,r46,r15,r17,d17ch0b0z,d22bz,r14,d0a,r6,r16,negz,r12]
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [d12ch0b0,d0a,r12,r34,r16,r51,r6,d13ch0b1,d17ch0b0z,d19ch0b1,r14,d23ch1b0z,d2ch0b0,r39h1b0,d12b,negz,r17,d4ch0b0,r46,r23,r15]
                                ·
                                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r27,r34,r51,d7a,r44,d18ch1b1,r16,d18ch1b0z,d7ch1b0,d17ch0b0z,r6,r15,d9ch0b0,r39h1b0,r46,d9b,d19ch0b1,d0a,negz,d2ch0b0,d4ch0b0,r17,d13ch0b1,r29,r23,r12,r26]
                              ·
                                rcases r37 with r37h0b0 | r37h1b0
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r51,d7a,r23,d9b,d9ch0b0,r39h1b0,r26,r13,d2ch0b0,r12,r29,d13ch0b1,r34,d17ch0b0z,r6,d19ch1b1,r37h0b0,r46,r27,r15,d7ch1b0,r35,d0a,d4ch0b0,negz,r17,r16]
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [d12ch0b0,r12,d13ch0b1,r39h1b0,d19ch1b0z,d2ch0b0,d5ch0b0,r27,r16,d7ch1b0,r15,r24,r35,d17ch0b0z,r17,r46,d12b,r13,d7a,d0a,r26,r34,r37h1b0]
                          ·
                            have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                            linarith only [d13ch0b0,d12a,r17,r46,d17ch0b0z,d14a,d14ch1b0,r12,d0a,d1ch0b0,r15]
                        ·
                          rcases r37 with r37h0b0 | r37h1b0
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have cg228raw : 0 ≤ 154 * ((-2:ℤ) + a + h + ((-1:ℤ) * o)) + (77) := by linarith only [r11,r15,r46,r47]
                              have cg228 : 0 ≤ ((-2:ℤ) + a + h + ((-1:ℤ) * o)) := by clear * - cg228raw; omega
                              have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r30,cg228,r26,r8,r15,r29,r14,r46,d19ch0b1,r51,d7ch1b0,d17ch1b1,r34,r16,negz,r43,r37h0b0,r27,r3]
                            ·
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              linarith only [d19ch1b0z,r30,r47,r13,r29,r26,d7a,r34,r27,r46,r35,r43,r15,r37h0b0,d7ch1b0,d17ch1b1,r16,r3]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                              ·
                                rcases d14c with d14ch0b0 | d14ch1b0
                                ·
                                  rcases r39 with r39h0b0 | r39h1b0
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                                        linarith only [r36,r15,d20ch0b0,r34,r52,negz,r46,r27,r43,r14,d22bz,d17ch1b1,d1ch0b1,r19,r48,r16,r47,r33,r35,r6,r28,r8,d21a,d23ch0b1,d23ch0b0z]
                                      ·
                                        have cg231raw : 0 ≤ 4 * ((-1:ℤ) + (2 * R) + a + ((-1:ℤ) * e2) + ((-2:ℤ) * g1) + h + ((-2:ℤ) * m) + ((-1:ℤ) * o) + u10) + (3) := by linarith only [r11,r15,r16,d10b,d12b,r46,d10ch0b0,r39h0b0,d12ch0b0]
                                        have cg231 : 0 ≤ ((-1:ℤ) + (2 * R) + a + ((-1:ℤ) * e2) + ((-2:ℤ) * g1) + h + ((-2:ℤ) * m) + ((-1:ℤ) * o) + u10) := by clear * - cg231raw; omega
                                        have cg234raw : 0 ≤ 8 * (R + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g1) + h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * zz)) + (3) := by linarith only [r11,r14,r15,r16,d10b,r46,d10ch0b0,r39h0b0,cg231]
                                        have cg234 : 0 ≤ (R + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g1) + h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * zz)) := by clear * - cg234raw; omega
                                        have cg235raw : 0 ≤ 8 * (a + ((-1:ℤ) * e2) + h + ((-4:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * zz)) + (6) := by linarith only [r11,r14,r15,r16,d10b,r46,d10ch0b0,r39h0b0]
                                        have cg235 : 0 ≤ (a + ((-1:ℤ) * e2) + h + ((-4:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * zz)) := by clear * - cg235raw; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        linarith only [r51,r39h0b0,d10ch0b0,cg234,r16,cg235,r34,d17ch1b1,negz,d18ch0b1,r44,d23ch1b0z,r15,r43,d19ch0b1,r8]
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [d23ch0b1,r15,d21a,r35,r14,r36,r46,d1ch0b1,d22bz,r19,r47,r43,r34,r16,r33,r5,d20ch1b0,r8,d17ch1b1,r27,r48,r52,r28,negz]
                                      ·
                                        have cg240raw : 0 ≤ 4 * ((-1:ℤ) + (2 * R) + a + ((-1:ℤ) * e2) + ((-2:ℤ) * g1) + h + ((-2:ℤ) * m) + ((-1:ℤ) * o) + u10) + (3) := by linarith only [r11,r15,r16,d10b,d12b,r46,d10ch0b0,r39h0b0,d12ch0b0]
                                        have cg240 : 0 ≤ ((-1:ℤ) + (2 * R) + a + ((-1:ℤ) * e2) + ((-2:ℤ) * g1) + h + ((-2:ℤ) * m) + ((-1:ℤ) * o) + u10) := by clear * - cg240raw; omega
                                        have cg243raw : 0 ≤ 8 * (R + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g1) + h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * zz)) + (3) := by linarith only [r11,r14,r15,r16,d10b,r46,d10ch0b0,r39h0b0,cg240]
                                        have cg243 : 0 ≤ (R + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g1) + h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * zz)) := by clear * - cg243raw; omega
                                        have cg244raw : 0 ≤ 8 * (a + ((-1:ℤ) * e2) + h + ((-4:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * zz)) + (6) := by linarith only [r11,r14,r15,r16,d10b,r46,d10ch0b0,r39h0b0]
                                        have cg244 : 0 ≤ (a + ((-1:ℤ) * e2) + h + ((-4:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * zz)) := by clear * - cg244raw; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        linarith only [negz,cg243,r16,d10ch0b0,r44,r39h0b0,r34,r15,d19ch0b1,r43,d23ch1b0z,d17ch1b1,r8,r51,d18ch0b1,cg244]
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                                        linarith only [r8,d1ch0b1,r52,r28,d17ch1b1,r47,d23ch0b1,d22bz,r36,r19,r14,r15,d21a,r46,r48,d20ch0b0,r43,r6,negz,r16,d23ch0b0z,r33,r27,r35,r34]
                                      ·
                                        have cg248raw : 0 ≤ 2 * (h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + u10) + (1) := by linarith only [r11,r15,d10b,d10ch0b0]
                                        have cg248 : 0 ≤ (h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + u10) := by clear * - cg248raw; omega
                                        have cg249raw : 0 ≤ 8 * (3 + a + ((-1:ℤ) * e2) + h + ((-4:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * u13) + ((-1:ℤ) * zz)) + (6) := by linarith only [r11,r14,r15,r16,r46,d10ch0b0,d13ch0b1,r39h1b0,cg248]
                                        have cg249 : 0 ≤ (3 + a + ((-1:ℤ) * e2) + h + ((-4:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * u13) + ((-1:ℤ) * zz)) := by clear * - cg249raw; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        linarith only [d12b,d13ch0b1,d10ch0b0,negz,r8,r39h1b0,r34,d18ch0b1,r51,d17ch1b1,d23ch1b0z,r15,r46,r43,cg249,r44,d12ch0b0,d19ch0b1,r16]
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [r36,r15,r14,r28,d20ch1b0,r5,r48,r33,d1ch0b1,r19,r34,r35,d17ch1b1,r43,r52,r47,r46,d21a,r16,d22bz,negz,d23ch0b1,r8,r27]
                                      ·
                                        have cg253raw : 0 ≤ 2 * (h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + u10) + (1) := by linarith only [r11,r15,d10b,d10ch0b0]
                                        have cg253 : 0 ≤ (h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + u10) := by clear * - cg253raw; omega
                                        have cg254raw : 0 ≤ 8 * (3 + a + ((-1:ℤ) * e2) + h + ((-4:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * u13) + ((-1:ℤ) * zz)) + (6) := by linarith only [r11,r14,r15,r16,r46,d10ch0b0,d13ch0b1,r39h1b0,cg253]
                                        have cg254 : 0 ≤ (3 + a + ((-1:ℤ) * e2) + h + ((-4:ℤ) * m) + ((-1:ℤ) * o) + u10 + ((-1:ℤ) * u13) + ((-1:ℤ) * zz)) := by clear * - cg254raw; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [r44,r51,r15,d18ch0b1,r46,r8,d13ch0b1,d12ch0b0,r39h1b0,d10ch0b0,r34,cg254,d23ch1b0z,d19ch0b1,d17ch1b1,r43,d12b,r16,negz]
                                ·
                                  have cg258raw : 0 ≤ 12 * (a + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + h + m + ((-2:ℤ) * o) + ((-1:ℤ) * u17) + ((-1:ℤ) * zz)) + (7) := by linarith only [r3,r14,r15,r16,r17,d0a,d14a,r43,r46,r47,d17ch1b1,d14ch1b0]
                                  have cg258 : 0 ≤ (a + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + h + m + ((-2:ℤ) * o) + ((-1:ℤ) * u17) + ((-1:ℤ) * zz)) := by clear * - cg258raw; omega
                                  linarith only [r15,cg258,r17,d1ch0b0,r43,r44,r16,d18ch0b1]
                              ·
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                linarith only [r15,r29,r43,d17ch1b1,r27,negz,r47,r46,r34,r26,d7ch1b0,r16,d18ch1b1,r8,d18ch1b0z,r30,r3,r44,d19ch0b1,r51]
                            ·
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              linarith only [r34,r35,r26,d7a,r24,d12b,r13,d19ch1b0z,d5ch0b0,r37h1b0,r16,r46,d13ch0b0,r27,d7ch1b0]
                      ·
                        rcases r39 with r39h0b0 | r39h1b0
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          linarith only [d12ch0b0,d13ch1b0z,r39h0b0,r47]
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          linarith only [r46,r47,d13ch1b0z,d13ch1b1,d12ch0b0,r39h1b0]
                  ·
                    rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                    ·
                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                      linarith only [r17,d10a,d0a,d17ch0b0z,d10ch1b0,r15,d2ch0b0,r12,r9]
                    ·
                      have cg263raw : 0 ≤ 2 * ((-2:ℤ) + a + h + ((-1:ℤ) * o)) + (1) := by linarith only [r11,r15,r46,r47]
                      have cg263 : 0 ≤ ((-2:ℤ) + a + h + ((-1:ℤ) * o)) := by clear * - cg263raw; omega
                      linarith only [d10a,r46,r9,d17ch1b1,r43,d10ch1b0,cg263,r15]
                ·
                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                  ·
                    rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                    ·
                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      linarith only [r46,r6,d9ch0b0,d7a,r16,r26,d19ch0b1,d17ch0b0z,r27,d5ch1b0,r47,d5a,d9b,r51,r15,r14,d7ch1b0,r12,r23,negz,r34,d4ch0b0,r29,r5]
                    ·
                      have cg264raw : 0 ≤ 4 * ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * u17) + ((-1:ℤ) * zz)) + (3) := by linarith only [r14,r15,r16,r43,r46,r47,d17ch1b1]
                      have cg264 : 0 ≤ ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * u17) + ((-1:ℤ) * zz)) := by clear * - cg264raw; omega
                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      linarith only [r16,r30,d5a,r43,r15,r29,d5ch1b0,d7ch1b0,r4,r34,d19ch0b1,r26,cg264,d17ch1b1,r27,negz,r5,r46,r3,r51,r47]
                  ·
                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    linarith only [d7a,d5ch1b0,r24,r15,r4,r35,r27,d19ch1b0z,r16,r46,r12,d4ch0b0,r5,r33,d7ch1b0,r26,r49,r47,r23,r34,r51,r28,r3,negz,d19ch1b1]
              ·
                rcases r37 with r37h0b0 | r37h1b0
                ·
                  have cg266raw : 0 ≤ 36 * ((-1:ℤ) + ((-4:ℤ) * R) + ((-1:ℤ) * e2) + fw + g + (4 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * m) + po + sc + ((-1:ℤ) * sr) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (28) := by linarith only [r3,r8,r9,r12,r15,r16,r26,r27,r28,r29,r30,r32,r36,d12a,r46,r48,d9ch0b0,r37h0b0,d7ch1b0,d12ch1b0]
                  have cg266 : 0 ≤ ((-1:ℤ) + ((-4:ℤ) * R) + ((-1:ℤ) * e2) + fw + g + (4 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * m) + po + sc + ((-1:ℤ) * sr) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg266raw; omega
                  linarith only [r9,r27,r12,r26,r46,r15,r29,r36,d7ch1b0,r8,cg266,r30,r28,r37h0b0,r13,r47,r16,r3]
                ·
                  rcases d5c with d5ch0b0 | d5ch1b0
                  ·
                    rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                    ·
                      rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                      ·
                        rcases d10c with d10ch0b0 | d10ch1b0
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            rcases d6c with d6ch0b0 | d6ch1b0
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  linarith only [negz,r23,r36,r28,r34,d22bz,r26,r27,r15,d18ch0b0z,r47,d20ch0b0,r52,r14,r16,r46,r6,r35,d23ch0b1,r22,r32,d21a,r12,d9ch0b0,r7,d4ch0b0,r48]
                                ·
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [r6,r46,r15,r34,r14,d4ch0b0,d21a,r9,d9ch0b0,r23,r27,r28,r5,d23ch0b1,negz,d20ch1b0,r32,d12ch1b0,r52,d22bz,d12a,r35,r36,r48,r26,r16,r12,r3]
                              ·
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                have cg271raw : 0 ≤ 4 * ((-6:ℤ) + a + g1 + sc + ((-12:ℤ) * u15) + ((-1:ℤ) * u18) + zz) + (3) := by linarith only [d15a,r44,r46,r48,d18ch0b1,d18ch0b0z]
                                have cg271 : 0 ≤ ((-6:ℤ) + a + g1 + sc + ((-12:ℤ) * u15) + ((-1:ℤ) * u18) + zz) := by clear * - cg271raw; omega
                                have cg276raw : 0 ≤ 4016 * ((-1:ℤ) + g1 + ((-8:ℤ) * u15)) + (2008) := by linarith only [d15a,d18ch0b0z]
                                have cg276 : 0 ≤ ((-1:ℤ) + g1 + ((-8:ℤ) * u15)) := by clear * - cg276raw; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r46,r32,r34,d23ch1b0z,r36,cg276,cg271,d9ch0b0,r41,r28,d19ch0b1,negz,r51,r6,r27,r26,r23,d4ch0b0,r16,d18ch0b1,r44]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r12,d18ch0b0z,d4ch0b0,d9ch0b0,r6,r22,r52,r7,d23ch0b1,r23,r48,r34,r47,r35,r28,r14,r36,d20ch0b0,r16,d22bz,r32,r27,r15,r26,d21a,r46,negz]
                                ·
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [r27,d21a,r15,r9,r52,r46,r5,r23,r28,negz,d20ch1b0,d22bz,r32,r48,r36,d12a,r6,r35,r26,r16,d23ch0b1,d12ch1b0,r14,d9ch0b0,r34,r12,d4ch0b0,r3]
                              ·
                                have cg277raw : 0 ≤ 28 * ((-2:ℤ) + ((-1:ℤ) * R) + a + fw + g1 + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + sc + wp + ((-1:ℤ) * yy)) + (4) := by linarith only [r6,r8,r9,r12,r14,r15,r23,r26,r27,r28,r32,r36,d12a,r46,r48,d9ch0b0,d4ch0b0,d12ch1b0]
                                have cg277 : 0 ≤ ((-2:ℤ) + ((-1:ℤ) * R) + a + fw + g1 + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + sc + wp + ((-1:ℤ) * yy)) := by clear * - cg277raw; omega
                                have cg283raw : 0 ≤ 12 * (((-4:ℤ) * R) + ((-1:ℤ) * e2) + fw + (4 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * m) + sc + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) + (8) := by linarith only [r8,r9,r12,r14,r15,r16,r27,r28,r36,d12a,r46,d12ch1b0,cg277]
                                have cg283 : 0 ≤ (((-4:ℤ) * R) + ((-1:ℤ) * e2) + fw + (4 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * m) + sc + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) := by clear * - cg283raw; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have cg284raw : 0 ≤ 70 * (17 + ((-7:ℤ) * R) + a + ((-3:ℤ) * block) + ((-1:ℤ) * e2) + fw + (10 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + sc + (12 * u19) + ((-32:ℤ) * x) + ((-1:ℤ) * yy) + ((-6:ℤ) * zz)) + (68) := by linarith only [r8,r9,r14,r15,r16,r27,r28,r34,r36,r46,negz,cg277,cg283]
                                have cg284 : 0 ≤ (17 + ((-7:ℤ) * R) + a + ((-3:ℤ) * block) + ((-1:ℤ) * e2) + fw + (10 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + sc + (12 * u19) + ((-32:ℤ) * x) + ((-1:ℤ) * yy) + ((-6:ℤ) * zz)) := by clear * - cg284raw; omega
                                have cg289raw : 0 ≤ 21 * (3 + ((-5:ℤ) * R) + (2 * a) + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + (2 * fw) + (6 * g1) + (2 * h) + ((-4:ℤ) * kr) + ((-2:ℤ) * o) + (2 * sc) + (4 * u19) + ((-10:ℤ) * x) + ((-2:ℤ) * yy) + ((-3:ℤ) * zz)) + (19) := by linarith only [r8,r9,r14,r15,r16,r27,r28,r34,r36,r46,cg277,cg283,cg284]
                                have cg289 : 0 ≤ (3 + ((-5:ℤ) * R) + (2 * a) + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + (2 * fw) + (6 * g1) + (2 * h) + ((-4:ℤ) * kr) + ((-2:ℤ) * o) + (2 * sc) + (4 * u19) + ((-10:ℤ) * x) + ((-2:ℤ) * yy) + ((-3:ℤ) * zz)) := by clear * - cg289raw; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                linarith only [cg277,r34,cg283,r36,r16,r28,r15,r27,d18ch0b1,cg289,r44,d23ch1b0z,r9,r51,r8,d19ch0b1,r46]
                          ·
                            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                            linarith only [r27,r26,r34,r46,d19ch1b0z,d5ch0b0,r37h1b0,r24,d7a,d7ch1b0,d12ch1b0,r16,r35,r44,d13ch0b0,d18ch0b1]
                        ·
                          have cg300raw : 0 ≤ 4 * ((-9:ℤ) + ((-2:ℤ) * R) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (2 * g1) + h + (2 * sc) + ((-1:ℤ) * zz)) + (3) := by linarith only [r9,r14,r16,r17,d0a,d12a,r48,d2ch0b0,d12ch1b0]
                          have cg300 : 0 ≤ ((-9:ℤ) + ((-2:ℤ) * R) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (2 * g1) + h + (2 * sc) + ((-1:ℤ) * zz)) := by clear * - cg300raw; omega
                          have cg308raw : 0 ≤ 4 * (1 + ((-1:ℤ) * R) + ((-1:ℤ) * a) + g1 + h + ((-2:ℤ) * m) + ((-1:ℤ) * u0) + u10 + ((-1:ℤ) * zz)) + (2) := by linarith only [r9,r14,d0a,d10a,d12a,d12ch1b0,d10ch1b0]
                          have cg308 : 0 ≤ (1 + ((-1:ℤ) * R) + ((-1:ℤ) * a) + g1 + h + ((-2:ℤ) * m) + ((-1:ℤ) * u0) + u10 + ((-1:ℤ) * zz)) := by clear * - cg308raw; omega
                          linarith only [r36,d18ch0b1,d12ch1b0,r32,r37h1b0,r16,r28,d10a,cg300,cg308,r9,d10ch1b0,r17,r44,d12a,d9ch0b0,d5ch0b0,r46,r24,r27,r26,d2ch0b0]
                      ·
                        rcases d14c with d14ch0b0 | d14ch1b0
                        ·
                          rcases d6c with d6ch0b0 | d6ch1b0
                          ·
                            rcases d11c with d11ch0b0 | d11ch1b0
                            ·
                              have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                              linarith only [r38,d12ch1b0,d11ch0b0,d13ch1b0z]
                            ·
                              rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                              ·
                                rcases r39 with r39h0b0 | r39h1b0
                                ·
                                  rcases d10c with d10ch0b0 | d10ch1b0
                                  ·
                                    linarith only [d11a,d10ch0b0,d11ch1b0,r39h0b0,r46]
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    linarith only [r17,d10ch1b0,d2ch0b0,d10a,d17ch0b0z,r12,r15,d0a,r9]
                                ·
                                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        linarith only [r26,r22,r32,d23ch0b1,r39h1b0,d20ch0b0,r48,d18ch0b0z,negz,r27,d2ch0b0,d12ch1b0,r46,r15,r8,r52,r6,d13ch1b1,r16,r17,d21a,d9ch0b0,r28,d0a,r7,r34,r12,d22bz,r14,r36,r35]
                                      ·
                                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [d1ch0b1,r27,r6,r51,r15,d4ch0b0,r19,r33,d17ch0b0z,d19ch0b1,r46,d23ch1b0z,r14,r12,r34,r23,negz,r47,r16]
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        linarith only [d9ch0b0,r12,r32,r17,r28,r22,r7,r27,d2ch0b0,d23ch0b1,r5,r39h1b0,r36,r52,r35,r16,r46,r34,d12ch1b0,d13ch1b1,d13ch1b0z,r26,negz,d22bz,d20ch1b0,r48,r15,r14,d0a,d21a]
                                      ·
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                        linarith only [d19ch0b1,r19,r46,r12,d1ch0b1,r27,d4ch0b0,r51,r6,r15,r33,d23ch1b0z,r16,r14,negz,r34,r47,d17ch0b0z,r23]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      rcases d20c with d20ch0b0 | d20ch1b0
                                      ·
                                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        linarith only [d21a,d5ch0b0,d19ch1b0z,r46,r48,d18ch0b1,r35,r52,r6,r51,r36,r27,r24,d19ch1b1,d23ch0b1,d20ch0b0,negz,r16,r44,d22bz,r26,d7a,r34,r28,d7ch1b0]
                                      ·
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [r19,r35,d1ch0b1,r23,r47,d20ch1b0,r48,d23ch0b1,r46,d4ch0b0,r33,r6,d21a,d22bz,r27,r12,r28,r14,r15,d17ch0b0z,r5,r16,negz,r36,r34,r52]
                                    ·
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [d7a,r44,r34,r28,d19ch1b0z,d18ch0b1,r35,r27,r36,negz,d23ch1b0z,r51,r37h1b0,d7ch1b0,r48,r16,r26,d19ch1b1,r46,d5ch0b0,r24]
                              ·
                                rcases d10c with d10ch0b0 | d10ch1b0
                                ·
                                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        linarith only [d20ch0b0,r52,r48,r34,r35,d1ch0b1,r28,d23ch0b1,d18ch0b0z,r27,r8,d21a,r15,r47,r6,negz,r36,r46,d22bz,r16,r33,r19,r43,r14,d17ch1b1]
                                      ·
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        linarith only [r34,d23ch1b0z,r51,r8,d12ch1b0,r28,d17ch1b0z,d19ch0b1,negz,d9ch0b0,r26,r32,r16,r27,d13ch1b0z,r36,r14,r46,r48]
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [d23ch0b1,r48,r52,r47,r5,r34,d17ch1b1,d20ch1b0,d22bz,r14,r16,r8,r33,negz,r19,r46,r28,r27,d21a,r36,r43,r15,r35,d1ch0b1]
                                      ·
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        linarith only [r34,d19ch0b1,r44,d13ch1b0z,r48,d18ch0b1,r16,negz,d9ch0b0,r5,r36,r28,d23ch1b0z,r37h1b0,r26,d17ch1b0z,r27,r35,r46,r32,r51,d20a,d20ch1b0,d12ch1b0]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      rcases d20c with d20ch0b0 | d20ch1b0
                                      ·
                                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [d20ch0b0,r34,d19ch1b1,r51,r44,d7a,r28,d18ch0b1,r36,r16,r24,d19ch1b0z,r48,d7ch1b0,r35,r27,r52,d22bz,d23ch0b1,r26,d21a,r6,negz,r46,d5ch0b0]
                                      ·
                                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [r5,d7a,r24,d5ch0b0,r34,r28,d23ch0b1,r35,d19ch1b0z,r16,d20ch1b0,d22bz,d21a,r36,r44,r37h1b0,d17ch1b0z,d7ch1b0,r48,d18ch0b1,r26,r27,negz,r46,r52]
                                    ·
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      linarith only [d19ch1b1,r37h1b0,d7a,r35,r44,d5ch0b0,negz,r16,r48,d18ch0b1,r26,d7ch1b0,r51,d23ch1b0z,d19ch1b0z,r36,r24,r34,r27,r28,r46]
                                ·
                                  linarith only [d11a,d10a,d11ch1b0,r46,d10ch1b0,r47]
                          ·
                            rcases r39 with r39h0b0 | r39h1b0
                            ·
                              rcases d10c with d10ch0b0 | d10ch1b0
                              ·
                                rcases d11c with d11ch0b0 | d11ch1b0
                                ·
                                  have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  linarith only [d12ch1b0,r38,d11ch0b0,d13ch1b0z]
                                ·
                                  linarith only [r39h0b0,d10ch0b0,r46,d11ch1b0,d11a]
                              ·
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                linarith only [r9,r27,r32,d0a,d13ch1b0z,r17,d10ch1b0,r48,r24,d2ch0b0,r26,d12ch1b0,r44,r37h1b0,r46,d10a,d18ch0b1,r28,d5ch0b0,r36,d9ch0b0]
                            ·
                              rcases d10c with d10ch0b0 | d10ch1b0
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  rcases d11c with d11ch0b0 | d11ch1b0
                                  ·
                                    have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                    linarith only [r38,d12ch1b0,d11ch0b0,d13ch1b0z]
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        linarith only [d20ch0b0,d21a,r32,r19,d12ch1b0,r46,d23ch0b1,r27,r48,d22bz,r14,r6,r28,r34,d7ch1b0,r36,r16,negz,r30,r33,r52,d9ch0b0,d1ch0b1,d13ch1b0z,r35,r29]
                                      ·
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [r23,r27,r16,r32,r6,r34,d13ch1b0z,r14,r46,r36,d12ch1b0,r28,r48,r51,d9ch0b0,d4ch0b0,d23ch1b0z,r26,negz,d19ch0b1]
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        linarith only [r23,r16,d13ch1b0z,r46,r28,r6,d4ch0b0,negz,r34,r52,r47,r36,r48,r12,d22bz,r5,r14,d21a,r27,r32,d9ch0b0,r35,r15,d20ch1b0,d23ch0b1,r26,d12ch1b0]
                                      ·
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [r16,d4ch0b0,r26,r48,r27,d9ch0b0,d12ch1b0,r14,d19ch0b1,d23ch1b0z,r36,r34,r51,r46,d13ch1b0z,r28,r23,r32,negz,r6]
                                ·
                                  rcases d11c with d11ch0b0 | d11ch1b0
                                  ·
                                    have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                    linarith only [d13ch1b0z,r38,d11ch0b0,d12ch1b0]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      rcases d20c with d20ch0b0 | d20ch1b0
                                      ·
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                        linarith only [r26,r48,r46,d22bz,negz,r16,d7ch1b0,r34,r24,r27,d18ch0b1,r35,d21a,r51,r28,r52,r44,d5ch0b0,r36,d20ch0b0,d19ch1b0z,d19ch1b1,r6,d23ch0b1,d7a]
                                      ·
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                        linarith only [r37h1b0,d23ch0b1,d13ch1b1,r39h1b0,d5ch0b0,d20ch1b0,r15,d0a,r5,r46,d7ch1b0,r26,r17,r44,r48,r12,r52,d7a,r16,r35,r34,r27,r24,r36,r28,d22bz,d12ch1b0,d21a,d2ch0b0,d18ch0b1,negz,d19ch1b0z]
                                    ·
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [negz,d19ch1b0z,d7ch1b0,r35,r24,d7a,d18ch0b1,r27,r44,r28,r34,d23ch1b0z,r48,r37h1b0,r36,r16,r51,r46,d5ch0b0,d19ch1b1,r26]
                              ·
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                linarith only [d10a,r28,d18ch0b1,d13ch1b0z,r48,r24,r36,r44,r37h1b0,d10ch1b0,d12ch1b0,r27,d9ch0b0,d0a,r9,d2ch0b0,r26,r32,d5ch0b0,r17,r46]
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          linarith only [r24,d9ch0b0,d18ch0b1,r37h1b0,d5ch0b0,r17,r32,d14ch1b0,d0a,r46,d12ch1b0,r36,r27,d1ch0b0,r28,r48,r26,d13ch1b0z,r44,d14a]
                    ·
                      have cg314raw : 0 ≤ 56 * ((-2:ℤ) + ((-2:ℤ) * R) + a + fw + g + g1 + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + po + sc + ((-1:ℤ) * sr) + ((-1:ℤ) * yy) + zz) + (31) := by linarith only [r3,r8,r9,r12,r13,r15,r26,r27,r28,r29,d7a,d9b,r36,d12a,r46,r48,d9ch0b0,d7ch1b0,d12ch1b0]
                      have cg314 : 0 ≤ ((-2:ℤ) + ((-2:ℤ) * R) + a + fw + g + g1 + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + po + sc + ((-1:ℤ) * sr) + ((-1:ℤ) * yy) + zz) := by clear * - cg314raw; omega
                      have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                      linarith only [d7ch1b0,d12ch1b0,r29,r28,r27,cg314,r46,d7a,r8,d18ch1b0z,r36,r12,r9,d9ch0b0,r15,d12a,d18ch1b1,r26,d9b,r44,r3]
                  ·
                    have cg319raw : 0 ≤ 2 * (((-2:ℤ) * R) + (2 * g1) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * yy)) + (1) := by linarith only [r12,r13,r15,d12a,d12ch1b0]
                    have cg319 : 0 ≤ (((-2:ℤ) * R) + (2 * g1) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * yy)) := by clear * - cg319raw; omega
                    have cg321raw : 0 ≤ 16 * ((-6:ℤ) + ((-4:ℤ) * R) + fw + g + (3 * g1) + h + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + po + (2 * sc) + ((-1:ℤ) * u7) + ((-1:ℤ) * u9) + ((-1:ℤ) * yy) + zd) + (8) := by linarith only [r5,r9,r12,r15,d5a,r24,r26,r27,r28,r29,d7a,r30,d9b,r32,d5ch1b0,r36,d12a,r46,r48,r37h1b0,d12ch1b0,cg319]
                    have cg321 : 0 ≤ ((-6:ℤ) + ((-4:ℤ) * R) + fw + g + (3 * g1) + h + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + po + (2 * sc) + ((-1:ℤ) * u7) + ((-1:ℤ) * u9) + ((-1:ℤ) * yy) + zd) := by clear * - cg321raw; omega
                    have cg324raw : 0 ≤ 5 * ((-4:ℤ) + ((-3:ℤ) * R) + a + fw + g + g1 + h + ((-1:ℤ) * o) + (2 * po) + sc + ((-2:ℤ) * u7) + ((-1:ℤ) * u9) + ((-1:ℤ) * yy) + zd) + (4) := by linarith only [r5,r9,r15,d5a,r24,r26,r27,r28,r29,d7a,r30,d9b,r32,d5ch1b0,r36,r46,r37h1b0,cg321]
                    have cg324 : 0 ≤ ((-4:ℤ) + ((-3:ℤ) * R) + a + fw + g + g1 + h + ((-1:ℤ) * o) + (2 * po) + sc + ((-2:ℤ) * u7) + ((-1:ℤ) * u9) + ((-1:ℤ) * yy) + zd) := by clear * - cg324raw; omega
                    linarith only [r17,r5,r27,d2ch0b0,cg324,d7ch1b0,cg319,d5a,r12,d9ch0b0,r15,r37h1b0,r24,r28,d9b,r26,d0a,r29,d5ch1b0,r9,r36,r46,r30]
            ·
              rcases d12c with d12ch0b0 | d12ch1b0
              ·
                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                ·
                  rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                  ·
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                    linarith only [r14,r19,d19ch0b1,r16,r5,r47,r46,negz,r23,r12,d18ch0b0z,r27,r15,d1ch0b1,r51,r34,r33,d4ch1b0]
                  ·
                    have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    linarith only [r51,r12,r34,d9ch0b0,d18ch1b1,r15,d18ch1b0z,r16,d9b,r46,negz,r28,r48,d19ch0b1,r47,r36,r44,r29,r8]
                ·
                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  linarith only [r27,d19ch1b0z,d7a,r28,r16,r4,d4ch1b0,d7ch1b0,r12,r23,r34,negz,r5,r46,r49,d19ch1b1,r15,r33,r35,r26,r51,r47,r3]
              ·
                rcases r37 with r37h0b0 | r37h1b0
                ·
                  have cg325raw : 0 ≤ 36 * ((-1:ℤ) + ((-4:ℤ) * R) + ((-1:ℤ) * e2) + fw + g + (4 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * m) + po + sc + ((-1:ℤ) * sr) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (28) := by linarith only [r3,r8,r9,r12,r15,r16,r26,r27,r28,r29,d7a,d9b,r36,d12a,r46,r48,d12ch1b0,d9ch0b0,r37h0b0,d7ch1b0]
                  have cg325 : 0 ≤ ((-1:ℤ) + ((-4:ℤ) * R) + ((-1:ℤ) * e2) + fw + g + (4 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * m) + po + sc + ((-1:ℤ) * sr) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg325raw; omega
                  linarith only [r48,r29,cg325,r9,r16,r27,d9b,d9ch0b0,r13,r15,r8,r26,d7a,r28,r36,r37h0b0,r46,d7ch1b0,r3]
                ·
                  have cg329raw : 0 ≤ 4 * ((-5:ℤ) + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + g1 + h + ((-1:ℤ) * o) + sc + ((-1:ℤ) * yy)) + (2) := by linarith only [r9,r12,r13,r15,r16,d12a,r46,r48,d12ch1b0]
                  have cg329 : 0 ≤ ((-5:ℤ) + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + g1 + h + ((-1:ℤ) * o) + sc + ((-1:ℤ) * yy)) := by clear * - cg329raw; omega
                  have cg338raw : 0 ≤ 16 * ((-2:ℤ) + ((-5:ℤ) * R) + a + ((-1:ℤ) * e2) + fw + g + (4 * g1) + (2 * h) + ((-2:ℤ) * kr) + ((-1:ℤ) * m) + ((-1:ℤ) * o) + po + sc + ((-1:ℤ) * sr) + ((-2:ℤ) * yy) + zd + ((-1:ℤ) * zz)) + (11) := by linarith only [r5,r9,r12,r13,r15,r16,d4a,r23,r26,r27,r28,r29,r30,d9b,r36,d12a,r46,d12ch1b0,d9ch0b0,r37h1b0,d4ch1b0,d7ch1b0,cg329]
                  have cg338 : 0 ≤ ((-2:ℤ) + ((-5:ℤ) * R) + a + ((-1:ℤ) * e2) + fw + g + (4 * g1) + (2 * h) + ((-2:ℤ) * kr) + ((-1:ℤ) * m) + ((-1:ℤ) * o) + po + sc + ((-1:ℤ) * sr) + ((-2:ℤ) * yy) + zd + ((-1:ℤ) * zz)) := by clear * - cg338raw; omega
                  have cg339raw : 0 ≤ 16 * (((-2:ℤ) * R) + (2 * g1) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * yy)) + (8) := by linarith only [r12,r13,r15,d12a,d12ch1b0]
                  have cg339 : 0 ≤ (((-2:ℤ) * R) + (2 * g1) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * yy)) := by clear * - cg339raw; omega
                  have cg341raw : 0 ≤ 2 * (m + ((-1:ℤ) * u0)) + (1) := by linarith only [r9,d0a]
                  have cg341 : 0 ≤ (m + ((-1:ℤ) * u0)) := by clear * - cg341raw; omega
                  linarith only [r36,d4ch1b0,r15,d4a,r26,r16,r12,cg338,d9ch0b0,r17,d9b,r37h1b0,r23,r28,r30,cg341,r27,r46,d2ch0b0,cg329,r9,cg339,d7ch1b0,r5,r29]
          ·
            rcases d10c with d10ch0b0 | d10ch1b0
            ·
              rcases d12c with d12ch0b0 | d12ch1b0
              ·
                rcases d4c with d4ch0b0 | d4ch1b0
                ·
                  rcases d5c with d5ch0b0 | d5ch1b0
                  ·
                    rcases d6c with d6ch0b0 | d6ch1b0
                    ·
                      rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                      ·
                        rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                linarith only [r26,d19ch0b1,d20ch0b0,r28,d0bz,r17,r27,d4ch0b0,r47,r36,d23ch0b1,d7ch1b0,r16,r34,d7a,r23,r51,r46,d2ch1b0z,r14,r9,r52,d12ch0b0,d21a,negz,r35,d22bz,r6,d12b]
                              ·
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                linarith only [d0bz,r23,r51,r47,d4ch0b0,r34,d2ch1b0z,r17,d12ch0b0,d19ch0b1,r46,r6,negz,r9,r16,d12b,d23ch1b0z,r14]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                linarith only [r16,r14,d4ch0b0,r46,r26,r12,d0bz,d12b,d7ch1b0,r36,d22bz,r17,d21a,d7a,negz,r9,d12ch0b0,r6,r35,r47,r5,r27,d2ch1b0z,r34,d23ch0b1,r23,r15,r52,d20ch1b0,r28]
                              ·
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                linarith only [r16,r17,d23ch1b0z,d19ch0b1,d12ch0b0,r51,r23,d4ch0b0,r34,d0bz,r6,negz,r14,d12b,r9,d2ch1b0z,r46,r47]
                          ·
                            rcases r37 with r37h0b0 | r37h1b0
                            ·
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              linarith only [d18ch0b0z,r37h0b0]
                            ·
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              linarith only [d13ch0b0,r24,d5ch0b0,r46,r16,r27,d19ch1b0z,d18ch0b1,d12b,d7a,r44,d7ch1b0,r35,r34,r26,r37h1b0]
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            linarith only [d4ch0b0,r16,r44,d7ch1b0,r29,d18ch1b0z,d0bz,r6,r47,negz,r46,d19ch0b1,r9,r34,r51,r23,r17,r27,d18ch1b1,r30,r26,d2ch1b0z]
                          ·
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [d18ch1b0z,r16,r23,r35,r47,d2ch1b0z,r26,d0bz,r46,r34,r30,r29,r9,d7ch1b0,d19ch1b1,negz,r27,r13,d4ch0b0,r51,d7a,r17,r6]
                      ·
                        rcases r39 with r39h0b0 | r39h1b0
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          linarith only [r47,d12ch0b0,d13ch1b0z,r39h0b0]
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          linarith only [d13ch1b0z,d13ch1b1,r46,d12ch0b0,r39h1b0,r47]
                    ·
                      rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                      ·
                        rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                linarith only [r35,d12ch0b0,d2ch1b0z,r34,d21a,r47,d20ch0b0,r28,r46,d7ch1b0,r27,d19ch0b1,r23,r14,r36,r6,d4ch0b0,d22bz,negz,d23ch0b1,r52,r26,r51,d12b,d0bz,d7a,r16,r17,r9]
                              ·
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                linarith only [d12b,r6,r23,d12ch0b0,d2ch1b0z,r46,r34,r16,d4ch0b0,r14,r51,d19ch0b1,r9,r47,d0bz,negz,d23ch1b0z,r17]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                linarith only [d12b,r14,r36,r26,r5,r6,r17,negz,r46,d12ch0b0,r47,d22bz,r27,d7a,r15,r35,d20ch1b0,d4ch0b0,d0bz,d23ch0b1,r28,r9,r16,r52,d7ch1b0,d2ch1b0z,r12,r34,r23,d21a]
                              ·
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                linarith only [d19ch0b1,r9,r17,d12b,r47,d12ch0b0,d2ch1b0z,negz,r51,r14,d4ch0b0,r16,r34,r23,d23ch1b0z,r6,d0bz,r46]
                          ·
                            rcases r37 with r37h0b0 | r37h1b0
                            ·
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              linarith only [r37h0b0,d18ch0b0z]
                            ·
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              linarith only [d13ch0b0,d12b,r16,r44,d19ch1b0z,r37h1b0,d5ch0b0,r26,d18ch0b1,d7a,r46,r24,r35,r34,r27,d7ch1b0]
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            linarith only [r47,d18ch1b1,r30,r9,r46,d18ch1b0z,r29,d0bz,negz,r16,r51,r26,d2ch1b0z,r23,r34,r27,d19ch0b1,r44,d7ch1b0,r17,d4ch0b0,r6]
                          ·
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            linarith only [d7ch1b0,r9,d18ch1b0z,r17,r29,r27,r46,d0bz,r30,r16,r51,negz,d19ch1b1,d2ch1b0z,r23,r13,d7a,r6,r35,r34,r26,r47,d4ch0b0]
                      ·
                        rcases r39 with r39h0b0 | r39h1b0
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          linarith only [d12ch0b0,r39h0b0,d13ch1b0z,r47]
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          linarith only [r39h1b0,r46,r47,d13ch1b1,d13ch1b0z,d12ch0b0]
                  ·
                    rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                    ·
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                      linarith only [d0bz,r14,r47,d4ch0b0,d12ch0b0,r46,r15,r34,r17,r51,d19ch0b1,r9,r23,r5,negz,d2ch1b0z,r6,r16,d5ch1b0,d12b,d5a,r12]
                    ·
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      linarith only [d5ch1b0,d0bz,r12,r28,r16,d12ch0b0,d2ch1b0z,d7ch1b0,r6,d12b,r47,r15,d19ch1b1,r14,d7a,d4ch0b0,r5,r46,r26,d5a,r18,r34,r51,r35,negz,r23,r17,r27]
                ·
                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                  ·
                    rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                    ·
                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                      linarith only [r47,d19ch0b1,r12,negz,r19,r5,r14,r34,d1ch0b1,r33,r16,d4ch1b0,d18ch0b0z,r27,r15,r51,r46,r23]
                    ·
                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      linarith only [d7ch1b0,r34,negz,r16,r30,r12,r29,r47,r27,r9,d18ch1b0z,r46,r26,d2ch1b0z,d0bz,r15,r8,d18ch1b1,r17,r51,r44,d19ch0b1]
                  ·
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                    linarith only [d0bz,r47,r29,r26,d4ch1b0,negz,d7a,r9,d7ch1b0,d2ch1b0z,r17,r5,r34,r35,r51,r23,r30,r46,r12,d19ch1b1,r16,r27,r13,r15]
              ·
                rcases d4c with d4ch0b0 | d4ch1b0
                ·
                  rcases d5c with d5ch0b0 | d5ch1b0
                  ·
                    rcases d6c with d6ch0b0 | d6ch1b0
                    ·
                      rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                          ·
                            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [r27,d7ch1b0,r19,r30,r15,d23ch0b1,r35,d1ch0b1,r14,d20ch0b0,d22bz,d21a,r34,r46,r29,r6,r16,d4ch0b0,r28,negz,d7a,r12,r26,r33,r47,d17ch0b0z,r36,r52,r23]
                              ·
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r28,r5,d22bz,r36,r52,r14,r34,d21a,r19,r27,d4ch0b0,r46,d20ch1b0,d17ch0b0z,r15,r12,r6,negz,d23ch0b1,r23,d7ch1b0,r16,r47,r26,d1ch0b1,d7a,r33,r35]
                            ·
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                              linarith only [r33,r23,r16,d1ch0b1,r51,r12,d17ch0b0z,r19,r27,r47,negz,d19ch0b1,d23ch1b0z,r15,r14,r6,r34,d4ch0b0,r46]
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            linarith only [r15,r9,r17,d0bz,r11,d17ch1b0z,d2ch1b0z,r46,r47]
                        ·
                          rcases r37 with r37h0b0 | r37h1b0
                          ·
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            linarith only [d12a,r27,r46,r47,d2ch1b0z,d7ch1b0,d12ch1b0,r29,d4ch0b0,r23,r26,r9,r17,r13,r37h0b0,d0bz,r6,r30]
                          ·
                            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                            linarith only [d12ch1b0,r13,r34,r37h1b0,r46,d19ch1b0z,r26,r35,d13ch0b0,d7a,d7ch1b0,r16,r24,d5ch0b0,r27]
                      ·
                        rcases r37 with r37h0b0 | r37h1b0
                        ·
                          have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          linarith only [r23,r30,r29,r6,d7ch1b0,r13,r9,d2ch1b0z,d13ch1b0z,d4ch0b0,r26,d12ch1b0,r37h0b0,r27,d0bz,r17,r46,r47]
                        ·
                          rcases d11c with d11ch0b0 | d11ch1b0
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [r38,d12ch1b0,d11ch0b0,d13ch1b0z]
                          ·
                            rcases r39 with r39h0b0 | r39h1b0
                            ·
                              have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                              linarith only [r46,d13ch1b0z,r39h0b0,d12ch1b0,d10ch0b0,d11ch1b0,r38]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d14c with d14ch0b0 | d14ch1b0
                                ·
                                  rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                        linarith only [d7ch1b0,r23,r16,d21a,r27,r17,d10ch0b0,d0bz,d7a,d23ch0b1,d4ch0b0,r34,r19,r6,r46,r38,r36,d20ch0b0,r4,r14,negz,r35,r47,d22bz,r52,d11ch1b0,r26,r33,d1ch0b1,r28,d2ch1b0z]
                                      ·
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [d11ch1b0,d4ch0b0,r38,d10ch0b0,d13ch1b0z,d12ch1b0,d19ch0b1,r51,d2ch1b0z,r17,d23ch1b0z,r14,d0bz,r46,r34,r16,r47,r23,negz,r6]
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                        linarith only [r47,d22bz,r46,r38,d11ch1b0,d13ch1b0z,d0bz,r14,d23ch0b1,negz,r36,r15,d4ch0b0,d2ch1b0z,r28,r18,r5,r35,r6,d20ch1b0,r16,r23,r52,d10ch0b0,r17,d12ch1b0,d21a,r34,r12]
                                      ·
                                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        linarith only [d11ch1b0,r14,r16,r23,negz,r47,d0bz,d2ch1b0z,r6,r51,d4ch0b0,r17,r34,d12ch1b0,d19ch0b1,d23ch1b0z,r38,r46,d13ch1b0z,d10ch0b0]
                                  ·
                                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                    have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    linarith only [r9,d2ch1b0z,r17,d17ch1b0z,r15,r47,d0bz,r46,r11]
                                ·
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  linarith only [d14a,d2ch1b0z,d0a,d1ch0b0,d14ch1b0,r47]
                              ·
                                rcases d14c with d14ch0b0 | d14ch1b0
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [d20ch0b0,d9ch0b0,r33,r23,r52,r14,r35,r6,r9,r48,r17,negz,r29,d0bz,d2ch1b0z,r26,d21a,d9b,r27,d23ch0b1,r16,d4ch0b0,r47,r32,r19,r34,d22bz,d1ch0b1]
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [r23,d21a,r27,r15,d0bz,negz,r47,r48,r34,r12,d7a,r19,r16,d1ch0b1,r38,r6,d7ch1b0,r35,d2ch1b0z,d22bz,r5,d4ch0b0,d23ch0b1,r33,d11ch1b0,r52,r14,r17,r26,d20ch1b0,d10ch0b0]
                                  ·
                                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [r46,d10ch0b0,d7ch1b0,r27,r24,d19ch1b1,r38,d5ch0b0,r48,d2ch1b0z,r47,r34,r35,r36,r28,r13,d0bz,negz,r16,r37h1b0,r17,r26,d23ch1b0z,r51,d7a,d11ch1b0]
                                ·
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  linarith only [d2ch1b0z,d0a,d1ch0b0,d14a,d14ch1b0,r47]
                    ·
                      rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                              linarith only [r34,r6,d21a,r47,r28,r36,r23,d22bz,r19,r33,r26,r30,negz,d20ch0b0,r27,d0bz,d7ch1b0,r16,r9,r29,r17,d7a,d4ch0b0,d2ch1b0z,r14,r35,d1ch0b1,d23ch0b1,r52,r46]
                            ·
                              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              linarith only [r16,r17,d20ch1b0,r9,d1ch0b1,r33,r47,d2ch1b0z,d0bz,d23ch0b1,r28,r26,r15,r12,d7ch1b0,r36,r52,r34,negz,d4ch0b0,r5,r27,r35,r14,d7a,r23,d22bz,r46,r6,d21a,r19]
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r16,r17,d0bz,r9,r34,r51,r19,d19ch0b1,r6,r47,r14,d23ch1b0z,r23,d2ch1b0z,negz,r33,d1ch0b1,r27,d4ch0b0]
                        ·
                          rcases r37 with r37h0b0 | r37h1b0
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            linarith only [r30,r26,d0bz,d4ch0b0,d2ch1b0z,d12ch1b0,r9,r23,r29,r37h0b0,d7ch1b0,r17,r46,r13,r6,r47,d12a,r27]
                          ·
                            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                            linarith only [r46,d12ch1b0,r13,d7a,r16,r35,d7ch1b0,d5ch0b0,r26,r34,d19ch1b0z,r37h1b0,d13ch0b0,r27,r24]
                      ·
                        rcases d11c with d11ch0b0 | d11ch1b0
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          linarith only [d12ch1b0,d13ch1b0z,r38,d11ch0b0]
                        ·
                          rcases d14c with d14ch0b0 | d14ch1b0
                          ·
                            rcases r37 with r37h0b0 | r37h1b0
                            ·
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                              linarith only [r38,r37h0b0,d10ch0b0,r40,r13,d12ch1b0,d0bz,d13ch1b0z,d14ch0b0,d11ch1b0,r46]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    linarith only [d22bz,r6,d7ch1b0,d23ch0b1,r36,r35,d20ch0b0,d7a,d11ch1b0,r33,r28,r34,r52,d4ch0b0,r14,d10ch0b0,d2ch1b0z,r17,r46,r27,r47,r4,negz,d1ch0b1,r26,d0bz,r19,r16,r23,d21a,r38]
                                  ·
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [negz,d11ch1b0,r47,r17,r16,d10ch0b0,r34,r14,r23,d19ch0b1,d2ch1b0z,r6,d0bz,d13ch1b0z,d12ch1b0,r51,r46,r38,d4ch0b0,d23ch1b0z]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                    linarith only [r15,d0bz,d4ch0b0,r23,d20ch1b0,negz,d11ch1b0,r34,r18,d12ch1b0,d13ch1b0z,r38,r35,r16,r17,r6,r5,d22bz,r36,r46,d21a,r28,d10ch0b0,d23ch0b1,r52,d2ch1b0z,r14,r47,r12]
                                  ·
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                    linarith only [r47,d23ch1b0z,r34,negz,r51,d4ch0b0,d10ch0b0,r16,d2ch1b0z,d19ch0b1,r23,r17,r14,d11ch1b0,r38,r6,d0bz,d13ch1b0z,d12ch1b0,r46]
                              ·
                                rcases r39 with r39h0b0 | r39h1b0
                                ·
                                  have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  linarith only [r46,d10ch0b0,r38,d13ch1b0z,d11ch1b0,d12ch1b0,r39h0b0]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [d4ch0b0,r52,d22bz,r16,r32,d21a,negz,r27,r35,r29,r14,r9,r6,d23ch0b1,r26,r19,d9b,r17,d9ch0b0,r23,d1ch0b1,d2ch1b0z,r48,r33,r47,d20ch0b0,r34,d0bz]
                                    ·
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [r17,r34,d1ch0b1,r15,r16,d23ch0b1,r48,d11ch1b0,r27,d7a,r52,r12,r35,d2ch1b0z,r38,d4ch0b0,r33,d7ch1b0,r26,r23,d22bz,d20ch1b0,r14,r5,r47,d21a,r6,negz,d10ch0b0,r19,d0bz]
                                  ·
                                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d11ch1b0,d5ch0b0,r16,d2ch1b0z,r34,d10ch0b0,d7ch1b0,r17,r35,r51,r36,r47,r27,r48,r24,r26,r13,r46,d23ch1b0z,d0bz,r37h1b0,d7a,r38,negz,d19ch1b1,r28]
                          ·
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            linarith only [d2ch1b0z,d14ch1b0,d0a,r47,d14a,d1ch0b0]
                  ·
                    rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                    ·
                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      linarith only [d2ch1b0z,r47,r5,r6,r15,r9,r26,d19ch0b1,r46,r27,r12,r51,negz,d5a,r29,r17,d4ch0b0,r14,r30,r16,r23,d5ch1b0,d7ch1b0,r34,d0bz]
                    ·
                      have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      linarith only [r5,r30,r47,r9,d7ch1b0,r26,r12,d5a,r29,r15,d5ch1b0,r16,r17,negz,r13,d7a,d19ch1b1,d2ch1b0z,r27,d0bz,r46,r51,r34,r35]
                ·
                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                  ·
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                    linarith only [r17,d0bz,d12ch1b0,d19ch0b1,r9,d4ch1b0,r16,r26,r12,r29,negz,r46,r15,r14,r34,d2ch1b0z,r51,r30,r47,r5,r23,r27,d12a,d7ch1b0]
                  ·
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    linarith only [r29,r15,negz,r9,d2ch1b0z,r46,r34,r47,r13,r16,d19ch1b1,r27,r51,r17,r5,r26,d7ch1b0,r23,r12,d7a,d0bz,r30,d4ch1b0,r35]
            ·
              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
              ·
                rcases d4c with d4ch0b0 | d4ch1b0
                ·
                  rcases d11c with d11ch0b0 | d11ch1b0
                  ·
                    rcases d5c with d5ch0b0 | d5ch1b0
                    ·
                      rcases d6c with d6ch0b0 | d6ch1b0
                      ·
                        rcases d12c with d12ch0b0 | d12ch1b0
                        ·
                          rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [d12b,r34,negz,r6,d7a,d20ch0b0,r46,d2ch1b0z,r28,d4ch0b0,r26,r14,d21a,r51,r23,r35,d19ch0b1,r16,r52,d7ch1b0,d0bz,r9,d22bz,d23ch0b1,d12ch0b0,r47,r27,r17,r36]
                                ·
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  linarith only [r14,negz,r6,d12ch0b0,d23ch1b0z,r23,r46,r16,d12b,r17,r9,d19ch0b1,r47,r51,r34,d4ch0b0,d0bz,d2ch1b0z]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d7ch1b0,r52,d20ch1b0,r16,d7a,r34,r35,d12ch0b0,r23,d23ch0b1,d22bz,r36,r28,r9,d2ch1b0z,d12b,r17,r47,r6,d21a,r46,r12,d0bz,r14,r26,d4ch0b0,r27,r5,r15,negz]
                                ·
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  linarith only [r17,r51,d23ch1b0z,d4ch0b0,r34,d12ch0b0,r14,d12b,d0bz,r6,r47,negz,d19ch0b1,r46,r23,d2ch1b0z,r16,r9]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                linarith only [d18ch0b0z,r37h0b0]
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [r27,d10ch1b0,d12b,r47,d5ch0b0,d19ch1b0z,r37h1b0,d18ch0b1,d10a,r34,r46,r35,d7ch1b0,r24,r44,d12ch0b0,r16,r26,d7a]
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [d10a,d13ch1b0z,d12ch0b0,d10ch1b0,r47,r46]
                        ·
                          rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [d21a,r35,d20ch0b0,r26,r6,r46,r27,r51,d12b,d4ch0b0,r23,r36,r34,d13ch0b0,d2ch1b0z,d22bz,d7a,negz,r14,r16,d19ch0b1,d0bz,r47,r52,r17,r9,d7ch1b0,r28,d23ch0b1]
                                ·
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r35,r17,r5,d20ch1b0,d23ch0b1,d2ch1b0z,d21a,r28,d7ch1b0,r26,d12b,r34,r47,r46,r52,r15,r6,r27,d0bz,r12,d22bz,r14,negz,r36,r23,d13ch0b0,d4ch0b0,d7a,r9,r16]
                              ·
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                linarith only [r9,negz,r6,d0bz,r23,r17,d2ch1b0z,d19ch0b1,r34,r51,r46,r14,d23ch1b0z,d4ch0b0,r47,d12b,r16,d13ch0b0]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                linarith only [r37h0b0,d18ch0b0z]
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [r38,r46,d11ch0b0,d5ch0b0,r35,r26,d18ch0b1,r37h1b0,r24,r34,d19ch1b0z,d7a,r27,r44,r16,d7ch1b0]
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [d11ch0b0,d12ch1b0,d13ch1b0z,r38]
                      ·
                        rcases d12c with d12ch0b0 | d12ch1b0
                        ·
                          rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [d7a,r27,r35,d0bz,r26,d21a,r34,r16,negz,r51,d2ch1b0z,r9,r28,d23ch0b1,r36,r47,d19ch0b1,d12b,r23,d4ch0b0,r17,r6,r14,r52,d20ch0b0,d22bz,r46,d7ch1b0,d12ch0b0]
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  linarith only [d0bz,r46,d12b,r23,negz,r47,r51,d2ch1b0z,d4ch0b0,r34,d19ch0b1,r17,d23ch1b0z,r14,r9,r16,d12ch0b0,r6]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [r27,d20ch1b0,d23ch0b1,r34,d12b,r9,d2ch1b0z,r46,negz,r52,r17,r35,d0bz,r23,r14,r47,r15,r26,d21a,d4ch0b0,d22bz,r12,r6,d12ch0b0,d7a,r5,r16,d7ch1b0,r28,r36]
                                ·
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [r17,r46,r14,r47,r51,d12b,d2ch1b0z,d23ch1b0z,negz,d4ch0b0,r34,d0bz,d19ch0b1,r23,d12ch0b0,r6,r9,r16]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                linarith only [d18ch0b0z,r37h0b0]
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [d10ch1b0,d10a,r26,r47,d7ch1b0,r35,d7a,d12ch0b0,r34,r37h1b0,r16,d12b,d5ch0b0,r24,r27,d18ch0b1,r44,d19ch1b0z,r46]
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [r47,r46,d10a,d10ch1b0,d13ch1b0z,d12ch0b0]
                        ·
                          rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  linarith only [r9,r23,r52,r26,d13ch0b0,r51,r35,r28,r17,d20ch0b0,d12b,r34,negz,d0bz,r27,r16,d22bz,d21a,r36,r46,r47,d19ch0b1,d2ch1b0z,r14,d4ch0b0,d7a,r6,d23ch0b1,d7ch1b0]
                                ·
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  linarith only [r14,r46,negz,r52,d13ch0b0,r16,d0bz,d7ch1b0,d12b,r47,r26,r23,r35,d7a,r12,d22bz,d2ch1b0z,r36,r15,r34,r5,d20ch1b0,d21a,r28,r6,d4ch0b0,r27,r17,d23ch0b1,r9]
                              ·
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                linarith only [r47,r9,r34,d0bz,negz,r17,r51,r14,d19ch0b1,d2ch1b0z,r16,d23ch1b0z,r6,r23,r46,d4ch0b0,d13ch0b0,d12b]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                linarith only [d18ch0b0z,r37h0b0]
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [d11ch0b0,r16,r24,r34,d5ch0b0,d19ch1b0z,r26,r27,r37h1b0,r35,d7a,r44,r38,r46,d18ch0b1,d7ch1b0]
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [d11ch0b0,d13ch1b0z,r38,d12ch1b0]
                    ·
                      rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                      ·
                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                        linarith only [r27,d5a,r29,r23,r26,r34,r30,negz,r9,r12,d7ch1b0,d5ch1b0,r16,r47,r6,r46,d2ch1b0z,d0bz,d19ch0b1,r17,r51,d4ch0b0,r15,r5,r14]
                      ·
                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                        have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        linarith only [d5ch1b0,r27,r34,d7a,d5a,r35,r16,r26,d7ch1b0,r15,d0bz,r30,r44,r5,r29,r12,d2ch1b0z,d18ch0b1,r51,d19ch1b1,r9,r46,r17,negz,r47]
                  ·
                    linarith only [r46,d10ch1b0,r47,d10a,d11ch1b0,d11a]
                ·
                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                  ·
                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    linarith only [r12,r14,r23,d18ch0b0z,r15,r34,d0bz,d19ch0b1,r27,d4ch1b0,r29,d2ch1b0z,r47,r26,r5,r17,r30,r46,r9,r51,d7ch1b0,r16,negz]
                  ·
                    have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                    linarith only [r34,r30,r47,r29,r9,r35,d4ch1b0,r27,d19ch1b1,r23,d7ch1b0,r12,negz,r15,r5,d18ch0b1,r26,d0bz,r16,d7a,r46,r17,r51,d2ch1b0z,r44]
              ·
                have cg347raw : 0 ≤ 4 * ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy)) + (2) := by linarith only [r12,r13,r15,r16,r46,r47]
                have cg347 : 0 ≤ ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy)) := by clear * - cg347raw; omega
                linarith only [r15,d18ch1b1,d10a,cg347,r46,d10ch1b0,r44,r16,r9,r11]
        ·
          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
          ·
            rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
            ·
              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
              ·
                rcases d4c with d4ch0b0 | d4ch1b0
                ·
                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                  linarith only [d9ch1b0,d1ch0b1,d19ch0b1,r32,r34,r46,d4ch0b0,r27,r33,r29,r19,r6,negz,d17ch0b0z,r12,r15,r16,r26,r23,r51,r14,r47]
                ·
                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                  linarith only [r47,r27,negz,r51,r16,d18ch0b0z,d7ch1b0,r34,r5,r46,r12,d19ch0b1,r26,d17ch0b0z,r15,r29,r30,d4ch1b0,r14,r23]
              ·
                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                linarith only [d7ch1b0,r47,negz,r34,d18ch1b1,r8,r29,d17ch0b0z,d19ch0b1,r15,r44,r27,r12,r26,r46,r30,d18ch1b0z,r51,r16]
            ·
              have cg349raw : 0 ≤ 2 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r19,r33,d1ch0b1]
              have cg349 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) := by clear * - cg349raw; omega
              have cg350raw : 0 ≤ 128 * ((-2:ℤ) + a + h + ((-1:ℤ) * o) + ((-1:ℤ) * u17)) + (64) := by linarith only [r15,r43,r46,r47,d17ch1b1]
              have cg350 : 0 ≤ ((-2:ℤ) + a + h + ((-1:ℤ) * o) + ((-1:ℤ) * u17)) := by clear * - cg350raw; omega
              have cg354raw : 0 ≤ 128 * ((-1:ℤ) + ((-2:ℤ) * R) + a + ((-1:ℤ) * e2) + (3 * fw) + g + g1 + h + ((-5:ℤ) * u15) + ((-1:ℤ) * u17) + ((-1:ℤ) * zz)) + (105) := by linarith only [r3,r8,r14,r15,r16,r19,r26,r27,r29,r32,r33,d15a,r43,r46,r47,d1ch0b1,d9ch1b0,d17ch1b1]
              have cg354 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * R) + a + ((-1:ℤ) * e2) + (3 * fw) + g + g1 + h + ((-5:ℤ) * u15) + ((-1:ℤ) * u17) + ((-1:ℤ) * zz)) := by clear * - cg354raw; omega
              have cg358raw : 0 ≤ 21 * ((-2:ℤ) + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + (2 * fw) + g + g1 + h + ((-10:ℤ) * u15) + ((-1:ℤ) * u17) + ((-1:ℤ) * zz)) + (10) := by linarith only [r3,r8,r27,d15a,cg349,cg350,cg354]
              have cg358 : 0 ≤ ((-2:ℤ) + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + (2 * fw) + g + g1 + h + ((-10:ℤ) * u15) + ((-1:ℤ) * u17) + ((-1:ℤ) * zz)) := by clear * - cg358raw; omega
              have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
              linarith only [d19ch0b1,r14,r34,cg358,r29,r26,cg350,r8,negz,r41,r46,r16,r51,r30,r43,d7ch1b0,r27,d17ch1b0z,r15]
          ·
            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
            linarith only [d9a,r35,r29,r51,d9ch1b0,d19ch1b0z,r13,r46,r49,r27,d1ch0b1,r16,r28,r34,r19,r33,negz,d19ch1b1]
    ·
      rcases r20 with r20h0b0 | r20h1b0
      ·
        rcases r39 with r39h0b0 | r39h1b0
        ·
          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
          linarith only [d1ch1b0z,r39h0b0,r15,r46,r17,r47,r3,r12]
        ·
          rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
          ·
            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
            linarith only [r46,d0bz,d13ch0b1,r39h1b0,d1ch1b0z,r20h0b0]
          ·
            rcases d11c with d11ch0b0 | d11ch1b0
            ·
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
              linarith only [d0bz,r20h0b0,d11b,d10a,r46,d1ch1b0z,d11ch0b0]
            ·
              rcases d12c with d12ch0b0 | d12ch1b0
              ·
                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                linarith only [r39h1b0,r20h0b0,d13ch1b1,d0bz,r46,d1ch1b0z,r47,d12ch0b0]
              ·
                rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
                ·
                  rcases d4c with d4ch0b0 | d4ch1b0
                  ·
                    rcases d5c with d5ch0b0 | d5ch1b0
                    ·
                      rcases d6c with d6ch0b0 | d6ch1b0
                      ·
                        rcases d9c with d9ch0b0 | d9ch1b0
                        ·
                          rcases r37 with r37h0b0 | r37h1b0
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            linarith only [r29,r6,r39h1b0,d8ch1b0,r13,d12ch1b0,r37h0b0,r26,r27,d13ch1b1,r20h0b0,d8a,d4ch0b0,r17,d0bz,r23,d1ch1b0z,r46]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              linarith only [r50,r14,negz,d12ch1b0,r34,r24,r28,d1ch1b0z,d19ch0b0,r32,r27,r17,d5ch0b0,r37h1b0,d13ch1b1,r26,d9ch0b0,r35,r33,r16,r39h1b0]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d22bz,d23ch0b1,d1ch1b0z,d12ch1b0,r46,d13ch1b1,d5ch0b0,r39h1b0,r34,r28,r51,r35,r36,r17,negz,d20ch0b0,r13,d19ch1b1,r48,r37h1b0,r26,d21a,r24,r52,r16,d9ch0b0,r27,r32]
                                ·
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  linarith only [d0a,r27,r46,r15,d9ch0b0,d23ch0b1,r39h1b0,d12ch1b0,r35,r37h1b0,r36,r12,d21a,r24,r16,r17,r48,d13ch1b1,d20ch1b0,r5,negz,d22bz,r26,d2ch0b0,r28,r13,r32,d5ch0b0,d1ch1b0z,r52,r34]
                              ·
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [d1ch1b0z,d12ch1b0,r48,r36,r13,d19ch1b1,r17,d13ch1b1,d23ch1b0z,r37h1b0,r39h1b0,r28,r24,r16,r51,r34,r35,r46,d5ch0b0,negz]
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            linarith only [r20h0b0,d1ch1b1,r19,r39h1b0,r26,d1ch1b0z,negz,r34,d0bz,r27,r29,r51,r46,r17,r32,r14,d12ch1b0,d13ch1b1,d19ch0b1,r33,r16,d9ch1b0]
                          ·
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r13,d1ch1b0z,r51,r16,r28,r46,r19,r33,r29,r39h1b0,r17,d13ch1b1,d19ch1b1,r34,r32,r49,r26,r27,d1ch1b1,d9ch1b0,d19ch1b0z,d12ch1b0,negz,r35]
                      ·
                        rcases d9c with d9ch0b0 | d9ch1b0
                        ·
                          rcases r37 with r37h0b0 | r37h1b0
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            linarith only [r26,r46,r39h1b0,r17,d8ch1b0,r37h0b0,r29,d4ch0b0,r20h0b0,d12ch1b0,d8a,d0bz,r23,r13,r27,d1ch1b0z,d13ch1b1,r6]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              linarith only [r39h1b0,r27,r14,r50,d19ch0b0,r28,negz,r32,r24,r17,d5ch0b0,d12ch1b0,r35,r34,d9ch0b0,r16,r33,r26,r37h1b0,d1ch1b0z,d13ch1b1]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d13ch1b1,r51,d5ch0b0,d9ch0b0,r46,r17,d19ch1b1,r13,r16,r27,r36,d21a,d22bz,d23ch0b1,r24,r35,d1ch1b0z,r48,d20ch0b0,r28,r26,r37h1b0,d12ch1b0,negz,r32,r39h1b0,r52,r34]
                                ·
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  linarith only [r24,d12ch1b0,d0a,d20ch1b0,r36,r5,r35,r16,d13ch1b1,d23ch0b1,r37h1b0,r46,r52,r26,r39h1b0,d2ch0b0,r15,r17,d22bz,r27,negz,d1ch1b0z,d9ch0b0,r32,r12,r13,d21a,d5ch0b0,r28,r48,r34]
                              ·
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                linarith only [negz,r39h1b0,r16,r46,d1ch1b0z,r36,r28,d19ch1b1,r48,r37h1b0,d12ch1b0,d13ch1b1,r17,r35,r24,d5ch0b0,d23ch1b0z,r13,r34,r51]
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            linarith only [r51,r29,r14,r17,r39h1b0,r16,r33,r32,negz,r46,r20h0b0,d9ch1b0,d0bz,r19,r26,d1ch1b1,d1ch1b0z,d12ch1b0,r27,d13ch1b1,r34,d19ch0b1]
                          ·
                            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            linarith only [r27,r28,r51,r26,negz,d12ch1b0,r17,r39h1b0,d1ch1b1,r13,r34,r19,d19ch1b0z,d1ch1b0z,d9ch1b0,d13ch1b1,r49,d19ch1b1,r33,r46,r16,r35,r32,r29]
                    ·
                      rcases r37 with r37h0b0 | r37h1b0
                      ·
                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                        linarith only [d13ch1b0z,r37h0b0,r20h0b0,d8a,r46,d8ch1b0,d1ch1b0z,r6,r13,d4ch0b0,r26,r17,r29,d12ch1b0,r23,d0bz,r27]
                      ·
                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                        linarith only [r46,d5ch1b0,d12ch1b0,r5,r15,r37h1b0,d8ch1b0,d8a,r47,r13,d5a,r27,r12,d13ch1b0z,r24,r26,r29]
                  ·
                    rcases r37 with r37h0b0 | r37h1b0
                    ·
                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      linarith only [r21,d13ch1b1,r39h1b0,r20h0b0,r37h0b0,d12ch1b0,d1ch1b0z,r22,r17,r26,d3a,r27,d8a,r16,d8ch1b0,r29,r13,d2ch0b1,d0bz,r46]
                    ·
                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      linarith only [d12ch1b0,r29,r33,r5,d1ch1b1,r12,r47,d8ch1b0,r46,r13,r15,r26,d4ch1b0,d13ch1b1,d1ch1b0z,r19,d0bz,r39h1b0,r20h0b0,d4a,d8a,r37h1b0,r17]
                ·
                  rcases d4c with d4ch0b0 | d4ch1b0
                  ·
                    rcases d5c with d5ch0b0 | d5ch1b0
                    ·
                      rcases d6c with d6ch0b0 | d6ch1b0
                      ·
                        rcases d9c with d9ch0b0 | d9ch1b0
                        ·
                          rcases r37 with r37h0b0 | r37h1b0
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            linarith only [r9,r26,d8ch1b0,r17,r29,d12ch1b0,r46,d8a,d13ch1b0z,d2ch1b0z,r23,r37h0b0,r6,d4ch0b0,d0bz,r47,r13,r27]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r17,r26,r28,d12ch1b0,d13ch1b1,r16,r39h1b0,r14,d19ch0b0,r35,r32,d9ch0b0,d1ch1b0z,negz,d5ch0b0,r37h1b0,r50,r34,r24,r33,r27]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  linarith only [r39h1b0,r34,r17,r28,d12ch1b0,r51,r52,d5ch0b0,r35,r48,d13ch1b1,r36,d9ch0b0,d20ch0b0,r26,d21a,r27,d22bz,d19ch1b1,r24,r37h1b0,d23ch0b1,r13,r46,r32,negz,r16,d1ch1b0z]
                                ·
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r39h1b0,r28,r37h1b0,r47,r26,d20ch1b0,r24,r17,r27,r35,r13,d13ch1b1,d9ch0b0,d21a,r15,d5ch0b0,r34,d12ch1b0,d23ch0b1,r12,r52,r32,r48,r36,r5,d22bz,d1ch1b0z,negz,r46,r16]
                              ·
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                linarith only [r28,d13ch1b1,r13,d19ch1b1,r17,r35,r48,r39h1b0,r46,d1ch1b0z,negz,r51,r37h1b0,r16,r36,d12ch1b0,r34,d23ch1b0z,r24,d5ch0b0]
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            linarith only [r19,r39h1b0,d19ch0b1,r27,d12ch1b0,r32,r34,r33,r14,d0bz,d1ch1b1,r47,r46,d9ch1b0,r29,r17,negz,r51,d13ch1b1,d2ch1b0z,r15,r26,r16,r12,r3]
                          ·
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            linarith only [r16,d12ch1b0,r12,r33,r26,d19ch1b1,d9ch1b0,r15,r29,d1ch1b1,d2ch1b0z,negz,r17,r28,r19,r47,r34,r46,r27,r51,r49,d13ch1b1,d0bz,r32,r39h1b0,r3,r14,r35]
                      ·
                        rcases d9c with d9ch0b0 | d9ch1b0
                        ·
                          rcases r37 with r37h0b0 | r37h1b0
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            linarith only [d8ch1b0,r6,r23,d8a,d12ch1b0,d13ch1b0z,r17,d2ch1b0z,r47,r46,r26,r9,d0bz,r29,d4ch0b0,r13,r27,r37h0b0]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r26,r37h1b0,r32,r35,r16,r33,d5ch0b0,d13ch1b1,d1ch1b0z,d12ch1b0,r34,negz,r14,d19ch0b0,r17,r39h1b0,r28,d9ch0b0,r50,r27,r24]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  linarith only [r17,r16,r46,d22bz,r28,r36,r35,d13ch1b1,d19ch1b1,r39h1b0,d23ch0b1,r48,r37h1b0,r24,r26,negz,d20ch0b0,r27,d5ch0b0,d21a,r51,d12ch1b0,d1ch1b0z,r32,r52,d9ch0b0,r34,r13]
                                ·
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  linarith only [r47,r27,d12ch1b0,r48,r24,d21a,r28,d13ch1b1,r37h1b0,d9ch0b0,r36,r52,r17,d20ch1b0,d22bz,negz,d1ch1b0z,d23ch0b1,d5ch0b0,r26,r15,r39h1b0,r34,r32,r5,r46,r35,r16,r13,r12]
                              ·
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r36,r51,r46,r37h1b0,r13,r48,d23ch1b0z,r34,r16,d1ch1b0z,r35,r17,r28,r39h1b0,d5ch0b0,r24,d13ch1b1,d19ch1b1,d12ch1b0,negz]
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r17,d0bz,r15,r34,d2ch1b0z,r19,r39h1b0,r33,r46,r14,d13ch1b1,r12,d9ch1b0,r29,negz,r32,r51,r16,r47,d1ch1b1,d19ch0b1,r27,r3,r26,d12ch1b0]
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r28,d0bz,r15,r33,d2ch1b0z,d1ch1b1,negz,r12,d19ch1b1,r29,r47,r14,r16,d13ch1b1,r32,r27,r35,r17,r51,r19,r46,r39h1b0,r34,d9ch1b0,d12ch1b0,r49,r3,r26]
                    ·
                      rcases r37 with r37h0b0 | r37h1b0
                      ·
                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                        linarith only [d4ch0b0,d13ch1b0z,r47,r27,d8ch1b0,r15,r6,r46,r37h0b0,r12,d8a,r29,r13,r23,r26,d12ch1b0,r3]
                      ·
                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                        linarith only [r5,d8ch1b0,d5a,r15,r13,r26,r47,d12ch1b0,r12,r46,r29,d5ch1b0,r37h1b0,d8a,d13ch1b0z,r27,r24]
                  ·
                    rcases r37 with r37h0b0 | r37h1b0
                    ·
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                      linarith only [r29,r9,d0bz,r12,r17,r13,d13ch1b0z,r15,d2ch1b0z,r26,r37h0b0,r8,r27,r47,d8a,r46,d12ch1b0,d8ch1b0]
                    ·
                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                      linarith only [r37h1b0,r46,d12ch1b0,d13ch1b1,d8ch1b0,d1ch1b0z,r29,r47,r22,r15,d4a,r7,d8a,r12,r26,r13,r5,d4ch1b0,r39h1b0,r17,r16,r27]
      ·
        rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
        ·
          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
          linarith only [r46,r7,r29,r15,r26,r20h1b0,d1ch1b0z,r12,r22,r47,d8a,r17,d8ch1b0,d12b,d13ch0b0,r16,r27]
        ·
          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
          ·
            rcases d4c with d4ch0b0 | d4ch1b0
            ·
              rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
              ·
                rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                ·
                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                  have cg362raw : 0 ≤ 16 * ((-1:ℤ) + g1 + ((-14:ℤ) * u15)) + (14) := by linarith only [d15a,d18ch0b0z]
                  have cg362 : 0 ≤ ((-1:ℤ) + g1 + ((-14:ℤ) * u15)) := by clear * - cg362raw; omega
                  have cg370raw : 0 ≤ 2 * ((-1:ℤ) + g1 + ((-15:ℤ) * u15)) + (1) := by linarith only [d15a,cg362]
                  have cg370 : 0 ≤ ((-1:ℤ) + g1 + ((-15:ℤ) * u15)) := by clear * - cg370raw; omega
                  have cg377raw : 0 ≤ 48 * ((-1:ℤ) * u3) + (24) := by linarith only [d3a,d2ch0b1]
                  have cg377 : 0 ≤ ((-1:ℤ) * u3) := by clear * - cg377raw; omega
                  have d3bz : (((-1:ℤ) * u2) + (2 * u3)) ≥ 0 := by clear * - d3b; omega
                  have cg379raw : 0 ≤ 8 * ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + ((-2:ℤ) * m) + o + po + (2 * th) + u1 + ((-10:ℤ) * u16) + ((-1:ℤ) * u2) + (2 * u3) + ((-1:ℤ) * u8) + ((-1:ℤ) * wp) + zd + ((-1:ℤ) * zz)) + (4) := by linarith only [r6,r10,r14,r16,r17,r19,d3bz,r21,r22,r26,r29,d8a,d8b,r33,d16a,r46,d1ch1b1,d2ch0b1]
                  have cg379 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + ((-2:ℤ) * m) + o + po + (2 * th) + u1 + ((-10:ℤ) * u16) + ((-1:ℤ) * u2) + (2 * u3) + ((-1:ℤ) * u8) + ((-1:ℤ) * wp) + zd + ((-1:ℤ) * zz)) := by clear * - cg379raw; omega
                  have cg381raw : 0 ≤ 48 * ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-1:ℤ) * e2) + (2 * fw) + g1 + ((-1:ℤ) * m) + o + po + th + u1 + ((-10:ℤ) * u15) + ((-15:ℤ) * u16) + ((-1:ℤ) * u2) + (2 * u3) + ((-1:ℤ) * u8) + ((-2:ℤ) * wp) + zd + ((-1:ℤ) * zz)) + (40) := by linarith only [r6,r10,r14,r16,r17,r19,d3bz,r21,r22,r26,r27,r29,d8a,d8b,r33,d16a,r46,d1ch1b1,d2ch0b1,cg370]
                  have cg381 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-1:ℤ) * e2) + (2 * fw) + g1 + ((-1:ℤ) * m) + o + po + th + u1 + ((-10:ℤ) * u15) + ((-15:ℤ) * u16) + ((-1:ℤ) * u2) + (2 * u3) + ((-1:ℤ) * u8) + ((-2:ℤ) * wp) + zd + ((-1:ℤ) * zz)) := by clear * - cg381raw; omega
                  have cg386raw : 0 ≤ 32 * ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + o + po + th + u1 + ((-5:ℤ) * u15) + ((-9:ℤ) * u16) + ((-1:ℤ) * u2) + (2 * u3) + ((-1:ℤ) * u8) + ((-2:ℤ) * wp) + zd + ((-1:ℤ) * zz)) + (16) := by linarith only [r6,r16,r17,r19,d3bz,r22,r23,r27,d8a,r33,d16a,d1ch1b1,d4ch0b0,cg381]
                  have cg386 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + o + po + th + u1 + ((-5:ℤ) * u15) + ((-9:ℤ) * u16) + ((-1:ℤ) * u2) + (2 * u3) + ((-1:ℤ) * u8) + ((-2:ℤ) * wp) + zd + ((-1:ℤ) * zz)) := by clear * - cg386raw; omega
                  have cg387raw : 0 ≤ 32 * ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + o + po + th + u1 + ((-5:ℤ) * u15) + ((-23:ℤ) * u16) + ((-1:ℤ) * u2) + (2 * u3) + ((-1:ℤ) * u8) + ((-2:ℤ) * wp) + zd + ((-1:ℤ) * zz)) + (16) := by linarith only [r6,r16,r17,r19,d3bz,r22,r23,r27,d8a,r33,d16a,d1ch1b1,d4ch0b0,cg381]
                  have cg387 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + o + po + th + u1 + ((-5:ℤ) * u15) + ((-23:ℤ) * u16) + ((-1:ℤ) * u2) + (2 * u3) + ((-1:ℤ) * u8) + ((-2:ℤ) * wp) + zd + ((-1:ℤ) * zz)) := by clear * - cg387raw; omega
                  have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  linarith only [r29,r27,cg377,r51,d1ch1b1,cg379,cg387,cg386,d18ch0b1,d19ch0b1,d2ch0b1,r19,r41,r22,r16,r34,negz,r20h1b0,r44,r17,r46,r26,d4ch0b0,r33,r42,d8ch1b0,r23]
                ·
                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                  linarith only [r17,r29,r13,r15,r20h1b0,r7,d8a,d8ch1b0,d18ch1b0z,r16,r12,r46,r22,d1ch1b0z,r27,r26,r47,r3]
              ·
                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                linarith only [r27,r16,r17,d19ch0b1,d0bz,r46,r51,r6,r23,r47,d2ch1b0z,d1ch1b0z,r34,d1ch1b1,d4ch0b0,r33,r19,r14,negz,r20h1b0]
            ·
              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
              linarith only [r23,r29,r46,r5,r12,r20h1b0,d8a,r27,r17,d4ch1b0,r26,d1ch1b0z,r3,r47,r15,d8ch1b0]
          ·
            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
            have negz : (62 + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
            linarith only [r18,r51,r33,r20h1b0,d19ch1b1,d19ch1b0z,r28,r46,r13,r35,negz,d0bz,r16,d1ch1b1,r19,r34,r27,d1ch1b0z,r49]
theorem siteCutThree (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc block : ℤ)
    (h2 : (o ≥ 0))
    (h3 : (g ≥ 0))
    (h4 : (g1 ≥ 0))
    (h5 : (yd ≥ 0))
    (h6 : (zd ≥ 0))
    (h7 : (P ≥ 0))
    (h8 : (wp ≥ 0))
    (h9 : (m ≥ 0))
    (h10 : (m ≤ (2 * th)))
    (h11 : (yy ≥ 0))
    (h12 : (yy ≤ 1))
    (h13 : (zz ≥ 0))
    (h14 : (zz ≤ 1))
    (h15 : ((a + h) = ((2 * o) + yy)))
    (h16 : (o = ((2 * e2) + zz)))
    (h17 : (th = (o + (2 * g))))
    (h18 : (k ≥ ((2 * ((m + 1) / 2)) - 0)))
    (h19 : (loss ≤ ((if (((2 * m) - th) ≤ 0) then 0 else ((2 * m) - th)) + 0)))
    (h20 : ((((m + 1) / 2) > (th - m)) → ((((th - m) - 0) - a) = (2 * R))))
    (h21 : ((((g - 0) - R) - (((if ((((th - ((m + 1) / 2)) - h) - 0) ≤ 0) then 0 else (((th - ((m + 1) / 2)) - h) - 0)) + 1) / 2)) ≤ P))
    (h22 : (P = (e2 + (2 * wp))))
    (h23 : ((if ((g + zd) ≤ (g1 + yd)) then (g + zd) else (g1 + yd)) ≤ wp))
    (h24 : ((if (wp ≤ (g1 + yd)) then wp else (g1 + yd)) ≤ (g + zd)))
    (h26 : (fw = ((sr - o) - g)))
    (h27 : (fw = ((wp + R) - g1)))
    (h28 : (k = (2 * kr)))
    (h29 : (po = (a + (2 * R))))
    (h30 : ((if (kr ≤ sr) then kr else sr) ≤ po))
    (h31 : ((if (po ≤ sr) then po else sr) ≤ kr))
    (h32 : ((if (kr ≤ po) then kr else po) ≤ sr))
    (h33 : (loss = (-(o + (2 * fw)))))
    (h34 : (x = (e2 + wp)))
    (h35 : (V = (kr - (2 * x))))
    (h36 : (sc = ((k + R) - g1)))
    (h37 : ((g1 = 0) ∨ (zd = 0)))
    (h38 : ((-(if ((a + 0) ≥ (if ((((4 * m) + 0) - 1) ≥ ((((2 * m) + a) + 0) - h)) then (((4 * m) + 0) - 1) else ((((2 * m) + a) + 0) - h))) then (a + 0) else (if ((((4 * m) + 0) - 1) ≥ ((((2 * m) + a) + 0) - h)) then (((4 * m) + 0) - 1) else ((((2 * m) + a) + 0) - h)))) ≤ (zz + (4 * (R - g1)))))
    (h39 : ((m > 0) → ((if ((if ((((h + 1) + 2) - (2 * m)) ≤ (((a + 3) + zz) + (4 * (R - g1)))) then (((h + 1) + 2) - (2 * m)) else (((a + 3) + zz) + (4 * (R - g1)))) ≥ 3) then 3 else (if ((((h + 1) + 2) - (2 * m)) ≤ (((a + 3) + zz) + (4 * (R - g1)))) then (((h + 1) + 2) - (2 * m)) else (((a + 3) + zz) + (4 * (R - g1))))) ≤ ((a + 4) - (4 * m)))))
    (h40 : (((if (((m + 1) / 2) ≤ (th - m)) then ((m + 1) / 2) else (th - m)) - 0) ≤ (a + (2 * R))))
    (h41 : ((g1 % 16) = 0))
    (h42 : ((zd % 16) = 0))
    (h43 : (yy = (if (g > 0) then 1 else 0)))
    (h44 : (zz = (if (g1 > 0) then 1 else 0)))
    (h46 : (a = 1))
    (h47 : (h ≥ 2))
    (h48 : (((a + zz) + (4 * sc)) ≥ 18))
    (h49 : (((((2 * (if ((-V) ≤ 0) then 0 else (-V))) - (2 * x)) + loss) - k) ≤ (-5:ℤ)))
    (h50 : (((4 * (if ((-V) ≤ 0) then 0 else (-V))) - block) ≤ ((((((7 * x) - g1) - (2 * (loss - k))) + 0) - 0) - 10)))
    (h51 : (block ≥ 0))
    (h52 : (block = (if (g1 > (3 * x)) then (4 * ((if ((((4 * (if ((-V) ≤ 0) then 0 else (-V))) + 0) + (if (((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) ≤ ((((((g1 - x) + sc) + zz) + yd) + e2) + V)) then ((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) else ((((((g1 - x) + sc) + zz) + yd) + e2) + V))) ≥ 0) then (((4 * (if ((-V) ≤ 0) then 0 else (-V))) + 0) + (if (((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) ≤ ((((((g1 - x) + sc) + zz) + yd) + e2) + V)) then ((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) else ((((((g1 - x) + sc) + zz) + yd) + e2) + V))) else 0) / 4)) else 0))) : ((((((109 * x) + (16 * zz)) + (19 * R)) + (10 * block)) + (-63:ℤ)) ≥ ((29 * g1) + (40 * (if ((-V) ≤ 0) then 0 else (-V))))) := by
  let u0 : ℤ := ((m + 1) / 2)
  let u1 : ℤ := (if (((2 * m) - th) ≤ 0) then 0 else ((2 * m) - th))
  let u2 : ℤ := (if ((((th - u0) - h) - 0) ≤ 0) then 0 else (((th - u0) - h) - 0))
  let u3 : ℤ := ((u2 + 1) / 2)
  let u4 : ℤ := (if ((g + zd) ≤ (g1 + yd)) then (g + zd) else (g1 + yd))
  let u5 : ℤ := (if (wp ≤ (g1 + yd)) then wp else (g1 + yd))
  let u6 : ℤ := (if (wp ≤ (g + zd)) then wp else (g + zd))
  let u7 : ℤ := (if (kr ≤ sr) then kr else sr)
  let u8 : ℤ := (if (po ≤ sr) then po else sr)
  let u9 : ℤ := (if (kr ≤ po) then kr else po)
  let u10 : ℤ := (if ((((4 * m) + 0) - 1) ≥ ((((2 * m) + a) + 0) - h)) then (((4 * m) + 0) - 1) else ((((2 * m) + a) + 0) - h))
  let u11 : ℤ := (if ((a + 0) ≥ u10) then (a + 0) else u10)
  let u12 : ℤ := (if ((((h + 1) + 2) - (2 * m)) ≤ (((a + 3) + zz) + (4 * (R - g1)))) then (((h + 1) + 2) - (2 * m)) else (((a + 3) + zz) + (4 * (R - g1))))
  let u13 : ℤ := (if (u12 ≥ 3) then 3 else u12)
  let u14 : ℤ := (if (u0 ≤ (th - m)) then u0 else (th - m))
  let u15 : ℤ := (g1 / 16)
  let u16 : ℤ := (zd / 16)
  let u17 : ℤ := (if (g > 0) then 1 else 0)
  let u18 : ℤ := (if (g1 > 0) then 1 else 0)
  let u19 : ℤ := (if ((-V) ≤ 0) then 0 else (-V))
  let u20 : ℤ := (if (((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) ≤ ((((((g1 - x) + sc) + zz) + yd) + e2) + V)) then ((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) else ((((((g1 - x) + sc) + zz) + yd) + e2) + V))
  let u21 : ℤ := (if ((((4 * u19) + 0) + u20) ≥ 0) then (((4 * u19) + 0) + u20) else 0)
  let u22 : ℤ := (u21 / 4)
  let u23 : ℤ := (if (g1 > (3 * x)) then (4 * u22) else 0)
  have r2 : (o ≥ 0) := h2
  have r3 : (g ≥ 0) := h3
  have r4 : (g1 ≥ 0) := h4
  have r5 : (yd ≥ 0) := h5
  have r6 : (zd ≥ 0) := h6
  have r7 : (P ≥ 0) := h7
  have r8 : (wp ≥ 0) := h8
  have r9 : (m ≥ 0) := h9
  have r10 : (m ≤ (2 * th)) := h10
  have r11 : (yy ≥ 0) := h11
  have r12 : (yy ≤ 1) := h12
  have r13 : (zz ≥ 0) := h13
  have r14 : (zz ≤ 1) := h14
  have r15 : ((a + h) = ((2 * o) + yy)) := h15
  have r16 : (o = ((2 * e2) + zz)) := h16
  have r17 : (th = (o + (2 * g))) := h17
  have d0a : (((m + 1) - (2 * u0)) ≥ 0) := by
    clear * - u0
    unfold u0
    first | (split <;> omega) | omega
  have d0b : (2 > ((m + 1) - (2 * u0))) := by
    clear * - u0
    unfold u0
    first | (split <;> omega) | omega
  have r18 : (k ≥ ((2 * u0) - 0)) := h18
  have r19 : (loss ≤ (u1 + 0)) := h19
  have d3a : (((u2 + 1) - (2 * u3)) ≥ 0) := by
    clear * - u3
    unfold u3
    first | (split <;> omega) | omega
  have d3b : (2 > ((u2 + 1) - (2 * u3))) := by
    clear * - u3
    unfold u3
    first | (split <;> omega) | omega
  have r21 : ((((g - 0) - R) - u3) ≤ P) := h21
  have r22 : (P = (e2 + (2 * wp))) := h22
  have d4a : (u4 ≤ (g + zd)) := by
    clear * - u4
    unfold u4
    first | (split <;> omega) | omega
  have r23 : (u4 ≤ wp) := h23
  have d5a : (u5 ≤ wp) := by
    clear * - u5
    unfold u5
    first | (split <;> omega) | omega
  have r24 : (u5 ≤ (g + zd)) := h24
  have d6a : (u6 ≤ wp) := by
    clear * - u6
    unfold u6
    first | (split <;> omega) | omega
  have r26 : (fw = ((sr - o) - g)) := h26
  have r27 : (fw = ((wp + R) - g1)) := h27
  have r28 : (k = (2 * kr)) := h28
  have r29 : (po = (a + (2 * R))) := h29
  have d7a : (u7 ≤ kr) := by
    clear * - u7
    unfold u7
    first | (split <;> omega) | omega
  have d7b : (u7 ≤ sr) := by
    clear * - u7
    unfold u7
    first | (split <;> omega) | omega
  have r30 : (u7 ≤ po) := h30
  have d8a : (u8 ≤ po) := by
    clear * - u8
    unfold u8
    first | (split <;> omega) | omega
  have d8b : (u8 ≤ sr) := by
    clear * - u8
    unfold u8
    first | (split <;> omega) | omega
  have r31 : (u8 ≤ kr) := h31
  have d9a : (u9 ≤ kr) := by
    clear * - u9
    unfold u9
    first | (split <;> omega) | omega
  have d9b : (u9 ≤ po) := by
    clear * - u9
    unfold u9
    first | (split <;> omega) | omega
  have r32 : (u9 ≤ sr) := h32
  have r33 : (loss = (-(o + (2 * fw)))) := h33
  have r34 : (x = (e2 + wp)) := h34
  have r35 : (V = (kr - (2 * x))) := h35
  have r36 : (sc = ((k + R) - g1)) := h36
  have d10a : (u10 ≥ (((4 * m) + 0) - 1)) := by
    clear * - u10
    unfold u10
    first | (split <;> omega) | omega
  have d10b : (u10 ≥ ((((2 * m) + a) + 0) - h)) := by
    clear * - u10
    unfold u10
    first | (split <;> omega) | omega
  have d11a : (u11 ≥ (a + 0)) := by
    clear * - u11
    unfold u11
    first | (split <;> omega) | omega
  have d11b : (u11 ≥ u10) := by
    clear * - u11
    unfold u11
    first | (split <;> omega) | omega
  have r38 : ((-u11) ≤ (zz + (4 * (R - g1)))) := h38
  have d12a : (u12 ≤ (((h + 1) + 2) - (2 * m))) := by
    clear * - u12
    unfold u12
    first | (split <;> omega) | omega
  have d12b : (u12 ≤ (((a + 3) + zz) + (4 * (R - g1)))) := by
    clear * - u12
    unfold u12
    first | (split <;> omega) | omega
  have d14a : (u14 ≤ u0) := by
    clear * - u14
    unfold u14
    first | (split <;> omega) | omega
  have r40 : ((u14 - 0) ≤ (a + (2 * R))) := h40
  have d15a : ((g1 - (16 * u15)) ≥ 0) := by
    clear * - u15
    unfold u15
    first | (split <;> omega) | omega
  have r41 : ((g1 - (16 * u15)) = 0) := by
    clear * - h41 u15
    first | exact h41 | (change ((g1 - (16 * u15)) = 0) at h41; omega) | (dsimp only [u15]; omega)
  have d16a : ((zd - (16 * u16)) ≥ 0) := by
    clear * - u16
    unfold u16
    first | (split <;> omega) | omega
  have r42 : ((zd - (16 * u16)) = 0) := by
    clear * - h42 u16
    first | exact h42 | (change ((zd - (16 * u16)) = 0) at h42; omega) | (dsimp only [u16]; omega)
  have r43 : (yy = u17) := h43
  have r44 : (zz = u18) := h44
  have r46 : (a = 1) := h46
  have r47 : (h ≥ 2) := h47
  have r48 : (((a + zz) + (4 * sc)) ≥ 18) := h48
  have r49 : (((((2 * u19) - (2 * x)) + loss) - k) ≤ (-5:ℤ)) := h49
  have r50 : (((4 * u19) - block) ≤ ((((((7 * x) - g1) - (2 * (loss - k))) + 0) - 0) - 10)) := h50
  have r51 : (block ≥ 0) := h51
  have d20a : (u20 ≤ ((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V)) := by
    clear * - u20
    unfold u20
    first | (split <;> omega) | omega
  have d21a : (u21 ≥ (((4 * u19) + 0) + u20)) := by
    clear * - u21
    unfold u21
    first | (split <;> omega) | omega
  have d22b : (4 > (u21 - (4 * u22))) := by
    clear * - u22
    unfold u22
    first | (split <;> omega) | omega
  have r52 : (block = u23) := h52
  have d1c : ((((2 * m) - th) ≤ 0) ∧ (0 = u1)) ∨ ((¬ (((2 * m) - th) ≤ 0)) ∧ (u1 = ((2 * m) - th))) := by
    clear * - u1
    unfold u1
    first | (split <;> omega) | omega
  have r20 : ((u0 ≤ (th - m))) ∨ (((((th - m) - 0) - a) = (2 * R))) := by
    clear * - h20 u0
    first | exact h20 | (change ((u0 > (th - m)) → ((((th - m) - 0) - a) = (2 * R))) at h20; omega) | (dsimp only [u0]; omega)
  have d2c : (((((th - u0) - h) - 0) ≤ 0) ∧ (0 = u2)) ∨ ((¬ ((((th - u0) - h) - 0) ≤ 0)) ∧ (u2 = (((th - u0) - h) - 0))) := by
    clear * - u2
    unfold u2
    first | (split <;> omega) | omega
  have d4c : ((u4 = (g + zd))) ∨ ((u4 = (g1 + yd))) := by
    clear * - u4
    unfold u4
    first | (split <;> omega) | omega
  have d5c : ((u5 = wp)) ∨ ((u5 = (g1 + yd))) := by
    clear * - u5
    unfold u5
    first | (split <;> omega) | omega
  have d6c : ((u6 = wp)) ∨ ((u6 = (g + zd))) := by
    clear * - u6
    unfold u6
    first | (split <;> omega) | omega
  have d7c : ((u7 = kr)) ∨ ((u7 = sr)) := by
    clear * - u7
    unfold u7
    first | (split <;> omega) | omega
  have d8c : ((u8 = po)) ∨ ((u8 = sr)) := by
    clear * - u8
    unfold u8
    first | (split <;> omega) | omega
  have d9c : ((u9 = kr)) ∨ ((u9 = po)) := by
    clear * - u9
    unfold u9
    first | (split <;> omega) | omega
  have r37 : ((g1 = 0)) ∨ ((zd = 0)) := by
    clear * - h37
    first | exact h37 | (change ((g1 = 0) ∨ (zd = 0)) at h37; omega) | (dsimp only []; omega)
  have d10c : ((u10 = (((4 * m) + 0) - 1))) ∨ ((u10 = ((((2 * m) + a) + 0) - h))) := by
    clear * - u10
    unfold u10
    first | (split <;> omega) | omega
  have d11c : ((u11 = (a + 0))) ∨ ((u11 = u10)) := by
    clear * - u11
    unfold u11
    first | (split <;> omega) | omega
  have d12c : ((u12 = (((h + 1) + 2) - (2 * m)))) ∨ ((u12 = (((a + 3) + zz) + (4 * (R - g1))))) := by
    clear * - u12
    unfold u12
    first | (split <;> omega) | omega
  have d13c : ((u12 ≥ 3) ∧ (3 = u13)) ∨ ((¬ (u12 ≥ 3)) ∧ (u13 = u12)) := by
    clear * - u13
    unfold u13
    first | (split <;> omega) | omega
  have r39 : ((0 ≥ m)) ∨ ((u13 ≤ ((a + 4) - (4 * m)))) := by
    clear * - h39 u13
    first | exact h39 | (change ((m > 0) → (u13 ≤ ((a + 4) - (4 * m)))) at h39; omega) | (dsimp only [u13]; omega)
  have d14c : ((u14 = u0)) ∨ ((u14 = (th - m))) := by
    clear * - u14
    unfold u14
    first | (split <;> omega) | omega
  have d17c : ((g > 0) ∧ (1 = u17)) ∨ ((¬ (g > 0)) ∧ (0 = u17)) := by
    clear * - u17
    unfold u17
    first | (split <;> omega) | omega
  have d18c : ((g1 > 0) ∧ (1 = u18)) ∨ ((¬ (g1 > 0)) ∧ (0 = u18)) := by
    clear * - u18
    unfold u18
    first | (split <;> omega) | omega
  have d19c : (((-V) ≤ 0) ∧ (0 = u19)) ∨ ((¬ ((-V) ≤ 0)) ∧ (u19 = (-V))) := by
    clear * - u19
    unfold u19
    first | (split <;> omega) | omega
  have d20c : ((u20 = ((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V))) ∨ ((u20 = ((((((g1 - x) + sc) + zz) + yd) + e2) + V))) := by
    clear * - u20
    unfold u20
    first | (split <;> omega) | omega
  have d23c : ((g1 > (3 * x)) ∧ (u23 = (4 * u22))) ∨ ((¬ (g1 > (3 * x))) ∧ (0 = u23)) := by
    clear * - u23
    unfold u23
    first | (split <;> omega) | omega
  exact algebraicCut a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc block u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 d0a d0b r18 r19 d3a d3b r21 r22 d4a r23 d5a r24 d6a r26 r27 r28 r29 d7a d7b r30 d8a d8b r31 d9a d9b r32 r33 r34 r35 r36 d10a d10b d11a d11b r38 d12a d12b d14a r40 d15a r41 d16a r42 r43 r44 r46 r47 r48 r49 r50 r51 d20a d21a d22b r52 d1c r20 d2c d4c d5c d6c d7c d8c d9c r37 d10c d11c d12c d13c r39 d14c d17c d18c d19c d20c d23c
#print axioms siteCutThree
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
