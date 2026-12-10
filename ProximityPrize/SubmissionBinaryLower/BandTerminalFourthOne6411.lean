import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
private theorem algebraicCut (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc block u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 : ℤ)
    (r0 : (a ≥ 0))
    (r1 : (h ≥ (-1:ℤ)))
    (r2 : (o ≥ (-1:ℤ)))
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
    (r18 : (k ≥ ((2 * u0) - 2)))
    (r19 : (loss ≤ (u1 + 2)))
    (d3a : (((u2 + 1) - (2 * u3)) ≥ 0))
    (r21 : ((((g - 1) - R) - u3) ≤ P))
    (r22 : (P = (e2 + (2 * wp))))
    (r23 : (u4 ≤ wp))
    (d5a : (u5 ≤ wp))
    (r24 : (u5 ≤ (g + zd)))
    (r26 : (fw = ((sr - o) - g)))
    (r27 : (fw = ((wp + R) - g1)))
    (r28 : (k = (2 * kr)))
    (r29 : (po = (a + (2 * R))))
    (d7a : (u7 ≤ kr))
    (d7b : (u7 ≤ sr))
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
    (d10a : (u10 ≥ (((4 * m) + 4) - 1)))
    (d11b : (u11 ≥ u10))
    (r38 : ((-u11) ≤ (zz + (4 * (R - g1)))))
    (d12a : (u12 ≤ (((h + 1) + 0) - (2 * m))))
    (d12b : (u12 ≤ (((a + 3) + zz) + (4 * (R - g1)))))
    (d14a : (u14 ≤ u0))
    (d14b : (u14 ≤ (th - m)))
    (d15a : ((g1 - (16 * u15)) ≥ 0))
    (r41 : ((g1 - (16 * u15)) = 0))
    (r43 : (yy = u17))
    (r44 : (zz = u18))
    (r46 : (((a + zz) + (4 * sc)) ≥ (-10:ℤ)))
    (r47 : (((((2 * u19) - (2 * x)) + loss) - k) ≤ 5))
    (r48 : (((4 * u19) - block) ≤ ((((((7 * x) - g1) - (2 * (loss - k))) + 12) - 2) - 0)))
    (r49 : (block ≥ 0))
    (d21a : (u21 ≥ (((4 * u19) + 4) + u20)))
    (d22b : (4 > (u21 - (4 * u22))))
    (r50 : (block = u23))
    (d1c : ((((2 * m) - th) ≤ 0) ∧ (0 = u1)) ∨ ((¬ (((2 * m) - th) ≤ 0)) ∧ (u1 = ((2 * m) - th))))
    (r20 : ((u0 ≤ (th - m))) ∨ (((((th - m) - 1) - a) = (2 * R))))
    (d2c : (((((th - u0) - h) - 1) ≤ 0) ∧ (0 = u2)) ∨ ((¬ ((((th - u0) - h) - 1) ≤ 0)) ∧ (u2 = (((th - u0) - h) - 1))))
    (d4c : ((u4 = (g + zd))) ∨ ((u4 = (g1 + yd))))
    (d5c : ((u5 = wp)) ∨ ((u5 = (g1 + yd))))
    (d6c : ((u6 = wp)) ∨ ((u6 = (g + zd))))
    (d7c : ((u7 = kr)) ∨ ((u7 = sr)))
    (d8c : ((u8 = po)) ∨ ((u8 = sr)))
    (d9c : ((u9 = kr)) ∨ ((u9 = po)))
    (r37 : ((g1 = 0)) ∨ ((zd = 0)))
    (d10c : ((u10 = (((4 * m) + 4) - 1))) ∨ ((u10 = ((((2 * m) + a) + 2) - h))))
    (d11c : ((u11 = (a + 3))) ∨ ((u11 = u10)))
    (d12c : ((u12 = (((h + 1) + 0) - (2 * m)))) ∨ ((u12 = (((a + 3) + zz) + (4 * (R - g1))))))
    (d13c : ((u12 ≥ 0) ∧ (0 = u13)) ∨ ((¬ (u12 ≥ 0)) ∧ (u13 = u12)))
    (r39 : ((0 ≥ m)) ∨ ((u13 ≤ ((a + 0) - (4 * m)))))
    (d14c : ((u14 = u0)) ∨ ((u14 = (th - m))))
    (d17c : ((g > 0) ∧ (1 = u17)) ∨ ((¬ (g > 0)) ∧ (0 = u17)))
    (d18c : ((g1 > 0) ∧ (1 = u18)) ∨ ((¬ (g1 > 0)) ∧ (0 = u18)))
    (d19c : (((-V) ≤ 0) ∧ (0 = u19)) ∨ ((¬ ((-V) ≤ 0)) ∧ (u19 = (-V))))
    (d20c : ((u20 = ((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V))) ∨ ((u20 = ((((((g1 - x) + sc) + zz) + yd) + e2) + V))))
    (d23c : ((g1 > (3 * x)) ∧ (u23 = (4 * u22))) ∨ ((¬ (g1 > (3 * x))) ∧ (0 = u23))) : ((((((109 * x) + (16 * zz)) + (19 * R)) + (10 * block)) + 49) ≥ ((29 * g1) + (40 * u19))) := by
  by_contra neg
  rcases d12c with d12ch0b0 | d12ch1b0
  ·
    rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
    ·
      rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
      ·
        rcases d4c with d4ch0b0 | d4ch1b0
        ·
          rcases d9c with d9ch0b0 | d9ch1b0
          ·
            rcases d5c with d5ch0b0 | d5ch1b0
            ·
              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
              ·
                rcases d20c with d20ch0b0 | d20ch1b0
                ·
                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                  have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have cg1raw : 0 ≤ 4 * ((-26:ℤ) + ((-10:ℤ) * R) + V + ((-5:ℤ) * block) + (15 * g1) + ((-1:ℤ) * kr) + (19 * u19) + u22 + ((-53:ℤ) * x) + ((-8:ℤ) * zz)) + (3) := by linarith only [r0,r4,r6,r28,r36,d21a,d22bz,negz,d19ch0b0,d20ch0b0]
                  have cg1 : 0 ≤ ((-26:ℤ) + ((-10:ℤ) * R) + V + ((-5:ℤ) * block) + (15 * g1) + ((-1:ℤ) * kr) + (19 * u19) + u22 + ((-53:ℤ) * x) + ((-8:ℤ) * zz)) := by clear * - cg1raw; omega
                  have cg6raw : 0 ≤ 180 * ((-8:ℤ) + ((-4:ℤ) * R) + (2 * V) + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + fw + (4 * g1) + ((-2:ℤ) * kr) + o + ((-1:ℤ) * sc) + (2 * u19) + (2 * u22) + ((-1:ℤ) * wp) + ((-9:ℤ) * x) + ((-3:ℤ) * zz)) + (85) := by linarith only [r0,r4,r6,r14,r16,r19,r27,r28,r33,r34,r35,r36,d21a,d22bz,r50,negz,d19ch0b0,d1ch0b1,d23ch0b1,d20ch0b0]
                  have cg6 : 0 ≤ ((-8:ℤ) + ((-4:ℤ) * R) + (2 * V) + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + fw + (4 * g1) + ((-2:ℤ) * kr) + o + ((-1:ℤ) * sc) + (2 * u19) + (2 * u22) + ((-1:ℤ) * wp) + ((-9:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg6raw; omega
                  have cg7raw : 0 ≤ 180 * (1 + ((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) + (90) := by linarith only [r14,r16,r19,r33,d1ch0b1]
                  have cg7 : 0 ≤ (1 + ((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) := by clear * - cg7raw; omega
                  have cg11raw : 0 ≤ 38 * ((-12:ℤ) + P + ((-5:ℤ) * R) + (3 * V) + ((-2:ℤ) * block) + ((-3:ℤ) * e2) + fw + (6 * g1) + ((-2:ℤ) * kr) + (2 * o) + ((-1:ℤ) * sc) + (6 * u19) + (2 * u22) + ((-2:ℤ) * wp) + ((-18:ℤ) * x) + ((-5:ℤ) * zz)) + (37) := by linarith only [r0,r2,r6,r7,r16,r22,r27,r28,r34,r35,r36,d21a,d22bz,r50,d19ch0b0,d23ch0b1,d20ch0b0,cg1,cg6,cg7]
                  have cg11 : 0 ≤ ((-12:ℤ) + P + ((-5:ℤ) * R) + (3 * V) + ((-2:ℤ) * block) + ((-3:ℤ) * e2) + fw + (6 * g1) + ((-2:ℤ) * kr) + (2 * o) + ((-1:ℤ) * sc) + (6 * u19) + (2 * u22) + ((-2:ℤ) * wp) + ((-18:ℤ) * x) + ((-5:ℤ) * zz)) := by clear * - cg11raw; omega
                  have cg12raw : 0 ≤ 38 * ((-1:ℤ) + V + ((-1:ℤ) * g1) + ((-1:ℤ) * sc) + ((-2:ℤ) * u19) + (2 * u22) + (3 * x)) + (19) := by linarith only [r0,r6,d21a,d22bz,d19ch0b0,d20ch0b0]
                  have cg12 : 0 ≤ ((-1:ℤ) + V + ((-1:ℤ) * g1) + ((-1:ℤ) * sc) + ((-2:ℤ) * u19) + (2 * u22) + (3 * x)) := by clear * - cg12raw; omega
                  linarith only [cg12,cg11,cg7,d23ch0b1,d19ch0b0,r50,r36,r35,r34,r28,r27,r22,r16,r14,r7,r4,r2]
                ·
                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                  have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have cg15raw : 0 ≤ 752 * ((-11:ℤ) + P + ((-5:ℤ) * R) + V + ((-2:ℤ) * block) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + (7 * g1) + ((-1:ℤ) * kr) + (2 * th) + (8 * u19) + ((-2:ℤ) * wp) + ((-22:ℤ) * x) + ((-5:ℤ) * zz)) + (682) := by linarith only [r5,r7,r9,r10,r14,r16,r17,r22,r26,r27,r28,r32,r34,r35,r36,d21a,d22bz,r50,negz,d19ch0b0,d20ch1b0,d9ch0b0,d23ch0b1]
                  have cg15 : 0 ≤ ((-11:ℤ) + P + ((-5:ℤ) * R) + V + ((-2:ℤ) * block) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + (7 * g1) + ((-1:ℤ) * kr) + (2 * th) + (8 * u19) + ((-2:ℤ) * wp) + ((-22:ℤ) * x) + ((-5:ℤ) * zz)) := by clear * - cg15raw; omega
                  have cg17raw : 0 ≤ 4 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + (2 * th) + ((-1:ℤ) * zz)) + (2) := by linarith only [r9,r10,r14,r16,r17]
                  have cg17 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + (2 * th) + ((-1:ℤ) * zz)) := by clear * - cg17raw; omega
                  linarith only [r0,r6,r14,r1,r12,r17,r15,r16,r23,r22,cg17,r28,r27,r34,r32,d21a,r36,r35,d22bz,r5,r26,r50,d19ch0b0,d4ch0b0,cg15,d20ch1b0,d9ch0b0,d23ch0b1]
              ·
                have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                linarith only [r13,r19,r4,r49,r34,negz,d19ch0b1,r27,r33,d23ch1b0z,r16,d1ch0b1]
            ·
              have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have cg25raw : 0 ≤ 1800 * ((-42:ℤ) + ((-19:ℤ) * R) + a + ((-9:ℤ) * block) + ((-2:ℤ) * e2) + fw + (28 * g1) + h + (2 * k) + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + ((-1:ℤ) * o) + (36 * u19) + ((-1:ℤ) * wp) + ((-100:ℤ) * x) + ((-1:ℤ) * yy) + ((-17:ℤ) * zz)) + (668) := by linarith only [r0,r1,r5,r6,r12,r14,r15,r16,r23,d5a,r26,r27,r28,r32,r33,r34,r48,r49,negz,d19ch0b1,d5ch1b0,d4ch0b0,d9ch0b0]
              have cg25 : 0 ≤ ((-42:ℤ) + ((-19:ℤ) * R) + a + ((-9:ℤ) * block) + ((-2:ℤ) * e2) + fw + (28 * g1) + h + (2 * k) + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + ((-1:ℤ) * o) + (36 * u19) + ((-1:ℤ) * wp) + ((-100:ℤ) * x) + ((-1:ℤ) * yy) + ((-17:ℤ) * zz)) := by clear * - cg25raw; omega
              have cg29raw : 0 ≤ 8 * (1 + P + a + ((-2:ℤ) * e2) + h + ((-1:ℤ) * wp) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (4) := by linarith only [r0,r1,r7,r12,r14,r15,r16,r22]
              have cg29 : 0 ≤ (1 + P + a + ((-2:ℤ) * e2) + h + ((-1:ℤ) * wp) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg29raw; omega
              have cg30raw : 0 ≤ 8 * (P + a + ((-2:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * wp) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (4) := by linarith only [r0,r1,r7,r12,r14,r15,r16,r22]
              have cg30 : 0 ≤ (P + a + ((-2:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * wp) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg30raw; omega
              linarith only [r22,r16,d9ch0b0,r19,r5,d1ch0b1,d4ch0b0,d19ch0b1,r23,d5a,r49,r27,d5ch1b0,r26,r7,r6,r34,cg25,r33,r32,cg30,r28,r15,cg29]
          ·
            have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
            have cg32raw : 0 ≤ 294 * ((-29:ℤ) + ((-12:ℤ) * R) + ((-5:ℤ) * block) + ((-2:ℤ) * e2) + fw + (18 * g1) + o + (23 * u19) + ((-1:ℤ) * wp) + ((-63:ℤ) * x) + ((-11:ℤ) * zz)) + (250) := by linarith only [r0,r4,r6,r14,r16,r23,r26,r27,r29,r32,r34,r49,negz,d19ch0b1,d4ch0b0,d9ch1b0]
            have cg32 : 0 ≤ ((-29:ℤ) + ((-12:ℤ) * R) + ((-5:ℤ) * block) + ((-2:ℤ) * e2) + fw + (18 * g1) + o + (23 * u19) + ((-1:ℤ) * wp) + ((-63:ℤ) * x) + ((-11:ℤ) * zz)) := by clear * - cg32raw; omega
            have cg35raw : 0 ≤ 294 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (147) := by linarith only [r14,r16,r17,d1ch0b0]
            have cg35 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg35raw; omega
            have cg37raw : 0 ≤ 85 * ((-8:ℤ) + ((-4:ℤ) * R) + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + fw + (6 * g1) + o + (6 * u19) + ((-1:ℤ) * wp) + ((-17:ℤ) * x) + ((-4:ℤ) * zz)) + (40) := by linarith only [r0,r4,r6,r14,r16,r23,r26,r27,r29,r32,r34,r49,d19ch0b1,d4ch0b0,d9ch1b0,cg32]
            have cg37 : 0 ≤ ((-8:ℤ) + ((-4:ℤ) * R) + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + fw + (6 * g1) + o + (6 * u19) + ((-1:ℤ) * wp) + ((-17:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg37raw; omega
            have cg39raw : 0 ≤ 85 * ((-20:ℤ) + ((-10:ℤ) * R) + ((-3:ℤ) * block) + ((-4:ℤ) * e2) + (2 * fw) + (14 * g1) + (2 * o) + (15 * u19) + ((-2:ℤ) * wp) + ((-42:ℤ) * x) + ((-9:ℤ) * zz)) + (75) := by linarith only [r0,r4,r6,r14,r16,r23,r26,r27,r29,r32,r34,r49,d19ch0b1,d4ch0b0,d9ch1b0,cg32]
            have cg39 : 0 ≤ ((-20:ℤ) + ((-10:ℤ) * R) + ((-3:ℤ) * block) + ((-4:ℤ) * e2) + (2 * fw) + (14 * g1) + (2 * o) + (15 * u19) + ((-2:ℤ) * wp) + ((-42:ℤ) * x) + ((-9:ℤ) * zz)) := by clear * - cg39raw; omega
            have cg41raw : 0 ≤ 124 * ((-17:ℤ) + ((-8:ℤ) * R) + ((-3:ℤ) * block) + ((-5:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + (11 * g1) + (2 * o) + th + (13 * u19) + ((-2:ℤ) * wp) + ((-38:ℤ) * x) + ((-9:ℤ) * zz)) + (72) := by linarith only [r1,r6,r14,r16,r17,r23,r26,r27,r29,r32,r34,d12b,negz,d12ch0b0,d19ch0b1,d4ch0b0,d9ch1b0,cg35,cg37,cg39]
            have cg41 : 0 ≤ ((-17:ℤ) + ((-8:ℤ) * R) + ((-3:ℤ) * block) + ((-5:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + (11 * g1) + (2 * o) + th + (13 * u19) + ((-2:ℤ) * wp) + ((-38:ℤ) * x) + ((-9:ℤ) * zz)) := by clear * - cg41raw; omega
            have cg46raw : 0 ≤ 24 * ((-21:ℤ) + ((-13:ℤ) * R) + ((-3:ℤ) * block) + ((-7:ℤ) * e2) + (4 * fw) + ((-1:ℤ) * g) + (16 * g1) + (3 * o) + th + (15 * u19) + ((-4:ℤ) * wp) + ((-43:ℤ) * x) + ((-11:ℤ) * zz)) + (18) := by linarith only [r0,r4,r14,r16,r17,r26,r27,r29,r32,r34,d19ch0b1,d9ch1b0,cg37,cg39,cg41]
            have cg46 : 0 ≤ ((-21:ℤ) + ((-13:ℤ) * R) + ((-3:ℤ) * block) + ((-7:ℤ) * e2) + (4 * fw) + ((-1:ℤ) * g) + (16 * g1) + (3 * o) + th + (15 * u19) + ((-4:ℤ) * wp) + ((-43:ℤ) * x) + ((-11:ℤ) * zz)) := by clear * - cg46raw; omega
            have cg48raw : 0 ≤ 24 * ((-13:ℤ) + ((-7:ℤ) * R) + ((-2:ℤ) * block) + ((-5:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + (9 * g1) + (2 * o) + th + (9 * u19) + ((-2:ℤ) * wp) + ((-27:ℤ) * x) + ((-7:ℤ) * zz)) + (12) := by linarith only [r0,r4,r16,r17,r26,r29,r32,r34,d19ch0b1,d9ch1b0,cg37,cg41]
            have cg48 : 0 ≤ ((-13:ℤ) + ((-7:ℤ) * R) + ((-2:ℤ) * block) + ((-5:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + (9 * g1) + (2 * o) + th + (9 * u19) + ((-2:ℤ) * wp) + ((-27:ℤ) * x) + ((-7:ℤ) * zz)) := by clear * - cg48raw; omega
            have cg49raw : 0 ≤ 24 * ((-25:ℤ) + ((-12:ℤ) * R) + ((-4:ℤ) * block) + ((-7:ℤ) * e2) + (3 * fw) + ((-1:ℤ) * g) + (17 * g1) + (3 * o) + th + (18 * u19) + ((-3:ℤ) * wp) + ((-54:ℤ) * x) + ((-13:ℤ) * zz)) + (15) := by linarith only [r0,r4,r14,r16,r17,r26,r27,r29,r32,r34,d19ch0b1,d9ch1b0,cg37,cg39,cg41]
            have cg49 : 0 ≤ ((-25:ℤ) + ((-12:ℤ) * R) + ((-4:ℤ) * block) + ((-7:ℤ) * e2) + (3 * fw) + ((-1:ℤ) * g) + (17 * g1) + (3 * o) + th + (18 * u19) + ((-3:ℤ) * wp) + ((-54:ℤ) * x) + ((-13:ℤ) * zz)) := by clear * - cg49raw; omega
            have cg50raw : 0 ≤ 12 * ((-7:ℤ) + ((-5:ℤ) * R) + ((-1:ℤ) * block) + ((-4:ℤ) * e2) + (2 * fw) + ((-2:ℤ) * g) + (6 * g1) + o + th + (4 * u19) + ((-2:ℤ) * wp) + ((-13:ℤ) * x) + ((-4:ℤ) * zz)) + (4) := by linarith only [r0,r4,r6,r14,r16,r17,r23,r26,r27,r29,r32,r34,d19ch0b1,d4ch0b0,d9ch1b0,cg46,cg48]
            have cg50 : 0 ≤ ((-7:ℤ) + ((-5:ℤ) * R) + ((-1:ℤ) * block) + ((-4:ℤ) * e2) + (2 * fw) + ((-2:ℤ) * g) + (6 * g1) + o + th + (4 * u19) + ((-2:ℤ) * wp) + ((-13:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg50raw; omega
            have cg53raw : 0 ≤ 81 * ((-14:ℤ) + ((-7:ℤ) * R) + ((-2:ℤ) * block) + ((-8:ℤ) * e2) + (3 * fw) + ((-3:ℤ) * g) + (9 * g1) + (3 * o) + (2 * th) + (9 * u19) + ((-2:ℤ) * wp) + ((-30:ℤ) * x) + ((-9:ℤ) * zz)) + (74) := by linarith only [r1,r4,r6,r16,r17,r23,r26,r27,r29,r32,r34,d12b,r49,d12ch0b0,d19ch0b1,d4ch0b0,d9ch1b0,cg35,cg49,cg50]
            have cg53 : 0 ≤ ((-14:ℤ) + ((-7:ℤ) * R) + ((-2:ℤ) * block) + ((-8:ℤ) * e2) + (3 * fw) + ((-3:ℤ) * g) + (9 * g1) + (3 * o) + (2 * th) + (9 * u19) + ((-2:ℤ) * wp) + ((-30:ℤ) * x) + ((-9:ℤ) * zz)) := by clear * - cg53raw; omega
            have cg59raw : 0 ≤ 28 * ((-2:ℤ) + ((-2:ℤ) * R) + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + (2 * g1) + th + ((-1:ℤ) * wp) + ((-2:ℤ) * x) + ((-1:ℤ) * zz)) + (14) := by linarith only [r0,r4,r6,r16,r17,r23,r26,r27,r29,r32,r34,r49,d19ch0b1,d4ch0b0,d9ch1b0,cg50,cg53]
            have cg59 : 0 ≤ ((-2:ℤ) + ((-2:ℤ) * R) + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + (2 * g1) + th + ((-1:ℤ) * wp) + ((-2:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg59raw; omega
            have cg61raw : 0 ≤ 2 * (1 + ((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r19,r33,d1ch0b1]
            have cg61 : 0 ≤ (1 + ((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) := by clear * - cg61raw; omega
            linarith only [cg61,cg59,r6,r14,r34,r4,r17,r26,r29,d4ch0b0,r23,d9ch1b0,r27,r16,r32,r0]
        ·
          have cg65raw : 0 ≤ 200 * (1 + ((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) + (100) := by linarith only [r14,r16,r19,r33,d1ch0b1]
          have cg65 : 0 ≤ (1 + ((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) := by clear * - cg65raw; omega
          have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
          have cg66raw : 0 ≤ 200 * ((-11:ℤ) + P + ((-5:ℤ) * R) + ((-2:ℤ) * block) + ((-1:ℤ) * e2) + (2 * fw) + (7 * g1) + o + (9 * u19) + ((-1:ℤ) * wp) + ((-25:ℤ) * x) + ((-4:ℤ) * zz)) + (175) := by linarith only [r5,r7,r14,r16,r19,r22,r23,r27,r33,r34,r49,negz,d19ch0b1,d4ch1b0,d1ch0b1]
          have cg66 : 0 ≤ ((-11:ℤ) + P + ((-5:ℤ) * R) + ((-2:ℤ) * block) + ((-1:ℤ) * e2) + (2 * fw) + (7 * g1) + o + (9 * u19) + ((-1:ℤ) * wp) + ((-25:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg66raw; omega
          have cg67raw : 0 ≤ 8 * ((-4:ℤ) + P + ((-3:ℤ) * R) + ((-1:ℤ) * block) + ((-3:ℤ) * e2) + (2 * fw) + (4 * g1) + (2 * o) + (4 * u19) + ((-2:ℤ) * wp) + ((-12:ℤ) * x) + ((-4:ℤ) * zz)) + (2) := by linarith only [r2,r7,r14,r16,r22,r27,r34,d19ch0b1,cg65,cg66]
          have cg67 : 0 ≤ ((-4:ℤ) + P + ((-3:ℤ) * R) + ((-1:ℤ) * block) + ((-3:ℤ) * e2) + (2 * fw) + (4 * g1) + (2 * o) + (4 * u19) + ((-2:ℤ) * wp) + ((-12:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg67raw; omega
          have cg68raw : 0 ≤ 8 * (1 + P + ((-1:ℤ) * e2) + o + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) + (4) := by linarith only [r2,r7,r14,r16,r22]
          have cg68 : 0 ≤ (1 + P + ((-1:ℤ) * e2) + o + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg68raw; omega
          linarith only [r7,r5,r2,r27,r23,r22,r34,r49,d4ch1b0,r16,cg65,cg68,cg67,d19ch0b1]
      ·
        rcases r39 with r39h0b0 | r39h1b0
        ·
          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
          linarith only [r10,d1ch1b0z,r39h0b0]
        ·
          rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
          ·
            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
            linarith only [r10,d1ch1b0z,d13ch0b0,r17,r3,d13ch0b1,r15,r12,d12ch0b0,r39h1b0]
          ·
            rcases r20 with r20h0b0 | r20h1b0
            ·
              rcases d4c with d4ch0b0 | d4ch1b0
              ·
                rcases d5c with d5ch0b0 | d5ch1b0
                ·
                  rcases d8c with d8ch0b0 | d8ch1b0
                  ·
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                    linarith only [d19ch0b1,d0bz,negz,r19,r29,r34,d8b,d12ch0b0,r23,r16,r27,d8ch0b0,r33,r26,d1ch1b1,r49,r6,r14,r39h1b0,r1,r17,d4ch0b0,r20h0b0,d13ch1b1,d1ch1b0z]
                  ·
                    rcases d9c with d9ch0b0 | d9ch1b0
                    ·
                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                      ·
                        rcases d20c with d20ch0b0 | d20ch1b0
                        ·
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                          linarith only [r20h0b0,d1ch1b1,r16,r36,r14,r6,r4,d21a,r35,r1,r39h1b0,r17,d23ch0b1,r28,r19,r27,d0bz,negz,d22bz,d20ch0b0,d1ch1b0z,d13ch1b1,d12ch0b0,r50,d19ch0b0,r34,d4ch0b0,r23,r33]
                        ·
                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                          have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          linarith only [r14,d13ch1b1,d20ch1b0,r28,r17,r50,d19ch0b0,r39h1b0,r6,r27,d23ch0b1,d12ch0b0,d9ch0b0,r16,r32,r36,d4ch0b0,r5,d22bz,r26,r23,d1ch1b0z,r34,r1,d21a,r20h0b0,negz,r35,r12,r15,d0bz]
                      ·
                        have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                        linarith only [r3,d8ch1b0,r12,negz,r8,d19ch0b1,r33,r0,d1ch1b1,d8a,r19,r49,d23ch1b0z,r29,r34,r15,r16,r26,r17,r1,r27,d0bz,r20h0b0]
                    ·
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                      have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      linarith only [r1,d12ch0b0,r14,r29,d0bz,d1ch1b1,r39h1b0,r6,r34,r49,d13ch1b1,d19ch0b1,r17,r23,r33,r19,r27,d4ch0b0,r32,r20h0b0,d9ch1b0,d1ch1b0z,negz,r26,r16]
                ·
                  have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                  linarith only [d5ch1b0,r49,r17,r27,r15,r16,r34,d12ch0b0,negz,r14,d13ch1b1,r6,r12,r5,d0bz,r19,d1ch1b1,d1ch1b0z,d19ch0b1,r23,r33,r20h0b0,r39h1b0,r1,d5a,d4ch0b0]
              ·
                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                linarith only [d0bz,r15,d12ch0b0,d1ch1b1,r23,r12,r34,r39h1b0,negz,r16,r14,r22,d19ch0b1,d4ch1b0,r20h0b0,r5,r19,r7,d1ch1b0z,d13ch1b1,r33,r27,r49,r1]
            ·
              have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
              have cg74raw : 0 ≤ 696 * ((-16:ℤ) + P + ((-7:ℤ) * R) + ((-3:ℤ) * block) + ((-1:ℤ) * e2) + (9 * g1) + (12 * u19) + ((-1:ℤ) * wp) + ((-33:ℤ) * x) + ((-1:ℤ) * yy) + ((-6:ℤ) * zz)) + (688) := by linarith only [r1,r7,r10,r12,r14,r15,r16,r22,r34,r49,negz,d12ch0b0,d19ch0b1,d13ch1b1,r39h1b0,d1ch1b0z,r20h1b0]
              have cg74 : 0 ≤ ((-16:ℤ) + P + ((-7:ℤ) * R) + ((-3:ℤ) * block) + ((-1:ℤ) * e2) + (9 * g1) + (12 * u19) + ((-1:ℤ) * wp) + ((-33:ℤ) * x) + ((-1:ℤ) * yy) + ((-6:ℤ) * zz)) := by clear * - cg74raw; omega
              have cg75raw : 0 ≤ 32 * ((-4:ℤ) + P + ((-2:ℤ) * R) + a + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + g1 + h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + th + ((-1:ℤ) * u12) + (4 * u19) + ((-2:ℤ) * wp) + ((-12:ℤ) * x) + ((-2:ℤ) * yy) + ((-2:ℤ) * zz)) + (8) := by linarith only [r1,r10,r12,r14,r15,r16,r22,r34,d12b,r49,d12ch0b0,d19ch0b1,d13ch1b1,r39h1b0,r20h1b0,cg74]
              have cg75 : 0 ≤ ((-4:ℤ) + P + ((-2:ℤ) * R) + a + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + g1 + h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + th + ((-1:ℤ) * u12) + (4 * u19) + ((-2:ℤ) * wp) + ((-12:ℤ) * x) + ((-2:ℤ) * yy) + ((-2:ℤ) * zz)) := by clear * - cg75raw; omega
              have cg77raw : 0 ≤ 32 * (P + R + (2 * a) + ((-3:ℤ) * e2) + ((-2:ℤ) * g1) + h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + th + ((-1:ℤ) * u12) + u19 + ((-2:ℤ) * wp) + ((-4:ℤ) * x) + ((-2:ℤ) * yy) + ((-1:ℤ) * zz)) + (24) := by linarith only [r1,r10,r12,r14,r15,r16,r22,r34,d12b,r49,d12ch0b0,d19ch0b1,d13ch1b1,r39h1b0,r20h1b0,cg74]
              have cg77 : 0 ≤ (P + R + (2 * a) + ((-3:ℤ) * e2) + ((-2:ℤ) * g1) + h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + th + ((-1:ℤ) * u12) + u19 + ((-2:ℤ) * wp) + ((-4:ℤ) * x) + ((-2:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg77raw; omega
              linarith only [d1ch1b1,d1ch1b0z,r19,d19ch0b1,d12ch0b0,r39h1b0,r1,r22,r27,r49,r34,r20h1b0,r33,cg77,r16,r15,cg75,r7,r12,r14,d13ch1b1]
    ·
      rcases d8c with d8ch0b0 | d8ch1b0
      ·
        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
        have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
        have cg82raw : 0 ≤ 108 * ((-25:ℤ) + ((-11:ℤ) * R) + V + ((-5:ℤ) * block) + ((-1:ℤ) * e2) + fw + (15 * g1) + k + (22 * u19) + ((-1:ℤ) * wp) + ((-57:ℤ) * x) + ((-8:ℤ) * zz)) + (78) := by linarith only [r0,r11,r13,r15,r16,d0bz,r18,r27,r28,r29,r31,r33,r34,r35,d12b,r48,r49,negz,d12ch0b0,d19ch1b0z,d8ch0b0,d19ch1b1]
        have cg82 : 0 ≤ ((-25:ℤ) + ((-11:ℤ) * R) + V + ((-5:ℤ) * block) + ((-1:ℤ) * e2) + fw + (15 * g1) + k + (22 * u19) + ((-1:ℤ) * wp) + ((-57:ℤ) * x) + ((-8:ℤ) * zz)) := by clear * - cg82raw; omega
        linarith only [r28,r18,d0bz,r49,r35,r48,r16,d8ch0b0,d12ch0b0,d12b,d19ch1b1,d19ch1b0z,r1,r13,cg82,r29,r15,r34,r0,r33,r12,r27,r31]
      ·
        rcases r20 with r20h0b0 | r20h1b0
        ·
          rcases d5c with d5ch0b0 | d5ch1b0
          ·
            rcases d4c with d4ch0b0 | d4ch1b0
            ·
              rcases r37 with r37h0b0 | r37h1b0
              ·
                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                linarith only [d19ch1b1,r33,r27,r37h0b0,r35,d19ch1b0z,d8ch1b0,r17,r28,r49,r34,r31,r26,r9,negz,r10,r13,r16,r47]
              ·
                rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                ·
                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                  ·
                    rcases d20c with d20ch0b0 | d20ch1b0
                    ·
                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                      have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                      linarith only [d19ch1b0z,r36,negz,r31,r0,r33,r26,d21a,r16,r35,r50,d8ch1b0,r3,d19ch1b1,r44,d20ch0b0,r27,r28,d22bz,d18ch0b1,r48,d23ch0b1,r34,r49,r6,r2]
                    ·
                      have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                      linarith only [r26,r36,negz,d18ch0b1,d20ch1b0,d23ch0b1,r35,r28,r2,d19ch1b0z,r31,r27,d21a,r48,r3,r33,d22bz,r5,r44,r16,r34,r50,d8ch1b0]
                  ·
                    have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                    linarith only [d8ch1b0,r27,r33,negz,r35,d19ch1b1,r34,r49,d18ch0b1,d5ch0b0,r16,d23ch1b0z,r26,r28,r31,r47,r24,r37h1b0,d18ch0b0z,r44]
                ·
                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                  have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  linarith only [r35,d18ch1b0z,d8ch1b0,d19ch1b0z,r26,r33,r49,negz,r24,d5ch0b0,r13,r31,r16,r28,r34,d19ch1b1,r47,r27,r37h1b0]
            ·
              have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
              linarith only [negz,d8ch1b0,d12b,r31,r10,r27,d12ch0b0,r17,r5,d0bz,r1,r23,d19ch1b0z,r26,r35,r12,r15,r28,d19ch1b1,r33,r48,r49,d4ch1b0,r34,r20h0b0,r13,r16]
          ·
            have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
            linarith only [negz,r31,r33,d12ch0b0,r12,r48,d19ch1b0z,d8ch1b0,d5a,r5,d12b,r1,r20h0b0,r35,r16,r10,r34,r49,r17,d0bz,d5ch1b0,r28,r15,d19ch1b1,r27,r26,r13]
        ·
          have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
          have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
          linarith only [r33,d8ch1b0,r47,d12b,d19ch1b0z,r20h1b0,r17,r34,d8a,d0bz,r31,d12ch0b0,r18,r49,r28,r27,r16,d19ch1b1,r26,r1,negz,r29,r13,r35]
  ·
    rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
    ·
      rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
      ·
        rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
        ·
          rcases d4c with d4ch0b0 | d4ch1b0
          ·
            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
            ·
              rcases d20c with d20ch0b0 | d20ch1b0
              ·
                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have cg86raw : 0 ≤ 40 * ((-47:ℤ) + ((-19:ℤ) * R) + V + ((-9:ℤ) * block) + ((-2:ℤ) * e2) + fw + (28 * g1) + ((-1:ℤ) * kr) + o + (37 * u19) + ((-1:ℤ) * u22) + ((-1:ℤ) * wp) + ((-100:ℤ) * x) + ((-16:ℤ) * zz)) + (25) := by linarith only [r0,r6,r9,r14,r16,d0bz,r18,r19,r27,r28,r33,r34,r35,r36,d21a,d22bz,r50,negz,d1ch0b1,d23ch0b1,d20ch0b0]
                have cg86 : 0 ≤ ((-47:ℤ) + ((-19:ℤ) * R) + V + ((-9:ℤ) * block) + ((-2:ℤ) * e2) + fw + (28 * g1) + ((-1:ℤ) * kr) + o + (37 * u19) + ((-1:ℤ) * u22) + ((-1:ℤ) * wp) + ((-100:ℤ) * x) + ((-16:ℤ) * zz)) := by clear * - cg86raw; omega
                have cg88raw : 0 ≤ 40 * (2 + ((-1:ℤ) * e2) + fw + k + ((-1:ℤ) * kr) + o + ((-1:ℤ) * zz)) + (20) := by linarith only [r9,r14,r16,d0bz,r18,r19,r28,r33,d1ch0b1]
                have cg88 : 0 ≤ (2 + ((-1:ℤ) * e2) + fw + k + ((-1:ℤ) * kr) + o + ((-1:ℤ) * zz)) := by clear * - cg88raw; omega
                have cg89raw : 0 ≤ 2 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r17,d1ch0b0]
                have cg89 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg89raw; omega
                linarith only [r0,r34,r49,r17,r44,cg89,d23ch0b1,r27,d1ch0b1,r28,d21a,r9,d19ch0b1,d18ch0b1,d20ch0b0,r50,r33,r35,r6,cg88,d4ch0b0,r23,cg86,r16,r36,d22bz,r19]
              ·
                have cg98raw : 0 ≤ 20 * (1 + ((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) + (10) := by linarith only [r14,r16,r19,r33,d1ch0b1]
                have cg98 : 0 ≤ (1 + ((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) := by clear * - cg98raw; omega
                have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have cg99raw : 0 ≤ 20 * ((-4:ℤ) + ((-2:ℤ) * R) + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + fw + (3 * g1) + o + (4 * u19) + ((-1:ℤ) * wp) + ((-10:ℤ) * x) + ((-3:ℤ) * zz)) + (15) := by linarith only [r14,r16,r19,r27,r33,r34,negz,d1ch0b1]
                have cg99 : 0 ≤ ((-4:ℤ) + ((-2:ℤ) * R) + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + fw + (3 * g1) + o + (4 * u19) + ((-1:ℤ) * wp) + ((-10:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg99raw; omega
                have cg100raw : 0 ≤ 2 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r17,d1ch0b0]
                have cg100 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg100raw; omega
                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                linarith only [d21a,d22bz,r16,r2,cg100,d18ch0b1,cg99,r35,r5,r44,d4ch0b0,r23,r9,r27,d19ch0b0,d23ch0b1,r6,r28,r34,r36,r50,r17,d20ch1b0,cg98]
            ·
              have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
              linarith only [d19ch0b1,r49,negz,d18ch0b1,r19,r33,r44,r34,r16,d23ch1b0z,d18ch0b0z,r27,d1ch0b1]
          ·
            have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
            have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
            linarith only [d18ch0b0z,negz,r5,r27,d1ch0b1,r19,r16,r34,r2,r33,r14,d19ch0b1,d4ch1b0,r49,r23]
        ·
          have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
          have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
          linarith only [r33,negz,r19,r27,r1,r16,r44,r49,d1ch0b1,r34,d19ch0b1,d18ch1b1,r15,d18ch1b0z,r0,r22,r12,r7]
      ·
        rcases r39 with r39h0b0 | r39h1b0
        ·
          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
          linarith only [r10,d1ch1b0z,r39h0b0]
        ·
          rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
          ·
            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
            linarith only [d13ch0b1,r10,r15,r3,d1ch1b0z,r12,r17,d12a,d13ch0b0,r39h1b0]
          ·
            rcases d9c with d9ch0b0 | d9ch1b0
            ·
              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
              have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              linarith only [d12ch1b0,r16,r28,d19ch0b0,r33,d1ch1b0z,r10,r39h1b0,d13ch1b1,negz,r32,r34,r26,r48,r14,r35,r17,r27,d9ch0b0]
            ·
              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
              have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have cg104raw : 0 ≤ 19968 * ((-48:ℤ) + ((-19:ℤ) * R) + ((-9:ℤ) * block) + ((-2:ℤ) * e2) + fw + (29 * g1) + o + th + ((-15:ℤ) * u15) + (37 * u19) + ((-1:ℤ) * wp) + ((-102:ℤ) * x) + ((-16:ℤ) * zz)) + (16984) := by linarith only [r0,r10,r14,r16,r17,r26,r27,r29,r32,r34,d15a,d1ch1b0z,r49,negz,r39h1b0,d13ch1b1,d19ch0b1,d9ch1b0,d12ch1b0]
              have cg104 : 0 ≤ ((-48:ℤ) + ((-19:ℤ) * R) + ((-9:ℤ) * block) + ((-2:ℤ) * e2) + fw + (29 * g1) + o + th + ((-15:ℤ) * u15) + (37 * u19) + ((-1:ℤ) * wp) + ((-102:ℤ) * x) + ((-16:ℤ) * zz)) := by clear * - cg104raw; omega
              have cg106raw : 0 ≤ 1208 * ((-5:ℤ) + ((-6:ℤ) * R) + ((-1:ℤ) * block) + ((-1:ℤ) * e2) + (3 * fw) + ((-1:ℤ) * g) + (6 * g1) + ((-3:ℤ) * m) + o + (2 * th) + u1 + ((-1:ℤ) * u15) + (4 * u19) + ((-1:ℤ) * wp) + ((-11:ℤ) * x) + ((-3:ℤ) * zz)) + (288) := by linarith only [r0,r10,r14,r16,r17,r19,r26,r27,r29,r32,r33,r34,d15a,negz,r39h1b0,d13ch1b1,d1ch1b1,d19ch0b1,d9ch1b0,d12ch1b0,cg104]
              have cg106 : 0 ≤ ((-5:ℤ) + ((-6:ℤ) * R) + ((-1:ℤ) * block) + ((-1:ℤ) * e2) + (3 * fw) + ((-1:ℤ) * g) + (6 * g1) + ((-3:ℤ) * m) + o + (2 * th) + u1 + ((-1:ℤ) * u15) + (4 * u19) + ((-1:ℤ) * wp) + ((-11:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg106raw; omega
              have cg107raw : 0 ≤ 1208 * ((-33:ℤ) + ((-15:ℤ) * R) + ((-6:ℤ) * block) + ((-2:ℤ) * e2) + (2 * fw) + (21 * g1) + ((-3:ℤ) * m) + o + (2 * th) + u1 + ((-9:ℤ) * u15) + (24 * u19) + ((-2:ℤ) * wp) + ((-67:ℤ) * x) + ((-11:ℤ) * zz)) + (1036) := by linarith only [r0,r10,r14,r16,r17,r19,r26,r27,r29,r32,r33,r34,d15a,negz,r39h1b0,d13ch1b1,d1ch1b1,d19ch0b1,d9ch1b0,d12ch1b0,cg104]
              have cg107 : 0 ≤ ((-33:ℤ) + ((-15:ℤ) * R) + ((-6:ℤ) * block) + ((-2:ℤ) * e2) + (2 * fw) + (21 * g1) + ((-3:ℤ) * m) + o + (2 * th) + u1 + ((-9:ℤ) * u15) + (24 * u19) + ((-2:ℤ) * wp) + ((-67:ℤ) * x) + ((-11:ℤ) * zz)) := by clear * - cg107raw; omega
              have cg110raw : 0 ≤ 716 * ((-83:ℤ) + ((-39:ℤ) * R) + ((-16:ℤ) * block) + ((-4:ℤ) * e2) + (6 * fw) + ((-2:ℤ) * g) + (55 * g1) + ((-8:ℤ) * m) + (2 * o) + (5 * th) + (3 * u1) + ((-25:ℤ) * u15) + (64 * u19) + ((-4:ℤ) * wp) + ((-175:ℤ) * x) + ((-29:ℤ) * zz)) + (608) := by linarith only [r10,r14,r16,r17,r19,r27,r33,r34,d15a,negz,r39h1b0,d13ch1b1,d1ch1b1,d12ch1b0,cg106,cg107]
              have cg110 : 0 ≤ ((-83:ℤ) + ((-39:ℤ) * R) + ((-16:ℤ) * block) + ((-4:ℤ) * e2) + (6 * fw) + ((-2:ℤ) * g) + (55 * g1) + ((-8:ℤ) * m) + (2 * o) + (5 * th) + (3 * u1) + ((-25:ℤ) * u15) + (64 * u19) + ((-4:ℤ) * wp) + ((-175:ℤ) * x) + ((-29:ℤ) * zz)) := by clear * - cg110raw; omega
              have cg112raw : 0 ≤ 716 * ((-31:ℤ) + ((-16:ℤ) * R) + ((-6:ℤ) * block) + ((-3:ℤ) * e2) + (3 * fw) + ((-2:ℤ) * g) + (22 * g1) + ((-4:ℤ) * m) + o + (3 * th) + u1 + ((-9:ℤ) * u15) + (24 * u19) + ((-2:ℤ) * wp) + ((-65:ℤ) * x) + ((-12:ℤ) * zz)) + (412) := by linarith only [r10,r14,r16,r17,r19,r27,r33,r34,d15a,negz,r39h1b0,d13ch1b1,d1ch1b1,d12ch1b0,cg106,cg107]
              have cg112 : 0 ≤ ((-31:ℤ) + ((-16:ℤ) * R) + ((-6:ℤ) * block) + ((-3:ℤ) * e2) + (3 * fw) + ((-2:ℤ) * g) + (22 * g1) + ((-4:ℤ) * m) + o + (3 * th) + u1 + ((-9:ℤ) * u15) + (24 * u19) + ((-2:ℤ) * wp) + ((-65:ℤ) * x) + ((-12:ℤ) * zz)) := by clear * - cg112raw; omega
              have cg113raw : 0 ≤ 316 * ((-48:ℤ) + ((-25:ℤ) * R) + ((-9:ℤ) * block) + ((-5:ℤ) * e2) + (5 * fw) + ((-2:ℤ) * g) + (33 * g1) + ((-6:ℤ) * m) + (2 * o) + (4 * th) + (2 * u1) + ((-15:ℤ) * u15) + (36 * u19) + ((-4:ℤ) * wp) + ((-98:ℤ) * x) + ((-18:ℤ) * zz)) + (236) := by linarith only [r0,r14,r16,r17,r19,r26,r27,r29,r32,r33,r34,d15a,r39h1b0,d13ch1b1,d1ch1b1,d9ch1b0,d12ch1b0,cg106,cg107,cg110]
              have cg113 : 0 ≤ ((-48:ℤ) + ((-25:ℤ) * R) + ((-9:ℤ) * block) + ((-5:ℤ) * e2) + (5 * fw) + ((-2:ℤ) * g) + (33 * g1) + ((-6:ℤ) * m) + (2 * o) + (4 * th) + (2 * u1) + ((-15:ℤ) * u15) + (36 * u19) + ((-4:ℤ) * wp) + ((-98:ℤ) * x) + ((-18:ℤ) * zz)) := by clear * - cg113raw; omega
              have cg117raw : 0 ≤ 1160 * ((-47:ℤ) + ((-25:ℤ) * R) + ((-8:ℤ) * block) + ((-5:ℤ) * e2) + (5 * fw) + ((-2:ℤ) * g) + (33 * g1) + ((-7:ℤ) * m) + (2 * o) + (4 * th) + (2 * u1) + ((-15:ℤ) * u15) + (34 * u19) + ((-4:ℤ) * wp) + ((-94:ℤ) * x) + ((-18:ℤ) * zz)) + (988) := by linarith only [r14,r16,r17,r19,r27,r33,r34,d15a,r49,r39h1b0,d13ch1b1,d1ch1b1,d19ch0b1,d12ch1b0,cg107,cg112,cg113]
              have cg117 : 0 ≤ ((-47:ℤ) + ((-25:ℤ) * R) + ((-8:ℤ) * block) + ((-5:ℤ) * e2) + (5 * fw) + ((-2:ℤ) * g) + (33 * g1) + ((-7:ℤ) * m) + (2 * o) + (4 * th) + (2 * u1) + ((-15:ℤ) * u15) + (34 * u19) + ((-4:ℤ) * wp) + ((-94:ℤ) * x) + ((-18:ℤ) * zz)) := by clear * - cg117raw; omega
              have cg122raw : 0 ≤ 132 * ((-19:ℤ) + ((-11:ℤ) * R) + ((-3:ℤ) * block) + ((-4:ℤ) * e2) + (2 * fw) + ((-2:ℤ) * g) + (15 * g1) + ((-5:ℤ) * m) + o + (3 * th) + u1 + ((-20:ℤ) * u15) + (12 * u19) + ((-2:ℤ) * wp) + ((-35:ℤ) * x) + ((-8:ℤ) * zz)) + (44) := by linarith only [r10,r14,r16,r17,r19,r27,r33,r34,d15a,r49,r39h1b0,d13ch1b1,d1ch1b1,d19ch0b1,d12ch1b0,cg112,cg117]
              have cg122 : 0 ≤ ((-19:ℤ) + ((-11:ℤ) * R) + ((-3:ℤ) * block) + ((-4:ℤ) * e2) + (2 * fw) + ((-2:ℤ) * g) + (15 * g1) + ((-5:ℤ) * m) + o + (3 * th) + u1 + ((-20:ℤ) * u15) + (12 * u19) + ((-2:ℤ) * wp) + ((-35:ℤ) * x) + ((-8:ℤ) * zz)) := by clear * - cg122raw; omega
              have cg125raw : 0 ≤ 12 * (fw + ((-1:ℤ) * g) + ((-1:ℤ) * m) + (2 * th) + u1) + (8) := by linarith only [r10,r17,r19,r33,d1ch1b0z,d1ch1b1]
              have cg125 : 0 ≤ (fw + ((-1:ℤ) * g) + ((-1:ℤ) * m) + (2 * th) + u1) := by clear * - cg125raw; omega
              have cg134raw : 0 ≤ 192 * ((-9:ℤ) + ((-9:ℤ) * R) + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + (3 * fw) + ((-1:ℤ) * g) + (9 * g1) + ((-8:ℤ) * m) + o + (5 * th) + (2 * u1) + ((-9:ℤ) * u15) + (4 * u19) + ((-2:ℤ) * wp) + ((-11:ℤ) * x) + ((-4:ℤ) * zz)) + (184) := by linarith only [r0,r10,r14,r17,r19,r26,r27,r29,r32,r33,r34,d15a,r39h1b0,d13ch1b1,d1ch1b1,d9ch1b0,d12ch1b0,cg122,cg125]
              have cg134 : 0 ≤ ((-9:ℤ) + ((-9:ℤ) * R) + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + (3 * fw) + ((-1:ℤ) * g) + (9 * g1) + ((-8:ℤ) * m) + o + (5 * th) + (2 * u1) + ((-9:ℤ) * u15) + (4 * u19) + ((-2:ℤ) * wp) + ((-11:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg134raw; omega
              have cg135raw : 0 ≤ 36 * ((-1:ℤ) + ((-3:ℤ) * R) + ((-1:ℤ) * e2) + (2 * fw) + ((-2:ℤ) * g) + (3 * g1) + ((-5:ℤ) * m) + (4 * th) + (2 * u1) + ((-2:ℤ) * u15) + ((-1:ℤ) * wp) + ((-2:ℤ) * x) + ((-2:ℤ) * zz)) + (8) := by linarith only [r10,r14,r16,r17,r19,r27,r33,r34,r49,r39h1b0,d13ch1b1,d1ch1b1,d19ch0b1,d12ch1b0,cg125,cg134]
              have cg135 : 0 ≤ ((-1:ℤ) + ((-3:ℤ) * R) + ((-1:ℤ) * e2) + (2 * fw) + ((-2:ℤ) * g) + (3 * g1) + ((-5:ℤ) * m) + (4 * th) + (2 * u1) + ((-2:ℤ) * u15) + ((-1:ℤ) * wp) + ((-2:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg135raw; omega
              have cg140raw : 0 ≤ 52 * ((-3:ℤ) + ((-6:ℤ) * R) + ((-2:ℤ) * e2) + (3 * fw) + ((-2:ℤ) * g) + (7 * g1) + ((-9:ℤ) * m) + o + (5 * th) + (3 * u1) + ((-14:ℤ) * u15) + ((-1:ℤ) * wp) + ((-4:ℤ) * x) + ((-4:ℤ) * zz)) + (40) := by linarith only [r10,r14,r16,r17,r19,r27,r33,r34,d15a,r49,r39h1b0,d13ch1b1,d1ch1b1,d19ch0b1,d12ch1b0,cg122,cg135]
              have cg140 : 0 ≤ ((-3:ℤ) + ((-6:ℤ) * R) + ((-2:ℤ) * e2) + (3 * fw) + ((-2:ℤ) * g) + (7 * g1) + ((-9:ℤ) * m) + o + (5 * th) + (3 * u1) + ((-14:ℤ) * u15) + ((-1:ℤ) * wp) + ((-4:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg140raw; omega
              have cg142raw : 0 ≤ 52 * ((-5:ℤ) + ((-4:ℤ) * R) + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + (5 * g1) + ((-4:ℤ) * m) + (3 * th) + u1 + ((-6:ℤ) * u15) + (2 * u19) + ((-1:ℤ) * wp) + ((-8:ℤ) * x) + ((-3:ℤ) * zz)) + (16) := by linarith only [r10,r14,r16,r17,r19,r27,r33,r34,d15a,r49,r39h1b0,d13ch1b1,d1ch1b1,d19ch0b1,d12ch1b0,cg122,cg135]
              have cg142 : 0 ≤ ((-5:ℤ) + ((-4:ℤ) * R) + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + (5 * g1) + ((-4:ℤ) * m) + (3 * th) + u1 + ((-6:ℤ) * u15) + (2 * u19) + ((-1:ℤ) * wp) + ((-8:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg142raw; omega
              have cg144raw : 0 ≤ 24 * ((-3:ℤ) + ((-11:ℤ) * R) + ((-2:ℤ) * e2) + (6 * fw) + ((-2:ℤ) * g) + (11 * g1) + ((-13:ℤ) * m) + (2 * o) + (7 * th) + (4 * u1) + ((-25:ℤ) * u15) + ((-2:ℤ) * wp) + ((-3:ℤ) * x) + ((-5:ℤ) * zz)) + (12) := by linarith only [r0,r10,r14,r17,r19,r26,r27,r29,r32,r33,r34,d15a,r39h1b0,d13ch1b1,d1ch1b1,d9ch1b0,d12ch1b0,cg140]
              have cg144 : 0 ≤ ((-3:ℤ) + ((-11:ℤ) * R) + ((-2:ℤ) * e2) + (6 * fw) + ((-2:ℤ) * g) + (11 * g1) + ((-13:ℤ) * m) + (2 * o) + (7 * th) + (4 * u1) + ((-25:ℤ) * u15) + ((-2:ℤ) * wp) + ((-3:ℤ) * x) + ((-5:ℤ) * zz)) := by clear * - cg144raw; omega
              linarith only [cg144,cg142,r14,r27,d19ch0b1,r41,d13ch1b1,r17,r39h1b0,d12ch1b0,d1ch1b1,r10,r34,r33,r16,r19]
    ·
      rcases d5c with d5ch0b0 | d5ch1b0
      ·
        rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
        ·
          rcases d4c with d4ch0b0 | d4ch1b0
          ·
            rcases d8c with d8ch0b0 | d8ch1b0
            ·
              have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
              have cg149raw : 0 ≤ 54 * ((-39:ℤ) + ((-18:ℤ) * R) + V + ((-8:ℤ) * block) + ((-2:ℤ) * e2) + fw + (26 * g1) + (2 * k) + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + o + (34 * u19) + ((-1:ℤ) * wp) + ((-92:ℤ) * x) + ((-15:ℤ) * zz)) + (3) := by linarith only [r0,r13,r16,r27,r28,r29,r31,r33,r34,r35,r48,r49,negz,d19ch1b0z,d19ch1b1,d8ch0b0]
              have cg149 : 0 ≤ ((-39:ℤ) + ((-18:ℤ) * R) + V + ((-8:ℤ) * block) + ((-2:ℤ) * e2) + fw + (26 * g1) + (2 * k) + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + o + (34 * u19) + ((-1:ℤ) * wp) + ((-92:ℤ) * x) + ((-15:ℤ) * zz)) := by clear * - cg149raw; omega
              have cg150raw : 0 ≤ 54 * (5 + ((-2:ℤ) * R) + V + block + ((-1:ℤ) * e2) + (2 * fw) + g1 + (2 * k) + ((-1:ℤ) * kr) + ((-1:ℤ) * loss) + o + ((-1:ℤ) * u19) + ((-1:ℤ) * wp) + (3 * x)) + (53) := by linarith only [r0,r13,r16,r27,r28,r29,r31,r33,r34,r35,r48,r49,negz,d19ch1b0z,d19ch1b1,d8ch0b0]
              have cg150 : 0 ≤ (5 + ((-2:ℤ) * R) + V + block + ((-1:ℤ) * e2) + (2 * fw) + g1 + (2 * k) + ((-1:ℤ) * kr) + ((-1:ℤ) * loss) + o + ((-1:ℤ) * u19) + ((-1:ℤ) * wp) + (3 * x)) := by clear * - cg150raw; omega
              linarith only [r0,r6,r14,r28,d8b,r29,r34,r33,r49,d19ch1b0z,d1ch0b1,r23,r19,d8ch0b0,d19ch1b1,cg149,cg150,r16,r35,r27,r26,d4ch0b0]
            ·
              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
              ·
                rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
                ·
                  rcases d11c with d11ch0b0 | d11ch1b0
                  ·
                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                    ·
                      rcases d20c with d20ch0b0 | d20ch1b0
                      ·
                        have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                        have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                        linarith only [r50,negz,r12,r44,r38,r1,d23ch0b1,r36,r15,d5ch0b0,r31,d8ch1b0,r34,d20ch0b0,d11ch0b0,d22bz,d21a,r27,d18ch0b0z,d18ch0b1,d19ch1b0z,r26,r6,r3,r24,r35,r28,r16]
                      ·
                        have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                        linarith only [r5,r27,d20ch1b0,r28,r48,r31,r33,negz,r2,d18ch0b1,d8ch1b0,r35,d19ch1b0z,d21a,d22bz,r34,r36,r26,r3,r50,d23ch0b1,r16,r44]
                    ·
                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                      have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      linarith only [r38,r33,r31,r16,d23ch1b0z,d19ch1b1,r35,d1ch0b1,r34,r15,r12,r27,r26,r1,r19,d18ch0b1,r3,d8ch1b0,d18ch0b0z,negz,r44,d11ch0b0,r49]
                  ·
                    rcases d9c with d9ch0b0 | d9ch1b0
                    ·
                      rcases d6c with d6ch0b0 | d6ch1b0
                      ·
                        rcases d14c with d14ch0b0 | d14ch1b0
                        ·
                          rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                          ·
                            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r34,r28,r26,d22bz,d18ch0b0z,d20ch0b0,d5ch0b0,r15,r16,r12,r50,r44,r3,d19ch1b0z,d23ch0b1,d13ch0b0,r24,d21a,r35,d12b,d18ch0b1,d8ch1b0,r1,negz,r36,r27,r6,r31]
                              ·
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r36,r27,r9,r44,d20ch1b0,r34,r16,d22bz,d19ch1b0z,r17,r28,r5,r26,r33,r50,d8ch1b0,r2,d23ch0b1,r10,d1ch0b1,r35,r31,negz,d18ch0b1,d21a,r19]
                            ·
                              have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                              linarith only [r12,r3,r31,negz,d8ch1b0,d1ch0b1,r27,r15,r16,r1,d19ch1b1,r44,r26,d18ch0b0z,d23ch1b0z,r19,d12b,d13ch0b0,r35,r49,d18ch0b1,r33,r34]
                          ·
                            rcases d10c with d10ch0b0 | d10ch1b0
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [r34,d22bz,r36,d14ch0b0,r44,r26,d20ch0b0,r16,d8a,r50,d19ch1b0z,r27,d14b,r35,r31,d8ch1b0,r0,negz,d0bz,d18ch0b1,d23ch0b1,r28,r6,d11ch1b0,r38,r29,d10ch0b0,r17,d21a,r18]
                                ·
                                  have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d13ch1b0z : ((-1:ℤ) + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  linarith only [negz,r34,r16,r26,r50,r6,r27,d21a,d9ch0b0,r35,r36,r5,d22bz,d23ch0b1,d20ch1b0,d4ch0b0,r2,r33,d13ch1b0z,r14,r0,r23,d12ch1b0,r48,r32,r28]
                              ·
                                have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                linarith only [r26,r31,negz,r27,r34,r10,r18,d10ch0b0,d11ch1b0,d14ch0b0,r16,r49,d14b,r38,r17,r28,d8ch1b0,d0bz,r44,d23ch1b0z,d18ch0b1,r35,d19ch1b1]
                            ·
                              rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                              ·
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [d10a,r15,r9,r12,d10ch1b0,d17ch0b0z,r17,d2ch0b0,d0a]
                              ·
                                have d13ch1b0z : ((-1:ℤ) + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                have cg152raw : 0 ≤ 4 * ((-3:ℤ) + ((-1:ℤ) * R) + ((-1:ℤ) * a) + ((-1:ℤ) * g) + g1 + h + ((-2:ℤ) * m) + ((-1:ℤ) * o) + th + ((-1:ℤ) * u0) + u11 + ((-1:ℤ) * zz)) + (3) := by linarith only [r11,r14,r15,r17,d0a,d11b,r38,d1ch0b0,d12ch1b0,d10ch1b0,d13ch1b0z]
                                have cg152 : 0 ≤ ((-3:ℤ) + ((-1:ℤ) * R) + ((-1:ℤ) * a) + ((-1:ℤ) * g) + g1 + h + ((-2:ℤ) * m) + ((-1:ℤ) * o) + th + ((-1:ℤ) * u0) + u11 + ((-1:ℤ) * zz)) := by clear * - cg152raw; omega
                                linarith only [r38,d2ch0b0,d17ch1b1,cg152,d18ch0b1,r44,r43,r15,d11ch1b0,r3,d10a,d10ch1b0]
                        ·
                          have cg154raw : 0 ≤ 2 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r17,d1ch0b0]
                          have cg154 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg154raw; omega
                          linarith only [r17,d14ch1b0,r9,d18ch0b1,r16,r44,d0a,d14a,cg154]
                      ·
                        rcases d10c with d10ch0b0 | d10ch1b0
                        ·
                          rcases r37 with r37h0b0 | r37h1b0
                          ·
                            have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                            linarith only [d18ch0b0z,r37h0b0]
                          ·
                            rcases r39 with r39h0b0 | r39h1b0
                            ·
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              linarith only [d19ch1b0z,d18ch0b1,r27,r44,d10ch0b0,r39h0b0,r34,r16,d8ch1b0,r35,r26,r24,r31,r38,r37h1b0,d11ch1b0,d5ch0b0]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d8ch1b0,d18ch0b0z,r50,r17,r36,r27,d22bz,r38,d19ch1b0z,d23ch0b1,r34,r19,d11ch1b0,d21a,r26,r35,r10,r28,d1ch0b1,r14,r6,r16,negz,r31,r33,d20ch0b0,r0,d10ch0b0]
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d1ch0b1,r31,r27,r33,d5ch0b0,r24,r28,r26,r35,r5,r16,r19,d23ch0b1,r36,d8ch1b0,d19ch1b0z,d18ch0b1,d22bz,negz,r44,r37h1b0,r34,d21a,d20ch1b0,r2,r50]
                              ·
                                have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                linarith only [r35,d5ch0b0,negz,d18ch0b0z,r44,r31,d1ch0b1,r49,r34,r37h1b0,r24,r33,r19,r16,d18ch0b1,d8ch1b0,d23ch1b0z,r26,r27,d19ch1b1]
                        ·
                          rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                          ·
                            have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                            linarith only [d0a,r9,d10ch1b0,r17,d10a,d2ch0b0,r12,r15,d17ch0b0z]
                          ·
                            have cg155raw : 0 ≤ 2 * ((-1:ℤ) + (2 * R) + ((-2:ℤ) * g1) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + u11) + (1) := by linarith only [r11,r14,r15,d11b,r38,d10ch1b0]
                            have cg155 : 0 ≤ ((-1:ℤ) + (2 * R) + ((-2:ℤ) * g1) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + u11) := by clear * - cg155raw; omega
                            linarith only [d10ch1b0,d17ch1b1,r43,d12ch1b0,r15,d12a,d11ch1b0,r44,d18ch0b1,cg155]
                    ·
                      have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                      linarith only [r44,r34,d18ch0b1,r48,r33,negz,d9ch1b0,r32,r29,r16,r31,r19,d1ch0b1,r35,r27,d19ch1b0z,d8ch1b0,r0,r28,d19ch1b1,r49]
                ·
                  rcases d9c with d9ch0b0 | d9ch1b0
                  ·
                    rcases d6c with d6ch0b0 | d6ch1b0
                    ·
                      rcases d7c with d7ch0b0 | d7ch1b0
                      ·
                        rcases d11c with d11ch0b0 | d11ch1b0
                        ·
                          rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d2ch1b0z : ((-2:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              linarith only [r7,r27,r14,d11ch0b0,d8ch1b0,d23ch0b1,d20ch0b0,d0bz,r17,r26,r16,r9,r38,d2ch1b0z,r6,d19ch1b0z,r31,r35,r15,d18ch0b0z,r34,r36,r28,negz,r50,r12,r22,d22bz,r1,d21a]
                            ·
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              have d2ch1b0z : ((-2:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                              have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              linarith only [r1,r15,d1ch0b1,d19ch1b0z,r12,r38,r33,d11ch0b0,r31,r28,r16,d2ch1b0z,r44,negz,d0bz,d21a,r35,r36,d23ch0b1,r27,r26,r34,r17,r19,d18ch0b1,r50,d22bz,r5,r9,d20ch1b0,d8ch1b0]
                          ·
                            have d2ch1b0z : ((-2:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r9,r15,d2ch1b0z,r1,d18ch0b1,r16,r12,r17,r26,d11ch0b0,d0bz,d8ch1b0,r19,d23ch1b0z,r35,r34,r38,d1ch0b1,negz,r31,r44,r3,r27,r49,d19ch1b1,r33]
                        ·
                          rcases r37 with r37h0b0 | r37h1b0
                          ·
                            have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                            linarith only [r37h0b0,d18ch0b0z]
                          ·
                            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [d5ch0b0,r19,r33,d1ch0b1,negz,d19ch1b1,r16,d8ch1b0,d22bz,r24,r37h1b0,r31,r34,d20ch0b0,r27,r0,r26,d21a,d18ch0b1,r44,d23ch0b1,d19ch1b0z,r35,r49,r36,r28,r50]
                              ·
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [d8ch1b0,r19,r50,d20ch1b0,r44,r26,r2,r34,d5ch0b0,d1ch0b1,d22bz,r5,r27,r36,r24,negz,d21a,d18ch0b1,r33,d19ch1b0z,r37h1b0,r31,r28,r16,d23ch0b1,r35]
                            ·
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                              linarith only [r33,r24,r37h1b0,r31,r35,d18ch0b0z,d5ch0b0,r44,r27,r26,d1ch0b1,r19,d8ch1b0,negz,r16,r34,d19ch1b1,d23ch1b0z,r49,d18ch0b1]
                      ·
                        rcases r37 with r37h0b0 | r37h1b0
                        ·
                          have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                          linarith only [d18ch0b0z,r37h0b0]
                        ·
                          rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              linarith only [r35,d19ch1b1,d23ch0b1,d18ch0b1,r0,r34,r24,r28,r37h1b0,d5ch0b0,r49,d22bz,negz,r26,d7ch1b0,d1ch0b1,d7a,r50,r27,d19ch1b0z,r36,r16,d20ch0b0,r33,r19,d21a,r44]
                            ·
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r44,d18ch0b1,r34,d5ch0b0,r35,d19ch1b0z,d21a,r33,r24,r27,r2,r36,r28,r16,d7ch1b0,r26,d23ch0b1,r19,d7a,r5,d20ch1b0,r50,r37h1b0,d22bz,negz,d1ch0b1]
                          ·
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                            have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r16,d7a,r35,d19ch1b1,r33,r27,r34,r44,r49,d5ch0b0,r26,r37h1b0,d23ch1b0z,d18ch0b0z,d7ch1b0,d1ch0b1,r19,negz,d18ch0b1,r24]
                    ·
                      rcases d20c with d20ch0b0 | d20ch1b0
                      ·
                        rcases r37 with r37h0b0 | r37h1b0
                        ·
                          have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                          linarith only [r37h0b0,d18ch0b0z]
                        ·
                          rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                          ·
                            have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            linarith only [r28,negz,r34,r0,r44,d20ch0b0,r36,d5ch0b0,d23ch0b1,r27,r19,r50,d19ch1b1,d19ch1b0z,r35,d21a,d8ch1b0,r31,r26,d22bz,r33,r49,d18ch0b1,r24,d1ch0b1,r16,r37h1b0]
                          ·
                            have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            linarith only [r19,r44,r35,d1ch0b1,r24,r27,r37h1b0,negz,d8ch1b0,d18ch0b0z,r16,d23ch1b0z,d19ch1b1,d5ch0b0,r31,r33,r26,r49,d18ch0b1,r34]
                      ·
                        rcases r37 with r37h0b0 | r37h1b0
                        ·
                          have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                          linarith only [r37h0b0,d18ch0b0z]
                        ·
                          rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                          ·
                            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r36,r27,r50,d23ch0b1,d19ch1b0z,r12,r19,r28,r26,r16,r44,r0,d21a,d1ch0b1,d22bz,r5,r33,d5ch0b0,r24,r35,r37h1b0,negz,r15,r34,d8ch1b0,d20ch1b0,r31,r1,d18ch0b1]
                          ·
                            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [d19ch1b0z,d5ch0b0,r26,r27,r44,r31,r49,r35,d23ch1b0z,d1ch0b1,r24,negz,d18ch0b1,d19ch1b1,d8ch1b0,r37h1b0,r19,r34,r33,r16]
                  ·
                    have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d2ch1b0z : ((-2:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    linarith only [r17,r34,negz,d9a,r27,r49,d2ch1b0z,r33,r9,r35,r0,d8ch1b0,d19ch1b1,d18ch0b1,r16,r1,r44,d9ch1b0,r29,d0bz,r26,r31,r19,d1ch0b1]
              ·
                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                linarith only [r35,r33,r16,r1,r31,d19ch1b1,r28,r34,d19ch1b0z,r12,r26,d18ch1b0z,r13,r15,r27,r47,r0,r49,r3,d8ch1b0,negz]
          ·
            have cg160raw : 0 ≤ 300 * ((-1:ℤ) + ((-2:ℤ) * R) + (2 * g1) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * yy)) + (150) := by linarith only [r12,r13,r15,d12a,d12ch1b0]
            have cg160 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * R) + (2 * g1) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * yy)) := by clear * - cg160raw; omega
            have cg161raw : 0 ≤ 2 * ((-1:ℤ) + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + g1 + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy)) + (1) := by linarith only [r0,r9,r13,r15,r16,cg160]
            have cg161 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + g1 + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy)) := by clear * - cg161raw; omega
            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
            have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
            linarith only [d19ch1b1,r23,r34,r0,cg161,r5,d19ch1b0z,r48,r28,d4ch1b0,r15,r12,negz,r27,r16,r1,r35,r33,r49,r13]
        ·
          rcases r20 with r20h0b0 | r20h1b0
          ·
            rcases d8c with d8ch0b0 | d8ch1b0
            ·
              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              linarith only [r20h0b0,d1ch1b0z,d1ch1b1,d8b,r27,r35,d19ch1b1,r49,r17,r26,d8ch0b0,r33,r34,r16,r29,r28,d0bz,r19,r18,negz,r0,r13]
            ·
              rcases d4c with d4ch0b0 | d4ch1b0
              ·
                rcases d9c with d9ch0b0 | d9ch1b0
                ·
                  rcases r39 with r39h0b0 | r39h1b0
                  ·
                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                    linarith only [d1ch1b0z,r10,r39h0b0]
                  ·
                    rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                    ·
                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      linarith only [r17,r12,d12a,d1ch1b0z,r15,r20h0b0,d13ch0b1,r3,d13ch0b0,r39h1b0,d0bz]
                    ·
                      rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
                      ·
                        rcases d7c with d7ch0b0 | d7ch1b0
                        ·
                          rcases r37 with r37h0b0 | r37h1b0
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [d0bz,r26,r34,r39h1b0,r20h0b0,d13ch1b1,r15,r29,r12,r28,d8a,r17,d1ch1b0z,r49,r3,r47,d7b,d8ch1b0,r22,d12a,r27,r16,r37h0b0,r7,r33,d12ch1b0,d7ch0b0,negz]
                          ·
                            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r6,d1ch1b1,r21,r18,r50,r36,d20ch0b0,d21a,r28,d2ch0b1,d3a,d0bz,d22bz,r33,r14,d1ch1b0z,r7,r16,r17,r0,r2,negz,r35,d23ch0b1,r22,r20h0b0,r19,r27,r34]
                              ·
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                linarith only [d0bz,r15,r18,negz,r12,d12a,r0,d1ch1b1,r34,r35,r22,r20h0b0,r16,d1ch1b0z,r50,r7,d12ch1b0,r5,r33,r28,r27,d21a,d23ch0b1,d20ch1b0,d22bz,r19,r14,r36]
                            ·
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r35,d1ch1b0z,r47,d23ch1b0z,d0bz,r16,r33,r20h0b0,r49,r37h1b0,r28,r24,r27,r31,r17,negz,d8ch1b0,d19ch1b1,r26,r13,r34,d5ch0b0]
                        ·
                          rcases d6c with d6ch0b0 | d6ch1b0
                          ·
                            rcases r37 with r37h0b0 | r37h1b0
                            ·
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r13,r3,r33,r37h0b0,r16,d13ch1b1,d9b,d9ch0b0,r22,d12a,d12ch1b0,r8,r39h1b0,r29,r34,r15,r49,r17,r47,r27,r12,d1ch1b0z,negz,r7,r28]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [r21,d21a,r6,d20ch0b0,d23ch0b1,r33,r27,r36,r35,d3a,d1ch1b1,r0,r50,r14,r19,r7,r28,r20h0b0,r2,r22,r34,d2ch0b1,d22bz,r18,d1ch1b0z,negz,d0bz,r16,r17]
                                ·
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [r7,r19,r18,r33,d1ch1b0z,r5,r27,d12ch1b0,r14,r28,d1ch1b1,r50,negz,d22bz,d23ch0b1,r16,r0,r20h0b0,d12a,r22,r35,d21a,d0bz,r34,d20ch1b0,r15,r12,r36]
                              ·
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                linarith only [r47,d7ch1b0,d1ch1b0z,r49,d0bz,r26,r17,d19ch1b1,negz,d23ch1b0z,d7a,r35,r24,r37h1b0,r20h0b0,d5ch0b0,r28,r27,r13,r34,r33,r16]
                          ·
                            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                linarith only [d13ch1b1,d0bz,r28,r6,negz,d1ch1b1,r20h0b0,d12ch1b0,r14,r34,r18,r35,r39h1b0,r33,d20ch0b0,d22bz,r36,r19,d23ch0b1,r0,r49,d21a,r27,d1ch1b0z,r16,d19ch1b1,r50]
                              ·
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [d23ch0b1,r39h1b0,d13ch1b1,r14,r18,d1ch1b1,r34,r5,d12ch1b0,r1,r50,r20h0b0,r15,d22bz,r12,d0bz,r35,r27,r46,r28,d1ch1b0z,r19,r33,negz,r16,d20ch1b0,d21a]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r3,r34,r22,r39h1b0,r29,d9b,r7,d1ch1b0z,d12a,r13,d12ch1b0,r27,r16,negz,d13ch1b1,r47,r28,r49,r17,r37h0b0,r33,r12,r15,d9ch0b0,r8]
                              ·
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                linarith only [r17,r27,d0bz,d5ch0b0,d23ch1b0z,d7ch1b0,r16,r24,r28,r20h0b0,r35,negz,r34,r49,r33,d19ch1b1,d7a,d1ch1b0z,r13,r26,r37h1b0,r47]
                      ·
                        rcases r37 with r37h0b0 | r37h1b0
                        ·
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d2ch1b0z : ((-2:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                          linarith only [r34,d9ch0b0,r0,r37h0b0,r26,d0bz,r33,negz,r27,r13,r16,r15,r28,d9b,r29,d2ch1b0z,r47,r32,d12a,d1ch1b0z,r12,r8,d12ch1b0,r49,r17]
                        ·
                          rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r16,d20ch0b0,d13ch1b1,d22bz,r34,r39h1b0,d12ch1b0,d1ch1b0z,r28,r18,r20h0b0,r27,r6,d23ch0b0z,r36,r35,r50,d0bz,r19,d21a,r33,r0,negz,d1ch1b1,d23ch0b1,r14]
                            ·
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [d1ch1b1,d0bz,r50,r27,r39h1b0,r18,r5,d22bz,d23ch0b1,d13ch1b1,d21a,r19,d1ch1b0z,r2,r33,d20ch1b0,r16,r20h0b0,r35,r14,r34,r28,d12ch1b0,negz,r36]
                          ·
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            linarith only [r33,d23ch1b0z,r49,d19ch1b1,r24,r20h0b0,negz,d0bz,d5ch0b0,r47,r27,r31,r16,d1ch1b0z,r28,r17,r34,r37h1b0,r26,r13,r35,d8ch1b0]
                ·
                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                  have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  linarith only [r35,r29,d9a,d9ch1b0,r16,r33,r0,d0bz,r28,r27,r34,r20h0b0,r18,d1ch1b0z,r13,r49,d1ch1b1,negz,r19,d19ch1b1]
              ·
                have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                linarith only [r28,r18,r13,r16,r5,r49,r19,r34,r27,r20h0b0,r15,r23,r35,r12,r33,negz,d0bz,r0,d1ch1b0z,d19ch1b1,r1,d4ch1b0,d1ch1b1]
          ·
            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
            have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
            have cg166raw : 0 ≤ 120 * ((-48:ℤ) + ((-21:ℤ) * R) + V + ((-9:ℤ) * block) + ((-1:ℤ) * e2) + (2 * fw) + (29 * g1) + k + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + o + th + u1 + (40 * u19) + ((-1:ℤ) * wp) + ((-105:ℤ) * x) + ((-15:ℤ) * zz)) + (73) := by linarith only [r0,r13,r16,d0bz,r18,r19,r27,r28,r33,r34,r35,r49,negz,d19ch1b0z,d19ch1b1,d1ch1b0z,d1ch1b1,r20h1b0]
            have cg166 : 0 ≤ ((-48:ℤ) + ((-21:ℤ) * R) + V + ((-9:ℤ) * block) + ((-1:ℤ) * e2) + (2 * fw) + (29 * g1) + k + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + o + th + u1 + (40 * u19) + ((-1:ℤ) * wp) + ((-105:ℤ) * x) + ((-15:ℤ) * zz)) := by clear * - cg166raw; omega
            have cg170raw : 0 ≤ 120 * (((-1:ℤ) * e2) + fw + o + u1) + (60) := by linarith only [r13,r16,r19,r33,d1ch1b0z,d1ch1b1]
            have cg170 : 0 ≤ (((-1:ℤ) * e2) + fw + o + u1) := by clear * - cg170raw; omega
            have cg171raw : 0 ≤ 42 * ((-20:ℤ) + ((-11:ℤ) * R) + V + ((-3:ℤ) * block) + ((-3:ℤ) * e2) + (3 * fw) + (13 * g1) + k + ((-1:ℤ) * kr) + ((-4:ℤ) * m) + (2 * o) + (2 * th) + u0 + (2 * u1) + (17 * u19) + ((-2:ℤ) * wp) + ((-42:ℤ) * x) + ((-7:ℤ) * zz)) + (20) := by linarith only [r0,r16,d0bz,r18,r27,r28,r33,r34,r35,r48,r49,d19ch1b0z,d19ch1b1,d1ch1b1,r20h1b0,cg166,cg170]
            have cg171 : 0 ≤ ((-20:ℤ) + ((-11:ℤ) * R) + V + ((-3:ℤ) * block) + ((-3:ℤ) * e2) + (3 * fw) + (13 * g1) + k + ((-1:ℤ) * kr) + ((-4:ℤ) * m) + (2 * o) + (2 * th) + u0 + (2 * u1) + (17 * u19) + ((-2:ℤ) * wp) + ((-42:ℤ) * x) + ((-7:ℤ) * zz)) := by clear * - cg171raw; omega
            linarith only [d19ch1b0z,r49,d0bz,r35,r13,r19,r34,r18,negz,r27,d19ch1b1,r48,r20h1b0,r28,cg171,r0,d1ch1b1,r16,r33]
      ·
        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
        have negz : ((-50:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
        have cg177raw : 0 ≤ 84 * ((-6:ℤ) + ((-6:ℤ) * R) + ((-2:ℤ) * block) + ((-1:ℤ) * e2) + (2 * fw) + (8 * g1) + (3 * k) + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + o + (8 * u19) + ((-1:ℤ) * wp) + ((-24:ℤ) * x) + ((-4:ℤ) * zz)) + (72) := by linarith only [r9,r13,r16,d0bz,r18,r27,r28,r33,r34,r35,r48,negz,d19ch1b0z]
        have cg177 : 0 ≤ ((-6:ℤ) + ((-6:ℤ) * R) + ((-2:ℤ) * block) + ((-1:ℤ) * e2) + (2 * fw) + (8 * g1) + (3 * k) + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + o + (8 * u19) + ((-1:ℤ) * wp) + ((-24:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg177raw; omega
        linarith only [r13,r1,d19ch1b0z,r9,r27,d5ch1b0,r18,r35,d5a,r28,r33,cg177,d19ch1b1,r48,d0bz,r34,r16,r5,r49,r12,r15,r0]
theorem siteCutOne (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc block : ℤ)
    (h0 : (a ≥ 0))
    (h1 : (h ≥ (-1:ℤ)))
    (h2 : (o ≥ (-1:ℤ)))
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
    (h18 : (k ≥ ((2 * ((m + 1) / 2)) - 2)))
    (h19 : (loss ≤ ((if (((2 * m) - th) ≤ 0) then 0 else ((2 * m) - th)) + 2)))
    (h20 : ((((m + 1) / 2) > (th - m)) → ((((th - m) - 1) - a) = (2 * R))))
    (h21 : ((((g - 1) - R) - (((if ((((th - ((m + 1) / 2)) - h) - 1) ≤ 0) then 0 else (((th - ((m + 1) / 2)) - h) - 1)) + 1) / 2)) ≤ P))
    (h22 : (P = (e2 + (2 * wp))))
    (h23 : ((if ((g + zd) ≤ (g1 + yd)) then (g + zd) else (g1 + yd)) ≤ wp))
    (h24 : ((if (wp ≤ (g1 + yd)) then wp else (g1 + yd)) ≤ (g + zd)))
    (h26 : (fw = ((sr - o) - g)))
    (h27 : (fw = ((wp + R) - g1)))
    (h28 : (k = (2 * kr)))
    (h29 : (po = (a + (2 * R))))
    (h31 : ((if (po ≤ sr) then po else sr) ≤ kr))
    (h32 : ((if (kr ≤ po) then kr else po) ≤ sr))
    (h33 : (loss = (-(o + (2 * fw)))))
    (h34 : (x = (e2 + wp)))
    (h35 : (V = (kr - (2 * x))))
    (h36 : (sc = ((k + R) - g1)))
    (h37 : ((g1 = 0) ∨ (zd = 0)))
    (h38 : ((-(if ((a + 3) ≥ (if ((((4 * m) + 4) - 1) ≥ ((((2 * m) + a) + 2) - h)) then (((4 * m) + 4) - 1) else ((((2 * m) + a) + 2) - h))) then (a + 3) else (if ((((4 * m) + 4) - 1) ≥ ((((2 * m) + a) + 2) - h)) then (((4 * m) + 4) - 1) else ((((2 * m) + a) + 2) - h)))) ≤ (zz + (4 * (R - g1)))))
    (h39 : ((m > 0) → ((if ((if ((((h + 1) + 0) - (2 * m)) ≤ (((a + 3) + zz) + (4 * (R - g1)))) then (((h + 1) + 0) - (2 * m)) else (((a + 3) + zz) + (4 * (R - g1)))) ≥ 0) then 0 else (if ((((h + 1) + 0) - (2 * m)) ≤ (((a + 3) + zz) + (4 * (R - g1)))) then (((h + 1) + 0) - (2 * m)) else (((a + 3) + zz) + (4 * (R - g1))))) ≤ ((a + 0) - (4 * m)))))
    (h41 : ((g1 % 16) = 0))
    (h43 : (yy = (if (g > 0) then 1 else 0)))
    (h44 : (zz = (if (g1 > 0) then 1 else 0)))
    (h46 : (((a + zz) + (4 * sc)) ≥ (-10:ℤ)))
    (h47 : (((((2 * (if ((-V) ≤ 0) then 0 else (-V))) - (2 * x)) + loss) - k) ≤ 5))
    (h48 : (((4 * (if ((-V) ≤ 0) then 0 else (-V))) - block) ≤ ((((((7 * x) - g1) - (2 * (loss - k))) + 12) - 2) - 0)))
    (h49 : (block ≥ 0))
    (h50 : (block = (if (g1 > (3 * x)) then (4 * ((if ((((4 * (if ((-V) ≤ 0) then 0 else (-V))) + 4) + (if (((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) ≤ ((((((g1 - x) + sc) + zz) + yd) + e2) + V)) then ((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) else ((((((g1 - x) + sc) + zz) + yd) + e2) + V))) ≥ 0) then (((4 * (if ((-V) ≤ 0) then 0 else (-V))) + 4) + (if (((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) ≤ ((((((g1 - x) + sc) + zz) + yd) + e2) + V)) then ((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) else ((((((g1 - x) + sc) + zz) + yd) + e2) + V))) else 0) / 4)) else 0))) : ((((((109 * x) + (16 * zz)) + (19 * R)) + (10 * block)) + 49) ≥ ((29 * g1) + (40 * (if ((-V) ≤ 0) then 0 else (-V))))) := by
  let u0 : ℤ := ((m + 1) / 2)
  let u1 : ℤ := (if (((2 * m) - th) ≤ 0) then 0 else ((2 * m) - th))
  let u2 : ℤ := (if ((((th - u0) - h) - 1) ≤ 0) then 0 else (((th - u0) - h) - 1))
  let u3 : ℤ := ((u2 + 1) / 2)
  let u4 : ℤ := (if ((g + zd) ≤ (g1 + yd)) then (g + zd) else (g1 + yd))
  let u5 : ℤ := (if (wp ≤ (g1 + yd)) then wp else (g1 + yd))
  let u6 : ℤ := (if (wp ≤ (g + zd)) then wp else (g + zd))
  let u7 : ℤ := (if (kr ≤ sr) then kr else sr)
  let u8 : ℤ := (if (po ≤ sr) then po else sr)
  let u9 : ℤ := (if (kr ≤ po) then kr else po)
  let u10 : ℤ := (if ((((4 * m) + 4) - 1) ≥ ((((2 * m) + a) + 2) - h)) then (((4 * m) + 4) - 1) else ((((2 * m) + a) + 2) - h))
  let u11 : ℤ := (if ((a + 3) ≥ u10) then (a + 3) else u10)
  let u12 : ℤ := (if ((((h + 1) + 0) - (2 * m)) ≤ (((a + 3) + zz) + (4 * (R - g1)))) then (((h + 1) + 0) - (2 * m)) else (((a + 3) + zz) + (4 * (R - g1))))
  let u13 : ℤ := (if (u12 ≥ 0) then 0 else u12)
  let u14 : ℤ := (if (u0 ≤ (th - m)) then u0 else (th - m))
  let u15 : ℤ := (g1 / 16)
  let u16 : ℤ := (zd / 16)
  let u17 : ℤ := (if (g > 0) then 1 else 0)
  let u18 : ℤ := (if (g1 > 0) then 1 else 0)
  let u19 : ℤ := (if ((-V) ≤ 0) then 0 else (-V))
  let u20 : ℤ := (if (((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) ≤ ((((((g1 - x) + sc) + zz) + yd) + e2) + V)) then ((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) else ((((((g1 - x) + sc) + zz) + yd) + e2) + V))
  let u21 : ℤ := (if ((((4 * u19) + 4) + u20) ≥ 0) then (((4 * u19) + 4) + u20) else 0)
  let u22 : ℤ := (u21 / 4)
  let u23 : ℤ := (if (g1 > (3 * x)) then (4 * u22) else 0)
  have r0 : (a ≥ 0) := h0
  have r1 : (h ≥ (-1:ℤ)) := h1
  have r2 : (o ≥ (-1:ℤ)) := h2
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
  have r18 : (k ≥ ((2 * u0) - 2)) := h18
  have r19 : (loss ≤ (u1 + 2)) := h19
  have d3a : (((u2 + 1) - (2 * u3)) ≥ 0) := by
    clear * - u3
    unfold u3
    first | (split <;> omega) | omega
  have r21 : ((((g - 1) - R) - u3) ≤ P) := h21
  have r22 : (P = (e2 + (2 * wp))) := h22
  have r23 : (u4 ≤ wp) := h23
  have d5a : (u5 ≤ wp) := by
    clear * - u5
    unfold u5
    first | (split <;> omega) | omega
  have r24 : (u5 ≤ (g + zd)) := h24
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
  have d10a : (u10 ≥ (((4 * m) + 4) - 1)) := by
    clear * - u10
    unfold u10
    first | (split <;> omega) | omega
  have d11b : (u11 ≥ u10) := by
    clear * - u11
    unfold u11
    first | (split <;> omega) | omega
  have r38 : ((-u11) ≤ (zz + (4 * (R - g1)))) := h38
  have d12a : (u12 ≤ (((h + 1) + 0) - (2 * m))) := by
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
  have d14b : (u14 ≤ (th - m)) := by
    clear * - u14
    unfold u14
    first | (split <;> omega) | omega
  have d15a : ((g1 - (16 * u15)) ≥ 0) := by
    clear * - u15
    unfold u15
    first | (split <;> omega) | omega
  have r41 : ((g1 - (16 * u15)) = 0) := by
    clear * - h41 u15
    first | exact h41 | (change ((g1 - (16 * u15)) = 0) at h41; omega) | (dsimp only [u15]; omega)
  have r43 : (yy = u17) := h43
  have r44 : (zz = u18) := h44
  have r46 : (((a + zz) + (4 * sc)) ≥ (-10:ℤ)) := h46
  have r47 : (((((2 * u19) - (2 * x)) + loss) - k) ≤ 5) := h47
  have r48 : (((4 * u19) - block) ≤ ((((((7 * x) - g1) - (2 * (loss - k))) + 12) - 2) - 0)) := h48
  have r49 : (block ≥ 0) := h49
  have d21a : (u21 ≥ (((4 * u19) + 4) + u20)) := by
    clear * - u21
    unfold u21
    first | (split <;> omega) | omega
  have d22b : (4 > (u21 - (4 * u22))) := by
    clear * - u22
    unfold u22
    first | (split <;> omega) | omega
  have r50 : (block = u23) := h50
  have d1c : ((((2 * m) - th) ≤ 0) ∧ (0 = u1)) ∨ ((¬ (((2 * m) - th) ≤ 0)) ∧ (u1 = ((2 * m) - th))) := by
    clear * - u1
    unfold u1
    first | (split <;> omega) | omega
  have r20 : ((u0 ≤ (th - m))) ∨ (((((th - m) - 1) - a) = (2 * R))) := by
    clear * - h20 u0
    first | exact h20 | (change ((u0 > (th - m)) → ((((th - m) - 1) - a) = (2 * R))) at h20; omega) | (dsimp only [u0]; omega)
  have d2c : (((((th - u0) - h) - 1) ≤ 0) ∧ (0 = u2)) ∨ ((¬ ((((th - u0) - h) - 1) ≤ 0)) ∧ (u2 = (((th - u0) - h) - 1))) := by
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
  have d10c : ((u10 = (((4 * m) + 4) - 1))) ∨ ((u10 = ((((2 * m) + a) + 2) - h))) := by
    clear * - u10
    unfold u10
    first | (split <;> omega) | omega
  have d11c : ((u11 = (a + 3))) ∨ ((u11 = u10)) := by
    clear * - u11
    unfold u11
    first | (split <;> omega) | omega
  have d12c : ((u12 = (((h + 1) + 0) - (2 * m)))) ∨ ((u12 = (((a + 3) + zz) + (4 * (R - g1))))) := by
    clear * - u12
    unfold u12
    first | (split <;> omega) | omega
  have d13c : ((u12 ≥ 0) ∧ (0 = u13)) ∨ ((¬ (u12 ≥ 0)) ∧ (u13 = u12)) := by
    clear * - u13
    unfold u13
    first | (split <;> omega) | omega
  have r39 : ((0 ≥ m)) ∨ ((u13 ≤ ((a + 0) - (4 * m)))) := by
    clear * - h39 u13
    first | exact h39 | (change ((m > 0) → (u13 ≤ ((a + 0) - (4 * m)))) at h39; omega) | (dsimp only [u13]; omega)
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
  exact algebraicCut a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc block u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 d0a d0b r18 r19 d3a r21 r22 r23 d5a r24 r26 r27 r28 r29 d7a d7b d8a d8b r31 d9a d9b r32 r33 r34 r35 r36 d10a d11b r38 d12a d12b d14a d14b d15a r41 r43 r44 r46 r47 r48 r49 d21a d22b r50 d1c r20 d2c d4c d5c d6c d7c d8c d9c r37 d10c d11c d12c d13c r39 d14c d17c d18c d19c d20c d23c
#print axioms siteCutOne
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
