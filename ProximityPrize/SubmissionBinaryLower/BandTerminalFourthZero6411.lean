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
    (d4a : (u4 ≤ (g + zd)))
    (r23 : (u4 ≤ wp))
    (d5a : (u5 ≤ wp))
    (d5b : (u5 ≤ (g1 + yd)))
    (r24 : (u5 ≤ (g + zd)))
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
    (r46 : (((a + zz) + (4 * sc)) ≥ (-11:ℤ)))
    (r47 : (((((2 * u19) - (2 * x)) + loss) - k) ≤ 6))
    (r48 : (((4 * u19) - block) ≤ ((((((7 * x) - g1) - (2 * (loss - k))) + 12) - 0) - 0)))
    (r49 : (block ≥ 0))
    (d20a : (u20 ≤ ((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V)))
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
    (d21c : ((u21 = (((4 * u19) + 4) + u20))) ∨ ((0 = u21)))
    (d23c : ((g1 > (3 * x)) ∧ (u23 = (4 * u22))) ∨ ((¬ (g1 > (3 * x))) ∧ (0 = u23))) : ((((((109 * x) + (16 * zz)) + (19 * R)) + (10 * block)) + 59) ≥ ((29 * g1) + (40 * u19))) := by
  by_contra neg
  rcases d12c with d12ch0b0 | d12ch1b0
  ·
    rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
    ·
      rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
      ·
        rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
        ·
          rcases d4c with d4ch0b0 | d4ch1b0
          ·
            rcases r37 with r37h0b0 | r37h1b0
            ·
              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
              linarith only [r37h0b0,d18ch0b0z]
            ·
              rcases d5c with d5ch0b0 | d5ch1b0
              ·
                rcases d14c with d14ch0b0 | d14ch1b0
                ·
                  rcases d6c with d6ch0b0 | d6ch1b0
                  ·
                    rcases d8c with d8ch0b0 | d8ch1b0
                    ·
                      rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                      ·
                        have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                        have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                        linarith only [d19ch0b1,d8ch0b0,d14ch0b0,d4ch0b0,d2ch0b0,d18ch0b0z,d12ch0b0,negz,r49,d14b,d12b,r34,d8b,r29,r27,r26,r23,d0bz,r17,r16,r14,r6,r0]
                      ·
                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                        have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                        have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                        linarith only [r44,d8ch0b0,d12ch0b0,r49,d19ch1b0z,r0,d18ch0b0z,negz,r1,d0bz,r18,r28,r29,r31,d18ch0b1,r35,d19ch1b1,d12b]
                    ·
                      rcases d9c with d9ch0b0 | d9ch1b0
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              have cg1raw : 0 ≤ 2 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r17,d1ch0b0]
                              have cg1 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg1raw; omega
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              linarith only [cg1,d20ch0b0,d23ch0b1,d8ch1b0,r22,d21a,d18ch0b1,negz,r15,r16,r2,d12ch0b0,r34,r36,r35,r31,r28,r12,r27,r9,d18ch0b0z,d0a,d2ch0b0,r26,r6,d22bz,r7,r44,d12b,r50,r17]
                            ·
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have cg2raw : 0 ≤ 118 * ((-9:ℤ) + ((-3:ℤ) * R) + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + fw + (4 * g1) + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + o + ((-1:ℤ) * sr) + th + (4 * u19) + ((-13:ℤ) * x) + ((-3:ℤ) * zz)) + (61) := by linarith only [r3,r5,r6,r9,r14,r16,r17,r23,r26,r27,r28,r31,r34,r35,r36,d21a,d22bz,r50,negz,d1ch0b0,d4ch0b0,d8ch1b0,d20ch1b0,d23ch0b1]
                              have cg2 : 0 ≤ ((-9:ℤ) + ((-3:ℤ) * R) + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + fw + (4 * g1) + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + o + ((-1:ℤ) * sr) + th + (4 * u19) + ((-13:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg2raw; omega
                              have cg6raw : 0 ≤ 118 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (59) := by linarith only [r14,r16,r17,d1ch0b0]
                              have cg6 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg6raw; omega
                              linarith only [cg6,r35,d22bz,r50,d8ch1b0,r36,d12b,d23ch0b1,d20ch1b0,r3,r15,r12,d18ch0b1,r44,r5,r6,d0a,r23,r27,d4ch0b0,r26,d2ch0b0,r28,r34,cg2,r17,d12ch0b0,r16,r31,r9,d21a]
                          ·
                            have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                            linarith only [r3,r12,r7,r17,r16,r15,d2ch0b0,r44,d18ch0b1,negz,d12ch0b0,d0a,r49,r34,d1ch0b0,d12b,d23ch1b0z,d19ch0b1,d18ch0b0z,r22]
                        ·
                          rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [d18ch0b1,r27,d22bz,d5ch0b0,r28,r26,d19ch1b0z,r31,r33,r49,r35,r34,r36,r16,r44,negz,d23ch0b1,d19ch1b1,r19,d1ch0b1,d21a,r24,r37h1b0,r0,r50,d20ch0b0,d8ch1b0]
                            ·
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              linarith only [r5,r12,r50,r15,d22bz,r27,r16,negz,d19ch1b0z,r1,r35,d18ch0b1,r19,d5ch0b0,r33,r24,d8ch1b0,r37h1b0,r28,d20ch1b0,d1ch0b1,r34,r44,d23ch0b1,r36,r26,r31,r0,d21a]
                          ·
                            have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            linarith only [d2ch0b0,r27,r15,r3,r24,r28,r18,d18ch0b1,d12b,r34,r26,r49,r16,negz,d5ch0b0,r44,d19ch1b1,d12ch0b0,r35,r17,r31,d23ch1b0z,r37h1b0,r12,r9,d8ch1b0,d0bz]
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                          linarith only [r17,d19ch0b1,r14,d12b,d0bz,r27,d4ch0b0,d9ch1b0,r34,d14b,r32,r29,r23,r49,r26,d12ch0b0,r16,negz,r0,d18ch0b0z,d2ch0b0,r6,d14ch0b0]
                        ·
                          have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                          have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          linarith only [r35,d2ch0b0,r29,d12b,r23,r16,d4ch0b0,r18,d14b,r0,r14,r34,r28,d18ch0b0z,d9ch1b0,r6,negz,d19ch1b1,d0bz,d14ch0b0,r49,d9a,d12ch0b0,r17]
                  ·
                    rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                    ·
                      rcases d7c with d7ch0b0 | d7ch1b0
                      ·
                        rcases r39 with r39h0b0 | r39h1b0
                        ·
                          rcases d8c with d8ch0b0 | d8ch1b0
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r23,r14,d12b,r27,d4ch0b0,d2ch0b0,d0a,d7ch0b0,r49,r17,d17ch0b0z,r0,r29,r39h0b0,r26,d19ch0b1,r34,r15,d12ch0b0,negz,r31,d8ch0b0,r12,r6,r16,d7b]
                            ·
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [d19ch1b1,d18ch0b0z,d12ch0b0,r39h0b0,d8ch0b0,d17ch0b0z,r35,negz,r31,r23,r16,r12,r14,r6,r15,r0,r29,r34,r49,d2ch0b0,d12b,d0a,d4ch0b0,r17]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d17ch0b0z,r26,r14,r12,r0,r17,r31,d2ch0b0,d12ch0b0,d0a,r34,d22bz,r23,negz,d8ch1b0,r39h0b0,r49,d23ch0b1,r6,r28,d21a,d12b,d20ch0b0,r15,r16,r36,d19ch0b1,d4ch0b0,r50,r27,r35]
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [r0,r16,d12ch0b0,r31,d8ch1b0,r5,r28,d0a,r27,r14,r26,d4ch0b0,r6,d21a,d17ch0b0z,r12,r36,d2ch0b0,r17,negz,d22bz,r39h0b0,r15,r23,r35,d12b,r34,r50,d20ch1b0,d23ch0b1]
                              ·
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [r12,r49,d19ch0b1,negz,r39h0b0,d23ch1b0z,d12b,d12ch0b0,d0a,r15,d18ch0b0z,r13,d17ch0b0z,d2ch0b0,r17]
                            ·
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              linarith only [r44,r16,d0a,d18ch0b1,r35,d12b,d2ch0b0,d12ch0b0,r26,r37h1b0,r15,r27,d5ch0b0,r39h0b0,r34,d17ch0b0z,d8ch1b0,d19ch1b0z,r31,r17,r12,r24]
                        ·
                          rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                          ·
                            rcases d8c with d8ch0b0 | d8ch1b0
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r49,r16,d4ch0b0,d17ch0b0z,r29,negz,r39h1b0,r12,r15,d7b,d19ch0b1,d0a,d2ch0b0,r14,r31,r26,r6,r34,d12b,d12ch0b0,d7ch0b0,d13ch0b1,r17,r0,d8ch0b0,r23,r27]
                              ·
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r16,d18ch0b0z,r35,r29,r6,r0,r23,d17ch0b0z,r39h1b0,negz,d4ch0b0,r17,r31,d8ch0b0,r15,r14,d2ch0b0,d13ch0b1,d12ch0b0,r12,r34,r49,d12b,d19ch1b1,d0a]
                            ·
                              rcases d9c with d9ch0b0 | d9ch1b0
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [r26,r23,d2ch0b0,d4ch0b0,negz,r12,r39h1b0,r15,d8ch1b0,r0,d12ch0b0,r6,r31,r35,r16,d23ch0b1,d21a,r36,r49,r50,r34,r14,r17,d12b,d20ch0b0,d19ch0b1,d17ch0b0z,r28,r27,d13ch0b1,d22bz,d0a]
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [r14,r17,r36,d13ch0b1,d12ch0b0,r15,d17ch0b0z,d4ch0b0,r5,r12,d20ch1b0,d8ch1b0,d0a,r16,d21a,d23ch0b1,r23,r27,negz,d12b,d2ch0b0,r0,r6,r39h1b0,r31,r50,r35,r34,d22bz,r26,r28]
                                  ·
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    linarith only [r34,d13ch0b1,negz,d8ch1b0,r16,r15,r23,d0a,r29,d18ch0b1,r6,d8a,r17,r12,d4ch0b0,r39h1b0,r49,r19,r27,d23ch1b0z,d2ch0b0,d17ch0b0z,r26,r44,r33,d19ch0b1,d1ch0b1]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [d21a,r44,r50,d13ch0b1,d18ch0b1,d19ch1b0z,r28,r34,d23ch0b1,r17,r26,r12,r27,negz,d20ch0b0,d2ch0b0,d5ch0b0,d17ch0b0z,d8ch1b0,r36,r16,d19ch1b1,r37h1b0,d12b,r15,r35,d12ch0b0,r39h1b0,r49,r24,d0a,r31,d22bz]
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [d18ch0b1,d0a,d12ch0b0,d22bz,d2ch0b0,r15,d23ch0b1,negz,r28,d12b,r5,d5ch0b0,r31,r12,d13ch0b1,d8ch1b0,r36,r44,d20ch1b0,r39h1b0,r34,r24,r17,r50,d21a,r27,r16,r26,r35,d19ch1b0z,r37h1b0,d17ch0b0z]
                                  ·
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d13ch0b1,r17,d12ch0b0,r26,d19ch1b0z,d8ch1b0,d17ch0b0z,d5ch0b0,d23ch1b0z,r49,r37h1b0,d18ch0b1,r44,r16,r39h1b0,d12b,r27,r24,r34,r31,r35,negz,d19ch1b1,d0a,r12,r15,d2ch0b0]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d7b,r6,d4ch0b0,r26,r16,r0,r39h1b0,r14,r34,d9a,d0a,d13ch0b1,d19ch0b1,r12,d17ch0b0z,d9ch1b0,r29,r17,r49,r15,r27,d2ch0b0,d1ch0b1,d7ch0b0,r19,negz,r33,r23]
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r39h1b0,d9ch1b0,d9a,r27,d19ch1b1,d2ch0b0,r33,d17ch0b0z,r26,r0,r49,r19,negz,r31,r44,d18ch0b1,r35,r34,r12,r17,d1ch0b1,r29,r16,d13ch0b1,r15,d0a,d8ch1b0]
                          ·
                            have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                            have d13ch1b0z : ((-1:ℤ) + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [d0a,r15,d13ch1b1,d17ch0b0z,r12,d12ch0b0,d13ch1b0z,d1ch0b0,d2ch0b0,r39h1b0,r17]
                      ·
                        rcases d8c with d8ch0b0 | d8ch1b0
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                            have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [d2ch0b0,r6,d17ch0b0z,d19ch0b1,r19,r27,d8ch0b0,r49,r33,d14ch0b0,d1ch0b1,d8b,r15,d14b,r29,r16,r14,r12,r0,d4ch0b0,d0a,r17,r26,negz,r23,r34]
                          ·
                            have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                            linarith only [d7a,r28,r16,d19ch1b1,r33,r0,r18,r49,r29,d1ch0b1,d7ch1b0,d8ch0b0,r35,r12,r44,negz,d8b,r17,r15,r19,r27,r26,d2ch0b0,d18ch0b1,r34,d17ch0b0z]
                        ·
                          rcases d9c with d9ch0b0 | d9ch1b0
                          ·
                            rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                            ·
                              rcases r39 with r39h0b0 | r39h1b0
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [d4ch0b0,r14,r35,d2ch0b0,r16,d17ch0b0z,r50,d7ch1b0,d0a,r6,r0,d19ch0b1,r27,r26,r49,d12b,negz,r39h0b0,r23,r28,d21a,r12,d22bz,r15,d7a,d12ch0b0,r36,d23ch0b1,r17,r34,d20ch0b0]
                                    ·
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [r39h0b0,r34,r17,r15,r28,d7a,r6,r35,r5,d12b,r26,d7ch1b0,negz,d22bz,r16,d12ch0b0,r23,d21a,r36,r0,r14,r27,r12,d20ch1b0,d4ch0b0,r50,d0a,d17ch0b0z,d2ch0b0,d23ch0b1]
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r13,r12,d17ch0b0z,d2ch0b0,r39h0b0,d19ch0b1,d18ch0b0z,d23ch1b0z,d12b,r49,r15,r17,negz,d12ch0b0,d0a]
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  linarith only [r24,d12b,r15,r37h1b0,r35,r16,d0a,r17,d17ch0b0z,r34,r26,d12ch0b0,d7ch1b0,r39h0b0,d2ch0b0,d18ch0b1,r44,r12,d19ch1b0z,d5ch0b0,d7a,r27]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [r39h1b0,r36,d21a,r26,r27,r15,negz,d12ch0b0,r35,r17,r23,r50,r34,r49,d22bz,r16,d17ch0b0z,d7ch1b0,r14,d12b,d0a,r12,r0,d19ch0b1,r28,d2ch0b0,r6,d7a,d4ch0b0,d23ch0b1,d20ch0b0,d13ch0b1]
                                    ·
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [r23,d12ch0b0,r14,negz,r16,d12b,d0a,d20ch1b0,r5,d13ch0b1,d7a,r34,r35,r6,d4ch0b0,r28,r12,r17,r39h1b0,r36,d7ch1b0,d2ch0b0,r0,d23ch0b1,d22bz,r26,r50,d21a,r27,d17ch0b0z,r15]
                                  ·
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [r26,r27,r34,r49,d9b,r23,r44,r6,r18,r29,d0a,r28,r15,negz,d2ch0b0,d19ch0b1,d17ch0b0z,d7a,d7ch1b0,r17,d13ch0b1,d23ch1b0z,r16,d18ch0b1,d4ch0b0,r12,d9ch0b0,r39h1b0]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [r49,r27,d19ch1b0z,r17,r15,r35,d20ch0b0,r34,r50,r36,r37h1b0,d21a,d23ch0b1,r24,negz,d19ch1b1,d18ch0b1,r12,d22bz,d0a,d7a,r26,d7ch1b0,r39h1b0,d12ch0b0,r28,d13ch0b1,r44,d2ch0b0,d5ch0b0,d17ch0b0z,r16,d12b]
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [d13ch0b1,d23ch0b1,r5,d7a,r15,r17,d17ch0b0z,d12b,d19ch1b0z,d5ch0b0,r34,d12ch0b0,d18ch0b1,r26,r16,r44,d0a,r50,r36,d21a,r39h1b0,r35,negz,d22bz,r24,d2ch0b0,d20ch1b0,r27,d7ch1b0,r28,r12,r37h1b0]
                                  ·
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    linarith only [r39h1b0,r17,d12b,r35,r15,r24,d19ch1b1,r12,r49,d23ch1b0z,d13ch0b1,r37h1b0,r44,r27,d5ch0b0,d0a,d12ch0b0,r34,negz,d17ch0b0z,d2ch0b0,r16,d19ch1b0z,d18ch0b1,r26,d7ch1b0,d7a]
                            ·
                              rcases r39 with r39h0b0 | r39h1b0
                              ·
                                have d13ch1b0z : ((-1:ℤ) + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                linarith only [d13ch1b0z,d12ch0b0,r39h0b0,r1]
                              ·
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have d13ch1b0z : ((-1:ℤ) + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                linarith only [d17ch0b0z,r15,d1ch0b0,d12ch0b0,d0a,d13ch1b0z,r39h1b0,r12,d2ch0b0,r17,d13ch1b1]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              linarith only [negz,d19ch0b1,r6,r29,r34,d4ch0b0,r16,d17ch0b0z,d0a,r17,r33,d1ch0b1,d14b,r32,r14,d9ch1b0,d2ch0b0,r23,r19,r49,r26,r12,d14ch0b0,r15,r0,r27]
                            ·
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r44,r0,d9a,d7ch1b0,r28,d2ch0b0,r33,r17,r34,r27,r18,r49,d17ch0b0z,d9ch1b0,r29,r12,d18ch0b1,d1ch0b1,r26,d19ch1b1,r16,r15,r19,r35,d7a,negz]
                    ·
                      rcases d8c with d8ch0b0 | d8ch1b0
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                          have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                          linarith only [d12ch0b0,r14,d19ch0b1,d8b,r27,r29,r11,r7,d8ch0b0,d1ch0b0,d12b,r34,r16,r0,r22,d18ch0b0z,negz,r17,r26,r49,d17ch1b0z,r15]
                        ·
                          have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                          have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                          linarith only [d18ch0b0z,r29,d8b,d5ch0b0,r14,r0,d1ch0b0,r11,r31,r34,r15,negz,r16,r49,d12b,r17,d19ch1b1,r24,r26,d12ch0b0,r35,d8ch0b0,d17ch1b0z,r27,r37h1b0]
                      ·
                        rcases d9c with d9ch0b0 | d9ch1b0
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                linarith only [r49,d22bz,r14,r22,d5ch0b0,r34,d19ch0b0,d23ch0b1,r16,negz,d20ch0b0,r50,d17ch1b0z,d19ch0b1,r24,r28,r37h1b0,r32,r27,r0,d9ch0b0,r35,r26,r36,d21a,r7]
                              ·
                                have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                linarith only [r22,r27,r35,r34,r50,d21a,r24,r5,r16,d23ch0b1,d17ch1b0z,r36,d19ch0b0,d20ch1b0,d9ch0b0,negz,r26,r7,r37h1b0,d22bz,r32,r28,r14,d5ch0b0]
                            ·
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                              linarith only [d2ch0b0,d17ch1b1,d19ch0b1,d18ch0b0z,d12ch0b0,negz,r34,d0a,r15,r3,r17,r49,d23ch1b0z,r44,d1ch0b0,d18ch0b1,r22,d12b,r7,r16,r43]
                          ·
                            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [d19ch1b1,r26,r0,r27,d23ch0b1,d22bz,d5ch0b0,d18ch0b1,r31,r19,d20ch0b0,r49,r37h1b0,r50,r33,r28,r36,r24,r16,d8ch1b0,negz,r44,d21a,r35,d19ch1b0z,d1ch0b1,r34]
                              ·
                                have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [r19,d17ch1b0z,d18ch0b1,r35,r5,r24,d21a,r28,r34,r44,r31,d5ch0b0,r26,r33,r37h1b0,r27,d23ch0b1,r16,d22bz,negz,r36,d8ch1b0,d19ch1b0z,d20ch1b0,d1ch0b1,r50]
                            ·
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                              linarith only [d0bz,r19,d19ch1b1,r1,r31,r43,d8ch1b0,r28,negz,r18,r49,r15,r35,r26,d18ch0b1,r3,r44,r27,d12ch0b0,r33,d1ch0b1,d17ch1b1,d23ch1b0z,r34,d12b,r16]
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                            linarith only [r29,negz,r34,r1,d1ch0b1,r33,d17ch1b0z,r32,r22,r26,r14,r43,d19ch0b1,r27,r15,r49,r19,d9ch1b0,d17ch1b1,r0,r7,r16]
                          ·
                            have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                            have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r27,d9a,r16,d9ch1b0,d18ch0b0z,r49,r34,r32,d12ch0b0,r14,d0bz,d19ch1b1,r26,d17ch1b0z,r18,d12b,r17,r35,r0,r15,r28,r29,negz,r11,r10]
                ·
                  have cg7raw : 0 ≤ 2 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r17,d1ch0b0]
                  have cg7 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg7raw; omega
                  linarith only [r44,r16,cg7,d14a,r17,r9,d0a,d14ch1b0,d18ch0b1]
              ·
                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                ·
                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                  linarith only [r49,d2ch0b0,r27,r14,d5ch1b0,r0,negz,r12,r16,d19ch0b1,d1ch0b1,r37h1b0,r15,r24,r19,d1ch0b0,d0a,r33,r23,r17,d18ch0b0z,r34,r5,d4ch0b0]
                ·
                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  linarith only [r18,r35,r27,r44,d1ch0b1,r33,d18ch0b0z,r0,r17,d0bz,r15,d4ch0b0,d5ch1b0,r49,r5,r19,r23,r37h1b0,r24,d19ch1b1,r16,r9,r12,d2ch0b0,r34,d18ch0b1,negz,r28]
          ·
            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
            ·
              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              linarith only [d4ch1b0,r5,r27,d18ch0b0z,d1ch0b1,d19ch0b1,r14,r2,r49,r34,r23,r19,r16,negz,r33]
            ·
              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              linarith only [r2,d4ch1b0,d12b,r1,r35,d18ch0b0z,d19ch1b1,r9,r28,r15,negz,r49,d0bz,r34,r12,r14,r5,r23,r18,d12ch0b0,r16]
        ·
          rcases d5c with d5ch0b0 | d5ch1b0
          ·
            rcases r37 with r37h0b0 | r37h1b0
            ·
              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
              linarith only [d18ch0b0z,r37h0b0]
            ·
              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
              ·
                rcases d4c with d4ch0b0 | d4ch1b0
                ·
                  rcases d8c with d8ch0b0 | d8ch1b0
                  ·
                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                    linarith only [r29,d19ch0b1,r33,r23,r27,negz,d18ch0b0z,r34,d8ch0b0,d1ch0b1,r49,r16,r14,r6,r0,d4ch0b0,d8b,r19,r26]
                  ·
                    rcases d9c with d9ch0b0 | d9ch1b0
                    ·
                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                      ·
                        rcases d20c with d20ch0b0 | d20ch1b0
                        ·
                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                          have d2ch1b0z : ((-2:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          linarith only [d9ch0b0,d19ch0b0,r16,d12ch0b0,r34,r23,d22bz,d12b,r28,r36,r9,d19ch0b1,r50,d4ch0b0,r49,r1,d20ch0b0,d2ch1b0z,r35,r27,d23ch0b1,r17,d0bz,negz,r6,r14,r32,d21a,r26]
                        ·
                          have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                          have d2ch1b0z : ((-2:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          linarith only [r26,negz,r16,r36,r28,d20ch1b0,d21a,d4ch0b0,d23ch0b1,r35,r17,d9ch0b0,r14,r2,d19ch0b0,r32,r5,d0bz,r27,d22bz,r1,r9,r50,r23,d2ch1b0z,r34,r6]
                      ·
                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                        have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                        have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        linarith only [d23ch1b0z,r44,d18ch0b0z,d19ch0b1,r27,d18ch0b1,r34,r19,r49,r33,negz,d1ch0b1,r16]
                    ·
                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      linarith only [d19ch0b1,r27,r0,r16,d18ch0b0z,d9ch1b0,r33,r26,r6,d1ch0b1,r34,d4ch0b0,r49,r23,r32,r14,negz,r19,r29]
                ·
                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                  linarith only [d4ch1b0,r34,d19ch0b1,r49,r33,negz,d18ch0b0z,r19,r14,r5,d1ch0b1,r16,r2,r23,r27]
              ·
                rcases d8c with d8ch0b0 | d8ch1b0
                ·
                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  linarith only [d8ch0b0,r34,r0,r16,r35,d12ch0b0,r29,r18,d0bz,r49,d18ch0b0z,d1ch0b1,r33,r27,r31,d12b,r19,r28,d19ch1b1,r14,r1,negz]
                ·
                  rcases d9c with d9ch0b0 | d9ch1b0
                  ·
                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                    ·
                      rcases d20c with d20ch0b0 | d20ch1b0
                      ·
                        have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                        have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                        linarith only [d21a,negz,r31,d20ch0b0,d8ch1b0,d1ch0b0,r34,r22,r17,r7,r12,r28,r26,r16,d12b,r24,r14,d5ch0b0,r50,r15,d22bz,r35,d23ch0b1,r36,d18ch0b0z,d19ch1b0z,r27,r1,r6,d12ch0b0]
                      ·
                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                        have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        linarith only [r31,r26,d21a,r44,r16,d22bz,r2,d18ch0b1,r37h1b0,r24,r34,d19ch1b0z,d1ch0b1,r27,r36,r33,negz,r5,d20ch1b0,d5ch0b0,d8ch1b0,r28,d23ch0b1,r19,r35,r50]
                    ·
                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      linarith only [r26,d19ch1b1,r44,d1ch0b1,r24,r16,d23ch1b0z,r37h1b0,d18ch0b0z,r31,r35,d5ch0b0,d8ch1b0,r49,r19,r34,d18ch0b1,negz,r27,r33]
                  ·
                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                    linarith only [d8ch1b0,r35,r34,r17,r24,r26,negz,r1,r32,d12b,d12ch0b0,d19ch1b0z,d18ch0b1,r31,r27,r29,r37h1b0,d5ch0b0,d1ch0b0,r16,r19,d1ch0b1,r44,d9ch1b0,r33,d19ch1b1,r49]
          ·
            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
            ·
              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              linarith only [d5a,r2,r16,d5ch1b0,r27,d18ch0b0z,d19ch0b1,r14,r34,r49,r33,r19,negz,r5,d1ch0b1]
            ·
              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              linarith only [r16,d5ch1b0,r12,d5a,r15,d19ch1b1,r0,r5,r34,r18,r49,r35,r14,r9,r1,d18ch0b0z,d0bz,d12ch0b0,r28,negz,d12b]
      ·
        rcases r39 with r39h0b0 | r39h1b0
        ·
          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
          linarith only [r39h0b0,r10,d1ch1b0z]
        ·
          rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
          ·
            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
            linarith only [r10,r39h1b0,d1ch1b0z,d12ch0b0,d13ch0b0,r12,r17,r15,d13ch0b1,r3]
          ·
            rcases r20 with r20h0b0 | r20h1b0
            ·
              rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
              ·
                rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                ·
                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                  linarith only [r15,d17ch0b0z,d12ch0b0,d2ch0b0,d1ch1b0z,r17,r20h0b0,r39h1b0,r12,d13ch1b1]
                ·
                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                  linarith only [r15,d1ch1b0z,r3,d2ch0b0,r20h0b0,d13ch1b1,d12ch0b0,r39h1b0,r43,r17,d17ch1b1]
              ·
                rcases d4c with d4ch0b0 | d4ch1b0
                ·
                  rcases d5c with d5ch0b0 | d5ch1b0
                  ·
                    rcases r37 with r37h0b0 | r37h1b0
                    ·
                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                      linarith only [d18ch0b0z,r37h0b0]
                    ·
                      rcases d6c with d6ch0b0 | d6ch1b0
                      ·
                        rcases d8c with d8ch0b0 | d8ch1b0
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [d0bz,r27,d8ch0b0,r14,r33,d18ch0b0z,r16,r34,r20h0b0,r26,d1ch1b0z,r39h1b0,r17,d13ch1b1,d19ch0b1,r19,d8b,r1,r49,d12ch0b0,d1ch1b1,r29,negz]
                          ·
                            have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                            have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            linarith only [d19ch1b1,r34,d18ch0b0z,r29,r49,negz,r16,d12ch0b0,r47,d8b,d0bz,d1ch1b1,r39h1b0,r33,r20h0b0,r19,r26,d13ch1b1,r14,r1,d1ch1b0z,d8ch0b0,r28,r27,r17,r35]
                        ·
                          rcases d7c with d7ch0b0 | d7ch1b0
                          ·
                            rcases d9c with d9ch0b0 | d9ch1b0
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    linarith only [r7,r2,r14,r16,d22bz,r19,r6,r35,r26,r0,d0bz,r34,d1ch1b0z,r18,r36,r33,d20ch0b0,d21a,r27,d7b,r17,negz,d23ch0b1,d7ch0b0,r22,d1ch1b1,r28,r50,d18ch0b0z]
                                  ·
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [d0bz,r5,r1,r35,r16,d1ch1b0z,r28,r34,negz,d21a,d7ch0b0,r50,d20ch1b0,r22,r26,d7b,d23ch0b1,r12,d22bz,r15,r36,r0,r20h0b0,r7,r18,r27,r14,r17]
                                ·
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  linarith only [d3a,r16,negz,d18ch0b1,r22,r19,r34,r17,r27,r1,d7b,d19ch0b1,d18ch0b0z,r28,d1ch1b1,r26,r21,d0bz,r49,d2ch1b1,r18,r44,r33,d23ch1b0z,d7ch0b0]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    linarith only [r35,r23,d13ch1b1,d19ch1b1,r17,d0bz,d4ch0b0,negz,d1ch1b1,r16,r49,d22bz,r18,d21a,r34,r1,d20ch0b0,d1ch1b0z,r19,r50,r20h0b0,r33,r28,r14,d12ch0b0,r6,r27,r39h1b0,r36,d23ch0b1]
                                  ·
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    linarith only [r5,r27,d4ch0b0,r34,r33,r50,r20h0b0,r16,d20ch1b0,r36,d0bz,negz,r35,d22bz,d1ch1b1,r18,r6,r14,d21a,d23ch0b1,r28,d1ch1b0z,r19,r23,r17,r2]
                                ·
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [negz,r24,d18ch0b1,r17,r18,d1ch1b0z,r27,r28,d23ch1b0z,r37h1b0,d0bz,r34,r33,r16,d19ch1b1,d5ch0b0,d1ch1b1,r44,r19,r35,r49]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                linarith only [r26,r34,r14,d9ch1b0,d12ch0b0,d9a,d13ch1b1,r18,r17,d19ch0b1,r20h0b0,r49,r39h1b0,negz,r27,r29,r28,r16,d0bz,d18ch0b0z,d7ch0b0,d1ch1b0z,d7b,r1]
                              ·
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                linarith only [r49,r24,r16,r39h1b0,r34,d13ch1b1,r27,r17,d7b,r26,r37h1b0,d7ch0b0,d12ch0b0,r33,r1,r35,r14,d9a,d19ch1b1,negz,r29,d18ch0b0z,d9ch1b0,d1ch1b0z,d5ch0b0,r47,r28]
                          ·
                            rcases d9c with d9ch0b0 | d9ch1b0
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    linarith only [r7,r6,d21a,r28,r35,d1ch1b1,r50,r19,r16,d1ch1b0z,r14,r36,r18,d20ch0b0,r0,r17,d9ch0b0,r26,r32,negz,r27,d23ch0b1,d18ch0b0z,r33,d22bz,r22,d0bz,r2,r34]
                                  ·
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d0bz,r16,r12,r26,r22,d20ch1b0,d1ch1b0z,d22bz,r35,d9ch0b0,r27,r34,r36,r0,r17,r32,r1,d21a,r50,r18,d23ch0b1,r7,negz,r20h0b0,r14,r5,r28,r15]
                                ·
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  linarith only [r44,r32,r22,r28,r16,d2ch1b1,r19,r17,d23ch1b0z,negz,d9ch0b0,r26,r49,d0bz,r18,d18ch0b0z,r27,r34,r33,d1ch1b1,r21,d19ch0b1,d18ch0b1,d3a,r1]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    linarith only [r50,r20h0b0,d13ch1b1,d21a,d4ch0b0,d19ch1b1,negz,r27,d22bz,r23,r28,d1ch1b1,r1,r14,r49,r36,d23ch0b1,d12ch0b0,d20ch0b0,r39h1b0,d0bz,r6,r19,r17,r16,r18,r34,r35,d1ch1b0z,r33]
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    linarith only [d22bz,r5,r14,r2,r33,r6,r18,r35,r34,r16,r28,negz,d1ch1b1,r27,r17,d23ch0b1,d21a,r20h0b0,d4ch0b0,d0bz,r50,r23,d20ch1b0,r36,d1ch1b0z,r19]
                                ·
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [d1ch1b0z,negz,r16,r19,d18ch0b1,r35,r33,r17,r28,d1ch1b1,d23ch1b0z,d0bz,r44,r34,d5ch0b0,r18,r49,r37h1b0,r27,r24,d19ch1b1]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                linarith only [d1ch1b0z,r33,d19ch0b1,r14,negz,r29,r32,r17,d18ch0b0z,d13ch1b1,d9ch1b0,r20h0b0,r27,r26,d1ch1b1,r39h1b0,r34,r16,r49,d12ch0b0,r1,r19,d0bz]
                              ·
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                linarith only [d1ch1b0z,r17,r14,r28,r29,r1,d1ch1b1,r27,r16,r49,r35,d19ch1b1,d13ch1b1,d18ch0b0z,d9ch1b0,r47,negz,d0bz,r19,r26,r20h0b0,r39h1b0,r32,d12ch0b0,r33,r34]
                      ·
                        rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                        ·
                          rcases d20c with d20ch0b0 | d20ch1b0
                          ·
                            have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            linarith only [negz,r28,d12ch0b0,r17,d0bz,d4ch0b0,r20h0b0,r35,r39h1b0,d23ch0b1,r23,r34,r14,r18,d23ch0b0z,d1ch1b0z,d22bz,r36,r50,r27,r16,r19,d1ch1b1,r6,d20ch0b0,r33,r1,d21a,d13ch1b1]
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            linarith only [d0bz,d1ch1b0z,d21a,r5,r35,r34,r33,d1ch1b1,r2,r20h0b0,r50,negz,r14,r6,r17,d4ch0b0,r16,r36,d23ch0b1,d20ch1b0,r19,r23,r27,r18,d22bz,r28]
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            linarith only [r49,d2ch1b1,d12ch0b0,negz,r15,d3a,r8,r21,r1,d23ch1b0z,d19ch0b1,d12b,r17,r22,d18ch0b1,r12,r16,r34,r44,d18ch0b0z,d0bz]
                          ·
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [d23ch1b0z,r27,r34,r17,d0bz,d19ch1b1,r35,r37h1b0,r44,r28,r18,r33,d1ch1b0z,r19,d5ch0b0,negz,r24,d1ch1b1,r49,d18ch0b1,r16]
                  ·
                    rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                    ·
                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                      linarith only [d12ch0b0,d5a,r12,r33,r15,r5,r14,r49,r20h0b0,d13ch1b1,d1ch1b1,d18ch0b0z,r39h1b0,r34,r1,r19,d19ch0b1,d5ch1b0,r27,d0bz,negz,d1ch1b0z,r16]
                    ·
                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                      linarith only [r34,negz,r12,r28,r19,d1ch1b1,r1,r16,d19ch1b1,d18ch0b1,d5a,r15,d13ch1b1,r44,r18,d0bz,r27,r5,d12ch0b0,d5ch1b0,r49,d1ch1b0z,r35,r20h0b0,r33,r39h1b0]
                ·
                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                  ·
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                    linarith only [r15,r23,r27,d0bz,r1,d4ch1b0,d1ch1b1,r49,d13ch1b1,r33,d19ch0b1,r19,d12ch0b0,r20h0b0,r34,r39h1b0,r16,r14,r12,d1ch1b0z,negz,d18ch0b0z,r5]
                  ·
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    linarith only [r27,r18,d4ch1b0,r39h1b0,d0bz,d1ch1b0z,r34,r35,d18ch0b1,r1,r16,negz,d12ch0b0,r5,d19ch1b1,r28,r20h0b0,r19,r12,r49,r33,r23,d13ch1b1,r44,r15,d1ch1b1]
            ·
              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
              ·
                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                linarith only [d19ch0b1,r34,r49,d12ch0b0,d18ch0b0z,r7,r39h1b0,r22,r12,r1,r15,d1ch1b0z,d13ch1b1,d12b,r20h1b0,r14,r16,negz]
              ·
                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                linarith only [negz,r22,d19ch1b1,r15,r39h1b0,r49,r35,r20h1b0,d1ch1b0z,r12,d12ch0b0,r7,d0bz,r1,d18ch0b0z,r28,d12b,d13ch1b1,r34,r18,r14,r16]
    ·
      rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
      ·
        rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
        ·
          have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
          have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
          linarith only [r16,r10,d2ch0b1,d18ch1b0z,r44,r2,r7,r49,d19ch0b1,r22,r17,r9,d18ch1b1,r34,r21,negz,d3a]
        ·
          have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
          have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
          linarith only [r34,negz,d18ch1b0z,r17,r1,r16,r49,r7,d2ch1b1,d18ch1b1,r21,r9,r44,d3a,r2,r22,d0bz,d19ch0b1]
      ·
        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
        have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
        have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
        linarith only [r16,d0bz,negz,r49,r35,d19ch1b1,r18,r27,d18ch1b0z,r47,r33,r9,r34,r28,d19ch1b0z,r13]
  ·
    rcases d5c with d5ch0b0 | d5ch1b0
    ·
      rcases d8c with d8ch0b0 | d8ch1b0
      ·
        rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
        ·
          rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
          ·
            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
            ·
              rcases d4c with d4ch0b0 | d4ch1b0
              ·
                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                linarith only [r33,negz,d8b,d8ch0b0,d17ch0b0z,r19,r49,r26,r15,r0,r27,r34,d1ch0b1,r23,r16,r6,r12,r14,r1,d4ch0b0,r29,d19ch0b1]
              ·
                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have cg8raw : 0 ≤ 200 * ((-13:ℤ) + P + ((-5:ℤ) * R) + ((-2:ℤ) * block) + ((-1:ℤ) * e2) + (2 * fw) + (7 * g1) + o + (9 * u19) + ((-1:ℤ) * wp) + ((-25:ℤ) * x) + ((-4:ℤ) * zz)) + (115) := by linarith only [r5,r7,r14,r16,r19,r22,r23,r27,r33,r34,r49,negz,d1ch0b1,d19ch0b1,d4ch1b0]
                have cg8 : 0 ≤ ((-13:ℤ) + P + ((-5:ℤ) * R) + ((-2:ℤ) * block) + ((-1:ℤ) * e2) + (2 * fw) + (7 * g1) + o + (9 * u19) + ((-1:ℤ) * wp) + ((-25:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg8raw; omega
                have cg11raw : 0 ≤ 200 * (1 + ((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) + (100) := by linarith only [r14,r16,r19,r33,d1ch0b1]
                have cg11 : 0 ≤ (1 + ((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) := by clear * - cg11raw; omega
                linarith only [r23,cg8,r7,d19ch0b1,r1,r14,d4ch1b0,r15,r22,r12,r5,r27,r34,cg11,r16,r49,r0]
            ·
              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
              linarith only [r48,r46,d19ch1b1,r13,r27,d1ch0b1,d8ch0b0,r29,r19,r33,r49,r34,r35,r28,negz,r36,r31,r16,d19ch1b0z]
          ·
            rcases r39 with r39h0b0 | r39h1b0
            ·
              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
              linarith only [r39h0b0,d17ch0b0z,r2,r17,d1ch1b0z]
            ·
              rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
              ·
                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                linarith only [r12,r17,r39h1b0,d1ch1b0z,d12a,r15,d13ch0b0,d17ch0b0z,r0,d13ch0b1]
              ·
                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                ·
                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have cg13raw : 0 ≤ 192 * ((-9:ℤ) + ((-6:ℤ) * R) + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + (7 * g1) + ((-3:ℤ) * m) + o + (2 * th) + u1 + ((-13:ℤ) * u15) + (5 * u19) + ((-1:ℤ) * wp) + ((-15:ℤ) * x) + ((-4:ℤ) * zz)) + (148) := by linarith only [r0,r10,r14,r16,r17,r19,r26,d1ch1b1,r27,r29,d8b,r33,r34,d15a,r49,negz,d8ch0b0,d13ch1b1,d12ch1b0,r39h1b0,d19ch0b1]
                  have cg13 : 0 ≤ ((-9:ℤ) + ((-6:ℤ) * R) + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + (7 * g1) + ((-3:ℤ) * m) + o + (2 * th) + u1 + ((-13:ℤ) * u15) + (5 * u19) + ((-1:ℤ) * wp) + ((-15:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg13raw; omega
                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                  linarith only [r26,d19ch0b1,d12ch1b0,r17,d13ch1b1,d8ch0b0,r12,d17ch0b0z,cg13,r27,r16,r14,d1ch1b1,r10,d8b,r49,r19,r41,r33,r34,r1,r0,r29,r15,r39h1b0]
                ·
                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                  linarith only [r18,d19ch1b1,r28,d8b,r29,r34,r17,r35,d1ch1b1,r49,negz,r36,d17ch0b0z,d8ch0b0,r26,r33,d0bz,r46,r2,r0,r16,r19,d19ch1b0z,r27,r13]
        ·
          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
          ·
            rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
            ·
              have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              linarith only [r0,r27,d17ch1b0z,r16,r22,negz,d8ch0b0,r29,r9,r10,r7,r34,r49,d1ch0b1,r33,d19ch0b1,r19,r14,r17,r26,d8b]
            ·
              have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have cg17raw : 0 ≤ 2 * ((-29:ℤ) + P + ((-11:ℤ) * R) + ((-5:ℤ) * block) + ((-2:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + (15 * g1) + ((-1:ℤ) * m) + o + th + u1 + (20 * u19) + ((-2:ℤ) * wp) + ((-54:ℤ) * x) + ((-9:ℤ) * zz)) + (1) := by linarith only [r0,r7,r14,r16,r17,r19,r22,r26,r27,r29,d8b,r33,r34,d17ch1b0z,negz,d8ch0b0,d1ch1b1]
              have cg17 : 0 ≤ ((-29:ℤ) + P + ((-11:ℤ) * R) + ((-5:ℤ) * block) + ((-2:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + (15 * g1) + ((-1:ℤ) * m) + o + th + u1 + (20 * u19) + ((-2:ℤ) * wp) + ((-54:ℤ) * x) + ((-9:ℤ) * zz)) := by clear * - cg17raw; omega
              have cg18raw : 0 ≤ 2368 * ((-1:ℤ) + P + ((-3:ℤ) * R) + ((-3:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + (2 * g1) + ((-2:ℤ) * m) + o + (2 * th) + u1 + ((-15:ℤ) * u15) + ((-3:ℤ) * wp) + ((-1:ℤ) * zz)) + (2082) := by linarith only [r0,r7,r10,r14,r16,r17,r19,r22,r26,r27,r29,d8b,r33,r34,d15a,d17ch1b0z,r49,negz,d8ch0b0,d19ch0b1,d1ch1b1]
              have cg18 : 0 ≤ ((-1:ℤ) + P + ((-3:ℤ) * R) + ((-3:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + (2 * g1) + ((-2:ℤ) * m) + o + (2 * th) + u1 + ((-15:ℤ) * u15) + ((-3:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg18raw; omega
              linarith only [r16,cg18,r49,r10,r19,r41,cg17,r34,r7,r14,d1ch1b1,r22,r27,r33,d19ch0b1,r8,r17,d17ch1b0z]
          ·
            have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
            have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
            linarith only [negz,r8,r48,r35,d8ch0b0,r49,r36,r13,r16,d19ch1b1,r27,r7,d19ch1b0z,r34,r26,r28,d17ch1b0z,r22,r33,r29,d8b,r46]
      ·
        rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
        ·
          rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
          ·
            rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
            ·
              rcases r37 with r37h0b0 | r37h1b0
              ·
                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                linarith only [d12a,d2ch0b0,r37h0b0,r29,r9,d8a,d8ch1b0,d17ch0b0z,r8,r27,r13,d0a,r17,d12ch1b0,r26,r15,r12]
              ·
                rcases d4c with d4ch0b0 | d4ch1b0
                ·
                  rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                  ·
                    rcases d14c with d14ch0b0 | d14ch1b0
                    ·
                      rcases d6c with d6ch0b0 | d6ch1b0
                      ·
                        rcases d7c with d7ch0b0 | d7ch1b0
                        ·
                          rcases d9c with d9ch0b0 | d9ch1b0
                          ·
                            rcases d11c with d11ch0b0 | d11ch1b0
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    linarith only [d20ch0b0,r6,d11ch0b0,r28,d11b,negz,d10a,r18,r23,d2ch0b0,d21a,r16,r17,d0a,d22bz,r27,r33,r15,r12,r0,d4ch0b0,r34,r36,r49,r50,d23ch0b1,d17ch0b0z,r14,d1ch0b1,r19,d19ch0b1,r35]
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d23ch0b1,r50,r15,r6,d21a,r16,r33,d22bz,d1ch0b1,r12,r34,d20ch1b0,r18,r14,d17ch0b0z,r28,d2ch0b0,d4ch0b0,r17,r5,r36,r19,r0,r23,negz,r35,r27]
                                ·
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  linarith only [d11b,r6,d0a,d2ch0b0,r19,r27,r12,r44,r17,d11ch0b0,negz,d18ch0b1,r34,d8ch1b0,r15,r23,d17ch0b0z,r16,r33,d10a,d23ch1b0z,r26,d1ch0b1,r29,d19ch0b1,r49,d4ch0b0,d8a]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    linarith only [r31,r49,r35,d22bz,d2ch0b0,r36,d18ch0b1,d23ch0b1,d0a,r17,negz,r27,r16,d17ch0b0z,r34,d11ch0b0,d5ch0b0,d20ch0b0,d10a,r38,r12,d19ch1b0z,d8ch1b0,r50,r24,r44,r37h1b0,d11b,d19ch1b1,r15,r28,d21a,r26]
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r17,r34,r28,d5ch0b0,d11b,d18ch0b1,r24,d8ch1b0,r15,r12,r26,r27,d10a,r31,d17ch0b0z,r16,d2ch0b0,r38,d21a,r5,d22bz,d20ch1b0,d19ch1b0z,r50,negz,r44,d11ch0b0,d0a,r35,r36,d23ch0b1,r37h1b0]
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  linarith only [r24,r33,r27,d8ch1b0,d19ch1b1,d17ch0b0z,r34,d1ch0b1,r49,r37h1b0,r44,negz,r26,d23ch1b0z,r29,r15,d8a,r35,r31,r16,r1,d5ch0b0,r12,d18ch0b1,r19]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [r35,r28,d2ch0b0,r33,r50,d17ch0b0z,r16,r0,r23,r17,r18,d4ch0b0,r36,r19,d0bz,r34,d20ch0b0,d23ch0b1,d18ch0b0z,r14,d21a,r6,r27,d1ch0b1,r15,negz,r12,d22bz,r9]
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d17ch0b0z,r6,r16,r5,d20ch1b0,d7b,d12a,r27,d19ch0b0,d7ch0b0,r15,d0a,d22bz,d21a,r0,d2ch0b0,r17,d4ch0b0,r34,r50,r36,r26,d12ch1b0,negz,r14,r23,r12,r28,r35,d23ch0b1]
                                ·
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  linarith only [d19ch0b1,r34,r33,d1ch0b1,r27,d18ch0b0z,negz,d23ch1b0z,d18ch0b1,r49,r19,r44,r16]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    linarith only [r33,d18ch0b0z,r34,negz,r35,d1ch0b1,r9,r16,r14,r19,d21a,d22bz,r0,r6,r27,r36,r28,d19ch1b0z,d20ch0b0,r18,d0bz,d23ch0b1,r50]
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    linarith only [r27,d1ch0b1,r19,r36,d18ch0b1,r24,r33,d5ch0b0,r1,r35,d22bz,d20ch1b0,r31,r5,d23ch0b1,r37h1b0,d8ch1b0,r34,r50,r16,r44,r0,r26,r15,negz,r12,r28,d21a,d19ch1b0z]
                                ·
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  linarith only [r24,d1ch0b1,negz,d17ch0b0z,d8ch1b0,r34,r16,r49,r27,r31,r15,r37h1b0,r1,r35,r19,r44,d8a,d5ch0b0,d18ch0b1,r12,r33,r29,d19ch1b1,r26,d23ch1b0z]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r34,d4ch0b0,r27,d7b,r29,r28,r0,r26,r12,d17ch0b0z,d9ch1b0,r18,r16,d2ch0b0,d7ch0b0,r23,r49,r6,d19ch0b1,r1,r17,negz,d9a,r14,r15]
                            ·
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              linarith only [r29,r26,r19,r15,r27,r35,d9ch1b0,r16,d18ch0b1,r44,negz,r0,r28,d17ch0b0z,r17,r34,d2ch0b0,r12,d19ch1b1,d9a,d1ch0b1,d8a,r33,r18,d8ch1b0,r49]
                        ·
                          rcases d9c with d9ch0b0 | d9ch1b0
                          ·
                            rcases d11c with d11ch0b0 | d11ch1b0
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    linarith only [d1ch0b1,r33,r18,d0a,d22bz,d11b,r14,r0,r28,d11ch0b0,r6,r27,r50,negz,r19,r12,d21a,r35,r15,d17ch0b0z,r34,d10a,r16,r36,d23ch0b1,d4ch0b0,r17,d19ch0b1,d2ch0b0,r23,d20ch0b0,r49]
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d17ch0b0z,r18,d4ch0b0,r5,r16,r50,r19,d22bz,r12,r14,r15,r28,d20ch1b0,d2ch0b0,d1ch0b1,r27,d21a,r17,r35,negz,r0,r36,r23,d23ch0b1,r6,r33,r34]
                                ·
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d0a,r29,d2ch0b0,d7a,r6,d11b,r44,r49,d9b,d7ch1b0,r28,r17,d10a,r15,r18,d11ch0b0,d19ch0b1,d4ch0b0,r16,r23,d18ch0b1,r27,r34,d23ch1b0z,d9ch0b0,r12,d17ch0b0z,negz,r26]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    linarith only [negz,d18ch0b1,d11b,r34,d11ch0b0,r27,r38,d0a,d2ch0b0,r44,r28,r26,d23ch0b1,r49,d22bz,r37h1b0,d20ch0b0,r15,d17ch0b0z,r12,r24,r50,d7a,d19ch1b1,d7ch1b0,r36,r17,d19ch1b0z,d10a,d5ch0b0,r16,d21a,r35]
                                  ·
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    linarith only [d19ch1b0z,r36,d7a,r24,d21a,d18ch0b1,negz,d5ch0b0,d11b,d2ch0b0,r16,d10a,d20ch1b0,r50,r28,r27,d7ch1b0,r5,r35,r26,r37h1b0,d23ch0b1,r34,d11ch0b0,d22bz,r15,r44,r17,d0a,r12,r38,d17ch0b0z]
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  linarith only [r34,r1,d18ch0b1,r16,r33,d17ch0b0z,negz,r37h1b0,r29,r27,d7a,r24,r19,d7ch1b0,r30,d19ch1b1,d1ch0b1,r26,r44,d5ch0b0,r15,r12,r35,r49,d23ch1b0z]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    linarith only [r16,negz,d17ch0b0z,r34,d2ch0b0,r50,d1ch0b1,r18,r6,d22bz,r14,d23ch0b1,d0bz,r27,r12,d18ch0b0z,d20ch0b0,r35,r17,r9,r28,r19,d4ch0b0,r36,d21a,r15,r0,r33,r23]
                                  ·
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [negz,d0a,r15,r5,d12ch1b0,r34,r26,d17ch0b0z,d19ch0b0,r27,d4ch0b0,r6,r12,r50,d20ch1b0,r14,r0,d12a,r35,r36,r28,d9ch0b0,r16,d23ch0b1,r32,r23,d21a,r17,d22bz,d2ch0b0]
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  linarith only [d4ch0b0,d0a,r49,d17ch0b0z,r27,d1ch0b1,r29,r6,d9b,negz,r12,r19,r26,d9ch0b0,r33,d1ch0b0,d23ch1b0z,r17,d7a,d19ch0b1,r15,d18ch0b1,r44,r34,d7ch1b0,d2ch0b0,r23,r16]
                              ·
                                rcases d10c with d10ch0b0 | d10ch1b0
                                ·
                                  rcases r39 with r39h0b0 | r39h1b0
                                  ·
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    linarith only [d18ch0b1,r38,r39h0b0,r37h1b0,r16,r44,d5ch0b0,r24,d10ch0b0,d19ch1b0z,d7ch1b0,r27,d11ch1b0,r35,d7a,r34,r26]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      rcases d20c with d20ch0b0 | d20ch1b0
                                      ·
                                        have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                        linarith only [d1ch0b1,d23ch0b1,r0,r18,d21a,negz,r19,r6,d19ch1b0z,d20ch0b0,r27,r36,r14,r50,r16,d22bz,r33,r9,r34,r28,d0bz,r35,d18ch0b0z]
                                      ·
                                        have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        linarith only [r27,r36,d1ch0b1,d18ch0b1,r50,d7ch1b0,r19,r5,r0,r28,r44,d20ch1b0,d21a,r26,r34,r12,d5ch0b0,r33,r16,negz,r1,r37h1b0,d7a,d19ch1b0z,r15,r35,d22bz,r24,d23ch0b1]
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [r12,r19,d17ch0b0z,d19ch1b1,r16,r35,r24,r27,r44,r0,r37h1b0,r49,d5ch0b0,d23ch1b0z,r15,r33,r26,r34,negz,d7ch1b0,r1,d1ch0b1,d18ch0b1,d7a]
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [r9,d17ch0b0z,d2ch0b0,d10ch1b0,r15,d10a,r17,r12,d0a]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              linarith only [r34,r32,negz,r0,r29,r49,r1,r23,r14,d9ch1b0,d1ch0b1,r33,r19,d4ch0b0,d19ch0b1,r6,r15,r26,r27,r16,d17ch0b0z,r12]
                            ·
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              linarith only [r27,r26,r16,r28,r33,d9a,r44,r12,negz,r49,d18ch0b1,d1ch0b1,r34,d2ch0b0,r17,d7ch1b0,r29,r0,d19ch1b1,r15,r35,d17ch0b0z,d7a,d9ch1b0,r19,r18]
                      ·
                        rcases d7c with d7ch0b0 | d7ch1b0
                        ·
                          rcases d9c with d9ch0b0 | d9ch1b0
                          ·
                            rcases d11c with d11ch0b0 | d11ch1b0
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r16,d10a,d2ch0b0,r6,r50,d11b,r23,r33,d19ch0b1,d1ch0b1,r27,d0a,r35,d22bz,r28,r14,r49,d17ch0b0z,r17,r36,d11ch0b0,d23ch0b1,r19,d21a,r18,negz,r12,r0,d20ch0b0,r34,d4ch0b0,r15]
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [r5,r33,r35,d4ch0b0,d20ch1b0,d21a,r12,r23,d1ch0b1,d17ch0b0z,r18,negz,r36,r28,d23ch0b1,r14,r34,r50,r17,d2ch0b0,r27,r16,r19,r15,d22bz,r6,r0]
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r16,d11ch0b0,d2ch0b0,r6,r17,d10a,d8a,r12,d17ch0b0z,r44,d11b,d23ch1b0z,d1ch0b1,d8ch1b0,d0a,r34,r23,d4ch0b0,r27,r29,d19ch0b1,r15,r49,r33,negz,r19,r26,d18ch0b1]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    linarith only [d23ch0b1,d10a,r50,r37h1b0,r17,d19ch1b1,d8ch1b0,d19ch1b0z,d11b,d11ch0b0,r27,d22bz,r38,r12,r15,d0a,negz,r16,d17ch0b0z,r36,r35,r24,d20ch0b0,r28,d18ch0b1,r34,r49,d5ch0b0,r31,d21a,r26,r44,d2ch0b0]
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d2ch0b0,r12,d17ch0b0z,r15,d22bz,d19ch1b0z,r27,r34,d18ch0b1,d5ch0b0,r5,r35,d11b,r37h1b0,r28,d0a,r31,r16,d8ch1b0,d11ch0b0,r44,r36,d21a,d10a,r24,d20ch1b0,r26,d23ch0b1,negz,r50,r17,r38]
                                ·
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [r26,d19ch1b1,r12,r31,d5ch0b0,r49,r1,d1ch0b1,d23ch1b0z,r24,negz,r44,r19,r27,r16,r35,r29,d8ch1b0,d17ch0b0z,r34,r15,r37h1b0,r33,d8a,d18ch0b1]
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
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      linarith only [r27,d22bz,d2ch0b0,r31,r22,r12,d8ch1b0,r14,r50,r16,r28,r17,d12a,d12b,r35,r6,r15,d17ch0b0z,negz,r0,d23ch0b1,d21a,r34,d18ch0b0z,d20ch0b0,r7,r26,r36,d13ch0b0,d0a]
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [d0a,r14,r22,r50,d2ch0b0,r17,d8ch1b0,r36,r28,r0,d12a,r7,r31,d20ch1b0,r26,d13ch0b0,r12,r34,r15,d21a,d22bz,r27,negz,d19ch0b0,r16,r5,d23ch0b1,d12b,d17ch0b0z]
                                  ·
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [d13ch0b0,d18ch0b1,d12a,r16,r6,r23,r34,r15,d19ch0b1,negz,r27,d12ch1b0,r29,d0a,d8ch1b0,r12,d17ch0b0z,d4ch0b0,d23ch1b0z,r26,d2ch0b0,r49,r17,r44,d8a]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      linarith only [r17,d21a,r50,r34,d22bz,d19ch1b1,d18ch0b1,r31,d8ch1b0,d20ch0b0,d13ch0b0,d12b,d23ch0b1,r28,r44,r15,negz,d5ch0b0,r36,d17ch0b0z,r24,r26,d0a,r37h1b0,r49,d2ch0b0,d19ch1b0z,r35,r12,r27,r16,d12a]
                                    ·
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [r36,d0a,r5,r24,r17,d20ch1b0,r16,r28,r26,d2ch0b0,d18ch0b1,d23ch0b1,r31,d8ch1b0,d19ch1b0z,r34,d22bz,r44,negz,d13ch0b0,d12a,r27,r37h1b0,r35,d5ch0b0,d12b,r12,r50,d17ch0b0z,r15,d21a]
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r27,d17ch0b0z,r35,r26,d19ch1b1,r29,d18ch0b1,r15,d23ch1b0z,r19,negz,r49,r37h1b0,r33,d5ch0b0,d8a,r1,r24,r31,r44,d8ch1b0,d1ch0b1,r16,r34,r12]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have d13ch1b0z : ((-1:ℤ) + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  linarith only [r23,r16,r35,r14,r6,d7ch0b0,r27,d12ch1b0,r34,r26,d7b,d13ch1b0z,d19ch0b0,d4ch0b0,r0]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      linarith only [d21a,r26,d8ch1b0,r50,d20ch0b0,d19ch1b1,d22bz,r49,d1ch0b1,r24,r37h1b0,d18ch0b1,r35,r34,r31,d23ch0b1,r27,negz,r36,r28,r44,r0,r16,r19,r33,d5ch0b0,d19ch1b0z]
                                    ·
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      linarith only [d20ch1b0,r19,r12,r0,r33,r35,negz,r36,r27,r34,r24,d5ch0b0,r50,r16,r31,r5,d22bz,r44,d8ch1b0,d21a,d18ch0b1,d2ch0b0,r18,d19ch1b0z,r26,r28,r17,r15,d23ch0b1,r37h1b0,d1ch0b1]
                                  ·
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    linarith only [d8a,r37h1b0,r33,r49,r19,d5ch0b0,r16,d1ch0b1,r15,d18ch0b1,d19ch1b1,r12,negz,r44,r29,d23ch1b0z,r26,r1,d17ch0b0z,r24,r31,r34,d8ch1b0,r27,r35]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r15,d9a,r49,r17,r23,r18,r27,d4ch0b0,d7ch0b0,r34,r26,r12,d9ch1b0,r14,d2ch0b0,r6,r29,r28,d17ch0b0z,d7b,d19ch0b1,r0,r16,r1,negz]
                            ·
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r27,r26,r17,d9ch1b0,r49,r12,r15,r35,r18,r34,d2ch0b0,r0,r44,d19ch1b1,d1ch0b1,d8ch1b0,r19,r16,d17ch0b0z,r33,r29,d8a,d9a,negz,d18ch0b1,r28]
                        ·
                          rcases d9c with d9ch0b0 | d9ch1b0
                          ·
                            rcases r39 with r39h0b0 | r39h1b0
                            ·
                              rcases d11c with d11ch0b0 | d11ch1b0
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [d20ch0b0,r16,r15,r12,r28,d23ch0b1,d7a,r27,r36,r34,d11ch0b0,d0a,d21a,r39h0b0,d2ch0b0,d22bz,d7ch1b0,r0,r35,r38,negz,d18ch0b0z,r14,r26,r6,r50,r22,r17,r7,d17ch0b0z]
                                    ·
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [r16,r5,r28,d2ch0b0,d23ch0b1,r38,d7ch1b0,r14,r7,r0,d20ch1b0,r39h0b0,r50,r15,negz,r12,d22bz,r34,r26,r22,d19ch0b0,d21a,d11ch0b0,d0a,d17ch0b0z,r17,r36,d7a,r27]
                                  ·
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [d7ch1b0,d11ch0b0,negz,r15,d2ch0b0,d19ch0b1,r34,r27,r38,r29,r16,r44,r17,d18ch0b1,r12,r26,d4ch0b0,r6,r39h0b0,d17ch0b0z,r49,d23ch1b0z,r30,r23,d0a]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [r28,d20ch0b0,d21a,r50,r36,d17ch0b0z,r39h0b0,r16,d22bz,r37h1b0,d0a,r26,d2ch0b0,r24,d23ch0b1,d7a,r38,r34,d19ch1b0z,r15,r17,r27,r49,r12,d18ch0b1,r44,d11ch0b0,negz,d19ch1b1,d5ch0b0,r35,d7ch1b0]
                                    ·
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      linarith only [r16,d7ch1b0,d18ch0b1,r38,r27,r28,negz,r15,d17ch0b0z,d7a,d5ch0b0,d11ch0b0,r50,d21a,d23ch0b1,d22bz,r37h1b0,r35,r39h0b0,r34,r24,r12,r17,d20ch1b0,r36,r44,d2ch0b0,r5,d0a,r26,d19ch1b0z]
                                  ·
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    linarith only [r33,r37h1b0,r39h0b0,r44,r12,r27,d23ch1b0z,r34,d7ch1b0,r26,negz,d0a,r0,d18ch0b1,r19,d7a,r35,r24,r17,d2ch0b0,r15,r49,d17ch0b0z,d5ch0b0,r16,d19ch1b1,d1ch0b1]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [r18,r50,r28,r12,d17ch0b0z,r0,r36,d0bz,r17,r35,d18ch0b0z,d4ch0b0,d23ch0b1,r34,d1ch0b1,r9,r15,d21a,negz,r19,r6,d22bz,d2ch0b0,r23,d20ch0b0,r33,r16,r14,r27]
                                    ·
                                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [r14,d2ch0b0,r19,r9,r7,negz,r5,d21a,r22,d20ch1b0,r50,r15,r12,d1ch0b1,r18,r17,d22bz,r33,d23ch0b1,r35,r16,r27,d17ch0b0z,r0,r34,r28,d0bz,r36]
                                  ·
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [d18ch0b1,r49,negz,d1ch0b1,r27,r44,r19,d19ch0b1,r33,r34,d18ch0b0z,d23ch1b0z,r16]
                                ·
                                  rcases d10c with d10ch0b0 | d10ch1b0
                                  ·
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    linarith only [d11ch1b0,d10ch0b0,r38,r26,d7a,r24,d5ch0b0,r35,r44,r39h0b0,d7ch1b0,d19ch1b0z,r37h1b0,r16,d18ch0b1,r34,r27]
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    linarith only [r15,r17,d10ch1b0,d2ch0b0,d0a,d10a,r9,d17ch0b0z,r12]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    linarith only [r14,d18ch0b0z,r16,r15,r19,r0,r23,d22bz,r34,r17,d1ch0b1,negz,r12,d23ch0b1,d20ch0b0,r6,r50,d17ch0b0z,r28,d4ch0b0,r9,d0bz,r36,d2ch0b0,r33,r27,r35,d21a,r18]
                                  ·
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [negz,d2ch0b0,r35,r14,r12,r32,d21a,r36,d20ch1b0,r17,d12a,r16,d0a,r5,r0,r27,r34,r6,d23ch0b1,d17ch0b0z,d12ch1b0,r23,d4ch0b0,r50,r26,r28,d22bz,r15,d19ch0b0,d9ch0b0]
                                ·
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [r34,d9b,d9ch0b0,r15,r26,r29,d23ch1b0z,r17,d4ch0b0,negz,r12,r44,r23,r28,d7a,r6,r16,d19ch0b1,r18,d1ch0b0,r27,d17ch0b0z,r49,d7ch1b0,d2ch0b0,d18ch0b1,d0a]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    linarith only [r9,d20ch0b0,r33,d22bz,d18ch0b0z,d19ch1b0z,negz,d21a,d1ch0b1,r0,r14,r6,r16,r34,r28,r19,r50,d23ch0b1,r27,r35,r18,r36,d0bz]
                                  ·
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [r15,d23ch0b1,d19ch1b0z,d20ch1b0,r33,r28,d7ch1b0,r35,r26,r0,r36,r24,r16,r27,r44,negz,d22bz,d5ch0b0,r34,d7a,d1ch0b1,r1,r50,d18ch0b1,d21a,r12,r19,r5,r37h1b0]
                                ·
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [r0,d18ch0b1,d7ch1b0,d19ch1b1,r26,r12,r17,negz,d23ch1b0z,r37h1b0,r34,r27,d17ch0b0z,r49,r18,r28,r24,r19,d7a,r15,r16,r33,d5ch0b0,r44,d1ch0b1,r35,d2ch0b0]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r29,r27,r0,r6,d19ch0b1,r14,r49,d9ch1b0,r12,d1ch0b1,r26,d4ch0b0,r16,r33,r34,r23,r1,d17ch0b0z,r19,negz,r32,r15]
                            ·
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              linarith only [r18,negz,d9ch1b0,r15,r17,r35,d7a,r0,r12,r19,r33,d18ch0b1,r26,r34,r29,d17ch0b0z,r28,r16,r44,r27,d9a,r49,d2ch0b0,d19ch1b1,d7ch1b0,d1ch0b1]
                    ·
                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                      have cg22raw : 0 ≤ 10 * (a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (9) := by linarith only [r0,r12,r14,r15,r16,r17,d0a,d17ch0b0z,d1ch0b0,d2ch0b0]
                      have cg22 : 0 ≤ (a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg22raw; omega
                      linarith only [r15,d1ch0b0,d17ch0b0z,cg22,r17,r44,d14a,d18ch0b1,r16,d0a,d14ch1b0]
                  ·
                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                    have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                    linarith only [r12,r9,d8a,d8ch1b0,r8,d12a,r29,r26,d2ch0b0,r13,d17ch0b0z,r15,d18ch1b0z,d12ch1b0,d0a,r17,r27]
                ·
                  have cg27raw : 0 ≤ 2 * (m + ((-1:ℤ) * u0)) + (1) := by linarith only [r9,d0a]
                  have cg27 : 0 ≤ (m + ((-1:ℤ) * u0)) := by clear * - cg27raw; omega
                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                  linarith only [d8ch1b0,d12a,r23,r5,r12,d4ch1b0,r15,r13,d2ch0b0,cg27,d8a,r29,r26,d17ch0b0z,r27,r17,r37h1b0,d12ch1b0,d4a]
            ·
              rcases d4c with d4ch0b0 | d4ch1b0
              ·
                rcases d6c with d6ch0b0 | d6ch1b0
                ·
                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                  ·
                    rcases d9c with d9ch0b0 | d9ch1b0
                    ·
                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                      ·
                        rcases d20c with d20ch0b0 | d20ch1b0
                        ·
                          have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                          linarith only [r28,r6,r33,r0,r35,r50,r23,r16,d19ch0b0,r19,r27,d20ch0b0,d4ch0b0,d23ch0b1,d19ch0b1,d1ch0b1,negz,r34,d17ch0b0z,r36,r2,d21a,r49,r14,d22bz]
                        ·
                          have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                          have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                          linarith only [r33,r14,d21a,r35,r36,d19ch0b0,r50,d4ch0b0,r28,d23ch0b1,r19,negz,r23,r16,r6,r5,r27,r34,d1ch0b1,d22bz,r2,d20ch1b0,d17ch0b0z]
                      ·
                        have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                        linarith only [d8a,d8ch1b0,negz,r1,d19ch0b1,r29,r15,r12,r33,r8,d17ch0b0z,r27,d23ch1b0z,r26,r49,r34,r19,r16,d1ch0b1,r0]
                    ·
                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      linarith only [r34,r14,r0,d19ch0b1,d1ch0b1,r2,r26,d17ch0b0z,r49,r32,d9ch1b0,negz,r23,r16,r29,r19,r33,r27,d4ch0b0,r6]
                  ·
                    rcases d9c with d9ch0b0 | d9ch1b0
                    ·
                      rcases r37 with r37h0b0 | r37h1b0
                      ·
                        have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                        linarith only [r26,r34,d4ch0b0,r35,d8a,d19ch1b1,r49,r13,r31,r1,negz,r6,d1ch0b1,r23,r12,r29,r15,r33,r19,d8ch1b0,r16,r37h0b0,d17ch0b0z,r27]
                      ·
                        rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                        ·
                          rcases d11c with d11ch0b0 | d11ch1b0
                          ·
                            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [r28,r15,r50,d18ch0b1,d17ch0b0z,d19ch1b1,negz,r44,d21a,r35,r6,r26,d8ch1b0,d22bz,d18ch0b0z,r31,d23ch0b1,r34,r49,r36,r12,r16,d20ch0b0,r1,d11ch0b0,r27,r38,d19ch1b0z]
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [r16,r5,r31,r28,r27,r22,r44,d11ch0b0,d8ch1b0,r36,r12,d18ch0b1,d19ch1b0z,negz,r50,r26,r34,d22bz,r35,d21a,d23ch0b1,d20ch1b0,d17ch0b0z,r38,r1,r15,r7]
                            ·
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [d5ch0b0,d1ch0b1,r37h1b0,r35,d18ch0b1,r44,d18ch0b0z,r19,d23ch1b0z,d19ch1b1,r27,r47,d8ch1b0,negz,r26,r49,r33,r28,r24,r31]
                          ·
                            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                linarith only [r37h1b0,d18ch0b1,r33,d1ch0b1,d8ch1b0,d21a,negz,r27,r19,r16,r44,d5ch0b0,r34,r31,r28,r0,r50,d19ch1b0z,r35,d19ch1b1,r49,d22bz,r36,d23ch0b1,r26,d20ch0b0,r24]
                              ·
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r35,r1,d21a,r37h1b0,r5,r28,r44,r12,r15,r26,d8ch1b0,r27,r50,r19,d18ch0b1,r33,d5ch0b0,d22bz,r34,d23ch0b1,d1ch0b1,r0,r16,d19ch1b0z,r24,d20ch1b0,negz,r36,r31]
                            ·
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              linarith only [r19,r27,r44,r31,r49,d8ch1b0,d19ch1b1,r24,negz,d1ch0b1,d23ch1b0z,r34,r16,d5ch0b0,r37h1b0,r33,r26,d19ch1b0z,d18ch0b1,r35]
                        ·
                          have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                          have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                          linarith only [r29,d8ch1b0,r27,r49,d17ch0b0z,r35,r15,d1ch0b1,d19ch1b1,r6,d4ch0b0,r26,r33,r34,d8a,r12,r23,negz,r19,r1,d18ch1b0z,r31,r16,r13]
                    ·
                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      linarith only [r2,r29,r27,d17ch0b0z,d19ch1b1,d9a,r31,r0,r19,r13,d1ch0b1,r16,r49,r34,negz,r35,d9ch1b0,r33,d8ch1b0,r26]
                ·
                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                  ·
                    rcases d9c with d9ch0b0 | d9ch1b0
                    ·
                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                      ·
                        rcases d20c with d20ch0b0 | d20ch1b0
                        ·
                          have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                          have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                          linarith only [r23,r50,r33,d23ch0b1,r27,r2,r34,r6,r35,r16,d19ch0b1,negz,d1ch0b1,r49,d19ch0b0,d20ch0b0,d21a,d4ch0b0,r19,r14,d22bz,r0,d17ch0b0z,r28,r36]
                        ·
                          have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                          have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                          linarith only [r2,d17ch0b0z,d4ch0b0,r5,r28,d21a,r14,r23,r19,r35,r6,r36,r16,d1ch0b1,r50,negz,d22bz,d20ch1b0,r33,d19ch0b0,d23ch0b1,r27,r34]
                      ·
                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                        have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                        linarith only [r34,r49,r12,d23ch1b0z,negz,r16,r1,r19,r27,d8a,r26,r33,r8,r15,d8ch1b0,d17ch0b0z,r0,d1ch0b1,d19ch0b1,r29]
                    ·
                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      linarith only [r19,d19ch0b1,r32,r23,r27,r14,r6,r26,r29,r16,d1ch0b1,d4ch0b0,r49,r33,r34,r2,d17ch0b0z,r0,negz,d9ch1b0]
                  ·
                    rcases d9c with d9ch0b0 | d9ch1b0
                    ·
                      rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                      ·
                        rcases d7c with d7ch0b0 | d7ch1b0
                        ·
                          rcases d20c with d20ch0b0 | d20ch1b0
                          ·
                            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                            ·
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              linarith only [d19ch1b0z,r36,d20ch0b0,r29,r27,r33,r31,negz,r30,r0,d8ch1b0,r28,d1ch0b1,r50,r24,d17ch0b0z,r35,r2,r16,r44,d23ch0b1,d22bz,r19,r34,d18ch0b1,r26,d21a,d5ch0b0,d7ch0b0]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                linarith only [r37h0b0,d18ch0b0z]
                              ·
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [r37h1b0,r31,negz,d18ch0b1,r49,d5ch0b0,r16,r33,r35,r44,d1ch0b1,r19,r27,d23ch1b0z,r26,r24,r34,d19ch1b0z,d8ch1b0,d19ch1b1]
                          ·
                            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                            ·
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              linarith only [r26,r50,d17ch0b0z,d21a,r19,r31,r2,r16,d1ch0b1,r33,negz,r27,r44,d18ch0b1,d19ch1b0z,d22bz,d20ch1b0,r36,r28,r5,r34,r35,d8ch1b0,d23ch0b1]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                linarith only [r37h0b0,d18ch0b0z]
                              ·
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [d18ch0b1,d23ch1b0z,d1ch0b1,d19ch1b1,r26,r44,r35,r33,r37h1b0,d5ch0b0,r31,r19,r34,r27,d19ch1b0z,d8ch1b0,negz,r49,r16,r24]
                        ·
                          rcases d11c with d11ch0b0 | d11ch1b0
                          ·
                            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [r26,r36,r44,d21a,d7a,r6,d5ch0b0,negz,d20ch0b0,r1,d11ch0b0,d23ch0b1,r24,r12,d18ch0b0z,r50,r27,d7ch1b0,d18ch0b1,d19ch1b0z,r35,d22bz,r34,r38,r16,r28,r15,d17ch0b0z]
                              ·
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [r28,d23ch0b1,r5,r44,negz,d21a,d22bz,r22,d7a,r12,r38,d17ch0b0z,r35,r1,r50,d20ch1b0,r15,r34,d7ch1b0,r26,d19ch1b0z,r7,r36,d11ch0b0,r27,d18ch0b1,r16]
                            ·
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                              linarith only [r38,r1,r16,d19ch1b0z,d11ch0b0,d7ch1b0,r22,d17ch0b0z,d19ch1b1,negz,d7a,r34,r44,d23ch1b0z,r7,r49,r35,r15,d18ch0b1,r26,r12,r27]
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
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r44,d23ch0b1,r27,r26,r16,d19ch1b0z,r24,d20ch0b0,d7ch1b0,r19,d7a,d5ch0b0,r0,d21a,r35,d22bz,r34,negz,r50,d19ch1b1,d1ch0b1,r37h1b0,r36,d18ch0b1,r33,r49,r28]
                                ·
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  linarith only [negz,r5,r44,d1ch0b1,r12,r16,r34,d18ch0b1,d22bz,r26,r24,d21a,r28,d19ch1b0z,r27,r36,r0,r19,r33,d7ch1b0,d20ch1b0,d7a,r37h1b0,r50,r35,r15,r1,d23ch0b1,d5ch0b0]
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [d19ch1b1,r44,r24,r27,r35,r34,r16,d19ch1b0z,d7a,d1ch0b1,r49,d18ch0b1,d7ch1b0,r33,r19,r37h1b0,d5ch0b0,d23ch1b0z,r26,negz]
                      ·
                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                        have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                        have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        linarith only [r33,r15,r12,d8ch1b0,d17ch0b0z,d1ch0b1,r13,d4ch0b0,r35,r1,r49,r6,r23,r34,r26,r29,r16,d18ch1b0z,r19,r31,d8a,r27,negz,d19ch1b1]
                    ·
                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                      linarith only [r27,r34,r33,r31,d9ch1b0,d19ch1b1,negz,r26,r35,r49,d8ch1b0,r2,d9a,r29,r13,r0,r16,r19,d17ch0b0z,d1ch0b1]
              ·
                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                ·
                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  linarith only [d12a,r23,d12ch1b0,r16,r9,r12,d8a,r14,r4,d19ch0b1,d17ch0b0z,d4ch1b0,r15,negz,r1,r49,r27,r5,d8ch1b0,r29,r34,r26]
                ·
                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  linarith only [r49,r5,r2,r26,d19ch1b1,d8ch1b0,r16,r19,r33,r34,d1ch0b1,r31,r13,d17ch0b0z,r23,r35,d4ch1b0,r27,negz]
          ·
            rcases r37 with r37h0b0 | r37h1b0
            ·
              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
              linarith only [r29,d1ch1b1,r26,r17,r33,r15,d17ch0b0z,d12ch1b0,r12,r13,d8ch1b0,d8a,r37h0b0,d12a,r19]
            ·
              rcases r39 with r39h0b0 | r39h1b0
              ·
                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                linarith only [r39h0b0,r17,d17ch0b0z,r2,d1ch1b0z]
              ·
                rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                ·
                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                  linarith only [r0,d17ch0b0z,r39h1b0,d12a,d13ch0b0,d1ch1b0z,r15,r17,r12,d13ch0b1]
                ·
                  rcases r20 with r20h0b0 | r20h1b0
                  ·
                    rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
                    ·
                      rcases d4c with d4ch0b0 | d4ch1b0
                      ·
                        rcases d6c with d6ch0b0 | d6ch1b0
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            rcases d9c with d9ch0b0 | d9ch1b0
                            ·
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              linarith only [r27,r15,r14,r26,r22,d0bz,d1ch1b0z,d12ch1b0,r39h1b0,r35,r7,r17,d13ch1b1,r32,r20h0b0,d19ch0b0,d9ch0b0,r0,r16,r12,r34,d2ch0b0]
                            ·
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r49,d0bz,r6,r23,d1ch1b0z,r29,d4ch0b0,r20h0b0,d9ch1b0,d19ch0b1,r26,r19,r33,r17,r16,negz,d1ch1b1,r34,r14,r32,r27,r0]
                          ·
                            rcases d9c with d9ch0b0 | d9ch1b0
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d0bz,d21a,d9b,d1ch1b0z,r35,r36,r20h0b0,r27,r0,r7,d9ch0b0,d22bz,d23ch0b1,r50,r6,r28,r18,r1,r16,r29,r12,r15,r34,r17,r26,r14,r32,negz,d20ch0b0,r22]
                                ·
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  linarith only [r15,negz,r18,r28,d2ch0b0,r19,r36,d21a,r33,r5,d22bz,d20ch1b0,r34,d0bz,r7,r35,r16,d23ch0b1,r20h0b0,r50,d1ch1b0z,r14,r27,d1ch1b1,r12,r0,r22]
                              ·
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                linarith only [r16,negz,r35,r37h1b0,r24,r27,r28,d23ch1b0z,d1ch1b1,r33,r49,r19,d1ch1b0z,d0bz,d5ch0b0,r13,r34,r17,r18,d19ch1b1]
                            ·
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              linarith only [r34,r13,negz,r28,r35,d0bz,r19,r0,d9a,r20h0b0,r16,r49,r18,d19ch1b1,r33,r29,r27,d1ch1b0z,d1ch1b1,d9ch1b0]
                        ·
                          rcases d9c with d9ch0b0 | d9ch1b0
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              linarith only [r22,r12,d12ch1b0,d13ch1b1,r17,r14,d0bz,r27,d9ch0b0,r35,r16,r34,r20h0b0,r32,r26,d1ch1b0z,r7,d19ch0b0,d2ch0b0,r0,r15,r39h1b0]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [r26,r20h0b0,r12,negz,d9b,r6,r22,r18,d20ch0b0,r17,r15,r32,r35,r50,d0bz,r7,d21a,d1ch1b0z,r27,d23ch0b1,r14,r29,d22bz,d9ch0b0,r28,r1,r36,r34,r0,r16]
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [r18,r19,r14,r50,r7,r12,r16,r28,r20h0b0,d0bz,r5,r15,negz,d21a,d1ch1b0z,r22,r34,d23ch0b1,r0,d20ch1b0,d22bz,d1ch1b1,r27,d2ch0b0,r36,r33,r35]
                              ·
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                linarith only [negz,r16,r24,d5ch0b0,d1ch1b0z,r18,r17,d0bz,r28,r33,r19,r35,r34,d1ch1b1,d23ch1b0z,r49,r13,d19ch1b1,r27,r37h1b0]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              linarith only [d19ch0b1,r23,r27,r20h0b0,r26,r32,r6,r49,d0bz,r16,d1ch1b1,d9ch1b0,r0,r17,negz,r29,d4ch0b0,r14,r33,r19,r34,d1ch1b0z]
                            ·
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              linarith only [r35,negz,r28,d0bz,r20h0b0,r27,d9ch1b0,r29,r19,r16,r33,d1ch1b0z,r0,r18,d1ch1b1,r34,d9a,r49,d19ch1b1,r13]
                      ·
                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                        linarith only [r26,d1ch1b0z,r15,r27,r29,r5,d12ch1b0,r8,d17ch0b0z,r12,r39h1b0,r17,r20h0b0,d4ch1b0,d4a,d8a,d8ch1b0,d2ch0b0,d13ch1b1,r13,r37h1b0]
                    ·
                      rcases d4c with d4ch0b0 | d4ch1b0
                      ·
                        rcases d6c with d6ch0b0 | d6ch1b0
                        ·
                          rcases d7c with d7ch0b0 | d7ch1b0
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                linarith only [d1ch1b0z,d12ch1b0,r26,r16,r17,d13ch1b1,r2,r22,d19ch0b0,r7,r34,r14,d7ch0b0,r39h1b0,r27,d7b,r35]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r0,r6,r19,d7ch0b0,d0bz,d20ch0b0,r27,r28,r12,r22,d22bz,d23ch0b1,r33,r34,r7,d21a,r30,r15,d1ch1b0z,r35,r29,negz,r1,r14,r36,r20h0b0,r50,r18,r16,d1ch1b1]
                                ·
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r24,d1ch1b0z,d23ch1b0z,r13,d0bz,r37h1b0,r34,r17,d5ch0b0,d1ch1b1,r16,r35,r27,r49,negz,d19ch1b1,r28,r18,r19,r33]
                            ·
                              rcases d9c with d9ch0b0 | d9ch1b0
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [r23,d7ch0b0,d4ch0b0,d1ch1b0z,r34,d12ch1b0,d13ch1b1,r39h1b0,r14,r27,r26,d19ch0b0,r6,d7b,r20h0b0,r16,d0bz,r35]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    linarith only [r19,r27,r14,r50,d1ch1b1,r20h0b0,d23ch0b1,r17,d20ch1b0,r0,r16,r18,r28,r23,d0bz,d21a,r1,r35,r5,r15,r36,negz,d4ch0b0,r34,r6,d22bz,r12,r33,d1ch1b0z]
                                  ·
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    linarith only [r49,r27,d23ch1b0z,r34,negz,r16,d1ch1b0z,d0bz,r37h1b0,r28,d1ch1b1,r18,r17,r33,r13,d19ch1b1,r35,r24,d5ch0b0,r19]
                              ·
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [r12,r26,r49,r35,d12ch1b0,r28,r1,r47,r14,negz,d7ch0b0,r27,d7b,d5ch0b0,r37h1b0,r16,r34,d9a,r17,d20ch1b0,d5b,d13ch1b1,r39h1b0,r29,d1ch1b0z,d9ch1b0,r15,r36,r5,d20a,d17ch0b0z,r33]
                          ·
                            rcases d9c with d9ch0b0 | d9ch1b0
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [r26,r14,r27,r16,r32,d4ch0b0,r20h0b0,r34,r23,r39h1b0,d12ch1b0,d1ch1b0z,r6,d13ch1b1,r35,d19ch0b0,d9ch0b0,d0bz]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r16,r50,d1ch1b0z,r26,d23ch0b1,r12,r29,r0,r1,r6,r20h0b0,r22,d22bz,r14,r30,d20ch0b0,d1ch1b1,r34,r17,d0bz,r15,r18,negz,r35,r19,r36,r27,d21a,r7,r28,r33,d7ch1b0]
                                  ·
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    linarith only [r33,r49,d19ch1b1,r16,d1ch1b1,r35,d5ch0b0,r37h1b0,d23ch1b0z,d1ch1b0z,negz,r28,r17,r19,r34,r24,r18,d0bz,r13,r27]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [d13ch1b1,d1ch1b0z,r23,r32,d19ch0b0,r39h1b0,r6,d4ch0b0,d0bz,d9ch0b0,r34,d12ch1b0,r27,r35,r14,r20h0b0,r26,r16]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r5,r12,d1ch1b1,r34,d4ch0b0,d23ch0b1,r18,r14,r16,r36,d1ch1b0z,r0,r15,r27,r33,d0bz,d22bz,r20h0b0,r28,d21a,r23,negz,r17,r19,r50,r35,r1,r6,d20ch1b0]
                                  ·
                                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    linarith only [r35,negz,r28,d1ch1b1,r13,r24,d0bz,r37h1b0,r49,d5ch0b0,d23ch1b0z,r34,d1ch1b0z,r19,r17,r16,r33,d19ch1b1,r18,r27]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                linarith only [r16,r32,d9ch1b0,r27,r49,r26,r29,r20h0b0,r19,d1ch1b1,r33,r23,r34,r17,r0,d4ch0b0,d1ch1b0z,r14,d19ch0b1,r6,negz,d0bz]
                              ·
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r27,r16,r20h0b0,r13,r33,r18,r49,d1ch1b0z,d9ch1b0,d1ch1b1,d0bz,d19ch1b1,r19,d9a,r0,r29,r35,r28,r34,negz]
                        ·
                          rcases d20c with d20ch0b0 | d20ch1b0
                          ·
                            rcases d21c with d21ch0b0 | d21ch1b0
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                linarith only [r35,r2,r22,r18,d3a,r33,r27,r14,r20h0b0,r28,r15,r6,r21,r17,d1ch1b0z,d23ch0b1,d0bz,r7,r34,negz,d22bz,r50,r43,r36,d21a,d2ch1b1,r0,r16,d17ch0b1,d20ch0b0,r19,d1ch1b1]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  linarith only [r27,d12ch1b0,negz,r29,d12a,r17,r33,d8ch1b0,d19ch0b1,r34,r49,d17ch0b0z,r12,d1ch1b1,r15,r20h0b0,d8a,r13,d0bz,r19,d23ch1b0z,r7,r22,r16,r26]
                                ·
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [r24,r16,d1ch1b0z,r35,d5ch0b0,r17,r27,r13,d1ch1b1,negz,r19,d19ch1b1,r34,d23ch1b0z,r33,r18,r49,r28,d0bz,r37h1b0]
                            ·
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r29,r33,r46,r0,r27,r16,r35,r19,r17,r18,r22,d0bz,d20ch0b0,r28,d21a,r2,r7,d8a,d21ch1b0,r34,negz,d8ch1b0,r36,r49,d1ch1b1,r20h0b0,r14,r26,r6]
                          ·
                            rcases d11c with d11ch0b0 | d11ch1b0
                            ·
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              linarith only [d10a,r15,d1ch1b0z,d11b,d11ch0b0,r17,r12,r1,d17ch0b0z]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [d21a,d22bz,r33,r5,r36,r16,d1ch1b1,r7,d20ch1b0,r22,r28,r35,d1ch1b0z,r14,d23ch0b1,r18,r27,r19,d0bz,r2,r50,r20h0b0,r34,negz]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [r15,d8a,r34,r22,d19ch0b1,d12ch1b0,r33,r13,d23ch1b0z,r7,r27,d0bz,r29,r20h0b0,r26,d12a,d8ch1b0,negz,r19,d17ch0b0z,r16,d1ch1b1,r17,r49,r12]
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r34,d0bz,r16,d1ch1b0z,r35,r18,d19ch1b1,r19,d23ch1b0z,r28,r33,r13,r17,r24,r27,d1ch1b1,d5ch0b0,negz,r37h1b0,r49]
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                          have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          linarith only [r34,r49,d1ch1b0z,negz,d4ch1b0,r26,r27,d8ch1b0,r1,r17,r16,r22,r0,r12,r5,r7,r14,r29,r23,d19ch0b1,r15,d0bz,r20h0b0,d8a]
                        ·
                          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          linarith only [r12,d4ch1b0,r28,r35,d19ch1b1,d1ch1b0z,r15,r19,d1ch1b1,d4a,r0,r33,d0bz,r18,r5,r49,negz,r27,r20h0b0,r37h1b0,r16,r1,r34,r13,r8,r17]
                  ·
                    rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                    ·
                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                      have cg31raw : 0 ≤ 3072 * ((-28:ℤ) + ((-12:ℤ) * R) + ((-4:ℤ) * block) + ((-2:ℤ) * e2) + fw + (15 * g1) + h + ((-4:ℤ) * m) + ((-1:ℤ) * o) + (2 * th) + u1 + ((-11:ℤ) * u15) + (16 * u19) + ((-1:ℤ) * wp) + ((-46:ℤ) * x) + ((-1:ℤ) * yy) + ((-8:ℤ) * zz)) + (2452) := by linarith only [r0,r1,r12,r14,r15,r16,r17,r19,r27,r33,r34,d15a,r39h1b0,r49,negz,d13ch1b1,d17ch0b0z,d12ch1b0,d1ch1b1,d19ch0b1,r20h1b0]
                      have cg31 : 0 ≤ ((-28:ℤ) + ((-12:ℤ) * R) + ((-4:ℤ) * block) + ((-2:ℤ) * e2) + fw + (15 * g1) + h + ((-4:ℤ) * m) + ((-1:ℤ) * o) + (2 * th) + u1 + ((-11:ℤ) * u15) + (16 * u19) + ((-1:ℤ) * wp) + ((-46:ℤ) * x) + ((-1:ℤ) * yy) + ((-8:ℤ) * zz)) := by clear * - cg31raw; omega
                      linarith only [r17,r0,r39h1b0,r19,r41,r14,r16,r12,r1,r27,d17ch0b0z,r49,r20h1b0,r10,d19ch0b1,r33,cg31,d1ch1b1,d12ch1b0,r15,r34,d13ch1b1]
                    ·
                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      linarith only [r16,r13,r20h1b0,d1ch1b1,r17,d19ch1b1,d19ch1b0z,r33,d17ch0b0z,r18,r2,r28,r49,r46,negz,r19,d0bz,r36,r0,r35,r27,r34]
        ·
          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
          ·
            rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
            ·
              rcases d4c with d4ch0b0 | d4ch1b0
              ·
                rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
                ·
                  rcases d9c with d9ch0b0 | d9ch1b0
                  ·
                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                    ·
                      rcases d20c with d20ch0b0 | d20ch1b0
                      ·
                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                        have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        linarith only [d22bz,r35,r32,r0,r10,d19ch0b1,r50,r28,d17ch1b0z,r16,r22,r9,r7,d20ch0b0,r26,d19ch0b0,d5ch0b0,r36,negz,r17,r34,d9ch0b0,d23ch0b1,r27,r24,d21a,r14,r49]
                      ·
                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                        have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        linarith only [d20ch1b0,r22,r50,r28,d17ch1b0z,r7,d23ch0b1,r10,r16,r14,r35,d22bz,d21a,r27,d0bz,d1ch0b1,r9,r19,r33,r36,r5,negz,r34,r17,r18]
                    ·
                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      linarith only [r19,d1ch0b1,d18ch0b1,d18ch0b0z,r44,d23ch1b0z,r33,r16,r34,negz,r49,d19ch0b1,r27]
                  ·
                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                    linarith only [r10,r19,r29,r7,r26,negz,r17,r34,d19ch0b1,r0,r22,r32,d1ch0b1,r14,r33,d9ch1b0,r27,r49,r9,r16,d17ch1b0z]
                ·
                  rcases d9c with d9ch0b0 | d9ch1b0
                  ·
                    rcases r20 with r20h0b0 | r20h1b0
                    ·
                      rcases r39 with r39h0b0 | r39h1b0
                      ·
                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                        linarith only [r10,r39h0b0,d1ch1b0z]
                      ·
                        rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                        ·
                          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          linarith only [r12,r20h0b0,d13ch0b1,d1ch1b0z,d13ch0b0,r17,d0bz,r39h1b0,d12a,r3,r15]
                        ·
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                          have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                          linarith only [r22,d19ch0b0,r34,d12ch1b0,r7,r35,r26,r17,r20h0b0,d0bz,r14,r32,d13ch1b1,r16,d1ch1b0z,r39h1b0,d17ch1b0z,d9ch0b0,r27]
                    ·
                      have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                      linarith only [negz,r27,r17,r8,r28,r29,r18,d1ch1b0z,d19ch0b1,r16,r19,r20h1b0,r14,r33,r34,d0bz,r0,d1ch1b1,d9b,d17ch1b0z,d9ch0b0,r49]
                  ·
                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                    have cg32raw : 0 ≤ 4 * (((-1:ℤ) * R) + ((-1:ℤ) * e2) + fw + g1 + ((-2:ℤ) * m) + o + (2 * th) + u1 + ((-12:ℤ) * u15) + ((-1:ℤ) * zz)) + (3) := by linarith only [r0,r10,r14,r16,r17,r19,r26,r29,r32,r33,d15a,d18ch0b0z,d1ch1b1,d9ch1b0]
                    have cg32 : 0 ≤ (((-1:ℤ) * R) + ((-1:ℤ) * e2) + fw + g1 + ((-2:ℤ) * m) + o + (2 * th) + u1 + ((-12:ℤ) * u15) + ((-1:ℤ) * zz)) := by clear * - cg32raw; omega
                    have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                    have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    linarith only [r32,r10,d17ch1b0z,r34,r26,r49,d19ch0b1,r41,negz,r19,cg32,r16,r0,d1ch1b1,r14,r33,d9ch1b0,r27,r29,r17,r8]
              ·
                have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                linarith only [r5,d8ch1b0,r49,d19ch0b1,r23,d8a,r16,d4ch1b0,r29,r10,r17,r27,r43,d17ch1b0z,negz,r34,r15,r1,r26,d18ch0b0z,r14,r9,d17ch1b1]
            ·
              have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              linarith only [d8ch1b0,r15,r16,r26,r29,d18ch1b0z,r27,r44,r8,r34,r43,d19ch0b1,d12ch1b0,d18ch1b1,r3,d17ch1b1,r1,d12a,d8a,negz,r49,r9]
          ·
            rcases d9c with d9ch0b0 | d9ch1b0
            ·
              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
              ·
                rcases d4c with d4ch0b0 | d4ch1b0
                ·
                  rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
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
                          have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                          linarith only [r28,r49,d18ch0b1,r44,r35,d21a,r50,negz,d8ch1b0,r34,r19,r26,d20ch0b0,d19ch1b0z,d5ch0b0,r24,r33,r36,d22bz,d23ch0b1,r27,r0,d19ch1b1,r16,r37h1b0,r31,d1ch0b1]
                        ·
                          have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                          have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                          have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                          linarith only [d19ch1b0z,d8ch1b0,r35,r5,r27,r50,r28,r31,d17ch1b0z,r26,d20ch1b0,r19,r24,negz,r34,d22bz,d1ch0b1,r37h1b0,r36,d21a,r44,r16,d18ch0b1,d5ch0b0,r33,d23ch0b1]
                      ·
                        have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                        have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                        linarith only [d19ch1b1,d5ch0b0,d1ch0b1,d18ch0b0z,r16,negz,d23ch1b0z,r31,r37h1b0,r44,r34,d8ch1b0,r33,r26,r19,r27,r35,r24,r49,d18ch0b1]
                  ·
                    rcases r37 with r37h0b0 | r37h1b0
                    ·
                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                      linarith only [d18ch0b0z,r37h0b0]
                    ·
                      rcases r39 with r39h0b0 | r39h1b0
                      ·
                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                        linarith only [r10,r39h0b0,d1ch1b0z]
                      ·
                        rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                        ·
                          rcases d20c with d20ch0b0 | d20ch1b0
                          ·
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                            linarith only [r26,r37h1b0,r50,r28,r49,d18ch0b1,r24,r0,r16,r18,d1ch1b0z,d23ch0b1,d20ch0b0,r34,d22bz,d19ch1b1,r44,d0bz,d9ch0b0,r35,negz,d19ch1b0z,r27,d21a,r17,d5ch0b0,r36,r32]
                          ·
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                            have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            linarith only [r34,r5,r28,r50,r27,d1ch1b0z,d5ch0b0,d20ch1b0,r16,r36,r32,d18ch0b1,d19ch1b0z,r35,r24,d21a,d9ch0b0,r17,d17ch1b0z,r37h1b0,r18,d22bz,negz,r44,d23ch0b1,d0bz,r26]
                        ·
                          have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          linarith only [r18,r35,r28,r19,r44,d18ch0b1,r34,r49,r33,d5ch0b0,negz,d1ch1b1,d19ch1b1,r27,d23ch1b0z,d1ch1b0z,r37h1b0,d0bz,r16,r24,r17]
                ·
                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                  have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  linarith only [r31,r9,r27,r23,r49,r5,r14,r16,r10,r34,r35,r17,d17ch1b0z,r33,d18ch0b0z,r47,negz,d4ch1b0,r26,r28,d19ch1b1,d8ch1b0]
              ·
                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                linarith only [r27,r26,r29,d12a,d8a,d18ch1b0z,r44,r15,r9,d9ch0b0,r32,d17ch1b1,r33,d19ch1b1,negz,d8ch1b0,r43,r35,r16,r47,r8,r28,d12ch1b0,r49,r3,r34,d18ch1b1]
            ·
              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
              have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
              have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              linarith only [r46,r35,r36,d8ch1b0,r32,d19ch1b0z,r33,d19ch1b1,r48,r26,r27,r8,r29,r34,r28,r49,r13,r31,d17ch1b0z,r16,d9ch1b0,negz]
    ·
      rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
      ·
        rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
        ·
          have cg40raw : 0 ≤ 4 * ((-1:ℤ) + ((-2:ℤ) * R) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (2 * g1) + h + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (2) := by linarith only [r0,r1,r9,r10,r16,r17,d12a,d12ch1b0]
          have cg40 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * R) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (2 * g1) + h + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg40raw; omega
          have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
          have cg41raw : 0 ≤ 396 * ((-2:ℤ) + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + g1 + h + ((-2:ℤ) * o) + th + u19 + ((-4:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) + (238) := by linarith only [r0,r1,r5,r9,r10,r12,r14,r15,r16,r17,d5a,r34,d12a,r49,negz,d12ch1b0,d19ch0b1,d5ch1b0]
          have cg41 : 0 ≤ ((-2:ℤ) + ((-1:ℤ) * R) + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + g1 + h + ((-2:ℤ) * o) + th + u19 + ((-4:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) := by clear * - cg41raw; omega
          have cg45raw : 0 ≤ 2 * ((-1:ℤ) * u3) + (1) := by linarith only [d3a,d2ch0b1]
          have cg45 : 0 ≤ ((-1:ℤ) * u3) := by clear * - cg45raw; omega
          linarith only [r22,r15,r12,r0,r17,r9,d5ch1b0,d5a,r34,r21,r10,cg40,r5,negz,cg41,r16,r49,r1,d19ch0b1,cg45]
        ·
          have cg58raw : 0 ≤ 4 * (1 + P + ((-1:ℤ) * e2) + o + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) + (2) := by linarith only [r2,r7,r14,r16,r22]
          have cg58 : 0 ≤ (1 + P + ((-1:ℤ) * e2) + o + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg58raw; omega
          have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
          linarith only [cg58,negz,r2,r34,d5a,r49,d3a,r1,r9,r7,d19ch0b1,r16,d0bz,r22,d5ch1b0,d2ch1b1,r17,r21,r5]
      ·
        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
        have negz : ((-60:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
        have cg64raw : 0 ≤ 84 * ((-28:ℤ) + ((-10:ℤ) * R) + ((-5:ℤ) * block) + ((-2:ℤ) * e2) + fw + (15 * g1) + (2 * k) + ((-2:ℤ) * kr) + o + (20 * u19) + ((-1:ℤ) * wp) + ((-54:ℤ) * x) + ((-8:ℤ) * zz)) + (40) := by linarith only [r9,r13,r16,d0bz,r18,r27,r28,r33,r34,r35,r48,negz,d19ch1b0z]
        have cg64 : 0 ≤ ((-28:ℤ) + ((-10:ℤ) * R) + ((-5:ℤ) * block) + ((-2:ℤ) * e2) + fw + (15 * g1) + (2 * k) + ((-2:ℤ) * kr) + o + (20 * u19) + ((-1:ℤ) * wp) + ((-54:ℤ) * x) + ((-8:ℤ) * zz)) := by clear * - cg64raw; omega
        linarith only [r12,r1,r5,r16,r15,r13,cg64,d5ch1b0,d19ch1b1,r35,r33,r36,r18,r27,d5a,d0bz,r46,r34,d19ch1b0z,r9,r49,r28,r48]
theorem siteCutZero (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc block : ℤ)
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
    (h30 : ((if (kr ≤ sr) then kr else sr) ≤ po))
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
    (h46 : (((a + zz) + (4 * sc)) ≥ (-11:ℤ)))
    (h47 : (((((2 * (if ((-V) ≤ 0) then 0 else (-V))) - (2 * x)) + loss) - k) ≤ 6))
    (h48 : (((4 * (if ((-V) ≤ 0) then 0 else (-V))) - block) ≤ ((((((7 * x) - g1) - (2 * (loss - k))) + 12) - 0) - 0)))
    (h49 : (block ≥ 0))
    (h50 : (block = (if (g1 > (3 * x)) then (4 * ((if ((((4 * (if ((-V) ≤ 0) then 0 else (-V))) + 4) + (if (((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) ≤ ((((((g1 - x) + sc) + zz) + yd) + e2) + V)) then ((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) else ((((((g1 - x) + sc) + zz) + yd) + e2) + V))) ≥ 0) then (((4 * (if ((-V) ≤ 0) then 0 else (-V))) + 4) + (if (((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) ≤ ((((((g1 - x) + sc) + zz) + yd) + e2) + V)) then ((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) else ((((((g1 - x) + sc) + zz) + yd) + e2) + V))) else 0) / 4)) else 0))) : ((((((109 * x) + (16 * zz)) + (19 * R)) + (10 * block)) + 59) ≥ ((29 * g1) + (40 * (if ((-V) ≤ 0) then 0 else (-V))))) := by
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
  have d4a : (u4 ≤ (g + zd)) := by
    clear * - u4
    unfold u4
    first | (split <;> omega) | omega
  have r23 : (u4 ≤ wp) := h23
  have d5a : (u5 ≤ wp) := by
    clear * - u5
    unfold u5
    first | (split <;> omega) | omega
  have d5b : (u5 ≤ (g1 + yd)) := by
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
  have r46 : (((a + zz) + (4 * sc)) ≥ (-11:ℤ)) := h46
  have r47 : (((((2 * u19) - (2 * x)) + loss) - k) ≤ 6) := h47
  have r48 : (((4 * u19) - block) ≤ ((((((7 * x) - g1) - (2 * (loss - k))) + 12) - 0) - 0)) := h48
  have r49 : (block ≥ 0) := h49
  have d20a : (u20 ≤ ((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V)) := by
    clear * - u20
    unfold u20
    first | (split <;> omega) | omega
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
  have d21c : ((u21 = (((4 * u19) + 4) + u20))) ∨ ((0 = u21)) := by
    clear * - u21
    unfold u21
    first | (split <;> omega) | omega
  have d23c : ((g1 > (3 * x)) ∧ (u23 = (4 * u22))) ∨ ((¬ (g1 > (3 * x))) ∧ (0 = u23)) := by
    clear * - u23
    unfold u23
    first | (split <;> omega) | omega
  exact algebraicCut a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc block u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 d0a d0b r18 r19 d3a r21 r22 d4a r23 d5a d5b r24 r26 r27 r28 r29 d7a d7b r30 d8a d8b r31 d9a d9b r32 r33 r34 r35 r36 d10a d11b r38 d12a d12b d14a d14b d15a r41 r43 r44 r46 r47 r48 r49 d20a d21a d22b r50 d1c r20 d2c d4c d5c d6c d7c d8c d9c r37 d10c d11c d12c d13c r39 d14c d17c d18c d19c d20c d21c d23c
#print axioms siteCutZero
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
