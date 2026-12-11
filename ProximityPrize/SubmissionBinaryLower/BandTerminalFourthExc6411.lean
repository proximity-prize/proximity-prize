import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
private theorem algebraicCut (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc block u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 : ℤ)
    (r1 : (h ≥ 0))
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
    (r43 : (yy = u17))
    (r44 : (zz = u18))
    (r45 : ((-u11) ≤ (4 * R)))
    (r46 : (a ≥ 1))
    (r47 : (((a + zz) + (4 * sc)) ≥ 0))
    (r48 : (((((2 * u19) - (2 * x)) + loss) - k) ≤ 0))
    (r49 : (((4 * u19) - block) ≤ ((((((7 * x) - g1) - (2 * (loss - k))) + 0) - 0) - 0)))
    (r50 : (block ≥ 0))
    (d21a : (u21 ≥ (((4 * u19) + 0) + u20)))
    (d22b : (4 > (u21 - (4 * u22))))
    (r51 : (block = u23))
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
    (d21c : ((u21 = (((4 * u19) + 0) + u20))) ∨ ((0 = u21)))
    (d23c : ((g1 > (3 * x)) ∧ (u23 = (4 * u22))) ∨ ((¬ (g1 > (3 * x))) ∧ (0 = u23))) : ((((((109 * x) + (16 * zz)) + (19 * R)) + (10 * block)) + 0) ≥ ((29 * g1) + (40 * u19))) := by
  by_contra neg
  rcases d9c with d9ch0b0 | d9ch1b0
  ·
    rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
    ·
      rcases d8c with d8ch0b0 | d8ch1b0
      ·
        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
        ·
          have cg1raw : 0 ≤ 2 * ((-1:ℤ) * u3) + (1) := by linarith only [d3a,d2ch0b1]
          have cg1 : 0 ≤ ((-1:ℤ) * u3) := by clear * - cg1raw; omega
          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
          linarith only [cg1,d19ch0b1,d8ch0b0,d9ch0b0,negz,r50,r46,r34,d9b,d8b,r29,r28,r27,r26,r22,r21,r18,d0bz,r16,r15,r14,r12,r9,r3,r1]
        ·
          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
          linarith only [r22,r46,negz,r29,r7,d8b,r21,r33,r26,r27,r8,r28,r12,r15,r16,r34,r17,r35,r18,r14,d3a,r48,r50,d2ch0b1,d19ch1b1,d8ch0b0,d2ch0b0]
      ·
        rcases d5c with d5ch0b0 | d5ch1b0
        ·
          rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
          ·
            rcases d6c with d6ch0b0 | d6ch1b0
            ·
              rcases d4c with d4ch0b0 | d4ch1b0
              ·
                rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                ·
                  rcases d7c with d7ch0b0 | d7ch1b0
                  ·
                    rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                    ·
                      rcases d14c with d14ch0b0 | d14ch1b0
                      ·
                        rcases r39 with r39h0b0 | r39h1b0
                        ·
                          rcases d12c with d12ch0b0 | d12ch1b0
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d4ch0b0,d17ch0b0z,r28,r39h0b0,r35,d12ch0b0,d23ch0b1,r6,r14,d20ch0b0,r46,r50,d8ch1b0,r15,r16,r36,r26,d12b,r51,d2ch0b0,r17,d19ch0b1,r23,r12,r27,d0a,d22bz,d21a,negz,r34,r31]
                                ·
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d19ch0b1,r15,d12ch0b0,r13,r12,r4,r50,d23ch1b0z,r39h0b0,r17,d0a,d2ch0b0,d17ch0b0z,d12b,negz]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d21a,r6,r14,r51,r31,d22bz,r15,r39h0b0,d8ch1b0,r34,d17ch0b0z,d0a,r46,r12,r23,d2ch0b0,r16,r5,r27,d12b,d4ch0b0,r28,r36,negz,r35,r26,d20ch1b0,r17,d23ch0b1,d12ch0b0]
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [r17,negz,d12b,d19ch0b1,r50,d12ch0b0,d23ch1b0z,r13,r12,d0a,d17ch0b0z,d2ch0b0,r39h0b0,r15,r4]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r39h0b0,r12,d2ch0b0,d17ch0b0z,d4ch0b0,negz,r27,r15,r16,r50,d19ch1b1,r46,r6,d8ch1b0,r31,d8a,r23,r17,r26,r34,r35,r13,r37h0b0,r29,d0a]
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [d12ch0b0,r12,r24,r37h1b0,d12b,d8ch1b0,r17,d5ch0b0,d0a,r27,r39h0b0,r34,r35,r15,r31,d19ch1b0z,r26,r16,r13,d17ch0b0z,d2ch0b0]
                          ·
                            rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [d21a,r46,r27,r36,d1ch0b1,r34,r35,r28,d2ch0b0,negz,d0a,r15,d17ch0b0z,r12,r16,r51,r33,d22bz,r18,r39h0b0,d19ch0b1,d20ch0b0,r50,d23ch0b1,r6,r23,r14,r17,r19,d4ch0b0]
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [r16,r34,r15,negz,r27,d19ch0b1,r50,r39h0b0,r12,d8a,d12b,r17,d8ch1b0,d2ch0b0,d17ch0b0z,d23ch1b0z,r6,d4ch0b0,r29,d18ch0b1,d13ch0b0,r23,d0a,r26,r44]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [r6,r14,d2ch0b0,r16,r17,r33,negz,r19,r51,r27,d1ch0b1,r34,d21a,r12,d17ch0b0z,r46,d22bz,d20ch1b0,r28,r18,r5,r15,d23ch0b1,d4ch0b0,r35,r36,r23]
                                  ·
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d8a,d12b,d19ch0b1,r16,r34,r23,d23ch1b0z,d0a,r44,d2ch0b0,r50,d18ch0b1,d4ch0b0,r15,d17ch0b0z,negz,r6,d13ch0b0,r27,d8ch1b0,r29,r12,r39h0b0,r26,r17]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [r34,d21a,r46,d12ch1b0,r16,r44,r17,d20ch0b0,r6,d19ch1b0z,r50,d2ch0b0,negz,r36,d19ch1b1,r39h0b0,r27,r15,d17ch0b0z,r26,d8ch1b0,d22bz,r35,d13ch0b0,r51,d18ch0b1,r12,r31,r28,d23ch0b1,d0a]
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r16,r26,d8ch1b0,d23ch0b1,d20ch1b0,r5,d2ch0b0,r34,d17ch0b0z,r17,r31,r28,d0a,r15,r27,r51,r35,d12ch1b0,d19ch1b0z,d13ch0b0,r46,d22bz,r44,r36,d18ch0b1,r39h0b0,d21a,negz,r12]
                                ·
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [r46,d23ch1b0z,r15,d13ch0b0,r39h0b0,d19ch1b0z,r50,d12ch1b0,d0a,r16,d2ch0b0,r17,r34,d8ch1b0,r31,r44,r27,negz,d18ch0b1,r26,r35,d17ch0b0z,d19ch1b1,r12]
                            ·
                              have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              linarith only [r13,d2ch0b0,d8a,r17,r6,d4ch0b0,d12ch1b0,r23,r26,r27,d8ch1b0,r29,r9,r12,d12a,r15,d0a,d18ch1b0z,d17ch0b0z]
                        ·
                          rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                          ·
                            rcases d12c with d12ch0b0 | d12ch1b0
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                linarith only [r37h0b0,d18ch0b0z]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [d21a,d22bz,r16,r39h1b0,r50,r26,d2ch0b0,d19ch0b1,r46,r28,r35,d20ch0b0,r14,d13ch0b1,r36,d0a,d12ch0b0,r31,r17,d8ch1b0,r6,negz,r23,d12b,d23ch0b1,r27,r34,r15,r51,d4ch0b0,r12,d17ch0b0z]
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [r35,negz,d4ch0b0,r14,r23,r16,d20ch1b0,r15,d0a,r12,r46,d17ch0b0z,d21a,r5,r36,d12b,d13ch0b1,d22bz,r34,r17,r31,d8ch1b0,r6,r27,r28,d12ch0b0,d23ch0b1,r39h1b0,d2ch0b0,r51,r26]
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    linarith only [d4ch0b0,r23,r16,negz,d8ch1b0,d23ch1b0z,d18ch0b1,r44,r29,d1ch0b1,r50,r33,d17ch0b0z,d8a,r17,d13ch0b1,r15,d0a,d2ch0b0,d19ch0b1,r12,r39h1b0,r26,r19,r6,r27,r34]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [d19ch1b1,r35,r12,d23ch0b1,d12b,r15,r26,r36,d8ch1b0,r34,d17ch0b0z,r27,r24,r50,r37h1b0,d5ch0b0,r51,d18ch0b1,d13ch0b1,d2ch0b0,r44,d19ch1b0z,r17,d0a,r39h1b0,r28,d12ch0b0,r31,negz,d21a,r16,d22bz,d20ch0b0]
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [r36,d22bz,d12b,d20ch1b0,r12,r28,d19ch1b0z,r15,d17ch0b0z,negz,r24,d23ch0b1,r26,r35,r51,d21a,r37h1b0,r44,d8ch1b0,r16,d5ch0b0,d0a,d18ch0b1,d12ch0b0,r31,r27,d13ch0b1,d2ch0b0,r17,r39h1b0,r34,r5]
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    linarith only [r37h1b0,d0a,r39h1b0,r12,r44,d12ch0b0,r35,d17ch0b0z,r26,r27,d23ch1b0z,d18ch0b1,d8ch1b0,r16,d19ch1b1,d12b,r15,r17,r24,r34,d5ch0b0,d13ch0b1,negz,r50,d2ch0b0,d19ch1b0z,r31]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    linarith only [d20ch0b0,r12,r15,d4ch0b0,r18,d21a,r34,r16,r33,r50,r23,r27,r6,d1ch0b1,r51,r1,r35,d2ch0b0,r14,r36,r19,d22bz,negz,d17ch0b0z,r46,r28,d23ch0b1,r17,d19ch0b1]
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r39h1b0,d17ch0b0z,r33,r27,r16,r29,d2ch0b0,d23ch1b0z,d8a,d19ch0b1,r19,r17,r44,d1ch0b1,d18ch0b1,r15,r23,d13ch0b1,negz,d8ch1b0,d0a,r26,r50,r12,d4ch0b0,r34,r6]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r46,d17ch0b0z,d4ch0b0,r14,r19,r27,r33,d2ch0b0,r34,d23ch0b1,d20ch1b0,r5,r18,d21a,r36,r51,r23,d1ch0b1,r17,r28,r16,r6,r35,d22bz,r12,negz,r15]
                                  ·
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d0a,d2ch0b0,r50,r17,r19,r15,d18ch0b1,r6,r12,d8a,d13ch0b1,r16,r34,d4ch0b0,r23,d1ch0b1,d23ch1b0z,r39h1b0,d17ch0b0z,r44,r26,r33,d8ch1b0,d19ch0b1,r27,negz,r29]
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
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [d23ch0b1,r27,r15,d21a,r14,r17,r34,d20ch0b0,r9,d1ch0b1,r16,d2ch0b0,r8,d22bz,r28,d17ch0b0z,r18,r12,r36,r35,negz,r46,r33,r19,d18ch0b0z,r51,r6,d0bz]
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [r5,r19,r51,d2ch0b0,r15,d1ch0b1,r46,r8,d22bz,r14,r18,r35,r16,d23ch0b1,d20ch1b0,d17ch0b0z,negz,r28,r36,r12,r17,d21a,r34,r27,r33]
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d1ch0b1,d5ch0b0,d13ch0b1,d8ch1b0,r17,d2ch0b0,r39h1b0,r35,d17ch0b0z,r37h1b0,r12,r15,d23ch1b0z,d19ch1b1,r31,r24,r34,r33,d18ch0b1,d0a,r27,r26,r44,negz,r50,r16,r46,r19]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                              linarith only [r44,d19ch0b1,r6,r46,r29,d4ch0b0,r39h1b0,d2ch0b0,r27,r12,d13ch0b1,d8ch1b0,d17ch0b0z,d8a,r34,negz,r15,r23,r26,r17,r50,r16,d18ch1b0z,d0a,d18ch1b1]
                            ·
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                              linarith only [d8ch1b0,d8a,r26,r16,r39h1b0,r6,r27,r29,d0a,r13,negz,d17ch0b0z,d18ch1b0z,r46,r35,r31,d2ch0b0,r50,r17,d13ch0b1,r23,r12,r15,d19ch1b1,d4ch0b0,r34]
                      ·
                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                        linarith only [r12,d13ch0b0,d14a,d0a,d14ch1b0,r15,r17,d1ch0b0,d12a,r46,d17ch0b0z]
                    ·
                      rcases d14c with d14ch0b0 | d14ch1b0
                      ·
                        rcases r39 with r39h0b0 | r39h1b0
                        ·
                          rcases d12c with d12ch0b0 | d12ch1b0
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
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    have cg4raw : 0 ≤ 2672 * ((-1:ℤ) + P + ((-6:ℤ) * R) + V + ((-2:ℤ) * block) + ((-3:ℤ) * e2) + fw + ((-1:ℤ) * g) + (9 * g1) + h + ((-1:ℤ) * kr) + (9 * u19) + ((-1:ℤ) * u22) + ((-3:ℤ) * wp) + ((-24:ℤ) * x) + ((-5:ℤ) * zz)) + (1144) := by linarith only [r3,r7,r11,r14,r15,r16,r17,r18,r22,r24,r26,r27,r28,d7b,r34,r35,r36,r46,d21a,d22bz,r51,negz,d18ch0b0z,d2ch0b0,d5ch0b0,d7ch0b0,d20ch0b0,d23ch0b1]
                                    have cg4 : 0 ≤ ((-1:ℤ) + P + ((-6:ℤ) * R) + V + ((-2:ℤ) * block) + ((-3:ℤ) * e2) + fw + ((-1:ℤ) * g) + (9 * g1) + h + ((-1:ℤ) * kr) + (9 * u19) + ((-1:ℤ) * u22) + ((-3:ℤ) * wp) + ((-24:ℤ) * x) + ((-5:ℤ) * zz)) := by clear * - cg4raw; omega
                                    have cg5raw : 0 ≤ 2672 * (P + ((-6:ℤ) * R) + V + a + ((-2:ℤ) * block) + ((-2:ℤ) * e2) + fw + g + (8 * g1) + h + k + ((-3:ℤ) * kr) + ((-1:ℤ) * o) + ((-1:ℤ) * u0) + (9 * u19) + ((-1:ℤ) * u22) + ((-2:ℤ) * wp) + ((-24:ℤ) * x) + ((-5:ℤ) * zz)) + (1400) := by linarith only [r3,r7,r11,r14,r15,r16,r17,r18,r22,r24,r26,r27,r28,d7b,r34,r35,r36,r46,d21a,d22bz,r51,negz,d18ch0b0z,d2ch0b0,d5ch0b0,d7ch0b0,d20ch0b0,d23ch0b1]
                                    have cg5 : 0 ≤ (P + ((-6:ℤ) * R) + V + a + ((-2:ℤ) * block) + ((-2:ℤ) * e2) + fw + g + (8 * g1) + h + k + ((-3:ℤ) * kr) + ((-1:ℤ) * o) + ((-1:ℤ) * u0) + (9 * u19) + ((-1:ℤ) * u22) + ((-2:ℤ) * wp) + ((-24:ℤ) * x) + ((-5:ℤ) * zz)) := by clear * - cg5raw; omega
                                    have cg9raw : 0 ≤ 360 * (2 + P + ((-4:ℤ) * R) + (2 * V) + a + ((-2:ℤ) * e2) + (2 * fw) + g + (3 * g1) + (2 * h) + k + ((-4:ℤ) * kr) + ((-2:ℤ) * o) + ((-1:ℤ) * sc) + ((-1:ℤ) * u0) + ((-4:ℤ) * wp) + ((-2:ℤ) * x) + ((-3:ℤ) * zz)) + (345) := by linarith only [r3,r7,r11,r14,r15,r16,r17,r18,r22,r24,r26,r27,r28,d7b,r34,r35,r36,d12b,r46,d21a,d22bz,r51,d2ch0b0,d5ch0b0,d7ch0b0,d20ch0b0,r39h0b0,d12ch0b0,d23ch0b1,cg5]
                                    have cg9 : 0 ≤ (2 + P + ((-4:ℤ) * R) + (2 * V) + a + ((-2:ℤ) * e2) + (2 * fw) + g + (3 * g1) + (2 * h) + k + ((-4:ℤ) * kr) + ((-2:ℤ) * o) + ((-1:ℤ) * sc) + ((-1:ℤ) * u0) + ((-4:ℤ) * wp) + ((-2:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg9raw; omega
                                    have cg10raw : 0 ≤ 360 * ((2 * R) + a + ((-2:ℤ) * g1) + m + ((-1:ℤ) * o)) + (180) := by linarith only [r11,r14,r15,d12b,d12ch0b0]
                                    have cg10 : 0 ≤ ((2 * R) + a + ((-2:ℤ) * g1) + m + ((-1:ℤ) * o)) := by clear * - cg10raw; omega
                                    linarith only [cg10,cg9,cg4,d23ch0b1,r34,r46,r15,r28,r7,r35,d20ch0b0,r36,d22bz,r16,d21a,r51,r22,r24,r39h0b0,d17ch1b1,d2ch0b0,r43,r17,r44,r18,d18ch0b1,r27,d5ch0b0,d18ch0b0z,r3]
                                  ·
                                    have cg12raw : 0 ≤ 4 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + th + ((-1:ℤ) * zz)) + (2) := by linarith only [r9,r10,r14,r16,r17]
                                    have cg12 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + th + ((-1:ℤ) * zz)) := by clear * - cg12raw; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                    have cg16raw : 0 ≤ 118 * (2 + P + ((-3:ℤ) * R) + ((-3:ℤ) * e2) + fw + ((-2:ℤ) * g) + (3 * g1) + ((-2:ℤ) * kr) + ((-1:ℤ) * sr) + th + ((-2:ℤ) * wp) + ((-6:ℤ) * x) + ((-3:ℤ) * zz)) + (84) := by linarith only [r5,r7,r14,r16,r17,r22,r26,r27,r28,r31,r34,r35,r36,d21a,d22bz,r51,negz,d8ch1b0,d20ch1b0,d17ch1b0z,d23ch0b1,cg12]
                                    have cg16 : 0 ≤ (2 + P + ((-3:ℤ) * R) + ((-3:ℤ) * e2) + fw + ((-2:ℤ) * g) + (3 * g1) + ((-2:ℤ) * kr) + ((-1:ℤ) * sr) + th + ((-2:ℤ) * wp) + ((-6:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg16raw; omega
                                    linarith only [d12ch0b0,r7,r15,r26,r22,r27,r18,r17,cg12,r43,r34,r44,d18ch0b1,d17ch1b0z,r16,cg16,d8ch1b0,r39h0b0,d2ch0b0,r31,d17ch1b1,d12b,r28]
                                ·
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  linarith only [d18ch0b0z,negz,d12b,r39h0b0,r50,r17,d19ch0b1,d0a,r15,d2ch0b0,r13,r12,d12ch0b0,d23ch1b0z,r3]
                              ·
                                rcases r37 with r37h0b0 | r37h1b0
                                ·
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  linarith only [r37h0b0,d18ch0b0z]
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  linarith only [r16,r27,r31,d0a,r15,d12b,d8ch1b0,r39h0b0,d5ch0b0,d17ch1b1,d19ch1b0z,r24,d18ch0b1,r37h1b0,r34,r44,r17,d2ch0b0,r3,r26,r35,d12ch0b0,r43]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r8,d18ch1b0z,d18ch1b1,d19ch0b1,r43,r16,r21,r34,r46,r50,r15,r22,negz,r44,d3a,r3,d2ch0b1,r1,d17ch1b1]
                              ·
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [r29,r30,d17ch1b1,r13,d8ch1b0,r31,d7ch0b0,d0a,r34,r27,r17,r39h0b0,r16,d18ch1b0z,d2ch0b0,r15,d19ch1b0z,r43,r26,r3,r35]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have cg17raw : 0 ≤ 2 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r19,r33,d1ch0b1]
                                    have cg17 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) := by clear * - cg17raw; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    have cg22raw : 0 ≤ 30 * (((-2:ℤ) * R) + V + ((-2:ℤ) * e2) + fw + (2 * g1) + ((-2:ℤ) * kr) + o + ((-1:ℤ) * wp) + ((-2:ℤ) * zz)) + (23) := by linarith only [r6,r14,r16,r27,r28,r34,r35,r36,r46,d21a,d22bz,r51,negz,d18ch0b0z,d23ch0b1,d20ch0b0,cg17]
                                    have cg22 : 0 ≤ (((-2:ℤ) * R) + V + ((-2:ℤ) * e2) + fw + (2 * g1) + ((-2:ℤ) * kr) + o + ((-1:ℤ) * wp) + ((-2:ℤ) * zz)) := by clear * - cg22raw; omega
                                    linarith only [r33,cg22,r27,r28,r35,r16,d18ch0b1,r48,r44,r34,d19ch0b1]
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [d17ch1b1,d2ch0b0,r16,r39h0b0,r43,r15,r34,d12b,r8,d13ch0b0,negz,d18ch0b0z,d19ch0b1,d18ch0b1,r50,d0a,r44,r17,d23ch1b0z,r3]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have cg23raw : 0 ≤ 1228 * (2 + P + ((-9:ℤ) * R) + a + ((-2:ℤ) * block) + ((-3:ℤ) * e2) + fw + g + (11 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + ((-1:ℤ) * sr) + (8 * u19) + ((-3:ℤ) * wp) + ((-29:ℤ) * x) + ((-7:ℤ) * zz)) + (711) := by linarith only [r3,r5,r7,r9,r11,r14,r15,r16,r22,r26,r27,r28,r31,r34,r35,r36,d12a,r46,d21a,d22bz,r51,negz,d8ch1b0,d12ch1b0,d23ch0b1,d20ch1b0]
                                    have cg23 : 0 ≤ (2 + P + ((-9:ℤ) * R) + a + ((-2:ℤ) * block) + ((-3:ℤ) * e2) + fw + g + (11 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + ((-1:ℤ) * sr) + (8 * u19) + ((-3:ℤ) * wp) + ((-29:ℤ) * x) + ((-7:ℤ) * zz)) := by clear * - cg23raw; omega
                                    have cg26raw : 0 ≤ 1228 * (((-2:ℤ) * R) + (2 * g1) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * zz)) + (614) := by linarith only [r11,r14,r15,d12a,d12ch1b0]
                                    have cg26 : 0 ≤ (((-2:ℤ) * R) + (2 * g1) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * zz)) := by clear * - cg26raw; omega
                                    have cg31raw : 0 ≤ 184 * (2 + (2 * P) + ((-9:ℤ) * R) + (2 * a) + ((-1:ℤ) * block) + ((-5:ℤ) * e2) + (2 * fw) + (2 * g) + (10 * g1) + (2 * h) + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + ((-2:ℤ) * sr) + (4 * u19) + ((-4:ℤ) * wp) + ((-19:ℤ) * x) + ((-8:ℤ) * zz)) + (157) := by linarith only [r3,r5,r7,r9,r11,r14,r15,r16,r22,r26,r27,r28,r31,r34,r35,r36,r46,d21a,d22bz,r51,d8ch1b0,d23ch0b1,d20ch1b0,cg23,cg26]
                                    have cg31 : 0 ≤ (2 + (2 * P) + ((-9:ℤ) * R) + (2 * a) + ((-1:ℤ) * block) + ((-5:ℤ) * e2) + (2 * fw) + (2 * g) + (10 * g1) + (2 * h) + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + ((-2:ℤ) * sr) + (4 * u19) + ((-4:ℤ) * wp) + ((-19:ℤ) * x) + ((-8:ℤ) * zz)) := by clear * - cg31raw; omega
                                    linarith only [d20ch1b0,r44,r9,r31,d23ch0b1,r34,r16,r28,r46,r15,d17ch1b1,cg23,r19,r35,r22,d18ch0b1,r51,d21a,cg31,d8ch1b0,r33,cg26,r43,d1ch0b1,r27,r26,r36,d22bz,r5,r3]
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    linarith only [d18ch0b1,negz,r17,r50,d17ch1b1,d0a,d12b,r16,d23ch1b0z,r44,r43,r34,r8,d18ch0b0z,d13ch0b0,d2ch0b0,d19ch0b1,r39h0b0,r15,r3]
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                linarith only [negz,r16,r8,r43,d1ch0b1,r15,r50,d17ch1b1,d18ch1b0z,r44,r27,r19,r33,r46,r34,d18ch1b1,r1,d19ch0b1]
                            ·
                              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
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
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [r15,r50,r26,r43,r28,negz,r34,r27,d0a,r31,r24,r35,d19ch1b0z,d17ch1b1,r36,d22bz,d8ch1b0,d13ch0b0,d2ch0b0,r44,r51,d18ch0b1,r3,d19ch1b1,d23ch0b1,d5ch0b0,d21a,d20ch0b0,r39h0b0,r17,d12ch1b0,r37h1b0,r16]
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      linarith only [d22bz,r39h0b0,negz,d21a,r26,r31,d18ch0b1,r15,d13ch0b0,d8ch1b0,d20ch1b0,r43,r34,r46,d17ch1b1,r51,d0a,r16,r27,d23ch0b1,d12ch1b0,r36,d2ch0b0,r5,d19ch1b0z,r44,r28,r17,r35,r3]
                                  ·
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [r37h1b0,r16,r35,r15,r50,r31,d19ch1b1,r27,d0a,d19ch1b0z,r24,r26,r39h0b0,d13ch0b0,d2ch0b0,d12b,negz,d8ch1b0,r44,d23ch1b0z,r34,r43,d5ch0b0,d17ch1b1,d18ch0b1,r17,r3]
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                linarith only [r43,r35,negz,d17ch1b1,d19ch1b1,r31,r50,r19,r33,d18ch1b0z,r3,r26,r34,r15,r8,r1,r13,r46,d1ch0b1,d8ch1b0,r16,r27]
                        ·
                          rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                          ·
                            rcases d12c with d12ch0b0 | d12ch1b0
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have cg33raw : 0 ≤ 2 * ((2 * R) + a + ((-2:ℤ) * g1) + k + ((-1:ℤ) * kr) + m + ((-1:ℤ) * o) + ((-1:ℤ) * u0)) + (1) := by linarith only [r11,r14,r15,r18,r28,d12b,d12ch0b0]
                                    have cg33 : 0 ≤ ((2 * R) + a + ((-2:ℤ) * g1) + k + ((-1:ℤ) * kr) + m + ((-1:ℤ) * o) + ((-1:ℤ) * u0)) := by clear * - cg33raw; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    linarith only [d5ch0b0,d22bz,r22,d23ch0b1,r28,r35,d13ch0b0,d20ch0b0,r31,r46,r18,r16,negz,r26,d17ch1b1,r24,d12b,r36,d12ch0b0,r43,r17,r34,r15,r7,d8ch1b0,cg33,d21a,r27,d18ch0b0z,d2ch0b0,r3,r51]
                                  ·
                                    have cg38raw : 0 ≤ 2 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r17,d1ch0b0]
                                    have cg38 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg38raw; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                    have cg42raw : 0 ≤ 118 * (2 + P + ((-3:ℤ) * R) + ((-3:ℤ) * e2) + fw + ((-2:ℤ) * g) + (3 * g1) + ((-2:ℤ) * kr) + ((-1:ℤ) * sr) + th + ((-2:ℤ) * wp) + ((-6:ℤ) * x) + ((-3:ℤ) * zz)) + (84) := by linarith only [r5,r7,r9,r14,r16,r17,r22,r26,r27,r28,r31,r34,r35,r36,d21a,d22bz,r51,negz,d8ch1b0,d20ch1b0,d17ch1b0z,d23ch0b1,cg38]
                                    have cg42 : 0 ≤ (2 + P + ((-3:ℤ) * R) + ((-3:ℤ) * e2) + fw + ((-2:ℤ) * g) + (3 * g1) + ((-2:ℤ) * kr) + ((-1:ℤ) * sr) + th + ((-2:ℤ) * wp) + ((-6:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg42raw; omega
                                    linarith only [r43,r31,r7,r15,r22,r9,d18ch0b1,r28,d8ch1b0,d2ch0b0,r44,r27,r34,r17,d12ch0b0,d17ch1b1,d12b,cg38,r16,r26,r18,d17ch1b0z,cg42]
                                ·
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r50,r19,r16,d23ch1b0z,r34,r27,r44,d19ch0b1,d1ch0b1,d18ch0b1,r33,d18ch0b0z,negz]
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
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      linarith only [d21a,d22bz,r50,r34,r43,r35,r6,negz,r16,r27,d13ch0b0,d0a,d19ch1b1,d17ch1b1,d12b,r36,r44,r51,d18ch0b1,d23ch0b1,r46,d12ch0b0,d20ch0b0,d2ch0b0,d19ch1b0z,r17,r3,d8ch1b0,r28,r31,r15,r26]
                                    ·
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [d12ch0b0,d13ch0b0,d19ch1b0z,d18ch0b1,r15,d5ch0b0,d2ch0b0,r5,d21a,r24,r36,negz,r37h1b0,r34,d12b,d20ch1b0,r28,d8ch1b0,r26,r31,d23ch0b1,r43,r51,r27,r17,d0a,d22bz,d17ch1b1,r16,r44,r35,r3]
                                  ·
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d23ch1b0z,d17ch1b1,d8ch1b0,r27,r44,r15,r35,r26,r1,d19ch1b0z,r34,negz,r22,r3,r43,r31,r50,d19ch1b1,d18ch0b1,r16,d13ch0b0,r7,d12b]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                linarith only [r37h0b0,d18ch0b0z]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                      linarith only [r16,r36,d18ch0b0z,r34,d18ch0b1,d5ch0b0,r31,d23ch0b1,d12b,d21a,r28,r33,r35,r24,r19,d22bz,d1ch0b1,d8ch1b0,negz,r44,d17ch1b0z,r46,r51,d13ch0b0,r22,r26,d20ch0b0,r37h1b0,r7]
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [r34,negz,r19,d18ch0b0z,r16,r44,r33,d19ch0b1,d23ch1b0z,r27,d18ch0b1,r50,d1ch0b1]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have cg43raw : 0 ≤ 8 * (P + a + ((-2:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * u17) + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) + (1) := by linarith only [r1,r7,r14,r15,r16,r22,r43,r46,d17ch1b1]
                                      have cg43 : 0 ≤ (P + a + ((-2:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * u17) + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg43raw; omega
                                      have cg44raw : 0 ≤ 8 * (a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * u17) + ((-1:ℤ) * zz)) + (2) := by linarith only [r1,r14,r15,r16,r43,r46,d17ch1b1]
                                      have cg44 : 0 ≤ (a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * u17) + ((-1:ℤ) * zz)) := by clear * - cg44raw; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have cg51raw : 0 ≤ 59 * (2 + P + ((-3:ℤ) * R) + a + ((-3:ℤ) * e2) + fw + g + (3 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + ((-1:ℤ) * sr) + ((-1:ℤ) * u17) + ((-2:ℤ) * wp) + ((-6:ℤ) * x) + ((-3:ℤ) * zz)) + (42) := by linarith only [r3,r5,r7,r14,r15,r16,r22,r26,r27,r28,r31,r34,r35,r36,r43,d21a,d22bz,r51,negz,d8ch1b0,d23ch0b1,d20ch1b0,cg43]
                                      have cg51 : 0 ≤ (2 + P + ((-3:ℤ) * R) + a + ((-3:ℤ) * e2) + fw + g + (3 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + ((-1:ℤ) * sr) + ((-1:ℤ) * u17) + ((-2:ℤ) * wp) + ((-6:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg51raw; omega
                                      linarith only [cg43,r27,r43,r16,cg44,r3,r44,cg51,r26,r33,r31,r19,r34,d18ch0b1,r15,d8ch1b0,r22,d1ch0b1]
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      linarith only [d19ch0b1,r19,r27,r16,r34,r44,negz,r33,d1ch0b1,d18ch0b1,d23ch1b0z,r50,d18ch0b0z]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      linarith only [d20ch0b0,d18ch0b1,d12a,r15,r34,r50,r26,r37h1b0,r27,d5ch0b0,r17,d13ch0b0,r44,d23ch0b1,d19ch1b1,d22bz,r24,r31,d8ch1b0,r36,r28,d0a,negz,d21a,r51,r43,d19ch1b0z,r35,r16,d2ch0b0,d17ch1b1,r3,d12ch1b0]
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      linarith only [d23ch0b1,r35,d12ch1b0,d22bz,r36,d18ch0b1,d0bz,r5,r15,r17,r16,negz,r28,r22,d17ch1b1,r43,r44,r18,r9,d13ch0b0,r7,d2ch0b0,r34,r51,d19ch1b0z,d21a,r3,d20ch1b0]
                                  ·
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [r26,r27,d0a,d19ch1b0z,r34,d18ch0b1,d17ch1b1,r44,r31,r35,d12b,d13ch0b0,d8ch1b0,r50,d19ch1b1,r15,r16,r43,d12a,negz,d2ch0b0,d23ch1b0z,r17,r46,r3]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [d19ch0b1,d2ch0b1,d18ch1b1,r8,d3a,r22,d17ch1b1,r34,d18ch1b0z,r1,r50,r21,r46,r16,r3,r44,r15,r43,negz]
                            ·
                              have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r43,r33,d18ch1b0z,d19ch1b0z,d12b,r16,d17ch1b1,r27,r35,negz,r13,r26,d13ch0b0,r1,r34,r31,d19ch1b1,r50,d8ch1b0,r19,r3,d1ch0b1,r15]
                      ·
                        rcases r39 with r39h0b0 | r39h1b0
                        ·
                          have cg53raw : 0 ≤ 2 * (m + ((-1:ℤ) * u0)) + (1) := by linarith only [r9,d0a]
                          have cg53 : 0 ≤ (m + ((-1:ℤ) * u0)) := by clear * - cg53raw; omega
                          linarith only [r39h0b0,r43,d17ch1b1,r17,cg53,d14a,r3,d2ch0b0,r46,r15,d14ch1b0]
                        ·
                          have cg54raw : 0 ≤ 2 * (m + ((-1:ℤ) * u0)) + (1) := by linarith only [r9,d0a]
                          have cg54 : 0 ≤ (m + ((-1:ℤ) * u0)) := by clear * - cg54raw; omega
                          have cg55raw : 0 ≤ 2 * (3 + a + h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * u13) + ((-1:ℤ) * u17)) + (1) := by linarith only [r15,d12a,r43,d13ch0b0,d13ch0b1,d17ch1b1,r39h1b0]
                          have cg55 : 0 ≤ (3 + a + h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * u13) + ((-1:ℤ) * u17)) := by clear * - cg55raw; omega
                          linarith only [r3,d12a,r17,d14a,r43,cg54,r46,r15,d13ch0b1,d13ch0b0,d14ch1b0,cg55,d17ch1b1]
                  ·
                    rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                    ·
                      rcases d14c with d14ch0b0 | d14ch1b0
                      ·
                        rcases r39 with r39h0b0 | r39h1b0
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                linarith only [d2ch0b0,d7ch1b0,d4ch0b0,r36,r16,r39h0b0,r27,r23,r26,d23ch0b1,d19ch0b1,r28,negz,r51,d0a,d12b,d17ch0b0z,r46,r17,d22bz,r50,d20ch0b0,r6,r35,r12,r34,d13ch0b0,d21a,r15,r14,d7a]
                              ·
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [d9b,d12b,r16,r12,r39h0b0,d2ch0b0,r26,d7ch1b0,d17ch0b0z,r6,d23ch1b0z,d7a,negz,d0a,r15,r17,r13,r50,d19ch0b1,r27,r23,d13ch0b0,d4ch0b0,r34,r29,d9ch0b0]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r16,d20ch1b0,r15,d21a,d13ch0b0,r17,r28,d7ch1b0,r35,r12,d22bz,d12b,d7a,d4ch0b0,d0a,d17ch0b0z,r34,negz,r27,r39h0b0,r36,r5,r51,r23,d2ch0b0,d23ch0b1,r46,r6,r14,r26]
                              ·
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r27,d13ch0b0,r29,d12b,d7a,d9ch0b0,r23,d23ch1b0z,r26,d17ch0b0z,r34,r39h0b0,d0a,d4ch0b0,r16,r12,d9b,d19ch0b1,r13,r50,negz,r15,r6,r17,d2ch0b0,d7ch1b0]
                          ·
                            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r39h0b0,r15,r35,d23ch0b1,r13,d22bz,d7a,r27,r46,r26,d19ch1b1,d20ch0b0,d0a,d19ch1b0z,r51,d13ch0b0,d12b,r12,d17ch0b0z,r17,r6,d2ch0b0,r34,d7ch1b0,r36,r28,r50,r16,d21a,negz]
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [r28,negz,d0a,r12,d22bz,d17ch0b0z,d19ch1b0z,r34,d13ch0b0,r36,d23ch0b1,r51,d7a,r5,d2ch0b0,r15,r46,d12b,d21a,r39h0b0,r13,r35,d20ch1b0,d7ch1b0,r17,r16,r27,r26]
                            ·
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r15,r12,d7ch1b0,r17,d19ch1b0z,r13,d13ch0b0,d12b,r50,r39h0b0,r35,r16,d0a,r46,d17ch0b0z,d2ch0b0,d19ch1b1,d23ch1b0z,r34,r26,d7a,r27,negz]
                        ·
                          rcases d12c with d12ch0b0 | d12ch1b0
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
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d21a,r23,d12b,d13ch0b1,d2ch0b0,r36,r50,d22bz,r46,r51,r34,d23ch0b1,r28,d17ch0b0z,r17,d7ch1b0,d19ch0b1,r16,r14,r12,negz,d4ch0b0,r6,r15,d12ch0b0,d0a,d20ch0b0,r39h1b0,d7a,r27,r26,r35]
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [r46,r28,r39h1b0,d0a,d21a,r16,d12b,r26,r23,r17,r51,d2ch0b0,d13ch0b1,negz,r36,d23ch0b1,d17ch0b0z,d4ch0b0,r14,d20ch1b0,r15,r5,d22bz,d7ch1b0,r35,r12,r27,d7a,r34,r6,d12ch0b0]
                                ·
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [r34,d9ch0b0,r27,d19ch0b1,d13ch0b1,d4ch0b0,r17,r29,r26,d7a,d23ch1b0z,d9b,r23,r39h1b0,r50,d2ch0b0,d18ch0b1,negz,r18,r12,r16,r28,d7ch1b0,d17ch0b0z,r44,r15,d0a,r6]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [d0a,r51,r35,d2ch0b0,r26,negz,d19ch1b0z,d12ch0b0,r46,r44,d7a,d23ch0b1,d13ch0b1,d7ch1b0,r12,r28,d20ch0b0,r36,d21a,r15,r17,r6,d19ch1b1,d17ch0b0z,d22bz,r16,d12b,d18ch0b1,r34,r39h1b0,r50,r27]
                                  ·
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r16,d7a,r28,r35,d18ch0b1,r12,d20ch1b0,r51,d21a,r5,r44,r39h1b0,r36,d19ch1b0z,r17,r26,d17ch0b0z,d7ch1b0,r15,d2ch0b0,d22bz,r27,d12b,d13ch0b1,r46,negz,r34,d0a,d23ch0b1,d12ch0b0]
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [r12,r34,d12ch0b0,r26,d7ch1b0,r46,d19ch1b0z,r35,r50,r27,r39h1b0,negz,d23ch1b0z,r15,d17ch0b0z,r17,d2ch0b0,d0a,r44,d19ch1b1,d12b,d18ch0b1,r16,d13ch0b1,d7a]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [r29,d0a,r23,d7a,negz,d18ch1b1,d9ch0b0,d18ch1b0z,r27,d17ch0b0z,r34,r12,d4ch0b0,r46,r50,r16,r17,d9b,d13ch0b1,d19ch0b1,r15,r6,d2ch0b0,r44,r39h1b0,r26,d7ch1b0]
                              ·
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r46,r16,r35,r17,d18ch1b0z,r6,r34,r12,d4ch0b0,r13,d13ch0b1,d7a,d0a,d9b,r26,r29,d17ch0b0z,r15,d9ch0b0,r50,d2ch0b0,r27,d19ch1b1,negz,r39h1b0,r23,d7ch1b0]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [negz,d9ch0b0,r50,d19ch0b0,r35,r14,r46,r34,d22bz,r16,d23ch0b1,d21a,r15,d17ch0b0z,r36,r27,d2ch0b0,r39h1b0,d0a,r26,r32,r12,r28,r23,d19ch0b1,r6,d20ch0b0,d4ch0b0,d13ch0b1,r51,r17]
                                ·
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d7ch1b0,d23ch1b0z,d2ch0b0,d4ch0b0,r6,d9ch0b0,r16,d17ch0b0z,r34,r39h1b0,d0a,d7a,d13ch0b0,r29,r17,r13,d19ch0b1,r50,r12,negz,r23,r26,r15,d13ch0b1,r27,d12ch1b0,d9b]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [r15,d20ch1b0,d17ch0b0z,d0a,r27,d13ch0b1,r12,d23ch0b1,r26,r35,r14,r17,d19ch0b0,r34,r36,r51,r28,r32,r5,r39h1b0,negz,d4ch0b0,d9ch0b0,d22bz,r23,r6,d21a,r46,r16,d2ch0b0]
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [d9b,d4ch0b0,d0a,negz,d12ch1b0,d7ch1b0,d13ch0b0,r12,r50,d19ch0b1,r17,d23ch1b0z,r6,r39h1b0,r29,d9ch0b0,r23,d17ch0b0z,r34,d13ch0b1,r15,r13,d7a,r16,r26,r27,d2ch0b0]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [r26,r9,r29,r37h0b0,r17,r13,r15,d9b,r6,r23,d17ch0b0z,d4ch0b0,d9ch0b0,d12a,d12ch1b0,d0a,d7ch1b0,d2ch0b0,r12,r27,d7a]
                              ·
                                rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [r16,r8,r46,r6,r51,d23ch0b1,r28,r9,r33,r17,r19,d2ch0b0,negz,d22bz,r35,r12,r34,r27,r14,d18ch0b0z,d1ch0b1,d21a,d0bz,r36,d20ch0b0,d17ch0b0z,r15,r18]
                                    ·
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [r27,d0a,d19ch1b1,r34,r12,r26,d1ch0b1,d5ch0b0,d13ch0b1,r39h1b0,d7ch1b0,r46,d23ch1b0z,r16,d2ch0b0,r37h1b0,d17ch0b0z,r15,d7a,r50,d18ch0b1,r19,r35,r33,r44,r17,r24,negz]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [negz,r27,r12,r16,d20ch1b0,r8,r46,r28,r35,d21a,r17,r5,r19,r15,d17ch0b0z,d1ch0b1,r18,r36,d2ch0b0,d22bz,r51,r14,r33,r34,d23ch0b1]
                                    ·
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [d18ch0b1,r50,d23ch1b0z,r26,d0a,d1ch0b1,d7ch1b0,r33,r24,r44,r37h1b0,r34,r19,negz,r39h1b0,r16,r46,r15,r27,d17ch0b0z,d19ch1b1,d2ch0b0,r17,r12,d5ch0b0,d13ch0b1,d7a,r35]
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                  linarith only [r6,r12,d17ch0b0z,r27,r23,d4ch0b0,d7a,r29,d12ch1b0,d7ch1b0,d0a,r17,d18ch1b0z,d9b,r26,r9,d2ch0b0,d9ch0b0,d12a,r13,r15]
                      ·
                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                        linarith only [r15,d14a,d1ch0b0,d12a,d0a,d13ch0b0,r17,d14ch1b0,r12,r46,d17ch0b0z]
                    ·
                      rcases d12c with d12ch0b0 | d12ch1b0
                      ·
                        rcases d14c with d14ch0b0 | d14ch1b0
                        ·
                          rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have cg56raw : 0 ≤ 2 * ((2 * R) + a + ((-2:ℤ) * g1) + k + ((-1:ℤ) * kr) + m + ((-1:ℤ) * o) + ((-1:ℤ) * u0)) + (1) := by linarith only [r11,r14,r15,r18,r28,d12b,d12ch0b0]
                                  have cg56 : 0 ≤ ((2 * R) + a + ((-2:ℤ) * g1) + k + ((-1:ℤ) * kr) + m + ((-1:ℤ) * o) + ((-1:ℤ) * u0)) := by clear * - cg56raw; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [r36,r15,r26,negz,r16,d20ch0b0,r28,r24,d18ch0b0z,d7ch1b0,d7a,r46,d13ch0b0,d22bz,d17ch1b1,d2ch0b0,d12ch0b0,r34,r22,cg56,d23ch0b1,r43,r17,r27,d12b,r7,d21a,r18,d5ch0b0,r35,r51,r3]
                                ·
                                  have cg61raw : 0 ≤ 2 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r17,d1ch0b0]
                                  have cg61 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg61raw; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have cg65raw : 0 ≤ 118 * (2 + P + ((-3:ℤ) * R) + ((-3:ℤ) * e2) + fw + ((-2:ℤ) * g) + (3 * g1) + ((-2:ℤ) * kr) + ((-1:ℤ) * sr) + th + ((-2:ℤ) * wp) + ((-6:ℤ) * x) + ((-3:ℤ) * zz)) + (84) := by linarith only [r5,r7,r9,r14,r16,r17,r22,r26,r27,r28,d7a,r34,r35,r36,d21a,d22bz,r51,negz,d7ch1b0,d17ch1b0z,d20ch1b0,d23ch0b1,cg61]
                                  have cg65 : 0 ≤ (2 + P + ((-3:ℤ) * R) + ((-3:ℤ) * e2) + fw + ((-2:ℤ) * g) + (3 * g1) + ((-2:ℤ) * kr) + ((-1:ℤ) * sr) + th + ((-2:ℤ) * wp) + ((-6:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg65raw; omega
                                  linarith only [r16,r43,r28,r18,d7a,d12b,r22,r26,d2ch0b0,r27,cg61,r44,d17ch1b1,d18ch0b1,r15,d7ch1b0,r7,d12ch0b0,r34,d17ch1b0z,r9,cg65,r17]
                              ·
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                linarith only [r15,d2ch0b0,r17,d13ch0b0,d0a,r44,d18ch0b1,d23ch1b0z,d17ch1b1,d12a,negz,r34,d19ch0b1,r50,r16,r8,d18ch0b0z,d12b,r3,r43]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r24,d22bz,d21a,d23ch0b1,r44,d7a,d12b,r36,r51,r26,d18ch0b1,d19ch1b0z,r16,d18ch0b0z,r34,r28,d17ch1b1,r35,r6,d5ch0b0,r15,d13ch0b0,d20ch0b0,d7ch1b0,negz,r1,r43,r3,r27]
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [negz,d19ch1b0z,r51,d23ch0b1,d7a,d18ch0b1,r34,r28,r16,d22bz,r27,d20ch1b0,d13ch0b0,r22,r36,d17ch1b1,r1,r7,r3,r15,r35,d12b,d7ch1b0,d21a,r26,r43,r44,r5]
                              ·
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [r44,d23ch1b0z,d13ch0b0,r34,r1,d2ch0b0,d0a,d17ch1b1,r35,r26,d7ch1b0,d12b,negz,r43,r3,d19ch1b1,d7a,r17,r50,r27,d12a,r16,d18ch0b1,r15,d19ch1b0z]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                              linarith only [r1,r44,d3a,r43,negz,r3,r34,r15,d19ch0b1,d18ch1b1,d18ch1b0z,r46,d2ch0b1,r16,r8,r21,r22,d17ch1b1,r50]
                            ·
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              linarith only [d7a,r26,r43,r35,d17ch1b1,r15,negz,r3,r19,d19ch1b1,r16,d18ch1b0z,d1ch0b1,r34,d7ch1b0,r50,r13,r1,r27,d13ch0b0,r33,d19ch1b0z,d12b]
                        ·
                          rcases r39 with r39h0b0 | r39h1b0
                          ·
                            have cg66raw : 0 ≤ 2 * (m + ((-1:ℤ) * u0)) + (1) := by linarith only [r9,d0a]
                            have cg66 : 0 ≤ (m + ((-1:ℤ) * u0)) := by clear * - cg66raw; omega
                            linarith only [d17ch1b1,cg66,r46,r39h0b0,d14ch1b0,r43,d2ch0b0,r3,r15,d14a,r17]
                          ·
                            have cg67raw : 0 ≤ 2 * ((-1:ℤ) + a + h + ((-1:ℤ) * o) + ((-1:ℤ) * u17)) + (1) := by linarith only [r1,r15,r43,r46,d17ch1b1]
                            have cg67 : 0 ≤ ((-1:ℤ) + a + h + ((-1:ℤ) * o) + ((-1:ℤ) * u17)) := by clear * - cg67raw; omega
                            have cg68raw : 0 ≤ 3 * (a + h + m + ((-2:ℤ) * o) + ((-1:ℤ) * u0) + ((-1:ℤ) * u17)) + (1) := by linarith only [r3,r15,r17,d0a,d14a,r43,d14ch1b0,cg67]
                            have cg68 : 0 ≤ (a + h + m + ((-2:ℤ) * o) + ((-1:ℤ) * u0) + ((-1:ℤ) * u17)) := by clear * - cg68raw; omega
                            have cg69raw : 0 ≤ 3 * ((-1:ℤ) + a + ((-1:ℤ) * g) + h + m + ((-2:ℤ) * o) + ((-1:ℤ) * u17)) + (2) := by linarith only [r3,r15,r17,d0a,d14a,r43,d14ch1b0,cg67]
                            have cg69 : 0 ≤ ((-1:ℤ) + a + ((-1:ℤ) * g) + h + m + ((-2:ℤ) * o) + ((-1:ℤ) * u17)) := by clear * - cg69raw; omega
                            linarith only [d14a,r3,d14ch1b0,d12ch0b0,d13ch0b1,cg68,r39h1b0,cg69,r17,d17ch1b1,r15,d13ch0b0,r43]
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          rcases d20c with d20ch0b0 | d20ch1b0
                          ·
                            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                            ·
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                              have cg72raw : 0 ≤ 92 * (P + ((-7:ℤ) * R) + V + ((-3:ℤ) * block) + ((-3:ℤ) * e2) + (2 * fw) + g + (9 * g1) + ((-1:ℤ) * kr) + (2 * o) + ((-1:ℤ) * sc) + ((-1:ℤ) * sr) + (9 * u19) + (3 * u22) + ((-2:ℤ) * wp) + ((-30:ℤ) * x) + ((-6:ℤ) * zz)) + (77) := by linarith only [r3,r6,r7,r16,r19,r22,r24,r26,r27,r28,d7a,r33,r34,r35,r36,r46,d21a,d22bz,r51,negz,d7ch1b0,d5ch0b0,d1ch0b1,d20ch0b0,d23ch0b0z,d23ch0b1]
                              have cg72 : 0 ≤ (P + ((-7:ℤ) * R) + V + ((-3:ℤ) * block) + ((-3:ℤ) * e2) + (2 * fw) + g + (9 * g1) + ((-1:ℤ) * kr) + (2 * o) + ((-1:ℤ) * sc) + ((-1:ℤ) * sr) + (9 * u19) + (3 * u22) + ((-2:ℤ) * wp) + ((-30:ℤ) * x) + ((-6:ℤ) * zz)) := by clear * - cg72raw; omega
                              have cg76raw : 0 ≤ 498 * (1 + P + ((-3:ℤ) * R) + V + ((-3:ℤ) * e2) + (3 * fw) + (2 * g1) + h + k + ((-1:ℤ) * kr) + o + ((-1:ℤ) * sc) + ((-1:ℤ) * sr) + ((-1:ℤ) * u0) + ((-1:ℤ) * u17) + ((-1:ℤ) * u19) + u22 + ((-3:ℤ) * wp) + ((-1:ℤ) * x) + ((-2:ℤ) * zz)) + (248) := by linarith only [r3,r7,r15,r16,r17,r18,r19,r22,r24,r26,r27,r28,d7a,r33,r34,r35,r36,r43,r46,d21a,d22bz,r51,d17ch1b1,d7ch1b0,d2ch0b0,d5ch0b0,d1ch0b1,d20ch0b0,d23ch0b0z,d23ch0b1,cg72]
                              have cg76 : 0 ≤ (1 + P + ((-3:ℤ) * R) + V + ((-3:ℤ) * e2) + (3 * fw) + (2 * g1) + h + k + ((-1:ℤ) * kr) + o + ((-1:ℤ) * sc) + ((-1:ℤ) * sr) + ((-1:ℤ) * u0) + ((-1:ℤ) * u17) + ((-1:ℤ) * u19) + u22 + ((-3:ℤ) * wp) + ((-1:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg76raw; omega
                              linarith only [r34,r17,cg76,r16,r22,d21a,r28,r3,d22bz,r14,r43,r33,d2ch0b0,d17ch1b1,r26,r35,cg72,d7ch1b0,r6,r15,r36,r46,r7,r19,d1ch0b1,r51,d7a,d23ch0b1,d23ch0b0z,r27,d20ch0b0]
                            ·
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                              linarith only [r7,r33,r16,r34,d1ch0b1,r26,r32,r28,r22,negz,r4,r17,d17ch1b1,r50,r43,r46,d19ch0b1,d2ch0b0,r27,r19,r18,r15,d9ch0b0,d23ch1b0z,r3]
                          ·
                            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                            ·
                              have cg79raw : 0 ≤ 2 * ((-1:ℤ) + a + h + ((-1:ℤ) * o) + ((-1:ℤ) * u17)) + (1) := by linarith only [r1,r15,r43,r46,d17ch1b1]
                              have cg79 : 0 ≤ ((-1:ℤ) + a + h + ((-1:ℤ) * o) + ((-1:ℤ) * u17)) := by clear * - cg79raw; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have cg83raw : 0 ≤ 118 * (((-2:ℤ) * R) + a + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + fw + g + (3 * g1) + h + ((-1:ℤ) * sr) + ((-1:ℤ) * u17) + (4 * u19) + ((-11:ℤ) * x) + ((-3:ℤ) * zz)) + (30) := by linarith only [r3,r5,r8,r14,r15,r16,r26,r27,r28,d7a,r34,r35,r36,r43,d21a,d22bz,r51,negz,d7ch1b0,d20ch1b0,d23ch0b1,cg79]
                              have cg83 : 0 ≤ (((-2:ℤ) * R) + a + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + fw + g + (3 * g1) + h + ((-1:ℤ) * sr) + ((-1:ℤ) * u17) + (4 * u19) + ((-11:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg83raw; omega
                              have cg84raw : 0 ≤ 2 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r19,r33,d1ch0b1]
                              have cg84 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) := by clear * - cg84raw; omega
                              linarith only [cg79,r26,r51,r3,d7a,d7ch1b0,r19,r27,cg83,r36,d23ch0b1,r33,r15,r34,d21a,r8,d22bz,r16,cg84,r43,d20ch1b0,d1ch0b1,r5,r35,r28]
                            ·
                              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [d19ch0b1,r19,r46,d2ch0b0,r27,d1ch0b1,r33,d23ch1b0z,r16,d17ch1b1,r26,r28,r15,r17,r22,r7,r4,d9ch0b0,r50,r32,negz,r34,r18,r43,r3]
                        ·
                          rcases r37 with r37h0b0 | r37h1b0
                          ·
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r1,r46,d1ch0b1,r27,r50,r34,r43,r19,r13,d19ch1b1,d7a,r16,r8,r33,negz,r3,r15,r35,d7ch1b0,d17ch1b1,r37h0b0,r26]
                          ·
                            rcases d14c with d14ch0b0 | d14ch1b0
                            ·
                              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d23ch0b1,r28,r51,r17,r24,r35,r37h1b0,d17ch1b1,d22bz,r44,d7a,d20ch0b0,r34,d0a,d12ch1b0,d19ch1b0z,d19ch1b1,r27,negz,d13ch0b0,d5ch0b0,r26,d12a,r50,d21a,d2ch0b0,d7ch1b0,r43,r16,r15,r36,r3,d18ch0b1]
                                  ·
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [r35,r28,r44,d17ch1b1,d0bz,r7,r43,r34,d23ch0b1,d19ch1b0z,r18,r15,negz,d2ch0b0,d13ch0b0,r5,r51,r17,r16,r9,d21a,d20ch1b0,r36,r22,d12ch1b0,d22bz,d18ch0b1,r3]
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  linarith only [d13ch0b0,r16,r43,d12b,r35,d19ch1b0z,r15,negz,r34,d7a,d2ch0b0,r50,d19ch1b1,d17ch1b1,d23ch1b0z,d12a,r26,r44,d18ch0b1,r17,r27,d0a,d7ch1b0,r46,r3]
                              ·
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r35,d19ch1b1,r8,r27,d18ch1b0z,d17ch1b1,r1,r50,r13,r19,d7a,d1ch0b1,r15,negz,r33,r43,d7ch1b0,r26,r46,r16,r34,r3]
                            ·
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              linarith only [d7a,d5ch0b0,r37h1b0,r16,d7ch1b0,r43,d14ch1b0,d12a,d1ch0b0,r17,r13,r24,d12ch1b0,r26,r34,d13ch0b0,d17ch1b1,r15,r3,r27,d19ch1b0z,d14a,r35,d0a]
                ·
                  rcases d12c with d12ch0b0 | d12ch1b0
                  ·
                    rcases d7c with d7ch0b0 | d7ch1b0
                    ·
                      rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                      ·
                        rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                        ·
                          rcases r39 with r39h0b0 | r39h1b0
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [d12ch0b0,r39h0b0,d13ch1b0z,r1]
                          ·
                            rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                            ·
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              linarith only [r17,r9,d2ch0b0,d17ch0b0z,r12,d13ch1b1,d0a,r15,r39h1b0,d12ch0b0]
                            ·
                              have cg85raw : 0 ≤ 2 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r17,d1ch0b0]
                              have cg85 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg85raw; omega
                              have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                              linarith only [r16,d13ch1b0z,d18ch0b1,cg85,r44,r43,d17ch1b1,d2ch0b0,d12ch0b0,r39h1b0,r15,r3,d0a,d13ch1b1]
                        ·
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                          linarith only [r2,negz,r8,r44,d19ch0b1,d18ch1b0z,r33,r50,d1ch0b1,d18ch1b1,r34,r16,r27,r19]
                      ·
                        rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                        ·
                          rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              linarith only [r15,d12b,d19ch1b0z,d5ch0b0,negz,d13ch1b0z,d18ch0b1,r28,r16,d1ch0b0,r36,r51,r12,r17,r44,d22bz,d21a,d0a,r34,d18ch0b0z,d12ch0b0,r31,d2ch0b0,r24,d23ch0b1,r35,d8ch1b0,r3,r26,r27,d20ch0b0]
                            ·
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                              linarith only [r33,d19ch1b0z,negz,d1ch0b0,r44,r27,r34,r35,d22bz,d1ch0b1,r19,d23ch0b1,r28,d21a,r16,r36,d2ch0b0,r51,r5,d12ch0b0,r18,d13ch1b0z,d20ch1b0,r2,d18ch0b1]
                          ·
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r35,r34,r17,d12b,d23ch1b0z,d18ch0b0z,d13ch1b0z,d1ch0b0,d18ch0b1,negz,d2ch0b0,d19ch1b1,r27,d8ch1b0,r50,r44,r26,r31,r12,r18,r28,r16,r15,r3,d12ch0b0]
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                          linarith only [d13ch1b0z,r50,d2ch0b0,r18,d1ch0b1,d12ch0b0,d19ch1b1,r33,negz,r27,r35,r8,r16,r28,r13,d1ch0b0,r19,r34,d18ch1b0z,r2]
                    ·
                      rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                      ·
                        rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                        ·
                          rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                              linarith only [r27,d7a,negz,d23ch0b1,r34,d19ch0b1,r28,d0a,d2ch0b0,d12ch0b0,d1ch0b0,d20ch0b0,r36,r50,d12b,r6,d22bz,r14,d7ch1b0,r35,d13ch1b0z,r16,r51,d21a,r23,r3,d4ch0b0,r12,r26,r17,r15]
                            ·
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [d21a,r33,r14,r34,d22bz,r19,r46,d20ch1b0,r27,d0a,r35,d23ch0b1,r5,r51,r16,r18,r7,d12ch0b0,r15,d1ch0b0,r28,r36,r12,d13ch1b0z,d1ch0b1,r22,negz,d2ch0b0]
                          ·
                            have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            linarith only [r19,d18ch0b1,r50,r34,r33,d1ch0b1,r44,d18ch0b0z,r16,negz,d19ch0b1,d23ch1b0z,r27]
                        ·
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                          linarith only [d1ch0b1,negz,r44,r27,r50,d18ch1b1,r16,d18ch1b0z,r34,r19,r2,r33,d19ch0b1,r8]
                      ·
                        rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                        ·
                          rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              linarith only [d1ch0b0,r27,d12ch0b0,r16,d20ch0b0,negz,d0a,r51,d2ch0b0,d12b,d18ch0b0z,r44,r12,d21a,r34,r15,d7ch1b0,r24,r28,r17,d5ch0b0,d7a,d22bz,d18ch0b1,d13ch1b0z,r35,d19ch1b0z,r3,d23ch0b1,r26,r36]
                            ·
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              linarith only [r5,r35,d2ch0b0,d1ch0b1,d23ch0b1,d20ch1b0,d18ch0b1,d19ch1b0z,r51,negz,d12ch0b0,r36,r44,r34,r16,d21a,d13ch1b0z,d22bz,r18,r28,r2,d1ch0b0,r19,r33,r27]
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                            linarith only [r18,d18ch0b1,r27,d12ch0b0,d7ch1b0,r50,d19ch1b1,r44,r34,r35,d13ch1b0z,d1ch0b0,r12,r16,r17,d12b,r15,negz,d23ch1b0z,r26,r28,d7a,d18ch0b0z,r3,d2ch0b0]
                        ·
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          linarith only [r19,r2,r16,d19ch1b1,r50,r13,d1ch0b1,r8,d2ch0b0,d12ch0b0,d1ch0b0,r27,r35,r28,negz,r18,r34,d18ch1b0z,d13ch1b0z,r33]
                  ·
                    rcases d11c with d11ch0b0 | d11ch1b0
                    ·
                      have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                      linarith only [r38,d11ch0b0,d13ch1b0z,d12ch1b0]
                    ·
                      rcases d10c with d10ch0b0 | d10ch1b0
                      ·
                        rcases r37 with r37h0b0 | r37h1b0
                        ·
                          have cg87raw : 0 ≤ 4 * (R + ((-3:ℤ) * m) + u11) + (3) := by linarith only [d11b,r45,d10ch0b0]
                          have cg87 : 0 ≤ (R + ((-3:ℤ) * m) + u11) := by clear * - cg87raw; omega
                          linarith only [r13,r23,r27,d10ch0b0,d8ch1b0,r12,cg87,r6,d4ch0b0,d12ch1b0,d11ch1b0,r3,r26,r37h0b0,r15,d8a,d12a,r29]
                        ·
                          rcases r39 with r39h0b0 | r39h1b0
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [d10ch0b0,d12ch1b0,r38,r39h0b0,d13ch1b0z,d11ch1b0,r46]
                          ·
                            rcases d7c with d7ch0b0 | d7ch1b0
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [r23,r36,d17ch0b0z,r51,r50,r34,r16,d2ch0b0,r6,d21a,d20ch0b0,d19ch0b0,d13ch1b1,r35,negz,r14,d7b,r27,d22bz,r26,r28,r39h1b0,d4ch0b0,d23ch0b1,d12ch1b0,d19ch0b1,r46,d0a,r12,r17,r15,d7ch0b0]
                                    ·
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [d19ch0b1,r6,d2ch0b0,d23ch1b0z,d17ch0b0z,r29,r23,r34,r15,d0a,r38,d11ch1b0,r27,d8ch1b0,d1ch0b0,d4ch0b0,d8a,r50,r26,r16,r17,negz,r12,r46,d10ch0b0]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [d19ch0b0,r28,r35,r5,r27,d7b,r39h1b0,negz,d13ch1b1,r36,r51,d20ch1b0,r26,r14,d12ch1b0,r12,d21a,r17,d23ch0b1,r23,d2ch0b0,r46,r6,d22bz,r34,r15,d7ch0b0,d0a,d4ch0b0,r16,d17ch0b0z]
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [r23,r12,d8ch1b0,d2ch0b0,r46,d1ch0b0,negz,d8a,d4ch0b0,d17ch0b0z,r29,r6,r15,r17,r27,r26,d23ch1b0z,r50,d19ch0b1,r34,d11ch1b0,r38,d0a,r16,d10ch0b0]
                                ·
                                  rcases d14c with d14ch0b0 | d14ch1b0
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        linarith only [d17ch1b0z,d20ch0b0,d12ch1b0,r38,r18,d19ch0b1,r35,d22bz,d13ch1b0z,r14,r6,negz,r50,r34,d0bz,r28,d21a,d1ch0b0,d23ch0b1,r16,d11ch1b0,r51,d10ch0b0,r36,r17,r8,r46]
                                      ·
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        linarith only [r4,d1ch0b0,d8a,d19ch0b1,r8,r34,negz,r38,r29,d8ch1b0,r50,r16,d10ch0b0,d23ch1b0z,r26,d12ch1b0,r17,d13ch1b0z,d17ch1b0z,d11ch1b0,r27]
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        linarith only [r14,d13ch1b0z,r17,r8,r46,r34,r16,r18,d23ch0b1,r38,d11ch1b0,d21a,r51,d17ch1b0z,d10ch0b0,r36,negz,d0bz,r35,d22bz,r28,d12ch1b0,d1ch0b0,d20ch1b0,r5]
                                      ·
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        linarith only [d19ch0b1,d13ch1b0z,r38,r50,d23ch1b0z,r16,r17,r34,r29,r26,r4,r27,d11ch1b0,d10ch0b0,d1ch0b0,negz,d8ch1b0,d8a,d12ch1b0,r8,d17ch1b0z]
                                  ·
                                    have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                    have cg88raw : 0 ≤ 12 * ((-1:ℤ) + ((-1:ℤ) * R) + g1) + (6) := by linarith only [r13,r46,d13ch1b0z,d12ch1b0]
                                    have cg88 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + g1) := by clear * - cg88raw; omega
                                    have cg94raw : 0 ≤ 6 * (((-3:ℤ) * R) + ((-1:ℤ) * e2) + (2 * fw) + (3 * g1) + ((-1:ℤ) * m) + o + ((-1:ℤ) * u0) + ((-1:ℤ) * wp) + zd + ((-1:ℤ) * zz)) + (3) := by linarith only [r16,r17,d0a,r19,r24,r27,r33,d14a,r39h1b0,d5ch0b0,d14ch1b0,d1ch0b1,d13ch1b1,d12ch1b0,r37h1b0,cg88]
                                    have cg94 : 0 ≤ (((-3:ℤ) * R) + ((-1:ℤ) * e2) + (2 * fw) + (3 * g1) + ((-1:ℤ) * m) + o + ((-1:ℤ) * u0) + ((-1:ℤ) * wp) + zd + ((-1:ℤ) * zz)) := by clear * - cg94raw; omega
                                    have cg95raw : 0 ≤ 6 * (((-2:ℤ) * R) + ((-1:ℤ) * e2) + fw + (2 * g1) + ((-2:ℤ) * m) + o + ((-1:ℤ) * zz)) + (3) := by linarith only [r16,r19,r33,r39h1b0,d1ch0b1,d13ch1b1,d12ch1b0]
                                    have cg95 : 0 ≤ (((-2:ℤ) * R) + ((-1:ℤ) * e2) + fw + (2 * g1) + ((-2:ℤ) * m) + o + ((-1:ℤ) * zz)) := by clear * - cg95raw; omega
                                    linarith only [r17,r27,r24,r38,r16,d14a,d5ch0b0,cg94,d14ch1b0,r37h1b0,d10ch0b0,d11ch1b0,cg95,r13]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [d21a,r27,r46,r31,d11ch1b0,r13,d19ch1b0z,negz,r50,d10ch0b0,r34,r35,d0bz,r26,r17,d20ch0b0,r16,r36,d1ch0b0,r6,d23ch0b1,d19ch1b1,r51,r28,d22bz,d8ch1b0,r38,r18]
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d22bz,d8ch1b0,r46,r1,r28,r16,r15,d0bz,r51,r5,d19ch1b0z,r12,d23ch0b1,d21a,r18,r31,negz,d20ch1b0,r27,r34,d10ch0b0,r35,d1ch0b0,r36,r38,d11ch1b0,r17,r13,r26]
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  linarith only [r34,r27,r38,r17,d19ch1b1,negz,d8ch1b0,r13,r26,d23ch1b0z,d10ch0b0,r31,r35,r50,r18,d1ch0b0,d0bz,d11ch1b0,r28,r16,d19ch1b0z]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d22bz,d1ch0b0,d10ch0b0,r50,r18,d21a,r51,d11ch1b0,r16,d13ch1b0z,r35,d23ch0b1,d20ch0b0,r14,d12ch1b0,r34,r38,r23,d0bz,d19ch0b1,d4ch0b0,r36,r17,negz,r46,r28,r6]
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [negz,r17,r34,r50,r46,r38,r16,r14,d4ch0b0,d1ch0b0,r23,d13ch1b0z,r6,d19ch0b1,d23ch1b0z,d12ch1b0,d10ch0b0,d11ch1b0]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [r5,d13ch1b0z,r14,r46,d4ch0b0,d12ch1b0,d23ch0b1,r6,d1ch0b0,r35,d7ch1b0,negz,r51,r36,d22bz,r2,r28,d20ch1b0,d11ch1b0,r26,r34,d10ch0b0,r38,r17,r27,r23,r16,d7a,d21a]
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                    linarith only [d4ch0b0,r34,d12ch1b0,r17,d1ch0b0,r6,negz,d23ch1b0z,r14,d10ch0b0,r23,r38,r16,r50,d11ch1b0,d13ch1b0z,r46,d19ch0b1]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [d21a,d23ch0b1,r36,r13,r27,r38,r28,r16,d1ch0b0,d7a,negz,r6,r17,r50,d11ch1b0,d10ch0b0,d20ch0b0,d19ch1b1,d7ch1b0,r26,d19ch1b0z,r46,r51,r35,r34,d0bz,r18,d22bz]
                                  ·
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [r34,r38,d20ch1b0,r35,r51,d21a,d23ch0b1,r17,r28,r18,r36,d19ch1b0z,d7a,r15,negz,r26,r46,d7ch1b0,d10ch0b0,r5,r1,r27,r13,r16,d0bz,d22bz,r12,d11ch1b0,d1ch0b0]
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [d19ch1b0z,r18,d7ch1b0,d23ch1b0z,d10ch0b0,negz,r13,r17,r16,r50,d19ch1b1,r27,d7a,r38,r34,d1ch0b0,r28,d11ch1b0,r35,d0bz,r26]
                      ·
                        rcases r37 with r37h0b0 | r37h1b0
                        ·
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          have cg100raw : 0 ≤ 248 * (((-9:ℤ) * R) + ((-1:ℤ) * a) + ((-3:ℤ) * block) + ((-1:ℤ) * e2) + (2 * fw) + g + (12 * g1) + k + ((-1:ℤ) * kr) + ((-3:ℤ) * m) + o + po + ((-1:ℤ) * u0) + u11 + (13 * u19) + ((-1:ℤ) * wp) + ((-37:ℤ) * x) + ((-5:ℤ) * zz)) + (241) := by linarith only [r3,r8,r13,r16,d0a,r26,r27,r28,r29,d9b,r32,r33,r34,d10a,r45,r48,r50,negz,d13ch1b0z,d9ch0b0,d11ch1b0,r37h0b0,d12ch1b0]
                          have cg100 : 0 ≤ (((-9:ℤ) * R) + ((-1:ℤ) * a) + ((-3:ℤ) * block) + ((-1:ℤ) * e2) + (2 * fw) + g + (12 * g1) + k + ((-1:ℤ) * kr) + ((-3:ℤ) * m) + o + po + ((-1:ℤ) * u0) + u11 + (13 * u19) + ((-1:ℤ) * wp) + ((-37:ℤ) * x) + ((-5:ℤ) * zz)) := by clear * - cg100raw; omega
                          have cg101raw : 0 ≤ 248 * ((2 * R) + ((-2:ℤ) * m) + u11) + (124) := by linarith only [d10a,r45,d11ch1b0]
                          have cg101 : 0 ≤ ((2 * R) + ((-2:ℤ) * m) + u11) := by clear * - cg101raw; omega
                          linarith only [d9b,r33,d11ch1b0,r26,r37h0b0,r50,cg101,r12,d9ch0b0,r28,r34,cg100,d12a,r15,r29,d10ch1b0,r17,r32,d13ch1b0z,r48,d12ch1b0,r13,r27,d0a,d2ch0b0,r3,r16]
                        ·
                          rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                          ·
                            rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                            ·
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              linarith only [d10a,d10ch1b0,d2ch0b0,r17,r9,d0a,r12,d17ch0b0z,r15]
                            ·
                              have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                              have cg102raw : 0 ≤ 4 * (((-1:ℤ) * R) + ((-1:ℤ) * a) + ((-1:ℤ) * g) + g1 + h + ((-2:ℤ) * m) + ((-1:ℤ) * o) + th + ((-1:ℤ) * u0) + u11 + ((-1:ℤ) * zz)) + (3) := by linarith only [r11,r14,r15,r17,d0a,d11b,r38,d13ch1b0z,d1ch0b0,d12ch1b0,d10ch1b0]
                              have cg102 : 0 ≤ (((-1:ℤ) * R) + ((-1:ℤ) * a) + ((-1:ℤ) * g) + g1 + h + ((-2:ℤ) * m) + ((-1:ℤ) * o) + th + ((-1:ℤ) * u0) + u11 + ((-1:ℤ) * zz)) := by clear * - cg102raw; omega
                              linarith only [d2ch0b0,cg102,d10a,d18ch0b1,d11ch1b0,r3,r15,d10ch1b0,r44,r43,r38,d17ch1b1]
                          ·
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            have cg106raw : 0 ≤ 310 * ((-1:ℤ) + ((-7:ℤ) * R) + ((-1:ℤ) * a) + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + (7 * g1) + h + k + ((-2:ℤ) * kr) + po + (7 * u19) + ((-1:ℤ) * wp) + ((-19:ℤ) * x) + ((-4:ℤ) * zz)) + (292) := by linarith only [r3,r8,r13,r16,r17,d0a,r26,r27,r28,r29,d9b,r32,r33,r34,d12a,r48,r50,negz,d13ch1b0z,d9ch0b0,d2ch0b0,d18ch1b0z,d12ch1b0]
                            have cg106 : 0 ≤ ((-1:ℤ) + ((-7:ℤ) * R) + ((-1:ℤ) * a) + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + (7 * g1) + h + k + ((-2:ℤ) * kr) + po + (7 * u19) + ((-1:ℤ) * wp) + ((-19:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg106raw; omega
                            have cg108raw : 0 ≤ 2 * ((2 * R) + ((-1:ℤ) * e2) + fw + ((-2:ℤ) * g1) + k + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + o + u11 + ((-1:ℤ) * u19) + x) + (1) := by linarith only [r16,r28,r33,d10a,r38,r48,d11ch1b0]
                            have cg108 : 0 ≤ ((2 * R) + ((-1:ℤ) * e2) + fw + ((-2:ℤ) * g1) + k + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + o + u11 + ((-1:ℤ) * u19) + x) := by clear * - cg108raw; omega
                            linarith only [cg106,d9b,d13ch1b0z,r15,d12a,r27,r32,r17,d0a,d2ch0b0,r48,d12ch1b0,r34,d9ch0b0,d18ch1b0z,d10ch1b0,r50,r29,r26,r33,r12,r28,r16,d11ch1b0,cg108,r3]
              ·
                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                ·
                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have cg117raw : 0 ≤ 222 * ((-1:ℤ) + P + ((-2:ℤ) * R) + a + ((-3:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + (3 * g1) + h + (3 * k) + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + ((-1:ℤ) * u19) + ((-3:ℤ) * wp) + ((-3:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) + (204) := by linarith only [r4,r7,r12,r15,r16,r17,r18,r22,r26,r27,r28,r32,r33,r34,r46,r48,r49,r50,negz,d9ch0b0,d2ch0b0,d19ch0b1]
                  have cg117 : 0 ≤ ((-1:ℤ) + P + ((-2:ℤ) * R) + a + ((-3:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + (3 * g1) + h + (3 * k) + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + ((-1:ℤ) * u19) + ((-3:ℤ) * wp) + ((-3:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) := by clear * - cg117raw; omega
                  have cg118raw : 0 ≤ 2 * ((-1:ℤ) * u3) + (1) := by linarith only [d3a,d2ch0b1]
                  have cg118 : 0 ≤ ((-1:ℤ) * u3) := by clear * - cg118raw; omega
                  have cg122raw : 0 ≤ 1152 * ((-1:ℤ) + P + ((-1:ℤ) * R) + a + ((-3:ℤ) * e2) + fw + (2 * g1) + (2 * h) + k + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + ((-3:ℤ) * wp) + ((-1:ℤ) * x) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (1096) := by linarith only [r1,r4,r7,r12,r15,r16,r17,r18,r22,r26,r27,r28,r32,r33,r34,r46,r50,negz,d9ch0b0,d2ch0b0,d19ch0b1,cg117]
                  have cg122 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + a + ((-3:ℤ) * e2) + fw + (2 * g1) + (2 * h) + k + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + ((-3:ℤ) * wp) + ((-1:ℤ) * x) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg122raw; omega
                  have cg127raw : 0 ≤ 6 * ((-1:ℤ) + (2 * P) + ((-1:ℤ) * R) + (2 * a) + ((-5:ℤ) * e2) + fw + g1 + (2 * h) + k + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + ((-4:ℤ) * wp) + ((-2:ℤ) * yy) + ((-2:ℤ) * zz)) + (5) := by linarith only [r5,r7,r12,r14,r15,r16,r22,r23,r27,r28,r34,r46,d4ch1b0,cg122]
                  have cg127 : 0 ≤ ((-1:ℤ) + (2 * P) + ((-1:ℤ) * R) + (2 * a) + ((-5:ℤ) * e2) + fw + g1 + (2 * h) + k + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + ((-4:ℤ) * wp) + ((-2:ℤ) * yy) + ((-2:ℤ) * zz)) := by clear * - cg127raw; omega
                  linarith only [cg127,r3,r5,r27,cg118,r28,r22,d19ch0b1,r14,r15,r34,r23,d4ch1b0,negz,r50,r7,r16,r21]
                ·
                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                  linarith only [r13,r2,r3,r16,r23,r31,r34,r33,r28,r35,negz,d19ch1b1,d8ch1b0,r50,d4ch1b0,r26,d19ch1b0z,r27,r5,r48]
            ·
              rcases d7c with d7ch0b0 | d7ch1b0
              ·
                rcases d12c with d12ch0b0 | d12ch1b0
                ·
                  rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                  ·
                    rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                    ·
                      rcases d14c with d14ch0b0 | d14ch1b0
                      ·
                        rcases d4c with d4ch0b0 | d4ch1b0
                        ·
                          rcases r39 with r39h0b0 | r39h1b0
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [r15,r28,d20ch0b0,d8ch1b0,r51,r16,r14,r6,d12b,negz,d6ch1b0,d22bz,d6a,r35,d12ch0b0,r26,r27,d2ch0b0,d23ch0b1,r36,r17,d17ch0b0z,r46,r50,r12,r34,d21a,r39h0b0,d0a,r31,d19ch0b1]
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  linarith only [r39h0b0,negz,d19ch0b1,r13,d17ch0b0z,d0a,r17,r50,r12,r4,d23ch1b0z,d12b,d2ch0b0,d12ch0b0,r15]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r16,r17,r31,d0a,r5,r36,r35,d6ch1b0,d12ch0b0,d6a,r34,r51,d8ch1b0,d17ch0b0z,d23ch0b1,r26,d22bz,negz,r15,r46,r27,d20ch1b0,r6,r12,d21a,r28,d12b,r14,d2ch0b0,r39h0b0]
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  linarith only [r17,d12b,r50,d17ch0b0z,negz,d19ch0b1,r39h0b0,d2ch0b0,r13,d0a,r15,r4,r12,d12ch0b0,d23ch1b0z]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [d6a,d19ch1b1,r12,r39h0b0,r29,r6,d17ch0b0z,d6ch1b0,r34,r31,r27,r16,r37h0b0,d0a,r46,d8ch1b0,r50,negz,r17,d8a,d2ch0b0,r13,r35,r26,r15]
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [r31,d19ch1b0z,r34,d12b,r26,d12ch0b0,r35,d17ch0b0z,r24,r12,d8ch1b0,d5ch0b0,r15,d2ch0b0,r37h1b0,r13,r16,r27,d0a,r39h0b0,r17]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [negz,r6,r51,d8ch1b0,d0a,r39h1b0,r34,d22bz,r15,r46,r35,d2ch0b0,r36,d21a,r17,d20ch0b0,d12ch0b0,r12,d12b,r27,d6ch1b0,d17ch0b0z,r31,r26,d19ch0b1,d23ch0b1,d6a,r14,r50,r16,r28,d13ch0b1]
                                ·
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [d23ch1b0z,d19ch0b1,d12ch0b0,r34,d6ch1b0,r39h1b0,negz,r12,d12b,d6a,r50,r14,r6,d0a,r17,r16,r15,r46,d2ch0b0,d13ch0b1,d17ch0b0z]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r31,d17ch0b0z,r5,r14,d21a,d13ch0b1,r27,d6ch1b0,d22bz,d23ch0b1,d12ch0b0,r35,r46,d2ch0b0,r36,d8ch1b0,r16,r6,d20ch1b0,d12b,r39h1b0,r26,r34,d0a,r51,r12,r17,d6a,r28,r15,negz]
                                ·
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [r6,d0a,r4,r17,d23ch1b0z,d19ch0b1,d12ch0b0,r39h1b0,r46,r50,d2ch0b0,d12b,negz,d17ch0b0z,d13ch0b1,d6ch1b0,r12,r15,r16,r34,d6a]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  linarith only [d22bz,d20ch0b0,d13ch0b1,r50,r51,r6,r46,r17,r13,r36,r28,d19ch1b1,r35,d21a,d8ch1b0,d17ch0b0z,negz,r31,r27,r15,r16,r26,r34,r39h1b0,d2ch0b0,r12,d0a,d23ch0b1,d19ch1b0z,d12ch0b0,d12b]
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  linarith only [r31,r28,r5,d12b,negz,r12,r35,r15,r27,r36,d20ch1b0,r13,r34,d12ch0b0,d22bz,d13ch0b1,r16,d0a,d8ch1b0,r46,d2ch0b0,r26,d17ch0b0z,d19ch1b0z,r39h1b0,d23ch0b1,d21a,r17,r51]
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [d12ch0b0,r31,negz,r17,d19ch1b1,d2ch0b0,d23ch1b0z,d13ch0b1,d19ch1b0z,r27,d8ch1b0,r12,r39h1b0,r35,r50,r46,r15,d0a,d12b,r26,r13,r34,r16,d17ch0b0z]
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                            linarith only [r14,d19ch0b1,d8a,r46,d4a,d8ch1b0,d13ch0b0,d12a,r34,negz,r16,r5,d6ch1b0,r15,d6a,d4ch1b0,d0a,d2ch0b0,r29,r26,d17ch0b0z,r6,r17,r12,r27,r50]
                          ·
                            have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [d0a,r16,r17,r50,d6ch1b0,d2ch0b0,r29,r46,d8a,d12a,r5,d13ch0b0,r13,r15,d4ch1b0,d6a,r27,r34,r12,d17ch0b0z,d8ch1b0,r35,d4a,negz,d19ch1b1,r26,r31]
                      ·
                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                        linarith only [d13ch0b0,r17,d0a,r12,d14a,d1ch0b0,d14ch1b0,r15,d17ch0b0z,d12a,r46]
                    ·
                      rcases r39 with r39h0b0 | r39h1b0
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
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                have cg131raw : 0 ≤ 2672 * (P + ((-6:ℤ) * R) + V + a + ((-2:ℤ) * block) + ((-2:ℤ) * e2) + fw + g + (8 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + (9 * u19) + ((-1:ℤ) * u22) + ((-2:ℤ) * wp) + ((-24:ℤ) * x) + ((-5:ℤ) * zz)) + (1400) := by linarith only [r3,r7,r11,r14,r15,r16,r17,r18,r22,r24,r26,r27,r28,d7b,r34,r35,r36,r46,d21a,d22bz,r51,negz,d2ch0b0,d5ch0b0,d7ch0b0,d18ch0b0z,d20ch0b0,d23ch0b1]
                                have cg131 : 0 ≤ (P + ((-6:ℤ) * R) + V + a + ((-2:ℤ) * block) + ((-2:ℤ) * e2) + fw + g + (8 * g1) + h + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + (9 * u19) + ((-1:ℤ) * u22) + ((-2:ℤ) * wp) + ((-24:ℤ) * x) + ((-5:ℤ) * zz)) := by clear * - cg131raw; omega
                                have cg135raw : 0 ≤ 324 * ((-1:ℤ) + P + ((-2:ℤ) * R) + V + a + ((-2:ℤ) * e2) + fw + (3 * g1) + h + k + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + ((-1:ℤ) * u0) + (2 * u19) + ((-2:ℤ) * u22) + ((-2:ℤ) * wp) + ((-3:ℤ) * x) + ((-2:ℤ) * zz)) + (213) := by linarith only [r3,r7,r11,r14,r15,r16,r17,r18,r22,r26,r27,r28,d7b,r34,r35,d12b,r46,r51,d2ch0b0,d7ch0b0,d18ch0b0z,d12ch0b0,r39h0b0,d23ch0b1,cg131]
                                have cg135 : 0 ≤ ((-1:ℤ) + P + ((-2:ℤ) * R) + V + a + ((-2:ℤ) * e2) + fw + (3 * g1) + h + k + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + ((-1:ℤ) * u0) + (2 * u19) + ((-2:ℤ) * u22) + ((-2:ℤ) * wp) + ((-3:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg135raw; omega
                                linarith only [r7,r43,d17ch1b1,d5ch0b0,cg131,d2ch0b0,d18ch0b1,r35,cg135,r39h0b0,d20ch0b0,r24,d23ch0b1,d21a,r34,d18ch0b0z,r27,r22,r44,r16,r51,d12b,r17,r18,d12ch0b0,r46,r36,r3,d22bz,r15,r28]
                              ·
                                have cg141raw : 0 ≤ 4 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + th + ((-1:ℤ) * zz)) + (2) := by linarith only [r9,r10,r14,r16,r17]
                                have cg141 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + th + ((-1:ℤ) * zz)) := by clear * - cg141raw; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                have cg142raw : 0 ≤ 118 * (2 + P + ((-3:ℤ) * R) + ((-3:ℤ) * e2) + fw + ((-2:ℤ) * g) + (3 * g1) + ((-2:ℤ) * kr) + ((-1:ℤ) * sr) + th + ((-2:ℤ) * wp) + ((-6:ℤ) * x) + ((-3:ℤ) * zz)) + (84) := by linarith only [r5,r7,r14,r16,r17,r22,r26,r27,r28,r31,r34,r35,r36,d21a,d22bz,r51,negz,d8ch1b0,d20ch1b0,d17ch1b0z,d23ch0b1,cg141]
                                have cg142 : 0 ≤ (2 + P + ((-3:ℤ) * R) + ((-3:ℤ) * e2) + fw + ((-2:ℤ) * g) + (3 * g1) + ((-2:ℤ) * kr) + ((-1:ℤ) * sr) + th + ((-2:ℤ) * wp) + ((-6:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg142raw; omega
                                linarith only [r16,r7,d12b,r18,cg142,d18ch0b1,r39h0b0,r31,r44,d2ch0b0,d12ch0b0,r43,d17ch1b1,r26,d8ch1b0,r34,r15,r27,cg141,r28,d17ch1b0z,r17,r22]
                            ·
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                              linarith only [d12ch0b0,d19ch0b1,r50,d0a,d2ch0b0,d18ch0b0z,r39h0b0,d12b,r13,r17,negz,r12,r3,d23ch1b0z,r15]
                          ·
                            rcases r37 with r37h0b0 | r37h1b0
                            ·
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              linarith only [d18ch0b0z,r37h0b0]
                            ·
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              linarith only [r16,d8ch1b0,r39h0b0,r24,d12ch0b0,d17ch1b1,d18ch0b1,r43,r27,r15,r34,d19ch1b0z,r35,d5ch0b0,d0a,r37h1b0,d12b,r3,d2ch0b0,r26,r44,r17,r31]
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            linarith only [r3,r1,r8,d2ch0b1,r43,r21,r15,negz,r46,d17ch1b1,r22,d18ch1b1,r44,d18ch1b0z,d3a,r34,r16,d19ch0b1,r50]
                          ·
                            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            linarith only [r30,r31,r17,d2ch0b0,d17ch1b1,d19ch1b0z,r34,d8ch1b0,r43,r16,r39h0b0,d7ch0b0,r27,r13,r15,d18ch1b0z,d0a,r26,r35,r29,r3]
                      ·
                        rcases d4c with d4ch0b0 | d4ch1b0
                        ·
                          rcases d14c with d14ch0b0 | d14ch1b0
                          ·
                            rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have cg146raw : 0 ≤ 2 * ((2 * R) + a + ((-2:ℤ) * g1) + k + ((-1:ℤ) * kr) + m + ((-1:ℤ) * o) + ((-1:ℤ) * u0)) + (1) := by linarith only [r11,r14,r15,r18,r28,d12b,d12ch0b0]
                                    have cg146 : 0 ≤ ((2 * R) + a + ((-2:ℤ) * g1) + k + ((-1:ℤ) * kr) + m + ((-1:ℤ) * o) + ((-1:ℤ) * u0)) := by clear * - cg146raw; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [r46,r51,d23ch0b1,r24,r31,negz,d12ch0b0,r22,d8ch1b0,d13ch0b0,cg146,r17,r27,r15,d18ch0b0z,d5ch0b0,d22bz,r7,r28,d2ch0b0,d20ch0b0,r18,d12b,d17ch1b1,r35,r16,r36,r26,r43,d21a,r3,r34]
                                  ·
                                    have cg151raw : 0 ≤ 2 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r17,d1ch0b0]
                                    have cg151 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg151raw; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                    have cg152raw : 0 ≤ 118 * (P + ((-2:ℤ) * R) + ((-1:ℤ) * block) + ((-3:ℤ) * e2) + fw + ((-1:ℤ) * g) + (3 * g1) + o + ((-1:ℤ) * sr) + th + (4 * u19) + ((-2:ℤ) * wp) + ((-11:ℤ) * x) + ((-3:ℤ) * zz)) + (30) := by linarith only [r5,r7,r9,r14,r16,r17,r22,r26,r27,r28,r31,r34,r35,r36,d21a,d22bz,r51,negz,d8ch1b0,d23ch0b1,d20ch1b0,d17ch1b0z,cg151]
                                    have cg152 : 0 ≤ (P + ((-2:ℤ) * R) + ((-1:ℤ) * block) + ((-3:ℤ) * e2) + fw + ((-1:ℤ) * g) + (3 * g1) + o + ((-1:ℤ) * sr) + th + (4 * u19) + ((-2:ℤ) * wp) + ((-11:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg152raw; omega
                                    have cg156raw : 0 ≤ 6 * (P + (3 * R) + a + ((-1:ℤ) * e2) + fw + ((-1:ℤ) * g) + ((-3:ℤ) * g1) + k + (2 * m) + ((-1:ℤ) * sr) + ((-1:ℤ) * u0) + ((-1:ℤ) * wp)) + (3) := by linarith only [r7,r9,r11,r14,r15,r16,r17,r18,r22,r26,r27,r28,r31,d12b,d8ch1b0,d2ch0b0,d12ch0b0,d17ch1b0z]
                                    have cg156 : 0 ≤ (P + (3 * R) + a + ((-1:ℤ) * e2) + fw + ((-1:ℤ) * g) + ((-3:ℤ) * g1) + k + (2 * m) + ((-1:ℤ) * sr) + ((-1:ℤ) * u0) + ((-1:ℤ) * wp)) := by clear * - cg156raw; omega
                                    linarith only [d23ch0b1,r9,r15,r7,r31,r22,cg152,cg151,r43,r34,r36,d17ch1b1,r26,r27,r17,r28,cg156,d21a,d8ch1b0,d18ch0b1,d2ch0b0,d17ch1b0z,r51,r16,r5,r44,r35,d20ch1b0,d22bz]
                                ·
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  linarith only [r27,r19,d18ch0b1,d19ch0b1,d1ch0b1,r34,d23ch1b0z,r50,r33,r44,negz,r16,d18ch0b0z]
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
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [d13ch0b0,r16,r34,r6,d19ch1b0z,d20ch0b0,negz,r35,r46,d19ch1b1,r17,d12b,r26,r36,d22bz,d0a,r51,r3,d2ch0b0,d23ch0b1,d8ch1b0,r28,r50,d12ch0b0,r44,r15,d18ch0b1,r43,d17ch1b1,d21a,r27,r31]
                                    ·
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [d21a,r26,d18ch0b1,r31,d12b,r5,r16,d17ch1b1,d19ch1b0z,r37h1b0,r28,r51,d23ch0b1,r34,r17,d12ch0b0,d2ch0b0,negz,d20ch1b0,d13ch0b0,d8ch1b0,r15,r27,d0a,r43,r44,d5ch0b0,r35,r24,r36,d22bz,r3]
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    linarith only [d13ch0b0,r44,r27,r26,r34,r16,r15,negz,d12b,r35,d17ch1b1,d8ch1b0,r43,d23ch1b0z,r22,d19ch1b1,d19ch1b0z,r1,r3,d18ch0b1,r7,r31,r50]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                linarith only [d3a,r8,r3,r22,d17ch1b1,r16,r15,negz,d19ch0b1,r34,r1,d18ch1b1,d18ch1b0z,r50,r44,d2ch0b1,r21,r43,r46]
                              ·
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [d12b,d8ch1b0,r27,r16,r3,r34,r35,d18ch1b0z,r26,negz,r33,r1,d1ch0b1,d13ch0b0,d19ch1b0z,r13,r43,r15,r50,r31,r19,d19ch1b1,d17ch1b1]
                          ·
                            have cg159raw : 0 ≤ 2 * ((-4:ℤ) + a + m + ((-1:ℤ) * o) + u12 + ((-1:ℤ) * u17)) + (1) := by linarith only [r15,r43,r46,d17ch1b1,d13ch0b0,d12ch0b0]
                            have cg159 : 0 ≤ ((-4:ℤ) + a + m + ((-1:ℤ) * o) + u12 + ((-1:ℤ) * u17)) := by clear * - cg159raw; omega
                            linarith only [d12ch0b0,d14ch1b0,d0a,r39h1b0,r17,d17ch1b1,r43,d13ch0b1,r15,cg159,d13ch0b0,d14a,r3]
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have cg160raw : 0 ≤ 2 * ((-1:ℤ) + a + h + k + ((-1:ℤ) * kr) + ((-1:ℤ) * o) + ((-1:ℤ) * u0) + ((-1:ℤ) * u17)) + (1) := by linarith only [r1,r15,r18,r28,r43,r46,d17ch1b1]
                            have cg160 : 0 ≤ ((-1:ℤ) + a + h + k + ((-1:ℤ) * kr) + ((-1:ℤ) * o) + ((-1:ℤ) * u0) + ((-1:ℤ) * u17)) := by clear * - cg160raw; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r5,r50,r26,r34,r27,d4ch1b0,r28,d17ch1b1,r21,d2ch0b0,r7,r15,r3,d7b,negz,r16,d7ch0b0,cg160,d19ch0b1,r22,r43,r17,d3a,r23,r14,d2ch0b1,r46]
                          ·
                            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r5,r35,r26,d12b,r27,r3,d4ch1b0,r1,d19ch1b1,d13ch0b0,r50,r34,d17ch1b1,r43,r23,r15,r4,r16,r31,d19ch1b0z,r13,d8ch1b0,negz]
                  ·
                    rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                    ·
                      rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                      ·
                        rcases d4c with d4ch0b0 | d4ch1b0
                        ·
                          rcases r39 with r39h0b0 | r39h1b0
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [r39h0b0,d13ch1b0z,r1,d12ch0b0]
                          ·
                            rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                            ·
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              linarith only [r12,d2ch0b0,d0a,r17,r39h1b0,r9,d13ch1b1,r15,d12ch0b0,d17ch0b0z]
                            ·
                              have cg165raw : 0 ≤ 2 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r17,d1ch0b0]
                              have cg165 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg165raw; omega
                              have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                              linarith only [d17ch1b1,d13ch1b1,r15,d13ch1b0z,r16,cg165,r39h1b0,d12ch0b0,d2ch0b0,r44,d18ch0b1,d0a,r3,r43]
                        ·
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                          linarith only [negz,r34,r14,r16,d13ch1b0z,d0a,r15,r5,r12,r23,d12b,r46,r50,d1ch0b0,d18ch0b0z,d2ch0b0,d12ch0b0,d19ch0b1,d4ch1b0]
                      ·
                        have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        linarith only [d19ch0b1,d1ch0b1,d18ch1b0z,r19,r8,r44,d18ch1b1,negz,r34,r16,r33,r27,r50,r2]
                    ·
                      rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                      ·
                        rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                        ·
                          rcases d20c with d20ch0b0 | d20ch1b0
                          ·
                            have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [d18ch0b1,r19,d18ch0b0z,r27,r2,r3,d5ch0b0,r16,r34,r31,r51,d22bz,d19ch1b0z,d21a,r36,d8ch1b0,r33,r44,r26,r24,negz,d1ch0b1,r46,d23ch0b1,r35,d20ch0b0,r28]
                          ·
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            linarith only [r35,r7,r12,r16,r36,d12b,negz,r17,r5,r51,d12ch0b0,r34,d18ch0b1,d13ch1b0z,r15,r18,r22,d20ch1b0,d2ch0b0,d19ch1b0z,d1ch0b0,d23ch0b1,d22bz,r3,r44,d21a,r28]
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          linarith only [r28,r16,r31,r50,d1ch0b0,d19ch1b1,r44,r26,r34,d13ch1b0z,d0bz,d23ch1b0z,d8ch1b0,r17,d18ch0b1,negz,r27,r18,r35,r12,d2ch0b0,r15,d12b,r3,d12ch0b0]
                      ·
                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                        have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                        linarith only [r16,r34,d12ch0b0,negz,r28,d13ch1b0z,r13,r27,d18ch1b0z,r35,r2,r19,r8,d1ch0b1,r18,d1ch0b0,d19ch1b1,d2ch0b0,r50,r33]
                ·
                  rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                  ·
                    rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                    ·
                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                      ·
                        rcases d20c with d20ch0b0 | d20ch1b0
                        ·
                          have cg173raw : 0 ≤ 80 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) + (40) := by linarith only [r14,r16,r19,r33,d1ch0b1]
                          have cg173 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) := by clear * - cg173raw; omega
                          have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                          linarith only [r46,r8,r28,r35,d12a,r34,r36,d23ch0b0z,r26,r51,d19ch0b0,d7b,r9,d20ch0b0,r16,d23ch0b1,d7ch0b0,d6a,negz,d21a,d22bz,cg173,r12,r27,r15,r6,d6ch1b0,d12ch1b0]
                        ·
                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have cg175raw : 0 ≤ 757 * ((-1:ℤ) + ((-1:ℤ) * R) + V + a + ((-2:ℤ) * e2) + fw + g + g1 + h + ((-1:ℤ) * kr) + ((-1:ℤ) * sr) + (2 * x) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (724) := by linarith only [r3,r5,r6,r9,r12,r15,r16,d6a,r26,r27,r28,r31,r34,r35,r36,d12a,r46,d21a,d22bz,r51,negz,d8ch1b0,d20ch1b0,d19ch0b0,d6ch1b0,d23ch0b1,d12ch1b0]
                          have cg175 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + V + a + ((-2:ℤ) * e2) + fw + g + g1 + h + ((-1:ℤ) * kr) + ((-1:ℤ) * sr) + (2 * x) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg175raw; omega
                          linarith only [r26,d22bz,r3,d23ch0b1,r31,r15,r51,r19,r28,r33,cg175,negz,d1ch0b1,r16,d21a,r36,r27,d20ch1b0,r5,r12,r1,d8ch1b0,r14,r35,r34,r46]
                      ·
                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        linarith only [d23ch1b0z,r15,r27,r4,r46,r19,d1ch0b1,r50,d12ch1b0,r34,d12a,r12,r16,d19ch0b1,r33,r8,negz,r9]
                    ·
                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                      ·
                        rcases d20c with d20ch0b0 | d20ch1b0
                        ·
                          have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          linarith only [r4,r28,r18,r6,d19ch1b0z,negz,r36,d12ch1b0,r9,r13,d19ch1b1,r35,d22bz,d13ch0b0,r51,d23ch0b1,d20ch0b0,d21a,r50,d0bz]
                        ·
                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                          linarith only [r7,d22bz,r15,r27,r51,d23ch0b1,r5,r31,r36,d20ch1b0,r1,negz,r16,d12ch1b0,r12,r28,d19ch1b0z,r22,r34,r13,d8ch1b0,r3,r35,d21a,d13ch0b0,r26]
                      ·
                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                        linarith only [negz,d23ch1b0z,r8,r50,r13,r34,r35,d8ch1b0,r12,r15,d19ch1b0z,r26,d19ch1b1,r16,d12ch1b0,r27,d13ch0b0,r3,r1,r31]
                  ·
                    rcases d11c with d11ch0b0 | d11ch1b0
                    ·
                      have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                      linarith only [d12ch1b0,d11ch0b0,r38,d13ch1b0z]
                    ·
                      rcases d10c with d10ch0b0 | d10ch1b0
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          rcases d4c with d4ch0b0 | d4ch1b0
                          ·
                            rcases r39 with r39h0b0 | r39h1b0
                            ·
                              have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                              linarith only [d12ch1b0,r38,r46,r39h0b0,d11ch1b0,d10ch0b0,d13ch1b0z]
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  linarith only [d1ch0b0,d20ch0b0,r35,d19ch0b1,r46,r36,r17,d0bz,r18,negz,d22bz,d13ch1b0z,d12ch1b0,d6a,r6,r14,r50,r51,d11ch1b0,d23ch0b1,d6ch1b0,r16,r28,r34,d10ch0b0,d21a,r38]
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  linarith only [r38,d0a,d10ch0b0,negz,r29,r34,d23ch1b0z,d19ch0b1,d8a,r6,r27,d13ch1b0z,r16,d1ch0b0,d12ch1b0,d11ch1b0,d6a,r15,d2ch0b0,d6ch1b0,d8ch1b0,r12,r50,r17,r26,r3]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [r35,r5,r34,d13ch1b0z,d20ch1b0,d11ch1b0,d23ch0b1,d2ch0b0,r12,r6,r51,r38,r36,r16,d1ch0b0,r18,negz,d22bz,r15,d21a,d10ch0b0,r17,r14,d12ch1b0,r28,d6ch1b0,d0bz,d6a,r46]
                                ·
                                  have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  linarith only [d13ch1b0z,r17,r34,r29,d19ch0b1,negz,d23ch1b0z,r26,r15,d6a,r38,d10ch0b0,r27,d12ch1b0,d8ch1b0,r6,r12,d0a,d2ch0b0,r50,d8a,r16,d6ch1b0,d1ch0b0,d11ch1b0,r3]
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r50,d6ch1b0,d12ch1b0,d6a,d4ch1b0,r46,d13ch1b0z,negz,d11ch1b0,d19ch0b1,r6,r5,r15,d4a,d0a,r17,r14,r38,r12,r16,d10ch0b0,d2ch0b0,d1ch0b0,r34]
                        ·
                          rcases d4c with d4ch0b0 | d4ch1b0
                          ·
                            rcases r39 with r39h0b0 | r39h1b0
                            ·
                              have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                              linarith only [d13ch1b0z,r39h0b0,r38,d12ch1b0,r46,d11ch1b0,d10ch0b0]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  linarith only [d21a,d20ch0b0,r36,d22bz,d10ch0b0,r27,d4ch0b0,r23,r31,d1ch0b0,r16,r28,r46,d19ch1b1,r26,negz,r50,d8ch1b0,d11ch1b0,d23ch0b1,r35,r34,r38,r51,r17,r13,d19ch1b0z,r6]
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r51,r26,r38,r28,r46,d19ch1b0z,r36,r5,r13,d21a,d11ch1b0,r16,d22bz,d20ch1b0,r35,r31,r27,d6ch1b0,r6,r12,d10ch0b0,negz,d2ch0b0,d8ch1b0,d6a,d23ch0b1,r17,d0a,r34,r15,d1ch0b0]
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                linarith only [r50,r17,r35,d19ch1b0z,d6a,d19ch1b1,r16,r38,d6ch1b0,r34,r6,d10ch0b0,negz,d8ch1b0,r31,r26,d23ch1b0z,d11ch1b0,d1ch0b0,r27,r13]
                          ·
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [d1ch0b0,d2ch0b0,r27,d6a,negz,r50,r26,d11ch1b0,r7,r15,d0a,r6,r22,r35,r38,d8ch1b0,d4ch1b0,r16,d12ch1b0,d10ch0b0,d19ch1b1,r17,d4a,d6ch1b0,d13ch1b0z,r5,r34,r12,r31,r46]
                      ·
                        rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                        ·
                          rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                          ·
                            have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                            linarith only [r12,d17ch0b0z,d2ch0b0,r17,r15,r9,d10ch1b0,d0a,d10a]
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            have cg181raw : 0 ≤ 4 * (((-1:ℤ) * R) + ((-1:ℤ) * a) + ((-1:ℤ) * g) + g1 + h + ((-2:ℤ) * m) + ((-1:ℤ) * o) + th + ((-1:ℤ) * u0) + u11 + ((-1:ℤ) * zz)) + (3) := by linarith only [r11,r14,r15,r17,d0a,d11b,r38,d1ch0b0,d10ch1b0,d12ch1b0,d13ch1b0z]
                            have cg181 : 0 ≤ (((-1:ℤ) * R) + ((-1:ℤ) * a) + ((-1:ℤ) * g) + g1 + h + ((-2:ℤ) * m) + ((-1:ℤ) * o) + th + ((-1:ℤ) * u0) + u11 + ((-1:ℤ) * zz)) := by clear * - cg181raw; omega
                            linarith only [d17ch1b1,d10ch1b0,d18ch0b1,d2ch0b0,d10a,r43,r15,cg181,d11ch1b0,r38,r44,r3]
                        ·
                          have cg186raw : 0 ≤ 32 * (((-2:ℤ) * R) + (2 * g1) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * yy)) + (16) := by linarith only [r12,r13,r15,d12a,d12ch1b0]
                          have cg186 : 0 ≤ (((-2:ℤ) * R) + (2 * g1) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * yy)) := by clear * - cg186raw; omega
                          have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          linarith only [r50,r30,d8a,r34,r15,d2ch0b0,d10ch1b0,r29,d18ch1b0z,r48,r16,r17,negz,cg186,r44,r8,d18ch1b1,r33,r3,d7ch0b0,d11ch1b0,d8ch1b0,r38,r26,d13ch1b0z,d12ch1b0,r27,r28,d0a]
              ·
                rcases d12c with d12ch0b0 | d12ch1b0
                ·
                  rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                  ·
                    rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                    ·
                      rcases d14c with d14ch0b0 | d14ch1b0
                      ·
                        rcases d4c with d4ch0b0 | d4ch1b0
                        ·
                          rcases r39 with r39h0b0 | r39h1b0
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [d17ch0b0z,r51,d0a,d20ch0b0,r6,r39h0b0,r34,d7ch1b0,r35,r12,d7a,r26,d12ch0b0,d21a,d6a,r15,d12b,r14,d6ch1b0,r17,d23ch0b1,negz,d2ch0b0,r27,r36,d19ch0b1,r28,r50,r46,d22bz,r16]
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [d0a,d19ch0b1,r15,negz,d12ch0b0,d12b,r50,d23ch1b0z,r13,r39h0b0,r4,d2ch0b0,d17ch0b0z,r17,r12]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [r14,r46,d20ch1b0,r5,d2ch0b0,d7ch1b0,d23ch0b1,r34,d0a,d6ch1b0,d7a,d6a,r16,d17ch0b0z,r28,r17,r15,r27,r39h0b0,d12b,r12,r26,d12ch0b0,r36,negz,r35,d22bz,d21a,r6,r51]
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [r13,r4,r17,negz,d23ch1b0z,r12,d2ch0b0,d19ch0b1,r15,d12ch0b0,d12b,d17ch0b0z,r50,r39h0b0,d0a]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [d6ch1b0,r27,r13,d0a,d2ch0b0,r16,r37h0b0,r15,d19ch1b1,r35,r6,r34,r26,negz,r46,d9ch0b0,d6a,r12,r39h0b0,d17ch0b0z,d7ch1b0,r17,r29,d7a,d9b,r50]
                              ·
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [d5ch0b0,d7a,r34,r13,r35,d12ch0b0,r17,r26,d12b,r15,d17ch0b0z,r39h0b0,d7ch1b0,d2ch0b0,d0a,r27,r16,d19ch1b0z,r24,r12,r37h1b0]
                          ·
                            rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r28,d12b,r26,d17ch0b0z,d19ch0b1,r35,d22bz,r46,r34,r6,r12,d13ch0b1,d7ch1b0,d23ch0b1,d21a,r27,d6ch1b0,d2ch0b0,d6a,r17,r15,r14,d7a,d20ch0b0,d12ch0b0,d0a,r16,r51,r36,r50,r39h1b0,negz]
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    linarith only [r39h1b0,d22bz,negz,d12b,d0a,d6ch1b0,d7ch1b0,d17ch0b0z,r46,r14,d13ch0b1,r36,d21a,r15,r5,d20ch1b0,r16,r6,r27,d6a,r51,r12,d12ch0b0,r26,d23ch0b1,r34,r17,r35,r28,d2ch0b0,d7a]
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r29,r16,d9ch0b0,r17,d6ch1b0,d0a,d17ch0b0z,d6a,r15,r26,r12,r50,d2ch0b0,d7a,d18ch0b1,r28,d19ch0b1,d9b,d23ch1b0z,negz,d7ch1b0,r34,r39h1b0,d13ch0b1,r6,r27,r18,r44]
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    linarith only [r46,d13ch0b1,d22bz,d2ch0b0,r27,d19ch1b0z,r44,r36,d0a,r15,r12,r17,negz,r16,r28,r50,d19ch1b1,d7a,d12ch0b0,d18ch0b1,r6,d7ch1b0,d12b,r26,r35,r51,d23ch0b1,d17ch0b0z,d21a,r34,d20ch0b0,r39h1b0]
                                  ·
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    linarith only [r16,r46,r34,d23ch1b0z,r50,r17,r39h1b0,d12ch0b0,d7ch1b0,r12,d19ch1b0z,d13ch0b1,d18ch0b1,d2ch0b0,negz,d19ch1b1,r44,d17ch0b0z,r27,r26,d7a,d0a,r35,r15,d12b]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    linarith only [d7a,r36,r5,r17,r39h1b0,d12ch0b0,d2ch0b0,negz,r35,d21a,d0a,d17ch0b0z,r28,r12,d22bz,d23ch0b1,d13ch0b1,r27,r51,r44,r26,r46,d19ch1b0z,d12b,r16,d7ch1b0,d18ch0b1,r34,d20ch1b0,r15]
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    linarith only [r34,r26,r17,r44,d0a,d12b,r16,r35,r46,d7a,negz,d2ch0b0,d13ch0b1,r39h1b0,r50,d18ch0b1,d19ch1b1,r27,d7ch1b0,d17ch0b0z,d12ch0b0,r12,r15,d23ch1b0z,d19ch1b0z]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [d6ch1b0,d0a,r29,d2ch0b0,d9ch0b0,r39h1b0,r12,d17ch0b0z,r50,d6a,d7ch1b0,d18ch1b1,r15,r46,d7a,r17,r6,d9b,r27,r34,d13ch0b1,d19ch0b1,r26,r16,r44,d18ch1b0z,negz]
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                linarith only [r17,r12,r34,r6,d6a,r29,d2ch0b0,d7ch1b0,d0a,negz,d7a,d17ch0b0z,d9ch0b0,r39h1b0,d19ch1b1,r26,d9b,r46,r13,d13ch0b1,d6ch1b0,r35,r27,r15,r16,r50,d18ch1b0z]
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                            linarith only [d0a,r14,r50,d9b,d4a,d7ch1b0,d6ch1b0,d12a,r16,r17,d9ch0b0,r12,d2ch0b0,d7a,d6a,negz,r46,r27,r26,d4ch1b0,r5,d13ch0b0,d17ch0b0z,r29,r15,d19ch0b1,r34,r6]
                          ·
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                            linarith only [r50,d4a,r13,r17,d7ch1b0,d19ch1b1,d9ch0b0,d4ch1b0,r46,r35,d13ch0b0,negz,d9b,r26,r5,d6a,d7a,r16,r27,d17ch0b0z,r15,d12a,d2ch0b0,r29,r34,d6ch1b0,r12,d0a]
                      ·
                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                        linarith only [r46,r12,d12a,d1ch0b0,r15,d14ch1b0,d0a,d14a,d17ch0b0z,d13ch0b0,r17]
                    ·
                      rcases d4c with d4ch0b0 | d4ch1b0
                      ·
                        rcases d11c with d11ch0b0 | d11ch1b0
                        ·
                          rcases d14c with d14ch0b0 | d14ch1b0
                          ·
                            rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have cg192raw : 0 ≤ 2 * ((-1:ℤ) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + u11) + (1) := by linarith only [r11,r15,d10b,d11b,r46,d11ch0b0]
                                    have cg192 : 0 ≤ ((-1:ℤ) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + u11) := by clear * - cg192raw; omega
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r16,r46,r34,d18ch0b0z,r43,d12ch0b0,d18ch0b1,r28,d11ch0b0,d22bz,d7ch1b0,r18,r35,d2ch0b0,r51,d7a,r24,r44,r27,d20ch0b0,d12b,cg192,d23ch0b1,r22,r26,r7,r36,r17,d5ch0b0,negz,r15,d17ch1b1,r3,d21a]
                                  ·
                                    have cg193raw : 0 ≤ 2 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r17,d1ch0b0]
                                    have cg193 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg193raw; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                    have cg197raw : 0 ≤ 118 * (P + ((-2:ℤ) * R) + ((-1:ℤ) * block) + ((-3:ℤ) * e2) + fw + ((-1:ℤ) * g) + (3 * g1) + o + ((-1:ℤ) * sr) + th + (4 * u19) + ((-2:ℤ) * wp) + ((-11:ℤ) * x) + ((-3:ℤ) * zz)) + (30) := by linarith only [r5,r7,r9,r14,r16,r17,r22,r26,r27,r28,d7a,r34,r35,r36,d21a,d22bz,r51,negz,d23ch0b1,d7ch1b0,d20ch1b0,d17ch1b0z,cg193]
                                    have cg197 : 0 ≤ (P + ((-2:ℤ) * R) + ((-1:ℤ) * block) + ((-3:ℤ) * e2) + fw + ((-1:ℤ) * g) + (3 * g1) + o + ((-1:ℤ) * sr) + th + (4 * u19) + ((-2:ℤ) * wp) + ((-11:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg197raw; omega
                                    have cg198raw : 0 ≤ 6 * (P + a + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + h + k + ((-1:ℤ) * kr) + m + ((-1:ℤ) * o) + ((-1:ℤ) * sr) + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) + (3) := by linarith only [r7,r9,r11,r14,r15,r16,r17,r18,r22,r26,r27,r28,d7a,d12b,d2ch0b0,d7ch1b0,d12ch0b0,d17ch1b0z]
                                    have cg198 : 0 ≤ (P + a + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + h + k + ((-1:ℤ) * kr) + m + ((-1:ℤ) * o) + ((-1:ℤ) * sr) + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg198raw; omega
                                    linarith only [cg197,d17ch1b1,r43,d21a,r44,d2ch0b0,d12ch0b0,cg198,r7,d18ch0b1,r34,r51,r15,d23ch0b1,r28,d12b,r9,r16,r18,r17,d17ch1b0z,r5,d20ch1b0,cg193,r36,r22,d22bz,r35,r26]
                                ·
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r18,d19ch0b1,r26,d17ch1b0z,r27,r8,r16,r50,d23ch1b0z,r34,r9,r28,d18ch0b0z,d0bz,r32,negz,d9ch0b0,r14]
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
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [d0a,r50,d21a,r36,r17,r51,d17ch1b1,d18ch0b1,d10b,r26,r43,r24,d11b,d19ch1b1,d23ch0b1,r15,d7ch1b0,r27,d11ch0b0,r37h1b0,r35,d5ch0b0,d19ch1b0z,r3,d22bz,r34,d20ch0b0,r28,d7a,r38,r44,negz,r16,d2ch0b0]
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      linarith only [r35,r51,r38,d7a,d10b,r17,r26,r28,r16,d17ch1b1,d11ch0b0,r27,d21a,d2ch0b0,negz,d22bz,r24,d20ch1b0,d5ch0b0,d18ch0b1,d11b,r15,r43,r37h1b0,d19ch1b0z,r36,r44,r34,d23ch0b1,d7ch1b0,d0a,r5,r3]
                                  ·
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d18ch0b1,d7ch1b0,r24,d10b,d7a,d17ch1b1,d11ch0b0,d19ch1b0z,d11b,d23ch1b0z,r44,r26,negz,d2ch0b0,d19ch1b1,r43,r50,d0a,r38,r15,r27,r37h1b0,r17,r34,d5ch0b0,r16,r35,r3]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                linarith only [r1,r50,negz,d2ch0b1,r16,r43,r34,d18ch1b0z,r22,r8,d19ch0b1,r21,r3,r44,d17ch1b1,r46,d18ch1b1,d3a,r15]
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                linarith only [r3,d11ch0b0,r33,r50,r35,d7a,negz,d19ch1b0z,r38,r13,r27,r34,d1ch0b1,d7ch1b0,r1,d19ch1b1,d18ch1b0z,r43,r15,r16,r26,d17ch1b1,r19]
                          ·
                            have cg201raw : 0 ≤ 6 * (a + h + m + ((-2:ℤ) * o) + ((-1:ℤ) * u0) + ((-1:ℤ) * u17)) + (3) := by linarith only [r1,r3,r15,r17,d0a,d14a,r43,r46,d14ch1b0,d17ch1b1]
                            have cg201 : 0 ≤ (a + h + m + ((-2:ℤ) * o) + ((-1:ℤ) * u0) + ((-1:ℤ) * u17)) := by clear * - cg201raw; omega
                            have cg204raw : 0 ≤ 6 * ((-1:ℤ) + ((-1:ℤ) * g) + h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + th + u10 + ((-1:ℤ) * u17)) + (3) := by linarith only [r3,r15,r17,d10a,d10b,r43,r46,d1ch0b0,d17ch1b1]
                            have cg204 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * g) + h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + th + u10 + ((-1:ℤ) * u17)) := by clear * - cg204raw; omega
                            linarith only [d14a,d14ch1b0,d11b,d10a,cg201,d10b,d17ch1b1,r17,r15,cg204,r3,d11ch0b0,r43]
                        ·
                          rcases d14c with d14ch0b0 | d14ch1b0
                          ·
                            rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                            ·
                              rcases d10c with d10ch0b0 | d10ch1b0
                              ·
                                rcases r37 with r37h0b0 | r37h1b0
                                ·
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  linarith only [r37h0b0,d18ch0b0z]
                                ·
                                  rcases r39 with r39h0b0 | r39h1b0
                                  ·
                                    linarith only [r39h0b0,d10ch0b0,d11ch1b0,r46,d11a]
                                  ·
                                    rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                    ·
                                      rcases d20c with d20ch0b0 | d20ch1b0
                                      ·
                                        rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                        ·
                                          have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                          have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                          linarith only [r36,r46,d17ch1b0z,r19,d7ch1b0,d21a,d18ch0b0z,r26,r7,d22bz,negz,r16,r34,d5ch0b0,d13ch0b0,d23ch0b1,r35,d7a,r24,d1ch0b1,r28,r44,d12b,r51,r37h1b0,d20ch0b0,d18ch0b1,r22,r33]
                                        ·
                                          have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                          have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                          linarith only [d19ch0b1,r34,d18ch0b1,r15,d17ch1b1,d12b,r16,r39h1b0,r44,d2ch0b0,d13ch0b1,r43,d0a,d23ch1b0z,negz,r50,d12ch0b0,r8,r17,d18ch0b0z,r3]
                                      ·
                                        rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                        ·
                                          have cg207raw : 0 ≤ 2 * ((-4:ℤ) + a + m + ((-1:ℤ) * o) + u12) + (1) := by linarith only [r11,r15,r46,d12ch0b0,d13ch0b0]
                                          have cg207 : 0 ≤ ((-4:ℤ) + a + m + ((-1:ℤ) * o) + u12) := by clear * - cg207raw; omega
                                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                          linarith only [cg207,r5,r28,d7a,r35,d12b,d10ch0b0,r22,r44,r36,d21a,r43,r7,d13ch0b0,d7ch1b0,d23ch0b1,r16,d12ch0b0,d22bz,d18ch0b1,r15,d17ch1b1,d20ch1b0,r34,d10b,r27,negz,r26,r51,r3]
                                        ·
                                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                          have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                          have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                          linarith only [d12ch0b0,negz,d18ch0b0z,r39h1b0,r50,d12b,r44,r17,d19ch0b1,d13ch0b1,r34,d0a,d17ch1b1,d2ch0b0,r43,r16,d18ch0b1,r8,r15,d23ch1b0z,r3]
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        rcases d20c with d20ch0b0 | d20ch1b0
                                        ·
                                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                          have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                          have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                          linarith only [d17ch1b1,r26,r27,d10ch0b0,d22bz,r43,r36,d5ch0b0,r44,d18ch0b1,r24,d20ch0b0,d7a,r16,r35,r51,r34,d12b,d21a,d19ch1b0z,d18ch0b0z,negz,d13ch0b0,d12ch0b0,d10b,r15,r37h1b0,d7ch1b0,r28,r3,d23ch0b1]
                                        ·
                                          have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                          linarith only [r28,r51,d12b,r35,d21a,d19ch1b0z,d10ch0b0,d18ch0b1,d23ch0b1,d17ch1b1,d20ch1b0,r15,r43,r16,r36,r34,r37h1b0,r5,d7a,d5ch0b0,r44,d10b,negz,r27,d12ch0b0,r26,d7ch1b0,d13ch0b0,r24,d22bz,r3]
                                      ·
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [r27,r16,d13ch0b0,r44,d18ch0b1,d17ch1b1,d12ch0b0,r26,d11ch1b0,d5ch0b0,r24,d7ch1b0,d7a,d10ch0b0,r43,r34,d19ch1b1,d12b,d23ch1b0z,d19ch1b0z,negz,r35,r37h1b0,r38,r15,r50,r3]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have cg212raw : 0 ≤ 2 * ((2 * R) + ((-2:ℤ) * g1) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + u11) + (1) := by linarith only [r11,r14,r15,d11b,r38,d10ch1b0]
                                      have cg212 : 0 ≤ ((2 * R) + ((-2:ℤ) * g1) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + u11) := by clear * - cg212raw; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [r43,r26,d22bz,d18ch0b1,r35,r36,d7ch1b0,r34,d12ch0b0,d17ch1b1,d13ch0b0,r44,r16,r17,r22,r7,r18,d7a,r46,d20ch0b0,r28,r24,d2ch0b0,r15,r27,d18ch0b0z,d5ch0b0,negz,d21a,d10ch1b0,d23ch0b1,cg212,r3,d11ch1b0,r51]
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [r17,d11a,d17ch1b1,r15,d10a,r44,negz,r50,d11ch1b0,d18ch0b0z,r43,d10ch1b0,d23ch1b0z,d19ch0b1,d0a,d13ch0b0,d18ch0b1,d2ch0b0,d12b,r3]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have cg217raw : 0 ≤ 2 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r17,d1ch0b0]
                                      have cg217 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg217raw; omega
                                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [d10ch1b0,d18ch0b1,d20ch1b0,cg217,d17ch1b0z,r32,d23ch0b1,d21a,d2ch0b0,d11a,r18,negz,r51,r17,r26,r36,r5,d0a,d11ch1b0,r34,r8,r28,d9ch0b0,r16,r44,r35,d22bz,r27]
                                    ·
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [r17,d18ch0b0z,r50,d18ch0b1,d19ch0b1,d11a,d10ch1b0,d0a,d17ch1b1,d10a,r43,d13ch0b0,negz,d2ch0b0,r44,d23ch1b0z,d11ch1b0,r15,d12b,r3]
                                ·
                                  rcases r37 with r37h0b0 | r37h1b0
                                  ·
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    linarith only [r37h0b0,d18ch0b0z]
                                  ·
                                    have cg218raw : 0 ≤ 2 * (h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + u10) + (1) := by linarith only [r11,r15,d10a,d10ch1b0]
                                    have cg218 : 0 ≤ (h + ((-3:ℤ) * m) + ((-1:ℤ) * o) + u10) := by clear * - cg218raw; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    linarith only [d11ch1b0,r16,d5ch0b0,r24,d17ch1b1,d0a,d10ch1b0,d18ch0b1,d7ch1b0,r27,d2ch0b0,r43,r44,r38,r35,cg218,r17,r3,d7a,r15,r26,r37h1b0,d19ch1b0z,r34]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [d3a,r46,d18ch1b0z,r22,r8,d19ch0b1,d17ch1b1,d2ch0b1,r34,r21,d18ch1b1,r15,r50,r16,negz,r1,r3,r44,r43]
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                linarith only [d7a,r35,r13,r43,r27,r33,d19ch1b0z,r50,d1ch0b1,r26,d12b,negz,r19,r1,d18ch1b0z,d7ch1b0,r34,d17ch1b1,r16,r15,d19ch1b1,d13ch0b0,r3]
                          ·
                            rcases r39 with r39h0b0 | r39h1b0
                            ·
                              have cg219raw : 0 ≤ 2 * (m + ((-1:ℤ) * u0)) + (1) := by linarith only [r9,d0a]
                              have cg219 : 0 ≤ (m + ((-1:ℤ) * u0)) := by clear * - cg219raw; omega
                              linarith only [d14ch1b0,r39h0b0,r17,r46,d2ch0b0,r43,d14a,r15,d17ch1b1,r3,cg219]
                            ·
                              have cg220raw : 0 ≤ 2 * (m + ((-1:ℤ) * u0)) + (1) := by linarith only [r9,d0a]
                              have cg220 : 0 ≤ (m + ((-1:ℤ) * u0)) := by clear * - cg220raw; omega
                              have cg221raw : 0 ≤ 2 * ((-4:ℤ) + a + m + ((-1:ℤ) * o) + u12 + ((-1:ℤ) * u17)) + (1) := by linarith only [r15,r43,r46,d17ch1b1,d12ch0b0,d13ch0b0]
                              have cg221 : 0 ≤ ((-4:ℤ) + a + m + ((-1:ℤ) * o) + u12 + ((-1:ℤ) * u17)) := by clear * - cg221raw; omega
                              linarith only [cg221,d17ch1b1,r39h1b0,cg220,d13ch0b0,d12ch0b0,d13ch0b1,d14ch1b0,r15,d14a,r17,r43,r3]
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          have cg222raw : 0 ≤ 8 * (P + a + ((-2:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * u17) + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) + (1) := by linarith only [r1,r7,r14,r15,r16,r22,r43,r46,d17ch1b1]
                          have cg222 : 0 ≤ (P + a + ((-2:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * u17) + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg222raw; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          linarith only [r34,d9ch0b0,r17,r43,negz,r14,r32,d4ch1b0,cg222,d2ch0b1,d2ch0b0,d19ch0b1,d3a,r27,r28,r18,r22,d17ch1b1,r5,r46,r3,r21,r23,r15,r16,r50,r26]
                        ·
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                          linarith only [r3,r35,r50,r15,d7a,d12b,r27,negz,r23,r4,d13ch0b0,d7ch1b0,r5,r43,r1,d17ch1b1,d4ch1b0,r34,d19ch1b0z,r16,d19ch1b1,r13,r26]
                  ·
                    rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                    ·
                      rcases d4c with d4ch0b0 | d4ch1b0
                      ·
                        rcases r37 with r37h0b0 | r37h1b0
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          linarith only [d19ch0b1,r15,r37h0b0,d2ch0b0,r14,d0a,r16,d13ch1b0z,r22,d2ch0b1,negz,d3a,r21,r12,r50,r34,d12ch0b0,d1ch0b0,r46,r7,r17]
                        ·
                          rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                          ·
                            rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                            ·
                              rcases r39 with r39h0b0 | r39h1b0
                              ·
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [r17,r15,r12,d13ch1b0z,r46,d17ch0b0z,d0a,r39h0b0,d12ch0b0,d2ch0b0]
                              ·
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [d2ch0b0,d12ch0b0,r15,d0a,r17,r39h1b0,d17ch0b0z,d13ch1b1,r12,r9]
                            ·
                              rcases r39 with r39h0b0 | r39h1b0
                              ·
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                linarith only [r1,d13ch1b0z,d12ch0b0,r39h0b0]
                              ·
                                have cg227raw : 0 ≤ 2 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r17,d1ch0b0]
                                have cg227 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg227raw; omega
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                linarith only [d18ch0b1,d13ch1b0z,r16,cg227,d2ch0b0,r44,d13ch1b1,r39h1b0,d12ch0b0,d0a,r43,d17ch1b1,r15,r3]
                          ·
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r2,r33,r44,r34,d18ch1b1,r19,d19ch0b1,d1ch0b1,d18ch1b0z,r27,r50,negz,r8,r16]
                      ·
                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                        linarith only [r7,d0a,d3a,d4ch1b0,r17,r21,r14,r34,r15,negz,r5,d1ch0b0,d2ch0b0,r46,d2ch0b1,r23,r12,r16,r22,d13ch1b0z,d19ch0b1,d12ch0b0,r50]
                    ·
                      rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                      ·
                        rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                        ·
                          rcases d20c with d20ch0b0 | d20ch1b0
                          ·
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                            linarith only [r46,r36,d22bz,r26,r51,d19ch1b0z,r35,r24,r27,d20ch0b0,r44,d18ch0b1,r3,r16,d5ch0b0,r33,negz,r34,r28,d23ch0b1,d21a,d7a,d7ch1b0,d18ch0b0z,d1ch0b1,r19,r2]
                          ·
                            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r36,d19ch1b0z,d20ch1b0,d2ch0b0,d12ch0b0,r51,r17,r18,d18ch0b1,d23ch0b1,d21a,r22,r35,r44,r16,r7,r5,d12b,r34,d22bz,r12,r28,r15,r3,d13ch1b0z,d1ch0b0,negz]
                        ·
                          have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          linarith only [r35,d12b,r28,d23ch1b0z,d1ch0b0,r27,d19ch1b1,r26,negz,r17,r16,d0bz,r12,d7a,d7ch1b0,d13ch1b0z,d2ch0b0,r18,r44,d12ch0b0,d18ch0b1,r50,r34,r3,r15]
                      ·
                        have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                        linarith only [r18,r35,d2ch0b0,d18ch1b0z,r2,r16,d1ch0b0,d12ch0b0,negz,r13,r8,r34,r19,r50,d13ch1b0z,d19ch1b1,r27,r28,r33,d1ch0b1]
                ·
                  rcases d4c with d4ch0b0 | d4ch1b0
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
                            have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                            have cg231raw : 0 ≤ 44 * ((-1:ℤ) + ((-1:ℤ) * R) + V + block + ((-2:ℤ) * e2) + (2 * fw) + g1 + ((-2:ℤ) * kr) + (2 * o) + ((-1:ℤ) * u19) + ((-3:ℤ) * u22) + (2 * x) + ((-1:ℤ) * zz)) + (43) := by linarith only [r6,r14,r16,r19,r23,r26,r27,r28,r32,r33,r34,r35,r36,r46,r49,d21a,d22bz,r51,d4ch0b0,d23ch0b0z,d9ch0b0,d1ch0b1,d20ch0b0,d23ch0b1]
                            have cg231 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + V + block + ((-2:ℤ) * e2) + (2 * fw) + g1 + ((-2:ℤ) * kr) + (2 * o) + ((-1:ℤ) * u19) + ((-3:ℤ) * u22) + (2 * x) + ((-1:ℤ) * zz)) := by clear * - cg231raw; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r14,r12,r23,r46,d21a,d22bz,r26,r15,r27,d12ch1b0,r3,d7a,d23ch0b1,d7ch1b0,r34,r9,r35,d12a,r16,r36,negz,cg231,d4ch0b0,r19,r33,r6,d20ch0b0,r51,d1ch0b1,r28]
                          ·
                            by_cases sp233 : (V ≤ (-1:ℤ))
                            ·
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have cg237raw : 0 ≤ 377 * ((-2:ℤ) + ((-18:ℤ) * R) + ((-7:ℤ) * block) + ((-2:ℤ) * e2) + (2 * fw) + g + (25 * g1) + h + k + ((-1:ℤ) * m) + (2 * o) + (28 * u19) + ((-1:ℤ) * u7) + ((-79:ℤ) * x) + ((-14:ℤ) * zz)) + (305) := by linarith only [r1,r3,r5,r6,r9,r16,r23,r26,r27,r28,d7a,d7b,r33,r34,r35,r36,d12a,r46,r49,d21a,d22bz,r51,negz,d4ch0b0,d12ch1b0,d20ch1b0,d23ch0b1]
                              have cg237 : 0 ≤ ((-2:ℤ) + ((-18:ℤ) * R) + ((-7:ℤ) * block) + ((-2:ℤ) * e2) + (2 * fw) + g + (25 * g1) + h + k + ((-1:ℤ) * m) + (2 * o) + (28 * u19) + ((-1:ℤ) * u7) + ((-79:ℤ) * x) + ((-14:ℤ) * zz)) := by clear * - cg237raw; omega
                              have cg238raw : 0 ≤ 377 * ((-1:ℤ) + ((-21:ℤ) * R) + ((-8:ℤ) * block) + ((-2:ℤ) * e2) + fw + (29 * g1) + h + ((-1:ℤ) * m) + o + (32 * u19) + ((-1:ℤ) * u7) + ((-92:ℤ) * x) + ((-16:ℤ) * zz)) + (341) := by linarith only [r1,r3,r5,r6,r9,r16,r23,r26,r27,r28,d7a,d7b,r33,r34,r35,r36,d12a,r46,r49,d21a,d22bz,r51,negz,d4ch0b0,d12ch1b0,d20ch1b0,d23ch0b1]
                              have cg238 : 0 ≤ ((-1:ℤ) + ((-21:ℤ) * R) + ((-8:ℤ) * block) + ((-2:ℤ) * e2) + fw + (29 * g1) + h + ((-1:ℤ) * m) + o + (32 * u19) + ((-1:ℤ) * u7) + ((-92:ℤ) * x) + ((-16:ℤ) * zz)) := by clear * - cg238raw; omega
                              have cg240raw : 0 ≤ 708 * ((-1:ℤ) + ((-5:ℤ) * R) + ((-1:ℤ) * e2) + fw + (5 * g1) + (2 * h) + (2 * k) + ((-1:ℤ) * kr) + ((-1:ℤ) * loss) + ((-1:ℤ) * m) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-1:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) + (468) := by linarith only [r1,r6,r9,r12,r15,r16,r23,r26,r27,r28,d7a,d7b,r33,r34,r35,d12a,r46,r49,d4ch0b0,d12ch1b0,sp233,cg237]
                              have cg240 : 0 ≤ ((-1:ℤ) + ((-5:ℤ) * R) + ((-1:ℤ) * e2) + fw + (5 * g1) + (2 * h) + (2 * k) + ((-1:ℤ) * kr) + ((-1:ℤ) * loss) + ((-1:ℤ) * m) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-1:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) := by clear * - cg240raw; omega
                              linarith only [d22bz,r26,r35,r15,d9ch0b0,r33,r46,r49,d7ch1b0,r5,sp233,r27,cg240,d20ch1b0,r34,d4ch0b0,r9,r23,r16,r28,d21a,r12,r51,d23ch0b1,r3,r36,r6,r32,cg238]
                            ·
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have sp233z : V ≥ 0 := by clear * - sp233; omega
                              have cg243raw : 0 ≤ 757 * ((-1:ℤ) + ((-1:ℤ) * R) + V + a + ((-2:ℤ) * e2) + fw + g + g1 + h + ((-1:ℤ) * kr) + ((-1:ℤ) * u7) + (2 * x) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (724) := by linarith only [r3,r5,r6,r9,r12,r15,r16,r23,r26,r27,r28,d7a,d7b,r34,r35,r36,d12a,r46,d21a,d22bz,r51,negz,d4ch0b0,d12ch1b0,d20ch1b0,d23ch0b1,sp233z]
                              have cg243 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + V + a + ((-2:ℤ) * e2) + fw + g + g1 + h + ((-1:ℤ) * kr) + ((-1:ℤ) * u7) + (2 * x) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg243raw; omega
                              have cg248raw : 0 ≤ 81 * (((-1:ℤ) * R) + V + ((-1:ℤ) * e2) + (3 * fw) + g1 + k + (2 * o) + ((-1:ℤ) * u7) + ((-1:ℤ) * x) + ((-1:ℤ) * zz)) + (9) := by linarith only [r6,r14,r16,r23,r26,r27,r28,d7a,d7b,r33,r34,r35,r49,negz,d4ch0b0,sp233z]
                              have cg248 : 0 ≤ (((-1:ℤ) * R) + V + ((-1:ℤ) * e2) + (3 * fw) + g1 + k + (2 * o) + ((-1:ℤ) * u7) + ((-1:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg248raw; omega
                              have cg250raw : 0 ≤ 81 * (((-3:ℤ) * R) + V + ((-1:ℤ) * block) + ((-1:ℤ) * e2) + (3 * fw) + (4 * g1) + k + (2 * o) + (4 * u19) + ((-1:ℤ) * u7) + ((-12:ℤ) * x) + ((-3:ℤ) * zz)) + (27) := by linarith only [r6,r14,r16,r23,r26,r27,r28,d7a,d7b,r33,r34,r35,r49,negz,d4ch0b0,sp233z]
                              have cg250 : 0 ≤ (((-3:ℤ) * R) + V + ((-1:ℤ) * block) + ((-1:ℤ) * e2) + (3 * fw) + (4 * g1) + k + (2 * o) + (4 * u19) + ((-1:ℤ) * u7) + ((-12:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg250raw; omega
                              have cg253raw : 0 ≤ 88 * (3 + ((-1:ℤ) * R) + a + block + ((-2:ℤ) * e2) + fw + h + ((-2:ℤ) * kr) + o + ((-4:ℤ) * u19) + ((-1:ℤ) * u7) + (3 * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) + (66) := by linarith only [r1,r5,r6,r12,r14,r15,r16,r23,r26,r27,r28,d7a,d7b,r33,r34,r35,r36,r46,r49,d21a,d22bz,r51,d4ch0b0,d20ch1b0,d23ch0b1,sp233z]
                              have cg253 : 0 ≤ (3 + ((-1:ℤ) * R) + a + block + ((-2:ℤ) * e2) + fw + h + ((-2:ℤ) * kr) + o + ((-4:ℤ) * u19) + ((-1:ℤ) * u7) + (3 * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) := by clear * - cg253raw; omega
                              linarith only [d22bz,r26,cg250,r14,r35,r15,d9ch0b0,cg253,d7ch1b0,cg248,r5,r27,d20ch1b0,r34,d4ch0b0,r23,r16,r28,d21a,r51,d23ch0b1,r36,r6,cg243,r32]
                        ·
                          have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          linarith only [r9,r27,r4,d23ch1b0z,d12ch1b0,d19ch0b1,r50,r46,r12,r33,r19,r34,r16,negz,d12a,r15,d1ch0b1,r8]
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
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r27,r46,d18ch0b1,r50,r6,d7a,d22bz,d7ch1b0,d17ch0b0z,r12,r36,d19ch1b1,r35,d13ch0b0,r26,d19ch1b0z,d2ch0b0,r16,d23ch0b1,r51,d20ch0b0,d21a,d12ch1b0,r28,d0a,r17,r44,r34,negz,d12a,r15]
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  linarith only [r6,d12ch1b0,d6ch1b0,d20ch1b0,d17ch0b0z,r5,negz,r27,d7ch1b0,d22bz,r35,r15,r1,r36,d23ch0b1,d13ch0b0,r12,d18ch0b1,d21a,r28,r44,d7a,r26,r51,r34,r16,d6a,d19ch1b0z]
                              ·
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [d6a,d17ch0b0z,d23ch1b0z,negz,r16,r35,r26,r1,r12,r6,r50,d19ch1b0z,r34,d7a,d6ch1b0,d7ch1b0,d12ch1b0,r15,r27,d18ch0b1,d13ch0b0,r44,d19ch1b1]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r34,d13ch0b0,r1,d7ch1b0,d19ch1b0z,r28,r51,d12ch1b0,r27,d22bz,r35,d20ch0b0,r44,r36,d18ch0b0z,d5ch0b0,r6,r26,d7a,r15,d21a,r24,d17ch1b1,d23ch0b1,negz,d18ch0b1,r16,r43,r3]
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  linarith only [d0bz,d21a,r28,r46,r27,r51,r18,r16,r19,d2ch0b0,r43,negz,d22bz,r34,r15,r9,r17,r33,r36,r35,d19ch1b0z,r44,d1ch0b1,r5,d17ch1b1,d18ch0b1,d20ch1b0,d23ch0b1,r3]
                              ·
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [d13ch0b0,d23ch1b0z,negz,d18ch0b1,d12ch1b0,r16,d19ch1b0z,r44,r15,d17ch1b1,d7ch1b0,d19ch1b1,r34,r3,r27,d7a,r43,r26,r50,r1,r35,r22,r7]
                          ·
                            have cg257raw : 0 ≤ 2 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r17,d1ch0b0]
                            have cg257 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg257raw; omega
                            linarith only [r46,r44,r16,r15,d14ch1b0,r17,r12,r1,r3,cg257,d18ch0b1,d0a,d14a]
                        ·
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                          linarith only [r35,r18,r19,r34,negz,d19ch1b1,r9,d18ch1b0z,r28,r27,d0bz,d1ch0b1,r50,r13,r16,r33,d19ch1b0z]
                    ·
                      rcases d11c with d11ch0b0 | d11ch1b0
                      ·
                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                        linarith only [d11ch0b0,d13ch1b0z,d12ch1b0,r38]
                      ·
                        rcases r39 with r39h0b0 | r39h1b0
                        ·
                          rcases d10c with d10ch0b0 | d10ch1b0
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [d11ch1b0,r38,d13ch1b0z,r46,r39h0b0,d10ch0b0,d12ch1b0]
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [r38,r1,r39h0b0,d12ch1b0,d11ch1b0,d13ch1b0z,d10ch1b0]
                        ·
                          rcases r37 with r37h0b0 | r37h1b0
                          ·
                            rcases d10c with d10ch0b0 | d10ch1b0
                            ·
                              have cg261raw : 0 ≤ 4 * (R + ((-3:ℤ) * m) + u11) + (3) := by linarith only [d11b,r45,d10ch0b0]
                              have cg261 : 0 ≤ (R + ((-3:ℤ) * m) + u11) := by clear * - cg261raw; omega
                              linarith only [d9b,r26,r13,d6a,d12a,d6ch1b0,r27,r37h0b0,d7ch1b0,d10ch0b0,cg261,d7a,r6,d12ch1b0,r12,d9ch0b0,r3,d11ch1b0,r29,r15]
                            ·
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                              have cg264raw : 0 ≤ 620 * ((-1:ℤ) + ((-14:ℤ) * R) + ((-1:ℤ) * a) + ((-7:ℤ) * block) + ((-2:ℤ) * e2) + fw + (23 * g1) + h + k + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + o + po + ((-1:ℤ) * u0) + u11 + (29 * u19) + ((-1:ℤ) * u7) + ((-80:ℤ) * x) + ((-12:ℤ) * zz)) + (476) := by linarith only [r3,r8,r13,r16,r17,d0a,r26,r27,r28,r29,d7a,r30,r32,r33,r34,r38,d12a,r45,r48,r50,negz,d12ch1b0,d9ch0b0,d2ch0b0,d13ch1b0z]
                              have cg264 : 0 ≤ ((-1:ℤ) + ((-14:ℤ) * R) + ((-1:ℤ) * a) + ((-7:ℤ) * block) + ((-2:ℤ) * e2) + fw + (23 * g1) + h + k + ((-1:ℤ) * kr) + ((-1:ℤ) * m) + o + po + ((-1:ℤ) * u0) + u11 + (29 * u19) + ((-1:ℤ) * u7) + ((-80:ℤ) * x) + ((-12:ℤ) * zz)) := by clear * - cg264raw; omega
                              have cg266raw : 0 ≤ 4 * (R + ((-3:ℤ) * m) + u11) + (3) := by linarith only [d10a,r45,d11ch1b0]
                              have cg266 : 0 ≤ (R + ((-3:ℤ) * m) + u11) := by clear * - cg266raw; omega
                              linarith only [r28,cg264,r33,d9ch0b0,d12ch1b0,r13,r26,r38,r15,cg266,r29,r34,r27,r3,d11ch1b0,d2ch0b0,d7ch1b0,d13ch1b0z,r37h0b0,r50,d10ch1b0,r30,r17,r48,r16,d0a,r12,r32]
                          ·
                            rcases d10c with d10ch0b0 | d10ch1b0
                            ·
                              rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [r51,d6ch1b0,d17ch0b0z,d23ch0b1,d13ch1b1,r46,d12ch1b0,d20ch0b0,r12,d9ch0b0,d19ch0b1,d22bz,r27,d2ch0b0,r15,r39h1b0,r36,r35,d6a,r26,r50,r14,r32,d0a,r6,negz,d21a,r17,r34,d19ch0b0,r16,r28]
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [d11ch1b0,d19ch0b1,r29,d6ch1b0,d17ch0b0z,r46,r6,d9b,r50,r27,d9ch0b0,d0a,d10ch0b0,d7ch1b0,r15,r26,r17,d1ch0b0,r16,r12,d2ch0b0,r34,r38,d23ch1b0z,negz,d6a,d7a]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [d6a,d9ch0b0,r46,r15,r36,r35,d2ch0b0,r26,r12,r39h1b0,r17,d0a,r28,d13ch1b1,d17ch0b0z,d12ch1b0,d6ch1b0,r27,r14,r32,d20ch1b0,r6,negz,d22bz,r16,d19ch0b0,r51,r5,r34,d21a,d23ch0b1]
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [d6a,d7ch1b0,d19ch0b1,r27,r17,r29,r15,d9b,r50,d10ch0b0,r38,d9ch0b0,r46,r34,d17ch0b0z,r16,d1ch0b0,d6ch1b0,d11ch1b0,r26,d0a,d2ch0b0,negz,r12,d7a,d23ch1b0z,r6]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [r33,r34,d2ch0b0,r16,d0bz,r15,r12,d21a,r28,r27,r17,d17ch0b0z,d23ch0b1,r36,d6a,r51,r19,r18,r4,d1ch0b1,d22bz,r9,r46,r14,d6ch1b0,negz,r35,r6,d20ch0b0]
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [d21a,d6a,r33,d1ch0b1,r16,r51,d2ch0b0,r19,d17ch0b0z,r5,r12,r15,d20ch1b0,r34,r36,r18,d22bz,r46,r6,r14,r27,r35,r28,d6ch1b0,r17,negz,d23ch0b1]
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [r28,d17ch0b0z,r13,r35,negz,d5ch0b0,r27,r12,r50,r16,d23ch1b0z,r18,d7ch1b0,d7a,r24,r15,r46,r17,r26,r34,r33,r19,d2ch0b0,r37h1b0,d19ch1b1,d1ch0b1]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  rcases d14c with d14ch0b0 | d14ch1b0
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        linarith only [r51,d10ch0b0,d11ch1b0,r16,d23ch0b1,d1ch0b0,r28,d13ch1b0z,d17ch1b0z,r8,r14,r35,d12ch1b0,d20ch0b0,r50,d22bz,d19ch0b1,r17,r46,d21a,r18,negz,r6,r36,r38,r34,d0bz]
                                      ·
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        linarith only [d23ch1b0z,negz,r50,d9b,r16,d10ch0b0,d19ch0b1,d13ch1b0z,r17,d17ch1b0z,d1ch0b0,r38,r27,r29,r34,r8,d7a,r4,r26,d11ch1b0,d7ch1b0,d9ch0b0,d12ch1b0]
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        linarith only [r14,r46,d0bz,negz,d11ch1b0,d17ch1b0z,r5,d20ch1b0,r36,d21a,r28,d1ch0b0,d23ch0b1,r38,r8,d22bz,r18,d12ch1b0,r17,r16,r34,r35,d10ch0b0,r51,d13ch1b0z]
                                      ·
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        linarith only [r16,r26,d7ch1b0,r27,d9ch0b0,r4,r8,d23ch1b0z,r29,d10ch0b0,r50,d7a,d13ch1b0z,r38,r34,d19ch0b1,d9b,d1ch0b0,d11ch1b0,d12ch1b0,negz,d17ch1b0z,r17]
                                  ·
                                    have cg273raw : 0 ≤ 2 * ((2 * R) + ((-1:ℤ) * e2) + fw + ((-2:ℤ) * g1) + ((-2:ℤ) * m) + o + u11) + (1) := by linarith only [r16,r19,r33,d11b,r38,d10ch0b0,d1ch0b1]
                                    have cg273 : 0 ≤ ((2 * R) + ((-1:ℤ) * e2) + fw + ((-2:ℤ) * g1) + ((-2:ℤ) * m) + o + u11) := by clear * - cg273raw; omega
                                    have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                    linarith only [d9ch0b0,cg273,d10ch0b0,r34,d13ch1b1,r39h1b0,r26,r27,d13ch1b0z,d19ch0b0,r16,r46,r35,r32,d14a,r24,d0a,d11ch1b0,d5ch0b0,d14ch1b0,r37h1b0,d12ch1b0,r17]
                                ·
                                  rcases d14c with d14ch0b0 | d14ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      rcases d20c with d20ch0b0 | d20ch1b0
                                      ·
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        linarith only [r43,d1ch0b1,r15,r46,r3,r34,r26,negz,d19ch1b0z,r19,r16,r36,r27,r51,d7a,r4,d17ch1b1,r35,r33,r6,d7ch1b0,r1,d20ch0b0,d21a,d23ch0b1,r30,r29,d22bz,r28]
                                      ·
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                        linarith only [r13,r28,r22,d23ch0b1,d10ch0b0,negz,d17ch1b0z,d22bz,d7ch1b0,r38,d1ch0b0,r35,d7a,r17,r16,r27,r34,r36,r51,r26,r5,d19ch1b0z,r7,d20ch1b0,d11ch1b0,d21a]
                                    ·
                                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      linarith only [r26,d10ch0b0,d17ch1b0z,d19ch1b1,d11ch1b0,negz,d1ch0b0,r35,r13,d7a,r27,r16,r22,r17,d7ch1b0,r38,r34,d23ch1b0z,d19ch1b0z,r7,r50]
                                  ·
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    linarith only [r38,r26,r13,d10ch0b0,d1ch0b0,r16,d0a,d14ch1b0,d19ch1b0z,r24,r37h1b0,r35,r27,d7ch1b0,d5ch0b0,d7a,r34,d11ch1b0,d14a]
                            ·
                              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                              ·
                                rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [d10ch1b0,d2ch0b0,r17,r9,r12,d10a,r15,d0a,d17ch0b0z]
                                ·
                                  have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  have cg279raw : 0 ≤ 4 * (((-1:ℤ) * R) + ((-1:ℤ) * a) + ((-1:ℤ) * g) + g1 + h + ((-2:ℤ) * m) + ((-1:ℤ) * o) + th + ((-1:ℤ) * u0) + u11 + ((-1:ℤ) * zz)) + (3) := by linarith only [r11,r14,r15,r17,d0a,d11b,r38,d12ch1b0,d1ch0b0,d13ch1b0z,d10ch1b0]
                                  have cg279 : 0 ≤ (((-1:ℤ) * R) + ((-1:ℤ) * a) + ((-1:ℤ) * g) + g1 + h + ((-2:ℤ) * m) + ((-1:ℤ) * o) + th + ((-1:ℤ) * u0) + u11 + ((-1:ℤ) * zz)) := by clear * - cg279raw; omega
                                  linarith only [d18ch0b1,cg279,r44,r43,d2ch0b0,r38,d10a,d17ch1b1,r15,d10ch1b0,d11ch1b0,r3]
                              ·
                                have cg281raw : 0 ≤ 2 * (((-2:ℤ) * R) + ((-1:ℤ) * e2) + fw + (2 * g1) + k + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + o + ((-1:ℤ) * u19) + x + ((-1:ℤ) * zz)) + (1) := by linarith only [r16,r28,r33,r48,d12ch1b0,r39h1b0,d13ch1b1]
                                have cg281 : 0 ≤ (((-2:ℤ) * R) + ((-1:ℤ) * e2) + fw + (2 * g1) + k + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + o + ((-1:ℤ) * u19) + x + ((-1:ℤ) * zz)) := by clear * - cg281raw; omega
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                linarith only [r37h1b0,r34,r27,d10ch1b0,d9ch0b0,d18ch1b1,r26,r15,d11ch1b0,d12ch1b0,r33,r38,r48,r28,d0a,cg281,r24,r16,r17,r50,d13ch1b0z,r32,negz,r12,d18ch1b0z,d2ch0b0,d5ch0b0,r44,r3]
                  ·
                    rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                    ·
                      by_cases sp284 : (h ≤ 1)
                      ·
                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have cg286raw : 0 ≤ 4 * ((-1:ℤ) + P + ((-9:ℤ) * R) + ((-5:ℤ) * block) + ((-1:ℤ) * e2) + (14 * g1) + (20 * u19) + ((-1:ℤ) * wp) + ((-54:ℤ) * x) + ((-8:ℤ) * zz)) + (3) := by linarith only [r3,r5,d3a,r21,r22,r23,r34,negz,d2ch0b1,d4ch1b0]
                        have cg286 : 0 ≤ ((-1:ℤ) + P + ((-9:ℤ) * R) + ((-5:ℤ) * block) + ((-1:ℤ) * e2) + (14 * g1) + (20 * u19) + ((-1:ℤ) * wp) + ((-54:ℤ) * x) + ((-8:ℤ) * zz)) := by clear * - cg286raw; omega
                        have cg293raw : 0 ≤ 60 * (((-2:ℤ) * R) + (2 * g1) + ((-1:ℤ) * m) + ((-1:ℤ) * zz)) + (30) := by linarith only [r14,d12a,r46,d12ch1b0,sp284]
                        have cg293 : 0 ≤ (((-2:ℤ) * R) + (2 * g1) + ((-1:ℤ) * m) + ((-1:ℤ) * zz)) := by clear * - cg293raw; omega
                        have cg294raw : 0 ≤ 2 * ((-1:ℤ) * u3) + (1) := by linarith only [d3a,d2ch0b1]
                        have cg294 : 0 ≤ ((-1:ℤ) * u3) := by clear * - cg294raw; omega
                        have cg300raw : 0 ≤ 228 * (((-1:ℤ) * R) + g1 + ((-1:ℤ) * zz)) + (114) := by linarith only [r9,r14,cg293]
                        have cg300 : 0 ≤ (((-1:ℤ) * R) + g1 + ((-1:ℤ) * zz)) := by clear * - cg300raw; omega
                        have cg307raw : 0 ≤ 114 * ((-1:ℤ) + P + ((-2:ℤ) * R) + ((-1:ℤ) * e2) + (2 * g1) + (2 * u19) + ((-1:ℤ) * wp) + ((-7:ℤ) * x) + ((-2:ℤ) * zz)) + (102) := by linarith only [r3,r5,r14,r21,r22,r23,r34,r50,d19ch0b1,d4ch1b0,cg286,cg294,cg300]
                        have cg307 : 0 ≤ ((-1:ℤ) + P + ((-2:ℤ) * R) + ((-1:ℤ) * e2) + (2 * g1) + (2 * u19) + ((-1:ℤ) * wp) + ((-7:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg307raw; omega
                        linarith only [r16,r14,cg294,r5,d4ch1b0,r34,r22,d19ch0b1,cg307,r21,r3,r23,r2]
                      ·
                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have sp284z : ((-2:ℤ) + h) ≥ 0 := by clear * - sp284; omega
                        linarith only [r16,r14,d12a,negz,d3a,r5,d4ch1b0,r34,r22,d19ch0b1,r21,r15,r9,sp284z,r3,r23,r50,d2ch0b1,d12ch1b0,r46,r12]
                    ·
                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      linarith only [r13,r3,r27,r23,d7ch1b0,d19ch1b1,r35,r16,r46,d1ch0b1,r1,r5,r12,negz,r15,d4ch1b0,r34,r33,r50,d7a,r26,r19]
          ·
            rcases r39 with r39h0b0 | r39h1b0
            ·
              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
              linarith only [d1ch1b0z,r10,r39h0b0]
            ·
              rcases r20 with r20h0b0 | r20h1b0
              ·
                rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                ·
                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                  linarith only [r17,d13ch0b1,r15,r12,d12a,d1ch1b0z,r39h1b0,d13ch0b0,r3,r46]
                ·
                  rcases d4c with d4ch0b0 | d4ch1b0
                  ·
                    rcases d11c with d11ch0b0 | d11ch1b0
                    ·
                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      linarith only [d10a,d10b,r20h0b0,r15,r17,d1ch1b0z,r12,d0bz,r3,d11ch0b0,d11b]
                    ·
                      rcases d7c with d7ch0b0 | d7ch1b0
                      ·
                        rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                        ·
                          rcases d6c with d6ch0b0 | d6ch1b0
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [d22bz,r17,d0bz,r36,r23,r46,r15,r51,r19,r14,d4ch0b0,d23ch0b0z,d2ch0b0,r35,negz,r18,r20h0b0,d21a,d1ch1b1,r28,d20ch0b0,d17ch0b0z,r27,r12,r34,r33,r6,r16,d23ch0b1]
                              ·
                                rcases d12c with d12ch0b0 | d12ch1b0
                                ·
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [d13ch1b1,d12ch0b0,d2ch0b0,r20h0b0,r39h1b0,r17,r15,d1ch1b0z,d17ch0b0z,r12]
                                ·
                                  rcases r37 with r37h0b0 | r37h1b0
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    linarith only [r6,r29,r23,r27,r13,d8ch1b0,r39h1b0,d17ch0b0z,d8a,d13ch1b1,r17,r15,r37h0b0,d2ch0b0,r12,r26,d1ch1b0z,d12ch1b0,d4ch0b0,r20h0b0]
                                  ·
                                    rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [d17ch0b0z,d23ch1b0z,r26,d1ch1b1,r15,r29,r23,r6,d1ch1b0z,r27,r20h0b0,d8ch1b0,d2ch0b0,r50,r17,r12,r19,r33,d19ch0b1,r34,d4ch0b0,r46,negz,d8a,r16]
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [r46,r24,d2ch0b0,r26,r34,r37h1b0,d1ch1b1,d17ch0b0z,r50,d0bz,r15,negz,r35,r31,r28,r19,r12,r27,r18,r17,d8ch1b0,d23ch1b0z,d5ch0b0,d19ch1b1,r33,r16,r13]
                            ·
                              rcases d12c with d12ch0b0 | d12ch1b0
                              ·
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                linarith only [r20h0b0,d17ch0b0z,d1ch1b0z,d2ch0b0,d13ch1b1,r15,r39h1b0,d12ch0b0,r12,r17]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  linarith only [d7ch0b0,d19ch0b0,r26,r14,d7b,r12,r15,d4ch0b0,r6,r35,r34,d13ch1b1,r46,r39h1b0,r16,r23,r27,d12ch1b0,r20h0b0,d2ch0b0,r17,d17ch0b0z,d1ch1b0z]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [r12,r15,r35,r28,r46,r36,d1ch1b1,r51,d17ch0b0z,r27,r23,r5,d0bz,r33,r16,r17,negz,r18,r20h0b0,d20ch1b0,d4ch0b0,r14,d22bz,r6,d23ch0b1,d2ch0b0,d21a,r34,r19]
                                  ·
                                    rcases r37 with r37h0b0 | r37h1b0
                                    ·
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [d8ch1b0,d12ch1b0,r33,d1ch1b1,r26,d2ch0b0,d1ch1b0z,r12,r39h1b0,r19,r17,d17ch0b0z,r15,d8a,r13,d13ch1b1,r20h0b0,r29,r37h0b0]
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [d0bz,r19,r17,r33,r24,r50,r27,r46,r13,r12,d2ch0b0,r37h1b0,negz,d23ch1b0z,r15,r34,d8ch1b0,r26,r28,r16,d5ch0b0,r31,d1ch1b1,r35,r18,d19ch1b1,d17ch0b0z]
                          ·
                            rcases d12c with d12ch0b0 | d12ch1b0
                            ·
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              linarith only [r20h0b0,r15,d1ch1b0z,d13ch1b1,d2ch0b0,r39h1b0,d17ch0b0z,r12,d12ch0b0,r17]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [r39h1b0,r35,r46,d2ch0b0,r12,d4ch0b0,r26,r6,d13ch1b1,d12ch1b0,r15,r16,r34,d7b,r27,r20h0b0,d7ch0b0,d19ch0b0,d1ch1b0z,d17ch0b0z,r17,r14,r23]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [r23,r12,r28,r51,r18,d19ch1b1,d0bz,r36,r15,negz,r6,r14,r27,d4ch0b0,r34,d17ch0b0z,r20h0b0,d21a,d23ch0b1,r35,d20ch0b0,r46,d22bz,r16,d2ch0b0,r50,r33,r17,r19,d1ch1b1]
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    linarith only [r14,d4ch0b0,r19,d21a,r34,r6,r51,d1ch1b1,d23ch0b1,r35,r18,negz,r5,r36,r33,r28,d0bz,r16,r17,r23,d20ch1b0,r20h0b0,d2ch0b0,d22bz,d17ch0b0z,r15,r46,r27,r12]
                                ·
                                  rcases r37 with r37h0b0 | r37h1b0
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    linarith only [r17,r12,r37h0b0,r33,d13ch1b1,r26,r19,d17ch0b0z,d8ch1b0,d8a,r29,r39h1b0,d2ch0b0,d1ch1b0z,r13,r20h0b0,r15,d1ch1b1,d12ch1b0]
                                  ·
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [r13,r17,d8ch1b0,r50,d0bz,r34,d2ch0b0,r35,r16,r19,d1ch1b1,r46,d17ch0b0z,r37h1b0,d19ch1b1,negz,r12,r27,d23ch1b0z,d5ch0b0,r31,r18,r33,r26,r15,r28,r24]
                        ·
                          rcases d12c with d12ch0b0 | d12ch1b0
                          ·
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            linarith only [d12ch0b0,r15,d1ch1b0z,d17ch1b1,r17,r20h0b0,r39h1b0,d13ch1b1,d2ch0b0,r43,r3]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              linarith only [d0bz,r34,r14,d13ch1b1,r26,r27,r16,d17ch1b0z,d7b,r8,d1ch1b0z,d12ch1b0,r35,r20h0b0,d19ch0b0,d7ch0b0,r39h1b0]
                            ·
                              rcases d10c with d10ch0b0 | d10ch1b0
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d12ch1b0,d21a,r27,r51,d7ch0b0,d7b,r17,d20ch0b0,d22bz,r18,r28,r14,d0bz,r35,r6,r36,r34,r16,d1ch1b0z,d13ch1b1,r26,negz,r46,d19ch1b1,r20h0b0,r50,d23ch0b1,r39h1b0]
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                    linarith only [d7b,r28,r20h0b0,d22bz,d0bz,r16,r17,r51,d21a,d13ch1b1,r34,d20ch1b0,r36,d12ch1b0,r5,r39h1b0,r27,d23ch0b1,r14,r35,negz,d1ch1b0z,d17ch1b0z,d7ch0b0,r26,r18]
                                ·
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r26,r35,r50,d11ch1b0,r34,r17,r20h0b0,r31,r13,d8ch1b0,d23ch1b0z,d0bz,r16,r27,d19ch1b1,r18,r38,r28,d1ch1b0z,negz,d10ch0b0]
                              ·
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                linarith only [r20h0b0,d10ch1b0,r43,r15,d17ch1b1,d2ch0b0,r17,d10a,r3,d1ch1b0z]
                      ·
                        rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                        ·
                          rcases d12c with d12ch0b0 | d12ch1b0
                          ·
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                            linarith only [d1ch1b0z,r39h1b0,d2ch0b0,r17,d12ch0b0,r15,d17ch0b0z,r12,d13ch1b1,r20h0b0]
                          ·
                            rcases d6c with d6ch0b0 | d6ch1b0
                            ·
                              rcases d21c with d21ch0b0 | d21ch1b0
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [r26,d13ch1b1,r46,d9ch0b0,r15,r32,r27,r23,r39h1b0,r12,r35,d4ch0b0,d19ch0b0,r14,r34,d12ch1b0,d1ch1b0z,r6,d2ch0b0,d17ch0b0z,r16,r20h0b0,r17]
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [r15,r23,r16,r20h0b0,r50,r6,d21ch0b0,d0bz,r18,d2ch0b0,r35,r36,d1ch1b1,d23ch0b1,negz,d17ch0b0z,r28,d19ch1b1,r19,r27,d4ch0b0,d22bz,r34,r33,r51,r12,r14,d20ch0b0,r46,r17]
                                    ·
                                      rcases r37 with r37h0b0 | r37h1b0
                                      ·
                                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                        linarith only [d17ch0b0z,d1ch1b0z,r39h1b0,r13,d9ch0b0,d13ch1b1,r37h0b0,r28,d2ch0b0,r17,d9b,r29,r15,d12ch1b0,r12,r18]
                                      ·
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                        linarith only [r28,r33,d0bz,d7ch1b0,negz,r50,r37h1b0,r12,r13,r17,d7a,r34,d1ch1b1,r19,d2ch0b0,d23ch1b0z,r46,r15,r27,d19ch1b1,r35,r16,d5ch0b0,d17ch0b0z,r18,r26,r24]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [r19,r16,negz,d22bz,r28,r33,r34,d4ch0b0,d2ch0b0,r51,r23,d23ch0b1,r14,d17ch0b0z,r12,r36,r5,d20ch1b0,d21ch0b0,d0bz,r46,r17,r27,r15,r18,r6,r20h0b0,r35,d1ch1b1]
                                    ·
                                      rcases r37 with r37h0b0 | r37h1b0
                                      ·
                                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                        linarith only [d13ch1b1,r28,d2ch0b0,r17,r18,r15,d12ch1b0,r29,r37h0b0,d9b,r39h1b0,d9ch0b0,r13,r12,d17ch0b0z,d1ch1b0z]
                                      ·
                                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        linarith only [r16,r24,d7ch1b0,r33,r35,d19ch1b1,d17ch0b0z,d5ch0b0,r15,r19,r18,r28,d7a,negz,r34,r13,r50,d2ch0b0,r17,d1ch1b1,r26,r46,d23ch1b0z,r27,d0bz,r37h1b0,r12]
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d17ch0b0z,r50,r20h0b0,d21ch1b0,r47,d21a,r34,r29,r12,r35,r15,d9ch0b0,d2ch0b0,r32,d1ch1b0z,r27,negz,d9b,r17,r46,r23,r14,d4ch0b0,r28,r18,r6,d20ch0b0,r26,r16]
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d20ch1b0,r14,d17ch0b0z,r28,d4ch0b0,r16,r17,r19,r50,r33,d0bz,r5,r15,d21ch1b0,r47,negz,r20h0b0,r46,r6,d21a,d1ch1b1,r18,d2ch0b0,r27,r34,r12,r23,r35]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [d4ch0b0,d9ch0b0,d12ch1b0,r26,r13,r27,r15,r12,d2ch0b0,d13ch1b1,d1ch1b0z,r20h0b0,r6,r17,r23,d7a,r39h1b0,d7ch1b0,r29,d9b,d17ch0b0z,r37h0b0]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [r34,d2ch0b0,d1ch1b0z,r23,d9ch0b0,d13ch1b1,r32,d17ch0b0z,r35,r6,r27,d12ch1b0,d4ch0b0,r20h0b0,r16,r12,r26,r46,r14,r15,r17,r39h1b0,d19ch0b0]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [d19ch1b1,r19,r16,d23ch0b1,r27,r20h0b0,r46,r34,negz,r6,r50,r14,r28,d22bz,d0bz,r33,d4ch0b0,d21a,r35,d17ch0b0z,r17,r23,d20ch0b0,d2ch0b0,r51,r18,d1ch1b1,r36,r15,r12]
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [r35,r36,r20h0b0,r14,r5,r33,r17,r23,d17ch0b0z,d22bz,d1ch1b1,r18,d4ch0b0,r12,negz,d21a,r15,r6,r19,r16,d23ch0b1,d2ch0b0,r34,r27,d20ch1b0,r51,r28,r46,d0bz]
                                  ·
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    linarith only [r35,d7ch1b0,r24,r18,r37h1b0,r34,d0bz,r15,r12,r33,d23ch1b0z,r13,r27,r46,d19ch1b1,r50,r16,d2ch0b0,r17,d1ch1b1,d7a,r26,r28,negz,d5ch0b0,d17ch0b0z,r19]
                        ·
                          rcases d12c with d12ch0b0 | d12ch1b0
                          ·
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            linarith only [r43,r17,d2ch0b0,d12ch0b0,r15,r39h1b0,d1ch1b0z,d13ch1b1,r20h0b0,d17ch1b1,r3]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              linarith only [d19ch0b0,d9ch0b0,r35,r20h0b0,r32,r16,r27,r34,r8,r14,d12ch1b0,d0bz,d17ch1b0z,r39h1b0,d13ch1b1,d1ch1b0z,r26]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [r36,r27,r14,r34,negz,r28,d23ch0b1,r51,r18,d0bz,r16,d19ch1b1,r19,r20h0b0,r46,r35,r6,r8,r50,d20ch0b0,d21a,d17ch1b0z,d1ch1b1,d1ch1b0z,r33,d22bz,r17]
                                ·
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [r14,r34,r18,d1ch1b0z,d20ch1b0,d21a,r16,r20h0b0,d0bz,r19,d1ch1b1,d17ch1b0z,r17,r35,negz,r33,r27,r28,r5,d22bz,r36,d23ch0b1,r51,r8]
                              ·
                                rcases r37 with r37h0b0 | r37h1b0
                                ·
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  linarith only [d2ch0b0,r37h0b0,d9ch0b0,r43,r28,d17ch1b1,d1ch1b0z,r18,r39h1b0,r13,r15,d13ch1b1,r17,d9b,r29,d12ch1b0,r3]
                                ·
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [r28,r35,r37h1b0,d1ch1b1,d23ch1b0z,r19,d19ch1b1,r34,negz,r50,d5ch0b0,d1ch1b0z,r33,r27,r24,r13,r17,d0bz,r18,r16]
                  ·
                    rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                    ·
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      linarith only [d0bz,d1ch1b0z,r14,r34,r16,r12,r4,r46,d3a,r23,r50,r21,r5,r15,negz,r17,r20h0b0,d2ch0b1,r22,d4ch1b0,d19ch0b1,d2ch0b0]
                    ·
                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      linarith only [r26,r17,r15,r16,r50,r27,negz,d8a,d19ch1b1,r13,r34,d4ch1b0,r23,r5,r12,r35,r31,r20h0b0,d1ch1b0z,r29,d0bz,d8ch1b0,d2ch0b0,r3]
              ·
                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                ·
                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  linarith only [r20h1b0,r17,r18,r46,r27,d9b,r50,r34,r14,r19,d3a,d1ch1b0z,d2ch0b1,r21,r22,r29,d9ch0b0,d1ch1b1,r33,r28,d19ch0b1,d0bz,negz,r16]
                ·
                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                  linarith only [r13,r46,d0bz,r20h1b0,negz,r33,r16,r18,r34,r50,r28,d1ch1b0z,d1ch1b1,r19,d9b,r29,d9ch0b0,d19ch1b1,r35,r27]
        ·
          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
          ·
            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
            have cg311raw : 0 ≤ 38 * ((-1:ℤ) + P + ((-1:ℤ) * R) + a + ((-2:ℤ) * e2) + g1 + h + (2 * u19) + ((-2:ℤ) * wp) + ((-5:ℤ) * x) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (36) := by linarith only [r1,r5,r7,r8,r12,r15,r16,r22,d5a,r34,r46,r50,negz,d5ch1b0,d19ch0b1]
            have cg311 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + a + ((-2:ℤ) * e2) + g1 + h + (2 * u19) + ((-2:ℤ) * wp) + ((-5:ℤ) * x) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg311raw; omega
            have cg312raw : 0 ≤ 38 * ((-1:ℤ) + P + ((-6:ℤ) * R) + a + ((-3:ℤ) * block) + ((-3:ℤ) * e2) + (9 * g1) + h + ((-1:ℤ) * o) + (12 * u19) + ((-1:ℤ) * wp) + ((-34:ℤ) * x) + ((-1:ℤ) * yy) + ((-6:ℤ) * zz)) + (26) := by linarith only [r1,r5,r7,r8,r12,r15,r16,r22,d5a,r34,r46,r50,negz,d5ch1b0,d19ch0b1]
            have cg312 : 0 ≤ ((-1:ℤ) + P + ((-6:ℤ) * R) + a + ((-3:ℤ) * block) + ((-3:ℤ) * e2) + (9 * g1) + h + ((-1:ℤ) * o) + (12 * u19) + ((-1:ℤ) * wp) + ((-34:ℤ) * x) + ((-1:ℤ) * yy) + ((-6:ℤ) * zz)) := by clear * - cg312raw; omega
            have cg313raw : 0 ≤ 88 * ((-1:ℤ) + (2 * P) + ((-1:ℤ) * R) + a + ((-3:ℤ) * e2) + g1 + h + ((-1:ℤ) * o) + (2 * u19) + ((-1:ℤ) * wp) + ((-7:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) + (79) := by linarith only [r3,r5,r7,r15,r16,d3a,r21,r22,d5a,r34,r50,d5ch1b0,d2ch0b1,d19ch0b1,cg311,cg312]
            have cg313 : 0 ≤ ((-1:ℤ) + (2 * P) + ((-1:ℤ) * R) + a + ((-3:ℤ) * e2) + g1 + h + ((-1:ℤ) * o) + (2 * u19) + ((-1:ℤ) * wp) + ((-7:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) := by clear * - cg313raw; omega
            have cg316raw : 0 ≤ 88 * ((-1:ℤ) * u3) + (44) := by linarith only [d3a,d2ch0b1]
            have cg316 : 0 ≤ ((-1:ℤ) * u3) := by clear * - cg316raw; omega
            have cg320raw : 0 ≤ 9 * ((-1:ℤ) + (2 * P) + ((-1:ℤ) * R) + a + ((-4:ℤ) * e2) + g1 + h + (2 * u19) + ((-3:ℤ) * wp) + ((-5:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) + (3) := by linarith only [r7,r14,r16,r22,r34,cg311,cg313]
            have cg320 : 0 ≤ ((-1:ℤ) + (2 * P) + ((-1:ℤ) * R) + a + ((-4:ℤ) * e2) + g1 + h + (2 * u19) + ((-3:ℤ) * wp) + ((-5:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) := by clear * - cg320raw; omega
            linarith only [r1,r34,r21,r16,r46,r15,d5a,r12,r7,r22,d5ch1b0,cg320,r3,cg316,r5,d19ch0b1,r14]
          ·
            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
            linarith only [r27,r16,r31,r4,r34,r26,d5ch1b0,r28,r50,r33,d5a,d19ch1b1,r2,negz,r7,r22,r35,r3,r5,r49,d8ch1b0]
    ·
      rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
      ·
        rcases d4c with d4ch0b0 | d4ch1b0
        ·
          rcases d5c with d5ch0b0 | d5ch1b0
          ·
            rcases d6c with d6ch0b0 | d6ch1b0
            ·
              rcases d7c with d7ch0b0 | d7ch1b0
              ·
                rcases d8c with d8ch0b0 | d8ch1b0
                ·
                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                  ·
                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                    linarith only [negz,d8ch0b0,r33,d7ch0b0,d4ch0b0,r9,r6,r27,r46,r31,d7b,d0bz,r29,r17,r14,r19,r1,d1ch0b1,r34,r16,r23,d2ch1b0z,d19ch0b1,r26,r50]
                  ·
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    linarith only [r46,r31,r29,r16,r28,r34,r27,d0bz,r33,r50,r18,r9,r35,d1ch0b1,negz,r13,d19ch1b1,r19,d8ch0b0]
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
                            have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [d23ch0b1,d23ch0b0z,r33,d2ch1b0z,r28,r26,r51,r34,r1,r6,r14,d8ch1b0,d0bz,d22bz,d20ch0b0,negz,r35,r9,r46,d1ch0b1,r36,r31,r23,d21a,d4ch0b0,r17,r27,r19,r16]
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [d1ch0b1,r4,r9,r50,d0bz,r19,r23,d2ch1b0z,d4ch0b0,d19ch0b1,r33,r27,r34,r17,r1,d23ch1b0z,r16,negz,r6]
                        ·
                          rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have cg323raw : 0 ≤ 4 * ((-4:ℤ) + fw + ((-1:ℤ) * g) + ((-1:ℤ) * h) + m + th + u12) + (2) := by linarith only [r9,r17,d0bz,r19,r33,d2ch1b0z,d13ch0b0,d1ch0b1,d12ch0b0]
                            have cg323 : 0 ≤ ((-4:ℤ) + fw + ((-1:ℤ) * g) + ((-1:ℤ) * h) + m + th + u12) := by clear * - cg323raw; omega
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r14,r23,r35,r34,r36,r9,d8ch1b0,r12,d0bz,r15,d23ch0b1,r17,r6,d22bz,d12ch0b0,r27,d2ch1b0z,r16,negz,r26,d20ch1b0,r46,d4ch0b0,cg323,r5,r51,r31,d13ch0b0,d21a,r28]
                          ·
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r33,r1,r9,r27,r23,d4ch0b0,r34,r16,r17,d2ch1b0z,r4,d0bz,d23ch1b0z,d19ch0b1,r6,d1ch0b1,negz,r50,r19]
                      ·
                        rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                        ·
                          rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r15,d8ch1b0,d5ch0b0,d12b,d22bz,r12,d13ch0b0,r36,r44,r24,d23ch0b1,r34,d18ch0b1,r31,d18ch0b0z,d19ch1b0z,r51,negz,r6,r27,r28,d21a,r1,r3,r26,r35,r16,d20ch0b0]
                            ·
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              linarith only [d22bz,r28,r35,r34,d20ch1b0,d13ch0b0,r16,d21a,d12b,r36,r3,r22,r26,r7,r5,d18ch0b1,r31,r51,d23ch0b1,r27,r15,negz,r12,r44,d19ch1b0z,r1,d8ch1b0]
                          ·
                            have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [d18ch0b0z,r15,r28,r31,r12,d12b,r26,r27,r49,d18ch0b1,d13ch0b0,d23ch1b0z,r35,d8ch1b0,negz,r33,d19ch1b1,r1,r8,r44,r3,r50]
                        ·
                          have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          linarith only [d18ch1b0z,r31,r17,r19,r26,r35,d1ch0b1,negz,r6,r33,r1,r27,r50,r9,d0bz,d19ch1b1,r13,d2ch1b0z,d4ch0b0,r23,r16,r34,d8ch1b0]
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
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [r51,r16,r50,r2,r18,d21a,r17,r28,d19ch0b1,r15,d12ch0b0,r35,r1,d22bz,r34,r12,d23ch0b1,d4ch0b0,r10,negz,r14,r23,d17ch0b0z,r36,d20ch0b0,d12b,r6,d0bz]
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [r31,d4ch0b0,negz,d12ch0b0,d8ch1b0,d17ch0b0z,r16,r12,d23ch0b1,r51,r28,d20ch1b0,r18,d22bz,r6,r26,d0bz,d21a,r34,r5,r36,d12b,r15,r1,r2,r35,r14,r27,r23]
                              ·
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                linarith only [d1ch0b1,r1,r16,r33,r6,d17ch0b0z,r12,r15,negz,d23ch1b0z,d19ch0b1,r46,r34,r19,r27,r14,r23,r50,d4ch0b0]
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [r34,r19,negz,r50,r17,r28,r26,d19ch0b1,r16,r1,r51,r15,r11,d23ch0b1,r35,r31,r36,d12ch0b0,d21a,r33,r14,d8ch1b0,d17ch1b0z,r8,d2ch1b0z,r6,d13ch1b0z,d20ch0b0,r27,d0bz,d1ch0b1,d22bz]
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  linarith only [r27,d18ch0b1,r19,r16,r50,d19ch0b1,negz,r44,r33,d23ch1b0z,d18ch0b0z,r34,d1ch0b1]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [r33,r8,r26,d23ch0b1,r17,d20ch1b0,r14,r19,d17ch1b0z,r36,r16,d1ch0b1,r5,r35,negz,d12ch0b0,d8ch1b0,d13ch1b0z,r27,d2ch1b0z,d22bz,r28,r31,r51,d21a,r34,d0bz,r1]
                                ·
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r33,r44,d23ch1b0z,d1ch0b1,r50,r27,r16,r34,d18ch0b0z,r19,d19ch0b1,negz,d18ch0b1]
                          ·
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have cg330raw : 0 ≤ 6 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + (2 * th) + ((-2:ℤ) * u0) + ((-1:ℤ) * zz)) + (3) := by linarith only [r1,r14,r16,r17,d0a,d1ch0b0,d2ch1b0z]
                            have cg330 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + (2 * th) + ((-2:ℤ) * u0) + ((-1:ℤ) * zz)) := by clear * - cg330raw; omega
                            linarith only [r17,r44,r16,d14ch1b0,d1ch0b0,d18ch0b1,d14a,cg330]
                        ·
                          have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          linarith only [d8a,r23,d19ch0b1,d2ch1b0z,d8ch1b0,r12,r34,r44,d4ch0b0,r27,d0bz,r16,r1,r6,d12ch0b0,r29,r15,r3,d18ch1b0z,d13ch1b0z,r50,d18ch1b1,r17,negz,r26]
                      ·
                        rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                        ·
                          rcases r37 with r37h0b0 | r37h1b0
                          ·
                            have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                            linarith only [r37h0b0,d18ch0b0z]
                          ·
                            rcases d11c with d11ch0b0 | d11ch1b0
                            ·
                              have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                              linarith only [d11b,d12ch0b0,d13ch1b0z,d11ch0b0,d10b]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  linarith only [r35,r34,r15,negz,d20ch0b0,r31,r6,d18ch0b0z,r17,r51,d22bz,r3,d21a,r1,r26,r12,d23ch0b1,r14,r16,r8,r28,r27,d19ch1b0z,r36,d12ch0b0,d1ch0b0,d8ch1b0,d12b]
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [d8ch1b0,r2,r34,d23ch0b1,r27,r51,r36,negz,r37h1b0,r24,r16,d19ch1b0z,d20ch1b0,r31,r44,d1ch0b1,d22bz,d18ch0b1,d21a,r26,r28,r33,r35,d5ch0b0,r5,r19]
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                linarith only [r34,r37h1b0,d19ch1b1,d8ch1b0,negz,r27,r33,r35,r24,d19ch1b0z,r26,r44,d5ch0b0,r31,d1ch0b1,d18ch0b1,d23ch1b0z,r19,r50,r16]
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                          linarith only [d1ch0b1,r35,r3,d12ch0b0,r50,r16,r33,r1,d19ch1b1,d13ch1b0z,r27,r18,r34,d0bz,negz,d18ch1b0z,r13,r19,r28,r2,r23,d4ch0b0,r6]
                  ·
                    rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                    ·
                      rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                              linarith only [r31,r46,d13ch0b0,r36,d4ch0b0,d12b,d1ch0b1,r23,d21a,r19,r9,r34,r51,r33,d0bz,r35,r6,d18ch0b0z,r28,r1,d8ch1b0,r26,negz,d23ch0b1,d20ch0b0,r14,d22bz,d2ch1b0z,r17,r16]
                            ·
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have cg337raw : 0 ≤ 20 * (((-2:ℤ) * R) + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + (2 * fw) + (3 * g1) + (2 * o) + (4 * u19) + ((-1:ℤ) * wp) + ((-10:ℤ) * x) + ((-3:ℤ) * zz)) + (15) := by linarith only [r2,r14,r16,r19,r27,r33,r34,negz,d1ch0b1]
                              have cg337 : 0 ≤ (((-2:ℤ) * R) + ((-1:ℤ) * block) + ((-2:ℤ) * e2) + (2 * fw) + (3 * g1) + (2 * o) + (4 * u19) + ((-1:ℤ) * wp) + ((-10:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg337raw; omega
                              have cg338raw : 0 ≤ 20 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) + (10) := by linarith only [r14,r16,r19,r33,d1ch0b1]
                              have cg338 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) := by clear * - cg338raw; omega
                              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              linarith only [r1,r17,d2ch1b0z,r16,cg337,r28,d21a,r36,r34,r26,d18ch0b1,d22bz,r9,d20ch1b0,r22,r31,cg338,r5,r35,d23ch0b1,r7,r2,d8ch1b0,r44,d0bz,r27,r51]
                          ·
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r7,d18ch0b1,r22,d13ch0b0,d12b,r16,r44,r34,d23ch1b0z,r1,d18ch0b0z,negz,r12,d19ch0b1,r50,r15]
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
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r50,r31,d5ch0b0,d19ch1b0z,r16,d20ch0b0,r34,r44,r26,d18ch0b1,r35,r27,r33,d23ch0b1,r28,d1ch0b1,d12ch1b0,r37h1b0,d22bz,r36,d13ch0b0,negz,d8ch1b0,d19ch1b1,d21a,r19,r51,r24]
                              ·
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [d22bz,d23ch0b1,d8ch1b0,r5,r2,d5ch0b0,negz,r51,r26,r36,r44,r34,r33,d18ch0b1,d1ch0b1,r35,d21a,r37h1b0,d19ch1b0z,r27,r16,r28,r19,r24,r31,d20ch1b0]
                            ·
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                              linarith only [negz,r35,d1ch0b1,r24,d5ch0b0,d18ch0b1,r37h1b0,r50,d19ch1b0z,r31,r34,r44,r26,r16,r33,d8ch1b0,d19ch1b1,d23ch1b0z,r19,r27]
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                          have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          linarith only [d0bz,r50,d4ch0b0,d1ch0b1,r1,r34,r33,r6,d19ch0b1,r16,r27,r19,negz,d18ch1b1,d18ch1b0z,r9,d2ch1b0z,r44,r17,r23]
                        ·
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                          linarith only [negz,d4ch0b0,d0bz,r16,r50,r18,r34,r13,r27,r23,d2ch1b0z,r19,r33,r28,r35,r1,r6,d19ch1b1,r17,r9,d18ch1b0z,d1ch0b1]
                    ·
                      rcases d11c with d11ch0b0 | d11ch1b0
                      ·
                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                        linarith only [d12ch1b0,d13ch1b0z,d11ch0b0,r38]
                      ·
                        rcases r37 with r37h0b0 | r37h1b0
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            linarith only [d8ch1b0,r34,d8a,r9,negz,r27,d12ch1b0,r50,d13ch1b0z,r16,d19ch0b1,r37h0b0,r19,d2ch1b0z,r13,r17,r33,r26,r1,d1ch0b1,d0bz,r29]
                          ·
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [r27,r34,d12ch1b0,r35,r12,d7ch0b0,r37h0b0,r48,r33,d4ch0b0,r29,r22,d8ch1b0,negz,r15,r28,d19ch1b1,d8a,r26,r50,r7,r1,r23,d7b,r16,d13ch1b0z,r6]
                        ·
                          rcases d10c with d10ch0b0 | d10ch1b0
                          ·
                            rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                            ·
                              rcases d14c with d14ch0b0 | d14ch1b0
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [d17ch0b0z,d21a,d23ch0b1,r28,r23,r14,r27,d10ch0b0,r18,r50,d19ch0b1,r15,r1,r34,d0bz,r46,d22bz,r51,r36,r35,r33,r6,d1ch0b1,r12,d11ch1b0,d20ch0b0,d4ch0b0,r38,r16,negz,r19]
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [r18,r14,d20ch1b0,d23ch0b1,r1,d1ch0b1,d4ch0b0,r35,r27,r46,d21a,r28,d22bz,r36,r23,r16,r12,r6,r5,d11ch1b0,r51,d0bz,r38,r19,d10ch0b0,negz,r33,d17ch0b0z,r15,r34]
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [r1,r6,r16,r12,d1ch0b1,r34,d17ch0b0z,r19,r15,r46,r14,negz,r50,r23,d4ch0b0,d19ch0b1,r33,r27,d23ch1b0z]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [d19ch1b0z,d1ch0b0,r34,r17,r46,r6,d8ch1b0,d19ch1b1,negz,r28,r23,d23ch0b1,r31,r27,d22bz,r26,r16,d20ch0b0,r50,r51,d11ch1b0,r35,d21a,r38,d10ch0b0,r36,d4ch0b0,r13]
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      linarith only [d17ch0b0z,r51,r26,d21a,d8ch1b0,r27,r7,r35,r16,negz,r46,r31,r19,r5,d1ch0b1,r36,r12,d20ch1b0,d23ch0b1,d22bz,r34,r1,r28,r15,r33,d19ch1b0z,r22]
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [d1ch0b1,r46,d19ch1b1,r37h1b0,d5ch0b0,r50,r34,d17ch0b0z,r27,r16,r15,r31,negz,r12,d8ch1b0,d23ch1b0z,r1,r13,r26,r24,r35,r33,r19]
                              ·
                                have cg340raw : 0 ≤ 2 * (((-2:ℤ) * R) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (2 * g1) + h + ((-2:ℤ) * m) + ((-1:ℤ) * o) + th + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (1) := by linarith only [r12,r15,r16,r17,d12a,d12ch1b0,d1ch0b0]
                                have cg340 : 0 ≤ (((-2:ℤ) * R) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (2 * g1) + h + ((-2:ℤ) * m) + ((-1:ℤ) * o) + th + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg340raw; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [d1ch0b0,r46,d11ch1b0,d14a,r38,d14ch1b0,d10ch0b0,d0a,cg340,r15,d17ch0b0z,r16,r17]
                            ·
                              rcases d14c with d14ch0b0 | d14ch1b0
                              ·
                                rcases r39 with r39h0b0 | r39h1b0
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  linarith only [d0bz,d10ch0b0,d17ch1b0z,d2ch1b0z,r11,d10b,r39h0b0,r15,r17]
                                ·
                                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                  ·
                                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                    have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    linarith only [r27,r34,d10ch0b0,d7b,r26,r15,r17,r8,d10b,r35,d12ch1b0,d7ch0b0,d2ch1b0z,r11,r14,d17ch1b0z,d12a,d0bz,d19ch0b0,r16]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      rcases d20c with d20ch0b0 | d20ch1b0
                                      ·
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        linarith only [r35,negz,d8ch1b0,r36,d8a,r18,d1ch0b0,d10b,r27,d20ch0b0,r15,r29,r17,d23ch0b1,r26,d0bz,r34,d10ch0b0,d1ch0b1,r33,d22bz,r19,r28,r51,d2ch1b0z,r16,d17ch1b0z,d21a,r11,r14,r8,r6]
                                      ·
                                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        linarith only [r19,r8,r18,d10ch0b0,d20ch1b0,r33,r28,r34,d10b,d2ch1b0z,d1ch0b1,d23ch0b1,r27,d22bz,d17ch1b0z,r17,r5,negz,r36,d0bz,r35,r51,r11,d21a,r16,r14,d1ch0b0,r15]
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [r26,r19,r50,r11,r13,r31,r27,negz,d1ch0b1,d19ch1b1,r17,r18,d8ch1b0,d17ch1b0z,d0bz,d5ch0b0,r16,d2ch1b0z,r34,r24,r37h1b0,d23ch1b0z,d10ch0b0,r35,d10b,r15,r33,r28]
                              ·
                                have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                linarith only [d14ch1b0,r15,d10ch0b0,r17,d17ch1b0z,r11,d2ch1b0z,d10b,d1ch0b0,d14a]
                          ·
                            rcases d14c with d14ch0b0 | d14ch1b0
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                    linarith only [r51,r14,r36,d19ch0b1,d1ch0b1,r31,r34,r35,d8ch1b0,r50,r2,r16,negz,d22bz,r28,d12ch1b0,r46,r27,d21a,d20ch0b0,r6,r26,r3,r33,d23ch0b1,r19,d13ch1b0z]
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                    linarith only [r51,d22bz,d21a,d1ch0b1,r34,r1,negz,r36,r27,r35,r28,r16,d13ch1b0z,d20ch1b0,r5,r33,r14,r46,r12,r15,d23ch0b1,d12ch1b0,r19,d19ch0b0]
                                ·
                                  have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  linarith only [r4,r16,d13ch1b0z,d19ch0b1,d12ch1b0,r19,r34,d1ch0b1,negz,r46,r50,d23ch1b0z,r33,r27]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    linarith only [r35,d10ch1b0,r18,d22bz,r4,r16,r28,d11ch1b0,r1,r34,r36,r51,d23ch0b1,r31,d5ch0b0,d8ch1b0,negz,d21a,d0bz,r27,r9,r13,r6,r26,d19ch1b0z,d20ch0b0,r24,r38]
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r24,r12,r31,r27,d1ch0b1,r46,d23ch0b1,r33,r26,d20ch1b0,r37h1b0,r5,d22bz,d19ch1b0z,r19,r15,r13,r36,r28,d5ch0b0,r51,r1,r35,r34,d8ch1b0,r16,d21a,negz]
                                ·
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  linarith only [r50,r27,r37h1b0,r35,r26,r33,r13,d5ch0b0,r19,r24,d23ch1b0z,r31,negz,d1ch0b1,r34,d19ch1b0z,r16,d19ch1b1,d8ch1b0]
                            ·
                              have cg341raw : 0 ≤ 4 * ((-1:ℤ) + ((-3:ℤ) * R) + ((-1:ℤ) * e2) + fw + (3 * g1) + h + ((-1:ℤ) * m) + o + ((-1:ℤ) * u0) + ((-1:ℤ) * zz)) + (3) := by linarith only [r1,r13,r16,d0a,r19,r33,d12a,r46,d12ch1b0,d1ch0b1]
                              have cg341 : 0 ≤ ((-1:ℤ) + ((-3:ℤ) * R) + ((-1:ℤ) * e2) + fw + (3 * g1) + h + ((-1:ℤ) * m) + o + ((-1:ℤ) * u0) + ((-1:ℤ) * zz)) := by clear * - cg341raw; omega
                              have cg343raw : 0 ≤ 4 * ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o)) + (3) := by linarith only [r1,r11,r13,r15,r16,r46]
                              have cg343 : 0 ≤ ((-1:ℤ) + a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o)) := by clear * - cg343raw; omega
                              have cg345raw : 0 ≤ 6 * ((-1:ℤ) + ((-3:ℤ) * R) + ((-1:ℤ) * e2) + fw + ((-1:ℤ) * g) + (3 * g1) + (2 * h) + ((-2:ℤ) * m) + ((-1:ℤ) * o) + th + ((-1:ℤ) * wp) + zd) + (4) := by linarith only [r1,r13,r16,r17,d0a,r19,r24,r27,r33,d12a,d14a,d12ch1b0,d1ch0b0,d14ch1b0,r37h1b0,d5ch0b0,d1ch0b1,cg343]
                              have cg345 : 0 ≤ ((-1:ℤ) + ((-3:ℤ) * R) + ((-1:ℤ) * e2) + fw + ((-1:ℤ) * g) + (3 * g1) + (2 * h) + ((-2:ℤ) * m) + ((-1:ℤ) * o) + th + ((-1:ℤ) * wp) + zd) := by clear * - cg345raw; omega
                              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                              linarith only [r17,r24,d5ch0b0,r19,d14ch1b0,d14a,r38,r37h1b0,d1ch0b0,d10ch1b0,d11ch1b0,r27,d2ch1b0z,cg345,r33,r16,r15,cg341,d1ch0b1,d0a,r12]
              ·
                rcases d8c with d8ch0b0 | d8ch1b0
                ·
                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                  ·
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                    linarith only [d0bz,d4ch0b0,r23,r33,r14,d1ch0b1,r29,r1,r19,r17,r6,r27,d8ch0b0,r16,negz,d2ch1b0z,r34,r46,r9,d19ch0b1,r50,r26,d8b]
                  ·
                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    linarith only [r16,d7ch1b0,negz,r29,r1,r46,d2ch1b0z,r27,r33,r13,d7a,r35,r17,d19ch1b1,r34,d0bz,r19,r26,r50,d1ch0b1,r9,d8ch0b0,d8b]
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
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            linarith only [d21a,r17,r33,r23,r16,negz,r36,r46,r1,d7ch1b0,d4ch0b0,d0bz,r27,r14,d23ch0b0z,r34,d7a,r51,d23ch0b1,r26,d20ch0b0,r28,r9,d22bz,r19,d2ch1b0z,r35,r6,d1ch0b1]
                          ·
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            linarith only [d23ch1b0z,r4,r34,r19,r9,negz,d19ch0b1,r16,d2ch1b0z,r33,r1,r6,r50,r23,r17,r27,d0bz,d4ch0b0,d1ch0b1]
                        ·
                          rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have cg349raw : 0 ≤ 236 * (2 + ((-2:ℤ) * R) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + (2 * g1) + ((-3:ℤ) * kr) + o + th + ((-5:ℤ) * x) + ((-3:ℤ) * zz)) + (120) := by linarith only [r2,r1,r5,r6,r9,r14,r16,r17,d0bz,r23,r26,r27,r28,r32,r34,r35,r36,d21a,d22bz,r51,negz,d9ch0b0,d4ch0b0,d2ch1b0z,d23ch0b1,d20ch1b0]
                            have cg349 : 0 ≤ (2 + ((-2:ℤ) * R) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + (2 * g1) + ((-3:ℤ) * kr) + o + th + ((-5:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg349raw; omega
                            have cg353raw : 0 ≤ 2 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r19,r33,d1ch0b1]
                            have cg353 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) := by clear * - cg353raw; omega
                            linarith only [d1ch0b1,r23,r26,d7a,cg353,r19,d7ch1b0,r6,d2ch1b0z,d0bz,r27,d4ch0b0,r33,r16,r17,r9,cg349,r1,r34]
                          ·
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            linarith only [r33,r19,negz,r1,r9,d19ch0b1,d4ch0b0,r34,d2ch1b0z,r50,r23,r6,r16,r27,r17,r4,d0bz,d23ch1b0z,d1ch0b1]
                      ·
                        rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                        ·
                          rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              linarith only [r6,r28,d13ch0b0,d7ch1b0,d23ch0b1,d21a,d18ch0b1,negz,d7a,d18ch0b0z,r26,r24,d20ch0b0,d22bz,d19ch1b0z,r3,r35,r51,r12,d12b,r16,r15,r27,r44,r36,r1,d5ch0b0,r34]
                            ·
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r36,r44,r1,r27,r5,d18ch0b1,r28,d22bz,r26,r16,d20ch1b0,d7ch1b0,d23ch0b1,r51,r15,d12b,r22,r3,r7,d7a,d13ch0b0,d19ch1b0z,r35,r12,negz,r34,d21a]
                          ·
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                            linarith only [d18ch0b1,d7a,r44,negz,r27,d12b,r12,r33,d19ch1b1,d23ch1b0z,r49,r3,r1,d13ch0b0,r8,r28,d7ch1b0,r35,r26,r15,d18ch0b0z,r50]
                        ·
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                          have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          linarith only [r9,negz,d7ch1b0,r13,d0bz,d7a,r16,r19,r26,d18ch1b0z,r27,d4ch0b0,r50,d19ch1b1,d2ch1b0z,r34,r1,r17,r6,r23,r35,d1ch0b1,r33]
                    ·
                      rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                      ·
                        rcases d14c with d14ch0b0 | d14ch1b0
                        ·
                          rcases d11c with d11ch0b0 | d11ch1b0
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [d11b,d10b,d12ch0b0,d11ch0b0,d13ch1b0z]
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              rcases r39 with r39h0b0 | r39h1b0
                              ·
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                linarith only [r39h0b0,d13ch1b0z,d12ch0b0,r1]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [d13ch1b0z,d0bz,r50,r28,r19,d1ch0b1,d2ch1b0z,r23,r35,r36,r27,d20ch0b0,d21a,r6,r1,d19ch0b1,r46,r34,r16,d7ch1b0,negz,d4ch0b0,d12ch0b0,d23ch0b1,r26,r33,r51,d7a,d22bz,r14,r17]
                                  ·
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [d18ch0b0z,r50,r44,d19ch0b1,r19,d18ch0b1,r16,r33,negz,d1ch0b1,r27,r34,d23ch1b0z]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d22bz,r17,r16,d19ch1b0z,d21a,d12b,r8,d18ch0b0z,r6,d1ch0b0,r1,r35,r12,r51,r27,r3,d20ch0b0,negz,r14,d7ch1b0,r15,d12ch0b0,d23ch0b1,r26,d7a,r28,r34,r36]
                                  ·
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r18,d12ch0b0,r19,r35,d19ch1b1,r15,r34,r28,r27,r26,r50,d0bz,r44,r1,d7a,d12b,r16,d23ch1b0z,d7ch1b0,d1ch0b1,negz,r12,r3,d18ch0b1,r33]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                linarith only [r14,r51,r1,r34,r17,r2,r36,d1ch0b1,d13ch1b0z,d12ch0b0,r19,r6,d7a,d4ch0b0,negz,r28,d2ch1b0z,d21a,r26,d23ch0b1,r23,r35,d0bz,d22bz,r27,r33,r5,r16,d20ch1b0,d7ch1b0]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  linarith only [d18ch0b0z,negz,r33,d1ch0b1,r34,r19,r16,r44,d19ch0b1,r27,d23ch1b0z,r50,d18ch0b1]
                                ·
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d18ch0b1,d12b,d7ch1b0,r35,r26,r19,d23ch1b0z,r15,d0bz,r44,r16,d1ch0b1,r12,d19ch1b1,r27,r18,negz,r34,d7a,r3,r33,r28,d12ch0b0,r50,r1]
                        ·
                          have cg354raw : 0 ≤ 2 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r17,d1ch0b0]
                          have cg354 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg354raw; omega
                          have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          linarith only [r1,r16,d2ch1b0z,d14ch1b0,d18ch0b1,d0a,d14a,r44,cg354,r17]
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          linarith only [r16,d9b,r50,d13ch1b0z,d12ch0b0,d9ch0b0,r44,r26,r29,d4ch0b0,r23,r6,r34,d18ch1b0z,r15,r3,r17,negz,d19ch0b1,r12,d7ch1b0,r27,d2ch1b0z,d0bz,d18ch1b1,r1,d7a]
                        ·
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          linarith only [d19ch1b1,negz,d4ch0b0,r34,r50,r1,r3,r27,d0bz,d18ch1b0z,r33,r16,r19,d13ch1b0z,r35,r6,r23,d1ch0b1,d12ch0b0,r2,r18,r13,r28]
                  ·
                    rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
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
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                linarith only [r12,r50,r23,d13ch0b0,r26,r51,r15,r6,d20ch0b0,r16,d21a,r28,d4ch0b0,r2,r14,d17ch0b0z,r1,r36,r27,d23ch0b1,d7ch1b0,d19ch0b1,negz,r34,r35,d22bz,d12b,d7a]
                              ·
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r14,d21a,d7a,d7ch1b0,r16,r2,r6,d17ch0b0z,r51,d23ch0b1,d22bz,r12,r23,d20ch1b0,r34,r26,negz,r35,r28,r27,r1,r5,d12b,d4ch0b0,d13ch0b0,r36,r15]
                            ·
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                              linarith only [d12b,r44,d13ch0b0,r12,d18ch0b1,d17ch0b0z,r34,d4ch0b0,r1,negz,r50,r16,d19ch0b1,r6,d18ch0b0z,r23,r15,d23ch1b0z]
                          ·
                            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                linarith only [d23ch0b1,d17ch0b0z,d18ch0b1,r50,negz,d7ch1b0,d12b,r12,d7a,r28,r1,d13ch0b0,d4ch0b0,d20ch0b0,r44,r15,r6,r27,r26,r23,r34,r35,r36,r16,d21a,d19ch1b0z,d19ch1b1,r51,d22bz]
                              ·
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r51,r1,d13ch0b0,r6,r27,r12,d18ch0b1,r28,d21a,r34,r5,r36,r15,d7ch1b0,r44,d22bz,d20ch1b0,d23ch0b1,d17ch0b0z,r16,r23,r35,d12b,d4ch0b0,d7a,d19ch1b0z,negz,r26]
                            ·
                              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              linarith only [r23,r16,d18ch0b1,d23ch1b0z,d19ch1b0z,r12,r50,r1,d4ch0b0,d19ch1b1,d13ch0b0,r27,d7a,r34,r15,negz,r26,d17ch0b0z,r6,d7ch1b0,d12b,r35,r44]
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r1,d17ch0b0z,r50,r6,r15,d18ch1b0z,r44,d12a,r9,negz,r26,d19ch0b1,r23,r30,d18ch1b1,r34,d4ch0b0,r29,r27,r12,d12ch1b0,d7ch1b0,r16]
                          ·
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            linarith only [r15,r34,r19,r6,d7ch1b0,r23,r12,d19ch1b1,r30,d4ch0b0,r27,r13,r50,negz,d7a,d17ch0b0z,r33,r16,r1,d1ch0b1,d18ch1b0z,r26,r29,r35]
                      ·
                        rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                linarith only [r36,r6,d7a,negz,r1,r35,r17,d17ch1b0z,r15,r14,r28,d20ch0b0,r34,r9,d7ch1b0,d21a,r26,r51,r27,d2ch1b0z,d18ch0b0z,d0bz,d1ch0b1,r22,r33,d23ch0b1,r7,d22bz,r16,r19,r11]
                              ·
                                have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                linarith only [r27,d1ch0b1,d12a,d17ch1b0z,d21a,d22bz,d2ch1b0z,r26,r36,d20ch1b0,r5,r15,r11,r17,r19,d12ch1b0,negz,d7a,r28,d0bz,r1,r34,d23ch0b1,r51,r14,r9,d7ch1b0,r16,r33,d19ch0b0]
                            ·
                              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [d19ch0b1,r43,d18ch0b1,d23ch1b0z,d12b,r50,r7,r15,r22,d17ch1b1,r1,d13ch0b0,r34,d18ch0b0z,r16,r44,negz]
                          ·
                            rcases d14c with d14ch0b0 | d14ch1b0
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  linarith only [d1ch0b1,d19ch1b0z,d18ch0b1,r11,r35,r28,d2ch1b0z,d18ch0b0z,d22bz,r9,r27,d23ch0b1,negz,d20ch0b0,r44,r36,r15,d7ch1b0,r19,d21a,r24,r17,r1,r33,r34,r51,d5ch0b0,d7a,r26,d0bz,d17ch1b0z,r16]
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [d23ch0b1,negz,r33,r35,r5,d21a,r34,d20ch1b0,d1ch0b1,d0bz,r1,r44,r36,r19,r16,d19ch1b0z,d2ch1b0z,r17,d18ch0b1,r9,d17ch1b0z,r28,r51,d22bz,r27,r18]
                              ·
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                linarith only [r1,d13ch0b0,r35,d7ch1b0,r22,r26,d18ch0b1,d18ch0b0z,d17ch1b1,d7a,r27,r28,r50,r16,r33,d19ch1b1,r44,r49,negz,r43,r3,r7,d12b,d23ch1b0z,r15]
                            ·
                              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                              linarith only [d12a,d14a,d13ch0b0,r1,d2ch1b0z,d14ch1b0]
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [d19ch0b1,r34,d0bz,d17ch1b0z,r9,r17,r16,r1,d2ch1b0z,d18ch1b1,r22,d18ch1b0z,r44,negz,d3a,r50,r21,r8,d2ch1b1]
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r8,r1,d19ch1b1,r46,r16,r18,r33,r28,d0bz,d18ch1b0z,d17ch1b1,r50,r44,r43,r9,negz,r27,r48,r35,d18ch1b1,r15,r34]
                    ·
                      rcases d14c with d14ch0b0 | d14ch1b0
                      ·
                        rcases d11c with d11ch0b0 | d11ch1b0
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          linarith only [d11ch0b0,d13ch1b0z,r38,d12ch1b0]
                        ·
                          rcases d10c with d10ch0b0 | d10ch1b0
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r12,r19,d17ch0b0z,r38,d23ch0b1,r16,d22bz,d4ch0b0,d0bz,d19ch0b1,r28,r33,r51,d20ch0b0,negz,r18,d1ch0b1,r35,r1,r14,d11ch1b0,r15,r6,r50,r23,d10ch0b0,r46,r27,r34,r36,d21a]
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [r33,r46,r12,negz,d19ch0b1,r50,r15,r14,r1,r27,d17ch0b0z,r19,d1ch0b1,r34,r23,d23ch1b0z,r16,r6,d4ch0b0]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    linarith only [d1ch0b1,r23,d22bz,r12,d23ch0b1,negz,r34,d11ch1b0,d0bz,r33,d4ch0b0,r18,r19,r36,d20ch1b0,r16,r14,d10ch0b0,r15,r46,r51,r6,r5,r1,r38,r27,r28,d21a,d17ch0b0z,r35]
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [d17ch0b0z,r6,r23,r46,r33,r14,r19,r27,negz,d23ch1b0z,r16,r1,d1ch0b1,r12,r34,r50,d4ch0b0,r15,d19ch0b1]
                              ·
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                linarith only [d2ch1b0z,r11,d10ch0b0,r15,r34,d17ch1b0z,d12ch1b0,r14,d10b,d19ch0b0,r32,d12a,r16,r35,r27,r17,r8,d0bz,d9ch0b0,r26]
                            ·
                              rcases r39 with r39h0b0 | r39h1b0
                              ·
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                linarith only [r46,d11ch1b0,d13ch1b0z,r38,d12ch1b0,d10ch0b0,r39h0b0]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [d11ch1b0,r38,r16,r51,d20ch0b0,d21a,r50,d23ch0b1,negz,r28,d0bz,r8,r46,d10ch0b0,r13,r18,d19ch1b0z,r34,d19ch1b1,r2,r6,r36,r35,d22bz]
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    linarith only [r36,d7a,d4ch0b0,d7ch1b0,r16,r27,r13,r2,r34,d11ch1b0,r51,d21a,d10ch0b0,r35,r28,d20ch1b0,r17,r6,r5,negz,r23,d23ch0b1,d1ch0b0,r38,d22bz,r26,d19ch1b0z]
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r16,r23,d7ch1b0,r34,r6,r26,d4ch0b0,d19ch1b0z,r35,d23ch1b0z,r38,r13,negz,d11ch1b0,d7a,r27,r17,d1ch0b0,d19ch1b1,d10ch0b0,r50]
                          ·
                            rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have cg355raw : 0 ≤ 2 * ((2 * R) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + u11 + ((-1:ℤ) * yy)) + (1) := by linarith only [r12,r15,d11b,r45,d10ch1b0]
                                have cg355 : 0 ≤ ((2 * R) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + u11 + ((-1:ℤ) * yy)) := by clear * - cg355raw; omega
                                linarith only [d12ch1b0,d10ch1b0,r15,d17ch0b1,d11ch1b0,r13,cg355,d12a,r37h0b0,r43]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [d10ch1b0,r6,d4ch0b0,d19ch0b1,d20ch0b0,d0bz,r34,r46,r35,r51,r10,r14,r50,d21a,r18,r38,negz,r17,r1,r16,r15,d22bz,d23ch0b1,r23,r12,r36,d11ch1b0,d17ch0b0z,r28]
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [r27,d7a,r12,r17,r23,negz,r26,r29,d10ch1b0,r6,d17ch0b0z,r50,r38,r15,r34,d11ch1b0,d4ch0b0,r16,d9b,r10,r14,d9ch0b0,d7ch1b0,d23ch1b0z,r1,d19ch0b1]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [r23,d4ch0b0,d0bz,d10ch1b0,d11ch1b0,r14,d7ch1b0,r1,d21a,r5,r26,r27,r28,r38,r18,negz,r12,r51,d22bz,r35,d7a,r6,r46,r36,r16,d23ch0b1,r34,d20ch1b0,d17ch0b0z,r15]
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [d7a,d4ch0b0,r34,r12,d10ch1b0,r26,r23,r10,d9b,d17ch0b0z,r38,d19ch0b1,d11ch1b0,r50,negz,r15,d9ch0b0,d7ch1b0,r16,r14,r6,r27,r1,r17,r29,d23ch1b0z]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [d20ch0b0,r15,r14,r6,negz,r12,d19ch1b0z,d1ch0b0,d4ch0b0,r16,d23ch0b1,d22bz,r36,d21a,r26,d17ch0b0z,r38,d10ch1b0,d19ch1b1,d11ch1b0,r23,r35,d7a,r34,r17,r28,r51,d7ch1b0,r27,r50,r1]
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      linarith only [d7a,r19,r27,negz,r33,d17ch0b0z,r6,d22bz,r5,d1ch0b1,r15,r26,r12,r16,d23ch0b1,d7ch1b0,r23,r51,r1,r35,d20ch1b0,d19ch1b0z,r28,r36,d21a,r46,d4ch0b0,r34]
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    linarith only [r12,r35,d7ch1b0,r50,r1,r16,negz,d23ch1b0z,d19ch1b1,r38,r33,d4ch0b0,d10ch1b0,r6,d1ch0b1,d7a,r26,r27,r23,r15,r13,d11ch1b0,r34,d17ch0b0z,r17,r19,d1ch0b0]
                            ·
                              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                              ·
                                have cg356raw : 0 ≤ 2 * ((2 * R) + ((-2:ℤ) * g1) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + u11) + (1) := by linarith only [r11,r14,r15,d11b,r38,d10ch1b0]
                                have cg356 : 0 ≤ ((2 * R) + ((-2:ℤ) * g1) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + u11) := by clear * - cg356raw; omega
                                linarith only [r15,d12a,cg356,d10ch1b0,r43,d12ch1b0,d17ch1b1,d18ch0b1,d11ch1b0,r44]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                  linarith only [r19,d0bz,r33,d10ch1b0,d12ch1b0,d17ch1b0z,r17,r38,r44,d13ch1b0z,r1,d11ch1b0,r50,d2ch1b0z,d1ch0b1,d19ch0b1,d18ch1b1,r15,r11,r16,negz,r27,d18ch1b0z,r34]
                                ·
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                  linarith only [r15,d17ch1b0z,r44,r18,d18ch1b1,r38,r35,r1,d17ch1b1,d2ch1b0z,d0bz,r34,d11ch1b0,r8,r50,negz,r9,d10ch1b0,r28,d19ch1b1,d18ch1b0z,r16,r43,r17]
                      ·
                        rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                        ·
                          have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          have cg357raw : 0 ≤ 6 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + (2 * th) + ((-2:ℤ) * u0) + ((-1:ℤ) * zz)) + (3) := by linarith only [r1,r14,r16,r17,d0a,d1ch0b0,d2ch1b0z]
                          have cg357 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + (2 * th) + ((-2:ℤ) * u0) + ((-1:ℤ) * zz)) := by clear * - cg357raw; omega
                          linarith only [r17,d1ch0b0,cg357,d18ch0b1,r44,r16,d14ch1b0,d14a]
                        ·
                          have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                          have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          linarith only [r48,d9b,r28,d18ch1b0z,d14ch1b0,r26,r50,d9ch0b0,r17,r33,r1,d14a,d12ch1b0,r32,d12a,d2ch1b0z,r27,r40,negz,r29,r16,r34,d0a,r13]
            ·
              rcases d7c with d7ch0b0 | d7ch1b0
              ·
                rcases d8c with d8ch0b0 | d8ch1b0
                ·
                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                  ·
                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    linarith only [negz,r23,r14,d19ch0b1,d8ch0b0,r26,d2ch1b0z,r46,r50,r9,d4ch0b0,r27,r1,r19,d0bz,r29,r17,d1ch0b1,r16,r31,d7b,r6,r33,d7ch0b0,r34]
                  ·
                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    linarith only [r28,r31,d8ch0b0,r9,r13,r19,r34,r35,r16,r27,d19ch1b1,r33,r18,negz,r50,r29,d0bz,d1ch0b1,r46]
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
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r17,d22bz,d0bz,r6,d1ch0b1,r9,r16,d8ch1b0,r51,r33,r19,r31,d20ch0b0,r35,d23ch0b0z,r14,d23ch0b1,r27,r26,d2ch1b0z,r28,negz,r36,r23,r46,d21a,d4ch0b0,r1,r34]
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            linarith only [r33,r6,r34,d19ch0b1,d0bz,negz,d4ch0b0,r50,r27,r1,d2ch1b0z,d23ch1b0z,r4,r17,d1ch0b1,r9,r23,r16,r19]
                        ·
                          rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have cg361raw : 0 ≤ 236 * (2 + ((-2:ℤ) * R) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + (2 * g1) + ((-2:ℤ) * kr) + o + th + ((-1:ℤ) * u7) + ((-5:ℤ) * x) + ((-3:ℤ) * zz)) + (120) := by linarith only [r2,r1,r5,r6,r9,r14,r16,r17,d0bz,r23,r26,r27,r28,d7a,d7b,r34,r35,r36,d21a,d22bz,r51,negz,d4ch0b0,d2ch1b0z,d20ch1b0,d23ch0b1]
                            have cg361 : 0 ≤ (2 + ((-2:ℤ) * R) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + (2 * g1) + ((-2:ℤ) * kr) + o + th + ((-1:ℤ) * u7) + ((-5:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg361raw; omega
                            have cg365raw : 0 ≤ 2 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r19,r33,d1ch0b1]
                            have cg365 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) := by clear * - cg365raw; omega
                            linarith only [r6,cg365,r34,d8ch1b0,r26,d2ch1b0z,d7ch0b0,d0bz,r1,r31,d4ch0b0,r23,r16,r27,r33,r19,d1ch0b1,r9,cg361,r17]
                          ·
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [d23ch1b0z,r27,r2,r19,r34,r16,r4,r50,r33,d19ch0b1,r7,r22,d1ch0b1,negz]
                      ·
                        rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                        ·
                          rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              linarith only [r3,r1,r15,negz,d23ch0b1,r31,d20ch0b0,d19ch1b0z,d13ch0b0,r24,d8ch1b0,r44,r36,r28,d12b,d21a,d5ch0b0,r12,r27,r6,r26,r16,d18ch0b1,r35,r51,d18ch0b0z,d22bz,r34]
                            ·
                              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              linarith only [r51,r26,d19ch1b0z,negz,d18ch0b1,r3,d12b,r27,r16,r35,r12,d20ch1b0,d21a,r31,r28,r34,r36,d8ch1b0,d13ch0b0,r7,r44,r22,r1,r5,d22bz,d23ch0b1,r15]
                          ·
                            have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            linarith only [r1,d18ch0b0z,r35,r12,d13ch0b0,d19ch1b1,r3,d12b,negz,r26,r15,r8,r49,r50,r33,d18ch0b1,r28,d23ch1b0z,r44,r31,d8ch1b0,r27]
                        ·
                          have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                          have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          linarith only [d1ch0b1,d18ch1b0z,d4ch0b0,r26,d19ch1b1,d2ch1b0z,r31,r9,r34,r33,r19,d0bz,r16,d8ch1b0,r50,r35,r13,r17,r27,r23,negz,r1,r6]
                    ·
                      rcases d14c with d14ch0b0 | d14ch1b0
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                linarith only [r2,negz,r6,r26,r28,d4ch0b0,d23ch0b1,r33,d8ch1b0,r14,d1ch0b1,r16,r31,r36,d19ch0b1,r27,d17ch0b0z,r23,r46,r19,r51,d22bz,r50,d21a,r35,r34,d20ch0b0]
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [r34,negz,d12ch0b0,d23ch1b0z,r12,d17ch0b0z,r14,r15,r16,d1ch0b0,r23,r6,r1,d4ch0b0,r4,d19ch0b1,d12b,r17,r50]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [d17ch0b0z,r51,r14,r6,d21a,d4ch0b0,d19ch0b0,d23ch0b1,r34,d7b,r2,r28,d20ch1b0,r27,d22bz,r16,r5,negz,d7ch0b0,r26,r35,r36,r23]
                              ·
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r1,r4,r6,r34,d1ch0b0,r14,d12b,r16,r23,r17,r12,r50,d19ch0b1,d17ch0b0z,d23ch1b0z,r15,d12ch0b0,negz,d4ch0b0]
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                linarith only [d8ch1b0,r35,d1ch0b1,r6,r36,d2ch1b0z,d0bz,d22bz,r8,r28,r19,r50,r51,d20ch0b0,r34,r16,negz,r33,r31,d19ch0b1,r27,d21a,r15,d23ch0b1,r1,d12ch0b0,d17ch1b0z,r26,r14,d13ch1b0z,r11,r17]
                              ·
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r16,r8,d23ch1b0z,r33,r50,d17ch1b0z,r34,d12ch0b0,r14,r1,d1ch0b1,d19ch0b1,r19,r27,d13ch1b0z,d0bz,d2ch1b0z,negz,r17]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                linarith only [r17,negz,d17ch1b0z,r36,r8,r31,d23ch0b1,d1ch0b1,r5,d21a,d12ch0b0,r28,r27,d0bz,r26,r14,r1,d13ch1b0z,r19,r35,r51,r16,r33,d22bz,d20ch1b0,d8ch1b0,r34,d2ch1b0z]
                              ·
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                linarith only [d2ch1b0z,r8,r16,r33,r34,r50,d1ch0b1,negz,r27,r17,r19,d12ch0b0,r14,d13ch1b0z,d17ch1b0z,d0bz,d23ch1b0z,r1,d19ch0b1]
                        ·
                          rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                          ·
                            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [r35,r12,r16,r6,d18ch0b0z,r17,r3,r36,r14,r31,d1ch0b0,d23ch0b1,r34,d8ch1b0,r27,d21a,r15,r26,r28,r8,d12b,d20ch0b0,r51,d22bz,negz,d19ch1b0z,r1,d12ch0b0]
                              ·
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                linarith only [d1ch0b1,r1,d0bz,r17,d23ch0b1,r16,r28,r51,d12ch0b0,r34,r46,negz,r6,r31,r26,r33,d4ch0b0,r15,r14,d20ch1b0,r35,r27,d22bz,r5,d2ch1b0z,r19,r23,d13ch1b0z,d8ch1b0,r12,r36,d21a]
                            ·
                              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r34,r31,d12b,r12,r1,d23ch1b0z,d12ch0b0,r44,d1ch0b1,d18ch0b1,r16,r19,r50,r15,d8ch1b0,r27,r3,d19ch1b1,r28,d0bz,negz,r33,r18,r35,r26]
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            linarith only [r28,d0bz,negz,r23,d13ch1b0z,r3,r50,r16,r33,r27,d1ch0b1,d19ch1b1,r35,r6,r1,d4ch0b0,r34,d18ch1b0z,r18,r2,r13,r19,d12ch0b0]
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                          ·
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have cg366raw : 0 ≤ 6 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + (2 * th) + ((-2:ℤ) * u0) + ((-1:ℤ) * zz)) + (3) := by linarith only [r1,r14,r16,r17,d0a,d1ch0b0,d2ch1b0z]
                            have cg366 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + (2 * th) + ((-2:ℤ) * u0) + ((-1:ℤ) * zz)) := by clear * - cg366raw; omega
                            linarith only [r16,d14a,r44,r17,cg366,d1ch0b0,d18ch0b1,d14ch1b0]
                          ·
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            linarith only [d18ch1b0z,negz,r44,r17,r15,d4ch0b0,r23,r29,d19ch0b1,d1ch0b0,d2ch1b0z,d14a,r12,d14ch1b0,d8a,r34,r1,r6,r16,d18ch1b1,d8ch1b0,r50,r26,r27,r3]
                        ·
                          rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                          ·
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have cg369raw : 0 ≤ 6 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + (2 * th) + ((-2:ℤ) * u0) + ((-1:ℤ) * zz)) + (3) := by linarith only [r1,r14,r16,r17,d0a,d1ch0b0,d2ch1b0z]
                            have cg369 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + (2 * th) + ((-2:ℤ) * u0) + ((-1:ℤ) * zz)) := by clear * - cg369raw; omega
                            linarith only [d14a,r16,d1ch0b0,cg369,r44,d18ch0b1,r17,d14ch1b0]
                          ·
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            linarith only [r28,d2ch1b0z,r35,r1,d8a,d4ch0b0,r27,d8ch1b0,r16,r15,r23,r29,r18,r17,d19ch1b1,r12,r50,negz,d14ch1b0,r34,r3,d1ch0b0,d14a,d18ch1b0z,r13,r26,r6]
                  ·
                    rcases d11c with d11ch0b0 | d11ch1b0
                    ·
                      rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                      ·
                        rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                        ·
                          rcases r37 with r37h0b0 | r37h1b0
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r27,d4ch0b0,r9,d8a,r26,r14,d12ch1b0,d12a,r29,d19ch0b1,r16,r50,r23,r6,d17ch0b0z,r15,r1,d8ch1b0,negz,r34,r12,r37h0b0]
                            ·
                              have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [d19ch1b1,d1ch0b1,r15,d8ch1b0,r19,d4ch0b0,r6,r29,r34,d17ch0b0z,d8a,negz,r1,r50,r37h0b0,r13,r16,r23,r35,r12,r27,r26,r31,r33]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [negz,r31,r14,r15,d22bz,d8ch1b0,r46,r28,r36,r12,r19,r27,r51,r34,r26,d21a,r33,d17ch0b0z,r1,d19ch0b1,r23,r16,d1ch0b1,r35,r50,d23ch0b1,d4ch0b0,d20ch0b0,r6]
                                ·
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [r5,d23ch0b1,r36,r34,r19,d22bz,r51,negz,d21a,d1ch0b1,r18,r6,d20ch1b0,r14,r1,r23,r12,r15,r27,d4ch0b0,r28,r33,r9,d17ch0b0z,r16,r46,d0bz,r35]
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [negz,r1,r46,d23ch1b0z,r16,r14,r12,d17ch0b0z,r27,r34,d19ch0b1,d1ch0b1,r15,d4ch0b0,r33,r50,r6,r23,r19]
                            ·
                              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    linarith only [r28,r36,r27,negz,d23ch0b1,r34,d4ch0b0,d19ch1b1,r1,r16,r31,d21a,d13ch0b0,d19ch1b0z,d22bz,r50,r35,d8ch1b0,r26,r44,d20ch0b0,d18ch0b1,r6,r12,r51,r23,d17ch0b0z,r15,d12b]
                                  ·
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r44,d12b,r6,d20ch1b0,r27,r51,d13ch0b0,d18ch0b1,d17ch0b0z,d22bz,d19ch1b0z,r28,r31,r5,r34,r23,d4ch0b0,r35,d23ch0b1,d8ch1b0,r16,d21a,r36,r12,r26,negz,r1,r15]
                                ·
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  linarith only [d23ch1b0z,d18ch0b1,r50,r34,d4ch0b0,r26,negz,r1,r6,d17ch0b0z,r15,r12,r31,r16,r27,r23,d8ch1b0,r35,d19ch1b1,r44,d13ch0b0,d12b,d19ch1b0z]
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [r1,r26,r19,r29,d4ch0b0,r35,r13,negz,r23,r27,r34,r6,r12,r33,d1ch0b1,r16,r31,r50,d18ch1b0z,d17ch0b0z,d8ch1b0,d8a,d19ch1b1,r15]
                        ·
                          rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  linarith only [r31,r35,d18ch0b0z,d17ch1b0z,d22bz,r11,r16,r14,d20ch0b0,d23ch0b1,d0bz,r36,d8ch1b0,r28,r51,r34,r17,r19,r26,d1ch0b1,r1,r22,negz,r33,r15,d21a,r6,r9,r27,d2ch1b0z,r7]
                                ·
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d17ch1b0z,d0bz,r34,d12ch1b0,r28,d8ch1b0,r11,d22bz,d2ch1b0z,d21a,r5,r27,r16,r1,negz,d20ch1b0,r15,d12a,r17,r14,d19ch0b0,r36,r51,r9,d23ch0b1,r33,r19,r26,d1ch0b1,r31]
                              ·
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [d18ch0b1,r34,r1,d23ch1b0z,r7,r16,d18ch0b0z,r50,r44,r22,d19ch0b1,r43,negz,r15,d17ch1b1,d12b,d13ch0b0]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  linarith only [r27,d5ch0b0,r1,r31,d22bz,r35,d2ch1b0z,r17,r34,r11,r15,r33,d0bz,d8ch1b0,negz,r9,r26,r19,r28,d19ch1b0z,r24,d18ch0b0z,d17ch1b0z,d1ch0b1,d21a,d20ch0b0,r51,r44,r36,d18ch0b1,d23ch0b1,r16]
                                ·
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  linarith only [d23ch0b1,d17ch1b0z,r44,r16,d19ch1b0z,r33,r17,d22bz,negz,d20ch1b0,d21a,r36,d0bz,r34,r35,r51,r28,d18ch0b1,r9,r19,d2ch1b0z,r27,r1,d1ch0b1,r5,r18]
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                linarith only [r15,r28,d18ch0b1,d13ch0b0,r22,d19ch1b1,r35,r43,negz,d23ch1b0z,r7,r26,r33,r49,r31,r16,r44,d12b,r27,r50,d17ch1b1,r1,d8ch1b0,r3,d18ch0b0z]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                              linarith only [d17ch1b0z,r21,r1,negz,d18ch1b0z,d3a,d2ch1b1,d19ch0b1,r50,r44,r9,r16,r22,r17,r34,d18ch1b1,d0bz,r8,d2ch1b0z]
                            ·
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              linarith only [r1,r9,d19ch1b1,r28,negz,r16,d17ch1b1,r46,r43,d18ch1b0z,r35,r27,d0bz,r44,r8,r18,r48,r33,r34,d18ch1b1,r15,r50]
                      ·
                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                        linarith only [d11ch0b0,d12ch1b0,d13ch1b0z,r38]
                    ·
                      rcases r37 with r37h0b0 | r37h1b0
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          linarith only [r34,r50,negz,r33,d1ch0b1,r23,r37h0b0,r17,r9,r6,r19,r14,d0bz,r1,r16,d19ch0b1,d2ch1b0z,r27,d4ch0b0]
                        ·
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          linarith only [r16,r23,r6,r35,r13,r33,r34,r19,negz,r1,r50,r17,r9,d19ch1b1,d2ch1b0z,r27,r28,d0bz,d4ch0b0,r18,d1ch0b1,r37h0b0]
                      ·
                        rcases d10c with d10ch0b0 | d10ch1b0
                        ·
                          rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                          ·
                            rcases d14c with d14ch0b0 | d14ch1b0
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases r39 with r39h0b0 | r39h1b0
                                ·
                                  linarith only [r46,r39h0b0,d11ch1b0,d11a,d10ch0b0]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [r6,d0bz,r46,r4,r17,r36,d13ch0b0,d12ch1b0,r23,d2ch1b0z,d22bz,negz,d20ch0b0,r51,r18,r28,d10ch0b0,d4ch0b0,d12a,r14,d23ch0b1,d10b,d21a,r35,r16,r34]
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [d0bz,d21a,d20ch1b0,r5,r17,d10b,r12,r18,r23,r16,d23ch0b1,r28,d13ch0b0,d12ch1b0,negz,d12a,r51,d2ch1b0z,r36,r15,d22bz,r35,r6,d10ch0b0,r14,r34,r46,d4ch0b0]
                                  ·
                                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [r13,r16,d8ch1b0,r26,r27,d2ch1b0z,r34,d19ch0b1,d4ch0b0,d12ch1b0,r23,r29,d10ch0b0,negz,r6,d0bz,r17,d13ch0b0,d23ch1b0z,d10b,r50,d8a,d12a]
                              ·
                                rcases r39 with r39h0b0 | r39h1b0
                                ·
                                  linarith only [r46,d10ch0b0,d11a,r39h0b0,d11ch1b0]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [d10ch0b0,r34,r27,d0bz,r36,d19ch1b1,d19ch1b0z,r28,d12ch1b0,r31,d21a,r35,r50,r26,d2ch1b0z,r17,d20ch0b0,d12a,r24,r16,d13ch0b0,d10b,d8ch1b0,r13,r37h1b0,d5ch0b0,d22bz,negz,d23ch0b1,r51]
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [r24,d23ch0b1,d12ch1b0,r34,negz,d13ch0b0,r36,r51,r16,r13,d5ch0b0,r26,d12a,r27,r12,r15,d21a,d19ch1b0z,r17,r28,d10ch0b0,d10b,r35,d20ch1b0,r31,d2ch1b0z,r5,d8ch1b0,d22bz,d0bz,r37h1b0]
                                  ·
                                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    linarith only [r13,r31,d12ch1b0,d5ch0b0,d2ch1b0z,r34,r24,negz,d19ch1b1,r35,r16,d0bz,d23ch1b0z,d8ch1b0,r37h1b0,r17,r27,r26,d10ch0b0,d19ch1b0z,d10b,d13ch0b0,d12a,r50]
                            ·
                              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                              linarith only [d14ch1b0,d12a,d10ch0b0,d13ch0b0,d2ch1b0z,r46,d14a,d10b]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  linarith only [d23ch0b1,r46,r34,d1ch0b1,d12ch1b0,d19ch0b1,r50,d11ch1b0,r51,d10ch0b0,d0bz,r35,r18,r28,r36,r16,r38,d20ch0b0,negz,r6,r14,d22bz,r33,d21a,r19,r27,d13ch1b0z]
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [d20ch1b0,d10ch0b0,r33,d5ch0b0,d12ch1b0,negz,d1ch0b0,r26,r16,r35,r17,d21a,r34,d1ch0b1,d11ch1b0,r36,r24,r46,r37h1b0,r5,r28,r51,d13ch1b0z,d22bz,r38,d10b,r15,r19,d8ch1b0,r12,r31,d23ch0b1,r27]
                              ·
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r16,r50,d10b,d7ch0b0,r30,d10ch0b0,r34,r6,r38,d2ch1b0z,d4ch0b0,r31,r13,r26,d1ch0b0,r27,r17,d23ch1b0z,r29,d8ch1b0,d11ch1b0,d0bz,r23,d19ch0b1,negz]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [r36,d20ch0b0,r18,d1ch0b0,d23ch0b1,d19ch1b0z,r38,r35,r46,r27,d19ch1b1,r50,d21a,d11ch1b0,r26,d22bz,r51,r31,d8ch1b0,r28,r34,r16,negz,r13,d0bz,r17,r6,d10ch0b0]
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [d11ch1b0,d19ch1b0z,r16,d10ch0b0,r36,r34,r31,r18,r51,d0bz,d21a,r5,d20ch1b0,negz,r2,d8ch1b0,r35,r26,d1ch0b0,r27,r28,d22bz,r13,r38,r17,d23ch0b1]
                              ·
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                linarith only [r13,r34,d11ch1b0,d1ch0b0,d23ch1b0z,d8ch1b0,d19ch1b0z,r50,negz,d0bz,r35,r16,r28,r31,r27,r26,r38,r17,r18,d19ch1b1,d10ch0b0]
                        ·
                          rcases d14c with d14ch0b0 | d14ch1b0
                          ·
                            rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
                            ·
                              rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [negz,d8ch1b0,d23ch0b1,r10,d4ch0b0,d21a,r35,r51,r18,r14,d10ch1b0,r27,r36,r17,r23,r38,r15,r26,d11ch1b0,r6,r12,d8a,d0bz,d22bz,d20ch0b0,d17ch0b0z,r28,r1,r46,r34,r29,r16]
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [d17ch0b0z,r28,r23,r46,r6,r35,d20ch1b0,r16,r12,r27,r51,d0bz,d23ch0b1,r15,r36,r1,d4ch0b0,negz,d1ch0b1,d21a,r34,r18,r19,r33,r9,d22bz,r14,r5]
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [negz,r29,r14,r16,d8a,d13ch0b0,r23,r50,r6,r34,r15,d8ch1b0,r26,d17ch0b0z,r27,r12,r1,d23ch1b0z,d19ch0b1,d12ch1b0,d4ch0b0]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [r28,r38,d22bz,d10ch1b0,d19ch1b0z,r18,r34,r8,r15,r27,r1,d23ch0b1,r46,d17ch0b0z,r51,r16,r6,d21a,r26,d8ch1b0,d20ch0b0,r35,d0bz,r36,negz,d11ch1b0,r12,r31,r4]
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      linarith only [d8ch1b0,r5,d22bz,d10ch1b0,r38,r26,r8,r28,d0bz,r16,r46,r12,d11ch1b0,r1,r36,d21a,r51,negz,r18,d23ch0b1,r34,r31,r27,r15,d20ch1b0,d17ch0b0z,r35,d19ch1b0z]
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    linarith only [r16,d8ch1b0,negz,r19,d23ch1b0z,r34,r18,r35,d11ch1b0,r33,d17ch0b0z,r13,r27,r12,r38,r1,r50,d19ch1b1,r31,d10ch1b0,r26,r28,r15,d1ch0b1,d0bz]
                              ·
                                rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                                ·
                                  have cg372raw : 0 ≤ 2 * ((2 * R) + ((-2:ℤ) * g1) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + u11) + (1) := by linarith only [r11,r14,r15,d11b,r38,d10ch1b0]
                                  have cg372 : 0 ≤ ((2 * R) + ((-2:ℤ) * g1) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + u11) := by clear * - cg372raw; omega
                                  linarith only [r15,d12a,d10ch1b0,d18ch0b1,r44,d11ch1b0,r43,d12ch1b0,d17ch1b1,cg372]
                                ·
                                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                  ·
                                    have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                    have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    linarith only [d17ch1b0z,d19ch0b1,d18ch1b0z,r21,r34,r17,d2ch1b0z,negz,d18ch1b1,r50,r9,r16,d3a,r22,d2ch1b1,r44,r1,r8,d0bz]
                                  ·
                                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                    have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    linarith only [r44,d7ch0b0,r26,r7,d2ch1b0z,negz,r22,r16,d17ch1b0z,r48,r34,d18ch1b1,r27,d10ch1b0,r33,r50,d18ch1b0z,d12ch1b0,r28,r11,r17,d19ch1b1,d11a,r35,d0bz,r15,d11ch1b0,d7b,d12a]
                            ·
                              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [r14,r51,d1ch0b1,r37h1b0,d13ch1b0z,r46,r50,r35,negz,d23ch0b1,r34,r19,d5ch0b0,r36,r28,d20ch0b0,r26,r33,r31,r24,d21a,r27,d19ch0b1,r16,d12ch1b0,d22bz,d8ch1b0]
                                    ·
                                      have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [d21a,d23ch0b1,d20ch1b0,r36,r2,d18ch0b1,r26,r46,r34,r31,d12ch1b0,r28,r37h1b0,r51,r44,d5ch0b0,d13ch1b0z,d22bz,negz,r5,r27,d1ch0b1,r24,d8ch1b0,r33,r35,r19,r16]
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [r27,r44,r34,negz,d18ch0b0z,d23ch1b0z,r16,d18ch0b1,r19,d1ch0b1,d19ch0b1,r50,r33]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [d10ch1b0,r9,r44,r1,r36,r38,d0bz,d23ch0b1,d18ch0b0z,d20ch0b0,r46,d19ch1b0z,r28,d18ch0b1,r51,d22bz,d21a,r35,d11ch1b0,r18,r6,negz]
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      linarith only [d18ch0b1,r24,r44,d5ch0b0,r35,r26,r37h1b0,r16,d1ch0b1,r34,negz,r2,r51,d8ch1b0,d22bz,r28,d21a,r36,r5,d20ch1b0,r27,d19ch1b0z,r33,r19,d23ch0b1,r31]
                                  ·
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    linarith only [r33,r16,r34,r24,r26,r19,r50,d23ch1b0z,r44,r37h1b0,negz,r35,d8ch1b0,d1ch0b1,r27,d5ch0b0,r31,d19ch1b0z,d18ch0b1,d19ch1b1]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  linarith only [d18ch1b0z,d8a,d8ch1b0,negz,d19ch0b1,r19,r37h1b0,r33,d5ch0b0,r24,r50,r29,d12ch1b0,r13,d13ch1b0z,r34,d1ch0b1,r27,r16,r26]
                                ·
                                  have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                  linarith only [r2,r7,d13ch1b0z,d7b,r22,d18ch1b1,r50,r48,d8ch1b0,r35,r16,negz,r44,d18ch1b0z,d12ch1b0,r34,r33,d7ch0b0,d19ch1b1,r28,r29,d8a,r27]
                          ·
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have cg373raw : 0 ≤ 12 * (((-3:ℤ) * R) + ((-1:ℤ) * e2) + fw + ((-1:ℤ) * g) + (3 * g1) + (2 * h) + ((-1:ℤ) * m) + ((-1:ℤ) * o) + th + ((-2:ℤ) * u0) + ((-1:ℤ) * zz)) + (6) := by linarith only [r1,r11,r13,r15,r16,r17,d0a,r19,r33,d12a,d1ch0b0,d2ch1b0z,d12ch1b0,d1ch0b1]
                            have cg373 : 0 ≤ (((-3:ℤ) * R) + ((-1:ℤ) * e2) + fw + ((-1:ℤ) * g) + (3 * g1) + (2 * h) + ((-1:ℤ) * m) + ((-1:ℤ) * o) + th + ((-2:ℤ) * u0) + ((-1:ℤ) * zz)) := by clear * - cg373raw; omega
                            have cg376raw : 0 ≤ 4 * ((-1:ℤ) + ((-3:ℤ) * R) + ((-1:ℤ) * a) + (3 * g1) + (2 * h) + ((-4:ℤ) * m) + u10) + (3) := by linarith only [r1,r13,d10a,d12a,r46,d10ch1b0,d12ch1b0]
                            have cg376 : 0 ≤ ((-1:ℤ) + ((-3:ℤ) * R) + ((-1:ℤ) * a) + (3 * g1) + (2 * h) + ((-4:ℤ) * m) + u10) := by clear * - cg376raw; omega
                            have cg380raw : 0 ≤ 6 * (((-2:ℤ) * R) + ((-1:ℤ) * e2) + fw + (2 * g1) + h + ((-1:ℤ) * m) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (3) := by linarith only [r12,r15,r16,r19,r33,d12a,d12ch1b0,d1ch0b1]
                            have cg380 : 0 ≤ (((-2:ℤ) * R) + ((-1:ℤ) * e2) + fw + (2 * g1) + h + ((-1:ℤ) * m) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg380raw; omega
                            linarith only [d0a,d10ch1b0,cg376,d14a,d5ch0b0,r38,d2ch1b0z,r27,d14ch1b0,r37h1b0,r17,r16,d11ch1b0,d1ch0b0,r14,r24,cg380,r15,cg373]
              ·
                rcases d8c with d8ch0b0 | d8ch1b0
                ·
                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                  ·
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    linarith only [r1,r34,d8b,r26,d0bz,r9,r14,d1ch0b1,r19,d4ch0b0,r23,r33,r50,d2ch1b0z,r29,r16,r46,negz,r17,r6,d19ch0b1,r27,d8ch0b0]
                  ·
                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                    linarith only [d1ch0b1,r13,r27,r34,r17,d7a,d7ch1b0,r50,r33,r35,negz,d8ch0b0,r9,r46,d0bz,d19ch1b1,d2ch1b0z,d8b,r19,r29,r16,r26,r1]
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
                            have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            linarith only [r46,r51,r1,d23ch0b0z,r16,d7a,d21a,r17,negz,r28,d7ch1b0,d1ch0b1,r9,r33,r27,r19,r34,d23ch0b1,d0bz,r26,r36,d4ch0b0,r35,r23,d20ch0b0,d22bz,r14,r6,d2ch1b0z]
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r4,r33,r50,r23,r9,d19ch0b1,d0bz,r1,r19,r6,d4ch0b0,d1ch0b1,r17,r16,d2ch1b0z,d23ch1b0z,negz,r34,r27]
                        ·
                          rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                          ·
                            have cg383raw : 0 ≤ 4 * (a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (2) := by linarith only [r1,r12,r14,r15,r16,r46]
                            have cg383 : 0 ≤ (a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg383raw; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have cg389raw : 0 ≤ 20 * ((-2:ℤ) + ((-18:ℤ) * R) + ((-9:ℤ) * block) + ((-1:ℤ) * e2) + fw + ((-1:ℤ) * g) + (27 * g1) + th + (36 * u19) + ((-1:ℤ) * wp) + ((-98:ℤ) * x) + ((-15:ℤ) * zz)) + (15) := by linarith only [r1,r9,r14,r16,r17,d0bz,r19,r27,r33,r34,negz,d2ch1b0z,d1ch0b1]
                            have cg389 : 0 ≤ ((-2:ℤ) + ((-18:ℤ) * R) + ((-9:ℤ) * block) + ((-1:ℤ) * e2) + fw + ((-1:ℤ) * g) + (27 * g1) + th + (36 * u19) + ((-1:ℤ) * wp) + ((-98:ℤ) * x) + ((-15:ℤ) * zz)) := by clear * - cg389raw; omega
                            have cg392raw : 0 ≤ 20 * (((-1:ℤ) * e2) + fw + o + u0 + ((-1:ℤ) * zz)) + (10) := by linarith only [r9,r14,r16,d0bz,r19,r33,d1ch0b1]
                            have cg392 : 0 ≤ (((-1:ℤ) * e2) + fw + o + u0 + ((-1:ℤ) * zz)) := by clear * - cg392raw; omega
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            linarith only [r16,r23,r51,r34,r28,r26,r1,r19,r15,r5,r6,d7a,d20ch1b0,d2ch1b0z,r9,d4ch0b0,d22bz,d1ch0b1,d7ch1b0,r17,r27,d0bz,cg389,d23ch0b1,r36,cg392,cg383,r33,d21a,r35]
                          ·
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r22,r19,d23ch1b0z,r34,negz,r4,r7,d1ch0b1,d19ch0b1,r2,r16,r27,r33,r50]
                      ·
                        rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                        ·
                          rcases r37 with r37h0b0 | r37h1b0
                          ·
                            have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                            linarith only [d18ch0b0z,r37h0b0]
                          ·
                            rcases d14c with d14ch0b0 | d14ch1b0
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  linarith only [r34,d13ch0b0,d7a,r27,d22bz,negz,r16,r33,r37h1b0,d23ch0b1,d12b,r51,r26,d20ch0b0,r44,d19ch1b0z,d7ch1b0,d21a,d5ch0b0,d1ch0b1,r36,d18ch0b0z,r24,d18ch0b1,r35,r19,r28]
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [r35,r2,r28,r51,r36,d19ch1b0z,d18ch0b1,negz,r34,r16,d5ch0b0,r27,r44,r33,r24,r37h1b0,r19,r5,d7ch1b0,d1ch0b1,d20ch1b0,d7a,d21a,d23ch0b1,d22bz,r26]
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [d18ch0b1,d19ch1b1,r27,d19ch1b0z,r34,r35,r16,d5ch0b0,r26,d7ch1b0,r50,r37h1b0,r44,r19,r33,d23ch1b0z,r24,negz,d1ch0b1,d7a]
                            ·
                              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                              linarith only [d2ch1b0z,d14a,d13ch0b0,r1,d12a,d14ch1b0]
                        ·
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                          have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          linarith only [d4ch0b0,r34,negz,r23,r9,d0bz,d7a,r17,d18ch1b0z,d7ch1b0,d2ch1b0z,r19,r26,r1,r35,r16,r50,r13,r27,d19ch1b1,d1ch0b1,r6,r33]
                    ·
                      rcases d14c with d14ch0b0 | d14ch1b0
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                          ·
                            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                linarith only [r14,d23ch0b1,d2ch1b0z,d22bz,d1ch0b1,r26,r1,r28,r17,d20ch0b0,d7a,r23,d21a,d12ch0b0,r27,d13ch1b0z,r33,r36,negz,r6,d7ch1b0,r35,r46,r19,r16,r34,d4ch0b0,d0bz,d18ch0b0z,r51]
                              ·
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                linarith only [r28,d22bz,r36,d2ch1b0z,r5,r19,r6,r51,negz,d0bz,r26,d12ch0b0,d7a,d13ch1b0z,d4ch0b0,r1,d21a,r23,r33,d1ch0b1,r14,d20ch1b0,r2,r34,r35,r17,r16,r27,d7ch1b0,d23ch0b1]
                            ·
                              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              linarith only [r16,r44,d18ch0b1,d19ch0b1,d23ch1b0z,r50,negz,d18ch0b0z,r33,r19,d1ch0b1,r27,r34]
                          ·
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            linarith only [r17,d2ch1b0z,r27,r6,d7a,d4ch0b0,d9b,d18ch1b1,r34,negz,d19ch0b1,d0bz,d13ch1b0z,d12ch0b0,d7ch1b0,r16,r12,d9ch0b0,r23,r44,d18ch1b0z,r1,r26,r50,r29,r15,r3]
                        ·
                          rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                          ·
                            rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                linarith only [r51,r26,d22bz,d12b,d7ch1b0,d21a,d23ch0b1,d1ch0b0,r15,r34,r28,r14,d18ch0b0z,r12,r3,d7a,r17,r36,d12ch0b0,r35,r1,negz,d20ch0b0,d19ch1b0z,r8,r27,r6,r16]
                              ·
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                linarith only [r51,d22bz,r1,r6,d0bz,r14,r27,d12ch0b0,d7a,d23ch0b1,r26,r5,negz,d4ch0b0,r34,r17,d1ch0b1,d13ch1b0z,d2ch1b0z,d7ch1b0,r28,r33,r15,r46,r35,r36,r23,d20ch1b0,r16,r12,d21a,r19]
                            ·
                              have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r16,d18ch0b1,d12b,r18,r26,r19,r3,d7ch1b0,d1ch0b1,d7a,r34,r50,d23ch1b0z,r12,r27,d19ch1b1,r1,r44,r33,d0bz,r15,r28,negz,r35,d12ch0b0]
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [d0bz,r23,r2,d18ch1b0z,r13,negz,d12ch0b0,r35,r27,r28,r18,r3,r16,r33,d4ch0b0,r50,d19ch1b1,r19,r6,d13ch1b0z,r1,d1ch0b1,r34]
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                          ·
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have cg394raw : 0 ≤ 6 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + (2 * th) + ((-2:ℤ) * u0) + ((-1:ℤ) * zz)) + (3) := by linarith only [r1,r14,r16,r17,d0a,d1ch0b0,d2ch1b0z]
                            have cg394 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + (2 * th) + ((-2:ℤ) * u0) + ((-1:ℤ) * zz)) := by clear * - cg394raw; omega
                            linarith only [d18ch0b1,d1ch0b0,d14ch1b0,r44,d14a,r17,cg394,r16]
                          ·
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [d18ch1b0z,d7a,r29,d4ch0b0,r26,r12,r3,r16,d9ch0b0,r23,d19ch0b1,d14ch1b0,d9b,r15,d1ch0b0,d7ch1b0,r6,d2ch1b0z,r50,r44,d18ch1b1,d14a,r1,r34,negz,r27,r17]
                        ·
                          rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                          ·
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have cg397raw : 0 ≤ 6 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + (2 * th) + ((-2:ℤ) * u0) + ((-1:ℤ) * zz)) + (3) := by linarith only [r1,r14,r16,r17,d0a,d1ch0b0,d2ch1b0z]
                            have cg397 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + (2 * th) + ((-2:ℤ) * u0) + ((-1:ℤ) * zz)) := by clear * - cg397raw; omega
                            linarith only [d18ch0b1,r44,r17,d14a,d14ch1b0,d1ch0b0,cg397,r16]
                          ·
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            linarith only [r13,r6,d19ch1b1,r12,d2ch1b0z,negz,d18ch1b0z,d14ch1b0,r17,r1,r35,r15,r18,d4ch0b0,d1ch0b0,d9b,r34,r50,r23,r3,r29,r16,d14a,d9ch0b0,r28]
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
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                            linarith only [d23ch0b1,r23,r14,d0bz,r1,r33,d7a,r34,d7ch1b0,r28,r6,r17,d21a,d2ch1b0z,d4ch0b0,r26,negz,d22bz,r9,r19,d1ch0b1,r46,d23ch0b0z,r36,d20ch0b0,r35,r27,r51,r16]
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have cg400raw : 0 ≤ 2 * (((-1:ℤ) * e2) + o + u0 + ((-1:ℤ) * zz)) + (1) := by linarith only [r2,r9,r14,r16,d0bz]
                            have cg400 : 0 ≤ (((-1:ℤ) * e2) + o + u0 + ((-1:ℤ) * zz)) := by clear * - cg400raw; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            linarith only [r11,r28,r5,r9,d7ch1b0,cg400,d4ch0b0,r36,r17,r26,r19,d12a,r6,negz,r33,d20ch1b0,r16,d0bz,d12ch1b0,d21a,d22bz,r15,r35,r23,d1ch0b1,r34,d23ch0b1,r51,d7a,r27,d2ch1b0z,r1]
                        ·
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                          have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          linarith only [d4ch0b0,r33,r6,r50,d19ch0b1,r1,d0bz,d23ch1b0z,r23,r19,d2ch1b0z,r34,r4,r27,r9,r17,negz,d1ch0b1,r16]
                      ·
                        rcases r37 with r37h0b0 | r37h1b0
                        ·
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          linarith only [d0bz,r35,r23,r13,negz,r9,r6,r1,r17,r33,d4ch0b0,r19,r16,r18,r27,r28,d19ch1b1,d2ch1b0z,r34,d1ch0b1,r50,r37h0b0]
                        ·
                          rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                          ·
                            rcases d14c with d14ch0b0 | d14ch1b0
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d19ch1b0z,d20ch0b0,r34,r51,d7a,d7ch1b0,r26,d19ch1b1,r33,d23ch0b1,r16,r24,d22bz,r37h1b0,d21a,r28,d12ch1b0,r50,d18ch0b1,r27,d13ch0b0,d5ch0b0,r44,negz,r35,r19,r36,d1ch0b1]
                                ·
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r2,r34,r36,r27,d21a,r51,r35,r28,r16,d22bz,d18ch0b1,r5,d23ch0b1,r19,r9,d0bz,d19ch1b0z,r18,r33,d1ch0b1,d20ch1b0,r44,negz]
                              ·
                                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                linarith only [d19ch1b0z,d5ch0b0,negz,r33,d19ch1b1,r24,r19,r16,d7a,r35,r26,d18ch0b1,r37h1b0,r44,r27,r34,d23ch1b0z,d1ch0b1,d7ch1b0,r50]
                            ·
                              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                              linarith only [d13ch0b0,d14ch1b0,d2ch1b0z,d14a,d12a,r1]
                          ·
                            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [d19ch1b1,r1,d2ch1b0z,r13,r16,d0bz,d18ch1b0z,d1ch0b1,r19,r34,r50,r18,r6,d4ch0b0,r23,negz,r17,r35,r27,r9,r33,r28]
                    ·
                      rcases d11c with d11ch0b0 | d11ch1b0
                      ·
                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                        linarith only [d11ch0b0,r38,d13ch1b0z,d12ch1b0]
                      ·
                        rcases d10c with d10ch0b0 | d10ch1b0
                        ·
                          rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                          ·
                            rcases d14c with d14ch0b0 | d14ch1b0
                            ·
                              rcases r39 with r39h0b0 | r39h1b0
                              ·
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                linarith only [d11ch1b0,d12ch1b0,r38,d13ch1b0z,r46,r39h0b0,d10ch0b0]
                              ·
                                rcases r37 with r37h0b0 | r37h1b0
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [r15,d12a,d12ch1b0,d17ch0b0z,r13,d10b,d7a,d7ch1b0,r12,r23,d10ch0b0,r26,d9ch0b0,r37h0b0,d9b,r29,d4ch0b0,r6,r27]
                                ·
                                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        linarith only [r38,r50,r36,d17ch0b0z,r23,d10ch0b0,r15,d22bz,d1ch0b1,d4ch0b0,d21a,negz,r33,r1,r28,r27,r14,r16,r6,r51,r12,d19ch0b1,d11ch1b0,r18,r35,d23ch0b1,r46,r19,r34,d0bz,d20ch0b0]
                                      ·
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [r23,r14,r15,r46,r34,r27,d23ch1b0z,d4ch0b0,d17ch0b0z,r33,d1ch0b1,d19ch0b1,r19,r1,r6,negz,r16,r50,r12]
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        linarith only [d4ch0b0,negz,r34,r46,d0bz,r5,d11ch1b0,d17ch0b0z,r18,r15,r19,r33,d22bz,r14,r51,d1ch0b1,r38,r27,r1,d20ch1b0,r12,d10ch0b0,r28,r16,r6,d23ch0b1,r23,d21a,r35,r36]
                                      ·
                                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        linarith only [r46,r1,r23,r50,d1ch0b1,r19,r16,d17ch0b0z,r12,negz,r15,r33,r34,r6,d4ch0b0,d23ch1b0z,r27,d19ch0b1,r14]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      rcases d20c with d20ch0b0 | d20ch1b0
                                      ·
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [r38,r46,d7ch1b0,d1ch0b0,r28,d19ch1b1,r16,d21a,r13,r50,r27,d22bz,d20ch0b0,r23,d4ch0b0,r51,r17,d10ch0b0,r36,d23ch0b1,d11ch1b0,r35,r6,r26,r34,d19ch1b0z,negz,d7a]
                                      ·
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                        linarith only [r46,r15,r51,r36,r35,d23ch0b1,d21a,r19,d7a,r5,d1ch0b1,negz,d19ch1b0z,r16,d7ch1b0,d22bz,d20ch1b0,r28,r26,r34,d17ch0b0z,r12,r7,r1,r27,r22,r33]
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [r37h1b0,r50,d19ch1b1,r46,d7a,d1ch0b1,r19,r26,r16,d5ch0b0,r13,d17ch0b0z,r34,r1,d23ch1b0z,r24,r35,negz,r12,d7ch1b0,r33,r27,r15]
                            ·
                              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                              have cg405raw : 0 ≤ 2 * ((-1:ℤ) + ((-2:ℤ) * R) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (2 * g1) + ((-1:ℤ) * m) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * zz)) + (1) := by linarith only [r16,r17,d0a,d12a,d14a,r46,d14ch1b0,d1ch0b0,d2ch1b0z,d12ch1b0]
                              have cg405 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * R) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (2 * g1) + ((-1:ℤ) * m) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * zz)) := by clear * - cg405raw; omega
                              linarith only [cg405,d10ch0b0,d0a,r38,r17,d1ch0b0,r16,d11ch1b0,d14a,d14ch1b0]
                          ·
                            rcases r37 with r37h0b0 | r37h1b0
                            ·
                              linarith only [d12a,r43,r29,d7ch1b0,r8,d7a,d17ch1b1,r15,r27,r26,r37h0b0,d10ch0b0,r13,d9b,d10b,d12ch1b0,r3,d9ch0b0]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                linarith only [r17,d9ch0b0,r11,d0bz,r27,d12a,r16,d2ch1b0z,d10ch0b0,d12ch1b0,d10b,r34,r8,r15,r26,r14,r35,d17ch1b0z,d19ch0b0,r32]
                              ·
                                rcases r39 with r39h0b0 | r39h1b0
                                ·
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [r15,d10b,r39h0b0,d2ch1b0z,r17,r11,d17ch1b0z,d10ch0b0,d0bz]
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [r11,r19,d10b,d1ch0b0,r34,d17ch1b0z,d21a,r28,d23ch0b1,d0bz,r6,r15,r17,r36,r27,d2ch1b0z,d10ch0b0,d22bz,r33,r51,r18,r26,d7ch1b0,r16,r30,negz,r29,r14,d1ch0b1,r35,d20ch0b0,r8]
                                    ·
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      linarith only [d23ch1b0z,r19,d7ch1b0,r27,r35,d10ch0b0,r34,d0bz,d10b,negz,r26,d5ch0b0,r13,d19ch1b1,d17ch1b0z,r37h1b0,r33,r15,d1ch0b1,r50,d7a,r24,r16,d2ch1b0z,r11,r17,d1ch0b0]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                      linarith only [r51,d1ch0b0,r16,d22bz,d1ch0b1,r35,r19,r17,r5,r14,d0bz,r15,negz,d21a,d10ch0b0,r28,r11,d2ch1b0z,r18,d20ch1b0,r27,d17ch1b0z,r33,d23ch0b1,r36,d10b,r34,r8]
                                    ·
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                      linarith only [d2ch1b0z,r16,r37h1b0,d10ch0b0,d23ch1b0z,r35,r19,d0bz,negz,d1ch0b0,r33,r34,r27,d7ch1b0,r11,d19ch1b1,r17,r24,r26,d10b,d17ch1b0z,d5ch0b0,r13,r50,d1ch0b1,d7a,r15]
                        ·
                          rcases r37 with r37h0b0 | r37h1b0
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r16,d13ch1b0z,d11ch1b0,r26,r29,d19ch0b1,d9b,r27,r37h0b0,d10ch1b0,r1,d9ch0b0,r50,d7a,r17,d12ch1b0,d2ch1b0z,d1ch0b1,d0bz,r13,negz,r38,r19,r33,r34,d7ch1b0]
                            ·
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                              linarith only [negz,d12ch1b0,r1,r34,r16,r7,r32,r23,r15,r22,r48,r6,r28,r35,d4ch0b0,r50,r33,d9b,d13ch1b0z,r26,r12,r27,d9ch0b0,r29,r37h0b0,d19ch1b1]
                          ·
                            rcases d14c with d14ch0b0 | d14ch1b0
                            ·
                              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                              ·
                                rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                                ·
                                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      rcases d20c with d20ch0b0 | d20ch1b0
                                      ·
                                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        linarith only [d23ch0b1,r23,d20ch0b0,d10ch1b0,d10a,d17ch0b0z,r6,r35,r38,r51,d11ch1b0,r15,r34,r12,d4ch0b0,r18,r36,r50,d0bz,d19ch0b1,negz,d22bz,r14,r16,d21a,r28,r1,r2]
                                      ·
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                        linarith only [r34,d10a,r51,d23ch0b1,d19ch0b0,d11ch1b0,r2,r16,negz,r1,r18,d0bz,r5,d22bz,r23,r12,r36,r14,r6,d21a,d4ch0b0,r38,d10ch1b0,d20ch1b0,d17ch0b0z,r15]
                                    ·
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [d18ch0b0z,negz,d23ch1b0z,r19,d19ch0b1,r34,r27,r44,d1ch0b1,d18ch0b1,r33,r16,r50]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      rcases d20c with d20ch0b0 | d20ch1b0
                                      ·
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        linarith only [d7a,r28,r34,r27,negz,r38,r51,r36,d23ch0b1,d10ch1b0,r35,d19ch1b0z,d7ch1b0,r37h1b0,r26,r33,r44,r50,d20ch0b0,d1ch0b1,d18ch0b1,d5ch0b0,r1,d22bz,d21a,d19ch1b1,r24,d10a,r16,r19,d11ch1b0]
                                      ·
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        linarith only [r28,r24,negz,r19,d19ch1b0z,d10a,d7ch1b0,d1ch0b1,d20ch1b0,d7a,r26,d23ch0b1,r35,r16,r27,r1,r33,r5,d10ch1b0,r12,d18ch0b1,r51,d22bz,r37h1b0,d11ch1b0,r34,r44,d5ch0b0,r36,r15,r38,d21a]
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [d11ch1b0,d17ch0b0z,r38,r12,r50,r34,r33,d7a,r19,r26,r44,r1,d1ch0b1,d7ch1b0,d18ch0b1,r15,d5ch0b0,r37h1b0,d19ch1b1,negz,r16,r35,d19ch1b0z,d10ch1b0,d23ch1b0z,r24,d10a]
                                ·
                                  have cg406raw : 0 ≤ 2 * (((-2:ℤ) * R) + (2 * g1) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * zz)) + (1) := by linarith only [r11,r14,r15,d12a,d12ch1b0]
                                  have cg406 : 0 ≤ (((-2:ℤ) * R) + (2 * g1) + h + ((-1:ℤ) * m) + ((-1:ℤ) * o) + ((-1:ℤ) * zz)) := by clear * - cg406raw; omega
                                  linarith only [r15,d11ch1b0,r44,r38,d18ch0b1,r43,d17ch1b1,cg406,d10ch1b0]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                  linarith only [d19ch0b1,d9b,r34,r24,r26,r29,d12ch1b0,d9ch0b0,d13ch1b0z,negz,r33,d18ch1b0z,r27,d7ch1b0,d7a,r50,r19,d1ch0b1,r13,r16,d5ch0b0,r37h1b0]
                                ·
                                  have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r27,d19ch1b1,r34,r29,d13ch1b0z,r16,r50,r28,d18ch1b0z,r2,r35,d9ch0b0,d9b,r44,r22,d12ch1b0,r33,r7,negz,r48,d18ch1b1]
                            ·
                              have cg413raw : 0 ≤ 2 * ((2 * R) + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-2:ℤ) * g1) + h + k + ((-1:ℤ) * kr) + ((-3:ℤ) * m) + ((-1:ℤ) * o) + th + ((-1:ℤ) * u0) + u11 + ((-1:ℤ) * yy)) + (1) := by linarith only [r1,r12,r15,r16,r17,r18,r28,d10a,r38,r46,d1ch0b0,d11ch1b0]
                              have cg413 : 0 ≤ ((2 * R) + a + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-2:ℤ) * g1) + h + k + ((-1:ℤ) * kr) + ((-3:ℤ) * m) + ((-1:ℤ) * o) + th + ((-1:ℤ) * u0) + u11 + ((-1:ℤ) * yy)) := by clear * - cg413raw; omega
                              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                              have cg416raw : 0 ≤ 24 * (((-2:ℤ) * e2) + ((-1:ℤ) * g) + (2 * h) + k + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + ((-1:ℤ) * o) + th + ((-3:ℤ) * u0) + u11 + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (21) := by linarith only [r1,r12,r15,r16,r17,d0a,r18,r28,r38,d12a,d1ch0b0,d2ch1b0z,d12ch1b0,cg413]
                              have cg416 : 0 ≤ (((-2:ℤ) * e2) + ((-1:ℤ) * g) + (2 * h) + k + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + ((-1:ℤ) * o) + th + ((-3:ℤ) * u0) + u11 + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg416raw; omega
                              linarith only [r37h1b0,r27,d10ch1b0,r11,r16,cg416,r32,d12ch1b0,d9ch0b0,r13,d11ch1b0,d14a,r26,r17,d14ch1b0,d5ch0b0,r15,d1ch0b0,r24,d12a,r28,d2ch1b0z]
          ·
            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
            ·
              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              linarith only [d4ch0b0,r5,d19ch0b1,r1,d2ch1b0z,d5a,r50,r17,d0bz,negz,r27,r2,r23,d5ch1b0,d1ch0b1,r6,r19,r34,r9,r14,r16,r33]
            ·
              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              linarith only [r28,d19ch1b0z,r50,r27,r9,d19ch1b1,r34,r5,negz,r35,r2,r48,d5a,r33,r16,r18,r13,d0bz,d5ch1b0]
        ·
          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
          ·
            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
            have cg424raw : 0 ≤ 148 * ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-3:ℤ) * e2) + fw + g1 + o + ((-3:ℤ) * wp) + ((-1:ℤ) * x) + ((-1:ℤ) * zz)) + (146) := by linarith only [r2,r5,r7,r16,r19,r22,r23,r27,r33,r34,r50,negz,d4ch1b0,d19ch0b1,d1ch0b1]
            have cg424 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-3:ℤ) * e2) + fw + g1 + o + ((-3:ℤ) * wp) + ((-1:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg424raw; omega
            linarith only [r14,r16,r2,cg424,r34,r22,r7,r27]
          ·
            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
            linarith only [r18,d4ch1b0,d0bz,negz,r49,r28,r35,d19ch1b0z,r2,r16,r33,r34,r9,r23,r13,r50,d19ch1b1,r27,r5]
      ·
        rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
        ·
          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
          have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
          linarith only [d13ch0b0,d1ch1b0z,d0bz,r1,d12a,d2ch1b0z]
        ·
          rcases d4c with d4ch0b0 | d4ch1b0
          ·
            rcases r39 with r39h0b0 | r39h1b0
            ·
              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
              linarith only [r39h0b0,r1,d1ch1b0z,d0bz,d2ch1b0z]
            ·
              rcases d7c with d7ch0b0 | d7ch1b0
              ·
                rcases d5c with d5ch0b0 | d5ch1b0
                ·
                  rcases d6c with d6ch0b0 | d6ch1b0
                  ·
                    rcases d8c with d8ch0b0 | d8ch1b0
                    ·
                      rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                      ·
                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                        linarith only [d4ch0b0,d7ch0b0,d19ch0b1,r16,r26,negz,d2ch1b0z,r50,d0bz,d7b,r34,d1ch1b1,d1ch1b0z,r1,r6,r23,r29,r33,r14,r46,r31,d8ch0b0,r19,r17,r27]
                      ·
                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                        linarith only [r16,r46,r29,d7ch0b0,negz,r28,r35,r26,r17,d8ch0b0,r33,r27,r1,d1ch1b1,r13,r31,d0bz,d7b,r19,r34,r18,r50,d2ch1b0z,d19ch1b1]
                    ·
                      rcases r20 with r20h0b0 | r20h1b0
                      ·
                        rcases d14c with d14ch0b0 | d14ch1b0
                        ·
                          rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                          ·
                            rcases r37 with r37h0b0 | r37h1b0
                            ·
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              linarith only [d18ch0b0z,r37h0b0]
                            ·
                              rcases d12c with d12ch0b0 | d12ch1b0
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [r35,r51,d22bz,d12ch0b0,d21a,d20ch0b0,r23,r36,r16,d23ch0b1,d19ch0b0,d4ch0b0,d7ch0b0,r6,r39h1b0,r34,d0bz,d1ch1b0z,r28,negz,d7b,r20h0b0,d13ch1b1,r26,d19ch0b1,r50,r1,r14,r27,r17]
                                    ·
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [r16,d18ch0b0z,r21,r1,negz,d18ch0b1,r15,r12,d0bz,d12b,r8,r17,r50,d3a,d12ch0b0,r34,r22,r44,d2ch1b1,d19ch0b1,d23ch1b0z]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [d0bz,d1ch1b0z,r23,d21a,d12ch0b0,r26,r15,d23ch0b1,r14,d13ch1b1,r34,d4ch0b0,r6,r27,d7b,r5,negz,r35,d22bz,r20h0b0,r51,d20ch1b0,r17,r12,d19ch0b0,r28,d7ch0b0,r36,r16,r39h1b0,r1]
                                    ·
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [r16,d3a,r22,d5ch0b0,d18ch0b0z,r34,r27,negz,r17,d23ch1b0z,r50,d0bz,r44,d1ch1b1,r37h1b0,r1,r24,r19,d18ch0b1,d19ch0b1,r21,d2ch1b1,r33]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [d4ch0b0,d23ch0b1,d22bz,d12b,r1,negz,r36,d21a,r51,r50,d1ch1b1,r19,r17,d12ch0b0,r18,r14,d1ch1b0z,r34,r35,r20h0b0,r28,d19ch1b1,r23,r16,d0bz,r33,r27,d20ch0b0,r6]
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [d0bz,r28,d1ch1b0z,r18,r14,r6,r34,r19,d20ch1b0,r35,r20h0b0,d23ch0b1,negz,d22bz,r12,r1,d12b,r17,r51,r15,d1ch1b1,r36,r33,r27,d4ch0b0,r5,r16,r23,d12ch0b0,d21a]
                                  ·
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    linarith only [r16,r19,d19ch1b1,d1ch1b0z,r35,r18,r17,r44,r28,d23ch1b0z,d18ch0b1,negz,d1ch1b1,r34,r33,r50,r27,r24,d5ch0b0,d0bz,r37h1b0]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  linarith only [d7ch0b0,d7b,d0bz,d12ch1b0,d2ch1b0z,r35,d12a,d1ch1b0z,r20h0b0,r16,r26,r34,r27,r6,r14,d4ch0b0,r23,d19ch0b0,r46]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      linarith only [negz,r28,r27,r2,d23ch0b1,d19ch1b1,d7ch0b0,r18,r22,r36,r50,r26,r46,d0bz,r35,r17,d20ch0b0,r6,r20h0b0,r16,r7,d22bz,r34,d21a,r14,d7b,r51,d1ch1b0z]
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [r5,r27,r36,negz,d20ch1b0,r16,r17,d4ch0b0,r6,r14,d1ch1b0z,r18,r20h0b0,r28,r2,r34,r35,d7b,d23ch0b1,d22bz,r26,r23,r51,d0bz,d7ch0b0,d21a]
                                  ·
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [r18,r35,r44,d1ch1b0z,d0bz,r17,d19ch1b1,d5ch0b0,r37h1b0,r16,r28,d1ch1b1,r24,negz,r50,r33,r27,d23ch1b0z,r19,r34,d18ch0b1]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r34,d18ch1b0z,r26,d19ch0b1,r6,r20h0b0,r23,r3,d0bz,r27,r1,d8ch1b0,r44,d4ch0b0,r12,r29,d18ch1b1,r17,r50,d1ch1b0z,negz,d8a,r16,r15]
                            ·
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              linarith only [r17,r35,r20h0b0,r23,r6,negz,r50,d18ch1b0z,r28,r34,d1ch1b0z,r13,r18,r29,d8a,r3,r1,d4ch0b0,d8ch1b0,r16,d19ch1b1,r27,r15,r12,r26,d0bz]
                        ·
                          rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                          ·
                            rcases r37 with r37h0b0 | r37h1b0
                            ·
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              linarith only [d18ch0b0z,r37h0b0]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d12c with d12ch0b0 | d12ch1b0
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [negz,r27,r51,r39h1b0,d22bz,d4ch0b0,r17,d7b,d12ch0b0,r50,d7ch0b0,d19ch0b1,r1,d1ch1b0z,r34,d0bz,d20ch0b0,r14,d13ch1b1,d19ch0b0,r23,r20h0b0,r16,r35,r36,d21a,d23ch0b1,r26,r28,r6]
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      linarith only [r6,d22bz,r28,d7ch0b0,r16,d0bz,d23ch0b1,d21a,r36,d13ch1b1,d12ch0b0,d20ch1b0,d19ch0b0,r14,d7b,r20h0b0,d4ch0b0,negz,r5,r12,r35,r15,r1,r34,r26,r51,r17,r27,r23,d1ch1b0z,r39h1b0]
                                  ·
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r16,d23ch1b0z,d0bz,r27,r50,r19,d18ch0b1,d1ch1b1,r33,r12,r44,d18ch0b0z,r20h0b0,r1,r34,r8,d14ch1b0,negz,r15,d19ch0b1,r40]
                                ·
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [d12ch1b0,d1ch1b0z,r14,d4ch0b0,d7ch0b0,r34,r26,r16,r20h0b0,d2ch1b0z,r6,d7b,r23,d0bz,d19ch0b0,r35,d12a,r27,r46]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    linarith only [r23,r33,r50,d22bz,r27,r20h0b0,d23ch0b1,d19ch1b1,d1ch1b1,r17,r6,r19,d4ch0b0,r35,r46,r36,d1ch1b0z,r51,d20ch0b0,r18,r34,r14,negz,d21a,r16,d0bz,r28]
                                  ·
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    linarith only [r6,r18,d1ch1b0z,r35,r34,r20h0b0,d20ch1b0,r2,r27,r28,r16,r17,r33,r14,d22bz,r5,negz,r51,r19,d23ch0b1,r36,d0bz,d4ch0b0,d1ch1b1,d21a,r23]
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d1ch1b1,r37h1b0,r17,r18,r44,d0bz,d18ch0b1,r28,d1ch1b0z,r33,d23ch1b0z,r34,r19,d5ch0b0,r24,d19ch1b1,r16,r50,r27,negz,r35]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              linarith only [r44,d19ch0b1,d4ch0b0,r27,d8ch1b0,r1,r23,r12,r50,d8a,d18ch1b0z,r29,r20h0b0,negz,r6,d1ch1b0z,d18ch1b1,d0bz,r26,r34,r15,r17,r3,r16]
                            ·
                              have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              linarith only [d8ch1b0,d18ch1b0z,r13,r17,r3,r12,r26,d0bz,negz,r1,r15,r35,d4ch0b0,r6,r16,d19ch1b1,r20h0b0,d1ch1b0z,r29,r50,d8a,r34,r23,r18,r28,r27]
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          linarith only [r27,r50,r14,d7b,r17,negz,r18,r16,r23,r20h1b0,d8a,r28,r6,d1ch1b0z,d0bz,d7ch0b0,d19ch0b1,r29,d4ch0b0,d8ch1b0,r34,r26,r46]
                        ·
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                          linarith only [r35,r28,r34,r23,d19ch1b1,r26,d8ch1b0,r16,r33,negz,r46,r50,d4ch0b0,d8a,d1ch1b0z,d7ch0b0,r20h1b0,r14,r29,r17,d7b,r6,r48,r27]
                  ·
                    rcases d8c with d8ch0b0 | d8ch1b0
                    ·
                      rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                      ·
                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                        linarith only [d7b,d7ch0b0,r14,r6,d2ch1b0z,r27,r33,r29,r16,r1,r34,d19ch0b1,r23,negz,r46,r17,d0bz,r31,d4ch0b0,d1ch1b1,d8ch0b0,r50,d1ch1b0z,r19,r26]
                      ·
                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        linarith only [r27,r18,d1ch1b1,d2ch1b0z,r50,r19,r13,r31,r33,r29,r17,r35,d0bz,r28,r1,r26,d8ch0b0,d19ch1b1,r16,negz,d7ch0b0,d7b,r34,r46]
                    ·
                      rcases r20 with r20h0b0 | r20h1b0
                      ·
                        rcases d14c with d14ch0b0 | d14ch1b0
                        ·
                          rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                          ·
                            rcases d12c with d12ch0b0 | d12ch1b0
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [r14,r36,r6,r26,d7ch0b0,negz,d1ch1b0z,r16,r1,d0bz,r23,d13ch1b1,r50,r51,r28,d20ch0b0,d7b,r35,r34,r20h0b0,d22bz,d4ch0b0,r39h1b0,d19ch0b1,d19ch0b0,r27,d12ch0b0,d23ch0b1,d21a,r17]
                                  ·
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    linarith only [r34,d4ch0b0,r26,r14,r5,d7b,r20h0b0,d0bz,d21a,d7ch0b0,r27,r12,r1,d23ch0b1,r6,r51,d13ch1b1,d19ch0b0,d20ch1b0,negz,r28,r39h1b0,r17,d22bz,r16,r35,r23,r36,r15,d12ch0b0,d1ch1b0z]
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  linarith only [r21,r22,r33,negz,r44,r34,d3a,r50,d0bz,r19,d23ch1b0z,r20h0b0,d18ch0b0z,r17,r16,r27,r1,d18ch0b1,d2ch1b1,d1ch1b1,d19ch0b1]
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
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [r20h0b0,r28,d1ch1b0z,d22bz,r27,d12b,r16,d1ch1b1,r19,r1,d4ch0b0,d19ch1b1,r51,d23ch0b1,r6,negz,r35,r34,d0bz,d20ch0b0,r50,r33,r23,r14,r18,r17,d21a,r36,d12ch0b0]
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      linarith only [r35,d4ch0b0,r6,r51,r18,r20h0b0,d0bz,d23ch0b1,r19,r5,r36,d1ch1b1,d22bz,r17,d21a,r27,r1,negz,d1ch1b0z,d12b,d12ch0b0,r16,r14,r12,r34,r15,d20ch1b0,r28,r33,r23]
                                  ·
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [d5ch0b0,d0bz,r35,r50,r44,r27,r19,r28,r18,d1ch1b1,negz,r33,d18ch0b1,d19ch1b1,d1ch1b0z,r37h1b0,r16,d23ch1b0z,r24,r17,r34]
                            ·
                              rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [r6,d7b,d12ch1b0,r34,d19ch0b0,d2ch1b0z,d4ch0b0,d1ch1b0z,r35,r23,d12a,r20h0b0,r26,d0bz,r14,r46,r27,d7ch0b0,r16]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [r14,r6,r19,d1ch1b0z,r20h0b0,negz,d22bz,r17,r33,r35,d20ch0b0,r16,d1ch1b1,r18,r23,r51,d0bz,d4ch0b0,r27,r36,d21a,r28,r46,d23ch0b1,r34,d19ch1b1,r50]
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [r17,d22bz,d4ch0b0,r5,r33,r35,d1ch1b0z,r20h0b0,r27,r36,r18,r14,r15,r34,d21a,r19,r16,r51,d1ch1b1,negz,d20ch1b0,r46,d23ch0b1,r23,r12,r1,r6,d0bz,r28]
                                  ·
                                    rcases r37 with r37h0b0 | r37h1b0
                                    ·
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      linarith only [d18ch0b0z,r37h0b0]
                                    ·
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [r24,r37h1b0,d18ch0b1,r28,d5ch0b0,d1ch1b1,r27,d1ch1b0z,r35,r50,r17,d0bz,r16,r44,r34,r33,negz,r18,d23ch1b0z,d19ch1b1,r19]
                              ·
                                rcases r37 with r37h0b0 | r37h1b0
                                ·
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  linarith only [r37h0b0,d18ch0b0z]
                                ·
                                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                  ·
                                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                    linarith only [d12ch1b0,d2ch1b0z,d5ch0b0,r24,r26,d1ch1b1,r27,d0bz,r37h1b0,r33,r19,d19ch0b0,r15,r16,r34,r35,d7b,d17ch1b0z,r17,r11,d7ch0b0,d12a]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      rcases d20c with d20ch0b0 | d20ch1b0
                                      ·
                                        have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        linarith only [r18,d5ch0b0,r19,d18ch0b0z,r34,r17,r37h1b0,r15,d18ch0b1,r27,r33,negz,r11,d23ch0b1,r28,d12ch1b0,r35,r51,d22bz,r16,d21a,d1ch1b1,r36,d2ch1b0z,d17ch1b0z,d0bz,r44,d12a,r24,d20ch0b0,r20h0b0]
                                      ·
                                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        linarith only [r44,r15,r19,d5ch0b0,d2ch1b0z,d12ch1b0,r5,negz,r37h1b0,r17,d21a,r18,d1ch1b1,r34,d17ch1b0z,d18ch0b1,r24,r51,r33,d12a,r27,r36,d0bz,r35,r16,d20ch1b0,d23ch0b1,r11,r20h0b0,r28,d22bz]
                                    ·
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [d12a,r26,r44,r31,d18ch0b1,d8ch1b0,r28,r27,d23ch1b0z,r11,r17,d5ch0b0,r19,r37h1b0,negz,r34,r33,r15,d17ch1b0z,d2ch1b0z,r50,r18,d12ch1b0,r35,d1ch1b1,r24,r16,d19ch1b1,d0bz]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                              linarith only [r23,d8ch1b0,r29,r12,r20h0b0,d4ch0b0,d1ch1b0z,d0bz,r34,r1,d8a,r50,r15,r3,d19ch0b1,r27,negz,d18ch1b0z,r16,r26,r17,r44,d18ch1b1,r6]
                            ·
                              have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [d4ch0b0,r29,d19ch1b1,r1,d18ch1b0z,r17,r6,r23,r18,d1ch1b0z,r50,d0bz,d8ch1b0,r28,r35,r12,negz,r27,r16,d8a,r13,r3,r20h0b0,r26,r34,r15]
                        ·
                          rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                          ·
                            rcases r37 with r37h0b0 | r37h1b0
                            ·
                              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                              linarith only [d18ch0b0z,r37h0b0]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d12c with d12ch0b0 | d12ch1b0
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [r26,r6,r50,d7ch0b0,r34,r36,r28,d22bz,negz,r1,d21a,r27,d13ch1b1,r17,d4ch0b0,d12ch0b0,d20ch0b0,r23,d1ch1b0z,d19ch0b1,r16,d19ch0b0,r39h1b0,d7b,r51,d0bz,r35,r14,r20h0b0,d23ch0b1]
                                    ·
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [d7ch0b0,d4ch0b0,r14,r16,d1ch1b0z,r27,d21a,r36,d0bz,d19ch0b0,d20ch1b0,d22bz,r34,r17,d12ch0b0,r39h1b0,r26,negz,r20h0b0,r5,r28,d13ch1b1,r12,d23ch0b1,r15,r1,d7b,r23,r35,r6,r51]
                                  ·
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [r33,r19,r34,r40,r20h0b0,d19ch0b1,r15,r16,d0bz,d18ch0b0z,r27,negz,r44,d14ch1b0,r50,d23ch1b0z,r1,r12,d18ch0b1,d1ch1b1,r8]
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  linarith only [d0bz,r27,r26,d2ch1b0z,r46,d7b,d7ch0b0,r23,d4ch0b0,d12a,r35,r6,d1ch1b0z,r16,r34,d19ch0b0,r20h0b0,r14,d12ch1b0]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r33,r18,r16,d22bz,r51,d23ch0b1,r14,r50,r36,d19ch1b1,r27,r17,d1ch1b0z,d0bz,r46,d21a,r28,d1ch1b1,r35,r19,r23,negz,r34,d4ch0b0,d20ch0b0,r6,r20h0b0]
                                  ·
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d21a,d0bz,r27,r20h0b0,d4ch0b0,d22bz,d23ch0b1,d1ch1b0z,d1ch1b1,r35,r14,r17,r18,r51,r5,r16,r6,negz,r28,r34,r19,r36,d20ch1b0,r23,r2,r33]
                                ·
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r37h1b0,r24,r44,r19,d19ch1b1,r50,d18ch0b1,r33,d5ch0b0,r27,d1ch1b0z,r17,d1ch1b1,r16,d0bz,d23ch1b0z,r28,r18,r34,negz,r35]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              linarith only [d18ch1b0z,d8a,r16,r23,r12,r6,d1ch1b0z,r1,d8ch1b0,r29,d18ch1b1,r27,r15,r44,d19ch0b1,r3,r17,d4ch0b0,r26,r34,negz,r20h0b0,d0bz,r50]
                            ·
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              linarith only [r50,r28,negz,r13,r27,r23,r17,r3,d4ch0b0,d18ch1b0z,r15,d8ch1b0,r34,r16,r1,r6,r35,r18,d1ch1b0z,r29,r26,d0bz,r20h0b0,d19ch1b1,d8a,r12]
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          linarith only [r50,r27,d4ch0b0,d7ch0b0,r17,d19ch0b1,d1ch1b0z,negz,r16,r29,r28,r18,d7b,r6,r14,r20h1b0,r26,d0bz,d8a,r34,d8ch1b0,r46,r23]
                        ·
                          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          linarith only [r33,r35,r50,r28,r20h1b0,d8a,r34,d8ch1b0,r26,r46,r27,d4ch0b0,r29,r16,r23,d7ch0b0,r48,d1ch1b0z,r17,d19ch1b1,r14,d7b,negz,r6]
                ·
                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                  ·
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                    linarith only [d0bz,d4ch0b0,d19ch0b1,r50,d5ch1b0,negz,r14,r2,r16,r23,r17,d2ch1b0z,r27,r19,d1ch1b0z,d1ch1b1,r5,d5a,r34,r1,r33,r6]
                  ·
                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    linarith only [r27,d1ch1b1,r50,r19,r34,r1,d5a,r28,d1ch1b0z,d19ch1b1,negz,d5ch1b0,r35,r2,r18,d2ch1b0z,r16,d0bz,r5,r13,r33]
              ·
                rcases r20 with r20h0b0 | r20h1b0
                ·
                  rcases d11c with d11ch0b0 | d11ch1b0
                  ·
                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    linarith only [r15,d1ch1b0z,d11ch0b0,r17,d0bz,d11b,r12,d10a,r20h0b0,r3,d10b]
                  ·
                    rcases d5c with d5ch0b0 | d5ch1b0
                    ·
                      rcases d6c with d6ch0b0 | d6ch1b0
                      ·
                        rcases d8c with d8ch0b0 | d8ch1b0
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            linarith only [r20h0b0,r19,d0bz,negz,r6,r46,d19ch0b1,r16,d4ch0b0,d8b,r23,r14,r33,r34,d8ch0b0,r27,d1ch1b0z,r29,r17,r26,r50,d1ch1b1]
                          ·
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            linarith only [r17,negz,r28,r26,r13,d1ch1b1,r50,d19ch1b1,d1ch1b0z,r46,r27,r35,r20h0b0,r16,r33,r29,d0bz,d8b,r19,r34,d8ch0b0,r18]
                        ·
                          rcases d14c with d14ch0b0 | d14ch1b0
                          ·
                            rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                            ·
                              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                              ·
                                rcases r37 with r37h0b0 | r37h1b0
                                ·
                                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                  linarith only [d18ch0b0z,r37h0b0]
                                ·
                                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                  ·
                                    rcases d12c with d12ch0b0 | d12ch1b0
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        rcases d20c with d20ch0b0 | d20ch1b0
                                        ·
                                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                          linarith only [r16,r1,r26,r17,r51,r36,negz,r20h0b0,r14,d20ch0b0,r28,r6,d13ch1b1,r23,d0bz,r27,d4ch0b0,d22bz,d9ch0b0,d23ch0b1,r39h1b0,r32,d1ch1b0z,d21a,d12ch0b0,r34,d19ch0b0,d19ch0b1,r50,r35]
                                        ·
                                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                          linarith only [r35,d13ch1b1,r32,r12,d23ch0b1,r39h1b0,r26,d12ch0b0,r14,r36,r28,negz,r27,d9ch0b0,d22bz,r15,r17,d4ch0b0,r34,r51,r5,d1ch1b0z,r1,r16,r23,d20ch1b0,d0bz,r20h0b0,d19ch0b0,d21a,r6]
                                      ·
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        linarith only [r34,d14ch0b0,d1ch1b1,r26,r28,r32,r44,r16,d18ch0b1,d0bz,r17,d9ch0b0,r33,r50,r8,r15,r27,d19ch0b1,negz,r1,d18ch0b0z,r18,r19,r40,r12,d23ch1b0z]
                                    ·
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      linarith only [r46,r16,r20h0b0,r32,d12ch1b0,d12a,d9ch0b0,r26,d2ch1b0z,r27,r23,r34,d0bz,d4ch0b0,r14,d19ch0b0,d1ch1b0z,r35,r6]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      rcases d20c with d20ch0b0 | d20ch1b0
                                      ·
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                        linarith only [r28,negz,r14,d0bz,r51,d23ch0b1,r50,d22bz,r33,r36,r35,r46,r20h0b0,r23,d21a,r19,d1ch1b1,d20ch0b0,d19ch1b1,r18,r34,r27,r17,d4ch0b0,r6,d1ch1b0z,r16]
                                      ·
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        linarith only [r12,d20ch1b0,d23ch0b1,r20h0b0,r33,r15,d4ch0b0,r51,r27,r6,d1ch1b1,r19,r16,d0bz,r18,r1,r23,r36,r28,r35,negz,r14,r5,r34,d21a,r17,r46,d1ch1b0z,d22bz]
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      linarith only [negz,r35,r24,r33,r28,r37h1b0,r44,d5ch0b0,d19ch1b1,d18ch0b1,d0bz,r19,r27,d23ch1b0z,r17,r34,d1ch1b1,r16,r50,r18,d1ch1b0z]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  linarith only [d17ch0b0z,d18ch1b0z,r23,r44,d18ch1b1,r17,r34,r26,d7ch1b0,d9ch0b0,d19ch0b1,d0bz,negz,r15,d9b,d1ch1b0z,r12,d7a,r29,r1,r16,r50,r20h0b0,r27,d4ch0b0,r6]
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  linarith only [r23,r6,d19ch1b1,d9b,r17,d0bz,r13,r1,r18,negz,r29,r12,r35,d18ch1b0z,d1ch1b0z,d7a,d17ch0b0z,r34,d7ch1b0,r26,d9ch0b0,r16,d4ch0b0,r28,r50,r15,r27]
                            ·
                              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                      linarith only [d19ch0b1,r27,d21a,r28,r26,r36,d23ch0b1,d20ch0b0,r20h0b0,r14,r8,d1ch1b0z,d22bz,d19ch0b0,r51,r34,negz,r35,d9ch0b0,r6,d0bz,r17,r50,r16,r46,r32,d17ch1b0z]
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      linarith only [r50,r22,negz,d18ch0b1,r34,d0bz,d9ch0b0,r27,d23ch1b0z,r26,r32,d18ch0b0z,d19ch0b1,d17ch1b0z,d1ch1b0z,r16,r18,r44,r17,r28,r7]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [d23ch0b1,r17,r28,r51,d17ch1b0z,d0bz,d20ch1b0,r26,d1ch1b0z,r14,r27,r32,negz,d9ch0b0,r8,d22bz,r35,r20h0b0,d19ch0b0,r5,r34,d21a,r36,r16]
                                    ·
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [d23ch1b0z,r17,d1ch1b0z,r7,r18,d17ch1b0z,r26,r27,d18ch0b1,d0bz,d18ch0b0z,r34,r22,r50,d9ch0b0,negz,r32,r16,r28,d19ch0b1,r44]
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [d19ch1b1,d23ch0b1,d21a,r51,r35,r19,d1ch1b1,r33,r20h0b0,r6,r27,negz,r16,d1ch1b0z,d20ch0b0,r50,d17ch1b0z,r14,r8,r28,r34,d22bz,r17,r46,d0bz,r36,r18]
                                    ·
                                      rcases r37 with r37h0b0 | r37h1b0
                                      ·
                                        have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                        linarith only [d18ch0b0z,r37h0b0]
                                      ·
                                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        linarith only [r37h1b0,d5ch0b0,r27,d1ch1b0z,r16,r17,r24,d0bz,r18,r19,r28,d19ch1b1,d1ch1b1,negz,r50,r44,d18ch0b1,d23ch1b0z,r34,r33,r35]
                                  ·
                                    rcases r37 with r37h0b0 | r37h1b0
                                    ·
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      linarith only [r37h0b0,d18ch0b0z]
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        linarith only [r19,r17,r28,r5,r8,r16,negz,r51,d17ch1b0z,d0bz,r14,r18,d21a,d1ch1b0z,d22bz,r34,r27,r20h0b0,d23ch0b1,d1ch1b1,d20ch1b0,r36,r35,r33]
                                      ·
                                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [d19ch1b1,r17,r35,r27,r24,r16,d1ch1b1,d1ch1b0z,d18ch0b1,d0bz,r33,d23ch1b0z,r28,r37h1b0,r19,negz,d5ch0b0,r34,r44,r18,r50]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r34,d1ch1b1,d17ch1b0z,r16,r20h0b0,d0bz,r8,r17,d19ch0b1,r50,r33,d18ch1b0z,d1ch1b0z,r19,r44,r27,d18ch1b1,negz]
                                ·
                                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  linarith only [r35,r16,d18ch1b0z,r27,r18,r33,r19,d1ch1b1,r17,d19ch1b1,r13,r34,negz,r8,d1ch1b0z,d0bz,r28,r50,r20h0b0,d17ch1b0z]
                          ·
                            rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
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
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    linarith only [d22bz,r51,r27,d21a,d20ch0b0,d4ch0b0,r16,r34,d1ch1b1,r14,negz,d1ch1b0z,r28,r6,d23ch0b0z,r35,r33,r20h0b0,r46,d23ch0b1,r18,r36,r17,r23,r19,d0bz]
                                  ·
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [d21a,r5,r33,r35,d1ch1b1,r27,r2,d4ch0b0,r36,r14,d23ch0b1,r19,r51,d1ch1b0z,r6,r17,r28,negz,d0bz,r20h0b0,d22bz,r34,d20ch1b0,r23,r18,r16]
                                ·
                                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [d18ch0b1,negz,r27,d0bz,r8,d9ch0b0,r16,d14ch1b0,r1,r44,d19ch0b1,r15,r50,r18,r26,d18ch0b0z,r34,r28,r12,r40,r17,r32,d23ch1b0z]
                                  ·
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    linarith only [d0bz,r28,r16,r27,r19,d1ch1b0z,r33,negz,r17,r37h1b0,d1ch1b1,r18,r35,d18ch0b1,r50,d23ch1b0z,r44,r34,d5ch0b0,r24,d19ch1b1]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                linarith only [r26,d7a,r16,r12,r3,r29,r23,r15,r20h0b0,d9ch0b0,r17,d19ch0b1,d7ch1b0,r44,d18ch1b0z,r50,r1,d0bz,d4ch0b0,r34,r6,negz,d1ch1b0z,d9b,r27,d18ch1b1]
                              ·
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [d19ch1b1,r17,d9b,r15,r6,r28,r12,d0bz,d4ch0b0,r35,r34,r3,r1,r23,d18ch1b0z,r20h0b0,r50,d9ch0b0,d1ch1b0z,r13,r16,negz,r18,r29]
                      ·
                        rcases d8c with d8ch0b0 | d8ch1b0
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            linarith only [r6,negz,d1ch1b0z,r46,r26,d0bz,r23,d1ch1b1,r17,d19ch0b1,r33,r27,r14,r19,r34,d8ch0b0,r16,r50,r29,d8b,r20h0b0,d4ch0b0]
                          ·
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            linarith only [r28,negz,d8b,r26,r34,r18,r17,r13,r27,r19,d19ch1b1,r29,r46,d1ch1b0z,r20h0b0,d8ch0b0,r50,r33,d0bz,r16,r35,d1ch1b1]
                        ·
                          rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                          ·
                            rcases d14c with d14ch0b0 | d14ch1b0
                            ·
                              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                              ·
                                rcases d12c with d12ch0b0 | d12ch1b0
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                                      linarith only [r28,d20ch0b0,r36,r17,r1,r15,r26,r12,d7ch1b0,d17ch0b0z,r14,d23ch0b1,d21a,r34,d12b,negz,d0bz,d12ch0b0,r20h0b0,d22bz,r23,r6,d1ch1b0z,d23ch0b0z,r35,r16,r51,r27,d7a,d4ch0b0]
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      linarith only [d0bz,r51,r36,d12b,r12,r14,r15,r5,r23,r6,r26,r1,d4ch0b0,d7a,r17,d7ch1b0,d22bz,negz,d21a,r35,r16,d1ch1b0z,d20ch1b0,r28,r20h0b0,r34,d17ch0b0z,d23ch0b1,d12ch0b0,r27]
                                  ·
                                    rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [r26,negz,r16,r44,r18,r34,r21,d19ch0b1,d23ch1b0z,r28,r17,d2ch1b1,r32,r1,r50,r33,d18ch0b1,d9ch0b0,d1ch1b1,d3a,d18ch0b0z,r22,r19,d0bz,r27]
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [d0bz,r27,r50,d23ch1b0z,d19ch1b1,d12b,d7a,d17ch0b0z,r18,r26,d7ch1b0,r34,r1,d18ch0b1,negz,d12ch0b0,r33,r15,r16,r44,r28,r35,r12,r48]
                                ·
                                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                  ·
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                    linarith only [r26,d19ch0b0,r46,r34,r6,d9ch0b0,r23,r14,d1ch1b0z,d0bz,r20h0b0,d2ch1b0z,r27,r32,d12ch1b0,d12a,r35,r16,d4ch0b0]
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      rcases d21c with d21ch0b0 | d21ch1b0
                                      ·
                                        rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                        ·
                                          have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                          linarith only [r35,r18,r17,r50,r33,d22bz,r34,r16,r14,r36,d23ch0b1,r19,r28,r46,d1ch1b0z,r6,r23,negz,d21a,r20h0b0,d4ch0b0,d20ch0b0,d0bz,r51,d19ch1b1,d1ch1b1,r27]
                                        ·
                                          rcases r37 with r37h0b0 | r37h1b0
                                          ·
                                            have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                            linarith only [r37h0b0,d18ch0b0z]
                                          ·
                                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                            linarith only [d1ch1b1,r34,r28,d23ch1b0z,r33,r50,negz,d0bz,d5ch0b0,d18ch0b1,r37h1b0,r18,r44,r35,r24,d19ch1b1,r27,r17,r19,r16,d1ch1b0z]
                                      ·
                                        have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                        have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                        linarith only [d18ch0b1,d21a,d19ch1b0z,r17,negz,d21ch1b0,d20ch0b0,r6,d17ch0b0z,r40,d19ch1b1,d0bz,d14ch0b0,r47,r15,r44,d1ch1b0z,r1,r50,r12,d18ch0b0z,r46]
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        linarith only [r5,d21a,d1ch1b0z,r14,r17,r28,r35,r34,r23,r20h0b0,r12,d22bz,r6,r46,r36,d20ch1b0,r1,r19,r51,d4ch0b0,d1ch1b1,r33,r18,r15,negz,r27,d0bz,r16,d23ch0b1]
                                      ·
                                        rcases r37 with r37h0b0 | r37h1b0
                                        ·
                                          have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                          linarith only [d18ch0b0z,r37h0b0]
                                        ·
                                          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                          have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                          linarith only [d1ch1b0z,r35,d19ch1b1,r19,r27,r18,r24,d0bz,r17,d1ch1b1,negz,r44,r33,d18ch0b1,r37h1b0,r28,r50,r16,d5ch0b0,r34,d23ch1b0z]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r16,d0bz,d18ch1b1,r44,r1,d9ch0b0,r12,r6,r15,r29,d7ch1b0,r26,d7a,r27,d18ch1b0z,r23,d19ch0b1,d9b,r34,d1ch1b0z,r20h0b0,d4ch0b0,r17,r50,d17ch0b0z,negz]
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  linarith only [r27,r13,d0bz,r15,d7ch1b0,r12,d17ch0b0z,r35,d7a,r26,d9ch0b0,r17,d9b,d4ch0b0,r6,r1,r29,negz,r28,r23,r18,d19ch1b1,d18ch1b0z,r34,r50,r16,d1ch1b0z]
                            ·
                              rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  rcases d12c with d12ch0b0 | d12ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      rcases d20c with d20ch0b0 | d20ch1b0
                                      ·
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        linarith only [r34,d12ch0b0,d19ch0b1,d21a,d9ch0b0,d4ch0b0,r1,r23,negz,d23ch0b1,d20ch0b0,r39h1b0,r16,d1ch1b0z,r35,r36,r32,d13ch1b1,r17,r28,d19ch0b0,r26,r51,r6,r50,r20h0b0,d22bz,r27,d0bz,r14]
                                      ·
                                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        linarith only [r35,d12ch0b0,r6,r36,r12,r17,d1ch1b0z,r15,d21a,d23ch0b1,r14,r1,d22bz,d13ch1b1,d20ch1b0,r39h1b0,negz,r20h0b0,d19ch0b0,r27,r32,r26,d4ch0b0,r34,r16,d0bz,r28,r23,d9ch0b0,r51,r5]
                                    ·
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [d23ch1b0z,d18ch0b1,d0bz,r8,d18ch0b0z,r40,r34,r17,d9ch0b0,r28,r50,negz,r1,r27,r26,d19ch0b1,r18,r32,r12,d14ch1b0,r16,r15,r44]
                                  ·
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    linarith only [r20h0b0,r16,r23,r14,d19ch0b0,r46,r35,d1ch1b0z,d2ch1b0z,d9ch0b0,r34,r27,d12a,d12ch1b0,r32,d0bz,r6,d4ch0b0,r26]
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      linarith only [r28,r17,d19ch1b1,d21a,d4ch0b0,r19,r27,r46,d22bz,r6,r36,r33,r51,negz,r34,r16,d0bz,r50,r35,r23,r20h0b0,r18,d23ch0b1,d20ch0b0,d1ch1b0z,r14,d1ch1b1]
                                    ·
                                      rcases r37 with r37h0b0 | r37h1b0
                                      ·
                                        have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                        linarith only [d18ch0b0z,r37h0b0]
                                      ·
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        linarith only [d0bz,d18ch0b1,r50,d1ch1b1,r17,negz,r35,d1ch1b0z,r16,r37h1b0,r34,r27,d5ch0b0,r44,r18,r24,r28,d23ch1b0z,r19,d19ch1b1,r33]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [d1ch1b0z,d1ch1b1,r1,negz,r15,r28,r35,d4ch0b0,r20h0b0,r12,r14,r33,r27,r6,r17,d22bz,r46,d20ch1b0,d0bz,r51,r19,d23ch0b1,r5,r23,r34,r16,r18,d21a,r36]
                                    ·
                                      rcases r37 with r37h0b0 | r37h1b0
                                      ·
                                        have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                        linarith only [d18ch0b0z,r37h0b0]
                                      ·
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [r50,r34,r28,r35,r27,d1ch1b1,d5ch0b0,r19,d18ch0b1,r33,r17,r44,d23ch1b0z,d19ch1b1,r16,d0bz,d1ch1b0z,r37h1b0,r24,negz,r18]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [d7a,r12,d1ch1b0z,d18ch1b1,d9ch0b0,r16,negz,r50,d17ch0b0z,r44,d19ch0b1,d18ch1b0z,r17,r15,r23,d7ch1b0,r34,r1,r29,r20h0b0,r6,d9b,d4ch0b0,d0bz,r27,r26]
                                ·
                                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                  have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [r13,r12,r16,d9b,d4ch0b0,d9ch0b0,r28,r18,r34,r50,d18ch1b0z,r27,r1,d17ch0b0z,d7ch1b0,r15,r35,d1ch1b0z,d7a,r26,r6,negz,d19ch1b1,d0bz,r29,r17,r23]
                          ·
                            rcases d14c with d14ch0b0 | d14ch1b0
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    linarith only [r35,r28,d22bz,d17ch1b0z,r20h0b0,d20ch0b0,r50,r6,negz,d1ch1b0z,r17,r34,d23ch0b1,r8,r27,r51,r46,d19ch0b0,r14,r36,d19ch0b1,d9ch0b0,d21a,r16,r26,d0bz,r32]
                                  ·
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r50,r18,d1ch1b0z,r16,d23ch1b0z,r32,r27,d9ch0b0,r34,r14,r17,r26,d0bz,d17ch1b0z,r20h0b0,negz,r28,d19ch0b1,r8]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d19ch0b0,r28,r51,d0bz,d9ch0b0,r27,d21a,r20h0b0,d20ch1b0,d1ch1b0z,r26,r16,r35,r34,r32,r36,d23ch0b1,r14,r5,d22bz,r17,d17ch1b0z,r8,negz]
                                  ·
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r18,d9ch0b0,d0bz,r26,r16,d19ch0b1,r8,r14,d23ch1b0z,d17ch1b0z,r32,r17,d1ch1b0z,r27,r34,r20h0b0,r50,r28,negz]
                              ·
                                rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      linarith only [d23ch0b1,r51,d17ch1b0z,r17,d1ch1b1,r14,r35,d22bz,d20ch0b0,r6,r27,r34,r20h0b0,negz,d0bz,r8,r33,r50,d21a,d1ch1b0z,r36,r16,r46,r19,r18,r28,d19ch1b1]
                                    ·
                                      rcases r37 with r37h0b0 | r37h1b0
                                      ·
                                        have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                        linarith only [r37h0b0,d18ch0b0z]
                                      ·
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                        linarith only [r19,r33,r50,negz,r18,d0bz,r17,r24,d23ch1b0z,r28,r34,d19ch1b1,d1ch1b1,d5ch0b0,r16,d1ch1b0z,r37h1b0,d18ch0b1,r27,r44,r35]
                                  ·
                                    rcases r37 with r37h0b0 | r37h1b0
                                    ·
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      linarith only [d18ch0b0z,r37h0b0]
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                        linarith only [d1ch1b1,r16,r5,r18,negz,r35,d1ch1b0z,r28,r14,d21a,d0bz,d20ch1b0,r34,r8,r36,d22bz,r17,r20h0b0,d23ch0b1,r51,r27,d17ch1b0z,r19,r33]
                                      ·
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                        linarith only [r19,r18,d18ch0b1,d5ch0b0,negz,r50,r44,d0bz,r35,r24,d1ch1b1,d19ch1b1,d23ch1b0z,r34,r28,r27,r37h1b0,d1ch1b0z,r33,r16,r17]
                                ·
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d1ch1b1,r19,r34,d1ch1b0z,r28,d17ch1b0z,r33,r35,r13,r20h0b0,d19ch1b1,r27,d18ch1b0z,r17,r8,d0bz,r50,r18,negz,r16]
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
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [r27,r6,r36,d19ch0b1,r16,r26,r8,r32,d0bz,d19ch0b0,r20h0b0,d20ch0b0,d23ch0b1,d1ch1b0z,d21a,d9ch0b0,r14,r46,d22bz,r35,r17,d17ch1b0z,r34,r51,r28,negz,r50]
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      linarith only [r17,r28,r18,r7,r44,r22,negz,r50,d17ch1b0z,r34,d19ch0b1,d9ch0b0,d23ch1b0z,r26,d1ch1b0z,d0bz,r16,d18ch0b1,r27,d18ch0b0z,r32]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [r32,d1ch1b0z,d0bz,r35,r20h0b0,r17,r14,r5,d20ch1b0,d23ch0b1,r51,r8,d19ch0b0,r26,r16,d17ch1b0z,d9ch0b0,d22bz,r36,r34,r28,d21a,r27,negz]
                                    ·
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                      linarith only [d1ch1b0z,negz,r27,d0bz,r17,r7,d18ch0b1,r16,r28,r44,d9ch0b0,r50,d18ch0b0z,r34,r32,r18,d23ch1b0z,r22,r26,d19ch0b1,d17ch1b0z]
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [negz,r20h0b0,r14,r33,r36,d1ch1b0z,d20ch0b0,r16,d19ch1b1,r18,r17,r19,r35,r27,d17ch1b0z,r8,r50,r28,d22bz,r46,d0bz,d23ch0b1,d1ch1b1,r34,d21a,r51,r6]
                                    ·
                                      rcases r37 with r37h0b0 | r37h1b0
                                      ·
                                        have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                        linarith only [d18ch0b0z,r37h0b0]
                                      ·
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [d23ch1b0z,r33,r17,r28,r16,d19ch1b1,d1ch1b0z,r24,r50,d0bz,d1ch1b1,r37h1b0,d5ch0b0,r34,d18ch0b1,r27,r19,negz,r18,r44,r35]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                      linarith only [negz,d22bz,r36,d0bz,r8,r35,r5,r27,r18,r14,r16,d1ch1b0z,d21a,r34,r17,d20ch1b0,d23ch0b1,r33,r51,r20h0b0,r19,d17ch1b0z,d1ch1b1,r28]
                                    ·
                                      rcases r37 with r37h0b0 | r37h1b0
                                      ·
                                        have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                                        linarith only [d18ch0b0z,r37h0b0]
                                      ·
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        linarith only [r16,r19,d18ch0b1,r50,negz,r24,d5ch0b0,d19ch1b1,r18,d1ch1b1,r33,r17,r27,d1ch1b0z,r28,d0bz,r35,r44,r37h1b0,d23ch1b0z,r34]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r50,d1ch1b0z,r20h0b0,r16,d1ch1b1,d19ch0b1,r33,r27,r8,d0bz,d17ch1b0z,r17,r34,r19,d18ch1b1,d18ch1b0z,r44,negz]
                                ·
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d17ch1b0z,r35,r34,r19,d1ch1b1,r20h0b0,d18ch1b0z,r50,r17,r18,r13,d0bz,r28,r8,r16,r33,r27,d1ch1b0z,d19ch1b1,negz]
                    ·
                      rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                      ·
                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                        linarith only [r14,r23,r20h0b0,r33,r34,r27,d5ch1b0,r50,d1ch1b0z,r5,r2,r6,negz,r16,r17,d0bz,d5a,d19ch0b1,d4ch0b0,d1ch1b1,r19]
                      ·
                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                        linarith only [r16,d5ch1b0,d5a,r29,negz,d19ch1b1,r14,d0bz,r17,r27,r35,r48,d9b,r26,r50,d1ch1b0z,r5,r23,r12,r33,d7a,d7ch1b0,d9ch0b0,r34,r20h0b0,r15,r28,r6,r1,d4ch0b0]
                ·
                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                  ·
                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    linarith only [r17,d19ch0b1,r46,r23,r20h1b0,r27,r19,r33,r34,r16,r14,d1ch1b0z,r29,r6,r18,d9b,d9ch0b0,d1ch1b1,d0bz,negz,r28,r50,d4ch0b0]
                  ·
                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                    linarith only [negz,r6,d19ch1b1,r28,r34,r14,r27,r16,d4ch0b0,r26,d9b,r17,d7a,r48,r35,d1ch1b0z,d7ch1b0,d9ch0b0,r46,r23,r33,r50,r20h1b0,r29]
          ·
            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
            ·
              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
              have cg426raw : 0 ≤ 4 * ((-1:ℤ) + a + ((-1:ℤ) * g) + h + m + ((-2:ℤ) * o) + ((-1:ℤ) * yy)) + (2) := by linarith only [r1,r12,r15,r17,r46,d1ch1b0z]
              have cg426 : 0 ≤ ((-1:ℤ) + a + ((-1:ℤ) * g) + h + m + ((-2:ℤ) * o) + ((-1:ℤ) * yy)) := by clear * - cg426raw; omega
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have cg427raw : 0 ≤ 524 * ((-1:ℤ) + (2 * P) + ((-15:ℤ) * R) + a + ((-7:ℤ) * block) + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + (23 * g1) + (2 * h) + k + ((-2:ℤ) * kr) + ((-2:ℤ) * o) + u0 + (31 * u19) + u2 + ((-2:ℤ) * wp) + ((-86:ℤ) * x) + ((-1:ℤ) * yy) + ((-13:ℤ) * zz)) + (110) := by linarith only [r1,r5,r7,r14,r15,r16,r17,d0bz,r18,d3a,r21,r22,r23,r26,r27,r28,r32,r34,r50,negz,d19ch0b1,d9ch0b0,d2ch1b1,d4ch1b0,cg426]
              have cg427 : 0 ≤ ((-1:ℤ) + (2 * P) + ((-15:ℤ) * R) + a + ((-7:ℤ) * block) + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + (23 * g1) + (2 * h) + k + ((-2:ℤ) * kr) + ((-2:ℤ) * o) + u0 + (31 * u19) + u2 + ((-2:ℤ) * wp) + ((-86:ℤ) * x) + ((-1:ℤ) * yy) + ((-13:ℤ) * zz)) := by clear * - cg427raw; omega
              have cg435raw : 0 ≤ 101 * ((-1:ℤ) + P + ((-17:ℤ) * R) + a + ((-8:ℤ) * block) + ((-3:ℤ) * e2) + fw + ((-2:ℤ) * g) + (25 * g1) + (2 * h) + k + ((-2:ℤ) * kr) + ((-2:ℤ) * o) + u0 + (33 * u19) + u2 + ((-2:ℤ) * wp) + ((-92:ℤ) * x) + ((-1:ℤ) * yy) + ((-15:ℤ) * zz)) + (62) := by linarith only [r5,r7,r14,r15,r16,r17,r22,r23,r27,r28,r34,r50,negz,d19ch0b1,d2ch1b1,d4ch1b0,cg427]
              have cg435 : 0 ≤ ((-1:ℤ) + P + ((-17:ℤ) * R) + a + ((-8:ℤ) * block) + ((-3:ℤ) * e2) + fw + ((-2:ℤ) * g) + (25 * g1) + (2 * h) + k + ((-2:ℤ) * kr) + ((-2:ℤ) * o) + u0 + (33 * u19) + u2 + ((-2:ℤ) * wp) + ((-92:ℤ) * x) + ((-1:ℤ) * yy) + ((-15:ℤ) * zz)) := by clear * - cg435raw; omega
              have cg441raw : 0 ≤ 128 * ((2 * P) + ((-11:ℤ) * R) + a + ((-5:ℤ) * block) + ((-4:ℤ) * e2) + fw + ((-2:ℤ) * g) + (16 * g1) + (2 * h) + k + ((-2:ℤ) * kr) + ((-2:ℤ) * o) + po + (20 * u19) + u2 + ((-3:ℤ) * wp) + ((-57:ℤ) * x) + ((-2:ℤ) * yy) + ((-10:ℤ) * zz)) + (52) := by linarith only [r1,r7,r12,r14,r15,r16,r18,d3a,r21,r22,r27,r28,r29,d9b,r34,r46,d19ch0b1,d9ch0b0,cg435]
              have cg441 : 0 ≤ ((2 * P) + ((-11:ℤ) * R) + a + ((-5:ℤ) * block) + ((-4:ℤ) * e2) + fw + ((-2:ℤ) * g) + (16 * g1) + (2 * h) + k + ((-2:ℤ) * kr) + ((-2:ℤ) * o) + po + (20 * u19) + u2 + ((-3:ℤ) * wp) + ((-57:ℤ) * x) + ((-2:ℤ) * yy) + ((-10:ℤ) * zz)) := by clear * - cg441raw; omega
              have cg446raw : 0 ≤ 40 * ((2 * P) + ((-4:ℤ) * R) + ((-1:ℤ) * block) + ((-3:ℤ) * e2) + fw + ((-1:ℤ) * g) + (4 * g1) + h + k + ((-2:ℤ) * kr) + po + (4 * u19) + u2 + ((-1:ℤ) * u3) + ((-2:ℤ) * wp) + ((-11:ℤ) * x) + ((-1:ℤ) * yy) + ((-3:ℤ) * zz)) + (38) := by linarith only [r1,r7,r12,r14,r15,r16,d3a,r21,r22,r27,r28,r29,r34,r46,cg441]
              have cg446 : 0 ≤ ((2 * P) + ((-4:ℤ) * R) + ((-1:ℤ) * block) + ((-3:ℤ) * e2) + fw + ((-1:ℤ) * g) + (4 * g1) + h + k + ((-2:ℤ) * kr) + po + (4 * u19) + u2 + ((-1:ℤ) * u3) + ((-2:ℤ) * wp) + ((-11:ℤ) * x) + ((-1:ℤ) * yy) + ((-3:ℤ) * zz)) := by clear * - cg446raw; omega
              have cg449raw : 0 ≤ 16 * (P + a + ((-2:ℤ) * e2) + h + ((-1:ℤ) * wp) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (4) := by linarith only [r1,r7,r12,r14,r15,r16,r22,r46]
              have cg449 : 0 ≤ (P + a + ((-2:ℤ) * e2) + h + ((-1:ℤ) * wp) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg449raw; omega
              have cg450raw : 0 ≤ 16 * ((3 * P) + ((-3:ℤ) * R) + ((-3:ℤ) * e2) + fw + ((-1:ℤ) * g) + (2 * g1) + h + k + ((-2:ℤ) * kr) + po + (2 * u19) + u2 + ((-1:ℤ) * u3) + ((-3:ℤ) * wp) + ((-5:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) + (14) := by linarith only [r1,r5,r7,r12,r14,r15,r16,d3a,r21,r22,r23,r27,r28,r29,r34,r46,r50,d4ch1b0,cg446]
              have cg450 : 0 ≤ ((3 * P) + ((-3:ℤ) * R) + ((-3:ℤ) * e2) + fw + ((-1:ℤ) * g) + (2 * g1) + h + k + ((-2:ℤ) * kr) + po + (2 * u19) + u2 + ((-1:ℤ) * u3) + ((-3:ℤ) * wp) + ((-5:ℤ) * x) + ((-1:ℤ) * yy) + ((-2:ℤ) * zz)) := by clear * - cg450raw; omega
              have cg461raw : 0 ≤ 80 * ((2 * P) + ((-3:ℤ) * R) + a + ((-1:ℤ) * block) + ((-4:ℤ) * e2) + fw + ((-2:ℤ) * g) + (4 * g1) + (2 * h) + k + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + u0 + (4 * u19) + u2 + ((-4:ℤ) * wp) + ((-11:ℤ) * x) + ((-1:ℤ) * yy) + ((-4:ℤ) * zz)) + (68) := by linarith only [r7,r14,r15,r16,r17,r22,r27,r28,r34,d19ch0b1,d2ch1b1,cg435,cg449]
              have cg461 : 0 ≤ ((2 * P) + ((-3:ℤ) * R) + a + ((-1:ℤ) * block) + ((-4:ℤ) * e2) + fw + ((-2:ℤ) * g) + (4 * g1) + (2 * h) + k + ((-2:ℤ) * kr) + ((-1:ℤ) * o) + u0 + (4 * u19) + u2 + ((-4:ℤ) * wp) + ((-11:ℤ) * x) + ((-1:ℤ) * yy) + ((-4:ℤ) * zz)) := by clear * - cg461raw; omega
              have cg464raw : 0 ≤ 20 * ((-1:ℤ) + (3 * P) + ((-2:ℤ) * R) + a + ((-4:ℤ) * e2) + fw + ((-2:ℤ) * g) + g1 + (3 * h) + k + ((-2:ℤ) * kr) + ((-2:ℤ) * o) + po + u0 + u19 + u2 + ((-3:ℤ) * wp) + ((-2:ℤ) * x) + ((-2:ℤ) * yy) + ((-2:ℤ) * zz)) + (14) := by linarith only [r1,r7,r14,r15,r16,r17,d0bz,r18,r21,r22,r26,r28,r29,r32,r34,d9ch0b0,d2ch1b1,cg426,cg449,cg450]
              have cg464 : 0 ≤ ((-1:ℤ) + (3 * P) + ((-2:ℤ) * R) + a + ((-4:ℤ) * e2) + fw + ((-2:ℤ) * g) + g1 + (3 * h) + k + ((-2:ℤ) * kr) + ((-2:ℤ) * o) + po + u0 + u19 + u2 + ((-3:ℤ) * wp) + ((-2:ℤ) * x) + ((-2:ℤ) * yy) + ((-2:ℤ) * zz)) := by clear * - cg464raw; omega
              linarith only [cg464,cg461,cg449,r28,r34,r27,r15,r22,r14,r17,d19ch0b1,r23,d2ch1b1,r5,r16,r50,r7,r29,d4ch1b0]
            ·
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
              linarith only [r2,r17,r16,r26,r23,r34,r32,d19ch1b1,d9ch0b0,d4ch1b0,d0bz,negz,r1,r28,d2ch1b0z,d1ch1b0z,r27,r50,r5,r18,r13,r35]
  ·
    rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
    ·
      rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
      ·
        rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
        ·
          have cg468raw : 0 ≤ 2 * ((-1:ℤ) * u3) + (1) := by linarith only [d3a,d2ch0b1]
          have cg468 : 0 ≤ ((-1:ℤ) * u3) := by clear * - cg468raw; omega
          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
          linarith only [r22,r19,r15,cg468,r29,r3,r27,r12,r50,r33,r26,d9ch1b0,r46,r14,d1ch0b1,r1,r21,r16,d19ch0b1,r32,r34,negz]
        ·
          have cg474raw : 0 ≤ 2 * ((-1:ℤ) * u3) + (1) := by linarith only [d3a,d2ch0b1]
          have cg474 : 0 ≤ ((-1:ℤ) * u3) := by clear * - cg474raw; omega
          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
          linarith only [r46,cg474,d1ch1b1,r26,r33,r32,d9ch1b0,r29,r16,r21,r50,r19,r17,r14,r10,negz,d1ch1b0z,r22,r27,d19ch0b1,r34]
      ·
        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
        linarith only [r16,r29,d3a,r46,r12,r28,d2ch0b1,d2ch0b0,r32,r35,r7,r8,d19ch1b1,r15,r22,r18,r50,r17,r34,r27,r21,r48,r26,r33,d9ch1b0,negz,r14]
    ·
      rcases d7c with d7ch0b0 | d7ch1b0
      ·
        rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
        ·
          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
          ·
            rcases d4c with d4ch0b0 | d4ch1b0
            ·
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
              linarith only [r9,r29,d9a,r17,r19,d1ch0b1,r27,r46,r1,r23,r16,r34,d0bz,d7b,r50,d4ch0b0,d19ch0b1,r6,r33,negz,d2ch1b0z,r26,d7ch0b0,r14,d9ch1b0]
            ·
              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have cg476raw : 0 ≤ 4 * ((-1:ℤ) + P + ((-10:ℤ) * R) + ((-5:ℤ) * block) + ((-1:ℤ) * e2) + (2 * fw) + (15 * g1) + o + (20 * u19) + ((-2:ℤ) * wp) + ((-54:ℤ) * x) + ((-8:ℤ) * zz)) + (2) := by linarith only [r2,r7,r19,r22,r27,r33,r34,negz,d1ch0b1]
              have cg476 : 0 ≤ ((-1:ℤ) + P + ((-10:ℤ) * R) + ((-5:ℤ) * block) + ((-1:ℤ) * e2) + (2 * fw) + (15 * g1) + o + (20 * u19) + ((-2:ℤ) * wp) + ((-54:ℤ) * x) + ((-8:ℤ) * zz)) := by clear * - cg476raw; omega
              have cg478raw : 0 ≤ 78 * (P + ((-1:ℤ) * R) + ((-3:ℤ) * e2) + fw + g1 + o + ((-3:ℤ) * wp) + ((-1:ℤ) * x) + ((-2:ℤ) * zz)) + (75) := by linarith only [r2,r5,r14,r16,r19,r22,r23,r27,r33,r34,r50,d1ch0b1,d4ch1b0,d19ch0b1,cg476]
              have cg478 : 0 ≤ (P + ((-1:ℤ) * R) + ((-3:ℤ) * e2) + fw + g1 + o + ((-3:ℤ) * wp) + ((-1:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg478raw; omega
              linarith only [d1ch0b1,r34,r27,r16,d4ch1b0,r23,d19ch0b1,r33,r19,r2,cg476,cg478,r5,r22,r7,r50]
          ·
            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
            linarith only [r27,d9a,r13,r16,r18,r50,r19,r28,r33,r9,r34,r46,d19ch1b1,r35,r29,negz,d0bz,d1ch0b1,d9ch1b0]
        ·
          rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
          ·
            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
            linarith only [d0bz,d12a,d2ch1b0z,d1ch1b0z,d13ch0b0,r1]
          ·
            rcases r39 with r39h0b0 | r39h1b0
            ·
              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              linarith only [d1ch1b0z,r39h0b0,d2ch1b0z,r1,d0bz]
            ·
              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
              ·
                rcases d4c with d4ch0b0 | d4ch1b0
                ·
                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                  linarith only [d0bz,r16,d7ch0b0,r27,d19ch0b1,r50,r1,r33,r19,r23,d1ch1b1,r6,d9a,d4ch0b0,r34,r17,d2ch1b0z,d7b,r14,r26,negz,r29,d9ch1b0,r46,d1ch1b0z]
                ·
                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                  have cg483raw : 0 ≤ 4 * ((-1:ℤ) + P + ((-11:ℤ) * R) + ((-5:ℤ) * block) + ((-1:ℤ) * e2) + fw + (15 * g1) + h + u0 + (20 * u19) + ((-2:ℤ) * wp) + ((-54:ℤ) * x) + ((-1:ℤ) * yy) + ((-8:ℤ) * zz)) + (3) := by linarith only [r2,r1,r7,r12,r15,r17,d0bz,r22,r26,r27,r29,d7b,d9a,r34,negz,d7ch0b0,d9ch1b0,d1ch1b0z]
                  have cg483 : 0 ≤ ((-1:ℤ) + P + ((-11:ℤ) * R) + ((-5:ℤ) * block) + ((-1:ℤ) * e2) + fw + (15 * g1) + h + u0 + (20 * u19) + ((-2:ℤ) * wp) + ((-54:ℤ) * x) + ((-1:ℤ) * yy) + ((-8:ℤ) * zz)) := by clear * - cg483raw; omega
                  have cg486raw : 0 ≤ 16 * ((-1:ℤ) + ((-1:ℤ) * g) + g1 + m + ((-14:ℤ) * u15)) + (8) := by linarith only [r2,r4,r17,d15a,d1ch1b0z]
                  have cg486 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * g) + g1 + m + ((-14:ℤ) * u15)) := by clear * - cg486raw; omega
                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                  have cg490raw : 0 ≤ 1104 * (P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + (3 * g1) + h + u0 + ((-14:ℤ) * u15) + u2 + ((-2:ℤ) * wp) + ((-2:ℤ) * x) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (1056) := by linarith only [r2,r1,r4,r7,r12,r16,r17,d0bz,d3a,r21,r22,r27,r34,d15a,r50,d2ch1b1,d19ch0b1,d2ch1b0z,cg483,cg486]
                  have cg490 : 0 ≤ (P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + (3 * g1) + h + u0 + ((-14:ℤ) * u15) + u2 + ((-2:ℤ) * wp) + ((-2:ℤ) * x) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg490raw; omega
                  have cg493raw : 0 ≤ 1786 * ((-1:ℤ) + P + ((-12:ℤ) * R) + a + ((-5:ℤ) * block) + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + (19 * g1) + (2 * h) + ((-1:ℤ) * o) + u0 + ((-13:ℤ) * u15) + (23 * u19) + u2 + ((-2:ℤ) * wp) + ((-64:ℤ) * x) + ((-1:ℤ) * yy) + ((-11:ℤ) * zz)) + (1409) := by linarith only [r1,r5,r7,r14,r15,r16,r17,r22,r23,r27,r34,d15a,r46,r50,negz,d2ch1b1,d4ch1b0,d19ch0b1,cg490]
                  have cg493 : 0 ≤ ((-1:ℤ) + P + ((-12:ℤ) * R) + a + ((-5:ℤ) * block) + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + (19 * g1) + (2 * h) + ((-1:ℤ) * o) + u0 + ((-13:ℤ) * u15) + (23 * u19) + u2 + ((-2:ℤ) * wp) + ((-64:ℤ) * x) + ((-1:ℤ) * yy) + ((-11:ℤ) * zz)) := by clear * - cg493raw; omega
                  have cg497raw : 0 ≤ 1786 * ((-1:ℤ) + P + ((-1:ℤ) * R) + a + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + (2 * g1) + (2 * h) + ((-1:ℤ) * o) + u0 + ((-15:ℤ) * u15) + u2 + ((-1:ℤ) * wp) + ((-1:ℤ) * x) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (893) := by linarith only [r1,r5,r7,r15,r16,r17,r23,r27,d15a,r46,d2ch1b1,d4ch1b0,cg490]
                  have cg497 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + a + ((-2:ℤ) * e2) + fw + ((-2:ℤ) * g) + (2 * g1) + (2 * h) + ((-1:ℤ) * o) + u0 + ((-15:ℤ) * u15) + u2 + ((-1:ℤ) * wp) + ((-1:ℤ) * x) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg497raw; omega
                  linarith only [d0bz,r7,r23,d3a,r26,r21,r17,r5,r1,d1ch1b1,d2ch1b1,d19ch0b1,r14,r22,r33,r16,r18,r34,r19,r50,d7b,d7ch0b0,r27,r28,d4ch1b0,r41,r15,cg493,cg497]
              ·
                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                linarith only [r3,r13,r16,d7ch0b0,d19ch1b1,d9ch1b0,negz,r18,r34,r27,r46,r29,d0bz,d7b,d1ch1b0z,d9a,r28,r35,r17,r2,r50,r26]
      ·
        rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
        ·
          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
          ·
            rcases d4c with d4ch0b0 | d4ch1b0
            ·
              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              linarith only [d2ch1b0z,d1ch0b1,r34,d19ch0b1,r50,r9,r33,r26,d0bz,negz,r17,r14,r29,r19,d9ch1b0,r27,r23,r32,r1,r46,r6,r16,d4ch0b0]
            ·
              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have cg501raw : 0 ≤ 148 * ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-3:ℤ) * e2) + fw + g1 + o + ((-3:ℤ) * wp) + ((-1:ℤ) * x) + ((-1:ℤ) * zz)) + (146) := by linarith only [r2,r5,r7,r16,r19,r22,r23,r27,r33,r34,r50,negz,d1ch0b1,d4ch1b0,d19ch0b1]
              have cg501 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-3:ℤ) * e2) + fw + g1 + o + ((-3:ℤ) * wp) + ((-1:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg501raw; omega
              linarith only [r14,r7,r2,cg501,r16,r22,r27,r34]
          ·
            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
            linarith only [r27,r33,r28,r19,d9ch1b0,r16,r9,d9a,r18,r50,d19ch1b1,d0bz,r35,r34,d1ch0b1,r46,r29,negz,r13]
        ·
          rcases r39 with r39h0b0 | r39h1b0
          ·
            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
            have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
            linarith only [d0bz,r1,r39h0b0,d2ch1b0z,d1ch1b0z]
          ·
            rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
            ·
              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              linarith only [d1ch1b0z,d12a,d13ch0b0,d2ch1b0z,r1,d0bz]
            ·
              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
              ·
                rcases d4c with d4ch0b0 | d4ch1b0
                ·
                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                  linarith only [r26,d9ch1b0,r6,r17,r14,r1,r19,r23,d2ch1b0z,d19ch0b1,d1ch1b1,negz,d0bz,r33,r29,r32,r27,d1ch1b0z,r34,r16,r50,r46,d4ch0b0]
                ·
                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                  have cg502raw : 0 ≤ 12 * ((-1:ℤ) + a + ((-1:ℤ) * g) + ((-1:ℤ) * o) + th + ((-1:ℤ) * yy)) + (2) := by linarith only [r1,r12,r15,r17,d0bz,r46,d2ch1b0z,d1ch1b0z]
                  have cg502 : 0 ≤ ((-1:ℤ) + a + ((-1:ℤ) * g) + ((-1:ℤ) * o) + th + ((-1:ℤ) * yy)) := by clear * - cg502raw; omega
                  have cg505raw : 0 ≤ 12 * ((-2:ℤ) + a + ((-1:ℤ) * g) + h + m + ((-2:ℤ) * o) + u0 + ((-1:ℤ) * yy)) + (10) := by linarith only [r1,r12,r15,r17,d0bz,r46,d2ch1b0z,d1ch1b0z]
                  have cg505 : 0 ≤ ((-2:ℤ) + a + ((-1:ℤ) * g) + h + m + ((-2:ℤ) * o) + u0 + ((-1:ℤ) * yy)) := by clear * - cg505raw; omega
                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have cg508raw : 0 ≤ 148 * ((-2:ℤ) + P + ((-9:ℤ) * R) + (2 * a) + ((-4:ℤ) * block) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + (13 * g1) + h + ((-2:ℤ) * o) + po + th + (16 * u19) + ((-1:ℤ) * u7) + ((-3:ℤ) * wp) + ((-45:ℤ) * x) + ((-2:ℤ) * yy) + ((-7:ℤ) * zz)) + (86) := by linarith only [r1,r5,r7,r12,r15,r16,r17,r22,r23,r26,r27,r29,d7b,r30,r34,r46,r50,negz,d4ch1b0,d19ch0b1,cg502]
                  have cg508 : 0 ≤ ((-2:ℤ) + P + ((-9:ℤ) * R) + (2 * a) + ((-4:ℤ) * block) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + (13 * g1) + h + ((-2:ℤ) * o) + po + th + (16 * u19) + ((-1:ℤ) * u7) + ((-3:ℤ) * wp) + ((-45:ℤ) * x) + ((-2:ℤ) * yy) + ((-7:ℤ) * zz)) := by clear * - cg508raw; omega
                  have cg509raw : 0 ≤ 148 * ((-1:ℤ) + P + ((-12:ℤ) * R) + ((-5:ℤ) * block) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + (15 * g1) + h + ((-1:ℤ) * o) + po + th + (21 * u19) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-57:ℤ) * x) + ((-1:ℤ) * yy) + ((-9:ℤ) * zz)) + (70) := by linarith only [r1,r5,r7,r12,r15,r16,r17,r22,r23,r26,r27,r29,d7b,r30,r34,r46,r50,negz,d4ch1b0,d19ch0b1,cg502]
                  have cg509 : 0 ≤ ((-1:ℤ) + P + ((-12:ℤ) * R) + ((-5:ℤ) * block) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + (15 * g1) + h + ((-1:ℤ) * o) + po + th + (21 * u19) + ((-1:ℤ) * u7) + ((-1:ℤ) * wp) + ((-57:ℤ) * x) + ((-1:ℤ) * yy) + ((-9:ℤ) * zz)) := by clear * - cg509raw; omega
                  have cg510raw : 0 ≤ 62 * ((-2:ℤ) + P + ((-4:ℤ) * R) + a + ((-2:ℤ) * e2) + (2 * fw) + ((-2:ℤ) * g) + (2 * g1) + h + ((-2:ℤ) * o) + (2 * po) + (2 * th) + (2 * u19) + ((-2:ℤ) * u7) + ((-3:ℤ) * wp) + ((-5:ℤ) * x) + ((-2:ℤ) * yy) + ((-1:ℤ) * zz)) + (54) := by linarith only [r1,r5,r7,r12,r15,r16,r17,r22,r23,r26,r27,r29,d7b,r30,r34,r46,r50,d4ch1b0,d19ch0b1,cg502,cg508]
                  have cg510 : 0 ≤ ((-2:ℤ) + P + ((-4:ℤ) * R) + a + ((-2:ℤ) * e2) + (2 * fw) + ((-2:ℤ) * g) + (2 * g1) + h + ((-2:ℤ) * o) + (2 * po) + (2 * th) + (2 * u19) + ((-2:ℤ) * u7) + ((-3:ℤ) * wp) + ((-5:ℤ) * x) + ((-2:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg510raw; omega
                  have cg514raw : 0 ≤ 8 * (P + a + ((-2:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * wp) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (2) := by linarith only [r1,r7,r12,r14,r15,r16,r22,r46]
                  have cg514 : 0 ≤ (P + a + ((-2:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * wp) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg514raw; omega
                  have cg515raw : 0 ≤ 8 * (a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (4) := by linarith only [r1,r12,r14,r15,r16,r46]
                  have cg515 : 0 ≤ (a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg515raw; omega
                  linarith only [cg510,r15,d2ch1b0z,r16,r26,d19ch0b1,r29,d3a,r22,d7ch1b0,d2ch1b1,r23,r12,r1,cg509,cg514,r5,r50,cg515,d0bz,r21,cg505,d4ch1b0,r34,r17]
              ·
                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                linarith only [d9ch1b0,r33,r17,r18,d19ch1b1,negz,r32,r19,r16,d0bz,d1ch1b1,d9a,r28,d2ch1b0z,r46,r34,r50,r13,r29,r35,r26,r27,r1]
theorem siteCutExc (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc block : ℤ)
    (h1 : (h ≥ 0))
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
    (h43 : (yy = (if (g > 0) then 1 else 0)))
    (h44 : (zz = (if (g1 > 0) then 1 else 0)))
    (h45 : ((-(if ((a + 0) ≥ (if ((((4 * m) + 0) - 1) ≥ ((((2 * m) + a) + 0) - h)) then (((4 * m) + 0) - 1) else ((((2 * m) + a) + 0) - h))) then (a + 0) else (if ((((4 * m) + 0) - 1) ≥ ((((2 * m) + a) + 0) - h)) then (((4 * m) + 0) - 1) else ((((2 * m) + a) + 0) - h)))) ≤ (4 * R)))
    (h46 : (a ≥ 1))
    (h47 : (((a + zz) + (4 * sc)) ≥ 0))
    (h48 : (((((2 * (if ((-V) ≤ 0) then 0 else (-V))) - (2 * x)) + loss) - k) ≤ 0))
    (h49 : (((4 * (if ((-V) ≤ 0) then 0 else (-V))) - block) ≤ ((((((7 * x) - g1) - (2 * (loss - k))) + 0) - 0) - 0)))
    (h50 : (block ≥ 0))
    (h51 : (block = (if (g1 > (3 * x)) then (4 * ((if ((((4 * (if ((-V) ≤ 0) then 0 else (-V))) + 0) + (if (((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) ≤ ((((((g1 - x) + sc) + zz) + yd) + e2) + V)) then ((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) else ((((((g1 - x) + sc) + zz) + yd) + e2) + V))) ≥ 0) then (((4 * (if ((-V) ≤ 0) then 0 else (-V))) + 0) + (if (((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) ≤ ((((((g1 - x) + sc) + zz) + yd) + e2) + V)) then ((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) else ((((((g1 - x) + sc) + zz) + yd) + e2) + V))) else 0) / 4)) else 0))) : ((((((109 * x) + (16 * zz)) + (19 * R)) + (10 * block)) + 0) ≥ ((29 * g1) + (40 * (if ((-V) ≤ 0) then 0 else (-V))))) := by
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
  have r1 : (h ≥ 0) := h1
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
  have r43 : (yy = u17) := h43
  have r44 : (zz = u18) := h44
  have r45 : ((-u11) ≤ (4 * R)) := h45
  have r46 : (a ≥ 1) := h46
  have r47 : (((a + zz) + (4 * sc)) ≥ 0) := h47
  have r48 : (((((2 * u19) - (2 * x)) + loss) - k) ≤ 0) := h48
  have r49 : (((4 * u19) - block) ≤ ((((((7 * x) - g1) - (2 * (loss - k))) + 0) - 0) - 0)) := h49
  have r50 : (block ≥ 0) := h50
  have d21a : (u21 ≥ (((4 * u19) + 0) + u20)) := by
    clear * - u21
    unfold u21
    first | (split <;> omega) | omega
  have d22b : (4 > (u21 - (4 * u22))) := by
    clear * - u22
    unfold u22
    first | (split <;> omega) | omega
  have r51 : (block = u23) := h51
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
  have d21c : ((u21 = (((4 * u19) + 0) + u20))) ∨ ((0 = u21)) := by
    clear * - u21
    unfold u21
    first | (split <;> omega) | omega
  have d23c : ((g1 > (3 * x)) ∧ (u23 = (4 * u22))) ∨ ((¬ (g1 > (3 * x))) ∧ (0 = u23)) := by
    clear * - u23
    unfold u23
    first | (split <;> omega) | omega
  exact algebraicCut a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc block u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 d0a d0b r18 r19 d3a r21 r22 d4a r23 d5a r24 d6a r26 r27 r28 r29 d7a d7b r30 d8a d8b r31 d9a d9b r32 r33 r34 r35 r36 d10a d10b d11a d11b r38 d12a d12b d14a r40 d15a r41 r43 r44 r45 r46 r47 r48 r49 r50 d21a d22b r51 d1c r20 d2c d4c d5c d6c d7c d8c d9c r37 d10c d11c d12c d13c r39 d14c d17c d18c d19c d20c d21c d23c
#print axioms siteCutExc
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
