import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
private theorem algebraicCut (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc block u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 : ℤ)
    (r0 : (a ≥ 0))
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
    (d11a : (u11 ≥ (a + 0)))
    (d11b : (u11 ≥ u10))
    (r38 : ((-u11) ≤ (zz + (4 * (R - g1)))))
    (d12a : (u12 ≤ (((h + 1) + 2) - (2 * m))))
    (d12b : (u12 ≤ (((a + 3) + zz) + (4 * (R - g1)))))
    (d14a : (u14 ≤ u0))
    (d14b : (u14 ≤ (th - m)))
    (r40 : ((u14 - 0) ≤ (a + (2 * R))))
    (d15a : ((g1 - (16 * u15)) ≥ 0))
    (r41 : ((g1 - (16 * u15)) = 0))
    (r42 : ((zd - (16 * u16)) = 0))
    (r43 : (yy = u17))
    (r44 : (zz = u18))
    (r45 : ((-u11) ≤ (4 * R)))
    (r46 : (a = 0))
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
    (d23c : ((g1 > (3 * x)) ∧ (u23 = (4 * u22))) ∨ ((¬ (g1 > (3 * x))) ∧ (0 = u23))) : ((((((109 * x) + (16 * zz)) + (19 * R)) + (10 * block)) + 0) ≥ ((29 * g1) + (40 * u19))) := by
  by_contra neg
  rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
  ·
    rcases d12c with d12ch0b0 | d12ch1b0
    ·
      rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
      ·
        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
        ·
          rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
          ·
            rcases d20c with d20ch0b0 | d20ch1b0
            ·
              have cg5raw : 0 ≤ 320 * (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) + (160) := by linarith only [r2,r14,r16]
              have cg5 : 0 ≤ (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) := by clear * - cg5raw; omega
              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
              have cg7raw : 0 ≤ 320 * ((-1:ℤ) + P + ((-9:ℤ) * R) + a + ((-6:ℤ) * block) + ((-2:ℤ) * e2) + (16 * g1) + o + ((-6:ℤ) * u15) + (26 * u19) + ((-2:ℤ) * u22) + ((-1:ℤ) * wp) + ((-71:ℤ) * x) + ((-11:ℤ) * zz)) + (310) := by linarith only [r0,r2,r7,r14,r16,r22,r34,d12b,d15a,r51,negz,d13ch0b0,d23ch0b0z,d23ch0b1]
              have cg7 : 0 ≤ ((-1:ℤ) + P + ((-9:ℤ) * R) + a + ((-6:ℤ) * block) + ((-2:ℤ) * e2) + (16 * g1) + o + ((-6:ℤ) * u15) + (26 * u19) + ((-2:ℤ) * u22) + ((-1:ℤ) * wp) + ((-71:ℤ) * x) + ((-11:ℤ) * zz)) := by clear * - cg7raw; omega
              have cg13raw : 0 ≤ 416 * ((-1:ℤ) + P + R + a + ((-1:ℤ) * block) + ((-3:ℤ) * e2) + g1 + o + ((-3:ℤ) * u15) + (6 * u19) + ((-2:ℤ) * u22) + ((-2:ℤ) * wp) + ((-17:ℤ) * x) + ((-3:ℤ) * zz)) + (394) := by linarith only [r7,r14,r16,r22,r34,d12b,d15a,r51,d13ch0b0,d23ch0b0z,d23ch0b1,cg5,cg7]
              have cg13 : 0 ≤ ((-1:ℤ) + P + R + a + ((-1:ℤ) * block) + ((-3:ℤ) * e2) + g1 + o + ((-3:ℤ) * u15) + (6 * u19) + ((-2:ℤ) * u22) + ((-2:ℤ) * wp) + ((-17:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg13raw; omega
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              have cg16raw : 0 ≤ 96 * ((-4:ℤ) + P + ((-3:ℤ) * e2) + g1 + k + ((-1:ℤ) * kr) + m + o + u12 + ((-5:ℤ) * u15) + ((-2:ℤ) * wp) + ((-2:ℤ) * x) + ((-1:ℤ) * zz)) + (30) := by linarith only [r1,r7,r16,d0bz,r18,r22,r28,r34,d15a,d12ch0b0,d13ch0b0,d23ch0b0z,cg5]
              have cg16 : 0 ≤ ((-4:ℤ) + P + ((-3:ℤ) * e2) + g1 + k + ((-1:ℤ) * kr) + m + o + u12 + ((-5:ℤ) * u15) + ((-2:ℤ) * wp) + ((-2:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg16raw; omega
              have cg17raw : 0 ≤ 96 * ((-5:ℤ) + (2 * P) + (3 * R) + a + ((-5:ℤ) * e2) + ((-1:ℤ) * g1) + k + ((-1:ℤ) * kr) + m + (2 * o) + u12 + ((-10:ℤ) * u15) + (2 * u19) + ((-2:ℤ) * u22) + ((-3:ℤ) * wp) + ((-7:ℤ) * x) + ((-2:ℤ) * zz)) + (86) := by linarith only [r1,r7,r16,d0bz,r18,r22,r28,r34,d12b,d15a,r51,d12ch0b0,d13ch0b0,d23ch0b0z,d23ch0b1,cg5,cg13]
              have cg17 : 0 ≤ ((-5:ℤ) + (2 * P) + (3 * R) + a + ((-5:ℤ) * e2) + ((-1:ℤ) * g1) + k + ((-1:ℤ) * kr) + m + (2 * o) + u12 + ((-10:ℤ) * u15) + (2 * u19) + ((-2:ℤ) * u22) + ((-3:ℤ) * wp) + ((-7:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg17raw; omega
              have cg18raw : 0 ≤ 288 * ((-2:ℤ) + (2 * P) + (3 * R) + a + ((-5:ℤ) * e2) + ((-1:ℤ) * g1) + k + ((-1:ℤ) * kr) + (2 * o) + ((-13:ℤ) * u15) + (2 * u19) + ((-2:ℤ) * u22) + ((-3:ℤ) * wp) + ((-7:ℤ) * x) + ((-2:ℤ) * zz)) + (226) := by linarith only [r7,r16,d0bz,r18,r22,r28,r34,d12b,d15a,r51,d13ch0b0,d23ch0b0z,d23ch0b1,cg5,cg13,cg17]
              have cg18 : 0 ≤ ((-2:ℤ) + (2 * P) + (3 * R) + a + ((-5:ℤ) * e2) + ((-1:ℤ) * g1) + k + ((-1:ℤ) * kr) + (2 * o) + ((-13:ℤ) * u15) + (2 * u19) + ((-2:ℤ) * u22) + ((-3:ℤ) * wp) + ((-7:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg18raw; omega
              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
              have cg22raw : 0 ≤ 10176 * ((-1:ℤ) + (3 * P) + ((-14:ℤ) * R) + V + ((-8:ℤ) * block) + ((-6:ℤ) * e2) + (23 * g1) + ((-1:ℤ) * kr) + (2 * o) + ((-1:ℤ) * sc) + ((-13:ℤ) * u15) + (31 * u19) + u22 + ((-5:ℤ) * wp) + ((-92:ℤ) * x) + ((-15:ℤ) * zz)) + (5110) := by linarith only [r0,r2,r6,r7,r16,r22,r28,r34,r35,r36,d15a,d21a,d22bz,r51,negz,d23ch0b0z,d23ch0b1,d20ch0b0,cg5,cg18]
              have cg22 : 0 ≤ ((-1:ℤ) + (3 * P) + ((-14:ℤ) * R) + V + ((-8:ℤ) * block) + ((-6:ℤ) * e2) + (23 * g1) + ((-1:ℤ) * kr) + (2 * o) + ((-1:ℤ) * sc) + ((-13:ℤ) * u15) + (31 * u19) + u22 + ((-5:ℤ) * wp) + ((-92:ℤ) * x) + ((-15:ℤ) * zz)) := by clear * - cg22raw; omega
              have cg24raw : 0 ≤ 10176 * ((2 * P) + ((-8:ℤ) * R) + V + ((-4:ℤ) * block) + ((-4:ℤ) * e2) + (13 * g1) + ((-1:ℤ) * kr) + (2 * o) + ((-1:ℤ) * sc) + ((-13:ℤ) * u15) + (17 * u19) + ((-1:ℤ) * u22) + ((-3:ℤ) * wp) + ((-52:ℤ) * x) + ((-9:ℤ) * zz)) + (5154) := by linarith only [r0,r2,r6,r7,r16,r22,r28,r34,r35,r36,d15a,d21a,d22bz,r51,negz,d23ch0b0z,d23ch0b1,d20ch0b0,cg5,cg18]
              have cg24 : 0 ≤ ((2 * P) + ((-8:ℤ) * R) + V + ((-4:ℤ) * block) + ((-4:ℤ) * e2) + (13 * g1) + ((-1:ℤ) * kr) + (2 * o) + ((-1:ℤ) * sc) + ((-13:ℤ) * u15) + (17 * u19) + ((-1:ℤ) * u22) + ((-3:ℤ) * wp) + ((-52:ℤ) * x) + ((-9:ℤ) * zz)) := by clear * - cg24raw; omega
              have cg30raw : 0 ≤ 832 * ((-2:ℤ) + (3 * P) + ((-14:ℤ) * R) + V + ((-7:ℤ) * block) + ((-4:ℤ) * e2) + (23 * g1) + ((-2:ℤ) * kr) + (2 * o) + ((-10:ℤ) * u15) + (29 * u19) + ((-1:ℤ) * u22) + ((-4:ℤ) * wp) + ((-84:ℤ) * x) + ((-13:ℤ) * zz)) + (230) := by linarith only [r2,r7,r16,r22,r28,r34,r35,r36,d15a,r51,negz,d23ch0b0z,d23ch0b1,cg5,cg22,cg24]
              have cg30 : 0 ≤ ((-2:ℤ) + (3 * P) + ((-14:ℤ) * R) + V + ((-7:ℤ) * block) + ((-4:ℤ) * e2) + (23 * g1) + ((-2:ℤ) * kr) + (2 * o) + ((-10:ℤ) * u15) + (29 * u19) + ((-1:ℤ) * u22) + ((-4:ℤ) * wp) + ((-84:ℤ) * x) + ((-13:ℤ) * zz)) := by clear * - cg30raw; omega
              have cg52raw : 0 ≤ 44 * ((-4:ℤ) + (2 * P) + ((-5:ℤ) * e2) + g1 + (2 * k) + ((-2:ℤ) * kr) + (2 * o) + u12 + ((-13:ℤ) * u15) + ((-3:ℤ) * wp) + ((-2:ℤ) * zz)) + (32) := by linarith only [r1,r7,r16,d0bz,r18,r22,r28,r34,d15a,d12ch0b0,d13ch0b0,cg5,cg16]
              have cg52 : 0 ≤ ((-4:ℤ) + (2 * P) + ((-5:ℤ) * e2) + g1 + (2 * k) + ((-2:ℤ) * kr) + (2 * o) + u12 + ((-13:ℤ) * u15) + ((-3:ℤ) * wp) + ((-2:ℤ) * zz)) := by clear * - cg52raw; omega
              have cg56raw : 0 ≤ 704 * ((-2:ℤ) + (2 * P) + ((-20:ℤ) * R) + V + ((-10:ℤ) * block) + ((-7:ℤ) * e2) + (32 * g1) + ((-2:ℤ) * kr) + (3 * o) + ((-19:ℤ) * u15) + (42 * u19) + ((-2:ℤ) * u22) + ((-4:ℤ) * wp) + ((-117:ℤ) * x) + ((-20:ℤ) * zz)) + (586) := by linarith only [r6,r7,r16,r22,r28,r34,r35,r36,d15a,d21a,d22bz,r51,negz,d23ch0b0z,d23ch0b1,d20ch0b0,cg5,cg18,cg22,cg30]
              have cg56 : 0 ≤ ((-2:ℤ) + (2 * P) + ((-20:ℤ) * R) + V + ((-10:ℤ) * block) + ((-7:ℤ) * e2) + (32 * g1) + ((-2:ℤ) * kr) + (3 * o) + ((-19:ℤ) * u15) + (42 * u19) + ((-2:ℤ) * u22) + ((-4:ℤ) * wp) + ((-117:ℤ) * x) + ((-20:ℤ) * zz)) := by clear * - cg56raw; omega
              have cg63raw : 0 ≤ 128 * ((-6:ℤ) + (3 * P) + ((-10:ℤ) * R) + V + ((-5:ℤ) * block) + ((-10:ℤ) * e2) + (18 * g1) + (2 * k) + ((-3:ℤ) * kr) + (4 * o) + u12 + ((-27:ℤ) * u15) + (21 * u19) + ((-1:ℤ) * u22) + ((-6:ℤ) * wp) + ((-59:ℤ) * x) + ((-13:ℤ) * zz)) + (126) := by linarith only [r1,r7,r14,r16,d0bz,r18,r22,r34,r35,d15a,d12ch0b0,d23ch0b0z,cg5,cg52,cg56]
              have cg63 : 0 ≤ ((-6:ℤ) + (3 * P) + ((-10:ℤ) * R) + V + ((-5:ℤ) * block) + ((-10:ℤ) * e2) + (18 * g1) + (2 * k) + ((-3:ℤ) * kr) + (4 * o) + u12 + ((-27:ℤ) * u15) + (21 * u19) + ((-1:ℤ) * u22) + ((-6:ℤ) * wp) + ((-59:ℤ) * x) + ((-13:ℤ) * zz)) := by clear * - cg63raw; omega
              have cg78raw : 0 ≤ 66 * ((-2:ℤ) + (3 * P) + ((-27:ℤ) * R) + (2 * V) + ((-15:ℤ) * block) + ((-8:ℤ) * e2) + (43 * g1) + k + ((-3:ℤ) * kr) + (3 * o) + ((-1:ℤ) * sc) + ((-23:ℤ) * u15) + (59 * u19) + u22 + ((-5:ℤ) * wp) + ((-162:ℤ) * x) + ((-27:ℤ) * zz)) + (60) := by linarith only [r2,r6,r7,r16,r22,r34,r35,r36,d12b,d15a,d21a,d22bz,negz,d20ch0b0,cg5,cg52,cg56,cg63]
              have cg78 : 0 ≤ ((-2:ℤ) + (3 * P) + ((-27:ℤ) * R) + (2 * V) + ((-15:ℤ) * block) + ((-8:ℤ) * e2) + (43 * g1) + k + ((-3:ℤ) * kr) + (3 * o) + ((-1:ℤ) * sc) + ((-23:ℤ) * u15) + (59 * u19) + u22 + ((-5:ℤ) * wp) + ((-162:ℤ) * x) + ((-27:ℤ) * zz)) := by clear * - cg78raw; omega
              have cg94raw : 0 ≤ 32 * ((-1:ℤ) + P + ((-2:ℤ) * e2) + g1 + o + ((-14:ℤ) * u15) + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) + (28) := by linarith only [r7,r16,r22,r34,d15a,d23ch0b0z,cg5]
              have cg94 : 0 ≤ ((-1:ℤ) + P + ((-2:ℤ) * e2) + g1 + o + ((-14:ℤ) * u15) + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg94raw; omega
              linarith only [cg94,cg78,cg52,d20ch0b0,d23ch0b1,d23ch0b0z,d12ch0b0,r51,d22bz,d21a,r41,d12b,r36,r35,r34,r28,r22,r18,d0bz,r16,r7,r6,r1,r2,r0]
            ·
              by_cases sp97 : (block ≤ (-1:ℤ))
              ·
                have cg99raw : 0 ≤ 2 * (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) + (1) := by linarith only [r2,r14,r16]
                have cg99 : 0 ≤ (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) := by clear * - cg99raw; omega
                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                have cg106raw : 0 ≤ 80 * (2 + P + ((-1:ℤ) * R) + block + ((-2:ℤ) * e2) + fw + (2 * k) + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + o + ((-8:ℤ) * u15) + ((-6:ℤ) * u19) + (2 * u22) + ((-1:ℤ) * wp) + (8 * x) + ((-1:ℤ) * zz)) + (32) := by linarith only [r2,r5,r7,r9,r13,r16,d0bz,r18,r22,r27,r28,r33,r34,r35,r36,d15a,r49,d21a,d22bz,r51,d20ch1b0,d23ch0b1]
                have cg106 : 0 ≤ (2 + P + ((-1:ℤ) * R) + block + ((-2:ℤ) * e2) + fw + (2 * k) + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + o + ((-8:ℤ) * u15) + ((-6:ℤ) * u19) + (2 * u22) + ((-1:ℤ) * wp) + (8 * x) + ((-1:ℤ) * zz)) := by clear * - cg106raw; omega
                have cg114raw : 0 ≤ 96 * (P + ((-1:ℤ) * R) + V + block + ((-2:ℤ) * e2) + fw + g1 + (2 * k) + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + o + ((-12:ℤ) * u15) + ((-3:ℤ) * u19) + ((-1:ℤ) * u22) + ((-1:ℤ) * wp) + (5 * x) + ((-1:ℤ) * zz)) + (48) := by linarith only [r7,r9,r16,d0bz,r18,r27,r28,r35,d15a,r49,r51,d19ch0b0,d23ch0b1,cg106]
                have cg114 : 0 ≤ (P + ((-1:ℤ) * R) + V + block + ((-2:ℤ) * e2) + fw + g1 + (2 * k) + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + o + ((-12:ℤ) * u15) + ((-3:ℤ) * u19) + ((-1:ℤ) * u22) + ((-1:ℤ) * wp) + (5 * x) + ((-1:ℤ) * zz)) := by clear * - cg114raw; omega
                have cg118raw : 0 ≤ 112 * (P + ((-1:ℤ) * R) + block + ((-3:ℤ) * e2) + (2 * fw) + (2 * k) + ((-1:ℤ) * kr) + ((-2:ℤ) * loss) + (2 * o) + ((-4:ℤ) * u15) + ((-5:ℤ) * u19) + u22 + ((-3:ℤ) * wp) + (8 * x)) + (96) := by linarith only [r2,r5,r7,r13,r16,r19,r22,r27,r28,r33,r34,r35,r36,d15a,r49,d21a,d22bz,r51,d20ch1b0,d1ch0b1,d23ch0b1]
                have cg118 : 0 ≤ (P + ((-1:ℤ) * R) + block + ((-3:ℤ) * e2) + (2 * fw) + (2 * k) + ((-1:ℤ) * kr) + ((-2:ℤ) * loss) + (2 * o) + ((-4:ℤ) * u15) + ((-5:ℤ) * u19) + u22 + ((-3:ℤ) * wp) + (8 * x)) := by clear * - cg118raw; omega
                have cg119raw : 0 ≤ 112 * (1 + P + ((-1:ℤ) * R) + block + ((-2:ℤ) * e2) + (2 * fw) + k + ((-1:ℤ) * kr) + ((-1:ℤ) * loss) + (2 * o) + ((-4:ℤ) * u15) + ((-5:ℤ) * u19) + u22 + ((-1:ℤ) * wp) + (7 * x) + ((-1:ℤ) * zz)) + (80) := by linarith only [r2,r5,r7,r13,r16,r19,r22,r27,r28,r33,r34,r35,r36,d15a,r49,d21a,d22bz,r51,d20ch1b0,d1ch0b1,d23ch0b1]
                have cg119 : 0 ≤ (1 + P + ((-1:ℤ) * R) + block + ((-2:ℤ) * e2) + (2 * fw) + k + ((-1:ℤ) * kr) + ((-1:ℤ) * loss) + (2 * o) + ((-4:ℤ) * u15) + ((-5:ℤ) * u19) + u22 + ((-1:ℤ) * wp) + (7 * x) + ((-1:ℤ) * zz)) := by clear * - cg119raw; omega
                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have cg123raw : 0 ≤ 376 * ((-1:ℤ) + P + a + block + ((-2:ℤ) * e2) + (2 * fw) + (2 * k) + ((-1:ℤ) * loss) + o + ((-8:ℤ) * u15) + ((-2:ℤ) * u19) + ((-2:ℤ) * u22) + ((-2:ℤ) * wp) + (3 * x) + ((-1:ℤ) * zz)) + (368) := by linarith only [r7,r11,r15,r16,d0bz,r18,r19,r22,r27,r33,r34,d12b,d15a,r46,r49,r51,negz,d1ch0b1,d12ch0b0,d23ch0b1,cg99]
                have cg123 : 0 ≤ ((-1:ℤ) + P + a + block + ((-2:ℤ) * e2) + (2 * fw) + (2 * k) + ((-1:ℤ) * loss) + o + ((-8:ℤ) * u15) + ((-2:ℤ) * u19) + ((-2:ℤ) * u22) + ((-2:ℤ) * wp) + (3 * x) + ((-1:ℤ) * zz)) := by clear * - cg123raw; omega
                have cg127raw : 0 ≤ 108 * ((-1:ℤ) + (2 * P) + ((-1:ℤ) * R) + V + a + block + ((-3:ℤ) * e2) + (3 * fw) + g1 + (2 * k) + ((-3:ℤ) * kr) + (2 * o) + ((-8:ℤ) * u15) + ((-2:ℤ) * u19) + ((-2:ℤ) * u22) + ((-3:ℤ) * wp) + (5 * x) + ((-1:ℤ) * zz)) + (92) := by linarith only [r7,r16,r22,r27,r28,r33,r34,r35,d15a,r46,r51,d23ch0b1,cg99,cg114,cg118,cg119,cg123]
                have cg127 : 0 ≤ ((-1:ℤ) + (2 * P) + ((-1:ℤ) * R) + V + a + block + ((-3:ℤ) * e2) + (3 * fw) + g1 + (2 * k) + ((-3:ℤ) * kr) + (2 * o) + ((-8:ℤ) * u15) + ((-2:ℤ) * u19) + ((-2:ℤ) * u22) + ((-3:ℤ) * wp) + (5 * x) + ((-1:ℤ) * zz)) := by clear * - cg127raw; omega
                have cg131raw : 0 ≤ 8 * ((-1:ℤ) + ((-10:ℤ) * R) + ((-5:ℤ) * block) + ((-2:ℤ) * e2) + fw + (15 * g1) + o + (20 * u19) + ((-1:ℤ) * wp) + ((-54:ℤ) * x) + ((-8:ℤ) * zz)) + (4) := by linarith only [r13,r16,r19,r27,r33,r34,negz,d1ch0b1]
                have cg131 : 0 ≤ ((-1:ℤ) + ((-10:ℤ) * R) + ((-5:ℤ) * block) + ((-2:ℤ) * e2) + fw + (15 * g1) + o + (20 * u19) + ((-1:ℤ) * wp) + ((-54:ℤ) * x) + ((-8:ℤ) * zz)) := by clear * - cg131raw; omega
                have cg147raw : 0 ≤ 80 * ((-1:ℤ) + P + ((-3:ℤ) * R) + ((-1:ℤ) * block) + ((-3:ℤ) * e2) + (2 * fw) + (5 * g1) + (2 * o) + ((-8:ℤ) * u15) + (6 * u19) + ((-2:ℤ) * u22) + ((-2:ℤ) * wp) + ((-16:ℤ) * x) + ((-3:ℤ) * zz)) + (56) := by linarith only [r2,r7,r13,r16,r19,r22,r33,r34,d15a,r51,d1ch0b1,d23ch0b1,cg131]
                have cg147 : 0 ≤ ((-1:ℤ) + P + ((-3:ℤ) * R) + ((-1:ℤ) * block) + ((-3:ℤ) * e2) + (2 * fw) + (5 * g1) + (2 * o) + ((-8:ℤ) * u15) + (6 * u19) + ((-2:ℤ) * u22) + ((-2:ℤ) * wp) + ((-16:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg147raw; omega
                have cg151raw : 0 ≤ 24 * ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + fw + (2 * g1) + o + ((-8:ℤ) * u15) + (2 * u19) + ((-2:ℤ) * u22) + ((-2:ℤ) * wp) + ((-5:ℤ) * x) + ((-1:ℤ) * zz)) + (16) := by linarith only [r2,r7,r13,r16,r19,r22,r33,r34,d15a,r51,d1ch0b1,d23ch0b1,cg147]
                have cg151 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + fw + (2 * g1) + o + ((-8:ℤ) * u15) + (2 * u19) + ((-2:ℤ) * u22) + ((-2:ℤ) * wp) + ((-5:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg151raw; omega
                have cg154raw : 0 ≤ 232 * (P + ((-1:ℤ) * R) + ((-1:ℤ) * e2) + (2 * g1) + k + ((-2:ℤ) * kr) + o + ((-12:ℤ) * u15) + u19 + ((-1:ℤ) * u22) + ((-1:ℤ) * wp) + ((-4:ℤ) * x)) + (116) := by linarith only [r2,r5,r7,r9,r13,r16,d0bz,r18,r22,r28,r34,r35,r36,d15a,d21a,d22bz,r51,negz,d20ch1b0,d23ch0b1]
                have cg154 : 0 ≤ (P + ((-1:ℤ) * R) + ((-1:ℤ) * e2) + (2 * g1) + k + ((-2:ℤ) * kr) + o + ((-12:ℤ) * u15) + u19 + ((-1:ℤ) * u22) + ((-1:ℤ) * wp) + ((-4:ℤ) * x)) := by clear * - cg154raw; omega
                linarith only [cg151,r34,r28,d22bz,r51,d20ch1b0,d23ch0b1,r18,r46,cg99,r41,d0bz,r35,d21a,cg127,r5,r7,r27,cg154,r9,r22,r16,r36]
              ·
                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                have cg167raw : 0 ≤ 80 * (1 + P + ((-1:ℤ) * R) + block + ((-2:ℤ) * e2) + fw + g1 + k + ((-2:ℤ) * kr) + o + ((-4:ℤ) * u15) + ((-1:ℤ) * u19) + ((-3:ℤ) * u22) + ((-1:ℤ) * wp) + x + ((-2:ℤ) * zz)) + (45) := by linarith only [r2,r5,r7,r9,r14,r16,d0bz,r18,r22,r27,r28,r33,r34,r35,r36,d15a,r49,d21a,d22bz,r51,d20ch1b0,d23ch0b1]
                have cg167 : 0 ≤ (1 + P + ((-1:ℤ) * R) + block + ((-2:ℤ) * e2) + fw + g1 + k + ((-2:ℤ) * kr) + o + ((-4:ℤ) * u15) + ((-1:ℤ) * u19) + ((-3:ℤ) * u22) + ((-1:ℤ) * wp) + x + ((-2:ℤ) * zz)) := by clear * - cg167raw; omega
                have cg168raw : 0 ≤ 80 * (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) + (40) := by linarith only [r2,r14,r16]
                have cg168 : 0 ≤ (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) := by clear * - cg168raw; omega
                have cg169raw : 0 ≤ 80 * (1 + P + ((-1:ℤ) * R) + block + ((-3:ℤ) * e2) + fw + (2 * k) + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + o + ((-4:ℤ) * u15) + ((-5:ℤ) * u19) + u22 + ((-3:ℤ) * wp) + (7 * x) + ((-1:ℤ) * zz)) + (65) := by linarith only [r2,r5,r7,r9,r14,r16,d0bz,r18,r22,r27,r28,r33,r34,r35,r36,d15a,r49,d21a,d22bz,r51,d20ch1b0,d23ch0b1]
                have cg169 : 0 ≤ (1 + P + ((-1:ℤ) * R) + block + ((-3:ℤ) * e2) + fw + (2 * k) + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + o + ((-4:ℤ) * u15) + ((-5:ℤ) * u19) + u22 + ((-3:ℤ) * wp) + (7 * x) + ((-1:ℤ) * zz)) := by clear * - cg169raw; omega
                have cg170raw : 0 ≤ 48 * (P + ((-1:ℤ) * R) + block + ((-3:ℤ) * e2) + (2 * fw) + g1 + k + ((-1:ℤ) * kr) + (2 * o) + ((-8:ℤ) * u15) + ((-2:ℤ) * u19) + ((-2:ℤ) * u22) + ((-3:ℤ) * wp) + (3 * x)) + (16) := by linarith only [r2,r7,r13,r16,r22,r27,r28,r33,r34,d15a,r49,r51,d23ch0b1,cg169]
                have cg170 : 0 ≤ (P + ((-1:ℤ) * R) + block + ((-3:ℤ) * e2) + (2 * fw) + g1 + k + ((-1:ℤ) * kr) + (2 * o) + ((-8:ℤ) * u15) + ((-2:ℤ) * u19) + ((-2:ℤ) * u22) + ((-3:ℤ) * wp) + (3 * x)) := by clear * - cg170raw; omega
                have cg171raw : 0 ≤ 48 * (P + ((-1:ℤ) * R) + block + ((-3:ℤ) * e2) + fw + g1 + (2 * k) + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + o + ((-16:ℤ) * u15) + ((-4:ℤ) * u19) + ((-3:ℤ) * wp) + (6 * x)) + (32) := by linarith only [r2,r7,r13,r16,r22,r27,r28,r34,d15a,r49,r51,d23ch0b1,cg169]
                have cg171 : 0 ≤ (P + ((-1:ℤ) * R) + block + ((-3:ℤ) * e2) + fw + g1 + (2 * k) + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + o + ((-16:ℤ) * u15) + ((-4:ℤ) * u19) + ((-3:ℤ) * wp) + (6 * x)) := by clear * - cg171raw; omega
                have cg172raw : 0 ≤ 48 * ((2 * P) + ((-1:ℤ) * R) + (2 * block) + ((-4:ℤ) * e2) + (2 * fw) + (4 * k) + ((-3:ℤ) * kr) + ((-2:ℤ) * loss) + (2 * o) + ((-12:ℤ) * u15) + ((-7:ℤ) * u19) + ((-1:ℤ) * u22) + ((-4:ℤ) * wp) + (12 * x) + ((-1:ℤ) * zz)) + (32) := by linarith only [r2,r7,r13,r16,r22,r27,r28,r33,r34,d15a,r49,r51,d23ch0b1,cg169]
                have cg172 : 0 ≤ ((2 * P) + ((-1:ℤ) * R) + (2 * block) + ((-4:ℤ) * e2) + (2 * fw) + (4 * k) + ((-3:ℤ) * kr) + ((-2:ℤ) * loss) + (2 * o) + ((-12:ℤ) * u15) + ((-7:ℤ) * u19) + ((-1:ℤ) * u22) + ((-4:ℤ) * wp) + (12 * x) + ((-1:ℤ) * zz)) := by clear * - cg172raw; omega
                have cg174raw : 0 ≤ 20 * ((3 * P) + ((-2:ℤ) * R) + V + (2 * block) + ((-7:ℤ) * e2) + (3 * fw) + (2 * g1) + (4 * k) + ((-5:ℤ) * kr) + ((-1:ℤ) * loss) + (3 * o) + ((-20:ℤ) * u15) + ((-5:ℤ) * u19) + ((-3:ℤ) * u22) + ((-6:ℤ) * wp) + (9 * x) + ((-3:ℤ) * zz)) + (16) := by linarith only [r7,r9,r16,d0bz,r18,r22,r27,r28,r33,r34,r35,d15a,d19ch0b0,cg167,cg172]
                have cg174 : 0 ≤ ((3 * P) + ((-2:ℤ) * R) + V + (2 * block) + ((-7:ℤ) * e2) + (3 * fw) + (2 * g1) + (4 * k) + ((-5:ℤ) * kr) + ((-1:ℤ) * loss) + (3 * o) + ((-20:ℤ) * u15) + ((-5:ℤ) * u19) + ((-3:ℤ) * u22) + ((-6:ℤ) * wp) + (9 * x) + ((-3:ℤ) * zz)) := by clear * - cg174raw; omega
                have cg178raw : 0 ≤ 88 * ((3 * P) + ((-2:ℤ) * R) + V + (2 * block) + ((-6:ℤ) * e2) + (4 * fw) + (2 * g1) + (3 * k) + ((-5:ℤ) * kr) + (3 * o) + ((-16:ℤ) * u15) + ((-4:ℤ) * u19) + ((-4:ℤ) * u22) + ((-6:ℤ) * wp) + (8 * x) + ((-2:ℤ) * zz)) + (36) := by linarith only [r5,r7,r16,r19,r22,r27,r28,r33,r34,r35,r36,d15a,d21a,d22bz,r51,d20ch1b0,d1ch0b1,d23ch0b1,cg168,cg171,cg174]
                have cg178 : 0 ≤ ((3 * P) + ((-2:ℤ) * R) + V + (2 * block) + ((-6:ℤ) * e2) + (4 * fw) + (2 * g1) + (3 * k) + ((-5:ℤ) * kr) + (3 * o) + ((-16:ℤ) * u15) + ((-4:ℤ) * u19) + ((-4:ℤ) * u22) + ((-6:ℤ) * wp) + (8 * x) + ((-2:ℤ) * zz)) := by clear * - cg178raw; omega
                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have cg181raw : 0 ≤ 232 * (1 + P + ((-19:ℤ) * R) + ((-9:ℤ) * block) + ((-4:ℤ) * e2) + (28 * g1) + ((-2:ℤ) * kr) + o + ((-4:ℤ) * u15) + (35 * u19) + u22 + ((-2:ℤ) * wp) + ((-101:ℤ) * x) + ((-17:ℤ) * zz)) + (116) := by linarith only [r2,r5,r7,r9,r13,r16,d0bz,r18,r22,r28,r34,r35,r36,d15a,d21a,d22bz,r51,negz,d20ch1b0,d23ch0b1]
                have cg181 : 0 ≤ (1 + P + ((-19:ℤ) * R) + ((-9:ℤ) * block) + ((-4:ℤ) * e2) + (28 * g1) + ((-2:ℤ) * kr) + o + ((-4:ℤ) * u15) + (35 * u19) + u22 + ((-2:ℤ) * wp) + ((-101:ℤ) * x) + ((-17:ℤ) * zz)) := by clear * - cg181raw; omega
                have cg183raw : 0 ≤ 232 * (P + ((-1:ℤ) * R) + ((-1:ℤ) * e2) + (2 * g1) + k + ((-1:ℤ) * kr) + o + ((-12:ℤ) * u15) + u19 + ((-1:ℤ) * u22) + ((-1:ℤ) * wp) + ((-4:ℤ) * x)) + (116) := by linarith only [r2,r5,r7,r9,r13,r16,d0bz,r18,r22,r28,r34,r35,r36,d15a,d21a,d22bz,r51,negz,d20ch1b0,d23ch0b1]
                have cg183 : 0 ≤ (P + ((-1:ℤ) * R) + ((-1:ℤ) * e2) + (2 * g1) + k + ((-1:ℤ) * kr) + o + ((-12:ℤ) * u15) + u19 + ((-1:ℤ) * u22) + ((-1:ℤ) * wp) + ((-4:ℤ) * x)) := by clear * - cg183raw; omega
                have cg184raw : 0 ≤ 56 * (1 + (2 * P) + ((-2:ℤ) * R) + block + ((-5:ℤ) * e2) + (2 * fw) + (2 * g1) + k + ((-3:ℤ) * kr) + (3 * o) + ((-16:ℤ) * u15) + ((-4:ℤ) * u19) + ((-5:ℤ) * wp) + (4 * x)) + (52) := by linarith only [r2,r5,r7,r13,r16,r22,r27,r28,r34,r35,r36,d15a,d21a,d22bz,r51,d20ch1b0,d23ch0b1,cg170,cg183]
                have cg184 : 0 ≤ (1 + (2 * P) + ((-2:ℤ) * R) + block + ((-5:ℤ) * e2) + (2 * fw) + (2 * g1) + k + ((-3:ℤ) * kr) + (3 * o) + ((-16:ℤ) * u15) + ((-4:ℤ) * u19) + ((-5:ℤ) * wp) + (4 * x)) := by clear * - cg184raw; omega
                have cg185raw : 0 ≤ 56 * ((2 * P) + ((-2:ℤ) * R) + block + ((-5:ℤ) * e2) + (2 * fw) + (2 * g1) + k + ((-2:ℤ) * kr) + (3 * o) + ((-8:ℤ) * u15) + ((-2:ℤ) * u19) + ((-2:ℤ) * u22) + ((-5:ℤ) * wp) + (2 * x)) + (48) := by linarith only [r2,r5,r7,r13,r16,r22,r27,r28,r34,r35,r36,d21a,d22bz,r51,d20ch1b0,d23ch0b1,cg170,cg183]
                have cg185 : 0 ≤ ((2 * P) + ((-2:ℤ) * R) + block + ((-5:ℤ) * e2) + (2 * fw) + (2 * g1) + k + ((-2:ℤ) * kr) + (3 * o) + ((-8:ℤ) * u15) + ((-2:ℤ) * u19) + ((-2:ℤ) * u22) + ((-5:ℤ) * wp) + (2 * x)) := by clear * - cg185raw; omega
                have cg191raw : 0 ≤ 428 * ((-1:ℤ) + (3 * P) + R + V + (2 * a) + (2 * block) + ((-7:ℤ) * e2) + (3 * fw) + (2 * k) + ((-4:ℤ) * kr) + m + (2 * o) + u0 + ((-24:ℤ) * u15) + ((-2:ℤ) * u19) + ((-6:ℤ) * u22) + ((-6:ℤ) * wp) + (5 * x) + ((-2:ℤ) * zz)) + (426) := by linarith only [r7,r11,r15,r16,d0bz,r19,r22,r27,r28,r33,r34,r35,d12b,d15a,r46,r51,negz,d1ch0b1,d12ch0b0,d23ch0b1,cg168,cg178,cg185]
                have cg191 : 0 ≤ ((-1:ℤ) + (3 * P) + R + V + (2 * a) + (2 * block) + ((-7:ℤ) * e2) + (3 * fw) + (2 * k) + ((-4:ℤ) * kr) + m + (2 * o) + u0 + ((-24:ℤ) * u15) + ((-2:ℤ) * u19) + ((-6:ℤ) * u22) + ((-6:ℤ) * wp) + (5 * x) + ((-2:ℤ) * zz)) := by clear * - cg191raw; omega
                have cg192raw : 0 ≤ 4 * ((-1:ℤ) + (2 * P) + V + a + block + ((-6:ℤ) * e2) + (2 * fw) + g1 + (2 * k) + ((-4:ℤ) * kr) + (2 * o) + u0 + ((-20:ℤ) * u15) + ((-1:ℤ) * u19) + ((-3:ℤ) * u22) + ((-5:ℤ) * wp) + (4 * x) + ((-2:ℤ) * zz)) + (2) := by linarith only [r16,d0bz,r18,r22,r27,r28,r34,r35,d15a,cg168,cg191]
                have cg192 : 0 ≤ ((-1:ℤ) + (2 * P) + V + a + block + ((-6:ℤ) * e2) + (2 * fw) + g1 + (2 * k) + ((-4:ℤ) * kr) + (2 * o) + u0 + ((-20:ℤ) * u15) + ((-1:ℤ) * u19) + ((-3:ℤ) * u22) + ((-5:ℤ) * wp) + (4 * x) + ((-2:ℤ) * zz)) := by clear * - cg192raw; omega
                have cg197raw : 0 ≤ 856 * ((-1:ℤ) + (3 * P) + ((-2:ℤ) * R) + V + a + (2 * block) + ((-7:ℤ) * e2) + (4 * fw) + (3 * g1) + (2 * k) + ((-4:ℤ) * kr) + (4 * o) + ((-24:ℤ) * u15) + ((-2:ℤ) * u19) + ((-6:ℤ) * u22) + ((-7:ℤ) * wp) + (4 * x) + ((-1:ℤ) * zz)) + (638) := by linarith only [r7,r16,d0bz,r18,r19,r22,r27,r28,r33,r34,r35,d15a,r46,r51,negz,d1ch0b1,d23ch0b1,cg168,cg185,cg191]
                have cg197 : 0 ≤ ((-1:ℤ) + (3 * P) + ((-2:ℤ) * R) + V + a + (2 * block) + ((-7:ℤ) * e2) + (4 * fw) + (3 * g1) + (2 * k) + ((-4:ℤ) * kr) + (4 * o) + ((-24:ℤ) * u15) + ((-2:ℤ) * u19) + ((-6:ℤ) * u22) + ((-7:ℤ) * wp) + (4 * x) + ((-1:ℤ) * zz)) := by clear * - cg197raw; omega
                have cg198raw : 0 ≤ 582 * ((-1:ℤ) + (4 * P) + ((-4:ℤ) * R) + V + a + block + ((-9:ℤ) * e2) + (6 * fw) + (6 * g1) + (2 * k) + ((-5:ℤ) * kr) + (5 * o) + ((-32:ℤ) * u15) + ((-4:ℤ) * u22) + ((-9:ℤ) * wp) + ((-2:ℤ) * x) + ((-3:ℤ) * zz)) + (542) := by linarith only [r5,r7,r16,r19,r22,r27,r28,r33,r34,r35,r36,d15a,r46,d21a,d22bz,r51,d20ch1b0,d1ch0b1,d23ch0b1,cg168,cg181,cg197]
                have cg198 : 0 ≤ ((-1:ℤ) + (4 * P) + ((-4:ℤ) * R) + V + a + block + ((-9:ℤ) * e2) + (6 * fw) + (6 * g1) + (2 * k) + ((-5:ℤ) * kr) + (5 * o) + ((-32:ℤ) * u15) + ((-4:ℤ) * u22) + ((-9:ℤ) * wp) + ((-2:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg198raw; omega
                have cg199raw : 0 ≤ 582 * ((3 * P) + ((-5:ℤ) * R) + V + a + ((-7:ℤ) * e2) + (5 * fw) + (7 * g1) + k + ((-4:ℤ) * kr) + (4 * o) + ((-24:ℤ) * u15) + (2 * u19) + ((-2:ℤ) * u22) + ((-7:ℤ) * wp) + ((-9:ℤ) * x) + ((-4:ℤ) * zz)) + (502) := by linarith only [r5,r7,r16,r19,r22,r27,r28,r33,r34,r35,r36,d15a,r46,d21a,d22bz,r51,d20ch1b0,d1ch0b1,d23ch0b1,cg168,cg181,cg197]
                have cg199 : 0 ≤ ((3 * P) + ((-5:ℤ) * R) + V + a + ((-7:ℤ) * e2) + (5 * fw) + (7 * g1) + k + ((-4:ℤ) * kr) + (4 * o) + ((-24:ℤ) * u15) + (2 * u19) + ((-2:ℤ) * u22) + ((-7:ℤ) * wp) + ((-9:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg199raw; omega
                have cg204raw : 0 ≤ 284 * ((-2:ℤ) + (4 * P) + ((-6:ℤ) * R) + (2 * V) + (2 * a) + block + ((-13:ℤ) * e2) + (6 * fw) + (10 * g1) + (3 * k) + ((-7:ℤ) * kr) + (6 * o) + ((-48:ℤ) * u15) + (4 * u19) + ((-8:ℤ) * u22) + ((-11:ℤ) * wp) + ((-10:ℤ) * x) + ((-7:ℤ) * zz)) + (262) := by linarith only [r7,r16,r18,r22,r27,r28,r34,r35,d15a,r46,r51,d23ch0b1,cg168,cg181,cg192,cg198,cg199]
                have cg204 : 0 ≤ ((-2:ℤ) + (4 * P) + ((-6:ℤ) * R) + (2 * V) + (2 * a) + block + ((-13:ℤ) * e2) + (6 * fw) + (10 * g1) + (3 * k) + ((-7:ℤ) * kr) + (6 * o) + ((-48:ℤ) * u15) + (4 * u19) + ((-8:ℤ) * u22) + ((-11:ℤ) * wp) + ((-10:ℤ) * x) + ((-7:ℤ) * zz)) := by clear * - cg204raw; omega
                linarith only [r34,r28,d22bz,r51,d20ch1b0,d23ch0b1,r18,r46,r41,d0bz,cg184,cg192,r35,d21a,cg204,cg168,r5,r7,r27,r9,r22,r16,r36]
          ·
            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
            linarith only [r46,negz,d12b,r13,d19ch0b1,r4,d23ch1b0z,d13ch0b0,r50]
        ·
          rcases d5c with d5ch0b0 | d5ch1b0
          ·
            rcases d4c with d4ch0b0 | d4ch1b0
            ·
              rcases d8c with d8ch0b0 | d8ch1b0
              ·
                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                linarith only [r3,r35,r34,r28,d8ch0b0,d13ch0b0,r50,r6,d19ch1b0z,d0bz,d4ch0b0,r16,d19ch1b1,r27,negz,r29,r26,r18,r23,d8b,r46,r2,d12b,r9]
              ·
                rcases r37 with r37h0b0 | r37h1b0
                ·
                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                  linarith only [r2,r34,r3,r35,r46,r13,r37h0b0,r26,d8ch1b0,d8a,r27,r29,r16,r31,d19ch1b0z]
                ·
                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                  linarith only [r31,r46,d13ch0b0,r13,r16,d19ch1b0z,r24,r26,d8ch1b0,r34,d12b,r27,d5ch0b0,r35,r37h1b0]
            ·
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
              linarith only [r4,r28,d4ch1b0,r5,d19ch1b1,r50,r9,d0bz,r16,r35,r34,d12b,negz,r23,d13ch0b0,r2,d19ch1b0z,r46,r18]
          ·
            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
            linarith only [r27,r49,r2,r18,r5,r34,r35,r28,r9,d0bz,d19ch1b0z,negz,d5ch1b0,d5a,r16,r33,r4,d19ch1b1,r50]
      ·
        rcases r39 with r39h0b0 | r39h1b0
        ·
          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
          linarith only [d12ch0b0,r39h0b0,d13ch1b0z,r1]
        ·
          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
          have cg206raw : 0 ≤ 2 * ((-1:ℤ) + m) + (1) := by linarith only [r1,d13ch1b0z,d12ch0b0]
          have cg206 : 0 ≤ ((-1:ℤ) + m) := by clear * - cg206raw; omega
          linarith only [d12ch0b0,r1,r39h1b0,r46,cg206,d13ch1b1]
    ·
      rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
      ·
        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
        ·
          rcases d18c with ⟨d18ch0b0,d18ch0b1⟩ | ⟨d18ch1b0,d18ch1b1⟩
          ·
            rcases d4c with d4ch0b0 | d4ch1b0
            ·
              rcases d8c with d8ch0b0 | d8ch1b0
              ·
                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                linarith only [r34,negz,r14,d4ch0b0,r6,d18ch0b0z,d8b,d13ch0b0,r27,d8ch0b0,d19ch0b1,r23,r29,r50,r0,d12b,r26,r16]
              ·
                rcases d9c with d9ch0b0 | d9ch1b0
                ·
                  rcases d10c with d10ch0b0 | d10ch1b0
                  ·
                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                    ·
                      rcases d20c with d20ch0b0 | d20ch1b0
                      ·
                        have cg208raw : 0 ≤ 4 * ((-3:ℤ) + ((-3:ℤ) * R) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (3 * g1) + ((-1:ℤ) * m) + th + u12 + ((-2:ℤ) * zz)) + (3) := by linarith only [r14,r16,r17,r46,d13ch0b0,d1ch0b0,d12ch1b0]
                        have cg208 : 0 ≤ ((-3:ℤ) + ((-3:ℤ) * R) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (3 * g1) + ((-1:ℤ) * m) + th + u12 + ((-2:ℤ) * zz)) := by clear * - cg208raw; omega
                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have cg209raw : 0 ≤ 416 * ((-3:ℤ) + ((-5:ℤ) * R) + V + ((-3:ℤ) * e2) + fw + ((-1:ℤ) * g) + (6 * g1) + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + o + ((-1:ℤ) * sr) + (2 * th) + u12 + (4 * u19) + ((-2:ℤ) * u22) + ((-1:ℤ) * wp) + ((-8:ℤ) * x) + ((-5:ℤ) * zz)) + (341) := by linarith only [r6,r9,r14,r16,r17,r26,r27,r28,r31,r34,r35,r36,r46,r50,d21a,d22bz,r51,negz,d1ch0b0,d19ch0b1,d12ch1b0,d8ch1b0,d23ch0b1,d20ch0b0,cg208]
                        have cg209 : 0 ≤ ((-3:ℤ) + ((-5:ℤ) * R) + V + ((-3:ℤ) * e2) + fw + ((-1:ℤ) * g) + (6 * g1) + ((-1:ℤ) * kr) + ((-2:ℤ) * m) + o + ((-1:ℤ) * sr) + (2 * th) + u12 + (4 * u19) + ((-2:ℤ) * u22) + ((-1:ℤ) * wp) + ((-8:ℤ) * x) + ((-5:ℤ) * zz)) := by clear * - cg209raw; omega
                        have cg212raw : 0 ≤ 416 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (208) := by linarith only [r14,r16,r17,d1ch0b0]
                        have cg212 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg212raw; omega
                        linarith only [r35,d22bz,r27,r36,r16,r6,d18ch0b1,d12ch1b0,r9,r28,r34,d4ch0b0,cg209,r31,cg208,r26,d19ch0b1,r17,d21a,r23,d20ch0b0,d8ch1b0,cg212,r46,r44]
                      ·
                        have cg214raw : 0 ≤ 4 * ((-3:ℤ) + ((-1:ℤ) * R) + g1 + u12 + ((-1:ℤ) * zz)) + (3) := by linarith only [r14,r46,d13ch0b0,d12ch1b0]
                        have cg214 : 0 ≤ ((-3:ℤ) + ((-1:ℤ) * R) + g1 + u12 + ((-1:ℤ) * zz)) := by clear * - cg214raw; omega
                        have cg215raw : 0 ≤ 4 * ((-3:ℤ) + ((-3:ℤ) * R) + (3 * g1) + u12 + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r46,d13ch0b0,d12ch1b0]
                        have cg215 : 0 ≤ ((-3:ℤ) + ((-3:ℤ) * R) + (3 * g1) + u12 + ((-1:ℤ) * zz)) := by clear * - cg215raw; omega
                        by_cases sp216 : (block ≤ 0)
                        ·
                          by_cases sp217 : (u20 ≤ 3)
                          ·
                            have cg218raw : 0 ≤ 2 * (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) + (1) := by linarith only [r2,r14,r16]
                            have cg218 : 0 ≤ (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) := by clear * - cg218raw; omega
                            have cg222raw : 0 ≤ 654 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (327) := by linarith only [r14,r16,r17,d1ch0b0]
                            have cg222 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg222raw; omega
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [cg218,r27,r17,r51,r35,r36,r44,d20ch1b0,d18ch0b1,d21a,d13ch0b0,r5,r31,r28,r26,cg222,d22bz,r9,r16,negz,d12ch1b0,r23,d4ch0b0,d8ch1b0,r6,r46,d23ch0b1,r34]
                          ·
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have cg228raw : 0 ≤ 60 * ((-3:ℤ) + ((-3:ℤ) * R) + ((-1:ℤ) * block) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (4 * g1) + ((-1:ℤ) * m) + th + u12 + (4 * u19) + ((-10:ℤ) * x) + ((-3:ℤ) * zz)) + (15) := by linarith only [r6,r9,r14,r16,r17,r23,r34,r46,negz,d1ch0b0,d4ch0b0,d12ch1b0,cg214]
                            have cg228 : 0 ≤ ((-3:ℤ) + ((-3:ℤ) * R) + ((-1:ℤ) * block) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (4 * g1) + ((-1:ℤ) * m) + th + u12 + (4 * u19) + ((-10:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg228raw; omega
                            have cg232raw : 0 ≤ 60 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (30) := by linarith only [r14,r16,r17,d1ch0b0]
                            have cg232 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg232raw; omega
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            linarith only [r27,r17,r51,r35,cg214,r36,r44,d20ch1b0,d18ch0b1,d21a,r5,cg228,cg232,r31,r28,r26,d22bz,r9,r16,r2,d12ch1b0,r23,d4ch0b0,d8ch1b0,r6,r46,d23ch0b1,r34]
                        ·
                          have sp216z : ((-1:ℤ) + block) ≥ 0 := by clear * - sp216; omega
                          have cg233raw : 0 ≤ 12 * ((-4:ℤ) + ((-2:ℤ) * R) + block + (2 * g1) + u12 + ((-1:ℤ) * u22) + ((-1:ℤ) * zz)) + (3) := by linarith only [r46,r51,d12ch1b0,d23ch0b1,cg214,sp216z]
                          have cg233 : 0 ≤ ((-4:ℤ) + ((-2:ℤ) * R) + block + (2 * g1) + u12 + ((-1:ℤ) * u22) + ((-1:ℤ) * zz)) := by clear * - cg233raw; omega
                          have cg234raw : 0 ≤ 12 * ((-4:ℤ) + ((-3:ℤ) * R) + block + (3 * g1) + u12 + ((-2:ℤ) * u22) + ((-1:ℤ) * zz)) + (6) := by linarith only [r46,r51,d12ch1b0,d23ch0b1,cg214,sp216z]
                          have cg234 : 0 ≤ ((-4:ℤ) + ((-3:ℤ) * R) + block + (3 * g1) + u12 + ((-2:ℤ) * u22) + ((-1:ℤ) * zz)) := by clear * - cg234raw; omega
                          have cg235raw : 0 ≤ 12 * ((-1:ℤ) + block + ((-3:ℤ) * u22)) + (9) := by linarith only [r51,d23ch0b1,sp216z]
                          have cg235 : 0 ≤ ((-1:ℤ) + block + ((-3:ℤ) * u22)) := by clear * - cg235raw; omega
                          have cg236raw : 0 ≤ 12 * ((-1:ℤ) + block + ((-2:ℤ) * u22)) + (6) := by linarith only [r51,d23ch0b1,sp216z]
                          have cg236 : 0 ≤ ((-1:ℤ) + block + ((-2:ℤ) * u22)) := by clear * - cg236raw; omega
                          have cg237raw : 0 ≤ 12 * ((-4:ℤ) + ((-3:ℤ) * R) + block + (3 * g1) + u12 + ((-3:ℤ) * u22) + ((-1:ℤ) * zz)) + (9) := by linarith only [r46,r51,d12ch1b0,d23ch0b1,cg214,sp216z]
                          have cg237 : 0 ≤ ((-4:ℤ) + ((-3:ℤ) * R) + block + (3 * g1) + u12 + ((-3:ℤ) * u22) + ((-1:ℤ) * zz)) := by clear * - cg237raw; omega
                          by_cases sp238 : (u20 ≤ 3)
                          ·
                            by_cases sp239 : (kr ≤ 0)
                            ·
                              have cg244raw : 0 ≤ 60 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (30) := by linarith only [r14,r16,r17,d1ch0b0]
                              have cg244 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg244raw; omega
                              linarith only [r27,r17,r44,d18ch0b1,d13ch0b0,cg244,r31,r26,r9,r16,d12ch1b0,r23,d4ch0b0,sp239,d8ch1b0,r6,r46]
                            ·
                              have cg245raw : 0 ≤ 2 * (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) + (1) := by linarith only [r2,r14,r16]
                              have cg245 : 0 ≤ (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) := by clear * - cg245raw; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have sp239z : ((-1:ℤ) + kr) ≥ 0 := by clear * - sp239; omega
                              have cg250raw : 0 ≤ 237 * ((-3:ℤ) + ((-5:ℤ) * R) + ((-2:ℤ) * e2) + (5 * g1) + ((-1:ℤ) * kr) + o + u12 + ((-3:ℤ) * x) + ((-3:ℤ) * zz)) + (231) := by linarith only [r5,r14,r16,r28,r35,r36,r46,d21a,d22bz,r51,negz,d12ch1b0,d20ch1b0,d23ch0b1,cg214,sp239z,cg245]
                              have cg250 : 0 ≤ ((-3:ℤ) + ((-5:ℤ) * R) + ((-2:ℤ) * e2) + (5 * g1) + ((-1:ℤ) * kr) + o + u12 + ((-3:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg250raw; omega
                              linarith only [r17,cg214,r44,d18ch0b1,sp239z,cg250,d1ch0b0,r9,r16,d12ch1b0,r23,d4ch0b0,r6,r46,r34]
                          ·
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have cg263raw : 0 ≤ 60 * ((-3:ℤ) + ((-3:ℤ) * R) + ((-1:ℤ) * block) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (4 * g1) + ((-1:ℤ) * m) + th + u12 + (4 * u19) + ((-10:ℤ) * x) + ((-3:ℤ) * zz)) + (15) := by linarith only [r6,r9,r14,r16,r17,r23,r34,r46,negz,d1ch0b0,d4ch0b0,d12ch1b0,cg214]
                            have cg263 : 0 ≤ ((-3:ℤ) + ((-3:ℤ) * R) + ((-1:ℤ) * block) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (4 * g1) + ((-1:ℤ) * m) + th + u12 + (4 * u19) + ((-10:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg263raw; omega
                            have cg264raw : 0 ≤ 60 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (30) := by linarith only [r14,r16,r17,d1ch0b0]
                            have cg264 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg264raw; omega
                            have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                            linarith only [r27,r17,r51,r35,cg214,r36,r44,d20ch1b0,d18ch0b1,d21a,r5,r31,r28,cg264,r26,d22bz,r9,r16,cg263,r2,d12ch1b0,r23,d4ch0b0,d8ch1b0,r6,r46,d23ch0b1,r34]
                    ·
                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                      have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      linarith only [d23ch1b0z,d19ch0b1,r50,d18ch0b0z,r13,d12b,r46,negz,d13ch0b0]
                  ·
                    have cg265raw : 0 ≤ 4 * (a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * zz)) + (2) := by linarith only [r0,r1,r11,r14,r15,r16]
                    have cg265 : 0 ≤ (a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * zz)) := by clear * - cg265raw; omega
                    have cg267raw : 0 ≤ 3 * (a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) + (2) := by linarith only [r12,r14,r15,r16,cg265]
                    have cg267 : 0 ≤ (a + ((-1:ℤ) * e2) + h + ((-1:ℤ) * o) + ((-1:ℤ) * yy) + ((-1:ℤ) * zz)) := by clear * - cg267raw; omega
                    linarith only [cg267,r44,d10a,d10ch1b0,r16,r46,r9,r11,d18ch0b1,r15]
                ·
                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
                  linarith only [r29,r34,r23,negz,d9ch1b0,r0,d19ch0b1,r6,d18ch0b0z,d13ch0b0,r26,r27,d12b,r32,r14,r50,d4ch0b0,r16]
            ·
              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have d18ch0b0z : ((-1:ℤ) + g1) ≥ 0 := by clear * - d18ch0b0; omega
              linarith only [r46,r5,r16,r23,r34,d13ch0b0,r50,r2,d12b,r14,d4ch1b0,negz,d18ch0b0z,d19ch0b1]
          ·
            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
            have d18ch1b0z : ((-1:ℤ) * g1) ≥ 0 := by clear * - d18ch1b0; omega
            linarith only [r34,r22,r50,r19,r7,negz,r33,d19ch0b1,d18ch1b1,r16,r2,d1ch0b1,r27,r44,d18ch1b0z]
        ·
          rcases d8c with d8ch0b0 | d8ch1b0
          ·
            have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
            linarith only [r35,d12ch1b0,r9,d19ch1b0z,r31,d13ch0b0,d19ch1b1,r29,r0,d8ch0b0,negz,d0bz,r18,r4,r28,r50]
          ·
            rcases d5c with d5ch0b0 | d5ch1b0
            ·
              rcases r37 with r37h0b0 | r37h1b0
              ·
                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                linarith only [r29,r8,d19ch1b0z,r12,d12ch1b0,d8ch1b0,r34,r28,d19ch1b1,r27,d12a,r26,r9,r46,r15,r13,r33,r16,d8a,r37h0b0,r35,r48,r3]
              ·
                have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                linarith only [d13ch0b0,r31,r26,r13,d19ch1b0z,d8ch1b0,r16,d12ch1b0,d5ch0b0,r37h1b0,r35,r24,r46,r34,r27]
            ·
              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              linarith only [r50,r35,r3,d5ch1b0,r34,r13,r16,d19ch1b0z,d13ch0b0,d5a,d8ch1b0,negz,r46,r26,r2,r5,d12ch1b0,r31,d19ch1b1,r27]
      ·
        rcases d11c with d11ch0b0 | d11ch1b0
        ·
          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
          linarith only [r38,d11ch0b0,d13ch1b0z,d12ch1b0]
        ·
          rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
          ·
            rcases d10c with d10ch0b0 | d10ch1b0
            ·
              rcases d6c with d6ch0b0 | d6ch1b0
              ·
                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                ·
                  rcases d4c with d4ch0b0 | d4ch1b0
                  ·
                    rcases d9c with d9ch0b0 | d9ch1b0
                    ·
                      rcases d5c with d5ch0b0 | d5ch1b0
                      ·
                        rcases d8c with d8ch0b0 | d8ch1b0
                        ·
                          have cg269raw : 0 ≤ 4 * (R + ((-1:ℤ) * g) + ((-4:ℤ) * m) + th + u11) + (3) := by linarith only [r2,r17,d11b,r45,d1ch0b0,d10ch0b0]
                          have cg269 : 0 ≤ (R + ((-1:ℤ) * g) + ((-4:ℤ) * m) + th + u11) := by clear * - cg269raw; omega
                          have cg275raw : 0 ≤ 308 * ((2 * R) + ((-2:ℤ) * m) + u11) + (154) := by linarith only [d11b,r45,d10ch0b0]
                          have cg275 : 0 ≤ ((2 * R) + ((-2:ℤ) * m) + u11) := by clear * - cg275raw; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have cg278raw : 0 ≤ 30 * (1 + ((-9:ℤ) * R) + ((-4:ℤ) * block) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + (12 * g1) + ((-5:ℤ) * m) + o + th + u11 + (16 * u19) + ((-43:ℤ) * x) + ((-8:ℤ) * zz)) + (9) := by linarith only [r0,r6,r8,r14,r16,r17,r23,r26,r27,r29,d8b,r34,d11b,negz,d1ch0b0,d10ch0b0,d4ch0b0,d8ch0b0,cg269]
                          have cg278 : 0 ≤ (1 + ((-9:ℤ) * R) + ((-4:ℤ) * block) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + (12 * g1) + ((-5:ℤ) * m) + o + th + u11 + (16 * u19) + ((-43:ℤ) * x) + ((-8:ℤ) * zz)) := by clear * - cg278raw; omega
                          have cg279raw : 0 ≤ 30 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (15) := by linarith only [r14,r16,r17,d1ch0b0]
                          have cg279 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg279raw; omega
                          linarith only [r29,d19ch0b1,d11ch1b0,r23,d8b,r16,r8,r14,r34,r50,cg279,d4ch0b0,d10ch0b0,r27,r6,d8ch0b0,cg278,r17,cg275,r2,r0,r26]
                        ·
                          rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have cg281raw : 0 ≤ 8 * (fw + ((-1:ℤ) * g) + k + ((-1:ℤ) * kr) + ((-5:ℤ) * m) + th + u11) + (7) := by linarith only [r0,r17,d0bz,r18,r19,r28,r33,d11a,d11b,d1ch0b0,d1ch0b1,d10ch0b0]
                              have cg281 : 0 ≤ (fw + ((-1:ℤ) * g) + k + ((-1:ℤ) * kr) + ((-5:ℤ) * m) + th + u11) := by clear * - cg281raw; omega
                              have cg282raw : 0 ≤ 8 * (((-3:ℤ) * m) + u11) + (6) := by linarith only [r0,d11a,d11b,d10ch0b0]
                              have cg282 : 0 ≤ (((-3:ℤ) * m) + u11) := by clear * - cg282raw; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              linarith only [r28,r36,r51,r14,cg282,r35,cg281,d23ch0b1,r6,negz,d1ch0b0,d21a,d19ch0b1,d11ch1b0,r50,r17,d10ch0b0,r16,d4ch0b0,r19,r33,d20ch0b0,r0,r34,d22bz,r27,d1ch0b1,r23]
                            ·
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have cg286raw : 0 ≤ 8 * (((-4:ℤ) * m) + u0 + u11) + (7) := by linarith only [r0,d0bz,d11a,d11b,d10ch0b0]
                              have cg286 : 0 ≤ (((-4:ℤ) * m) + u0 + u11) := by clear * - cg286raw; omega
                              have cg287raw : 0 ≤ 8 * (((-3:ℤ) * m) + u11) + (6) := by linarith only [r0,d11a,d11b,d10ch0b0]
                              have cg287 : 0 ≤ (((-3:ℤ) * m) + u11) := by clear * - cg287raw; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [d11ch1b0,r36,cg286,d22bz,r14,r27,r17,d1ch0b0,d1ch0b1,d23ch0b1,r18,r28,r51,r16,r34,d20ch1b0,d21a,r23,d4ch0b0,r19,r5,r2,r35,d10ch0b0,cg287,negz,r6,r33]
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            linarith only [r38,d13ch1b0z,r2,d23ch1b0z,d11ch1b0,d12ch1b0,r13,d8a,r8,d8ch1b0,d10ch0b0,r27,r17,r46,r26,r50,d1ch0b0,r29,d19ch0b1,negz]
                      ·
                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                        linarith only [d0bz,r5,r50,r38,r29,r18,d9b,negz,r46,d13ch1b0z,d9ch0b0,r28,r2,r34,d19ch0b1,d10ch0b0,d11ch1b0,d5ch1b0,d5a,r16,r14,d12ch1b0]
                    ·
                      have cg300raw : 0 ≤ 2 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r17,d1ch0b0]
                      have cg300 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg300raw; omega
                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                      linarith only [r16,r50,r32,negz,d1ch0b0,r38,r23,d10ch0b0,d13ch1b0z,d12ch1b0,d19ch0b1,r29,d9ch1b0,r17,cg300,r27,r6,r34,r0,d4ch0b0,d11ch1b0,r26]
                  ·
                    have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    linarith only [d4ch1b0,r14,r5,d13ch1b0z,r2,r23,d19ch0b1,d12ch1b0,d1ch0b1,r33,r34,r0,r19,r50,negz,r16,r27]
                ·
                  rcases d8c with d8ch0b0 | d8ch1b0
                  ·
                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    linarith only [negz,r50,r0,d8ch0b0,r13,r16,r19,r31,r28,d19ch1b1,r33,r27,d10ch0b0,r35,d19ch1b0z,r38,r34,d0bz,r29,r18,d11ch1b0,d1ch0b1]
                  ·
                    rcases d9c with d9ch0b0 | d9ch1b0
                    ·
                      rcases d4c with d4ch0b0 | d4ch1b0
                      ·
                        rcases d5c with d5ch0b0 | d5ch1b0
                        ·
                          rcases r39 with r39h0b0 | r39h1b0
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [r38,d13ch1b0z,d11ch1b0,d12ch1b0,r0,r39h0b0,d10ch0b0]
                          ·
                            rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                linarith only [d13ch1b0z,r26,r29,r6,d17ch0b0z,r37h0b0,r2,r13,d12ch1b0,d8ch1b0,d4ch0b0,d8a,r23,r46,r27]
                              ·
                                rcases d14c with d14ch0b0 | d14ch1b0
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [d8ch1b0,r36,d23ch0b1,d20ch0b0,r6,d21a,r50,d11ch1b0,r17,r27,r31,r28,d19ch1b0z,r16,d10ch0b0,r0,negz,r38,d19ch1b1,d4ch0b0,r13,r34,r35,d22bz,r23,d1ch0b0,r51,r26]
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [r28,r0,negz,r35,d2ch0b0,d21a,r13,d11ch1b0,r17,r15,d8ch1b0,d19ch1b0z,r23,d22bz,r36,d1ch0b0,r34,r38,r27,r51,r12,d4ch0b0,d23ch0b1,r6,d10ch0b0,r26,r5,d0a,d20ch1b0,r31,r16]
                                  ·
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r50,r26,d11ch1b0,r23,r27,r16,r38,d19ch1b1,r31,r17,r13,r35,d1ch0b0,d10ch0b0,d4ch0b0,r6,d8ch1b0,d23ch1b0z,d19ch1b0z,r34,negz]
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  linarith only [r27,r26,d14ch1b0,d19ch1b0z,d11ch1b0,d5ch0b0,r16,r24,r34,d1ch0b0,d14a,d0a,r35,d8ch1b0,r31,d10ch0b0,r38,r13,r37h1b0]
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r36,r34,d20ch0b0,r27,d17ch1b0z,r7,d19ch1b0z,r26,d21a,r28,d11ch1b0,r31,r16,r6,d22bz,r22,d8ch1b0,d19ch1b1,d23ch0b1,r38,r51,r17,r50,d10ch0b0,r35,r13,r0,d1ch0b0,negz]
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  linarith only [d11ch1b0,r7,d19ch1b0z,r35,d1ch0b0,r17,r31,negz,d10ch0b0,d8ch1b0,r34,r50,d19ch1b1,r38,r13,r26,r16,d17ch1b0z,d23ch1b0z,r22,r27]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d21a,r38,r7,r51,r27,r36,d19ch1b0z,d11ch1b0,r13,d23ch0b1,r22,d20ch1b0,d8ch1b0,r17,d22bz,d17ch1b0z,r5,r16,negz,d1ch0b0,r28,r35,r26,r31,d10ch0b0,r34]
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  linarith only [r16,d1ch0b0,r17,r31,r34,d19ch1b0z,r22,d17ch1b0z,r7,d10ch0b0,d19ch1b1,r35,r27,d8ch1b0,r13,r50,negz,r26,d23ch1b0z,d11ch1b0,r38]
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          linarith only [d5a,d13ch1b0z,r50,r29,d5ch1b0,d12ch1b0,r16,d1ch0b0,r2,r46,d8ch1b0,r35,r28,r34,d19ch1b1,r26,r5,r38,d8a,r18,r27,d0bz,d10ch0b0,r17,r13,d11ch1b0,negz]
                      ·
                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        linarith only [r26,r38,r2,d13ch1b0z,r34,negz,r5,r35,d1ch0b0,d8ch1b0,r13,r27,d10ch0b0,r16,r29,d12ch1b0,r46,d19ch1b1,r50,d4ch1b0,r23,r31,d11ch1b0,d8a,r17]
                    ·
                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      linarith only [r35,r2,r33,d8ch1b0,r29,r31,d19ch1b0z,d1ch0b0,r50,d9ch1b0,d9a,r27,d19ch1b1,negz,r17,r0,d1ch0b1,r13,r26,r8,r19,d10ch0b0,r38,d11ch1b0]
              ·
                rcases d8c with d8ch0b0 | d8ch1b0
                ·
                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                  ·
                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                    have cg312raw : 0 ≤ 32 * (4 + ((-5:ℤ) * R) + a + ((-3:ℤ) * block) + ((-1:ℤ) * e2) + fw + ((-1:ℤ) * g) + (7 * g1) + ((-4:ℤ) * m) + th + u11 + ((-1:ℤ) * u12) + (15 * u19) + ((-1:ℤ) * wp) + ((-40:ℤ) * x) + ((-6:ℤ) * zz)) + (16) := by linarith only [r0,r14,r16,r17,r26,r27,r29,d8b,r34,d10a,d11b,r38,d12b,r50,negz,d1ch0b0,d13ch1b0z,d8ch0b0]
                    have cg312 : 0 ≤ (4 + ((-5:ℤ) * R) + a + ((-3:ℤ) * block) + ((-1:ℤ) * e2) + fw + ((-1:ℤ) * g) + (7 * g1) + ((-4:ℤ) * m) + th + u11 + ((-1:ℤ) * u12) + (15 * u19) + ((-1:ℤ) * wp) + ((-40:ℤ) * x) + ((-6:ℤ) * zz)) := by clear * - cg312raw; omega
                    linarith only [d8ch0b0,r50,d6ch1b0,r6,d11ch1b0,r0,d13ch1b0z,r14,d1ch0b0,r27,d10ch0b0,r17,d6a,d19ch0b1,r29,r34,d8b,r16,cg312,r38,d12ch1b0,r26]
                  ·
                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    linarith only [r29,r18,d11ch1b0,r17,r50,d10ch0b0,r6,d6ch1b0,d6a,r7,r28,r38,r35,d1ch0b0,negz,r31,r14,r34,r16,r22,r2,r0,d19ch1b1,d8ch0b0,d0bz]
                ·
                  rcases d4c with d4ch0b0 | d4ch1b0
                  ·
                    rcases d7c with d7ch0b0 | d7ch1b0
                    ·
                      rcases d9c with d9ch0b0 | d9ch1b0
                      ·
                        rcases r39 with r39h0b0 | r39h1b0
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          linarith only [d11ch1b0,d13ch1b0z,r38,d12ch1b0,r39h0b0,d10ch0b0,r0]
                        ·
                          rcases d14c with d14ch0b0 | d14ch1b0
                          ·
                            rcases d5c with d5ch0b0 | d5ch1b0
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have cg322raw : 0 ≤ 8 * (((-2:ℤ) * m) + u11) + (4) := by linarith only [r0,d11a,d11b,d10ch0b0]
                                    have cg322 : 0 ≤ (((-2:ℤ) * m) + u11) := by clear * - cg322raw; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have cg323raw : 0 ≤ 8 * (fw + ((-1:ℤ) * g) + k + ((-1:ℤ) * kr) + ((-5:ℤ) * m) + th + u11) + (7) := by linarith only [r0,r17,d0bz,r18,r19,r28,r33,d11a,d11b,d1ch0b0,d1ch0b1,d10ch0b0]
                                    have cg323 : 0 ≤ (fw + ((-1:ℤ) * g) + k + ((-1:ℤ) * kr) + ((-5:ℤ) * m) + th + u11) := by clear * - cg323raw; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [r28,r33,r14,cg323,r17,r27,r50,d1ch0b0,d10ch0b0,d11ch1b0,d20ch0b0,r35,r0,cg322,r6,r36,d21a,negz,d1ch0b1,r34,d19ch0b1,d22bz,d23ch0b1,r16,r23,r51,d4ch0b0,r19]
                                  ·
                                    have cg327raw : 0 ≤ 8 * (((-2:ℤ) * m) + u11) + (4) := by linarith only [r0,d11a,d11b,d10ch0b0]
                                    have cg327 : 0 ≤ (((-2:ℤ) * m) + u11) := by clear * - cg327raw; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have cg328raw : 0 ≤ 8 * (((-4:ℤ) * m) + u0 + u11) + (7) := by linarith only [r0,d0bz,d11a,d11b,d10ch0b0]
                                    have cg328 : 0 ≤ (((-4:ℤ) * m) + u0 + u11) := by clear * - cg328raw; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d21a,r36,cg328,d22bz,r18,d20ch1b0,d6ch1b0,d11ch1b0,r5,r34,d23ch0b1,cg327,r35,r16,r14,r17,r28,d1ch0b0,r6,d6a,negz,r38,r51,d10ch0b0,r2]
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  linarith only [r38,r13,r46,d10ch0b0,negz,d19ch0b1,d14ch0b0,d11ch1b0,d0bz,r50,d23ch1b0z,r40,d12ch1b0,d13ch1b0z]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    linarith only [r34,r16,d23ch0b1,negz,d0bz,r13,r26,r36,d19ch1b1,r35,r0,r50,r17,r6,r51,d21a,d11ch1b0,d22bz,r18,r28,r27,d1ch0b0,d20ch0b0,r31,r38,d19ch1b0z,d8ch1b0,d10ch0b0]
                                  ·
                                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [r51,r13,d19ch1b0z,d23ch0b1,d1ch0b0,r28,r38,d20ch1b0,d4ch0b0,r36,r31,r34,d10ch0b0,negz,r35,d8ch1b0,r17,r6,d21a,d11ch1b0,r27,r16,r2,r26,r23,d22bz,r5]
                                ·
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [r17,d19ch1b1,r27,r35,d11ch1b0,d19ch1b0z,r34,d10ch0b0,d1ch0b0,d8ch1b0,d23ch1b0z,r13,r16,r50,r31,r26,r38,r28,negz,d0bz,r18]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                linarith only [r46,r13,d10ch0b0,d11ch1b0,d13ch1b0z,d12ch1b0,r38,d14ch0b0,d0bz,r37h0b0,r40]
                              ·
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                linarith only [r46,r37h1b0,r5,d5a,r29,d12ch1b0,r26,r13,d5ch1b0,d13ch1b0z,r27,r2,d8ch1b0,d8a,r24]
                          ·
                            have cg329raw : 0 ≤ 4 * (((-3:ℤ) * m) + u11) + (3) := by linarith only [r0,d11a,r38,r39h1b0,d12ch1b0,d13ch1b1]
                            have cg329 : 0 ≤ (((-3:ℤ) * m) + u11) := by clear * - cg329raw; omega
                            have cg331raw : 0 ≤ 2 * (((-2:ℤ) * R) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (2 * g1) + ((-3:ℤ) * m) + th + ((-1:ℤ) * zz)) + (1) := by linarith only [r16,r17,r39h1b0,d1ch0b0,d12ch1b0,d13ch1b1]
                            have cg331 : 0 ≤ (((-2:ℤ) * R) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (2 * g1) + ((-3:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg331raw; omega
                            linarith only [d14a,cg329,d10ch0b0,d14ch1b0,r38,r17,cg331,d0a,d11ch1b0,r16]
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          have cg335raw : 0 ≤ 16 * ((2 * R) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-2:ℤ) * g1) + ((-3:ℤ) * m) + th + u11 + ((-14:ℤ) * u16) + zd) + (8) := by linarith only [r6,r16,r17,d10a,d11b,r38,r42,d1ch0b0]
                          have cg335 : 0 ≤ ((2 * R) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-2:ℤ) * g1) + ((-3:ℤ) * m) + th + u11 + ((-14:ℤ) * u16) + zd) := by clear * - cg335raw; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          linarith only [r29,r34,r26,r23,r14,d19ch0b1,d1ch0b0,r16,d7ch0b0,r6,negz,r50,d7b,d11ch1b0,d10ch0b0,d4ch0b0,d9a,d12ch1b0,r0,r17,r27,cg335,r42,d9ch1b0,d13ch1b0z]
                        ·
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          linarith only [r29,r38,r35,d1ch0b0,r7,r28,negz,r22,r2,r6,d19ch1b1,d9ch1b0,d0bz,d9a,r16,r17,r0,d10ch0b0,r18,r34,r50,d11ch1b0,d6ch1b0,r14,d6a]
                    ·
                      rcases d9c with d9ch0b0 | d9ch1b0
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          rcases r39 with r39h0b0 | r39h1b0
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [d10ch0b0,r0,r39h0b0,d13ch1b0z,d11ch1b0,r38,d12ch1b0]
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have cg342raw : 0 ≤ 8 * (fw + ((-1:ℤ) * g) + k + ((-1:ℤ) * kr) + ((-5:ℤ) * m) + th + u11) + (7) := by linarith only [r0,r17,d0bz,r18,r19,r28,r33,d11a,d11b,d1ch0b0,d1ch0b1,d10ch0b0]
                                have cg342 : 0 ≤ (fw + ((-1:ℤ) * g) + k + ((-1:ℤ) * kr) + ((-5:ℤ) * m) + th + u11) := by clear * - cg342raw; omega
                                have cg343raw : 0 ≤ 8 * (((-3:ℤ) * m) + u11) + (6) := by linarith only [r0,d11a,d11b,d10ch0b0]
                                have cg343 : 0 ≤ (((-3:ℤ) * m) + u11) := by clear * - cg343raw; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                linarith only [negz,r19,d20ch0b0,r23,r34,d22bz,r33,r14,r17,d11ch1b0,d10ch0b0,r50,d19ch0b1,r28,d23ch0b1,r51,d4ch0b0,r0,r35,r6,r27,cg343,d21a,cg342,d1ch0b1,r16,r36,d1ch0b0]
                              ·
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r13,d11ch1b0,r27,d7a,r2,d19ch0b1,r8,d13ch1b0z,r17,r50,d23ch1b0z,d10ch0b0,d12ch1b0,r38,r29,d9b,d9ch0b0,r26,d7ch1b0,r46,d1ch0b0,negz]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have cg347raw : 0 ≤ 8 * (((-4:ℤ) * m) + u0 + u11) + (7) := by linarith only [r0,d0bz,d11a,d11b,d10ch0b0]
                                have cg347 : 0 ≤ (((-4:ℤ) * m) + u0 + u11) := by clear * - cg347raw; omega
                                have cg348raw : 0 ≤ 8 * (((-3:ℤ) * m) + u11) + (6) := by linarith only [r0,d11a,d11b,d10ch0b0]
                                have cg348 : 0 ≤ (((-3:ℤ) * m) + u11) := by clear * - cg348raw; omega
                                have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r34,r51,d1ch0b0,d22bz,r35,r16,d6ch1b0,negz,r18,r28,r38,r2,d21a,d11ch1b0,r36,cg347,r17,r14,d20ch1b0,d10ch0b0,d23ch0b1,r5,cg348,r6,d6a]
                              ·
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [d1ch0b0,d11ch1b0,r13,r27,r38,d13ch1b0z,d10ch0b0,d12ch1b0,r8,r29,d7ch1b0,d19ch0b1,r17,r2,d9b,d7a,d23ch1b0z,negz,r50,d9ch0b0,r46,r26]
                        ·
                          rcases r39 with r39h0b0 | r39h1b0
                          ·
                            have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                            linarith only [d13ch1b0z,d11ch1b0,d12ch1b0,r0,r39h0b0,d10ch0b0,r38]
                          ·
                            rcases d5c with d5ch0b0 | d5ch1b0
                            ·
                              rcases d20c with d20ch0b0 | d20ch1b0
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  linarith only [d11ch1b0,d23ch0b1,r18,d1ch0b0,r35,r6,d7a,d10ch0b0,d7ch1b0,r50,r27,r34,d20ch0b0,r36,r38,r16,d0bz,r0,d19ch1b0z,negz,d21a,d22bz,r26,r17,d19ch1b1,r28,r51,r13]
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  linarith only [d7a,r6,d11ch1b0,r27,r16,d6ch1b0,r38,negz,d1ch0b0,r50,r26,r34,d10ch0b0,d19ch1b1,d19ch1b0z,d6a,r35,r13,d7ch1b0,d23ch1b0z,r17]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d0bz,r26,d10ch0b0,r27,d20ch1b0,r28,d7a,r18,r38,r36,r51,d11ch1b0,d1ch0b0,r2,d21a,d23ch0b1,d19ch1b0z,d22bz,r5,r16,r13,r34,d7ch1b0,r17,r35,negz]
                                ·
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r13,d23ch1b0z,r26,d1ch0b0,r34,d6ch1b0,d19ch1b0z,r38,r27,r50,r16,r35,d7a,d10ch0b0,r6,d7ch1b0,d6a,d19ch1b1,r17,negz,d11ch1b0]
                            ·
                              have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [d5a,r34,d13ch1b0z,r2,d10ch0b0,negz,r27,d7ch1b0,r29,d5ch1b0,d11ch1b0,d7a,r50,r5,d19ch1b1,r35,r26,d1ch0b0,r46,r30,r38,r16,d12ch1b0,r17,r13]
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have cg354raw : 0 ≤ 308 * ((-1:ℤ) + ((-9:ℤ) * R) + ((-5:ℤ) * block) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + (16 * g1) + ((-3:ℤ) * m) + o + th + u11 + (20 * u19) + ((-1:ℤ) * wp) + ((-56:ℤ) * x) + ((-9:ℤ) * zz)) + (307) := by linarith only [r0,r2,r8,r16,r17,r26,r27,r29,r32,r34,d11b,r45,r50,negz,d1ch0b0,d10ch0b0,d19ch0b1,d9ch1b0]
                          have cg354 : 0 ≤ ((-1:ℤ) + ((-9:ℤ) * R) + ((-5:ℤ) * block) + ((-2:ℤ) * e2) + fw + ((-1:ℤ) * g) + (16 * g1) + ((-3:ℤ) * m) + o + th + u11 + (20 * u19) + ((-1:ℤ) * wp) + ((-56:ℤ) * x) + ((-9:ℤ) * zz)) := by clear * - cg354raw; omega
                          have cg356raw : 0 ≤ 308 * ((2 * R) + ((-2:ℤ) * m) + u11) + (154) := by linarith only [d11b,r45,d10ch0b0]
                          have cg356 : 0 ≤ ((2 * R) + ((-2:ℤ) * m) + u11) := by clear * - cg356raw; omega
                          have cg357raw : 0 ≤ 2 * (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) + (1) := by linarith only [r14,r16,r17,d1ch0b0]
                          have cg357 : 0 ≤ (((-1:ℤ) * e2) + ((-1:ℤ) * g) + ((-1:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg357raw; omega
                          linarith only [d19ch0b1,d4ch0b0,r14,cg354,r8,r26,r0,r32,r17,r50,r16,r27,d9ch1b0,cg357,r6,cg356,d10ch0b0,r23,d11ch1b0,r34,r29]
                        ·
                          have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          linarith only [d10ch0b0,d9ch1b0,r38,r29,r19,d7ch1b0,d19ch1b0z,d9a,r17,r35,d11ch1b0,d1ch0b0,r8,r50,r13,d7a,d1ch0b1,r26,r33,r27,r0,negz,r2,d19ch1b1]
                  ·
                    rcases r37 with r37h0b0 | r37h1b0
                    ·
                      have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                      linarith only [r2,d10ch0b0,r29,d12ch1b0,r8,d8a,d11ch1b0,r17,d1ch0b0,d13ch1b0z,r37h0b0,r46,r38,d8ch1b0,r27,r26,r13]
                    ·
                      have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                      linarith only [r23,r37h1b0,r29,d8a,r13,r5,d13ch1b0z,d4ch1b0,d12ch1b0,d4a,d8ch1b0,r2,r27,r26,r46]
            ·
              have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
              linarith only [d13ch1b0z,d10a,d2ch0b0,d1ch0b0,d0a,r38,r46,d12ch1b0,d10ch1b0,d11ch1b0]
          ·
            rcases d10c with d10ch0b0 | d10ch1b0
            ·
              rcases r39 with r39h0b0 | r39h1b0
              ·
                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                linarith only [r38,d11ch1b0,r39h0b0,d12ch1b0,r0,d10ch0b0,d13ch1b0z]
              ·
                rcases d14c with d14ch0b0 | d14ch1b0
                ·
                  rcases d4c with d4ch0b0 | d4ch1b0
                  ·
                    rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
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
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                linarith only [r16,r38,d12ch1b0,d10ch0b0,d0bz,d19ch0b1,r2,r15,r6,r17,r29,d13ch1b0z,r34,r14,r50,negz,r26,r43,d8b,d11ch1b0,d17ch0b1,d2ch1b0z,d4ch0b0,r23,r27,r46,d8ch0b0]
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                linarith only [r29,d11ch1b0,r14,r23,r50,r2,r16,r34,r35,r7,negz,d8b,r38,r17,d4ch0b0,r6,r27,d0bz,r43,r28,r22,r26,d19ch1b1,r18,d10ch0b0,r46,d2ch1b0z,d8ch0b0,d17ch0b1,r15]
                            ·
                              rcases d9c with d9ch0b0 | d9ch1b0
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [d4ch0b0,r51,r15,r28,d23ch0b1,negz,r14,d20ch0b0,d21a,d17ch0b1,r34,d2ch1b0z,r4,r35,r19,r6,r43,r27,d22bz,d11ch1b0,r33,r36,r16,r38,r17,d0bz,r2,r18,d10ch0b0,d1ch0b1,r46,r23]
                                    ·
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [r23,d10ch0b0,d4ch0b0,r28,d20ch1b0,r6,d2ch1b0z,d12ch1b0,r16,d0bz,r35,r2,r14,r43,r5,r15,r51,d17ch0b1,d22bz,d23ch0b1,r17,d13ch1b0z,r36,r46,d21a,negz,r18,r38,r34,d11ch1b0]
                                  ·
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [d23ch1b0z,d10ch0b0,d12ch1b0,d19ch0b1,r46,r40,r13,r50,d14ch0b0,d13ch1b0z,d0bz,negz,d11ch1b0,r38]
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [d17ch0b1,r6,r43,r28,r15,r51,d2ch1b0z,r50,d21a,d0bz,d20ch0b0,d23ch0b1,d10ch0b0,r13,r18,r0,r27,d11ch1b0,r2,r17,r34,r35,r26,negz,d19ch1b0z,d19ch1b1,d22bz,r16,d8ch1b0,r31,r36,r38]
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      linarith only [d17ch0b1,r38,r35,d21a,r46,d8ch1b0,r2,d10ch0b0,d11ch1b0,d4ch0b0,r23,r6,r17,r34,r27,r36,r14,d22bz,d0bz,d20ch1b0,r26,d23ch0b1,r31,r18,negz,r16,r5,d2ch1b0z,r28,r51,r15,r43]
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                    linarith only [r18,d8ch1b0,d14b,r34,d10ch0b0,negz,d23ch1b0z,r15,d0bz,r27,d11ch1b0,d19ch1b1,r28,r26,r43,r31,d2ch1b0z,r46,r38,r35,d17ch0b1,r2,r50,r13,r16,r17,d14ch0b0]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [d12ch1b0,r14,r34,d2ch1b0z,r26,r16,d0bz,r46,d17ch0b1,r2,r38,r29,d19ch0b1,d13ch1b0z,d11ch1b0,d4ch0b0,r43,r15,d9a,r23,r50,negz,d10ch0b0,r17,d7ch0b0,d9ch1b0,r27,r6,d7b]
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  linarith only [r28,r19,r43,d19ch1b1,d4ch0b0,r50,r27,d0bz,negz,r18,r34,r17,d1ch0b1,r14,r16,r46,r38,d10ch0b0,r33,d9ch1b0,r35,r6,r29,r15,r23,r2,d2ch1b0z,d9a,d17ch0b1,d11ch1b0]
                          ·
                            rcases d8c with d8ch0b0 | d8ch1b0
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                linarith only [d11ch1b0,r38,r29,d13ch1b0z,r34,d0bz,negz,d17ch0b1,d8b,r6,d2ch1b0z,r50,r16,d4ch0b0,r26,r43,r46,r23,r2,d19ch0b1,r27,d8ch0b0,d12ch1b0,r14,d10ch0b0,r15,r17]
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                linarith only [r34,r18,d4ch0b0,negz,r50,r16,r15,r6,d19ch1b1,r29,r46,r14,r28,r35,r17,d8ch0b0,r38,d0bz,r27,d2ch1b0z,d8b,d7a,d17ch0b1,d11ch1b0,r23,r2,d10ch0b0,r26,d7ch1b0,r43]
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                rcases d9c with d9ch0b0 | d9ch1b0
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [negz,d22bz,r51,r43,d21a,d2ch1b0z,r33,r15,r23,r19,d10ch0b0,r17,d4ch0b0,d23ch0b1,d17ch0b1,r34,d1ch0b1,r14,r36,r4,r18,d11ch1b0,r16,r35,r6,d0bz,r27,d20ch0b0,r46,r38,r2,r28]
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [r46,d0bz,r51,r14,d2ch1b0z,r16,r23,r5,r35,d13ch1b0z,d23ch0b1,d12ch1b0,d4ch0b0,r43,r34,r17,d10ch0b0,r6,r38,r36,r15,negz,d21a,d11ch1b0,d17ch0b1,r28,r2,d22bz,r18,d20ch1b0]
                                  ·
                                    have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r38,d13ch1b0z,r13,d11ch1b0,r46,d19ch0b1,d14ch0b0,r40,d0bz,d10ch0b0,d12ch1b0,d23ch1b0z,negz,r50]
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  linarith only [r27,r43,r16,d4ch0b0,r32,d10ch0b0,d19ch0b1,d17ch0b1,r17,r34,r26,r46,r50,negz,r29,r15,r38,d13ch1b0z,d0bz,r6,d9ch1b0,r2,d12ch1b0,r23,d2ch1b0z,d11ch1b0,r14]
                              ·
                                rcases d9c with d9ch0b0 | d9ch1b0
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [r17,r43,r6,r36,r0,d23ch0b1,d19ch1b1,r15,d21a,d11ch1b0,negz,d20ch0b0,r16,d10ch0b0,d0bz,d7ch1b0,d2ch1b0z,r34,r26,d17ch0b1,d7a,r18,r38,r2,r28,r50,d19ch1b0z,r35,r27,r51,r13,d22bz]
                                    ·
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [r26,d20ch1b0,r28,r38,r34,d23ch0b1,r17,d22bz,r16,d2ch1b0z,r51,d21a,d7ch1b0,d4ch0b0,r18,r35,d11ch1b0,r2,r14,negz,d10ch0b0,r46,r15,r6,r5,r43,r27,d0bz,d7a,r23,d17ch0b1,r36]
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    linarith only [d10ch0b0,r43,r28,d7a,r27,d17ch0b1,r16,negz,d23ch1b0z,r15,r2,r34,d2ch1b0z,r18,r35,r50,d7ch1b0,r17,r26,r38,r46,d0bz,d19ch1b1,d14b,r13,d11ch1b0,d14ch0b0]
                                ·
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r15,r50,r17,r19,d2ch1b0z,r34,d4ch0b0,d0bz,r29,r38,r23,d19ch1b1,r2,r27,d9ch1b0,negz,r14,d11ch1b0,d10ch0b0,r18,r16,d1ch0b1,r46,r6,r35,r33,r28,r43,d17ch0b1,d9a]
                        ·
                          rcases d7c with d7ch0b0 | d7ch1b0
                          ·
                            rcases d8c with d8ch0b0 | d8ch1b0
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r29,d12ch1b0,d8b,d19ch0b1,d13ch1b0z,r23,r26,r50,r6,r38,r15,r16,d2ch1b0z,r2,r14,d4ch0b0,r17,d0bz,r27,negz,r46,d10ch0b0,r34,r43,d17ch0b1,d8ch0b0,d11ch1b0]
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                linarith only [r50,d11ch1b0,negz,r17,r22,r2,d10ch0b0,r29,r43,r46,r26,r7,r23,r35,d4ch0b0,r15,r38,d17ch0b1,d8ch0b0,r16,d2ch1b0z,r18,r14,d8b,r34,d0bz,r28,r6,r27,d19ch1b1]
                            ·
                              rcases r37 with r37h0b0 | r37h1b0
                              ·
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                linarith only [r37h0b0,d10ch0b0,d13ch1b0z,d12ch1b0,d14ch0b0,r46,r38,r40,r13,d0bz,d11ch1b0]
                              ·
                                rcases d9c with d9ch0b0 | d9ch1b0
                                ·
                                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      rcases d20c with d20ch0b0 | d20ch1b0
                                      ·
                                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        linarith only [d2ch1b0z,d0bz,r6,d1ch0b1,d4ch0b0,negz,r2,r51,r27,r38,r43,r46,d22bz,r28,r17,r35,d20ch0b0,d10ch0b0,d17ch0b1,r16,r15,d23ch0b1,r23,d21a,r4,r34,d11ch1b0,r33,r18,r36,r14,r19]
                                      ·
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [d20ch1b0,r43,d22bz,r51,r6,d17ch0b1,r38,r17,d4ch0b0,r35,r14,d12ch1b0,d23ch0b1,d0bz,r2,d11ch1b0,r15,d13ch1b0z,r23,r5,r18,r16,d21a,r46,d2ch1b0z,r28,negz,d10ch0b0,r36,r34]
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [d0bz,d12ch1b0,negz,d19ch0b1,d13ch1b0z,d11ch1b0,r46,r13,r50,d14ch0b0,r40,d23ch1b0z,r38,d10ch0b0]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      rcases d20c with d20ch0b0 | d20ch1b0
                                      ·
                                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [d23ch0b1,r33,r35,d17ch0b0z,d19ch1b1,r16,d1ch0b1,d21a,r2,d8ch1b0,r0,r28,r22,r7,r36,r27,r19,d22bz,negz,r31,d20ch0b0,r26,r14,r34,r50,r6,r51]
                                      ·
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        linarith only [r2,r16,d4ch0b0,r51,negz,r38,d20ch1b0,d11ch1b0,d1ch0b1,r28,r46,d2ch1b0z,r43,r33,d0bz,r14,r5,r6,r27,r17,r23,r34,d23ch0b1,d17ch0b1,r36,d21a,d8ch1b0,d10ch0b0,r15,r31,r19,d22bz,r26,r35]
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [r24,r34,d19ch1b1,d0bz,r17,r38,r43,r18,negz,d2ch1b0z,d10ch0b0,r46,d23ch1b0z,r35,r28,r27,d5ch0b0,d11ch1b0,d8ch1b0,r16,r50,r26,r37h1b0,r13,r2,d17ch0b1,r15,r31]
                                ·
                                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                  ·
                                    have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                    linarith only [d13ch1b0z,d4ch0b0,r50,r23,d0bz,negz,d19ch0b1,d2ch1b0z,r34,d17ch0b1,r38,r14,r46,r26,d10ch0b0,r2,d9ch1b0,d9a,r17,r15,r16,r27,r6,r43,d7ch0b0,d11ch1b0,r29,d12ch1b0,d7b]
                                  ·
                                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r19,d1ch0b1,d2ch1b0z,d17ch0b1,d0bz,r2,d4ch0b0,d9ch1b0,r43,r14,d10ch0b0,r28,r33,r46,r35,r23,d19ch1b1,r6,r15,r16,d11ch1b0,d9a,r17,r34,r29,r27,r38,r18,negz,r50]
                          ·
                            rcases d8c with d8ch0b0 | d8ch1b0
                            ·
                              rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                              ·
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                linarith only [r46,negz,d8ch0b0,d19ch0b1,r23,r16,r26,d0bz,r50,d10ch0b0,r29,r17,d11ch1b0,r2,d8b,r6,d12ch1b0,r34,d17ch0b1,d4ch0b0,r43,d13ch1b0z,d2ch1b0z,r38,r27,r14,r15]
                              ·
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                linarith only [r43,r46,d17ch0b1,r35,r38,d10ch0b0,d8ch0b0,d8b,r17,r34,r18,r29,d19ch1b1,d11ch1b0,r14,r50,r2,r26,r16,r28,r27,d0bz,r15,r23,d7ch1b0,d7a,d4ch0b0,negz,r6,d2ch1b0z]
                            ·
                              rcases d9c with d9ch0b0 | d9ch1b0
                              ·
                                rcases r37 with r37h0b0 | r37h1b0
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  linarith only [r46,r13,r40,d14ch0b0,d0bz,r38,d12ch1b0,d13ch1b0z,d10ch0b0,r37h0b0,d11ch1b0]
                                ·
                                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        linarith only [r38,r6,d0bz,d1ch0b1,negz,r35,r27,d11ch1b0,d17ch0b1,d2ch1b0z,r17,d20ch0b0,d23ch0b1,r16,d10ch0b0,d4ch0b0,r34,r33,r43,r23,r15,r46,r18,d22bz,r36,r28,r4,d21a,r19,r2,r51,r14]
                                      ·
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        linarith only [d11ch1b0,d14ch0b0,d23ch1b0z,r13,r50,d10ch0b0,d19ch0b1,d12ch1b0,r40,r46,negz,r38,d13ch1b0z,d0bz]
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [d17ch0b1,r51,r18,d11ch1b0,r16,d2ch1b0z,r23,r6,d20ch1b0,d13ch1b0z,r14,d22bz,r5,r2,r46,r17,d4ch0b0,r35,r15,d21a,r43,r28,r34,d0bz,d10ch0b0,r38,d12ch1b0,negz,d23ch0b1,r36]
                                      ·
                                        have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        linarith only [d14ch0b0,d13ch1b0z,d11ch1b0,r46,r40,d19ch0b1,negz,r50,d10ch0b0,d23ch1b0z,d12ch1b0,r38,d0bz,r13]
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      rcases d20c with d20ch0b0 | d20ch1b0
                                      ·
                                        have d17ch0b0z : ((-1:ℤ) + g) ≥ 0 := by clear * - d17ch0b0; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [r33,r2,d20ch0b0,d1ch0b1,d17ch0b0z,r51,d19ch1b1,r35,r36,d23ch0b1,r28,d7ch1b0,d22bz,d7a,negz,r14,r16,d21a,r7,r27,r50,r34,r0,r22,r26,r6,r19]
                                      ·
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                        linarith only [r35,d7a,r19,r34,r2,r51,r36,d10ch0b0,d4ch0b0,d21a,negz,d7ch1b0,r46,d23ch0b1,r16,r6,r5,r38,r17,r28,r27,r26,d0bz,d11ch1b0,d22bz,d17ch0b1,r14,d20ch1b0,r23,r33,r43,d1ch0b1,d2ch1b0z,r15]
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      linarith only [d11ch1b0,r15,d0bz,r17,r13,d7ch1b0,d5ch0b0,r2,r34,d2ch1b0z,r50,d7a,r35,r43,r27,r38,d10ch0b0,negz,r46,d19ch1b1,d17ch0b1,r18,r28,r26,r16,r24,r37h1b0,d23ch1b0z]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                                  linarith only [r14,r29,d12ch1b0,d10ch0b0,d11ch1b0,negz,r17,r34,d4ch0b0,r23,d19ch0b1,d2ch1b0z,r15,r46,d0bz,r26,d9ch1b0,r16,r27,r6,d13ch1b0z,r32,r43,d17ch0b1,r2,r50,r38]
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                                  linarith only [d11ch1b0,d19ch1b1,d10ch0b0,d1ch0b1,d0bz,r6,d17ch0b1,negz,d2ch1b0z,r33,r34,d4ch0b0,r43,r2,r14,r16,r15,r50,r27,r17,r29,r19,r28,r38,r35,r23,d9a,r18,d9ch1b0,r46]
                      ·
                        rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                        ·
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          linarith only [d10ch0b0,r15,r43,d12ch1b0,r16,r5,d5a,r23,r6,r34,r17,d11ch1b0,d13ch1b0z,d2ch1b0z,r50,d5ch1b0,negz,d0bz,r46,r14,r38,d4ch0b0,d17ch0b1,d19ch0b1,r2]
                        ·
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                          have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                          linarith only [r16,r50,r34,r17,r35,r38,r15,r6,r43,r46,d12ch1b0,negz,d0bz,d19ch1b1,d11ch1b0,r5,r22,r7,d13ch1b0z,d4ch0b0,d5a,r18,r23,d17ch0b1,d10ch0b0,r2,r28,d5ch1b0,d2ch1b0z]
                    ·
                      have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                      have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      linarith only [d2ch1b0z,r11,r46,d17ch1b0z,r17,d0bz,r15,r1,r9]
                  ·
                    rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                    ·
                      have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      linarith only [r16,r5,d13ch1b0z,r38,r46,r50,r34,r2,d12ch1b0,d0bz,d11ch1b0,r40,d10ch0b0,d19ch0b1,r23,d14ch0b0,d4ch1b0,r14,negz]
                    ·
                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
                      linarith only [r16,r35,d19ch1b1,r5,r38,r18,r28,r4,negz,r34,r2,d19ch1b0z,d10ch0b0,d12ch1b0,d0bz,d11ch1b0,r0,r23,d13ch1b0z,r50,d4ch1b0]
                ·
                  have cg362raw : 0 ≤ 2 * (((-2:ℤ) * R) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (2 * g1) + ((-3:ℤ) * m) + th + ((-1:ℤ) * zz)) + (1) := by linarith only [r16,r17,d1ch0b0,d12ch1b0,d13ch1b1,r39h1b0]
                  have cg362 : 0 ≤ (((-2:ℤ) * R) + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + (2 * g1) + ((-3:ℤ) * m) + th + ((-1:ℤ) * zz)) := by clear * - cg362raw; omega
                  have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                  linarith only [d14a,d0a,r38,r16,r1,d11ch1b0,d14ch1b0,cg362,d2ch1b0z,r17,d10ch0b0]
            ·
              have cg364raw : 0 ≤ 4 * ((3 * R) + ((-3:ℤ) * g1) + h + ((-4:ℤ) * m) + u10 + u11 + zz) + (3) := by linarith only [r0,r1,r13,d10a,d11b,r38,d10ch1b0]
              have cg364 : 0 ≤ ((3 * R) + ((-3:ℤ) * g1) + h + ((-4:ℤ) * m) + u10 + u11 + zz) := by clear * - cg364raw; omega
              have d13ch1b0z : (2 + ((-1:ℤ) * u12)) ≥ 0 := by clear * - d13ch1b0; omega
              linarith only [r14,d13ch1b0z,d11ch1b0,r1,r46,d10ch1b0,cg364,d12ch1b0]
  ·
    rcases d7c with d7ch0b0 | d7ch1b0
    ·
      rcases r39 with r39h0b0 | r39h1b0
      ·
        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
        linarith only [r39h0b0,d1ch1b0z,r10]
      ·
        rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
        ·
          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
          linarith only [d13ch0b1,r46,r39h1b0,d1ch1b0z,r10]
        ·
          rcases d11c with d11ch0b0 | d11ch1b0
          ·
            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
            linarith only [d11ch0b0,r46,d11b,r10,d10a,d1ch1b0z]
          ·
            rcases d10c with d10ch0b0 | d10ch1b0
            ·
              rcases d12c with d12ch0b0 | d12ch1b0
              ·
                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                linarith only [d1ch1b0z,r10,r46,d13ch1b1,d12ch0b0,r39h1b0,r1]
              ·
                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                ·
                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                  linarith only [d19ch0b0,r17,d7b,r27,d12ch1b0,r35,d0bz,r34,r14,d1ch1b0z,r10,r39h1b0,r28,r18,d7ch0b0,r16,d13ch1b1,r26]
                ·
                  rcases d4c with d4ch0b0 | d4ch1b0
                  ·
                    rcases r20 with r20h0b0 | r20h1b0
                    ·
                      rcases d8c with d8ch0b0 | d8ch1b0
                      ·
                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        linarith only [r0,r39h1b0,r20h0b0,d8b,d13ch1b1,r28,d7ch0b0,r16,r50,r27,r35,d7b,r17,d12ch1b0,d0bz,r33,r29,r34,d1ch1b0z,negz,d8ch0b0,r26,r48,r14,d19ch1b1]
                      ·
                        rcases d9c with d9ch0b0 | d9ch1b0
                        ·
                          rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                          ·
                            rcases d20c with d20ch0b0 | d20ch1b0
                            ·
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              linarith only [d21a,negz,r35,r14,r22,r20h0b0,r50,d19ch1b1,r33,r2,r7,r16,d20ch0b0,r28,d0bz,r27,r19,r6,d1ch1b0z,r51,d22bz,r18,r36,d1ch1b1,r0,d23ch0b1,r34]
                            ·
                              have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [d22bz,d20ch1b0,r35,r5,r2,r18,d23ch0b1,r27,r23,r20h0b0,r47,d0bz,r28,d4ch0b0,r51,r16,d1ch1b0z,r34,r33,d1ch1b1,r19,negz,d21a,r6,r17,r46,r14]
                          ·
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            linarith only [negz,r27,r13,r33,r17,r35,r16,d8ch1b0,r20h0b0,d1ch1b0z,d23ch1b0z,d19ch1b1,d10ch0b0,r34,r50,r48,r28,r26,d11ch1b0,d0bz,r31,r38]
                        ·
                          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                          have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                          linarith only [r39h1b0,r29,r28,d7b,r35,r50,d1ch1b0z,d12ch1b0,r0,r17,d9ch1b0,negz,r14,r48,d19ch1b1,r33,d0bz,r16,r34,r20h0b0,r26,d9a,d13ch1b1,d7ch0b0,r27]
                    ·
                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      linarith only [r48,r33,d12ch1b0,r19,d1ch1b1,d7ch0b0,d1ch1b0z,r29,r27,r30,r0,d19ch1b1,r50,r14,r20h1b0,negz,r39h1b0,r16,r34,r35,r28,d13ch1b1]
                  ·
                    have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                    linarith only [r4,d19ch1b0z,r50,r28,d13ch1b1,r48,r39h1b0,d12ch1b0,r23,r16,d4ch1b0,r10,r33,negz,d1ch1b0z,r27,r34,r2,d19ch1b1,r5,r35]
            ·
              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
              linarith only [d10ch1b0,d1ch1b0z,r10,d10a,r46,r1]
    ·
      rcases r20 with r20h0b0 | r20h1b0
      ·
        rcases r39 with r39h0b0 | r39h1b0
        ·
          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
          linarith only [r39h0b0,r10,d1ch1b0z]
        ·
          rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
          ·
            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
            linarith only [d0bz,d1ch1b0z,r20h0b0,r39h1b0,d13ch0b1,r46]
          ·
            rcases d12c with d12ch0b0 | d12ch1b0
            ·
              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              linarith only [d1ch1b0z,r46,r1,r39h1b0,r20h0b0,d12ch0b0,d0bz,d13ch1b1]
            ·
              rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
              ·
                rcases d5c with d5ch0b0 | d5ch1b0
                ·
                  rcases r37 with r37h0b0 | r37h1b0
                  ·
                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    linarith only [r13,r37h0b0,d7ch1b0,d13ch1b1,r27,d1ch1b0z,r8,r39h1b0,r46,r29,r20h0b0,r26,r2,d0bz,r30,r17,d12ch1b0]
                  ·
                    rcases d8c with d8ch0b0 | d8ch1b0
                    ·
                      rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                      ·
                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        linarith only [d19ch0b1,r20h0b0,r39h1b0,r0,d13ch1b1,r16,r19,d8b,r14,d1ch1b0z,r34,r50,d1ch1b1,r33,r27,d8ch0b0,r29,r17,d0bz,d12ch1b0,r26,negz]
                      ·
                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                        linarith only [r50,r27,r13,r28,r29,r19,d8b,r26,r18,d1ch1b1,negz,d0bz,r34,r17,r16,r20h0b0,d8ch0b0,r0,r33,d19ch1b1,d1ch1b0z,r35]
                    ·
                      rcases d4c with d4ch0b0 | d4ch1b0
                      ·
                        rcases d9c with d9ch0b0 | d9ch1b0
                        ·
                          rcases d6c with d6ch0b0 | d6ch1b0
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              linarith only [r39h1b0,d9ch0b0,r27,r20h0b0,r32,d1ch1b0z,d13ch1b1,d0bz,r18,r28,r14,d19ch0b0,r16,r26,r35,r17,r34,d12ch1b0]
                            ·
                              rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                              ·
                                rcases d20c with d20ch0b0 | d20ch1b0
                                ·
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  linarith only [r16,r33,d23ch0b1,d19ch1b1,r35,r18,d12ch1b0,r36,r0,r50,d1ch1b0z,r27,r14,r28,d22bz,d0bz,r34,r51,negz,d13ch1b1,r6,d1ch1b1,r39h1b0,r20h0b0,d20ch0b0,d21a,r19]
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [d1ch1b1,d23ch0b1,r2,negz,r39h1b0,d22bz,r36,r34,r20h0b0,r16,r5,d12ch1b0,r19,d13ch1b1,r51,d1ch1b0z,r14,r27,r33,d0bz,r18,r35,d20ch1b0,d21a,r28]
                              ·
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                linarith only [r37h1b0,r35,r13,r33,d1ch1b1,d5ch0b0,r19,r34,r17,r27,r50,r24,r28,r18,d19ch1b1,d1ch1b0z,r16,d0bz,negz,d23ch1b0z]
                          ·
                            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                            ·
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              linarith only [r34,r26,d0bz,r28,r39h1b0,d19ch0b0,r16,r20h0b0,r27,d12ch1b0,r17,d9ch0b0,r32,d1ch1b0z,d13ch1b1,r35,r14,r18]
                            ·
                              rcases d11c with d11ch0b0 | d11ch1b0
                              ·
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                linarith only [d11b,r20h0b0,d1ch1b0z,r46,d11ch0b0,d10a,d0bz]
                              ·
                                rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    linarith only [r16,d21a,d13ch1b1,d12ch1b0,r50,r34,r36,r35,d1ch1b1,d0bz,d23ch0b1,r20h0b0,r6,d22bz,negz,r19,r27,r18,d1ch1b0z,r0,d20ch0b0,r51,r39h1b0,d19ch1b1,r14,r33,r28]
                                  ·
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                    linarith only [r14,d20ch1b0,d13ch1b1,d1ch1b1,r18,r34,r5,r39h1b0,negz,r35,r51,d12ch1b0,r36,d0bz,d1ch1b0z,d23ch0b1,r27,r2,r20h0b0,r19,r28,r33,r16,d21a,d22bz]
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  linarith only [negz,r13,d23ch1b0z,r33,r16,d5ch0b0,r26,r35,r28,d19ch1b1,d0bz,r27,d1ch1b0z,d7ch1b0,r17,r50,d7a,r34,r24,r37h1b0,r49,r20h0b0]
                        ·
                          rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                          ·
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            linarith only [d19ch0b1,r39h1b0,r34,negz,r14,r29,r26,r33,r16,r32,r0,r20h0b0,d12ch1b0,d0bz,r17,r50,d1ch1b0z,d13ch1b1,d1ch1b1,d9ch1b0,r27,r19]
                          ·
                            have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            linarith only [d9a,r28,r13,r34,r50,r27,r35,r16,d19ch1b1,r33,r19,negz,r20h0b0,d1ch1b0z,d0bz,r0,d1ch1b1,d9ch1b0,r18,r29]
                      ·
                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                        linarith only [d1ch1b0z,r27,d4ch1b0,r8,d4a,r26,r2,r17,r37h1b0,r5,d7ch1b0,r46,d12ch1b0,r39h1b0,r30,r13,r29,d13ch1b1]
                ·
                  rcases r37 with r37h0b0 | r37h1b0
                  ·
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                    linarith only [d13ch1b1,r2,r46,r30,r27,r20h0b0,d12ch1b0,r26,d0bz,r17,d7ch1b0,d1ch1b0z,r29,r13,r37h0b0,r39h1b0,r8]
                  ·
                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    linarith only [d7ch1b0,r46,r24,r26,r30,d1ch1b0z,d5a,r29,d0bz,d13ch1b1,r5,d5ch1b0,r27,r2,r39h1b0,r13,d12ch1b0,r20h0b0,r37h1b0]
              ·
                rcases d4c with d4ch0b0 | d4ch1b0
                ·
                  rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
                  ·
                    rcases d11c with d11ch0b0 | d11ch1b0
                    ·
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                      linarith only [d10a,d11b,d11ch0b0,d0bz,r20h0b0,r46,d1ch1b0z]
                    ·
                      rcases d10c with d10ch0b0 | d10ch1b0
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
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                linarith only [r23,negz,r20h0b0,d8ch0b0,d19ch0b1,r14,r33,d1ch1b0z,r26,r6,r17,d1ch1b1,d8b,r27,d0bz,d4ch0b0,r16,r34,r19,r29,r50,r0]
                              ·
                                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                linarith only [r29,r26,r34,r35,d1ch1b0z,r50,r33,d11ch1b0,r17,r6,d8ch0b0,r0,r27,d8b,d19ch1b1,d4ch0b0,d0bz,r20h0b0,r38,r14,negz,r48,r23,r16,r28,d10ch0b0]
                            ·
                              rcases d9c with d9ch0b0 | d9ch1b0
                              ·
                                rcases r37 with r37h0b0 | r37h1b0
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  linarith only [r13,r39h1b0,r37h0b0,r20h0b0,r26,d0bz,r23,d9ch0b0,d7a,r17,d13ch1b1,r27,d1ch1b0z,d9b,r29,r6,d7ch1b0,r46,d12ch1b0,d4ch0b0]
                                ·
                                  rcases d20c with d20ch0b0 | d20ch1b0
                                  ·
                                    rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                    ·
                                      have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      linarith only [d23ch0b0z,r36,d23ch0b1,r28,r19,r20h0b0,r33,r35,d0bz,r27,r14,r17,r18,r0,r51,d1ch1b0z,negz,d20ch0b0,d1ch1b1,r34,d22bz,r16,d21a,r23,d4ch0b0,r6]
                                    ·
                                      rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                      ·
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        linarith only [d9ch0b0,r20h0b0,r13,d23ch1b0z,r17,r27,r26,d4ch0b0,d19ch0b1,r28,negz,d7a,d9b,d7ch1b0,r29,d1ch1b0z,r23,r46,r18,d0bz,r50,r6]
                                      ·
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        linarith only [r26,d7a,r16,r34,negz,d7ch1b0,r17,r35,d10ch0b0,r50,r27,d19ch1b1,r13,r6,r38,d4ch0b0,d1ch1b0z,r23,d11ch1b0,d23ch1b0z,r20h0b0,d0bz]
                                  ·
                                    rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                    ·
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      linarith only [d1ch1b0z,r27,d13ch1b1,d0bz,r39h1b0,r23,d12ch1b0,r6,r14,d19ch0b0,r32,r35,r34,d9ch0b0,r26,r16,r20h0b0,d4ch0b0]
                                    ·
                                      rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                      ·
                                        have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        linarith only [d20ch1b0,r17,r16,d21a,d22bz,r20h0b0,r14,r33,d1ch1b0z,r36,d4ch0b0,d0bz,r6,r18,d23ch0b1,r34,d1ch1b1,r27,r35,r5,negz,r23,r19,r28,r51,r2]
                                      ·
                                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                        have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                        linarith only [r38,r35,d10ch0b0,d7a,r6,r16,r34,d1ch1b0z,negz,r27,r26,d23ch1b0z,r13,r50,r23,d0bz,d19ch1b1,d7ch1b0,d11ch1b0,r17,r20h0b0,d4ch0b0]
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  linarith only [d1ch1b1,r33,r17,negz,r20h0b0,r0,r23,d4ch0b0,r14,r16,d9ch1b0,d0bz,r29,r34,d1ch1b0z,r50,r6,r19,r32,d19ch0b1,r26,r27]
                                ·
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [negz,r50,r33,d1ch1b0z,d9ch1b0,d0bz,r28,r16,r19,r0,d1ch1b1,r35,r13,r20h0b0,r34,d19ch1b1,r27,d9a,r18,r29]
                          ·
                            rcases r37 with r37h0b0 | r37h1b0
                            ·
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              linarith only [d4ch0b0,r27,r20h0b0,d1ch1b0z,d7ch1b0,r29,r23,d13ch1b1,r6,d12ch1b0,d0bz,r17,r46,r39h1b0,r13,r37h0b0,r26,r30]
                            ·
                              rcases d8c with d8ch0b0 | d8ch1b0
                              ·
                                rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                ·
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  linarith only [r14,r27,r0,r16,r19,d4ch0b0,r23,r6,r17,r33,d1ch1b0z,d8b,d8ch0b0,r29,r20h0b0,r50,negz,r34,d19ch0b1,d1ch1b1,r26,d0bz]
                                ·
                                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                  linarith only [r48,r20h0b0,r6,d0bz,r29,d11ch1b0,r34,d10ch0b0,r16,r23,negz,r50,r38,r17,r28,r27,d8ch0b0,r35,d19ch1b1,d4ch0b0,r26,r14,d8b,r33,d1ch1b0z,r0]
                              ·
                                rcases d9c with d9ch0b0 | d9ch1b0
                                ·
                                  rcases d23c with ⟨d23ch0b0,d23ch0b1⟩ | ⟨d23ch1b0,d23ch1b1⟩
                                  ·
                                    rcases d20c with d20ch0b0 | d20ch1b0
                                    ·
                                      have d23ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d23ch0b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      linarith only [d21a,r51,r18,d23ch0b1,d23ch0b0z,d0bz,r27,d20ch0b0,r28,r33,d1ch1b1,d4ch0b0,r20h0b0,r0,negz,r16,r23,r14,r17,r36,d22bz,r6,r34,d1ch1b0z,r35,r19]
                                    ·
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d22bz : (3 + ((-1:ℤ) * u21) + (4 * u22)) ≥ 0 := by clear * - d22b; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      linarith only [r33,r28,d0bz,d20ch1b0,r36,r34,r17,r20h0b0,d22bz,r2,r16,r18,d1ch1b0z,r51,r6,negz,d1ch1b1,r14,r35,d4ch0b0,r5,d21a,d23ch0b1,r19,r23,r27]
                                  ·
                                    rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                    ·
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      linarith only [negz,r28,r20h0b0,d7ch1b0,d4ch0b0,d23ch1b0z,r18,r46,r6,d19ch0b1,d0bz,d9b,r27,r26,r17,d9ch0b0,r23,r50,r29,r13,d1ch1b0z,d7a]
                                    ·
                                      have d23ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d23ch1b0; omega
                                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                      linarith only [d7ch1b0,d4ch0b0,d23ch1b0z,r13,r6,r50,d19ch1b1,r20h0b0,r26,r23,r34,d10ch0b0,r27,negz,r16,r17,r35,d0bz,d7a,r38,d1ch1b0z,d11ch1b0]
                                ·
                                  rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
                                  ·
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    linarith only [r16,d0bz,r19,r14,r0,r29,r17,r23,d1ch1b0z,r33,r50,r6,r32,r27,d9ch1b0,d4ch0b0,r34,r26,d1ch1b1,negz,d19ch0b1,r20h0b0]
                                  ·
                                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                                    linarith only [d9a,d9ch1b0,r35,r20h0b0,d19ch1b1,r33,d0bz,negz,r13,r19,r27,r16,d1ch1b0z,d1ch1b1,r0,r34,r29,r50,r28,r18]
                        ·
                          rcases r37 with r37h0b0 | r37h1b0
                          ·
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            linarith only [r39h1b0,r6,r29,r26,d4ch0b0,r13,d1ch1b0z,d12ch1b0,d13ch1b1,d7ch1b0,r17,r20h0b0,d0bz,r30,r37h0b0,r27,r23,r46]
                          ·
                            have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                            linarith only [d12ch1b0,d5a,r46,r20h0b0,r27,r24,d0bz,d13ch1b1,r13,d1ch1b0z,r37h1b0,d7ch1b0,r30,r5,r29,r39h1b0,r2,r26,d5ch1b0]
                      ·
                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                        linarith only [d0bz,r1,r46,d10a,d1ch1b0z,r20h0b0,d10ch1b0]
                  ·
                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                    have d17ch1b0z : ((-1:ℤ) * g) ≥ 0 := by clear * - d17ch1b0; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                    linarith only [r17,d1ch1b0z,r20h0b0,d17ch1b0z,r46,d0bz,r15,r11,d2ch1b0z]
                ·
                  rcases r37 with r37h0b0 | r37h1b0
                  ·
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                    linarith only [r46,d12ch1b0,r19,r30,r33,d13ch1b1,d1ch1b1,r26,r17,d0bz,r20h0b0,r29,r39h1b0,d1ch1b0z,r13,r37h0b0,d7ch1b0]
                  ·
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                    linarith only [r26,d0bz,d1ch1b1,d7ch1b0,d12ch1b0,r30,r19,r2,d13ch1b1,d1ch1b0z,r37h1b0,d4ch1b0,r46,r13,d4a,r17,r20h0b0,r33,r39h1b0,r29,r5]
      ·
        rcases d5c with d5ch0b0 | d5ch1b0
        ·
          rcases d4c with d4ch0b0 | d4ch1b0
          ·
            rcases d19c with ⟨d19ch0b0,d19ch0b1⟩ | ⟨d19ch1b0,d19ch1b1⟩
            ·
              by_cases sp365 : (fw ≤ (-1:ℤ))
              ·
                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have cg367raw : 0 ≤ 7392 * ((-2:ℤ) + ((-5:ℤ) * R) + ((-2:ℤ) * block) + ((-2:ℤ) * e2) + ((-1:ℤ) * g) + (7 * g1) + ((-2:ℤ) * m) + o + (2 * th) + u1 + ((-14:ℤ) * u15) + (8 * u19) + ((-22:ℤ) * x) + ((-4:ℤ) * zz)) + (5860) := by linarith only [r0,r2,r6,r10,r16,r17,r19,r23,r27,r33,r34,d15a,r50,d1ch1b1,negz,r20h1b0,d19ch0b1,d4ch0b0,sp365]
                have cg367 : 0 ≤ ((-2:ℤ) + ((-5:ℤ) * R) + ((-2:ℤ) * block) + ((-2:ℤ) * e2) + ((-1:ℤ) * g) + (7 * g1) + ((-2:ℤ) * m) + o + (2 * th) + u1 + ((-14:ℤ) * u15) + (8 * u19) + ((-22:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg367raw; omega
                have cg370raw : 0 ≤ 2 * (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) + (1) := by linarith only [r2,r14,r16]
                have cg370 : 0 ≤ (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) := by clear * - cg370raw; omega
                have cg371raw : 0 ≤ 2 * (((-1:ℤ) * R) + ((-1:ℤ) * e2) + fw + ((-2:ℤ) * m) + o + (2 * th) + u1 + ((-1:ℤ) * zz)) + (1) := by linarith only [r0,r10,r14,r16,r19,r33,d1ch1b1,r20h1b0]
                have cg371 : 0 ≤ (((-1:ℤ) * R) + ((-1:ℤ) * e2) + fw + ((-2:ℤ) * m) + o + (2 * th) + u1 + ((-1:ℤ) * zz)) := by clear * - cg371raw; omega
                have cg372raw : 0 ≤ 96 * ((-1:ℤ) + ((-2:ℤ) * R) + ((-1:ℤ) * g) + g1 + ((-3:ℤ) * m) + (3 * th) + u1 + ((-15:ℤ) * u15)) + (58) := by linarith only [r0,r2,r6,r10,r17,r19,r23,r27,r33,d15a,d1ch1b1,r20h1b0,d4ch0b0,sp365]
                have cg372 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * R) + ((-1:ℤ) * g) + g1 + ((-3:ℤ) * m) + (3 * th) + u1 + ((-15:ℤ) * u15)) := by clear * - cg372raw; omega
                have cg374raw : 0 ≤ 96 * ((-1:ℤ) + ((-2:ℤ) * R) + fw + ((-1:ℤ) * g) + g1 + ((-2:ℤ) * m) + o + (2 * th) + u1 + ((-13:ℤ) * u15)) + (78) := by linarith only [r0,r2,r6,r10,r17,r19,r23,r27,r33,d15a,d1ch1b1,r20h1b0,d4ch0b0,sp365]
                have cg374 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * R) + fw + ((-1:ℤ) * g) + g1 + ((-2:ℤ) * m) + o + (2 * th) + u1 + ((-13:ℤ) * u15)) := by clear * - cg374raw; omega
                have cg378raw : 0 ≤ 428 * ((-2:ℤ) + ((-4:ℤ) * R) + ((-2:ℤ) * e2) + (2 * fw) + ((-3:ℤ) * g) + (2 * g1) + ((-6:ℤ) * m) + o + (6 * th) + (3 * u1) + ((-25:ℤ) * u15) + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) + (324) := by linarith only [r0,r16,r17,r19,r27,r33,r34,d15a,r50,d1ch1b1,r20h1b0,d19ch0b1,cg367,cg370,cg371,cg372,cg374]
                have cg378 : 0 ≤ ((-2:ℤ) + ((-4:ℤ) * R) + ((-2:ℤ) * e2) + (2 * fw) + ((-3:ℤ) * g) + (2 * g1) + ((-6:ℤ) * m) + o + (6 * th) + (3 * u1) + ((-25:ℤ) * u15) + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg378raw; omega
                have cg380raw : 0 ≤ 170 * (P + ((-3:ℤ) * R) + ((-2:ℤ) * e2) + (2 * fw) + ((-2:ℤ) * g) + g1 + ((-4:ℤ) * m) + o + (4 * th) + (2 * u1) + ((-15:ℤ) * u15) + ((-1:ℤ) * wp) + ((-2:ℤ) * zz)) + (156) := by linarith only [r0,r6,r7,r14,r16,r17,r19,r22,r23,r27,r33,d15a,d1ch1b1,r20h1b0,d4ch0b0,cg371,cg378]
                have cg380 : 0 ≤ (P + ((-3:ℤ) * R) + ((-2:ℤ) * e2) + (2 * fw) + ((-2:ℤ) * g) + g1 + ((-4:ℤ) * m) + o + (4 * th) + (2 * u1) + ((-15:ℤ) * u15) + ((-1:ℤ) * wp) + ((-2:ℤ) * zz)) := by clear * - cg380raw; omega
                linarith only [r17,cg371,r23,r27,r7,r29,r22,negz,r30,r34,cg380,d19ch0b1,r6,d1ch1b1,r16,r2,r50,r46,d4ch0b0,r26,r41,d7ch1b0]
              ·
                have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have sp365z : fw ≥ 0 := by clear * - sp365; omega
                have cg385raw : 0 ≤ 2528 * ((-1:ℤ) + P + ((-5:ℤ) * R) + ((-1:ℤ) * block) + ((-1:ℤ) * e2) + fw + ((-2:ℤ) * g) + (6 * g1) + ((-2:ℤ) * m) + (2 * th) + u1 + ((-10:ℤ) * u15) + (7 * u19) + ((-1:ℤ) * wp) + ((-20:ℤ) * x) + ((-3:ℤ) * zz)) + (2062) := by linarith only [r0,r2,r6,r7,r16,r17,r19,r22,r23,r27,r33,r34,d15a,r50,d1ch1b1,negz,r20h1b0,d19ch0b1,d4ch0b0,sp365z]
                have cg385 : 0 ≤ ((-1:ℤ) + P + ((-5:ℤ) * R) + ((-1:ℤ) * block) + ((-1:ℤ) * e2) + fw + ((-2:ℤ) * g) + (6 * g1) + ((-2:ℤ) * m) + (2 * th) + u1 + ((-10:ℤ) * u15) + (7 * u19) + ((-1:ℤ) * wp) + ((-20:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg385raw; omega
                have cg389raw : 0 ≤ 2 * (((-1:ℤ) * R) + ((-1:ℤ) * e2) + fw + ((-1:ℤ) * m) + o + th + u1 + ((-1:ℤ) * zz)) + (1) := by linarith only [r0,r9,r14,r16,r19,r33,d1ch1b1,r20h1b0]
                have cg389 : 0 ≤ (((-1:ℤ) * R) + ((-1:ℤ) * e2) + fw + ((-1:ℤ) * m) + o + th + u1 + ((-1:ℤ) * zz)) := by clear * - cg389raw; omega
                linarith only [r17,cg385,r23,r27,r7,r29,cg389,r22,r30,r34,sp365z,d19ch0b1,r6,d1ch1b1,r16,r2,r50,r46,d4ch0b0,r26,r20h1b0,r41,d7ch1b0]
            ·
              have d19ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d19ch1b0; omega
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
              have negz : ((-1:ℤ) + (29 * g1) + (40 * u19) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              linarith only [r27,d1ch1b1,r16,r19,r34,r18,d19ch1b0z,d0bz,d19ch1b1,d1ch1b0z,negz,r50,r0,r28,r48,r35,r33,r13,r20h1b0]
          ·
            have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
            linarith only [r10,d4ch1b0,r20h1b0,r46,r27,d7ch1b0,r17,r26,r2,r29,r5,r30,d1ch1b0z,r23]
        ·
          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
          linarith only [r20h1b0,r27,d7ch1b0,d5a,r46,r26,r29,r30,r17,d1ch1b0z,r5,d5ch1b0,r2,r10]
theorem siteCutHigh (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc block : ℤ)
    (h0 : (a ≥ 0))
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
    (h45 : ((-(if ((a + 0) ≥ (if ((((4 * m) + 0) - 1) ≥ ((((2 * m) + a) + 0) - h)) then (((4 * m) + 0) - 1) else ((((2 * m) + a) + 0) - h))) then (a + 0) else (if ((((4 * m) + 0) - 1) ≥ ((((2 * m) + a) + 0) - h)) then (((4 * m) + 0) - 1) else ((((2 * m) + a) + 0) - h)))) ≤ (4 * R)))
    (h46 : (a = 0))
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
  have r0 : (a ≥ 0) := h0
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
  have d14b : (u14 ≤ (th - m)) := by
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
  have r42 : ((zd - (16 * u16)) = 0) := by
    clear * - h42 u16
    first | exact h42 | (change ((zd - (16 * u16)) = 0) at h42; omega) | (dsimp only [u16]; omega)
  have r43 : (yy = u17) := h43
  have r44 : (zz = u18) := h44
  have r45 : ((-u11) ≤ (4 * R)) := h45
  have r46 : (a = 0) := h46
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
  have d23c : ((g1 > (3 * x)) ∧ (u23 = (4 * u22))) ∨ ((¬ (g1 > (3 * x))) ∧ (0 = u23)) := by
    clear * - u23
    unfold u23
    first | (split <;> omega) | omega
  exact algebraicCut a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc block u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 d0a d0b r18 r19 r22 d4a r23 d5a r24 d6a r26 r27 r28 r29 d7a d7b r30 d8a d8b r31 d9a d9b r32 r33 r34 r35 r36 d10a d11a d11b r38 d12a d12b d14a d14b r40 d15a r41 r42 r43 r44 r45 r46 r47 r48 r49 r50 d21a d22b r51 d1c r20 d2c d4c d5c d6c d7c d8c d9c r37 d10c d11c d12c d13c r39 d14c d17c d18c d19c d20c d23c
#print axioms siteCutHigh
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
