import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
private theorem algebraicCut (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc block u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 : ℤ)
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
    (r12 : (yy ≤ 1))
    (r13 : (zz ≥ 0))
    (r14 : (zz ≤ 1))
    (r15 : ((a + h) = ((2 * o) + yy)))
    (r16 : (o = ((2 * e2) + zz)))
    (r17 : (th = (o + (2 * g))))
    (d0b : (2 > ((m + 1) - (2 * u0))))
    (r18 : (k ≥ ((2 * u0) - 0)))
    (r19 : (loss ≤ (u1 + 0)))
    (d3a : (((u2 + 1) - (2 * u3)) ≥ 0))
    (d3b : (2 > ((u2 + 1) - (2 * u3))))
    (r21 : ((((g - 0) - R) - u3) ≤ P))
    (r22 : (P = (e2 + (2 * wp))))
    (r23 : (u4 ≤ wp))
    (d5a : (u5 ≤ wp))
    (r24 : (u5 ≤ (g + zd)))
    (r26 : (fw = ((sr - o) - g)))
    (r27 : (fw = ((wp + R) - g1)))
    (r28 : (k = (2 * kr)))
    (r29 : (po = (a + (2 * R))))
    (d7b : (u7 ≤ sr))
    (r30 : (u7 ≤ po))
    (d8a : (u8 ≤ po))
    (d8b : (u8 ≤ sr))
    (r31 : (u8 ≤ kr))
    (d9a : (u9 ≤ kr))
    (r32 : (u9 ≤ sr))
    (r33 : (loss = (-(o + (2 * fw)))))
    (r34 : (x = (e2 + wp)))
    (r35 : (V = (kr - (2 * x))))
    (r36 : (sc = ((k + R) - g1)))
    (d12a : (u12 ≤ (((h + 0) + 0) - (2 * m))))
    (d15a : ((g1 - (16 * u15)) ≥ 0))
    (r41 : ((g1 - (16 * u15)) = 0))
    (r44 : (((((2 * u17) - (2 * x)) + loss) - k) ≤ 0))
    (r45 : (((4 * u17) - block) ≤ ((((((7 * x) - g1) - (2 * (loss - k))) + 0) - 0) - 0)))
    (r46 : (block ≥ 0))
    (d19a : (u19 ≥ (((4 * u17) + 0) + u18)))
    (d20b : (4 > (u19 - (4 * u20))))
    (r47 : (block = u21))
    (d1c : ((((2 * m) - th) ≤ 0) ∧ (0 = u1)) ∨ ((¬ (((2 * m) - th) ≤ 0)) ∧ (u1 = ((2 * m) - th))))
    (r20 : ((u0 ≤ (th - m))) ∨ (((((th - m) - 0) - a) = (2 * R))))
    (d2c : (((((th - u0) - h) - 0) ≤ 0) ∧ (0 = u2)) ∨ ((¬ ((((th - u0) - h) - 0) ≤ 0)) ∧ (u2 = (((th - u0) - h) - 0))))
    (d4c : ((u4 = (g + zd))) ∨ ((u4 = (g1 + yd))))
    (d5c : ((u5 = wp)) ∨ ((u5 = (g1 + yd))))
    (d7c : ((u7 = kr)) ∨ ((u7 = sr)))
    (d8c : ((u8 = po)) ∨ ((u8 = sr)))
    (d9c : ((u9 = kr)) ∨ ((u9 = po)))
    (r37 : ((g1 = 0)) ∨ ((zd = 0)))
    (d12c : ((u12 = (((h + 0) + 0) - (2 * m)))) ∨ ((u12 = (((a + 0) + zz) + (4 * (R - g1))))))
    (d13c : ((u12 ≥ 0) ∧ (0 = u13)) ∨ ((¬ (u12 ≥ 0)) ∧ (u13 = u12)))
    (r39 : ((0 ≥ m)) ∨ ((u13 ≤ ((a + 0) - (4 * m)))))
    (r43 : ((0 ≥ g1)) ∨ ((zz = 0)))
    (d17c : (((-V) ≤ 0) ∧ (0 = u17)) ∨ ((¬ ((-V) ≤ 0)) ∧ (u17 = (-V))))
    (d18c : ((u18 = ((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V))) ∨ ((u18 = ((((((g1 - x) + sc) + zz) + yd) + e2) + V))))
    (d21c : ((g1 > (3 * x)) ∧ (u21 = (4 * u20))) ∨ ((¬ (g1 > (3 * x))) ∧ (0 = u21))) : ((((((109 * x) + (16 * zz)) + (19 * R)) + (10 * block)) + 0) ≥ ((29 * g1) + (40 * u17))) := by
  by_contra neg
  rcases d17c with ⟨d17ch0b0,d17ch0b1⟩ | ⟨d17ch1b0,d17ch1b1⟩
  ·
    rcases d1c with ⟨d1ch0b0,d1ch0b1⟩ | ⟨d1ch1b0,d1ch1b1⟩
    ·
      rcases d21c with ⟨d21ch0b0,d21ch0b1⟩ | ⟨d21ch1b0,d21ch1b1⟩
      ·
        rcases d18c with d18ch0b0 | d18ch1b0
        ·
          have d21ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d21ch0b0; omega
          have cg1raw : 0 ≤ 4 * ((-1:ℤ) + block + fw + k + ((-1:ℤ) * kr) + o + ((-1:ℤ) * u17) + ((-3:ℤ) * u20) + x) + (3) := by linarith only [r2,r28,r33,r45,r47,d21ch0b0z,d21ch0b1]
          have cg1 : 0 ≤ ((-1:ℤ) + block + fw + k + ((-1:ℤ) * kr) + o + ((-1:ℤ) * u17) + ((-3:ℤ) * u20) + x) := by clear * - cg1raw; omega
          have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
          have cg3raw : 0 ≤ 80 * ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-3:ℤ) * e2) + fw + g1 + k + ((-1:ℤ) * kr) + ((-1:ℤ) * loss) + o + ((-3:ℤ) * wp) + ((-1:ℤ) * zz)) + (78) := by linarith only [r2,r7,r8,r16,r19,r22,r27,r28,r33,r34,r45,negz,d1ch0b1]
          have cg3 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-3:ℤ) * e2) + fw + g1 + k + ((-1:ℤ) * kr) + ((-1:ℤ) * loss) + o + ((-3:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg3raw; omega
          have d20bz : (3 + ((-1:ℤ) * u19) + (4 * u20)) ≥ 0 := by clear * - d20b; omega
          have cg10raw : 0 ≤ 120 * ((-1:ℤ) + P + ((-16:ℤ) * R) + V + ((-7:ℤ) * block) + ((-2:ℤ) * e2) + (2 * fw) + (24 * g1) + k + ((-3:ℤ) * kr) + o + (31 * u17) + ((-3:ℤ) * u20) + ((-3:ℤ) * wp) + ((-84:ℤ) * x) + ((-14:ℤ) * zz)) + (105) := by linarith only [r0,r6,r14,r16,r19,r22,r27,r28,r33,r34,r35,r36,d19a,d20bz,r47,negz,d1ch0b1,d21ch0b0z,d21ch0b1,d18ch0b0,cg3]
          have cg10 : 0 ≤ ((-1:ℤ) + P + ((-16:ℤ) * R) + V + ((-7:ℤ) * block) + ((-2:ℤ) * e2) + (2 * fw) + (24 * g1) + k + ((-3:ℤ) * kr) + o + (31 * u17) + ((-3:ℤ) * u20) + ((-3:ℤ) * wp) + ((-84:ℤ) * x) + ((-14:ℤ) * zz)) := by clear * - cg10raw; omega
          have cg11raw : 0 ≤ 120 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) + (60) := by linarith only [r14,r16,r19,r33,d1ch0b1]
          have cg11 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) := by clear * - cg11raw; omega
          have cg12raw : 0 ≤ 268 * ((-2:ℤ) + P + ((-8:ℤ) * R) + V + ((-2:ℤ) * block) + ((-4:ℤ) * e2) + (2 * fw) + (12 * g1) + k + ((-3:ℤ) * kr) + (2 * o) + (13 * u17) + ((-5:ℤ) * u20) + ((-4:ℤ) * wp) + ((-36:ℤ) * x) + ((-7:ℤ) * zz)) + (245) := by linarith only [r2,r0,r6,r7,r14,r16,r22,r27,r28,r34,r35,r36,d19a,d20bz,r47,d21ch0b0z,d21ch0b1,d18ch0b0,cg1,cg10]
          have cg12 : 0 ≤ ((-2:ℤ) + P + ((-8:ℤ) * R) + V + ((-2:ℤ) * block) + ((-4:ℤ) * e2) + (2 * fw) + (12 * g1) + k + ((-3:ℤ) * kr) + (2 * o) + (13 * u17) + ((-5:ℤ) * u20) + ((-4:ℤ) * wp) + ((-36:ℤ) * x) + ((-7:ℤ) * zz)) := by clear * - cg12raw; omega
          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
          linarith only [cg12,cg11,cg1,d18ch0b0,d21ch0b1,r47,d20bz,d19a,r36,r35,r34,r28,r27,r22,r18,d0bz,r16,r14,r9,r7,r6,r0,r2]
        ·
          have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
          have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
          have cg17raw : 0 ≤ 168 * ((-1:ℤ) + ((-12:ℤ) * R) + ((-5:ℤ) * block) + ((-1:ℤ) * e2) + (2 * fw) + (18 * g1) + (2 * k) + ((-1:ℤ) * loss) + o + ((-12:ℤ) * u15) + (21 * u17) + ((-1:ℤ) * u20) + ((-1:ℤ) * wp) + ((-60:ℤ) * x) + ((-9:ℤ) * zz)) + (64) := by linarith only [r2,r8,r9,r13,r16,d0bz,r18,r27,r33,r34,d15a,r45,r47,negz,d21ch0b1]
          have cg17 : 0 ≤ ((-1:ℤ) + ((-12:ℤ) * R) + ((-5:ℤ) * block) + ((-1:ℤ) * e2) + (2 * fw) + (18 * g1) + (2 * k) + ((-1:ℤ) * loss) + o + ((-12:ℤ) * u15) + (21 * u17) + ((-1:ℤ) * u20) + ((-1:ℤ) * wp) + ((-60:ℤ) * x) + ((-9:ℤ) * zz)) := by clear * - cg17raw; omega
          have cg18raw : 0 ≤ 168 * ((-1:ℤ) + ((-5:ℤ) * R) + ((-1:ℤ) * block) + ((-1:ℤ) * e2) + (2 * fw) + (7 * g1) + (2 * k) + ((-1:ℤ) * loss) + o + ((-8:ℤ) * u15) + (6 * u17) + ((-2:ℤ) * u20) + ((-1:ℤ) * wp) + ((-19:ℤ) * x) + ((-3:ℤ) * zz)) + (128) := by linarith only [r2,r8,r9,r13,r16,d0bz,r18,r27,r33,r34,d15a,r45,r47,negz,d21ch0b1]
          have cg18 : 0 ≤ ((-1:ℤ) + ((-5:ℤ) * R) + ((-1:ℤ) * block) + ((-1:ℤ) * e2) + (2 * fw) + (7 * g1) + (2 * k) + ((-1:ℤ) * loss) + o + ((-8:ℤ) * u15) + (6 * u17) + ((-2:ℤ) * u20) + ((-1:ℤ) * wp) + ((-19:ℤ) * x) + ((-3:ℤ) * zz)) := by clear * - cg18raw; omega
          have cg19raw : 0 ≤ 168 * ((-1:ℤ) + ((-17:ℤ) * R) + ((-7:ℤ) * block) + ((-1:ℤ) * e2) + (2 * fw) + (25 * g1) + (2 * k) + ((-1:ℤ) * loss) + o + ((-4:ℤ) * u15) + (31 * u17) + ((-3:ℤ) * u20) + ((-1:ℤ) * wp) + ((-87:ℤ) * x) + ((-13:ℤ) * zz)) + (24) := by linarith only [r2,r8,r9,r13,r16,d0bz,r18,r27,r33,r34,d15a,r45,r47,negz,d21ch0b1]
          have cg19 : 0 ≤ ((-1:ℤ) + ((-17:ℤ) * R) + ((-7:ℤ) * block) + ((-1:ℤ) * e2) + (2 * fw) + (25 * g1) + (2 * k) + ((-1:ℤ) * loss) + o + ((-4:ℤ) * u15) + (31 * u17) + ((-3:ℤ) * u20) + ((-1:ℤ) * wp) + ((-87:ℤ) * x) + ((-13:ℤ) * zz)) := by clear * - cg19raw; omega
          have cg20raw : 0 ≤ 168 * ((-1:ℤ) + ((-8:ℤ) * R) + ((-3:ℤ) * block) + ((-2:ℤ) * e2) + fw + (12 * g1) + k + (2 * o) + ((-4:ℤ) * u15) + (15 * u17) + ((-3:ℤ) * u20) + ((-41:ℤ) * x) + ((-7:ℤ) * zz)) + (104) := by linarith only [r2,r8,r9,r13,r16,d0bz,r18,r27,r33,r34,d15a,r45,r47,negz,d21ch0b1]
          have cg20 : 0 ≤ ((-1:ℤ) + ((-8:ℤ) * R) + ((-3:ℤ) * block) + ((-2:ℤ) * e2) + fw + (12 * g1) + k + (2 * o) + ((-4:ℤ) * u15) + (15 * u17) + ((-3:ℤ) * u20) + ((-41:ℤ) * x) + ((-7:ℤ) * zz)) := by clear * - cg20raw; omega
          have cg21raw : 0 ≤ 40 * ((-1:ℤ) + ((-1:ℤ) * R) + block + ((-2:ℤ) * e2) + fw + g1 + (2 * k) + ((-1:ℤ) * kr) + ((-1:ℤ) * loss) + o + ((-4:ℤ) * u15) + ((-1:ℤ) * u17) + ((-3:ℤ) * u20) + ((-1:ℤ) * wp) + x + ((-1:ℤ) * zz)) + (32) := by linarith only [r2,r8,r13,r16,r28,r33,r34,d15a,r45,r47,d21ch0b1,cg18]
          have cg21 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + block + ((-2:ℤ) * e2) + fw + g1 + (2 * k) + ((-1:ℤ) * kr) + ((-1:ℤ) * loss) + o + ((-4:ℤ) * u15) + ((-1:ℤ) * u17) + ((-3:ℤ) * u20) + ((-1:ℤ) * wp) + x + ((-1:ℤ) * zz)) := by clear * - cg21raw; omega
          have cg22raw : 0 ≤ 40 * ((-1:ℤ) + ((-2:ℤ) * R) + ((-3:ℤ) * e2) + (2 * fw) + (3 * g1) + k + (2 * o) + ((-8:ℤ) * u15) + (2 * u17) + ((-2:ℤ) * u20) + ((-1:ℤ) * wp) + ((-6:ℤ) * x) + ((-2:ℤ) * zz)) + (24) := by linarith only [r2,r8,r13,r16,r33,r34,d15a,r45,r47,d21ch0b1,cg18]
          have cg22 : 0 ≤ ((-1:ℤ) + ((-2:ℤ) * R) + ((-3:ℤ) * e2) + (2 * fw) + (3 * g1) + k + (2 * o) + ((-8:ℤ) * u15) + (2 * u17) + ((-2:ℤ) * u20) + ((-1:ℤ) * wp) + ((-6:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg22raw; omega
          have cg23raw : 0 ≤ 40 * ((-1:ℤ) + ((-3:ℤ) * R) + block + ((-2:ℤ) * e2) + (3 * fw) + (4 * g1) + (3 * k) + ((-1:ℤ) * kr) + ((-1:ℤ) * loss) + (2 * o) + ((-12:ℤ) * u15) + u17 + ((-5:ℤ) * u20) + ((-1:ℤ) * wp) + ((-6:ℤ) * x) + ((-2:ℤ) * zz)) + (16) := by linarith only [r2,r8,r13,r16,r28,r33,r34,d15a,r45,r47,d21ch0b1,cg18]
          have cg23 : 0 ≤ ((-1:ℤ) + ((-3:ℤ) * R) + block + ((-2:ℤ) * e2) + (3 * fw) + (4 * g1) + (3 * k) + ((-1:ℤ) * kr) + ((-1:ℤ) * loss) + (2 * o) + ((-12:ℤ) * u15) + u17 + ((-5:ℤ) * u20) + ((-1:ℤ) * wp) + ((-6:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg23raw; omega
          have cg24raw : 0 ≤ 40 * ((-1:ℤ) + ((-4:ℤ) * R) + ((-2:ℤ) * e2) + (3 * fw) + (6 * g1) + (3 * k) + ((-1:ℤ) * kr) + ((-1:ℤ) * loss) + (3 * o) + ((-20:ℤ) * u15) + (3 * u17) + ((-3:ℤ) * u20) + ((-12:ℤ) * x) + ((-2:ℤ) * zz)) + (8) := by linarith only [r2,r8,r13,r16,r28,r33,r34,d15a,r45,r47,d21ch0b1,cg18]
          have cg24 : 0 ≤ ((-1:ℤ) + ((-4:ℤ) * R) + ((-2:ℤ) * e2) + (3 * fw) + (6 * g1) + (3 * k) + ((-1:ℤ) * kr) + ((-1:ℤ) * loss) + (3 * o) + ((-20:ℤ) * u15) + (3 * u17) + ((-3:ℤ) * u20) + ((-12:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg24raw; omega
          have cg25raw : 0 ≤ 104 * ((-2:ℤ) + ((-18:ℤ) * R) + V + ((-7:ℤ) * block) + ((-3:ℤ) * e2) + (3 * fw) + (27 * g1) + (3 * k) + ((-3:ℤ) * kr) + (2 * o) + ((-8:ℤ) * u15) + (34 * u17) + ((-6:ℤ) * u20) + ((-2:ℤ) * wp) + ((-92:ℤ) * x) + ((-15:ℤ) * zz)) + (28) := by linarith only [r9,r16,d0bz,r18,r27,r28,r33,r34,r35,d15a,r47,negz,d17ch0b0,d21ch0b1,cg21,cg22]
          have cg25 : 0 ≤ ((-2:ℤ) + ((-18:ℤ) * R) + V + ((-7:ℤ) * block) + ((-3:ℤ) * e2) + (3 * fw) + (27 * g1) + (3 * k) + ((-3:ℤ) * kr) + (2 * o) + ((-8:ℤ) * u15) + (34 * u17) + ((-6:ℤ) * u20) + ((-2:ℤ) * wp) + ((-92:ℤ) * x) + ((-15:ℤ) * zz)) := by clear * - cg25raw; omega
          have cg26raw : 0 ≤ 104 * ((-2:ℤ) + ((-15:ℤ) * R) + V + ((-6:ℤ) * block) + ((-4:ℤ) * e2) + (2 * fw) + (23 * g1) + (2 * k) + ((-2:ℤ) * kr) + (2 * o) + ((-12:ℤ) * u15) + (29 * u17) + ((-5:ℤ) * u20) + ((-2:ℤ) * wp) + ((-78:ℤ) * x) + ((-13:ℤ) * zz)) + (56) := by linarith only [r9,r16,d0bz,r18,r27,r28,r33,r34,r35,d15a,r47,negz,d17ch0b0,d21ch0b1,cg21,cg22]
          have cg26 : 0 ≤ ((-2:ℤ) + ((-15:ℤ) * R) + V + ((-6:ℤ) * block) + ((-4:ℤ) * e2) + (2 * fw) + (23 * g1) + (2 * k) + ((-2:ℤ) * kr) + (2 * o) + ((-12:ℤ) * u15) + (29 * u17) + ((-5:ℤ) * u20) + ((-2:ℤ) * wp) + ((-78:ℤ) * x) + ((-13:ℤ) * zz)) := by clear * - cg26raw; omega
          have cg27raw : 0 ≤ 104 * ((-2:ℤ) + ((-11:ℤ) * R) + V + ((-4:ℤ) * block) + ((-3:ℤ) * e2) + (2 * fw) + (17 * g1) + (2 * k) + ((-2:ℤ) * kr) + (2 * o) + ((-12:ℤ) * u15) + (21 * u17) + ((-5:ℤ) * u20) + ((-1:ℤ) * wp) + ((-58:ℤ) * x) + ((-10:ℤ) * zz)) + (84) := by linarith only [r9,r16,d0bz,r18,r27,r28,r33,r34,r35,d15a,r47,negz,d17ch0b0,d21ch0b1,cg21,cg22]
          have cg27 : 0 ≤ ((-2:ℤ) + ((-11:ℤ) * R) + V + ((-4:ℤ) * block) + ((-3:ℤ) * e2) + (2 * fw) + (17 * g1) + (2 * k) + ((-2:ℤ) * kr) + (2 * o) + ((-12:ℤ) * u15) + (21 * u17) + ((-5:ℤ) * u20) + ((-1:ℤ) * wp) + ((-58:ℤ) * x) + ((-10:ℤ) * zz)) := by clear * - cg27raw; omega
          have cg28raw : 0 ≤ 104 * ((-2:ℤ) + ((-5:ℤ) * R) + V + ((-1:ℤ) * block) + ((-5:ℤ) * e2) + (3 * fw) + (8 * g1) + (2 * k) + ((-1:ℤ) * kr) + (3 * o) + ((-20:ℤ) * u15) + (7 * u17) + ((-3:ℤ) * u20) + ((-2:ℤ) * wp) + ((-19:ℤ) * x) + ((-5:ℤ) * zz)) + (76) := by linarith only [r9,r16,d0bz,r18,r27,r28,r33,r34,r35,d15a,r47,negz,d17ch0b0,d21ch0b1,cg21,cg22]
          have cg28 : 0 ≤ ((-2:ℤ) + ((-5:ℤ) * R) + V + ((-1:ℤ) * block) + ((-5:ℤ) * e2) + (3 * fw) + (8 * g1) + (2 * k) + ((-1:ℤ) * kr) + (3 * o) + ((-20:ℤ) * u15) + (7 * u17) + ((-3:ℤ) * u20) + ((-2:ℤ) * wp) + ((-19:ℤ) * x) + ((-5:ℤ) * zz)) := by clear * - cg28raw; omega
          by_cases sp29 : (block ≤ (-1:ℤ))
          ·
            have d20bz : (3 + ((-1:ℤ) * u19) + (4 * u20)) ≥ 0 := by clear * - d20b; omega
            have cg30raw : 0 ≤ 30 * (2 + ((-2:ℤ) * R) + block + ((-3:ℤ) * e2) + (2 * fw) + (2 * g1) + ((-2:ℤ) * kr) + (2 * o) + ((-16:ℤ) * u15) + ((-4:ℤ) * u17) + ((-2:ℤ) * wp) + (4 * x) + ((-1:ℤ) * zz)) + (16) := by linarith only [r2,r5,r13,r16,r19,r27,r28,r33,r34,r35,r36,d15a,d19a,d20bz,r47,d1ch0b1,d18ch1b0,d21ch0b1,cg21]
            have cg30 : 0 ≤ (2 + ((-2:ℤ) * R) + block + ((-3:ℤ) * e2) + (2 * fw) + (2 * g1) + ((-2:ℤ) * kr) + (2 * o) + ((-16:ℤ) * u15) + ((-4:ℤ) * u17) + ((-2:ℤ) * wp) + (4 * x) + ((-1:ℤ) * zz)) := by clear * - cg30raw; omega
            have cg39raw : 0 ≤ 2 * ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + fw + (2 * g1) + k + ((-1:ℤ) * kr) + o + ((-12:ℤ) * u15) + u17 + ((-1:ℤ) * u20) + ((-1:ℤ) * wp) + ((-3:ℤ) * x) + ((-1:ℤ) * zz)) + (1) := by linarith only [r7,r8,r22,r28,d15a,cg22]
            have cg39 : 0 ≤ ((-1:ℤ) + P + ((-1:ℤ) * R) + ((-2:ℤ) * e2) + fw + (2 * g1) + k + ((-1:ℤ) * kr) + o + ((-12:ℤ) * u15) + u17 + ((-1:ℤ) * u20) + ((-1:ℤ) * wp) + ((-3:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg39raw; omega
            have cg51raw : 0 ≤ 336 * (1 + P + ((-3:ℤ) * R) + block + ((-5:ℤ) * e2) + (3 * fw) + (4 * g1) + ((-2:ℤ) * kr) + (3 * o) + ((-28:ℤ) * u15) + ((-3:ℤ) * u17) + ((-1:ℤ) * u20) + ((-4:ℤ) * wp) + (2 * x) + ((-2:ℤ) * zz)) + (330) := by linarith only [r2,r5,r7,r16,r19,r22,r27,r28,r33,r34,r35,r36,d15a,d19a,d20bz,r47,negz,d1ch0b1,d18ch1b0,d21ch0b1,cg30]
            have cg51 : 0 ≤ (1 + P + ((-3:ℤ) * R) + block + ((-5:ℤ) * e2) + (3 * fw) + (4 * g1) + ((-2:ℤ) * kr) + (3 * o) + ((-28:ℤ) * u15) + ((-3:ℤ) * u17) + ((-1:ℤ) * u20) + ((-4:ℤ) * wp) + (2 * x) + ((-2:ℤ) * zz)) := by clear * - cg51raw; omega
            have cg57raw : 0 ≤ 48 * (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) + (24) := by linarith only [r14,r16,r19,r33,d1ch0b1]
            have cg57 : 0 ≤ (((-1:ℤ) * e2) + fw + o + ((-1:ℤ) * zz)) := by clear * - cg57raw; omega
            have cg60raw : 0 ≤ 18 * (1 + (2 * P) + ((-3:ℤ) * R) + block + ((-6:ℤ) * e2) + (3 * fw) + (4 * g1) + ((-2:ℤ) * kr) + (3 * o) + ((-28:ℤ) * u15) + ((-3:ℤ) * u17) + ((-1:ℤ) * u20) + ((-5:ℤ) * wp) + (2 * x) + ((-3:ℤ) * zz)) + (15) := by linarith only [r5,r7,r14,r16,r22,r27,r34,r35,r36,d15a,d19a,d20bz,r47,d18ch1b0,d21ch0b1,cg39,cg51,cg57]
            have cg60 : 0 ≤ (1 + (2 * P) + ((-3:ℤ) * R) + block + ((-6:ℤ) * e2) + (3 * fw) + (4 * g1) + ((-2:ℤ) * kr) + (3 * o) + ((-28:ℤ) * u15) + ((-3:ℤ) * u17) + ((-1:ℤ) * u20) + ((-5:ℤ) * wp) + (2 * x) + ((-3:ℤ) * zz)) := by clear * - cg60raw; omega
            linarith only [cg60,cg57,cg39,r2,r7,r16,r27,r34,r28,r41,r22,r47,d21ch0b1,r14,negz]
          ·
            have cg67raw : 0 ≤ 8 * ((-2:ℤ) + ((-2:ℤ) * R) + block + ((-5:ℤ) * e2) + (3 * fw) + (3 * g1) + (2 * k) + ((-1:ℤ) * kr) + (4 * o) + ((-12:ℤ) * u15) + u17 + ((-5:ℤ) * u20) + ((-1:ℤ) * wp) + ((-4:ℤ) * x) + ((-2:ℤ) * zz)) + (6) := by linarith only [r2,r8,r13,r16,r28,r33,d15a,r47,d21ch0b1,cg21,cg22]
            have cg67 : 0 ≤ ((-2:ℤ) + ((-2:ℤ) * R) + block + ((-5:ℤ) * e2) + (3 * fw) + (3 * g1) + (2 * k) + ((-1:ℤ) * kr) + (4 * o) + ((-12:ℤ) * u15) + u17 + ((-5:ℤ) * u20) + ((-1:ℤ) * wp) + ((-4:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg67raw; omega
            have cg68raw : 0 ≤ 8 * ((-1:ℤ) + ((-1:ℤ) * R) + ((-3:ℤ) * e2) + fw + (2 * g1) + k + ((-1:ℤ) * kr) + (2 * o) + ((-12:ℤ) * u15) + u17 + ((-1:ℤ) * u20) + ((-3:ℤ) * x) + ((-1:ℤ) * zz)) + (4) := by linarith only [r2,r8,r13,r16,r28,d15a,cg22]
            have cg68 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * R) + ((-3:ℤ) * e2) + fw + (2 * g1) + k + ((-1:ℤ) * kr) + (2 * o) + ((-12:ℤ) * u15) + u17 + ((-1:ℤ) * u20) + ((-3:ℤ) * x) + ((-1:ℤ) * zz)) := by clear * - cg68raw; omega
            have cg71raw : 0 ≤ 8 * ((-3:ℤ) + P + ((-4:ℤ) * R) + V + block + ((-7:ℤ) * e2) + (4 * fw) + (6 * g1) + (3 * k) + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + (4 * o) + ((-20:ℤ) * u15) + (3 * u17) + ((-7:ℤ) * u20) + ((-4:ℤ) * wp) + ((-8:ℤ) * x) + ((-4:ℤ) * zz)) + (6) := by linarith only [r2,r7,r16,r19,r22,r27,r33,r34,r35,d15a,r47,d1ch0b1,d21ch0b1,cg21,cg28,cg67]
            have cg71 : 0 ≤ ((-3:ℤ) + P + ((-4:ℤ) * R) + V + block + ((-7:ℤ) * e2) + (4 * fw) + (6 * g1) + (3 * k) + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + (4 * o) + ((-20:ℤ) * u15) + (3 * u17) + ((-7:ℤ) * u20) + ((-4:ℤ) * wp) + ((-8:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg71raw; omega
            have cg97raw : 0 ≤ 324 * (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) + (162) := by linarith only [r2,r14,r16]
            have cg97 : 0 ≤ (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) := by clear * - cg97raw; omega
            have cg109raw : 0 ≤ 28 * ((-2:ℤ) + P + ((-2:ℤ) * R) + V + block + ((-5:ℤ) * e2) + (2 * fw) + (3 * g1) + (2 * k) + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + (2 * o) + ((-16:ℤ) * u15) + ((-4:ℤ) * u20) + ((-3:ℤ) * wp) + x + ((-2:ℤ) * zz)) + (20) := by linarith only [r7,r8,r16,r19,r22,r27,r28,r34,r35,d15a,r47,d1ch0b1,d21ch0b1,cg21,cg71]
            have cg109 : 0 ≤ ((-2:ℤ) + P + ((-2:ℤ) * R) + V + block + ((-5:ℤ) * e2) + (2 * fw) + (3 * g1) + (2 * k) + ((-2:ℤ) * kr) + ((-1:ℤ) * loss) + (2 * o) + ((-16:ℤ) * u15) + ((-4:ℤ) * u20) + ((-3:ℤ) * wp) + x + ((-2:ℤ) * zz)) := by clear * - cg109raw; omega
            have d20bz : (3 + ((-1:ℤ) * u19) + (4 * u20)) ≥ 0 := by clear * - d20b; omega
            have cg129raw : 0 ≤ 42 * ((-2:ℤ) + (2 * P) + ((-3:ℤ) * R) + V + block + ((-8:ℤ) * e2) + (3 * fw) + (4 * g1) + (2 * k) + ((-3:ℤ) * kr) + ((-1:ℤ) * loss) + (3 * o) + ((-20:ℤ) * u15) + ((-1:ℤ) * u17) + ((-3:ℤ) * u20) + ((-5:ℤ) * wp) + (2 * x) + ((-3:ℤ) * zz)) + (38) := by linarith only [r5,r7,r8,r16,r19,r22,r27,r28,r33,r34,r35,r36,d15a,d19a,d20bz,r47,d1ch0b1,d18ch1b0,d21ch0b1,cg68,cg109]
            have cg129 : 0 ≤ ((-2:ℤ) + (2 * P) + ((-3:ℤ) * R) + V + block + ((-8:ℤ) * e2) + (3 * fw) + (4 * g1) + (2 * k) + ((-3:ℤ) * kr) + ((-1:ℤ) * loss) + (3 * o) + ((-20:ℤ) * u15) + ((-1:ℤ) * u17) + ((-3:ℤ) * u20) + ((-5:ℤ) * wp) + (2 * x) + ((-3:ℤ) * zz)) := by clear * - cg129raw; omega
            linarith only [cg129,cg97,r2,r7,r16,r19,r27,r34,r33,r28,r36,r35,r41,r22,d20bz,r47,d1ch0b1,d18ch1b0,d21ch0b1,d19a,r5,negz]
      ·
        have d21ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d21ch1b0; omega
        have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
        linarith only [r2,r22,d17ch0b1,d21ch1b0z,r34,d1ch0b1,r4,r27,r7,r19,negz,r33,r16,r46]
    ·
      rcases r39 with r39h0b0 | r39h1b0
      ·
        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
        linarith only [r10,d1ch1b0z,r39h0b0]
      ·
        rcases d13c with ⟨d13ch0b0,d13ch0b1⟩ | ⟨d13ch1b0,d13ch1b1⟩
        ·
          have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
          linarith only [d13ch0b0,r10,r17,r15,d1ch1b0z,d13ch0b1,d12a,r3,r39h1b0,r12]
        ·
          rcases d2c with ⟨d2ch0b0,d2ch0b1⟩ | ⟨d2ch1b0,d2ch1b1⟩
          ·
            rcases r20 with r20h0b0 | r20h1b0
            ·
              rcases d8c with d8ch0b0 | d8ch1b0
              ·
                have cg132raw : 0 ≤ 2 * ((-1:ℤ) * u3) + (1) := by linarith only [d3a,d2ch0b1]
                have cg132 : 0 ≤ ((-1:ℤ) * u3) := by clear * - cg132raw; omega
                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                linarith only [r33,d8ch0b0,d0bz,r26,r22,d1ch1b1,r19,r34,negz,d17ch0b1,d1ch1b0z,r20h0b0,r27,d8b,r29,r46,r21,r0,r14,cg132,r17,r16]
              ·
                rcases d9c with d9ch0b0 | d9ch1b0
                ·
                  rcases d12c with d12ch0b0 | d12ch1b0
                  ·
                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                    linarith only [d13ch1b1,d2ch0b0,r17,r15,d1ch1b0z,d12ch0b0,r12,r3,r39h1b0,r20h0b0]
                  ·
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                    linarith only [d0bz,r16,r32,negz,r39h1b0,d17ch0b0,r45,r35,r14,d1ch1b0z,d9ch0b0,r26,d13ch1b1,r28,r34,r17,d12ch1b0,r27,r20h0b0,r33]
                ·
                  have cg133raw : 0 ≤ 2 * ((-1:ℤ) * u3) + (1) := by linarith only [d3a,d2ch0b1]
                  have cg133 : 0 ≤ ((-1:ℤ) * u3) := by clear * - cg133raw; omega
                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                  linarith only [r21,r14,r34,r27,d17ch0b1,d9ch1b0,r46,r33,r22,r32,r0,negz,r26,r20h0b0,d1ch1b1,r19,d0bz,r17,cg133,r16,d1ch1b0z,r29]
            ·
              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
              have cg134raw : 0 ≤ 2 * ((-1:ℤ) + ((-1:ℤ) * g) + m) + (1) := by linarith only [r2,r17,d1ch1b0z]
              have cg134 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * g) + m) := by clear * - cg134raw; omega
              have cg135raw : 0 ≤ 2 * ((-1:ℤ) * u3) + (1) := by linarith only [d3a,d2ch0b1]
              have cg135 : 0 ≤ ((-1:ℤ) * u3) := by clear * - cg135raw; omega
              have d3bz : (((-1:ℤ) * u2) + (2 * u3)) ≥ 0 := by clear * - d3b; omega
              have cg136raw : 0 ≤ 2 * (((-1:ℤ) * e2) + o + ((-1:ℤ) * u2) + u3 + ((-1:ℤ) * zz)) + (1) := by linarith only [r2,r14,r16,d3bz,d2ch0b1]
              have cg136 : 0 ≤ (((-1:ℤ) * e2) + o + ((-1:ℤ) * u2) + u3 + ((-1:ℤ) * zz)) := by clear * - cg136raw; omega
              have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have cg137raw : 0 ≤ 7296 * ((-1:ℤ) + P + ((-2:ℤ) * R) + ((-3:ℤ) * e2) + (2 * fw) + ((-3:ℤ) * g) + (3 * g1) + ((-1:ℤ) * m) + o + (2 * th) + u1 + ((-13:ℤ) * u15) + u17 + ((-1:ℤ) * u2) + (2 * u3) + ((-2:ℤ) * wp) + ((-4:ℤ) * x) + ((-2:ℤ) * zz)) + (2892) := by linarith only [r0,r10,r16,r17,r19,d3bz,r21,r22,d1ch1b1,r27,r33,r34,d15a,r46,negz,d2ch0b1,d17ch0b1,r20h1b0,cg134,cg136]
              have cg137 : 0 ≤ ((-1:ℤ) + P + ((-2:ℤ) * R) + ((-3:ℤ) * e2) + (2 * fw) + ((-3:ℤ) * g) + (3 * g1) + ((-1:ℤ) * m) + o + (2 * th) + u1 + ((-13:ℤ) * u15) + u17 + ((-1:ℤ) * u2) + (2 * u3) + ((-2:ℤ) * wp) + ((-4:ℤ) * x) + ((-2:ℤ) * zz)) := by clear * - cg137raw; omega
              have cg145raw : 0 ≤ 70 * ((-1:ℤ) + P + ((-3:ℤ) * e2) + fw + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + o + th + u1 + ((-13:ℤ) * u15) + ((-1:ℤ) * u2) + u3 + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) + (58) := by linarith only [r3,r16,r17,r19,d3bz,r21,r22,d1ch1b1,r33,r34,d15a,d2ch0b1,d17ch0b1,cg134,cg137]
              have cg145 : 0 ≤ ((-1:ℤ) + P + ((-3:ℤ) * e2) + fw + ((-1:ℤ) * g) + g1 + ((-1:ℤ) * m) + o + th + u1 + ((-13:ℤ) * u15) + ((-1:ℤ) * u2) + u3 + ((-2:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg145raw; omega
              have cg151raw : 0 ≤ 342 * (P + ((-5:ℤ) * R) + ((-2:ℤ) * block) + ((-3:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + (8 * g1) + ((-1:ℤ) * m) + o + th + u1 + ((-18:ℤ) * u15) + (8 * u17) + ((-2:ℤ) * u2) + (2 * u3) + ((-3:ℤ) * wp) + ((-22:ℤ) * x) + ((-5:ℤ) * zz)) + (96) := by linarith only [r0,r14,r16,r17,r19,d3bz,r21,r22,d1ch1b1,r27,r33,r34,d15a,r46,negz,d2ch0b1,d17ch0b1,r20h1b0,cg145]
              have cg151 : 0 ≤ (P + ((-5:ℤ) * R) + ((-2:ℤ) * block) + ((-3:ℤ) * e2) + (2 * fw) + ((-1:ℤ) * g) + (8 * g1) + ((-1:ℤ) * m) + o + th + u1 + ((-18:ℤ) * u15) + (8 * u17) + ((-2:ℤ) * u2) + (2 * u3) + ((-3:ℤ) * wp) + ((-22:ℤ) * x) + ((-5:ℤ) * zz)) := by clear * - cg151raw; omega
              have cg156raw : 0 ≤ 36 * ((-1:ℤ) + P + ((-2:ℤ) * e2) + (2 * fw) + ((-2:ℤ) * g) + g1 + ((-1:ℤ) * m) + o + (2 * th) + u1 + ((-10:ℤ) * u15) + ((-1:ℤ) * u2) + u3 + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) + (34) := by linarith only [r0,r10,r14,r16,r17,r19,d3bz,r21,r22,d1ch1b1,r27,r33,d15a,d2ch0b1,r20h1b0,cg145]
              have cg156 : 0 ≤ ((-1:ℤ) + P + ((-2:ℤ) * e2) + (2 * fw) + ((-2:ℤ) * g) + g1 + ((-1:ℤ) * m) + o + (2 * th) + u1 + ((-10:ℤ) * u15) + ((-1:ℤ) * u2) + u3 + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg156raw; omega
              have cg157raw : 0 ≤ 36 * ((-1:ℤ) + (2 * P) + ((-4:ℤ) * R) + ((-1:ℤ) * block) + ((-5:ℤ) * e2) + (3 * fw) + ((-2:ℤ) * g) + (5 * g1) + ((-3:ℤ) * m) + (2 * o) + (3 * th) + (2 * u1) + ((-16:ℤ) * u15) + (4 * u17) + ((-2:ℤ) * u2) + (2 * u3) + ((-4:ℤ) * wp) + ((-11:ℤ) * x) + ((-4:ℤ) * zz)) + (33) := by linarith only [r0,r10,r14,r16,r17,r19,d3bz,r21,r22,d1ch1b1,r27,r33,d15a,d2ch0b1,r20h1b0,cg145,cg151]
              have cg157 : 0 ≤ ((-1:ℤ) + (2 * P) + ((-4:ℤ) * R) + ((-1:ℤ) * block) + ((-5:ℤ) * e2) + (3 * fw) + ((-2:ℤ) * g) + (5 * g1) + ((-3:ℤ) * m) + (2 * o) + (3 * th) + (2 * u1) + ((-16:ℤ) * u15) + (4 * u17) + ((-2:ℤ) * u2) + (2 * u3) + ((-4:ℤ) * wp) + ((-11:ℤ) * x) + ((-4:ℤ) * zz)) := by clear * - cg157raw; omega
              linarith only [r19,cg135,cg157,r17,r27,r0,r14,r33,r16,r22,d17ch0b1,r41,r34,d2ch0b1,r20h1b0,r46,r21,negz,d1ch1b1,cg156]
          ·
            rcases d4c with d4ch0b0 | d4ch1b0
            ·
              rcases r20 with r20h0b0 | r20h1b0
              ·
                rcases d8c with d8ch0b0 | d8ch1b0
                ·
                  have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                  linarith only [d8ch0b0,d4ch0b0,d1ch1b0z,negz,d0bz,r46,r34,r14,r33,r19,r17,r26,d17ch0b1,r0,r16,d1ch1b1,r23,r29,r6,d8b,r27,r20h0b0]
                ·
                  rcases d9c with d9ch0b0 | d9ch1b0
                  ·
                    rcases r43 with r43h0b0 | r43h1b0
                    ·
                      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                      have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                      have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                      linarith only [r1,r21,r26,r7,r12,r22,d2ch1b1,d0bz,r46,d1ch1b0z,negz,r16,r20h0b0,d17ch0b1,r15,r34,d8a,r17,r14,r27,d8ch1b0,r43h0b0,d3a,r29]
                    ·
                      rcases d5c with d5ch0b0 | d5ch1b0
                      ·
                        rcases d7c with d7ch0b0 | d7ch1b0
                        ·
                          rcases d18c with d18ch0b0 | d18ch1b0
                          ·
                            rcases d21c with ⟨d21ch0b0,d21ch0b1⟩ | ⟨d21ch1b0,d21ch1b1⟩
                            ·
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d20bz : (3 + ((-1:ℤ) * u19) + (4 * u20)) ≥ 0 := by clear * - d20b; omega
                              linarith only [d7ch0b0,negz,r34,r26,r17,d1ch1b0z,r47,d19a,r23,r28,r35,d7b,r30,r6,r27,r18,r16,d0bz,d18ch0b0,r43h1b0,r36,r20h0b0,r29,r0,d4ch0b0,d21ch0b1,d20bz]
                            ·
                              have d21ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d21ch1b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              linarith only [r27,r16,r34,d21ch1b0z,r20h0b0,r19,negz,d4ch0b0,r46,r33,d1ch1b0z,d0bz,r23,d17ch0b1,r17,d1ch1b1,r43h1b0,r6]
                          ·
                            rcases d21c with ⟨d21ch0b0,d21ch0b1⟩ | ⟨d21ch1b0,d21ch1b1⟩
                            ·
                              have d20bz : (3 + ((-1:ℤ) * u19) + (4 * u20)) ≥ 0 := by clear * - d20b; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r18,d20bz,r20h0b0,r17,r5,r35,d19a,r36,r23,r27,d21ch0b1,d1ch1b0z,d18ch1b0,r28,d4ch0b0,r26,d7ch0b0,d0bz,r6,r43h1b0,r2,r47,negz,r16,r34,d7b]
                            ·
                              have d21ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d21ch1b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              linarith only [r20h0b0,r43h1b0,r16,r23,d17ch0b1,r46,d4ch0b0,r33,r19,d21ch1b0z,r6,r34,r17,d1ch1b1,d0bz,d1ch1b0z,negz,r27]
                        ·
                          rcases d18c with d18ch0b0 | d18ch1b0
                          ·
                            rcases d21c with ⟨d21ch0b0,d21ch0b1⟩ | ⟨d21ch1b0,d21ch1b1⟩
                            ·
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d20bz : (3 + ((-1:ℤ) * u19) + (4 * u20)) ≥ 0 := by clear * - d20b; omega
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              linarith only [r16,r34,d0bz,r17,r26,r36,r20h0b0,d4ch0b0,r30,r18,r6,r47,d20bz,r29,r0,d9ch0b0,r32,r28,r23,d7ch1b0,r43h1b0,d18ch0b0,negz,r27,d21ch0b1,d19a,d1ch1b0z,r35]
                            ·
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d21ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d21ch1b0; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              linarith only [r23,r20h0b0,r27,negz,d0bz,r43h1b0,r16,r26,r32,r34,d21ch1b0z,d1ch1b0z,r28,r6,d4ch0b0,r46,r17,r18,d17ch0b1,d9ch0b0]
                          ·
                            rcases d21c with ⟨d21ch0b0,d21ch0b1⟩ | ⟨d21ch1b0,d21ch1b1⟩
                            ·
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              have d20bz : (3 + ((-1:ℤ) * u19) + (4 * u20)) ≥ 0 := by clear * - d20b; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              linarith only [r36,negz,r17,d17ch0b0,r23,r34,r27,r43h1b0,r28,d18ch1b0,r16,r5,r20h0b0,r2,r6,r35,r26,r47,d0bz,d4ch0b0,d20bz,d9ch0b0,r32,d19a,d1ch1b0z,d21ch0b1]
                            ·
                              have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                              have d21ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d21ch1b0; omega
                              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                              linarith only [r46,r32,d9ch0b0,r34,r43h1b0,d4ch0b0,r6,r23,r20h0b0,negz,d17ch0b1,r16,r28,r17,r26,r27,r18,d1ch1b0z,d21ch1b0z,d0bz]
                      ·
                        have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                        have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                        linarith only [r29,r46,d8ch1b0,r34,r27,r15,r5,d5a,d8a,d1ch1b0z,r12,negz,r8,d17ch0b1,r16,r43h1b0,r17,d0bz,r1,r2,d5ch1b0,r26,r20h0b0]
                  ·
                    have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                    have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                    have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                    linarith only [r19,r14,r20h0b0,r23,r6,d9ch1b0,r46,r16,r33,r34,d1ch1b0z,r32,r17,d1ch1b1,d0bz,negz,d17ch0b1,r0,r29,r27,r26,d4ch0b0]
              ·
                have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
                have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
                have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
                linarith only [negz,r20h1b0,r19,d1ch1b1,r0,r33,d4ch0b0,d0bz,d17ch0b1,r14,r1,r34,r6,r27,d1ch1b0z,r16,r17,d2ch1b0z,r46,r23]
            ·
              have d1ch1b0z : ((-1:ℤ) + (2 * m) + ((-1:ℤ) * th)) ≥ 0 := by clear * - d1ch1b0; omega
              have cg164raw : 0 ≤ 114 * ((-1:ℤ) + ((-1:ℤ) * g) + m) + (57) := by linarith only [r2,r17,d1ch1b0z]
              have cg164 : 0 ≤ ((-1:ℤ) + ((-1:ℤ) * g) + m) := by clear * - cg164raw; omega
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              have d2ch1b0z : ((-1:ℤ) + th + ((-1:ℤ) * u0) + ((-1:ℤ) * h)) ≥ 0 := by clear * - d2ch1b0; omega
              have cg169raw : 0 ≤ 12 * (P + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + h + u0 + u2 + ((-1:ℤ) * u3) + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) + (9) := by linarith only [r2,r1,r7,r14,r16,r17,d0bz,d3a,r22,d2ch1b1,d2ch1b0z,cg164]
              have cg169 : 0 ≤ (P + ((-1:ℤ) * e2) + ((-1:ℤ) * g) + h + u0 + u2 + ((-1:ℤ) * u3) + ((-1:ℤ) * wp) + ((-1:ℤ) * zz)) := by clear * - cg169raw; omega
              have cg172raw : 0 ≤ 12 * (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) + (6) := by linarith only [r2,r14,r16]
              have cg172 : 0 ≤ (((-1:ℤ) * e2) + o + ((-1:ℤ) * zz)) := by clear * - cg172raw; omega
              have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              linarith only [r34,d17ch0b1,negz,r16,d2ch1b1,cg172,r17,r23,r7,r21,r46,r5,d4ch1b0,r2,r22,cg169]
  ·
    rcases d5c with d5ch0b0 | d5ch1b0
    ·
      rcases d4c with d4ch0b0 | d4ch1b0
      ·
        rcases d8c with d8ch0b0 | d8ch1b0
        ·
          have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
          have d17ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d17ch1b0; omega
          linarith only [d17ch1b1,r6,negz,d17ch1b0z,r29,d8ch0b0,r28,r35,r27,d8b,r3,r0,r16,r46,r34,r23,r33,r13,d4ch0b0,r2,r26,r45]
        ·
          rcases d9c with d9ch0b0 | d9ch1b0
          ·
            rcases r37 with r37h0b0 | r37h1b0
            ·
              have d17ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d17ch1b0; omega
              have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
              have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
              linarith only [r16,r37h0b0,d17ch1b0z,r9,r13,r18,r34,r33,r46,negz,r44,d0bz,r28,r27,r35,d17ch1b1]
            ·
              rcases d21c with ⟨d21ch0b0,d21ch0b1⟩ | ⟨d21ch1b0,d21ch1b1⟩
              ·
                rcases d18c with d18ch0b0 | d18ch1b0
                ·
                  have d17ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d17ch1b0; omega
                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  have d20bz : (3 + ((-1:ℤ) * u19) + (4 * u20)) ≥ 0 := by clear * - d20b; omega
                  have d21ch0b0z : ((-1:ℤ) + g1 + ((-3:ℤ) * x)) ≥ 0 := by clear * - d21ch0b0; omega
                  linarith only [r47,r24,r0,r33,d17ch1b0z,r45,r6,r26,r28,d19a,r31,r35,d8ch1b0,r27,r34,d5ch0b0,negz,d18ch0b0,d20bz,r13,d21ch0b0z,d21ch0b1,r16,r36]
                ·
                  have d17ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d17ch1b0; omega
                  have d20bz : (3 + ((-1:ℤ) * u19) + (4 * u20)) ≥ 0 := by clear * - d20b; omega
                  have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                  linarith only [r45,d18ch1b0,d17ch1b0z,r5,r36,r24,r37h1b0,r35,r34,d20bz,r13,d8ch1b0,r2,d5ch0b0,d21ch0b1,r16,r31,r47,d19a,r27,r28,negz,r26,r33]
              ·
                have d17ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d17ch1b0; omega
                have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
                have d21ch1b0z : ((3 * x) + ((-1:ℤ) * g1)) ≥ 0 := by clear * - d21ch1b0; omega
                linarith only [r27,r35,r16,r13,r31,r28,d5ch0b0,r24,r37h1b0,r34,d17ch1b0z,r33,r46,d8ch1b0,r45,negz,d17ch1b1,d21ch1b0z,r26]
          ·
            have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
            have d17ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d17ch1b0; omega
            linarith only [negz,r32,r46,d17ch1b0z,r27,r6,d4ch0b0,r34,r23,r16,r44,r29,r35,d17ch1b1,r26,r14,r28,r0,r33,d9ch1b0,d9a]
      ·
        have d17ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d17ch1b0; omega
        have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
        have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
        linarith only [r35,r33,d17ch1b0z,r34,negz,r46,r16,d4ch1b0,r18,r23,r28,d17ch1b1,r5,r27,r9,r44,r2,r13,d0bz]
    ·
      have d17ch1b0z : ((-1:ℤ) + ((-1:ℤ) * V)) ≥ 0 := by clear * - d17ch1b0; omega
      have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
      have negz : ((-1:ℤ) + (29 * g1) + (40 * u17) + ((-109:ℤ) * x) + ((-16:ℤ) * zz) + ((-19:ℤ) * R) + ((-10:ℤ) * block)) ≥ 0 := by clear * - neg; omega
      linarith only [r13,r35,r2,r34,r27,d17ch1b0z,r45,r18,d5a,r16,r9,d5ch1b0,r46,d17ch1b1,r33,d0bz,r28,r5,negz]
theorem siteCutExt (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc block : ℤ)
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
    (h39 : ((m > 0) → ((if ((if ((((h + 0) + 0) - (2 * m)) ≤ (((a + 0) + zz) + (4 * (R - g1)))) then (((h + 0) + 0) - (2 * m)) else (((a + 0) + zz) + (4 * (R - g1)))) ≥ 0) then 0 else (if ((((h + 0) + 0) - (2 * m)) ≤ (((a + 0) + zz) + (4 * (R - g1)))) then (((h + 0) + 0) - (2 * m)) else (((a + 0) + zz) + (4 * (R - g1))))) ≤ ((a + 0) - (4 * m)))))
    (h41 : ((g1 % 16) = 0))
    (h43 : ((g1 > 0) → (zz = 0)))
    (h44 : (((((2 * (if ((-V) ≤ 0) then 0 else (-V))) - (2 * x)) + loss) - k) ≤ 0))
    (h45 : (((4 * (if ((-V) ≤ 0) then 0 else (-V))) - block) ≤ ((((((7 * x) - g1) - (2 * (loss - k))) + 0) - 0) - 0)))
    (h46 : (block ≥ 0))
    (h47 : (block = (if (g1 > (3 * x)) then (4 * ((if ((((4 * (if ((-V) ≤ 0) then 0 else (-V))) + 0) + (if (((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) ≤ ((((((g1 - x) + sc) + zz) + yd) + e2) + V)) then ((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) else ((((((g1 - x) + sc) + zz) + yd) + e2) + V))) ≥ 0) then (((4 * (if ((-V) ≤ 0) then 0 else (-V))) + 0) + (if (((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) ≤ ((((((g1 - x) + sc) + zz) + yd) + e2) + V)) then ((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) else ((((((g1 - x) + sc) + zz) + yd) + e2) + V))) else 0) / 4)) else 0))) : ((((((109 * x) + (16 * zz)) + (19 * R)) + (10 * block)) + 0) ≥ ((29 * g1) + (40 * (if ((-V) ≤ 0) then 0 else (-V))))) := by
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
  let u10 : ℤ := (if ((((4 * m) + 0) - 0) ≥ ((((2 * m) + a) + 0) - h)) then (((4 * m) + 0) - 0) else ((((2 * m) + a) + 0) - h))
  let u11 : ℤ := (if ((a + 0) ≥ u10) then (a + 0) else u10)
  let u12 : ℤ := (if ((((h + 0) + 0) - (2 * m)) ≤ (((a + 0) + zz) + (4 * (R - g1)))) then (((h + 0) + 0) - (2 * m)) else (((a + 0) + zz) + (4 * (R - g1))))
  let u13 : ℤ := (if (u12 ≥ 0) then 0 else u12)
  let u14 : ℤ := (if (u0 ≤ (th - m)) then u0 else (th - m))
  let u15 : ℤ := (g1 / 16)
  let u16 : ℤ := (zd / 16)
  let u17 : ℤ := (if ((-V) ≤ 0) then 0 else (-V))
  let u18 : ℤ := (if (((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) ≤ ((((((g1 - x) + sc) + zz) + yd) + e2) + V)) then ((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) else ((((((g1 - x) + sc) + zz) + yd) + e2) + V))
  let u19 : ℤ := (if ((((4 * u17) + 0) + u18) ≥ 0) then (((4 * u17) + 0) + u18) else 0)
  let u20 : ℤ := (u19 / 4)
  let u21 : ℤ := (if (g1 > (3 * x)) then (4 * u20) else 0)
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
  have r12 : (yy ≤ 1) := h12
  have r13 : (zz ≥ 0) := h13
  have r14 : (zz ≤ 1) := h14
  have r15 : ((a + h) = ((2 * o) + yy)) := h15
  have r16 : (o = ((2 * e2) + zz)) := h16
  have r17 : (th = (o + (2 * g))) := h17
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
  have r32 : (u9 ≤ sr) := h32
  have r33 : (loss = (-(o + (2 * fw)))) := h33
  have r34 : (x = (e2 + wp)) := h34
  have r35 : (V = (kr - (2 * x))) := h35
  have r36 : (sc = ((k + R) - g1)) := h36
  have d12a : (u12 ≤ (((h + 0) + 0) - (2 * m))) := by
    clear * - u12
    unfold u12
    first | (split <;> omega) | omega
  have d15a : ((g1 - (16 * u15)) ≥ 0) := by
    clear * - u15
    unfold u15
    first | (split <;> omega) | omega
  have r41 : ((g1 - (16 * u15)) = 0) := by
    clear * - h41 u15
    first | exact h41 | (change ((g1 - (16 * u15)) = 0) at h41; omega) | (dsimp only [u15]; omega)
  have r44 : (((((2 * u17) - (2 * x)) + loss) - k) ≤ 0) := h44
  have r45 : (((4 * u17) - block) ≤ ((((((7 * x) - g1) - (2 * (loss - k))) + 0) - 0) - 0)) := h45
  have r46 : (block ≥ 0) := h46
  have d19a : (u19 ≥ (((4 * u17) + 0) + u18)) := by
    clear * - u19
    unfold u19
    first | (split <;> omega) | omega
  have d20b : (4 > (u19 - (4 * u20))) := by
    clear * - u20
    unfold u20
    first | (split <;> omega) | omega
  have r47 : (block = u21) := h47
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
  have d12c : ((u12 = (((h + 0) + 0) - (2 * m)))) ∨ ((u12 = (((a + 0) + zz) + (4 * (R - g1))))) := by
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
  have r43 : ((0 ≥ g1)) ∨ ((zz = 0)) := by
    clear * - h43
    first | exact h43 | (change ((g1 > 0) → (zz = 0)) at h43; omega) | (dsimp only []; omega)
  have d17c : (((-V) ≤ 0) ∧ (0 = u17)) ∨ ((¬ ((-V) ≤ 0)) ∧ (u17 = (-V))) := by
    clear * - u17
    unfold u17
    first | (split <;> omega) | omega
  have d18c : ((u18 = ((((zd + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V))) ∨ ((u18 = ((((((g1 - x) + sc) + zz) + yd) + e2) + V))) := by
    clear * - u18
    unfold u18
    first | (split <;> omega) | omega
  have d21c : ((g1 > (3 * x)) ∧ (u21 = (4 * u20))) ∨ ((¬ (g1 > (3 * x))) ∧ (0 = u21)) := by
    clear * - u21
    unfold u21
    first | (split <;> omega) | omega
  exact algebraicCut a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc block u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r12 r13 r14 r15 r16 r17 d0b r18 r19 d3a d3b r21 r22 r23 d5a r24 r26 r27 r28 r29 d7b r30 d8a d8b r31 d9a r32 r33 r34 r35 r36 d12a d15a r41 r44 r45 r46 d19a d20b r47 d1c r20 d2c d4c d5c d7c d8c d9c r37 d12c d13c r39 r43 d17c d18c d21c
#print axioms siteCutExt
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
