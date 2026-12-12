import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
private theorem algebraicCut (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc bb u0 u1 u2 u3 u4 : ℤ)
    (r0 : (o = ((2 * e2) + zz)))
    (r1 : ((a + h) = ((2 * o) + yy)))
    (r2 : (fw = ((wp + R) - g1)))
    (r3 : (P ≥ 0))
    (r4 : (yd ≥ 0))
    (r5 : (V = (kr - (2 * x))))
    (d0a : (u0 ≤ kr))
    (d0b : (u0 ≤ po))
    (r6 : (u0 ≤ sr))
    (r7 : (((a + zz) + (4 * sc)) ≥ (-11:ℤ)))
    (r8 : (po = (a + (2 * R))))
    (r9 : (zz ≤ 1))
    (r10 : (k = (2 * kr)))
    (r11 : (h ≥ (-1:ℤ)))
    (r12 : (a ≥ 0))
    (r13 : (m ≤ (2 * th)))
    (d1b : (2 > ((m + 1) - (2 * u1))))
    (r14 : (k ≥ ((2 * u1) - 2)))
    (r15 : (th = (o + (2 * g))))
    (r16 : (fw = ((sr - o) - g)))
    (r17 : (zd ≥ 0))
    (r18 : (x = (e2 + wp)))
    (r19 : (m ≥ 0))
    (r20 : (yy ≤ 1))
    (r21 : ((u2 - 1) ≤ (a + (2 * R))))
    (r22 : (u4 ≤ (bb + 3)))
    (r23 : (P = (e2 + (2 * wp))))
    (r24 : (sc = ((k + R) - g1)))
    (d0c : ((u0 = kr)) ∨ ((u0 = po)))
    (d2c : ((u2 = u1)) ∨ ((u2 = (th - m))))
    (d4c : ((u4 = (((((((4 * u3) + 4) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V))) ∨ ((u4 = (((((((((4 * u3) + 4) + g1) - x) + sc) + zz) + yd) + e2) + V)))) : (((15 * g1) + (44 * u3)) ≤ (((((52 * x) + (4 * R)) + (11 * bb)) + 48) - 0)) := by
  by_contra neg
  have d1bz : (((-1:ℤ) * m) + (2 * u1)) ≥ 0 := by clear * - d1b; omega
  have negz : ((-49:ℤ) + (15 * g1) + (44 * u3) + ((-52:ℤ) * x) + ((-4:ℤ) * R) + ((-11:ℤ) * bb)) ≥ 0 := by clear * - neg; omega
  rcases d4c with d4ch0b0 | d4ch1b0
  ·
    rcases d2c with d2ch0b0 | d2ch1b0
    ·
      linarith only [d2ch0b0,d4ch0b0,negz,r24,r23,r22,r21,r20,r19,r18,r17,r14,d1bz,r12,r11,r10,r9,r7,r5,r3,r1,r0]
    ·
      rcases d0c with d0ch0b0 | d0ch1b0
      ·
        linarith only [d0ch0b0,r9,r23,r10,r11,r24,r0,r12,r13,d1bz,r1,r3,r14,r5,r17,r18,d0b,r20,r7,d2ch1b0,r21,r22,r8,negz,d4ch0b0]
      ·
        linarith only [r14,negz,r15,r13,r6,r21,d4ch0b0,d0ch1b0,r10,r18,r9,r7,r24,d0a,r17,r16,d2ch1b0,r22,r5,r8,r2,r12,r0,d1bz]
  ·
    linarith only [negz,r0,r5,r9,r14,r20,r11,r18,r12,r23,r4,r1,r10,d4ch1b0,r22,r24,r3,d1bz,r19,r7]
theorem improvedEasyZero6419 (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc bb : ℤ)
    (hs16 : (o = ((2 * e2) + zz)))
    (hs15 : ((a + h) = ((2 * o) + yy)))
    (hs27 : (fw = ((wp + R) - g1)))
    (hs7 : (P ≥ 0))
    (hs5 : (yd ≥ 0))
    (hs35 : (V = (kr - (2 * x))))
    (hs32 : ((min kr po) ≤ sr))
    (hs46 : (((a + zz) + (4 * sc)) ≥ (-11:ℤ)))
    (hs29 : (po = (a + (2 * R))))
    (hs14 : (zz ≤ 1))
    (hs28 : (k = (2 * kr)))
    (hs1 : (h ≥ (-1:ℤ)))
    (hs0 : (a ≥ 0))
    (hs10 : (m ≤ (2 * th)))
    (hs18 : (k ≥ ((2 * ((m + 1) / 2)) - 2)))
    (hs17 : (th = (o + (2 * g))))
    (hs26 : (fw = ((sr - o) - g)))
    (hs6 : (zd ≥ 0))
    (hs34 : (x = (e2 + wp)))
    (hs9 : (m ≥ 0))
    (hs12 : (yy ≤ 1))
    (hs40 : (((min ((m + 1) / 2) (th - m)) - 1) ≤ (a + (2 * R))))
    (hblockq : ((min (((((((4 * (max 0 (-V))) + 4) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) (((((((((4 * (max 0 (-V))) + 4) + g1) - x) + sc) + zz) + yd) + e2) + V)) ≤ (bb + 3)))
    (hs22 : (P = (e2 + (2 * wp))))
    (hs36 : (sc = ((k + R) - g1))) : (((15 * g1) + (44 * (max 0 (-V)))) ≤ (((((52 * x) + (4 * R)) + (11 * bb)) + 48) - 0)) := by
  let u0 : ℤ := (min kr po)
  let u1 : ℤ := ((m + 1) / 2)
  let u2 : ℤ := (min u1 (th - m))
  let u3 : ℤ := (max 0 (-V))
  let u4 : ℤ := (min (((((((4 * u3) + 4) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) (((((((((4 * u3) + 4) + g1) - x) + sc) + zz) + yd) + e2) + V))
  have r0 : (o = ((2 * e2) + zz)) := hs16
  have r1 : ((a + h) = ((2 * o) + yy)) := hs15
  have r2 : (fw = ((wp + R) - g1)) := hs27
  have r3 : (P ≥ 0) := hs7
  have r4 : (yd ≥ 0) := hs5
  have r5 : (V = (kr - (2 * x))) := hs35
  have d0a : (u0 ≤ kr) := by
    clear * - u0
    unfold u0
    first | omega | (split <;> omega)
  have d0b : (u0 ≤ po) := by
    clear * - u0
    unfold u0
    first | omega | (split <;> omega)
  have r6 : (u0 ≤ sr) := hs32
  have r7 : (((a + zz) + (4 * sc)) ≥ (-11:ℤ)) := hs46
  have r8 : (po = (a + (2 * R))) := hs29
  have r9 : (zz ≤ 1) := hs14
  have r10 : (k = (2 * kr)) := hs28
  have r11 : (h ≥ (-1:ℤ)) := hs1
  have r12 : (a ≥ 0) := hs0
  have r13 : (m ≤ (2 * th)) := hs10
  have d1b : (2 > ((m + 1) - (2 * u1))) := by
    clear * - u1
    unfold u1
    first | omega | (split <;> omega)
  have r14 : (k ≥ ((2 * u1) - 2)) := hs18
  have r15 : (th = (o + (2 * g))) := hs17
  have r16 : (fw = ((sr - o) - g)) := hs26
  have r17 : (zd ≥ 0) := hs6
  have r18 : (x = (e2 + wp)) := hs34
  have r19 : (m ≥ 0) := hs9
  have r20 : (yy ≤ 1) := hs12
  have r21 : ((u2 - 1) ≤ (a + (2 * R))) := hs40
  have r22 : (u4 ≤ (bb + 3)) := hblockq
  have r23 : (P = (e2 + (2 * wp))) := hs22
  have r24 : (sc = ((k + R) - g1)) := hs36
  have d0c : ((u0 = kr)) ∨ ((u0 = po)) := by
    clear * - u0
    unfold u0
    first | omega | (split <;> omega)
  have d2c : ((u2 = u1)) ∨ ((u2 = (th - m))) := by
    clear * - u2
    unfold u2
    first | omega | (split <;> omega)
  have d4c : ((u4 = (((((((4 * u3) + 4) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V))) ∨ ((u4 = (((((((((4 * u3) + 4) + g1) - x) + sc) + zz) + yd) + e2) + V))) := by
    clear * - u4
    unfold u4
    first | omega | (split <;> omega)
  exact algebraicCut a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc bb u0 u1 u2 u3 u4 r0 r1 r2 r3 r4 r5 d0a d0b r6 r7 r8 r9 r10 r11 r12 r13 d1b r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 d0c d2c d4c
#print axioms improvedEasyZero6419
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
