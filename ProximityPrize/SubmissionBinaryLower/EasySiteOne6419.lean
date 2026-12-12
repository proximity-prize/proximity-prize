import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
private theorem algebraicCut (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc bb u0 u1 u2 u3 : ℤ)
    (r0 : (zd ≥ 0))
    (d0b : (2 > ((m + 1) - (2 * u0))))
    (r1 : (k ≥ ((2 * u0) - 2)))
    (r2 : (sc = ((k + R) - g1)))
    (r3 : (m ≤ (2 * th)))
    (r4 : (((a + zz) + (4 * sc)) ≥ (-10:ℤ)))
    (r5 : (P = (e2 + (2 * wp))))
    (r6 : (o ≥ (-1:ℤ)))
    (r7 : (m ≥ 0))
    (r8 : (loss = (-(o + (2 * fw)))))
    (r9 : (yd ≥ 0))
    (r10 : (V = (kr - (2 * x))))
    (r11 : (zz ≤ 1))
    (r12 : ((((((4 * u1) + 4) + V) + sc) + zz) ≤ (bb + 3)))
    (r13 : (k = (2 * kr)))
    (r14 : (P ≥ 0))
    (r15 : (o = ((2 * e2) + zz)))
    (r16 : (x = (e2 + wp)))
    (r17 : (fw = ((wp + R) - g1)))
    (r18 : (u2 ≤ (bb + 3)))
    (r19 : (loss ≤ (u3 + 2)))
    (r20 : (a ≥ 0))
    (d2c : ((u2 = (((((((4 * u1) + 4) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V))) ∨ ((u2 = (((((((((4 * u1) + 4) + g1) - x) + sc) + zz) + yd) + e2) + V))))
    (d3c : ((((2 * m) - th) ≤ 0) ∧ (0 = u3)) ∨ ((¬ (((2 * m) - th) ≤ 0)) ∧ (u3 = ((2 * m) - th)))) : (((15 * g1) + (44 * u1)) ≤ (((((52 * x) + (4 * R)) + (11 * bb)) + 48) - 0)) := by
  by_contra neg
  have d0bz : (((-1:ℤ) * m) + (2 * u0)) ≥ 0 := by clear * - d0b; omega
  have negz : ((-49:ℤ) + (15 * g1) + (44 * u1) + ((-52:ℤ) * x) + ((-4:ℤ) * R) + ((-11:ℤ) * bb)) ≥ 0 := by clear * - neg; omega
  rcases d2c with d2ch0b0 | d2ch1b0
  ·
    rcases d3c with ⟨d3ch0b0,d3ch0b1⟩ | ⟨d3ch1b0,d3ch1b1⟩
    ·
      linarith only [d3ch0b1,d2ch0b0,negz,r20,r19,r18,r17,r16,r15,r12,r11,r8,r7,r4,r2,r1,d0bz,r0]
    ·
      linarith only [r8,r11,r15,r0,r12,d0bz,r18,r1,r16,r2,r3,r17,r4,r20,r7,r19,d3ch1b1,negz,d2ch0b0]
  ·
    rcases d3c with ⟨d3ch0b0,d3ch0b1⟩ | ⟨d3ch1b0,d3ch1b1⟩
    ·
      linarith only [negz,r14,r2,d3ch0b1,r5,r17,r9,r7,r10,r16,r1,r19,r8,r15,r6,r18,d2ch1b0,r13,r11,d0bz]
    ·
      linarith only [r16,r13,d3ch1b1,r1,r18,r8,negz,r10,r3,d0bz,r7,r6,r17,r5,r11,r19,r14,r15,r2,r9,d2ch1b0]
theorem improvedEasyOne6419 (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc bb : ℤ)
    (hs6 : (zd ≥ 0))
    (hs18 : (k ≥ ((2 * ((m + 1) / 2)) - 2)))
    (hs36 : (sc = ((k + R) - g1)))
    (hs10 : (m ≤ (2 * th)))
    (hs46 : (((a + zz) + (4 * sc)) ≥ (-10:ℤ)))
    (hs22 : (P = (e2 + (2 * wp))))
    (hs2 : (o ≥ (-1:ℤ)))
    (hs9 : (m ≥ 0))
    (hs33 : (loss = (-(o + (2 * fw)))))
    (hs5 : (yd ≥ 0))
    (hs35 : (V = (kr - (2 * x))))
    (hs14 : (zz ≤ 1))
    (hblockzero : ((((((4 * (max 0 (-V))) + 4) + V) + sc) + zz) ≤ (bb + 3)))
    (hs28 : (k = (2 * kr)))
    (hs7 : (P ≥ 0))
    (hs16 : (o = ((2 * e2) + zz)))
    (hs34 : (x = (e2 + wp)))
    (hs27 : (fw = ((wp + R) - g1)))
    (hblockq : ((min (((((((4 * (max 0 (-V))) + 4) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) (((((((((4 * (max 0 (-V))) + 4) + g1) - x) + sc) + zz) + yd) + e2) + V)) ≤ (bb + 3)))
    (hs19 : (loss ≤ ((max 0 ((2 * m) - th)) + 2)))
    (hs0 : (a ≥ 0)) : (((15 * g1) + (44 * (max 0 (-V)))) ≤ (((((52 * x) + (4 * R)) + (11 * bb)) + 48) - 0)) := by
  let u0 : ℤ := ((m + 1) / 2)
  let u1 : ℤ := (max 0 (-V))
  let u2 : ℤ := (min (((((((4 * u1) + 4) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) (((((((((4 * u1) + 4) + g1) - x) + sc) + zz) + yd) + e2) + V))
  let u3 : ℤ := (max 0 ((2 * m) - th))
  have r0 : (zd ≥ 0) := hs6
  have d0b : (2 > ((m + 1) - (2 * u0))) := by
    clear * - u0
    unfold u0
    first | omega | (split <;> omega)
  have r1 : (k ≥ ((2 * u0) - 2)) := hs18
  have r2 : (sc = ((k + R) - g1)) := hs36
  have r3 : (m ≤ (2 * th)) := hs10
  have r4 : (((a + zz) + (4 * sc)) ≥ (-10:ℤ)) := hs46
  have r5 : (P = (e2 + (2 * wp))) := hs22
  have r6 : (o ≥ (-1:ℤ)) := hs2
  have r7 : (m ≥ 0) := hs9
  have r8 : (loss = (-(o + (2 * fw)))) := hs33
  have r9 : (yd ≥ 0) := hs5
  have r10 : (V = (kr - (2 * x))) := hs35
  have r11 : (zz ≤ 1) := hs14
  have r12 : ((((((4 * u1) + 4) + V) + sc) + zz) ≤ (bb + 3)) := hblockzero
  have r13 : (k = (2 * kr)) := hs28
  have r14 : (P ≥ 0) := hs7
  have r15 : (o = ((2 * e2) + zz)) := hs16
  have r16 : (x = (e2 + wp)) := hs34
  have r17 : (fw = ((wp + R) - g1)) := hs27
  have r18 : (u2 ≤ (bb + 3)) := hblockq
  have r19 : (loss ≤ (u3 + 2)) := hs19
  have r20 : (a ≥ 0) := hs0
  have d2c : ((u2 = (((((((4 * u1) + 4) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V))) ∨ ((u2 = (((((((((4 * u1) + 4) + g1) - x) + sc) + zz) + yd) + e2) + V))) := by
    clear * - u2
    unfold u2
    first | omega | (split <;> omega)
  have d3c : ((((2 * m) - th) ≤ 0) ∧ (0 = u3)) ∨ ((¬ (((2 * m) - th) ≤ 0)) ∧ (u3 = ((2 * m) - th))) := by
    clear * - u3
    unfold u3
    first | omega | (split <;> omega)
  exact algebraicCut a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc bb u0 u1 u2 u3 r0 d0b r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 d2c d3c
#print axioms improvedEasyOne6419
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
