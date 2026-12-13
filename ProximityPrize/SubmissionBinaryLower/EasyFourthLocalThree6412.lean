import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
theorem adaptiveEasyThree6412 (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc bb : ℤ)
    (hs43 : (yy = (if (g > 0) then 1 else 0)))
    (hs47 : (h ≥ 2))
    (hs28 : (k = (2 * kr)))
    (hs15 : ((a + h) = ((2 * o) + yy)))
    (hs22 : (P = (e2 + (2 * wp))))
    (hs8 : (wp ≥ 0))
    (hs20 : ((((m + 1) / 2) > (th - m)) → ((((th - m) - 0) - a) = (2 * R))))
    (hs21 : ((((g - 0) - R) - (((max 0 (((th - ((m + 1) / 2)) - h) - 0)) + 1) / 2)) ≤ P))
    (hblockq : ((min (((((((4 * (max 0 (-V))) + 0) + zd) + a) + (2 * (g1 - (3 * x)))) + (2 * sc)) - V) (((((((((4 * (max 0 (-V))) + 0) + g1) - x) + sc) + zz) + yd) + e2) + V)) ≤ (bb + 3)))
    (hs17 : (th = (o + (2 * g))))
    (hs46 : (a = 1))
    (hs35 : (V = (kr - (2 * x))))
    (hs16 : (o = ((2 * e2) + zz)))
    (hs34 : (x = (e2 + wp)))
    (hs5 : (yd ≥ 0))
    (hs36 : (sc = ((k + R) - g1)))
    (hs41 : ((g1 % 16) = 0))
    (hs38 : ((-(max (a + 0) (max (((4 * m) + 0) - 1) ((((2 * m) + a) + 0) - h)))) ≤ (zz + (4 * (R - g1)))))
    (hs44 : (zz = (if (g1 > 0) then 1 else 0)))
    (hs48 : (((a + zz) + (4 * sc)) ≥ 18))
    (hs23 : ((min (g + zd) (g1 + yd)) ≤ wp))
    (hs6 : (zd ≥ 0))
    (hblockzero : ((((((4 * (max 0 (-V))) + 0) + V) + sc) + zz) ≤ (bb + 3)))
    (hcredit : 2 * ((m + 1) / 2) + 4 ≤ k) :
    (((22 * g1) + (40 * (max 0 (-V)))) ≤ (((((((((64 * x) + (6 * zz)) + (5 * zd)) + (4 * k)) + (12 * R)) + (10 * bb)) - 81) + 0) + 0)) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, min_le_iff] at *
  try subst a
  try subst o
  try subst x
  try subst V
  try subst sc
  try subst k
  try subst th
  try subst P
  first | omega | grind
#print axioms adaptiveEasyThree6412
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
