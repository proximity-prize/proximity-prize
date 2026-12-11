import ProximityPrize.SubmissionBinaryLower.BandTransportLossLocal6411
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
theorem transportGThree6412 (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc even : ℤ)
    (r3 : (g ≥ 0))
    (r5 : (yd ≥ 0))
    (r8 : (wp ≥ 0))
    (r12 : (yy ≤ 1))
    (r15 : ((a + h) = ((2 * o) + yy)))
    (r16 : (o = ((2 * e2) + zz)))
    (r23 : ((min (g + zd) (g1 + yd)) ≤ wp))
    (r24 : ((min wp (g1 + yd)) ≤ (g + zd)))
    (r26 : (fw = ((sr - o) - g)))
    (r27 : (fw = ((wp + R) - g1)))
    (r28 : (k = (2 * kr)))
    (r29 : (po = (a + (2 * R))))
    (r30 : ((min kr sr) ≤ po))
    (r32 : ((min kr po) ≤ sr))
    (r33 : (loss = (-(o + (2 * fw)))))
    (r34 : (x = (e2 + wp)))
    (r35 : (V = (kr - (2 * x))))
    (r36 : (sc = ((k + R) - g1)))
    (r37 : ((g1 = 0) ∨ (zd = 0)))
    (r44 : (zz = (if (g1 > 0) then 1 else 0)))
    (r46 : (a = 1))
    (r47 : (h ≥ 2))
    (r49 : (even ≥ 0))
    (r51 : ((even % 32) = 0))
    (r52 : (((g1 - even) % 16) = 0))
    (r55 : ((((V + sc) + zz) % 4) = 0))
    (r56 : ((28 * (loss - k)) ≤ ((((((48 * x) + (7 * even)) + (4 * zz)) - 126) + 0) + 0)))
    (r57 : ((11 * (g1 - R)) ≤ (((((((3 * k) + (30 * x)) + (6 * zz)) + (3 * even)) - 13) + 0) + 0)))
    (r61 : ((((((15 * x) + (3 * zz)) + (2 * k)) + (2 * even)) + (-13 : ℤ)) ≥ (6 * (g1 - R)))) :
    ((((((45 * x) + (12 * zz)) + (5 * k)) + (5 * even)) + (-33 : ℤ)) ≥ (17 * (g1 - R))) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, min_le_iff] at *
  subst a
  subst o
  subst fw
  subst loss
  subst x
  subst V
  subst sc
  subst k
  subst po
  split at r44 <;> simp_all only [min_le_iff]
  all_goals first | omega | grind
#print axioms transportGThree6412
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
