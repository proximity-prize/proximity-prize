import ProximityPrize.SubmissionBinaryLower.BandTransportLossLocal6411
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
theorem transportGZero6412 (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc even : ℤ)
    (r0 : (a ≥ 0))
    (r1 : (h ≥ (-1 : ℤ)))
    (r3 : (g ≥ 0))
    (r7 : (P ≥ 0))
    (r8 : (wp ≥ 0))
    (r12 : (yy ≤ 1))
    (r15 : ((a + h) = ((2 * o) + yy)))
    (r16 : (o = ((2 * e2) + zz)))
    (r22 : (P = (e2 + (2 * wp))))
    (r26 : (fw = ((sr - o) - g)))
    (r27 : (fw = ((wp + R) - g1)))
    (r28 : (k = (2 * kr)))
    (r29 : (po = (a + (2 * R))))
    (r30 : ((min kr sr) ≤ po))
    (r33 : (loss = (-(o + (2 * fw)))))
    (r34 : (x = (e2 + wp)))
    (r35 : (V = (kr - (2 * x))))
    (r36 : (sc = ((k + R) - g1)))
    (r44 : (zz = (if (g1 > 0) then 1 else 0)))
    (r47 : (even ≥ 0))
    (r53 : ((((V + sc) + zz) % 4) = 0))
    (r54 : ((28 * (loss - k)) ≤ ((((((48 * x) + (7 * even)) + (4 * zz)) - 0) + 0) + 152)))
    (r55 : ((11 * (g1 - R)) ≤ (((((((3 * k) + (30 * x)) + (6 * zz)) + (3 * even)) - 0) + 0) + 30))) :
    ((((((45 * x) + (12 * zz)) + (5 * k)) + (5 * even)) + 42) ≥ (17 * (g1 - R))) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, min_le_iff] at *
  subst o
  subst fw
  subst loss
  subst x
  subst V
  subst sc
  subst k
  subst po
  subst P
  split at r44 <;> simp_all only [min_le_iff]
  all_goals first | omega | grind
#print axioms transportGZero6412
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
