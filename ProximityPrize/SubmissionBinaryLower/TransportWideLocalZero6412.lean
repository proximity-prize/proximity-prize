import ProximityPrize.SubmissionBinaryLower.TransportLocalG6412
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
theorem transportHZero6412 (a h o g g1 yy zz m k P loss R th e2 wp zd yd kr po sr fw x V sc even : ℤ)
    (r1 : (h ≥ (-1 : ℤ)))
    (r7 : (P ≥ 0))
    (r8 : (wp ≥ 0))
    (r9 : (m ≥ 0))
    (r10 : (m ≤ (2 * th)))
    (r12 : (yy ≤ 1))
    (r15 : ((a + h) = ((2 * o) + yy)))
    (r16 : (o = ((2 * e2) + zz)))
    (r18 : (k ≥ ((2 * ((m + 1) / 2)) - 2)))
    (r22 : (P = (e2 + (2 * wp))))
    (r34 : (x = (e2 + wp)))
    (r40 : (((min ((m + 1) / 2) (th - m)) - 1) ≤ (a + (2 * R))))
    (r44 : (zz = (if (g1 > 0) then 1 else 0)))
    (r47 : (even ≥ 0))
    (r55 : ((11 * (g1 - R)) ≤ (((((((3 * k) + (30 * x)) + (6 * zz)) + (3 * even)) - 0) + 0) + 30))) :
    ((((((30 * x) + (8 * zz)) + (3 * k)) + (3 * even)) + 28) ≥ (11 * (g1 - R))) := by
  simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, min_le_iff] at *
  subst o
  subst x
  subst P
  split at r44 <;> simp_all only [min_le_iff]
  all_goals first | omega | grind
#print axioms transportHZero6412
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
