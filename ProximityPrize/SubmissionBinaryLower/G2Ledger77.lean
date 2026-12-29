import Mathlib.Algebra.Polynomial.FieldDivision
import ProximityPrize.SubmissionBinaryLower.G2Ledger77PartBills
import ProximityPrize.SubmissionBinaryLower.G2Ledger77PartLevels
import ProximityPrize.SubmissionBinaryLower.G2Ledger77PartPay
import ProximityPrize.SubmissionBinaryLower.G2Ledger77PartGates
import ProximityPrize.SubmissionBinaryLower.G2Ledger77PartPlan
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ledger77
/-!
The names below preserve the LongProof row numbers. Their first alternatives
specialize the packed expressions at zero boost. A second alternative is an
actual strict deficit, not a proof of the first alternative.
-/
section
variable {t n m v db dt du ix back j l g cut q h ds yy F E : ℚ}
 (c:Cost t n m v db dt du ix back j l g 0 cut q h ds yy F E 0)
include c
theorem uCeN12 :
 -868316926400+62720*back-18728000*db-23324480*dt-2840320*du+27600000*g-19982400*ix-12098135*j-18630000*l+2777600*t+8958525*n+3014340*m-3428404*v<=0\/
 Below n m v db dt ix j l ds yy F E 12 846000 40500 0 51500 70:=by
 simpa only [mul_zero,add_zero] using gG2center12 c
theorem uCeS34 :
 -138880572800+9680*back-3032000*db-3757120*dt-454080*du+4480000*g-3225600*ix-1982540*j-3024000*l+444400*t+1452900*n+498360*m-546981*v<=0\/
 Below n m v db dt ix j l ds yy F E 10 705000 40500 0 51500 70:=by
 simpa only [mul_zero,add_zero] using gG2center10 c
theorem uCeS36 :
 -13883033897600+950480*back-304952000*db-376944320*dt-45378880*du+451200000*g-323961600*ix-200573840*j-304560000*l+44428400*t+146253600*n+50605560*m-54608761*v<=0\/
 Below n m v db dt ix j l ds yy F E 9 634500 40500 0 51500 70:=by
 simpa only [mul_zero,add_zero] using gG2center9 c
end
open Polynomial
/-- The factor retained by the common-denominator normalization has exactly
    the degree of the original gcd. Only the two factor equalities and the
    coprimality certificate of the reduced pair are used. -/
theorem gapDegree {K:Type*} [Field K] [DecidableEq K[X]] {N R A S d:K[X]}
 (rn:R ≠ 0) (na:N=d*A) (rs:R=d*S) (cop:IsCoprime A S) :
 (EuclideanDomain.gcd R N).natDegree+S.natDegree=R.natDegree:=by
 let G:=EuclideanDomain.gcd R N
 have gr:G ∣ R:=EuclideanDomain.gcd_dvd_left _ _
 have gn:G ∣ N:=EuclideanDomain.gcd_dvd_right _ _
 have dg:d ∣ G:=EuclideanDomain.dvd_gcd ⟨_,rs⟩ ⟨_,na⟩
 have gd:G ∣ d:=by
  obtain ⟨a,b,e⟩:=cop
  have eq:d=a*N+b*R:=by
   rw [na,rs]
   calc
    d=d*(a*A+b*S):=by rw [e,mul_one]
    _=_:=by ring
  rw [eq]
  exact dvd_add (dvd_mul_of_dvd_right gn _) (dvd_mul_of_dvd_right gr _)
 have dn:=ne_zero_of_dvd_ne_zero rn (show d ∣ R from ⟨_,rs⟩)
 have eq:=le_antisymm (natDegree_le_of_dvd gd dn)
  (natDegree_le_of_dvd dg (ne_zero_of_dvd_ne_zero rn gr))
 change G.natDegree+S.natDegree=_
 rw [eq,rs,natDegree_mul dn (right_ne_zero_of_mul (rs ▸ rn:d*S ≠ 0))]
end ProximityPrize.SubmissionBinaryLower.Ledger77
end
