import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r66eight (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v):
 0≤7*k-2*l-5*s+2*a+3*d-2*o-2*(a%2)+24*i-8*b+1*R+2*H:=by
 have old62:=row_l r pr
 simp only[grade] at old62
 obtain ⟨_,_,lim,_,_,_⟩:=r.ze rfl
 obtain ⟨_,_,old₁,_⟩:=pr.2 rfl
 have pa:=(old₁ true).1
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa
 have h1:=r.bs
 have h2:=r.data.determinant
 have h3:=r.data.polar_lower
 have h4:=r.data.wronskian
 have h5:=r.data.plane
 have h6:=r.data.plane_upper
 have h7:=r.h0
 have nonneg:0≤2*a+2*i+4*R+m:=by clear * - h3 h4 h5 h6;omega
 have upper:0≤k+2*i-m:=by clear * - h2;omega
 have odd:0≤1-a%2:=by omega
 by_contra! bad
 linarith only[odd,nonneg,pa,bad,h1.2,old62,lim,h7,upper]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
