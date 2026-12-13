import ProximityPrize.SubmissionBinaryLower.NativeCompanionCuts6430
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800

variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b P V : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

private theorem cross_budget (p : Rows)
    (payer : g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2≤P) :
    ((m+1)/2-j)/2 ≤ P+d+R+i := by
  have mh := p.middle
  have mt := p.plane_upper
  have maxh : max 0 (θ-(m+1)/2-h-i) ≤ θ-(m+1)/2 :=
    max_le (by omega) (by omega)
  have hq := p.wronskian
  have hd := p.second_factor
  omega

/-- When the derivative of R*T is nonzero its order recovers the
    contribution from the second denominator. -/
theorem product (p : Rows) (te : T+k+3*i ≥ 0)
    (ke : k%2=0) (pe : (P+d)%2=0)
    (payer : g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2≤P)
    (paid : R+T-(R+T)%2 ≤ V) :
    0 ≤ 2*k-8*d+5*o+8*i+2*P+2*V := by
  have h := cross_budget p payer
  have mm := p.plane
  have hj := p.second_source
  have hd := p.second_factor
  omega

/-- The two square conditions force the missing unit when the leading
    multiplicity is odd. -/
theorem flat (p : Rows) (te : T+k+3*i ≥ 0)
    (pn : 0≤P+d) (pe : (P+d)%2=0)
    (payer : g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2≤P)
    (lower : l+o+2*min R T≤0)
    (rt : (R+T)%2=0) (qt : (θ+T-a)%2=0) (par : l%2=j) :
    0 ≤ k-l+d-a%2+5*i+P := by
  have h := cross_budget p payer
  have hm := p.plane
  have mt := p.plane_upper
  have hk := p.determinant
  have hl := p.companion
  have hd := p.second_factor
  have hj := p.second_source
  have ho := p.wronskian
  have an := p.leading
  have hi : 0≤i ∧ i≤1 := by have := p.site; omega
  have lo : -i ≤ o := by
    have := p.middle
    have := p.source
    have := p.factor
    omega
  by_cases light : l≤2*i
  · by_contra fail
    have low : i=0 ∧ k=0 ∧ l=0 ∧ a%2=1 ∧ j=0 ∧ P+d=0 := by
      clear * - fail light hm hk an pn hd hi hj par
      omega
    have pos : 1≤T ∧ 1≤R := by omega
    omega
  · have strong : l≤2*m-θ+2*i := by omega
    have pol : θ-m<(m+1)/2 → θ-m-i-a=2*R := p.polar
    by_cases easy : m<θ
    · omega
    specialize pol (by omega)
    clear * - strong pol hm mt hk hd hj hi h pe pn an par
    by_cases aa : a%2=1 <;> by_cases ii : i=0 <;> omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
