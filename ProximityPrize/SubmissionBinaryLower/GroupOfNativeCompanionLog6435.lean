import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430

-- Source unit NativeCompanionProduct6435.lean
section UnitOfNativeCompanionProduct6435
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800

variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b P V : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

private theorem cross_budget (p : Rows)
    (payer : g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2≤ P) :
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
    (payer : g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2≤ P)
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
    (pn : 0≤ P+d) (pe : (P+d)%2=0)
    (payer : g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2≤ P)
    (lower : l+o+2*min R T≤0)
    (rt : (R+T)%2=0) (qt : (θ+T-a)%2=0) :
    0 ≤ k-l-d+o-a%2+5*i+P := by
  have h := cross_budget p payer
  have hm := p.plane
  have mt := p.plane_upper
  have hk := p.determinant
  have hl := p.companion
  have hd := p.second_factor
  have hj := p.second_source
  have ho := p.wronskian
  have an := p.leading
  have hi : 0≤ i ∧ i≤1 := by have := p.site; omega
  have lo : -i ≤ o := by
    have := p.middle
    have := p.source
    have := p.factor
    omega
  by_cases light : l≤2*i
  · by_contra fail
    have low : i=0 ∧ k=0 ∧ l=0 ∧ a%2=1 ∧ j=0 ∧ P+d=0 := by
      clear * - fail light hm hk an pn hd hi hj
      omega
    have pos : 1≤ T ∧ 1≤ R := by omega
    omega
  · have strong : l≤2*m-θ+2*i := by omega
    have pol : θ-m<(m+1)/2 → θ-m-i-a=2*R := p.polar
    by_cases easy : m<θ
    · omega
    specialize pol (by omega)
    clear * - strong pol hm mt hk hd hj hi h pe pn an
    omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
end UnitOfNativeCompanionProduct6435

-- Source unit NativeCompanionLog6435.lean
section UnitOfNativeCompanionLog6435
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800

variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b P V : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

private theorem short (a i m θ k l Z j T R b o V : ℤ)
    (ha : 0≤ a) (hi : 0≤ i ∧ i≤1) (hm : 0≤ m) (mt : m≤2*θ)
    (hj : l%2=j) (ht : θ%2=j) (lo : -i≤ o) (hk : 2*((m+1)/2)-2*i≤ k)
    (tt : T+k+3*i≥0) (low : l+o+2*min R T≤0) (flat : (R+T)%2=0)
    (hb : b ≤ i) (boost : b=1 → a=0 → m+1≤ k+2*i) (ord : -((θ+T-a)%2) ≤ V)
    (pol : min ((m+1)/2) (θ-m)-i ≤ a+2*R)
    (cap : 4*Z≤4*m+3*i ∨ 4*Z≤2*m+a+3*i ∨ 4*Z≤-j-4*T)
    (light : l≤2*i) :
    0 ≤ 4*k-2*l-2*Z+a-j+15*i-2*b+V := by
  have ml : m≤ k+2*i := by omega
  have credit : l+j≤2*i := by omega
  by_contra bad
  have force : m=0 ∧ k= -2*i ∧ a=i ∧ j=0 ∧ l=2*i ∧ V= -1 := by
    clear * - hm hi ha hk hb boost ord light hj credit ml tt cap bad
    omega
  have pr : R≥1-i ∧ T≥1-i := by omega
  omega

private theorem medium (a i m θ k l Z j T R b V : ℤ)
    (ha : 0≤ a) (hi : 0≤ i ∧ i≤1) (ht : θ%2=j) (hk : 2*((m+1)/2)-2*i≤ k)
    (tt : T+k+3*i≥0) (flat : (R+T)%2=0) (hb : b ≤ i) (ord : -((θ+T-a)%2) ≤ V)
    (pol : θ-m<(m+1)/2 → θ-m-i-a=2*R)
    (cap : 4*Z≤4*m+3*i ∨ 4*Z≤2*m+a+3*i ∨ 4*Z≤-j-4*T)
    (light : 2*i< l) (strong : l≤2*m-θ+2*i) (me : m≤θ) :
    0 ≤ 4*k-2*l-2*Z+a-j+15*i-2*b+V := by
  by_contra bad
  have eq : k=m-2*i ∧ m=θ := by
    clear * - strong cap me ha hi hk hb ht ord bad tt light
    rcases cap with ca|ca|ca <;> omega
  have pol0 := pol (by omega)
  have j0 : j=0 := by clear * - eq hk ht; omega
  have a0 : a=i := by
    clear * - pol0 eq hi j0 ha bad ord tt hb strong cap light
    rcases cap with ca|ca|ca <;> omega
  have ve : 0 ≤ V := by clear * - eq a0 ht j0 pol0 flat ord; omega
  rcases cap with ca|ca|ca <;> omega

private theorem near (a i m θ k l Z j T R b o V : ℤ)
    (ha : 0≤ a) (hi : 0≤ i ∧ i≤1) (mt : m≤2*θ)
    (ht : θ%2=j) (lo : a≤2*o+1+i) (hg : o≤θ) (hk : 2*((m+1)/2)-2*i≤ k)
    (tt : T+k+3*i≥0) (low : l+o+2*min R T≤0) (flat : (R+T)%2=0)
    (hb : b ≤ i) (ord : -((θ+T-a)%2) ≤ V)
    (pol : θ-m-i-a=2*R)
    (strong : l≤2*m-θ+2*i) (me : θ< m) (near : Z≤-R) :
    0 ≤ 4*k-2*l-2*Z+a-j+15*i-2*b+V := by
  by_contra bad
  have hit : θ=1 ∧ m=2 ∧ j=1 ∧ l=3+2*i ∧ k=2-2*i ∧ V= -1 := by
    clear * - bad mt me strong pol hi near ord hk hb ht
    omega
  have par : (T-a)%2=0 ∧ (R-a)%2=0 := by clear * - hit ord flat; omega
  have range : o≥0 ∧ a=1+i ∧ R= -1-i := by
    clear * - hit ha hg lo hi pol par
    omega
  have bound : -1-i ≤ T := by clear * - hit tt par range; omega
  clear * - hit range bound low
  omega

private theorem far (a i m θ k l Z j T R b o V g G : ℤ)
    (ha : 0≤ a) (hi : 0≤ i ∧ i≤1) (mt : m≤2*θ)
    (ht : θ%2=j) (lo : a≤2*o+1+i) (hg : θ=o+2*g) (hk : 2*((m+1)/2)-2*i≤ k)
    (tt : T+k+3*i≥0) (hb : b ≤ i) (boost : b=1 → a=0 → m+1≤ k+2*i)
    (ord : min (k/2-a-(k/2-a)%2) (θ+R-a-g-(θ+R-a-g)%2) - (θ+T-a) ≤ V)
    (pol : θ-m-i-a=2*R)
    (strong : l≤2*m-θ+2*i) (me : θ< m) (far : Z≤-G-T)
    (pay : min (m+i+j-a) (m-θ+(m+1)/2+i+j)-1≤4*G)
    (ke : k%2=0) (gp : 0≤ G) :
    0 ≤ 4*k-2*l-2*Z+a-j+15*i-2*b+V := by
  by_contra fail
  let q := k+2*i-m
  let δ := 2*θ-m
  have q0 : 0 ≤ q := by clear * - hk; omega
  have dd : 0 ≤ δ := by clear * - mt; omega
  have oo : -i ≤ o := by clear * - lo ha hi; omega
  have j0 : 0 ≤ j ∧ j ≤ 1 := by clear * - ht; omega
  have cost : 4*k-2*(2*m-θ+2*i)+2*(G+T)+a-j+15*i-2*b+V < 0 := by
    clear * - far strong fail; omega
  clear fail strong far
  rw [sub_le_iff_le_add,min_le_iff] at ord
  rw [sub_le_iff_le_add,min_le_iff] at pay
  rcases ord with x|y
  · have bound : δ+7*q+4*G+2*a+4*(i-b) ≤ 2*i+2*j := by
      clear * - cost x ke tt
      omega
    have eq : q=0 ∧ b=i ∧ a≤2 ∧ G≤1 := by
      clear * - q0 dd bound hb hi ha gp j0 boost pay mt me ht
      rcases pay with p|p <;> omega
    have small : m≤7 := by
      clear * - pay hi j0 eq dd bound q0 ha
      rcases pay with p|p <;> omega
    clear * - hi me mt eq ha small ht pay bound x cost ke hk tt boost pol gp
    rcases pay with p|p <;> omega
  · let w := θ+R-a-g
    have bound : 2*δ+6*q+4*G+a+o+4*(i-b)+2*(1-w%2) ≤ m+i+2*j := by
      clear * - cost y tt hg pol
      omega
    have eq : q=0 ∧ b=i := by
      clear * - pay ha dd hi hb q0 oo j0 bound
      rcases pay with p|p <;> omega
    have good : 0≤ o := by
      clear * - hi eq ha lo boost
      omega
    have de : δ=0 := by
      clear * - pay eq good bound ke ha j0 dd
      rcases pay with p|p <;> omega
    have lower : m+i+j-a ≤ 4*G := by
      clear * - de ht pol pay ha
      rcases pay with p|p <;> omega
    have oo' : o=j := by
      clear * - hg ht good bound lower de eq
      omega
    have tight : 4*G=m+i+j-a ∧ w%2=1 := by
      clear * - lower bound eq de oo'
      omega
    have aeq : a=3*j+i := by
      clear * - tight eq de hi ht ha lo oo' boost
      omega
    clear * - hg pol aeq oo' de tight
    omega

/-- Logarithmic order of the tilted quotient, summed on the branch
    where R*T is a square and q*T/a is not. -/
private theorem initial_logarithm (p : Rows) (g0 : 0 ≤ g) (gp : 0 ≤ G) (ke : k%2=0)
    (te : T+k+3*i ≥ 0) (bs : 0 ≤ b ∧ b ≤ i)
    (boost : b=1 → a=0 → m+1≤ k+2*i)
    (par : l%2=j) (low : l+o+2*min R T≤0) (flat : (R+T)%2=0)
    (simple : -((θ+T-a)%2) ≤ V)
    (ord : min (k/2-a-(k/2-a)%2) (θ+R-a-g-(θ+R-a-g)%2) - (θ+T-a) ≤ V) :
    0 ≤ 4*k-2*l-2*Z+a+2*d-o+15*i-2*b+V := by
  have ha := p.leading
  have hm := p.plane
  have hs := p.site
  have hj := p.second_source
  have hn := p.middle
  have hf := p.factor
  have hy := p.source
  have mt := p.plane_upper
  have hg := p.wronskian
  have hd := p.second_factor
  have hk := p.determinant
  have hi : 0≤ i ∧ i≤1 := by omega
  have lo : a≤2*o+1+i := by omega
  have ht : θ%2=j := by omega
  have cap : 4*Z≤4*m+3*i ∨ 4*Z≤2*m+a+3*i ∨ 4*Z≤-j-4*T := by
    by_cases z : 0< Z
    · have h := (p.second_companion z).2
      have q := p.quartic
      have den := p.denominator
      clear * - hm h q den hn hs
      omega
    · omega
  suffices 0 ≤ 4*k-2*l-2*Z+a-j+15*i-2*b+V by clear * - this hd; omega
  by_cases light : l≤2*i
  · exact short _ _ _ _ _ _ _ _ _ _ _ _ _ ha hi hm mt par ht (by omega) hk te low flat
      bs.2 boost simple p.polar_lower cap light
  have strong : l≤2*m-θ+2*i := by have := p.companion; omega
  by_cases me : m≤θ
  · exact medium _ _ _ _ _ _ _ _ _ _ _ _ ha hi ht hk te flat bs.2 simple p.polar cap
      (by omega) strong me
  have pol := p.polar (by omega)
  by_cases nr : Z≤-R
  · exact near _ _ _ _ _ _ _ _ _ _ _ _ _ ha hi mt ht lo (by omega) hk te low flat bs.2
      simple pol strong (by omega) nr
  have far0 : Z≤-G-T := by
    have h : 0< Z := by clear * - nr pol me ha hi; omega
    have q := (p.second_companion h).1
    have den := p.denominator
    clear * - h q nr den
    omega
  have pay : min (m+i+j-a) (m-θ+(m+1)/2+i+j)-1≤4*G := by
    have upper := p.leading_odd
    have eq := p.second_wronskian
    clear * - upper eq hd hg pol
    omega
  exact far _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hi mt ht lo hg hk te bs.2 boost ord pol
    strong (by omega) far0 pay ke gp

/-- Logarithmic order of the tilted quotient, summed on the branch
    where R*T is a square and q*T/a is not. -/
theorem logarithm (p : Rows) (g0 : 0 ≤ g) (gp : 0 ≤ G) (ke : k%2=0)
    (te : T+k+3*i ≥ 0) (bs : 0 ≤ b ∧ b ≤ i)
    (boost : b=1 → a=0 → m+1≤ k+2*i)
    (par : l%2=j) (low : l+o+2*min R T≤0) (flat : (R+T)%2=0)
    (simple : -((θ+T-a)%2) ≤ V)
    (ord : min (k/2-a-(k/2-a)%2) (θ+R-a-g-(θ+R-a-g)%2) - (θ+T-a) ≤ V) :
    0 ≤ 4*k-2*l-2*Z+a+2*d-o+15*i-2*b+V ∧
      0 ≤ 6*k-2*l-4*Z+a-a%2+20*i := by
  have first := initial_logarithm p g0 gp ke te bs boost par low flat simple ord
  refine ⟨first,?_⟩
  have ha := p.leading
  have hm := p.plane
  have hs := p.site
  have hj := p.second_source
  have hn := p.middle
  have hf := p.factor
  have hy := p.source
  have mt := p.plane_upper
  have hg := p.wronskian
  have hd := p.second_factor
  have hk := p.determinant
  have hi : 0≤ i ∧ i≤1 := by omega
  have lo : a≤2*o+1+i := by omega
  have ht : θ%2=j := by omega
  have cap : 4*Z≤4*m+3*i ∨ 4*Z≤2*m+a+3*i ∨ 4*Z≤-j-4*T := by
    by_cases z : 0< Z
    · have h := (p.second_companion z).2
      have q := p.quartic
      have den := p.denominator
      clear * - hm h q den hn hs
      omega
    · omega
  have lk : l ≤ max 0 (2*m-θ)+2*i := p.companion
  have j0 : 0≤ j := by omega
  have m0 : m≤ k+2*i := by omega
  by_cases light : l≤ m+2*i
  · clear * - light m0 ha hm cap te j0 hi
    rcases cap with c|c|c <;> omega
  have strong : l≤2*m-θ+2*i := by omega
  have me : θ< m := by omega
  have pol := p.polar (by omega)
  by_cases nr : Z≤-R
  · clear * - nr pol me mt m0 strong lo hg g0 hi
    omega
  have far0 : Z≤-G-T := by
    have h : 0< Z := by clear * - nr pol me ha hi; omega
    have q := (p.second_companion h).1
    have den := p.denominator
    clear * - h q nr den
    omega
  have pay : min (m+i+j-a) (m-θ+(m+1)/2+i+j)-1≤4*G := by
    have upper := p.leading_odd
    have eq := p.second_wronskian
    clear * - upper eq hd hg pol
    omega
  have bound : 0≤6*k-2*l-4*Z+a-a%2+20*i+1 := by
    clear * - far0 pay pol m0 strong mt par ht j0 hi ha te
    by_cases left : m+i+j-a ≤ m-θ+(m+1)/2+i+j
    · rw [min_eq_left left] at pay
      have odd : a%2 ≤ i+j+(2*θ-m) := by omega
      omega
    · rw [min_eq_right (by omega)] at pay
      omega
  clear * - bound
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
end UnitOfNativeCompanionLog6435
