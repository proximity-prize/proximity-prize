import ProximityPrize.SubmissionBinaryLower.NativeCompanionEvenScalar6432
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem product41 (p : Rows) (yy : y=j) (bs : 0≤b ∧ b≤i)
    (even : k%2=0) (tp : 0≤T+k+3*i)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (node : e=1 → y=(if 0<g then 1 else 0))
    (ro : -π₀-1+e ≤ 4*R)
    (charge : R+T-(R+T)%2 ≤ v) :
    0 ≤ 6*k+3*a-a%2+20*i-2*b+4*v := by
  by_contra bad
  have ha := p.leading
  have hh := p.middle
  have hm := p.plane
  have mt := p.plane_upper
  have hk := p.determinant
  have hs := p.site
  have hi : 0≤i ∧ i≤1 := by clear * - hs; omega
  have rl := p.polar_lower
  have q := p.quartic
  have pol : -m-2*i-2*a ≤ 4*R := by clear * - mt rl hm; omega
  have small : k+(a-a%2)+4*i-2*b < 4 := by
    clear * - hk pol charge tp bad; omega
  have simple : 0≤k+2*i ∧ 0≤a-a%2 := by clear * - ha hk hm; omega
  have bound : m=0 → -a-3*i-1+e ≤ 4*R := by
    intro z; clear * - ro q z hs hh ha; omega
  have flat : i=0 ∧ k=2 ∧ m=2 ∧ a=1 ∧ R= -1 := by
    clear * - small ha hk hi hm even bs charge tp bad boost bound hs pol simple
    by_cases zero : m=0
    · have h := bound zero
      clear * - h zero hs small ha hk even bs charge tp bad boost simple
      rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> by_cases K : k= -2 <;> by_cases A : a=0 <;> by_cases B : a=1 <;> by_cases KK : k=0 <;> omega
    · clear * - zero small ha hk hi hm even bs charge tp bad boost pol simple
      by_cases I : i=0 <;> by_cases A : a=0 <;> by_cases B : a=1 <;> by_cases K : k=0 <;> omega
  have th : θ=1 := by clear * - mt rl flat; omega
  have ep := p.parity37
  have f := p.factor
  have wk := p.wronskian
  have hd := p.second_factor
  have hj := p.second_source
  clear * - flat th hs ep f wk hd hj yy node hh
  omega
theorem even41 (p : Rows) (yy : y=j) (bs : 0≤b ∧ b≤i)
    (g0 : 0≤g) (even : (k+2*a)%4=0) (tp : 0≤T+k+3*i)
    (prior : 0 ≤ 18*k-24*Z+4*a+6*d+o-a%2+57*i)
    (debt : 0 ≤ 45*k-60*Z+12*a+20*d-6*(a%2)+144*i)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (node : e=1 → y=(if 0<g then 1 else 0))
    (ro : -π₀-1+e ≤ 4*R)
    (U : ℤ) (uv : 2*U=R-T) (charge : T+U-U%2 ≤ v) :
    0 ≤ 9*k-4*Z+3*a+2*d-a%2+34*i-6*b+8*v := by
  by_contra bad
  have ha := p.leading
  have hh := p.middle
  have hm := p.plane
  have mt := p.plane_upper
  have hk := p.determinant
  have hs := p.site
  have hi : 0≤i ∧ i≤1 := by clear * - hs; omega
  have rl := p.polar_lower
  have q := p.quartic
  have hy : 0≤y ∧ y≤1 := by have := p.source; omega
  have ho : o=2*d+y := by have := p.second_factor; omega
  have hf := p.factor
  have wk := p.wronskian
  have dd : a≤4*d+3*y+i := by clear * - hh hf ho; omega
  have pol : -m-2*i-2*a ≤ 4*R := by clear * - mt rl hm; omega
  have cap : 4*Z≤4*m+4*i ∨ 4*Z≤2*m+a+3*i+1-y := by
    by_cases z : 0<Z
    · have h := (p.second_companion z).2
      have den := p.denominator
      have tt := p.fourth
      clear * - h q den tt hs hy hm hh yy
      omega
    · clear * - hm hi z; omega
  have C : 0 ≤ 18*k-24*Z+4*a+8*d+56*i := by clear * - prior even ho hy hi; omega
  have small : 3*k+a+2*d+26*i < 3*(a%2)+18*b+24 := by
    clear * - bad tp uv charge C hk pol; omega
  have small2 : 4*k-4*Z+a+2*d-a%2+18*i-6*b < 8 := by
    clear * - bad tp uv charge hk pol; omega
  have RR : 4*R≥-4*m-4*i-1 ∨ 4*R≥-2*m-a-3*i-1+e := by
    clear * - hs hm ro q hh; omega
  have exc : m=4 → a=2+i → 2*R= -4-2*i → d=1 ∨ (d=0 ∧ y=0) ∨ d<0 := by
    clear * - mt rl wk ho g0 hy
    omega
  have v0 : 4*R+4*T-8 ≤ 8*v := by clear * - charge uv; omega
  have T0 : 4*T ≥ -4*m-4*i-1 ∨ 4*T ≥ -2*m-a-3*i-1 := by
    have tt := p.fourth
    clear * - tt q hm hh hs; omega
  have mild : m=0 → -a-3*i-1+e≤4*R := by
    clear * - hm ha hs ro hh q; omega
  clear * - bad tp uv charge hk pol C small small2 ha hm hs even bs dd hy cap RR debt boost exc v0 T0 mild
  have ave : k+2*i≤8 := by clear * - small dd hy bs ha hs; omega
  have cases : k+2*i=0 ∨ k+2*i=2 ∨ k+2*i=4 ∨ k+2*i=6 ∨ k+2*i=8 := by
    clear * - ave even hm hk; omega
  have hv : i=0 ∨ i=1 := by clear * - hs; omega
  clear ave
  rcases cases with low|two|four|six|eight
  · have m0 : m=0 := by clear * - low hk hm; omega
    specialize mild m0
    clear RR exc T0 hk small2 pol
    grind only
  · clear exc mild T0
    grind only
  · clear mild T0 RR
    have H : a≤12 := by clear * - ha dd small four hy bs hv; omega
    have J : (a-i)%2=0 := by clear * - four even; omega
    have A : a=i ∨ a=2+i ∨ a=4+i ∨ a=6+i ∨ a=8+i ∨ a=10+i ∨ a=12+i := by clear * - H ha J hv; omega
    clear H J small even ha boost hs
    rcases A with A|A|A|A|A|A|A <;> rcases hv with hi|hi <;> omega
  · clear exc mild T0 RR
    have H : a≤8 := by clear * - ha dd small six hy bs hv; omega
    have J : (a-i)%2=1 := by clear * - six even; omega
    have A : a= -1+i ∨ a=1+i ∨ a=3+i ∨ a=5+i ∨ a=7+i := by clear * - H ha J hv; omega
    clear H J small even ha boost hs
    rcases A with A|A|A|A|A <;> rcases hv with hi|hi <;> omega
  · clear exc mild T0 RR
    grind only
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
