import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e P : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

private theorem pole_left41 (lo : a≤2*o+1+i) (hm : 0≤ m) (hi : 0≤ i)
    (tq : m≤2*θ) (wk : θ=o+2*g) (g0 : 0≤ g) (hd : o=2*d+j)
    (hj : j=0 ∨ j=1) (hk : 2*((m+1)/2)-2*i≤ k)
    (pl : min ((m+1)/2) (θ-m)-i ≤ a+2*R)
    (ps : d≤ P) (pp : g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2 ≤ P) (hh : -i≤ h)
    (cl : l ≤ max 0 (2*m-θ)+2*i)
    (cap : 4*Z≤4*m+4*i ∨ 4*Z≤2*m+a+3*i+1-j) (ps0 : 0≤ P+d) (nr : Z≤-R) (pq : (P+d)%2=0) :
    0 ≤ 5*k-2*l-4*Z+2*d+18*i+2*P := by
  by_cases light : 2*l≤ m+4*i
  · clear * - light cap hk hm ps0 ps lo hd hj
    rcases cap with ca|ca <;> omega
  by_cases a0 : θ-m≤(m+1)/2
  · rw [min_eq_right a0] at pl
    have small : ¬ l≤2*i := by omega
    by_cases eq : P=d
    · omega
    · clear * - hm tq lo hi wk g0 hd hj hk pl ps nr eq pq cl small
      omega
  · clear * - a0 cl light hm; omega

private theorem pole_far41 (gp : 0≤ G) (g0 : 0≤ g)
    (hm : 0≤ m) (mt : m≤2*θ) (wk : θ=o+2*g)
    (hi : 0≤ i) (he : e≤1) (ha : 0≤ a) (hh : -i≤ h) (hj : j=0 ∨ j=1)
    (ho : o=2*d+j) (hk : 2*((m+1)/2)-2*i≤ k)
    (hZ : Z≤-G-T) (ht : T+k+3*i≥0)
    (cl : l≤2*m-θ+2*i)
    (ps : -d≤ P) (pd : d≤ P)
    (pp : g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2 ≤ P)
    (fct : 2*o≤ a+h ∧ a+h≤2*o+1) (pq : (P+d)%2=0) (par : l%2=j)
    (polar : θ-m-i-a=2*R)
    (pa : o+g-a-R-(max 0 (θ-(m+1)/2-a)+1)/2 ≤ d+2*G)
    (sharp : 0< g → m+i-e≤ a+2*(d+2*G)) :
    0 ≤ 5*k-2*l-4*Z+2*d+18*i+2*P := by
  by_contra bad
  have force : 4*G+2*P+2*d<3*m-2*θ := by clear * - bad hZ ht hk cl; omega
  let δ := θ-(m+1)/2
  let L := (max 0 (δ-a)+1)/2
  let M := (max 0 (δ-h-i)+1)/2
  have d0 : 0≤δ := by unfold δ; clear * - mt; omega
  have l0 : 2*L≤2*θ-m := by
    unfold L δ
    clear * - ha mt
    omega
  have m0 : 2*M≤2*θ-m := by
    unfold M δ
    clear * - hh mt
    omega
  have base : m+i+j-a-2*L ≤ 4*G := by
    unfold L δ
    clear * - pa wk ho polar
    omega
  have alt : m+a-i-j-2*M ≤ 2*P+2*d := by
    unfold M δ
    clear * - pp wk ho polar
    omega
  have gap : 2*θ-m<2*L+2*M := by clear * - force base alt; omega
  have den : a=0 ∧ h+i=0 := by
    unfold L M δ at gap
    clear * - ha hh gap mt
    omega
  have positive : 0< g := by
    have := den.1
    clear * - force gp ps mt fct wk hi den
    omega
  have odd : (m+i+j-a)%2=0 := by clear * - polar wk ho; omega
  have aim : m+i+j-a≤4*G := by
    have up := sharp positive
    clear * - up he fct ho odd den hi
    omega
  clear * - force aim alt m0
  omega

theorem logarithm41 (p : Rows) (g0 : 0≤ g) (gp : 0≤ G)
    (te : T+k+3*i≥0) (pd : d≤ P) (ps : 0≤ P+d) (pq : (P+d)%2=0)
    (pp : g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2 ≤ P)
    (par : l%2=j) (sharp : 0< g → m+i-e≤ a+2*Q) :
    0 ≤ 5*k-2*l-4*Z+2*d+18*i+2*P := by
  have hk := p.determinant
  have cl := p.companion
  have hm := p.plane
  have mt := p.plane_upper
  have hj := p.second_source
  have hh := p.middle
  have hi : 0≤ i ∧ e≤1 := by have := p.site; omega
  have wk := p.wronskian
  have hd := p.second_factor
  have lo : a≤2*o+1+i := by have := p.factor; have hy := p.source; omega
  by_cases z : Z≤0
  · clear * - hk cl hm mt hi z ps; omega
  have cap : 4*Z≤4*m+4*i ∨ 4*Z≤2*m+a+3*i+1-j := by
    have q := (p.second_companion (by omega)).2
    have qt := p.quartic
    have den := p.denominator
    have tt := p.fourth
    have hs := p.site
    clear * - q qt den tt hs hj hm hh
    omega
  by_cases nr : Z≤-R
  · exact pole_left41 lo hm hi.1 mt wk g0 hd hj hk p.polar_lower pd pp hh cl cap ps nr pq
  have far0 : Z≤-G-T := by
    have q := (p.second_companion (by omega)).1
    have den := p.denominator
    clear * - q nr den
    omega
  by_cases sm : l≤2*i
  · clear * - far0 gp ps sm te hk hm; omega
  by_cases active : θ-m<(m+1)/2
  swap
  · clear * - far0 gp ps sm te hk hm cl active; omega
  have pa := p.leading_odd
  rw [p.second_wronskian] at pa sharp
  exact pole_far41 gp g0 hm mt wk hi.1 hi.2 p.leading hh hj hd hk far0 te (by omega)
    (by omega) pd pp (by have := p.factor; have hy := p.source; omega) pq par (p.polar active) pa sharp

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
