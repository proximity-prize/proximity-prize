import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e P : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem pole_near48 (lo : a≤2*o+1+i) (ha : 0≤ a) (hm : 0≤ m) (hi : 0≤ i ∧ i≤ e ∧ e≤1)
    (tq : m≤2*θ) (wk : θ=o+2*g) (g0 : 0≤ g) (hd : o=2*d+j)
    (hj : j=0 ∨ j=1) (hk : 2*((m+1)/2)-2*i≤ k)
    (pl : min ((m+1)/2) (θ-m)-i ≤ a+2*R)
    (ps : d≤ P) (cl : l ≤ max 0 (2*m-θ)+2*i)
    (cap : 4*Z≤4*m+4*i ∨ 4*Z≤2*m+a+3*i+1-j) (ps0 : 0≤ P+d)
    (nr : Z≤-R) (hh : -i≤ h) (pp : g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2 ≤ P) (pq : (P+d)%2=0) (par : l%2=j) (pos : 0< Z) :
    0 ≤ 4*k-l-4*Z+a+d-a%2+14*i+P := by
  by_contra! loss
  have apr : a%2≤ a := by clear * - ha; omega
  have z : a+2*R≤ a-2*Z := by clear * - nr; omega
  have nr0 := nr
  have w : (m+1)/2-i≤ a-2*Z ∨ θ-m-i≤ a-2*Z := by clear * - pl z; omega
  clear pl z
  have weak : 0≤2*m-θ ∨ l≤2*i := by clear * - cl; omega
  have act : 0≤2*m-θ ∧ l≤2*m-θ+2*i := by
    rcases weak with sc|sc
    · clear * - sc cl; omega
    · by_cases s : 0≤2*m-θ
      · clear * - s cl; omega
      exfalso
      clear * - loss cap tq apr ps0 hk hm cl hi hj hd lo ps par pos sc s wk g0
      rcases cap with q|q <;> omega
  clear cl weak
  rcases cap with cap|cap
  · have gain : a+d+P-a%2<2*m-θ := by clear * - loss act hk cap; omega
    rcases w with w|w
    · clear * - loss act hk gain w hm tq hi ps0 apr; omega
    · have dd : θ=1 ∧ i=0 ∧ P+d=0 ∧ a=3 ∧ g=0 := by
        clear * - loss act hk w lo hd hj hi wk g0 ps0 hm tq gain apr
        omega
      have root : P≤0 ∧ 2≤ Z := by
        clear * - dd hm tq wk hd hj loss act hk; omega
      clear * - root pp dd hh hm w tq gain nr0
      omega
  · clear * - loss cap tq apr ps0 hk hm act hi hj hd lo ps par pos wk g0
    omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
