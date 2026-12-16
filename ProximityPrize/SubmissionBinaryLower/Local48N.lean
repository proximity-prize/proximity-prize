import ProximityPrize.SubmissionBinaryLower.Local48NNear
import ProximityPrize.SubmissionBinaryLower.Local48NFar
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e P : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem location48 (p : Rows) (g0 : 0≤ g) (gp : 0≤ G)
    (te : T+k+3*i≥0) (pd : d≤ P) (ps : 0≤ P+d) (pq : (P+d)%2=0)
    (pp : g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2 ≤ P)
    (par : l%2=j) (nd : e=1 → y=(if 0< g then 1 else 0) ∧ j=(if 0< G then 1 else 0)) (sharp : 0< g → m+i-e≤ a+2*Q) :
    0 ≤ 4*k-l-4*Z+a+d-a%2+14*i+P := by
  have hk := p.determinant
  have cl := p.companion
  have hm := p.plane
  have mt := p.plane_upper
  have hj := p.second_source
  have hh := p.middle
  have hi : 0≤ i ∧ i≤ e ∧ e≤1 := by have := p.site; omega
  have wk := p.wronskian
  have hd := p.second_factor
  have lo : a≤2*o+1+i := by have := p.factor; have hy := p.source; omega
  have ha := p.leading
  have apr : a%2≤ a := by clear * - ha; omega
  by_cases z : Z≤0
  · clear * - hk cl hm mt hi z ps apr; omega
  have cap : 4*Z≤4*m+4*i ∨ 4*Z≤2*m+a+3*i+1-j := by
    have q := (p.second_companion (by omega)).2
    have qt := p.quartic
    have den := p.denominator
    have tt := p.fourth
    have hs := p.site
    clear * - q qt den tt hs hj hm hh
    omega

  by_cases nr : Z≤-R
  · exact pole_near48 lo ha hm hi mt wk g0 hd hj hk p.polar_lower pd cl cap ps nr hh pp pq par (by omega)
  have far0 : Z≤-G-T := by
    have q := (p.second_companion (by omega)).1
    have den := p.denominator
    clear * - q nr den
    omega
  by_cases sm : l≤2*i
  · clear * - far0 gp ps sm te apr; omega
  have act : l≤2*m-θ+2*i := by clear * - sm cl; omega
  have pa := p.leading_odd
  rw [p.second_wronskian] at pa sharp
  by_cases active : θ-m<(m+1)/2
  swap
  · by_contra! loss
    have force : 4*G+P+d+a-a%2<2*m-θ := by clear * - loss far0 te act; omega
    have pos : 0< g := by clear * - force wk hd hj active g0 pd gp apr hm sm act; omega
    have r := sharp pos
    have hit : e=1 ∧ i=0 ∧ j=1 ∧ G=0 := by
      clear * - force r wk hd hj active ha pos pd gp apr hm sm act hi ps pq
      omega
    have n := (nd hit.1).2
    clear * - hit n; split at n <;> omega
  exact pole_far48 gp g0 hm mt wk hi ha hh hj hd hk far0 te (by omega)
    ps pd pp (by have := p.factor; have hy := p.source; omega) pq par (p.polar active) pa sharp p.factor nd active

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
