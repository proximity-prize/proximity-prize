import ProximityPrize.SubmissionBinaryLower.NativeCompanionCuts6430
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem rowLog (p : Rows) (bs : 0≤b ∧ b≤i)
    (g0 : 0≤g) (gg : g=G) (yy : y=j)
    (at_node : e=1 → y=(if 0<g then 1 else 0) ∧ j=(if 0<G then 1 else 0))
    (rel : l≤2*Z-o) (par : l%2=y) (z0 : 0≤Z)
    (boost : b=1 → a=0 → m+1≤k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
    (v J W H : ℤ) (hn : 0≤H)
    (je : 2*J=o-l+2*zd-2*a) (we : 2*W=k-2*a+4*H)
    (ge : (g-zd)%2=0) (dw : W-W%2-J-g+zd≤v) (dj : -(J%2)≤v) :
    0 ≤ k-l+d+5*i-b+zd+v := by
  subst G j
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have ha := p.leading
  have hh := p.middle
  have hy : 0≤y ∧ y≤1 := by have := p.source; omega
  have hi : 0≤i ∧ i≤1 := by have := p.site; omega
  have ho := p.second_factor
  have hf := p.factor
  have hθ := p.wronskian
  have den := p.denominator
  clear * - hm hu kd hl ha hh hy hi ho hf hθ den hn je we dw dj bs boost
  by_cases light : l≤2*i
  · clear * - light hm kd ha hh hy hi ho hf bs boost den je dj
    by_contra bad
    have dd : -i ≤ d := by clear * - ha hh hy hi ho hf; omega
    have low : -2*i ≤ k := by omega
    have even : l%2=y := by clear * - je ho hy; omega
    by_cases i0 : i=0
    · have c : l=0 ∧ d=0 ∧ zd=0 := by clear * - bad dj low light i0 dd bs den; omega
      have a0 : a=0 := by clear * - i0 c even ho hf ha hh; omega
      omega
    · by_cases neg : d<0
      · have c : y=1 ∧ a=0 := by clear * - neg ho hf hy hi ha hh; omega
        by_cases b1 : b=1
        · have hb := boost b1 c.2
          omega
        · omega
      · have c : k= -2 ∧ b=1 ∧ l=2 ∧ d=0 ∧ zd=0 := by
          clear * - bad dj low light neg hi bs den i0; omega
        have a1 : a=1 := by
          have hb := boost c.2.1
          clear * - c hb hm hi even ho hf hh ha; omega
        omega
  · have high : l ≤ 2*m-θ+2*i := by omega
    by_contra bad
    have bound : m+2*i+3*(k+2*i-m)+2*d < 2*b+2 := by
      clear * - high bad den hn je we dw ho hθ
      omega
    have m0 : 0<m := by clear * - light high hu; omega
    have dd : 0 ≤ d+y := by
      have he : i ≤ 1 := by omega
      clear * - hh hf ho he ha hy
      omega
    clear * - bound m0 dd hf ho hh ha hy kd hi we bs boost
    have low : m ≤ k+2*i := by omega
    have eq : m=k+2*i := by omega
    omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
