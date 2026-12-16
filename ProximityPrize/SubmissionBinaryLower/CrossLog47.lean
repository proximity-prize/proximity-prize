import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e P V : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e


/-- The nonflat logarithm further discounts a pole of the second companion.
This form keeps the cross term so the low-plane and parity credits survive. -/
theorem logarithm47 (p : Rows) (ke : k%2=0) (g0 : 0 ≤ g) (gp : 0 ≤ G)
    (te : T+k+3*i ≥ 0)
    (ps : 0 ≤ P+d) (pp : d ≤ P) (pe : (P+d)%2=0)
    (simple : -((θ+T-a)%2) ≤ V)
    (ord : min (k/2-a-(k/2-a)%2) (θ+R-a-g-(θ+R-a-g)%2) - (θ+T-a) ≤ V)
    (pa : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (node : e=1 → j=(if 0< G then 1 else 0))
    (sharp : 0< g → m+i-e≤ a+2*Q)
    (A : 0 ≤ 4*k-2*l-2*Z+a+2*d-o+15*i+V)
    (B : 0 ≤ 5*k-2*l-4*Z+2*d+18*i+2*P)
    (C : 0 ≤ 6*k-2*l-4*Z+a-a%2+20*i) :
    0 ≤ 17*k-6*l-14*Z+3*a+7*d-2*o-a%2+62*i+2*V+3*P := by
  have ha := p.leading
  have hm := p.plane
  have hi : 0 ≤ i := by have H := p.site; clear * - H; omega
  have he : e ≤ 1 := by have H := p.site; clear * - H; omega
  have mt := p.plane_upper
  have mk : m ≤ k+2*i := by have H := p.determinant; clear * - H; omega
  have cl := p.companion
  have hd := p.second_factor
  have wk := p.wronskian
  have eq := p.second_wronskian
  have ju : j ≤ 1 := by have H := p.second_source; clear * - H; omega
  have jn : 0 ≤ j := by have H := p.second_source; clear * - H; omega
  have xh : a%2 ≤ 1 := by omega
  have xm : a%2 ≤ a := by clear * - ha; omega
  have vl : -1 ≤ V := by clear * - simple; omega
  have co : 2*l ≤ 3*m+4*i := by clear * - mt cl hm; omega
  have ot : j ≤ o+2*i := by
    have H := p.middle; have J := p.source; have K := p.factor
    clear * - H J K hi ha hd ju jn
    omega
  have wap : o ≤ P+d+j := by clear * - pp hd; omega
  by_contra fail
  have negD : 17*k-6*l-14*Z+3*a+7*d-2*o-a%2+63*i+2*V+3*P ≤ i-2 := by
    clear * - ke pe fail
    omega
  by_cases z : Z≤0
  · linarith only [A,hi,ha,hm,co,ps,mk,z,hd,ju,xm,C,B,negD]
  have zpos : 1 ≤ Z := by clear * - z; omega
  by_cases nr : Z≤-R
  · have pl := p.polar_lower
    have nc : 4*Z ≤ m+2*i+2*a := by clear * - pl nr mt hm; omega
    have cap : 4*Z≤4*m+4*i ∨ 4*Z≤2*m+a+3*i+1-j := by
      have hh := p.middle
      have jh := p.second_source
      have H := (p.second_companion zpos).2
      have d0 := p.denominator
      have Qt := p.quartic
      have TT := p.fourth
      have hs := p.site
      clear * - H d0 Qt TT jh hs hh hm
      omega
    rcases cap with n1 | n2
    · linarith only [hi,mk,ju,xh,vl,A,B,zpos,nc,n1,hd,negD]
    · linarith only [hi,mk,xh,vl,A,B,C,zpos,nc,n2,hd,negD]
  have ff : Z≤-G-T := by
    have H := (p.second_companion zpos).1
    have d0 := p.denominator
    clear * - H nr d0
    omega
  have kcut : 2 ≤ k+4*i := by clear * - hi gp ff zpos te ke; omega
  by_cases li : 2*l ≤ m+4*i
  · have light : 2*i+2*a+3*(P+d)+14*G+3*(k+2*i-m) ≤ 2*j := by
      linarith only [ha,xm,te,ff,li,vl,negD,hd]
    have w0 : P+d=0 := by clear * - light hi ha gp ju mk ps; omega
    have G0 : G=0 := by clear * - light hi ha gp ju mk ps; omega
    have eqk : k+2*i=m := by clear * - light hi ha gp ju mk ps; omega
    have ej : e+j ≤ 1 := by clear * - node he ju G0; omega
    by_cases small : g=0
    · have mp : m+2*i ≥ 2 := by clear * - kcut eqk; omega
      have low : θ ≤ 1 := by clear * - wk small wap w0 ju; omega
      have i0 : i=0 := by
        have H := p.site
        clear * - H ej light w0 G0 ha eqk
        omega
      have phi := p.polar (by clear * - i0 mp low; omega)
      have ee : 0 ≤ e := by have H := p.site; clear * - H; omega
      have flatpa : max 0 (θ-(m+1)/2-a-e+i) = 0 := by
        clear * - low mp ha i0 ee
        omega
      rw [flatpa] at pa
      clear * - phi pa eq hd wk hi light w0 G0 mp low ha eqk ju jn i0 ej he small
      omega
    · have hp := sharp (by clear * - small g0; omega)
      clear * - hp eq hd eqk kcut light ps hi ha ej ju jn G0 w0 wap ke mk
      omega
  have high : l ≤ 2*m-θ+2*i := by clear * - li hm cl; omega
  have active : θ-m < (m+1)/2 := by clear * - high li; omega
  have phi := p.polar active
  have alt : m+i+j-a ≤ 4*G ∨ 3*m-2*θ+2*j+2*e-2 ≤ 8*G := by
    clear * - pa eq hd wk phi
    omega
  have slope : k ≤ 2*V+2*θ+2*T+2 ∨ R ≤ V+g+T+1 := by
    clear * - ord ke
    omega
  rcases alt with ga|gb0
  · rcases slope with va|vb
    · linarith only [hi,mk,xm,A,B,C,te,ff,high,ga,va,kcut,hd,negD]
    · linarith only [hi,A,B,C,ot,te,ff,phi,ga,vb,hd,wk,negD]
  by_cases neg : g ≤ 0
  · have gb : 3*m-2*θ+2*j+2*i-2 ≤ 8*G := by
      have H := p.site
      clear * - gb0 H
      omega
    rcases slope with va|vb
    · linarith only [hi,ha,xm,A,B,C,te,ff,high,wap,gb,neg,va,kcut,hd,wk,negD]
    · linarith only [hi,ha,xm,A,B,C,te,ff,high,phi,gb,neg,vb,kcut,hd,negD]
  have yes : 1 ≤ g := by clear * - neg; omega
  have joint : 5*m-2*θ+4*j+2*i-2*a-2*o-2 ≤ 16*G := by
    have H := sharp yes
    linarith only [H,gb0,eq,hd]
  rcases slope with va|vb
  · linarith only [hi,ha,mk,ps,xm,B,te,ff,high,wap,yes,va,kcut,joint,hd,wk,negD]
  · linarith only [hi,mk,xm,A,B,C,te,ff,high,phi,vb,joint,hd,wk,negD]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35

