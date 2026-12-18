import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
set_option Elab.async false
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
section
variable {r s : ℤ}
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
section
end
section
end
section
theorem tilt41 (p : Rows) (yy : y=j) (gg : G=g) (g0 : 0≤ g)
  (rel : l ≤ 2*Z-o) (par : l%2=y) (even : (k+2*a)%4=0) (tp : 0≤ T+k+3*i)
  (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
  (node : e=1 → y=(if 0< g then 1 else 0))
  (flat : (R-T)%4=0) (go : (g-zd)%4=0) (H ξ ψ : ℤ) (hn : 0≤ H) (hc : H+i≤1)
  (xe : 4*ξ=k+4*H-2*a-4*R) (ye : 4*ψ=θ-l-2*a-4*R)
  (lc : T-ψ%2≤ v) (lv : T+ξ-ξ%2-ψ≤ v) :
  0 ≤ 4*k-2*l+a+13*i+zd+2*v := by
 by_contra bad
 have hm := p.plane
 have hu := p.plane_upper
 have kd := p.determinant
 have hl := p.companion
 have ha := p.leading
 have hh := p.middle
 have hy : 0≤ y ∧ y≤1 := by have := p.source; omega
 have hi : 0≤ i ∧ i≤ e ∧ e≤1 := by have := p.site; omega
 have ho : o=2*d+y := by have := p.second_factor; omega
 have hf := p.factor
 have hθ := p.wronskian
 have hz := p.denominator
 have kk : m-2*i ≤ k := by clear * - kd; omega
 have x0 : 2*θ-m≥0 := by omega
 have fake : 0<2*m-θ ∨ k+2*i=0 := by
  clear * - hl even ha hm kk lc tp bad hi hz
  omega
 rcases fake with heavy|shallow
 ·rw [max_eq_right heavy.le] at hl
  have sim : 5*(k+2*i-m)+3*(2*m-θ+2*i-l)+(2*θ-m)+2*a+2*zd+4*H+4*(T+k+3*i) < 4+2*i :=
   by clear * - lv bad xe ye tp; omega
  have tight : 0≤ k+2*i-m ∧ 0≤2*m-θ+2*i-l := by clear * - kk hl; omega
  have hp := p.polar
  have hn0 : H=0 := by clear * - tight sim x0 ha hz hn tp hc hi; omega
  have lim : k+2*i=m := by
   clear * - sim x0 ha hz hn tp tight heavy kd even hi
   omega
  have hmz : 0< Z → Z ≤ max (-(zd+R)) (-(g+T)) := by intro z; have h := (p.second_companion z).1; rwa [gg] at h
  have hq := p.second_wronskian
  have fee : a≤2*o+y+i := by clear * - hh hf; omega
  have pr : θ-m<(m+1)/2 := by
   clear * - lim sim x0 ha hz hn tp tight heavy kd even hi node go hθ ho hy g0 fee
   grind -ring
  have pr := hp pr
  have ll : l=2*m-θ+2*i := by clear * - lim sim x0 ha hz hn tp tight hi par hθ ho; omega
  have eq : 2*θ=m ∧ ψ=0 ∧ ξ%2=1 := by
   clear * - lim ll sim x0 ha hz hn0 tp pr xe ye lv bad hi even
   by_cases it : i=0 <;> by_cases aa : a=0 <;> omega
  have y1 : y=1 := by clear * - eq ho hθ lim xe pr hn0 hy; omega
  have pole : 4*g ≥ y+m+i-a := by
   have z : max 0 (θ-(m+1)/2-a-e+i)=0 := by clear * - eq ha hi; omega
   rw [z] at sharp
   clear * - sharp gg hq ho pr hθ
   omega
  have corner : i=1 ∧ a=0 ∧ o= -1 := by
   clear * - eq hi pole hθ ha y1 ho fee lim even sim hz hn0 tp tight; omega
  have zcap : zd=0 ∨ zd=1 ∨ zd=2 := by clear * - lim sim x0 ha hz hn tp tight hi; omega
  clear * - corner go flat tp eq sim lim x0 hz hn0 pr hθ ll ha zcap
  rcases zcap with z|z|z <;> omega
 ·have m0 : m=0 := by clear * - kk hm shallow; omega
  have shape : l≤2*i ∧ a+zd≤2 := by
   clear * - hl m0 hu shallow lc tp bad hi hz ha even; omega
  have tl : -i≤ T := by clear * - shallow tp; omega
  have ro := p.polar_lower
  have fee : a≤2*o+y+i := by clear * - hh hf; omega
  have node' : i=1 → y=(if 0< g then 1 else 0) := by
   intro ii; exact node (by clear * - ii hi; omega)
  have pz : 0< Z → Z ≤ max (-(zd+R)) (-(g+T)) := by intro z; have h := (p.second_companion z).1; rwa [gg] at h
  clear * - rel pz par hc tl bad shallow lc even hz xe ye shape hθ ho hy m0 ro hu flat go node' fee ha hi lv g0
  by_cases I : i=0 <;> by_cases G0 : g=0 <;> grind -ring
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem product41 (p : Rows) (yy : y=j) (bs : 0≤ b ∧ b≤ i)
  (even : k%2=0) (tp : 0≤ T+k+3*i)
  (boost : b=1 → a=0 → m+1 ≤ k+2*i)
  (node : e=1 → y=(if 0< g then 1 else 0))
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
 have hi : 0≤ i ∧ i≤1 := by clear * - hs; omega
 have rl := p.polar_lower
 have q := p.quartic
 have pol : -m-2*i-2*a ≤ 4*R := by clear * - mt rl hm; omega
 have small : k+(a-a%2)+4*i-2*b < 4 := by
  clear * - hk pol charge tp bad; omega
 have simple : 0≤ k+2*i ∧ 0≤ a-a%2 := by clear * - ha hk hm; omega
 have bound : m=0 → -a-3*i-1+e ≤ 4*R := by
  intro z; clear * - ro q z hs hh ha; omega
 have flat : i=0 ∧ k=2 ∧ m=2 ∧ a=1 ∧ R= -1 := by
  clear * - small ha hk hi hm even bs charge tp bad boost bound hs pol simple
  by_cases zero : m=0
  ·have h := bound zero
   clear * - h zero hs small ha hk even bs charge tp bad boost simple
   rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> by_cases K : k= -2 <;> by_cases A : a=0 <;> by_cases B : a=1 <;> by_cases KK : k=0 <;> omega
  ·clear * - zero small ha hk hi hm even bs charge tp bad boost pol simple
   by_cases I : i=0 <;> by_cases A : a=0 <;> by_cases B : a=1 <;> by_cases K : k=0 <;> omega
 have th : θ=1 := by clear * - mt rl flat; omega
 have ep := p.parity37
 have f := p.factor
 have wk := p.wronskian
 have hd := p.second_factor
 have hj := p.second_source
 clear * - flat th hs ep f wk hd hj yy node hh
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end
