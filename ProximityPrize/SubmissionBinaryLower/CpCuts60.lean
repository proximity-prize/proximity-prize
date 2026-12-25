import ProximityPrize.SubmissionBinaryLower.CpTilt60
import ProximityPrize.SubmissionBinaryLower.CpEven60
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6400
set_option maxHeartbeats 1000000
namespace Cp60
open Jet60
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
set_option linter.unusedSectionVars false
open Companion32
variable {g h x y u z R T ν:FractionRing F[X]} {n d m:ℤ}
theorem choose (r:Quad g h x y u z) (en:Bool)
 (rt:h=R/T) (rn:R≠0) (tn:T≠0)
 (nb:∂ ν≠0→deg (∂ ν)≤0)
 (gu:g+ν≠0→deg (g+ν)≤m) (m0:0≤m)
 (td:4*deg T≤n) (rd:R+ν*T=0∨4*deg (R+ν*T)≤n)
 (low: ∃ b:Q,deg (ν+b^4)<4) (low8: ∃ b:Q,deg (ν+b^8)<8)
 (tr:deg R=deg T+524288) (dd:d=deg (g+h)+deg R):
 Chosen en g h x y u z R T n d m:=by
 have gc:∂ g≠0→deg (∂ g)≤m:=by
  intro dg
  have eq:∂ g=∂ (g+ν)+∂ ν:=by
   rw[rationalDerivative_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[eq] at dg ⊢
  refine cap_add ?_ (fun n=>(nb n).trans m0) dg
  intro n
  refine le_trans (rational_derivative_spatial_degree_le _ n) ((sub_le_self _ (by decide:(0:ℤ)≤1)).trans (gu ?_))
  intro z;apply n;rw[z]
  exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
 by_cases dh:∂ h=0
 case neg=>exact product r en rt rn tn dh nb gc td rd
 by_cases dg:∂ g=0
 case neg=>exact bothActive r en rt rn tn dh dg (gc dg)
 by_cases dx:∂ x=0
 case neg=>exact pure r dg dh dx en
 obtain ⟨g₁,h₁,x₁,y₁,u₁,z₁,s,ag,ah,ax,ay,au,az⟩:=r.lift dg dh dx
 cases en
 ·refine ⟨.ns,1,1,plain63 (by simp),⟨rfl,one_ne_zero,one_ne_zero,by simp[Tag.route,Route.cap,spatialDegree],
    by simp[Tag.limit,spatialDegree],?_,by simp⟩⟩
  intro t
  exact ⟨by simp[Tag.zero],(s.liftO ag ah ax ay au az t).1,by simp,by simp⟩
 by_cases f:∂ h₁=0
 case neg=>exact highH s ag ah ax ay au az rt rn tn f gu m0 td rd low tr dd
 by_cases b:∂ g₁=0
 case neg=>exact flatH s ag ah ax ay au az rt rn tn f b gu m0 low
 by_cases c:∂ x₁=0
 ·exact lowBoth s ag ah ax ay au az rt rn tn f b c td rd low8 tr dd gu m0
 exact tilt s ag ah ax ay au az rt rn tn f b c td
def Tri (a b c:ℤ):Prop:=(a≥b∨a≥c)∧(b≥a∨b≥c)∧(c≥a∨c≥b)
theorem triangle {a b c:Q} (an:a≠0) (bn:b≠0) (cn:c≠0) (eq:a+b=c) (t:F):
 Tri (ord t a) (ord t b) (ord t c):=by
 obtain ⟨p,q,r⟩:=ord_triangle_of_add t an bn cn eq
 exact ⟨min_le_iff.mp r,min_le_iff.mp q,min_le_iff.mp p⟩
structure Loc (c:Tag) (K O L A G Y₀ R T V W:ℤ):Prop where
 atPlace:∃ x y u z:ℤ,
   2*x=K-2*A-4*R∧2*y=O+2*G-L-2*A-4*R∧u=O+2*G+T-A-2*R∧z=O+G+Y₀-A-R∧
   Tri x y 0∧Tri u z y∧Pick c (G-Y₀) (R-T) x y u z R T V W
theorem loc_old {k o l a b e p q v w:ℤ} {c:Tag}
 (h:Loc c k o l a b e p q v w) (hh:c.zero=true):
 ∃ J W:ℤ,2*J=o-l+2*e-2*a∧2*W=k-2*a∧c.route.point (b-e) J W p q v:=by
 obtain ⟨x,y,u,z,r,s,_,_,_,_,t⟩:=h.atPlace
 exact ⟨y-(b-e)+2*p,x+2*p,by omega,by omega,t.old hh⟩
end Cp60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
open Companion32
def grade (c:Tag) (k l s a d o z i b yy P R H T v w:ℤ):ℤ:=match c with
 | .pa =>6*k+2*a-2*d+3*o-z+24*i-4*b+3*T+3*v+3*w
 | .pb =>3*k+a-2*d+3*o+10*i-3*T+4*v
 | .qa =>4*k-3*l-a+13*i-2*R+4*H+2*w
 | .qb =>2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v
 | .lg =>k-l+5*i+yy+v
 | .ea =>2*k-l+a-z+6*i-R+2*H+v+2*w
 | .eb =>2*k-s+a+d-z+7*i+yy+2*v
 | .tilt =>2*k-2*l+a-z+10*i-b+2*w
 | .ha =>21*k-13*l-6*s+11*a+24*d-13*o-7*z+70*i+36*yy-2*R+4*H+2*T+18*v+4*w
 | .hb =>2*k-l-s+a+2*d-o-z+7*i-3*b+2*yy+v
 | .four =>14*k-l-12*s+5*a+8*d-4*o-4*z+47*i-8*b+4*yy+2*R+4*H+2*v
 | .eight =>7*k-l-7*s+2*a+3*d-o-z+23*i-8*b+H+R
 | .np =>k+d+4*i+P+v
 | .nq =>7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w
 | .nr =>4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy)
 | .ns =>k-2*l+2*o-2*z+8*i+4*P
structure Cell (c:Tag) (o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ):Prop where
 data:AlphaCompanionOrderRows o g a h y m k Q l R T θ g₁ f d s π₀ zd i e
 bs:0≤b∧b ≤ i
 g0:0≤g
 g1:0≤g₁
 node:e=1 → y=(if 0<g then 1 else 0)∧f=(if 0<g₁ then 1 else 0)
 par:l%2=f
 s0:0 ≤ s
 boost:b=1 → a=0∨0 < m → m+1≤k+2*i
 h0:0≤H
 hc:H+i≤1
 hh:H≤e
 tp:0≤T+k+3*i
 ro: -π₀-1+e≤4*R
 one:b=1 → a=1 → k =  -2 → 0≤R
 sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤Q
 sharper:0<g → m+i-e≤a+2*Q
 yr:0≤yy
 red:g=0∨yy=0
 ze:c.zero=true → g=g₁∧y=f∧l≤2*s-o∧(i=0 → m=0 → a=3 → h=1 → s=1 → 2≤k)∧(0<s → l=2*s-o)∧yy=zd
 nz:c.zero=false → d≤P∧0≤P+d∧(P+d)%2=0∧g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2≤P
 raw:Loc c (k+4*H) o l a g yy R T v w
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem Cell.ke {c:Tag} (h₀:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):k%2=0:=by
 obtain ⟨_,_,_,_,p,_⟩:=h₀.raw.atPlace
 omega
theorem Cell.tr {c:Tag} (h₀:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):k+4*H≥θ-l∨k+4*H≥2*a+4*R:=by
 obtain ⟨_,_,_,_,p,q,_,_,⟨t,_⟩,_⟩:=h₀.raw.atPlace
 have f:=h₀.data.wronskian
 omega
theorem Cell.large {c:Tag} (h₀:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):
 l ≤  -o-2*min (yy+R) (g+T)∧(yy+R=g+T∨l =  -o-2*min (yy+R) (g+T)):=by
 obtain ⟨_,_,_,_,_,q,t,u,_,⟨r,s,w⟩,_⟩:=h₀.raw.atPlace
 omega
end
section
open Companion32
section
open scoped BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
theorem grade_total {F:Type} (c:Tag) (set:Finset F) (k l s a d o z i b yy P R H T v w:F→ℤ):
 (∑ x∈set,grade c (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x))=
 grade c (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x) (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x) (∑ x∈set,v x) (∑ x∈set,w x):=by
 cases c<;>simp only[grade,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
theorem grade_raise (c:Tag) (k l s a d o z i b yy P R H T v w j V₀ W₀:ℤ)
 (r:0≤grade c k l s a d o z i b yy P R H T v w) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀):
 0≤grade c k l s a d o z j b yy P R H T V₀ W₀:=by
 cases c<;>simp only[grade] at *<;>omega
end
section
set_option maxHeartbeats 2800000
def supplement (t:Route) (k l s a d j z p b y R v B u e o:ℤ):Prop:=match t with
 | .fourth=>0≤28*k-2*l-24*s+10*a+16*d-8*j-8*z+94*p-16*b+8*y+4*R+8*v+(B+4*R-4194304+28)
 | .eighth52=>0≤7*k-l-7*s+2*a+3*d-j-z+23*p-8*b+v+R
 | .root41=>0≤21*k-13*l-6*s+11*a+24*d-13*j-7*z+70*p+36*y-2*R+4*v+2*(R-524288)+18*(u-y+3)∨0≤2*k-l-s+a+2*d-j-z+7*p-3*b+2*y+(u-y+3)
 | .tilt41=>0≤2*k-2*l+a-z+10*p-b
 | .even=>0≤16*k-8*l+8*a-8*z+48*p-8*R+16*v+(B+4*R-4194304)+2*(4*u-4*y+B-2*e+4*o)∨0≤8*k-4*s+4*a+4*d-4*z+28*p+4*y+(B+4*R-4194304)
 | .product=>0≤24*k+8*a-8*d+12*j-4*z+96*p-16*b+12*(R-524288)+3*(B+4*R-4194304)∨0≤3*k+a-2*d+3*j+10*p-3*(R-524288)+(B+4*R-4194304)
 | .quotient=>0≤4*k-3*l-a+13*p-2*R+4*v∨0≤2*k-2*l-a+2*j+10*p-3*b+4*y-2*R+2*(u-y)
 | .logarithm=>0≤k-l+5*p+y
def persist (k l s a d j z p b y R v B h P:ℤ):Prop:=
 0≤4*k+4*d+16*p+4*P+(B+4*R-4194304) ∨
 0≤7*k-3*l-6*s-d+2*j+24*p+3*P-2*R+2*v ∨
 0≤8*k-2*l-10*s+2*a+2*d+4*j-2*z+32*p-6*b+2*P-2*R+(a+h-2*j+4*y) ∨
 0≤k-2*l+2*j-2*z+8*p+4*P
theorem pay (c:Tag) (k l s a d j z p b y R v B u e o h P T m D:ℤ)
 (payoff:0≤grade c k l s a d j z p b y P R v T
  (c.route.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
 (zero:c.zero=true→m=u-y) (cap:4*(m+y)≤a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o):
 (c.zero=true→supplement c.route k l s a d j z p b y R v B u e o)∧(c.zero=false→persist k l s a d j z p b y R v B h P):=by
 cases c<;>simp only[Tag.zero,Tag.route,Tag.limit,grade,Route.cap,
   Bool.true_eq_false,Bool.false_eq_true,supplement,persist,
   false_implies,true_implies,and_true,true_and] at *<;>omega
