import ProximityPrize.SubmissionBinaryLower.UnitDiagonal72
import ProximityPrize.SubmissionBinaryLower.FourthPoleTaper48
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
/-- Tables record the lower diagonal and a t-dependent ceiling for the
main diagonal together. The second regime uses a large returned credit. -/
def ulC (a w:ℤ) (B:ℕ) (lo:ℤ):Prop:=
 ∀z:ℤ,lo≤z → z≤16500 →
  ∃ (N:ℕ),2097152≤(N:ℤ)+z ∧ ∃ (s d m e:ℤ) (x y p:ℝ),m≤765000∧s≤516∧2*d+z≤872794 ∧
   1000*w+1000*s+2726*z≤m*1000∧10000*s≤e+7*z ∧
   10*a-18*z≤10000*s ∧
   umd.level (B-7651) d ((e:ℝ)/10000) m x y p N
def uAot (l c B:ℕ):Prop:=
 ∃ (a:ℤ) (r:ℕ),l≤r ∧ 8100000*(l:ℤ)+10000*a≤2420250*(c:ℤ) ∧
 ulC (455230-a) (503551+2*r) B c ∧
 ulC (456760-a) (500460+2*r) B c ∧
 ulC (458300-a) (497369+2*r) B c
def uvC (l c B:ℕ):Prop:=
 (∃B'≤B,uBRB l c B') ∧ (c≤16500 → uAot l c B)
theorem unZ {a w:ℤ} {B:ℕ}:ulC a w B 16501:=by
 intro z l h; omega
theorem una {a w c c':ℤ} {B:ℕ} (lo:c≤c') (t:ulC a w B c):ulC a w B c':=
 fun z l h=>t z (lo.trans l) h
def uBPq (N:ℕ) (a w:ℤ) (B:ℕ) (lo hi s d m e x y p:ℤ):Bool :=
 let c4:=2*x*10000-e
 let c3:=(x^2+2*y+p)*10000-2*x*e
 let c2:=2*x*y*10000-e*(x^2+2*y)+p*c4
 let c1:=y^2*10000-2*x*y*e+p*c3
 decide (2097152≤(N:ℤ)+lo∧m≤765000∧s≤516∧2*d+hi≤872794 ∧
  1000*w+1000*s+2726*hi≤m*1000∧10000*s≤e+7*lo ∧
  10*a-18*lo≤10000*s ∧
  0<d∧0≤e∧0≤m∧0≤x∧0≤y∧((N:ℤ)+2)*p≤3*d^2 ∧
  0≤c4∧0≤c3∧0≤c2∧0≤c1 ∧
  (N:ℤ)*(m*(m^2+x*m+y)^2)*10000<((B-7651:ℕ):ℤ)*(c2*d^2-(N:ℤ)*e*y^2))
set_option maxHeartbeats 3500000 in
theorem udZ {a w:ℤ} {B:ℕ} {lo:ℤ} (N:ℕ) (hi s d m e x y p:ℤ)
  (v:uBPq N a w B lo hi s d m e x y p=true) (t:ulC a w B (hi+1)):ulC a w B lo:=by
 intro z hz zu
 by_cases h:z≤hi
 case neg=>exact t z (by omega) zu
 simp only[uBPq,decide_eq_true_eq] at v
 obtain ⟨u0,u1,u2,u3,u4,u5,u6,dt,en,mn,xn,yn,pp,c4,c3,c2,c1,top⟩:=v
 refine ⟨N,by omega,s,d,m,e,x,y,p,u1,u2,by omega,by omega,by omega,by clear * - hz u6;omega,?_⟩
 unfold umd.level umd.cap umd.c1 umd.c2 umd.c3 umd.c4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact_mod_cast dt
 ·exact div_nonneg (by exact_mod_cast en) (by norm_num)
 ·exact_mod_cast mn
 ·exact_mod_cast xn
 ·exact_mod_cast yn
 ·exact_mod_cast pp
 ·have hc:=Int.cast_nonneg (R:=ℝ) c4
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) c3
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) c2
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) c1
  push_cast at hc
  linarith only[hc]
 ·have hc:=(Int.cast_lt (R:=ℝ)).mpr top
  push_cast at hc
  linarith only[hc]
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
section
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open umd (level c1 c2 c3 c4 cap)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5300

/-- A pencil at the high end of the count range uses a smaller
pairwise allowance. The two inequalities below use the same node budget. -/
def uwJ (n m v:ℕ):ℤ:=if 96600 ≤ n+m+v then 504 else if 42000<n+m+v then 504 else 510

def uz2 (H n m v width:ℕ):Prop:=
 (n+m+v≤42000 ∧ (width≤40000 ∨
   1000*(H+4*(n+m)+width)≤4551000000+2680*(n+m+v))) ∨
 1000*(H+4*(n+m)+width)≤4547100000+2365*(n+m+v)

namespace u9h
/-- The short estimate charges a large zero count against the height.
Keep this saving when the width exceeds the separate cutoff. -/
theorem uCRX {wf n m v r t i j:ℕ}
 (short:1000*((wf:ℤ)-5242874)+1300*(2*(n:ℤ)+(m:ℤ))≤316483000+1197*(v:ℤ))
 (few:n+m≤19000) (third:v≤20400) (loss:j≤t)
 (budget:150*r+230*t+90*n+183*i≤1640000):
 uz2 (wf-1048574) n m v (3*(r+t+i)+2*(2081+n+j)):=by
 left
 refine ⟨by omega,Or.inr ?_⟩
 have width:23*(3*(r+t+i)+2*(2081+n+j))≤915726+n:=by omega
 clear budget loss
 omega

theorem uDK1 (t n m v d r u h i j c w back cut : ℤ)
  (nd : 12*r+18*h+18*i+11*v+5*j+2097166 ≤ 7*t+8*(n+m))
  (ur : u ≤ r) (jl : j ≤ h) (ln : w ≤ n) (dt : d ≤ t)
  (low : 1000000*t+2446384*n+1223102*m-1143624*v-74742*d < 293703000000)
  (hi : 96600 ≤ n+m+v)
  (n0 : 0 ≤ n) (v0 : 0 ≤ v) (h0 : 0 ≤ h) (i0 : 0 ≤ i) (r0 : 0 ≤ r)
  (c0 : 0 ≤ c) (bk : 0≤back) (cu : 0≤cut) :
  330408028000000-1100000000*t-3050000000*n-1420000000*m+
   1329750000*v+7000000*(n+m+v)+8000000000*r+9500000000*h+8400000000*i+
   1100000000*u+8100000000*(2081+w+j) ≤
   820250000*n+20000000*back+1400000000*cut+504*10000000000+
   12000000000*c+2580250000*j := by
  linarith

theorem diag65 (t n m v d r h i j : ℤ)
  (nd : 12*r+18*h+18*i+11*v+5*j+2097166 ≤ 7*t+8*(n+m))
  (jl : j ≤ h) (dt : d ≤ t)
  (low : 1000000*t+2446384*n+1223102*m-1143624*v-74742*d < 293703000000)
  (n0 : 0 ≤ n) (m0 : 0 ≤ m) (v0 : 0 ≤ v) (h0 : 0 ≤ h) (i0 : 0 ≤ i) (r0 : 0 ≤ r) :
  1000*(t+4194300+4*(n+m)+3*(r+h+i)+2*(2081+n+j)) ≤
    4547100000+2365*(n+m+v) := by
  linarith

/-- Separate bounds on the diagonal before counting the Gram rows. -/
theorem uCRD {H n m v width:ℕ} (w:uz2 H n m v width)
 (top:1000*(H+4*(n+m))≤4511647000+2680*(n+m+v)) :
 (n+m+v≤42000 → 1000*(H+4*(n+m)+width)≤4551647000+2680*(n+m+v)) ∧
 (42000<n+m+v → 1000*(H+4*(n+m)+width)≤4547100000+2365*(n+m+v)):=by
 unfold uz2 at w
 constructor <;> intro h <;> omega

private def uik (N:ℕ) (d m e a b p:ℤ):Prop:=
 0<d∧0≤e∧0 ≤ m∧0≤a∧0 ≤ b∧(N+2:ℤ)*p≤3*d^2∧
 0≤2*a*10000-e∧0≤(a^2+2*b+p)*10000-2*a*e∧
 0≤2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e)∧
 0 ≤ b^2*10000-2*a*b*e+p*((a^2+2*b+p)*10000-2*a*e)∧
 (N:ℤ)*(m*(m^2+a*m+b)^2)*10000<186999999999999900*
   ((2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e))*d^2-N*e*b^2)
private theorem step65 (N:ℕ) (d m e a b p:ℤ) (h:uik N d m e a b p):
 level 186999999999999900 d ((e:ℝ)/10000) m a b p N:=by
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩:=h
 unfold level cap c1 c2 c3 c4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact_mod_cast h0
 ·exact div_nonneg (by exact_mod_cast h1) (by norm_num)
 ·exact_mod_cast h2
 ·exact_mod_cast h3
 ·exact_mod_cast h4
 ·exact_mod_cast h5
 ·have hc:=Int.cast_nonneg (R:=ℝ) h6
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) h7
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) h8
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) h9
  push_cast at hc
  linarith only[hc]
 ·have hc:=(Int.cast_lt (R:=ℝ)).mpr h10
  push_cast at hc
  norm_num
  linarith only[hc]


theorem uCeq {z x y:ℕ} {s:ℤ}
 (lower:z≤42000 → 1000*x≤4551647000+2680*z)
 (upper:42000<z → 1000*x≤4547100000+2365*z)
 (high:z≤98700) (cnt:y+z≤2097152)
 (shade:s≤510) (mid:42000<z → s≤504) (endShade:96600≤z → s≤504):
 ∃ (N:ℕ),y≤N ∧
  ∃ (l m e:ℤ) (h k p:ℝ),m≤775000∧s≤516∧2*l+z≤872794 ∧
   (x:ℤ)+s ≤ m+2*1479061+1048575 ∧
   s*10000≤e+7*(z:ℤ) ∧
   umd.level 186999999999999900 l ((e:ℝ)/10000) m h k p N:=by
 by_cases h8910:z≤8910
 ·have hs:s≤510:=shade
  have hx:=lower (by omega)
  refine ⟨2097152,by omega,431942,569338,5100000,530,3460,266895,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2097152 431942 569338 5100000 530 3460 266895:=by unfold uik;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h18142:z≤18142
 ·have hs:s≤510:=shade
  have hx:=lower (by omega)
  refine ⟨2088241,by omega,427326,594080,5037623,530,4600,262336,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2088241 427326 594080 5037623 530 4600 262336:=by unfold uik;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h27214:z≤27214
 ·have hs:s≤510:=shade
  have hx:=lower (by omega)
  refine ⟨2079009,by omega,422790,618393,4972999,530,5640,257937,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2079009 422790 618393 4972999 530 5640 257937:=by unfold uik;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h35654:z≤35654
 ·have hs:s≤510:=shade
  have hx:=lower (by omega)
  refine ⟨2069937,by omega,418570,641012,4909495,532,7080,253921,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2069937 418570 641012 4909495 532 7080 253921:=by unfold uik;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h42000:z≤42000
 ·have hs:s≤510:=shade
  have hx:=lower (by omega)
  refine ⟨2061497,by omega,415397,658020,4850415,535,8600,251110,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2061497 415397 658020 4850415 535 8600 251110:=by unfold uik;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h57126:z≤57126
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  refine ⟨2055151,by omega,407834,676009,4745993,531,9420,242797,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2055151 407834 676009 4745993 531 9420 242797:=by unfold uik;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h69487:z≤69487
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  refine ⟨2040025,by omega,401653,705243,4640111,539,12660,237239,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2040025 401653 705243 4640111 539 12660 237239:=by unfold uik;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h78938:z≤78938
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  refine ⟨2027664,by omega,396928,727595,4553584,545,15300,233103,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2027664 396928 727595 4553584 545 15300 233103:=by unfold uik;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h85816:z≤85816
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  refine ⟨2018213,by omega,393489,743861,4487427,551,17480,230154,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2018213 393489 743861 4487427 551 17480 230154:=by unfold uik;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h90651:z≤90651
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  refine ⟨2011335,by omega,391071,755296,4439281,558,19420,228111,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2011335 391071 755296 4439281 558 19420 228111:=by unfold uik;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h93972:z≤93972
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  refine ⟨2006500,by omega,389411,763150,4405436,561,20500,226724,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2006500 389411 763150 4405436 561 20500 226724:=by unfold uik;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h96218:z≤96218
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  refine ⟨2003179,by omega,388288,768462,4382189,565,21620,225792,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2003179 388288 768462 4382189 565 21620 225792:=by unfold uik;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h96599:z≤96599
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  refine ⟨2000933,by omega,388097,769363,4366467,568,22900,225823,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2000933 388097 769363 4366467 568 22900 225823:=by unfold uik;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h97974:z≤97974
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  refine ⟨2000552,by omega,387410,772615,4363800,566,22160,225067,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2000552 387410 772615 4363800 566 22160 225067:=by unfold uik;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h98700:z≤98700
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  refine ⟨1999177,by omega,387047,774332,4354175,565,22500,224800,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 1999177 387047 774332 4354175 565 22500 224800:=by unfold uik;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 omega
end u9h
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
section
set_option maxHeartbeats 350000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I} (b:Ledger U D P S r t u g ix C) (w:Ground M U D P S r t u g)
def tCut50 (D:ubN) (t:K[X]):=
 t.natDegree-(EuclideanDomain.gcd t (D.gj 0)).natDegree
def uij (D:ubN) (r t u:K[X]) (ix loss c:ℕ) (s:ℤ):Prop:=
 330408028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*(D.n0:ℤ)-1420000000*(D.n1:ℤ)+
  1329750000*(D.n3:ℤ)+
  7000000*((D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
  8000000000*(r.natDegree:ℤ)+9500000000*(t.natDegree:ℤ)+8400000000*(ix:ℤ)+1100000000*(u.natDegree:ℤ)+
  8100000000*(loss:ℤ)≤820250000*(D.n0:ℤ)+20000000*(back49 D r t u:ℤ)+1400000000*(tCut50 D t:ℤ)+s*10000000000+12000000000*(c:ℤ)+2580250000*(ucL D t:ℤ)
variable {s:ℤ} (ct:ChartNative47 D) (ok:∀j∈U,∃l c:ℕ,
  uij D r t u ix l c s ∧2081≤l∧
  c+(S j).natDegree≤ r.natDegree∧1479061≤ good D P S t j C+l)
variable (fm:∀j∈U,1479061≤ good D P S t j C+loss)
variable (cn:C.card=D.n0)
include a w ct ok fm cn
theorem uAeO (j:K) (hj:j∈U):
  b.bill M j+8100000000*(max 0 ((good D P S t j C:ℤ)+2081-1479061)) ≤
   s*10000000000-7000000*(bad D:ℤ):=by
 have sp:=b.left49 w ct
 have er:=(b.right w j hj).1
 have sz:=D.hWF_lo
 norm_num[wY] at sz
 unfold R N47.H at sp
 unfold heightH cover N47.H at er
 have lc:=b.lc
 have gd:=natDegree_le_of_dvd a.gt a.tn
 have sd:=(a.base j hj).2.1
 obtain ⟨l,c,z,l0,c1,c2⟩:=ok j hj
 have gd50:=natDegree_le_of_dvd (EuclideanDomain.dvd_gcd a.gt a.gc)
  (ne_zero_of_dvd_ne_zero a.tn (EuclideanDomain.gcd_dvd_left t (D.gj 0)))
 have cap50:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) a.tn
 unfold uij tCut50 at z
 unfold bill bad width
 lia
theorem side48 (wide:2081≤loss) (j:K) (hj:j∈U) (k:K) (hk:k∈U) (ne:j≠k):
  gram (b.sites M) b.row j k≤ s*10000000000-7000000*(bad D:ℤ) ∧
  (s≤516→1477900< good D P S t j C→1477900< good D P S t k C →
   gram (b.sites M) b.row j k ≤ -1000000000000):=by
 have jp:=b.uAeO a w ct ok fm cn j hj
 have kp:=b.uAeO a w ct ok fm cn k hk
 have js:1479061≤ good D P S t j C+loss:=fm j hj
 have ks:1479061≤ good D P S t k C+loss:=fm k hk
 have pair:=b.pair a w j hj k hk ne
 unfold bill width at jp kp
 unfold width at pair
 rw[gs]
 omega
end Ledger
end
end udI
end
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
section
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I} (b:Ledger U D P S r t u g ix C) (w:Ground M U D P S r t u g)
/- The graph and its two pieces use the ledger of gunjoh001, PR844.
  Keep both diagonal bounds on the lower piece. -/
def uAWb (D:ubN) (span:ℕ) (s:ℤ) (B:ℕ):Prop :=
 ∃ (N:ℕ),(targets D).card≤N ∧
 ∃ (l m e:ℤ) (h k p:ℝ),m≤775000∧s≤516∧2*l+(bad D:ℤ)≤871000 ∧
  (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+s≤ m+2*1479061+1048575 ∧
  s*10000≤e*10000+7*(bad D:ℤ) ∧
  umd.level B l e m h k p N
include a b w
theorem mass51 (ct:ChartNative47 D) (s:ℤ) (B:ℕ)
  (qt:uAWb D (3*(r.natDegree+t.natDegree+ix)+2*loss) s B)
  (fm:∀j∈U,1479061≤good D P S t j C+loss)
  (ok:rate D r t u ix loss s C.card) :
  U.card≤B+7751:=by
 obtain ⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=qt
 let V:=U.filter fun j=>good D P S t j C≤1480000
 let W:=U.filter fun j=>¬good D P S t j C≤1480000
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U):gram (b.sites M) b.row j j≤ m*10000000000:=by
  have jp:=b.fee_bound a w ct ok fm j hj
  have js:1479061≤good D P S t j C+loss:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  unfold bill width at jp
  unfold heightH cover at er
  rw[gs]
  clear * - jp js er sd tl
  omega
 have edge:=b.side a w ct ok fm
 have hi:W.card≤7751:=by
  apply u3i.high W (b.sites M) b.row
  ·intro i hi
   exact le_trans (up i (Finset.mem_filter.mp hi).1) (by clear * - ml; omega)
  intro i hi j hj ne
  obtain ⟨im,ip⟩:=Finset.mem_filter.mp hi
  obtain ⟨jm,jp⟩:=Finset.mem_filter.mp hj
  exact (edge i im j jm ne).2 sl (not_le.mp ip) (not_le.mp jp)
 have lo:V.card≤B:=by
  apply umd.scale V _ b.row _ (b.sub w) bound (l*10000000000) (e*10000000000)
    (m*10000000000) B (a:=h) (b:=k) (p:=p)
  ·simpa only [Int.cast_mul,Int.cast_ofNat,mul_div_cancel_right₀ _ (by norm_num:(10000000000:ℝ)≠0)] using lv
  ·intro i hi
   exact le_trans (by clear * - dl; omega) (b.diag i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
  ·exact fun i hi=>up i (Finset.mem_filter.mp hi).1
  intro i hi j hj ne
  exact le_trans (edge i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1 (by clear * - el; omega)
 omega
end Ledger
end
end udI
theorem uCR6 (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
  (U:Finset K) (P:K→ K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
  (loss:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (fits:∀y∈U,1479061≤((uff D (P y) 1 1)\C).card+loss)
  (s:ℤ) (B:ℕ) (qt:udI.Ledger.uAWb D (2*loss) s B)
  (ok:udI.Ledger.rate D 1 1 1 0 loss s C.card) :
  U.card≤ B+7751:=by
 have a:=udI.scalar inj deg graph (loss:=loss) (fun y hy=>(fits y hy).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
 obtain ⟨e⟩:=a.ledger ct cap (udI.ready_zero ct) C loC
 obtain ⟨M,w⟩:=udI.ground (U:=U) (D:=D) (P:=P) (S:=fun _=>1)
  (r:=1) (t:=1) (u:=1) (g:=1)
 exact e.mass51 a w ct s B (by simpa only [natDegree_one,zero_add,mul_zero] using qt)
  (by simpa only [udI.Ledger.good,one_mul] using fits) (by simpa only [natDegree_one] using ok)
end
section
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I} (b:Ledger U D P S r t u g ix C) (w:Ground M U D P S r t u g)
open umd (level c1 c2 c3 c4 cap)
private theorem uDBK {span:ℕ} (ar:Area D) (bound:uz2 (H D) D.n0 D.n1 D.n3 span) :
  ∃ (N:ℕ),(targets D).card≤N ∧
  ∃ (l m e:ℤ) (h k p:ℝ),m≤775000∧((uwJ D.n0 D.n1 D.n3):ℤ)≤516∧2*l+(bad D:ℤ)≤872794 ∧
   (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+(uwJ D.n0 D.n1 D.n3)≤m+2*1479061+1048575 ∧
   (uwJ D.n0 D.n1 D.n3)*10000≤e+7*(bad D:ℤ) ∧
   umd.level 186999999999999900 l ((e:ℝ)/10000) m h k p N:=by
 have top:=ar.ok.2
 have ex:=bad_cap ar
 have rg:(targets D).card+bad D≤2097152:=by
  have u:(targets D).card≤(regular D).card:=Finset.card_image_le
  have v:=sumsR D
  unfold bad
  omega
 obtain ⟨low,hi⟩:=u9h.uCRD bound (by omega)
 have su:uwJ D.n0 D.n1 D.n3≤510:=by unfold uwJ;split_ifs<;>decide
 have edge:96600≤D.n0+D.n1+D.n3 → uwJ D.n0 D.n1 D.n3≤504:=by
  intro h;unfold uwJ;rw[if_pos h]
 have mid:42000<D.n0+D.n1+D.n3 → uwJ D.n0 D.n1 D.n3≤504:=by
  intro h;unfold uwJ;split_ifs<;>omega
 obtain ⟨N,u,l,m,e,a,b,p,ml,sl,dl,tl,el,lv⟩:=
  u9h.uCeq low hi (by unfold bad at ex;omega) rg su mid edge
 refine ⟨N,u,l,m,e,a,b,p,ml,sl,dl,?_,el,lv⟩
 push_cast at tl
 exact tl
include a b w
theorem mass48 (wide:2081≤loss) (ct:ChartNative47 D) (ar:Area D)
  (span:uz2 (H D) D.n0 D.n1 D.n3 (3*(r.natDegree+t.natDegree+ix)+2*loss))
  (cn:C.card=D.n0) (s:ℤ) (B:ℕ) (hs:s=uwJ D.n0 D.n1 D.n3) (hb:B=187000000000000000)
  (fm:∀j∈U,1479061≤ good D P S t j C+loss)
  (ok:∀j∈U,∃l c:ℕ,
  uij D r t u ix l c s ∧2081≤l∧
  c+(S j).natDegree≤ r.natDegree∧1479061≤ good D P S t j C+l):
  U.card≤ B+7651:=by
 subst s B
 obtain ⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=uDBK ar (span)
 let V:=U.filter fun j=>good D P S t j C≤1477900
 let W:=U.filter fun j=>¬good D P S t j C≤1477900
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U):gram (b.sites M) b.row j j≤ m*10000000000:=by
  have jp:=b.uAeO a w ct ok fm cn j hj
  have js:1479061≤good D P S t j C+loss:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  unfold bill width at jp
  unfold heightH cover at er
  rw[gs]
  clear * - jp js er sd tl
  omega
 have edge:=b.side48 a w ct ok fm cn wide
 have hi:W.card≤7751:=by
  apply u3i.high W (b.sites M) b.row
  ·intro i hi
   exact le_trans (up i (Finset.mem_filter.mp hi).1) (by clear * - ml; omega)
  intro i hi j hj ne
  obtain ⟨im,ip⟩:=Finset.mem_filter.mp hi
  obtain ⟨jm,jp⟩:=Finset.mem_filter.mp hj
  exact (edge i im j jm ne).2 sl (not_le.mp ip) (not_le.mp jp)
 have lo:V.card≤186999999999999900:=by
  apply umd.scale V _ b.row _ (b.sub w) bound (l*10000000000) (e*1000000)
    (m*10000000000) 186999999999999900 (a:=h) (b:=k) (p:=p)
  ·push_cast
   rw[show (e:ℝ)*1000000/10000000000=(e:ℝ)/10000 by ring]
   simpa only[mul_div_cancel_right₀ _ (by norm_num:(10000000000:ℝ)≠0)] using lv
  ·intro i hi
   exact le_trans (by clear * - dl; omega) (b.uAtS i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
  ·exact fun i hi=>up i (Finset.mem_filter.mp hi).1
  intro i hi j hj ne
  exact le_trans (edge i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1 (by clear * - el; omega)
 omega
end Ledger
end
end udI
section
theorem uBAG (ct:ChartNative47 D) (tp:uh7 D t)
  (res50:∀n:ugW.Normal D t,u3g D t n.G)
  (b:ugW D U P S r t u ix loss)
  (pair:∀i∈U,∀j∈U,i≠j→ IsCoprime t (P i*S j+P j*S i)):
  ∃V⊆U,U.card≤ V.card+4*t.natDegree ∧
   ∃ (A B:K→ K[X]) (g:K[X]),udI D V A B r t u g ix loss ∧
   (∀i∈V,∃d:K[X],P i=d*A i∧S i=d*B i) ∧
   ∀i∈V,(EuclideanDomain.gcd (S i) (P i)).natDegree+(B i).natDegree≤ r.natDegree ∧
   uff D (P i) (S i*t) t⊆uff D (A i) (B i*t) t:=by
 obtain ⟨n⟩:=ugW.uAi7 ct tp
 obtain ⟨V,sub,sz,tm⟩:=n.trim U P S (fun i hi=>(b.base i hi).2.2.2.2.1) pair
 choose! A B d pa sb cop using fun i (hi:i∈V)=>uAAk (P i) (S i) (b.base i (sub hi)).1
 have dn (i:K) (hi:i∈V):d i≠0∧B i≠0:=by
  have h:=(b.base i (sub hi)).1
  rw[sb i hi] at h
  exact ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩
 have dd (i:K) (hi:i∈V):(d i).natDegree+(B i).natDegree=r.natDegree:=by
  rw[←natDegree_mul (dn i hi).1 (dn i hi).2,←sb i hi,(b.base i (sub hi)).2.1]
 have dl (i:K) (hi:i∈V):d i∣S i:=⟨_,sb i hi⟩
 have hn (i:K) (hi:i∈V):liftH D (P i) (S i*t)=(d i)^4*liftH D (A i) (B i*t):=by
  rw[pa i hi,sb i hi,mul_assoc,hmul47]
 have cr (i:K) (hi:i∈V):IsCoprime (d i) r:=
  (b.base i (sub hi)).2.2.2.2.2.of_isCoprime_of_dvd_left (dl i hi)
 refine ⟨V,sub,sz,A,B,n.G,⟨b.rn,b.tn,b.un,n.gn,b.ur,n.gt,b.rt,b.rc,b.clear,b.res,
  res50 n,⟨_,n.c⟩,?_,cop,?_,?_,?_,?_,?_,?_⟩,fun i hi=>⟨_,pa i hi,sb i hi⟩,?_⟩
 ·intro i hi
  obtain ⟨_,_,p,q,w,h⟩:=b.base i (sub hi)
  have div:B i∣S i:=⟨d i,(sb i hi).trans (mul_comm _ _)⟩
  exact ⟨(dn i hi).2,by have:=dd i hi;omega,p.of_isCoprime_of_dvd_left div,
   q.of_isCoprime_of_dvd_left div,w.of_isCoprime_of_dvd_left div,h.of_isCoprime_of_dvd_left div⟩
 ·intro i hi
  by_cases z:A i=0
  ·simp[z]
  have h:=b.deg i (sub hi)
  rw[pa i hi,natDegree_mul (dn i hi).1 z] at h
  have:=dd i hi
  omega
 ·intro i hi
  obtain ⟨g,pn,_⟩:=b.graph i (sub hi)
  rw[pa i hi,sb i hi,mul_assoc,uAHv] at g
  rw[hn i hi] at pn
  exact ⟨(mul_eq_zero.mp g).resolve_left (pow_ne_zero _ (dn i hi).1),right_ne_zero_of_mul pn⟩
 ·intro i hi
  obtain ⟨_,_,M,e,mc⟩:=b.graph i (sub hi)
  exact take47 (dn i hi).1 (cr i hi)
   ((cr i hi).pow_right.of_isCoprime_of_dvd_right b.ur) ((hn i hi).symm.trans e) mc
 ·intro i hi
  have cp:IsCoprime (d i) t:=(b.base i (sub hi)).2.2.2.2.1.of_isCoprime_of_dvd_left (dl i hi)
  exact take47 (dn i hi).1 cp (cp.of_isCoprime_of_dvd_right n.gt)
   ((hn i hi).symm.trans (n.hform (P i) (S i))) (tm i hi).symm
 ·intro i hi
  have h:=(b.base i (sub hi)).2.2.1.of_isCoprime_of_dvd_left (dl i hi)
  apply (b.many i (sub hi)).trans
  apply Nat.add_le_add_right
  apply Finset.card_le_card
  intro k hk
  obtain ⟨mem,w,e⟩:=Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨mem,w,?_⟩
  rw[pa i hi,sb i hi,mul_assoc,eval_mul,eval_mul] at e
  apply mul_left_cancel₀ (usH h k)
  rw[e]
  ring
 ·intro i hi j hj ne
  obtain ⟨nz,v⟩:=b.pair i (sub hi) j (sub hj) ne
  have eq:P i*S j+P j*S i=d i*d j*(A i*B j+A j*B i):=by
   rw[pa i hi,sb i hi,pa j hj,sb j hj]
   ring
  rw[eq] at nz v
  exact ⟨right_ne_zero_of_mul nz,((cr i hi).mul_left (cr j hj)).symm.dvd_of_dvd_mul_left v⟩
 ·intro i hi
  constructor
  ·have h:EuclideanDomain.gcd (S i) (P i)∣d i:=by
    obtain ⟨l,r,E⟩:=cop i hi
    have h1:=EuclideanDomain.gcd_dvd_left (S i) (P i)
    have h2:=EuclideanDomain.gcd_dvd_right (S i) (P i)
    have r0:=dvd_add (dvd_mul_of_dvd_right h2 l) (dvd_mul_of_dvd_right h1 r)
    convert r0 using 1
    rw[pa i hi,sb i hi]
    linear_combination -(d i)*E
   exact (Nat.add_le_add_right (natDegree_le_of_dvd h (dn i hi).1) _).trans (dd i hi).le
  ·have h:=(b.base i (sub hi)).2.2.1.of_isCoprime_of_dvd_left (dl i hi)
   intro k hk
   obtain ⟨mem,w,e⟩:=Finset.mem_filter.mp hk
   refine Finset.mem_filter.mpr ⟨mem,w,?_⟩
   rw[pa i hi,sb i hi,mul_assoc,eval_mul,eval_mul] at e
   apply mul_left_cancel₀ (usH h k)
   rw[e]
   ring
end
section
theorem uDK2 (wide:2081≤loss) (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (ar:Area D)
  (p:ugW D U P S r t u ix loss)
  (tp:uh7 D t) (res50:∀n:ugW.Normal D t,u3g D t n.G)
  (pair:∀i∈U,∀j∈U,i≠j→ IsCoprime t (P i*S j+P j*S i))
  (small:t.natDegree+ix≤10000)
  (span:uz2 (H D) D.n0 D.n1 D.n3 (3*(r.natDegree+t.natDegree+ix)+2*loss))
  (ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
  (hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F)
  (s:ℤ) (B:ℕ) (sl:s=uwJ D.n0 D.n1 D.n3) (ts:B=187000000000000000)
  (excl50:Finset I) (cn:excl50.card=D.n0) (zero:∀i∈excl50,D.k i=0)
  (ok:∀i∈U,∃l:ℕ,udI.Ledger.uij D r t u ix l
   (EuclideanDomain.gcd (S i) (P i)).natDegree s ∧
   2081≤l∧l≤ loss∧1479061≤((uff D (P i) (S i*t) t)\excl50).card+l):
  U.card≤ B+47651:=by
 obtain ⟨V,sub,sz,A,C,h,a,_,clean⟩:=uBAG ct tp res50 p pair
 obtain ⟨e⟩:=a.ledger ct cap (udI.uAhO ct (by omega) ha hb) excl50 zero
 obtain ⟨M,w⟩:=udI.ground (U:=V) (D:=D) (P:=A) (S:=C)
  (r:=r) (t:=t) (u:=u) (g:=h)
 have news(i:K)(hi:i∈V): ∃l c:ℕ,udI.Ledger.uij D r t u ix l c s ∧2081≤l∧
   c+(C i).natDegree≤ r.natDegree∧l≤ loss∧1479061≤ udI.Ledger.good D A C t i excl50+l:=by
  obtain ⟨l,pay,l0,fee,fit⟩:=ok i (sub hi)
  refine ⟨l,_,pay,l0,(clean i hi).1,fee,fit.trans (Nat.add_le_add_right (Finset.card_le_card ?_) _)⟩
  exact Finset.sdiff_subset_sdiff (clean i hi).2 (Finset.Subset.refl _)
 have main:=e.mass48 a w wide ct ar span cn s B sl ts (fun i hi=>by
  obtain ⟨_,_,_,_,_,fee,fit⟩:=news i hi
  exact fit.trans (Nat.add_le_add_left fee _)) (fun i hi=>by
  obtain ⟨l,c,price,l0,de,_,fit⟩:=news i hi
  exact ⟨l,c,price,l0,de,fit⟩)
 omega
end
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
