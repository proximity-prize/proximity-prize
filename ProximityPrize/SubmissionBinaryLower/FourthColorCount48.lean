import ProximityPrize.SubmissionBinaryLower.FourthPoleTaper48
import ProximityPrize.SubmissionBinaryLower.UnitDiagonal72
import ProximityPrize.SubmissionBinaryLower.TJoin60
set_option Elab.async false
set_option linter.all false
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open umd (level c1 c2 c3 c4 cap)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5300

/-- A pencil at the high end of the count range uses a smaller
pairwise allowance. The two inequalities below use the same node budget. -/
def uwJ (n m v:ℕ):ℤ:=if 113250 ≤ n+m+v then 499 else if 113240 ≤ n+m+v then 500 else if 105900≤n+m+v then 500 else if 42000<n+m+v then 504 else 515

def uz2 (H n m v width:ℕ):Prop:=
 (n+m+v≤42000 ∧ (width≤40000 ∨
   1000*(H+4*(n+m)+width)≤4562400000+2680*(n+m+v))) ∨
 1000*(H+4*(n+m)+width)≤4558400000+2341*(n+m+v)

/-- The short branch keeps its smaller count budget. The larger budget
    applies only to the residual branch with more than 42000 bad sites. -/
def uColorLimit (z:ℕ):ℕ:=if z≤42000 then 187000000000000000 else 208000000000000000

namespace u9h
/-- The short estimate charges a large zero count against the height.
Keep this saving when the width exceeds the separate cutoff. -/
theorem uCRX {wf n m v r t i j:ℕ}
 (short:1000*((wf:ℤ)-5242874)+1278*(2*(n:ℤ)+(m:ℤ))≤318431000+1210*(v:ℤ))
 (few:n+m≤20272) (third:n+m+v≤24100) (loss:j≤t)
 (budget:147*r+187*t+90*n+183*i≤1640000):
 uz2 (wf-1048574) n m v (3*(r+t+i)+2*(2481+n+j)):=by
 left
 refine ⟨by omega,?_⟩
 have width:187*(3*(r+t+i)+2*(2481+n+j))+76*n≤9127894:=by omega
 clear budget loss
 omega

theorem uDK1 (t n m v d r u h i j c w back cut : ℤ)
  (nd : 12*r+18*h+18*i+11*v+5*j+2097166 ≤ 7*t+8*(n+m))
  (ur : u ≤ r) (jl : j ≤ h) (ln : w ≤ n) (dt : d ≤ t)
  (low : 1000000*t+2460846*n+1230349*m-1146553*v-75293*d < 297055000000)
  (hi : 113240 ≤ n+m+v)
  (n0 : 0 ≤ n) (v0 : 0 ≤ v) (h0 : 0 ≤ h) (i0 : 0 ≤ i) (r0 : 0 ≤ r)
  (c0 : 0 ≤ c) (bk : 0≤back) (cu : 0≤cut) :
  330408028000000-1100000000*t-3050000000*n-1420000000*m+
   1329750000*v+7000000*(n+m+v)+8000000000*r+9500000000*h+8400000000*i+
   1100000000*u+8100000000*(2481+w+j) ≤
   820250000*n+20000000*back+1400000000*cut+
   (if 113250≤n+m+v then 499 else 500)*10000000000+
   12000000000*c+2580250000*j := by
  split <;> linarith

theorem diag65 (t n m v d r h i j : ℤ)
  (nd : 12*r+18*h+18*i+11*v+5*j+2097166 ≤ 7*t+8*(n+m))
  (jl : j ≤ h) (dt : d ≤ t)
  (low : 1000000*t+2460846*n+1230349*m-1146553*v-75293*d < 297055000000)
  (n0 : 0 ≤ n) (m0 : 0 ≤ m) (v0 : 0 ≤ v) (h0 : 0 ≤ h) (i0 : 0 ≤ i) (r0 : 0 ≤ r) :
  1000*(t+4194300+4*(n+m)+3*(r+h+i)+2*(2481+n+j)) ≤
    4558400000+2341*(n+m+v) := by
  linarith

/-- Separate bounds on the diagonal before counting the Gram rows. -/
theorem uCRD {H n m v width:ℕ} (w:uz2 H n m v width)
 (top:1000*(H+4*(n+m))≤4515000000+2680*(n+m+v)) :
 (n+m+v≤42000 → 1000*(H+4*(n+m)+width)≤4562400000+2680*(n+m+v)) ∧
 (42000<n+m+v → 1000*(H+4*(n+m)+width)≤4558400000+2341*(n+m+v)):=by
 unfold uz2 at w
 constructor <;> intro h <;> omega

/-- The high-fit rows have negative pairwise Gram entries at these cutoffs. -/
private def uFit48 (z:ℕ):ℕ:=if 98000≤z then 1477360 else if z≤42000 then 1477517 else 1477461

private def uik (B N:ℕ) (d m e a b p:ℤ):Prop:=
 0<d∧0≤e∧0 ≤ m∧0≤a∧0 ≤ b∧(N+2:ℤ)*p≤3*d^2∧
 0≤2*a*10000-e∧0≤(a^2+2*b+p)*10000-2*a*e∧
 0≤2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e)∧
 0 ≤ b^2*10000-2*a*b*e+p*((a^2+2*b+p)*10000-2*a*e)∧
 (N:ℤ)*(m*(m^2+a*m+b)^2)*10000<(B:ℤ)*
   ((2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e))*d^2-N*e*b^2)
private theorem step65 {B:ℕ} (N:ℕ) (d m e a b p:ℤ) (h:uik B N d m e a b p):
 level B d ((e:ℝ)/10000) m a b p N:=by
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
 (lower:z≤42000 → 1000*x≤4562400000+2680*z)
 (upper:42000<z → 1000*x≤4558400000+2341*z)
 (high:z≤115347) (cnt:y+z≤2097152)
 (shade:s≤515) (mid:42000<z → s≤504)
 (band78:105900≤z → s≤500) (late:113240≤z → s≤500) (endShade:113250≤z → s≤499):
 ∃ (N:ℕ),y≤N ∧
  ∃ (l m e:ℤ) (h k p:ℝ),m≤824000∧s≤516 ∧
   10000000000*l≤10423369728000000-4970250000*z-4100000000*uFit48 z ∧
   10000*((x:ℤ)+s)≤10000*(m+2*1479061+1048575)+7*z ∧
   s*10000≤e+7*(z:ℤ) ∧
   umd.level (uColorLimit z-1720000) l ((e:ℝ)/10000) m h k p N:=by
 by_cases b1945:z≤1945
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2097152,by omega,435588,561431,5150000,533,3204,271420,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2097152 435588 561431 5150000 533 3204 271420:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b4054:z≤4054
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2095206,by omega,434540,567082,5136378,532,3391,270366,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2095206 434540 567082 5136378 532 3391 270366:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b6315:z≤6315
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2093097,by omega,433416,573140,5121615,532,3601,269241,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2093097 433416 573140 5121615 532 3601 269241:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b8709:z≤8709
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2090836,by omega,432226,579554,5105788,532,3836,268054,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2090836 432226 579554 5105788 532 3836 268054:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b11210:z≤11210
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2088442,by omega,430983,586255,5089030,532,4095,266820,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2088442 430983 586255 5089030 532 4095 266820:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b13788:z≤13788
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2085941,by omega,429702,593162,5071523,532,4378,265554,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2085941 429702 593162 5071523 532 4378 265554:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b16405:z≤16405
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2083363,by omega,428401,600174,5053477,532,4681,264275,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2083363 428401 600174 5053477 532 4681 264275:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b19023:z≤19023
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2080746,by omega,427100,607189,5035158,532,5003,263003,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2080746 427100 607189 5035158 532 5003 263003:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b21600:z≤21600
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2078128,by omega,425819,614093,5016832,532,5339,261757,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2078128 425819 614093 5016832 532 5339 261757:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b24097:z≤24097
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2075551,by omega,424578,620783,4998793,532,5683,260556,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2075551 424578 620783 4998793 532 5683 260556:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b26481:z≤26481
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2073054,by omega,423393,627171,4981314,532,6029,259416,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2073054 423393 627171 4981314 532 6029 259416:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b28724:z≤28724
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2070670,by omega,422278,633180,4964626,533,6371,258349,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2070670 422278 633180 4964626 533 6371 258349:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b30806:z≤30806
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2068427,by omega,421243,638758,4948925,534,6702,257362,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2068427 421243 638758 4948925 534 6702 257362:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b32714:z≤32714
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2066345,by omega,420295,643870,4934351,533,7020,256464,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2066345 420295 643870 4934351 533 7020 256464:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b34440:z≤34440
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2064437,by omega,419437,648495,4920995,534,7319,255654,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2064437 419437 648495 4920995 534 7319 255654:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b35988:z≤35988
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2062711,by omega,418668,652642,4908913,535,7595,254930,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2062711 418668 652642 4908913 535 7595 254930:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b37360:z≤37360
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2061163,by omega,417986,656318,4898077,535,7849,254291,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2061163 417986 656318 4898077 535 7849 254291:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b38566:z≤38566
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2059791,by omega,417386,659549,4888473,535,8078,253730,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2059791 417386 659549 4888473 535 8078 253730:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b39619:z≤39619
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2058585,by omega,416863,662370,4880031,536,8282,253243,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2058585 416863 662370 4880031 536 8282 253243:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b40532:z≤40532
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2057532,by omega,416409,664817,4872660,536,8463,252821,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2057532 416409 664817 4872660 536 8463 252821:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b41319:z≤41319
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2056619,by omega,416018,666925,4866269,536,8622,252459,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2056619 416018 666925 4866269 536 8622 252459:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b41994:z≤41994
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2055832,by omega,415682,668733,4860760,537,8760,252148,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2055832 415682 668733 4860760 537 8760 252148:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b42000:z≤42000
 ·have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2055157,by omega,415679,668749,4856035,538,9089,252227,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2055157 415679 668749 4856035 538 9089 252227:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b58212:z≤58212
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477461:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2055151,by omega,407645,688452,4745993,531,9696,242572,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 2055151 407645 688452 4745993 531 9696 242572:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b71662:z≤71662
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477461:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2038939,by omega,400960,719927,4632509,538,12737,236547,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 2038939 400960 719927 4632509 538 12737 236547:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b82062:z≤82062
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477461:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2025489,by omega,395791,744264,4538359,545,15652,232018,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 2025489 395791 744264 4538359 545 15652 232018:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b89691:z≤89691
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477461:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2015089,by omega,391999,762117,4465559,552,18163,228768,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 2015089 391999 762117 4465559 552 18163 228768:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b95085:z≤95085
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477461:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2007460,by omega,389318,774739,4412156,558,20155,226507,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 2007460 389318 774739 4412156 558 20155 226507:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b97999:z≤97999
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477461:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2002066,by omega,387870,781557,4374398,565,22019,225431,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 2002066 387870 781557 4374398 565 22019 225431:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b100834:z≤100834
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs <;> omega
  refine ⟨1999152,by omega,386502,788191,4354000,566,22493,224170,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 1999152 386502 788191 4354000 566 22493 224170:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b102740:z≤102740
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs <;> omega
  refine ⟨1996317,by omega,385555,792651,4334155,569,23324,223390,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 1996317 385555 792651 4334155 569 23324 223390:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b104011:z≤104011
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs <;> omega
  refine ⟨1994411,by omega,384923,795625,4320813,571,23892,222871,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 1994411 384923 795625 4320813 571 23892 222871:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b104854:z≤104854
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs <;> omega
  refine ⟨1993140,by omega,384504,797598,4311916,572,24277,222528,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 1993140 384504 797598 4311916 572 24277 222528:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b105409:z≤105409
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs <;> omega
  refine ⟨1992297,by omega,384228,798897,4306015,573,24535,222302,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 1992297 384228 798897 4306015 573 24535 222302:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b105776:z≤105776
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs <;> omega
  refine ⟨1991742,by omega,384046,799755,4302130,573,24706,222154,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 1991742 384046 799755 4302130 573 24706 222154:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b105899:z≤105899
 ·have hs:s≤504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs <;> omega
  refine ⟨1991375,by omega,383984,800043,4299561,574,24876,222123,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 1991375 383984 800043 4299561 574 24876 222123:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b109158:z≤109158
 ·have hs:s≤500:=band78 (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs <;> omega
  refine ⟨1991252,by omega,382365,807668,4258700,579,26442,220267,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 1991252 382365 807668 4258700 579 26442 220267:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b111255:z≤111255
 ·have hs:s≤500:=band78 (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs <;> omega
  refine ⟨1987993,by omega,381322,812575,4235887,583,27506,219426,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 1987993 381322 812575 4235887 583 27506 219426:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b112594:z≤112594
 ·have hs:s≤500:=band78 (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs <;> omega
  refine ⟨1985896,by omega,380657,815708,4221208,585,28207,218893,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 1985896 380657 815708 4221208 585 28207 218893:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b113239:z≤113239
 ·have hs:s≤500:=band78 (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs <;> omega
  refine ⟨1984557,by omega,380336,817217,4211835,587,28768,218671,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 1984557 380336 817217 4211835 587 28768 218671:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b113249:z≤113249
 ·have hs:s≤500:=late (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs <;> omega
  refine ⟨1983912,by omega,380331,817240,4207320,589,29199,218736,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 1983912 380331 817240 4207320 589 29199 218736:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b114598:z≤114598
 ·have hs:s≤499:=endShade (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs <;> omega
  refine ⟨1983902,by omega,379661,820397,4197250,589,29316,217967,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 1983902 379661 820397 4197250 589 29316 217967:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b115347:z≤115347
 ·have hs:s≤499:=endShade (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs <;> omega
  refine ⟨1982553,by omega,379289,822150,4187807,590,29840,217689,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 1982553 379289 822150 4187807 590 29840 217689:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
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
noncomputable def gramBand78 (D:ubN):ℤ:=if 105900≤D.n0+D.n1+D.n3 then 500 else 504
def uij (D:ubN) (r t u:K[X]) (ix loss c:ℕ) (s:ℤ):Prop:=
 330408028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*(D.n0:ℤ)-1420000000*(D.n1:ℤ)+
  1329750000*(D.n3:ℤ)+
  7000000*((D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
  8000000000*(r.natDegree:ℤ)+9500000000*(t.natDegree:ℤ)+8400000000*(ix:ℤ)+1100000000*(u.natDegree:ℤ)+
  8100000000*(loss:ℤ)≤820250000*(D.n0:ℤ)+20000000*(back49 D r t u:ℤ)+1400000000*(tCut50 D t:ℤ)+s*10000000000+12000000000*(c:ℤ)+2580250000*(ucL D t:ℤ)+1000*boostPivot79 D r t u ix
variable {s:ℤ} (ct:ChartNative47 D) (ok:∀j∈U,∃l c:ℕ,
  uij D r t u ix l c s ∧2481≤l∧
  c+(S j).natDegree≤ r.natDegree∧1479061≤ good D P S t j C+l)
variable (fm:∀j∈U,1479061≤ good D P S t j C+loss)
variable (cn:C.card=D.n0)
include a w ct ok fm cn
theorem uAeO (j:K) (hj:j∈U):
  b.bill M j+8100000000*(max 0 ((good D P S t j C:ℤ)+2481-1479061)) ≤
   s*10000000000-7000000*(bad D:ℤ)+1000*boostPivot79 D r t u ix:=by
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
theorem side48 (shade:s=uwJ D.n0 D.n1 D.n3) (cap:∀i,D.k i≤3) (loC:∀i∈C,D.k i=0) (j:K) (hj:j∈U)
  (k:K) (hk:k∈U) (ne:j≠k):
  gram (b.sites M) (b.row76 (choosePivot79 D r t u ix)) j k≤ 10000*(s*10000000000-7000000*(bad D:ℤ)) ∧
  (u9h.uFit48 (bad D)<good D P S t j C→u9h.uFit48 (bad D)<good D P S t k C →
   gram (b.sites M) (b.row76 (choosePivot79 D r t u ix)) j k ≤ -100000000000000):=by
 have jp:=b.uAeO a w ct ok fm cn j hj
 have kp:=b.uAeO a w ct ok fm cn k hk
 have pair:=b.pair a w j hj k hk ne
 have sv:bad D≤42000→s=515:=by
  intro h;rw[shade];unfold uwJ;unfold bad at h;split_ifs <;> omega
 have ad:=b.adjustPivot79 a w ct cap loC cn j hj k hk s sv jp kp
 unfold bill width at jp kp ad
 unfold width at pair
 rw[gs] at ad
 constructor
 ·split at ad <;> omega
 intro hj hk
 have su:s≤515:=by rw[shade];unfold uwJ;split_ifs<;>decide
 have mid:42000<bad D→s≤504:=by
  intro e
  rw[shade]
  unfold uwJ
  unfold bad at e
  split_ifs <;> omega
 unfold u9h.uFit48 at hj hk
 split_ifs at hj hk ad <;> omega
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
 ∃ (l m e:ℤ) (h k p:ℝ),m≤824000∧s≤516∧2*l+(bad D:ℤ)≤871000 ∧
  (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+s≤ m+2*1479061+1048575 ∧
  s*10000≤e*10000+7*(bad D:ℤ) ∧
  umd.level B l e m h k p N
include a b w
theorem mass51 (cap:∀i,D.k i≤3) (loC:∀i∈C,D.k i=0) (cl:C.card≤D.n0) (wide:2481≤loss) (ct:ChartNative47 D) (s:ℤ) (B:ℕ)
  (qt:uAWb D (3*(r.natDegree+t.natDegree+ix)+2*loss) s B)
  (fm:∀j∈U,1479061≤good D P S t j C+loss)
  (ok:rate D r t u ix loss s C.card) :
  U.card≤B+8241:=by
 obtain ⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=qt
 let V:=U.filter fun j=>good D P S t j C≤1480000
 let W:=U.filter fun j=>¬good D P S t j C≤1480000
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U):gram (b.sites M) (b.row76 (choose76 D r t u ix C.card 8)) j j≤ m*100000000000000:=by
  have jp:=b.fee_bound a w ct ok fm j hj
  have js:1479061≤good D P S t j C+loss:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  unfold bill width at jp
  unfold heightH cover at er
  have ad:=b.adjust76 a w ct cap loC cl j hj j hj 8 (by decide)
  rw[if_pos (show (8:ℤ)=8 from rfl)] at ad
  rw[gs] at ad
  clear * - ad jp js er sd tl wide
  split at ad <;> omega
 have edge:=b.side a w ct ok fm cap loC cl wide
 have hi:W.card≤8241:=by
  apply u3i.high W (b.sites M) (b.row76 (choose76 D r t u ix C.card 8))
  ·intro i hi
   exact le_trans (up i (Finset.mem_filter.mp hi).1) (by clear * - ml; omega)
  intro i hi j hj ne
  obtain ⟨im,ip⟩:=Finset.mem_filter.mp hi
  obtain ⟨jm,jp⟩:=Finset.mem_filter.mp hj
  exact (edge i im j jm ne).2 sl (not_le.mp ip) (not_le.mp jp)
 have lo:V.card≤B:=by
  apply umd.scale V _ (b.row76 (choose76 D r t u ix C.card 8)) _ (b.sub w) bound (l*100000000000000) (e*100000000000000)
    (m*100000000000000) B (a:=h) (b:=k) (p:=p)
  ·simpa only [Int.cast_mul,Int.cast_ofNat,mul_div_cancel_right₀ _ (by norm_num:(100000000000000:ℝ)≠0)] using lv
  ·intro i hi
   rw[b.diag76 a]
   have bd:=b.diag i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
   clear * - bd dl
   omega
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
  (ok:udI.Ledger.rate D 1 1 1 0 loss s C.card) (cl:C.card≤D.n0) (wide:2481≤loss) :
  U.card≤ B+8241:=by
 have a:=udI.scalar inj deg graph (loss:=loss) (fun y hy=>(fits y hy).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
 obtain ⟨e⟩:=a.ledger ct cap (udI.ready_zero ct) C loC
 obtain ⟨M,w⟩:=udI.ground (U:=U) (D:=D) (P:=P) (S:=fun _=>1)
  (r:=1) (t:=1) (u:=1) (g:=1)
 exact e.mass51 a w cap loC cl wide ct s B (by simpa only [natDegree_one,zero_add,mul_zero] using qt)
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
  ∃ (l m e:ℤ) (h k p:ℝ),m≤824000∧uwJ D.n0 D.n1 D.n3≤516 ∧
   10000000000*l≤10423369728000000-4970250000*(bad D:ℤ)-4100000000*(u9h.uFit48 (bad D):ℤ) ∧
   10000*((H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+uwJ D.n0 D.n1 D.n3)≤
     10000*(m+2*1479061+1048575)+7*(bad D:ℤ) ∧
   uwJ D.n0 D.n1 D.n3*10000≤e+7*(bad D:ℤ) ∧
   umd.level (uColorLimit (bad D)-1720000) l ((e:ℝ)/10000) m h k p N:=by
 have top:=ar.ok.2
 have ex:=bad_cap ar
 have rg:(targets D).card+bad D≤2097152:=by
  have u:(targets D).card≤(regular D).card:=Finset.card_image_le
  have v:=sumsR D
  unfold bad
  omega
 obtain ⟨low,hi⟩:=u9h.uCRD bound (by omega)
 have su:uwJ D.n0 D.n1 D.n3≤515:=by unfold uwJ;split_ifs<;>decide
 have edge:113250≤D.n0+D.n1+D.n3 → uwJ D.n0 D.n1 D.n3≤499:=by
  intro h;unfold uwJ;rw[if_pos h]
 have band78:105900≤D.n0+D.n1+D.n3 → uwJ D.n0 D.n1 D.n3≤500:=by
  intro h;unfold uwJ;split_ifs<;>omega
 have late:113240≤D.n0+D.n1+D.n3 → uwJ D.n0 D.n1 D.n3≤500:=by
  intro h;unfold uwJ;split_ifs<;>omega
 have mid:42000<D.n0+D.n1+D.n3 → uwJ D.n0 D.n1 D.n3≤504:=by
  intro h;unfold uwJ;split_ifs<;>omega
 obtain ⟨N,u,l,m,e,a,b,p,ml,sl,dl,tl,el,lv⟩:=
  u9h.uCeq low hi (by unfold bad at ex;omega) rg su mid band78 late edge
 refine ⟨N,u,l,m,e,a,b,p,ml,sl,dl,?_,el,lv⟩
 push_cast at tl
 exact tl

/-- Keep the exact diagonal charge on each regular site. -/
private theorem diagonal48 (j:K) (hj:j∈U) (fit:good D P S t j C≤u9h.uFit48 (bad D)) :
  10423369728000000-4970250000*(bad D:ℤ)-4100000000*(u9h.uFit48 (bad D):ℤ)≤
   gram (targets D) b.row j j:=by
 have sz:=sumsR D
 have g:=Finset.sum_le_sum (s:=regular D) fun i hi=>(b.mark i hi).2.2 j hj
 have hits:(∑i∈regular D,kept50 D P S t j C i)≤good D P S t j C:=by
  rw[←fits_sum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
 have hits':(∑i∈regular D,(kept50 D P S t j C i:ℤ))≤(u9h.uFit48 (bad D):ℤ):=by
  exact_mod_cast hits.trans fit
 rw[Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum] at g
 unfold gram targets
 rw[Finset.sum_image (target_inj D).injOn,bad]
 change _≤∑i∈regular D,(b.d (some (x i))).value j [y D i]*(b.d (some (x i))).value j [y D i]
 unfold bad at hits'
 omega
include a b w
theorem mass48 (wide:2481≤loss) (cap:∀i,D.k i≤3) (loC:∀i∈C,D.k i=0) (ct:ChartNative47 D) (ar:Area D)
  (span:uz2 (H D) D.n0 D.n1 D.n3 (3*(r.natDegree+t.natDegree+ix)+2*loss))
  (cn:C.card=D.n0) (s:ℤ) (B:ℕ) (hs:s=uwJ D.n0 D.n1 D.n3) (hb:B=uColorLimit (bad D)-890000)
  (fm:∀j∈U,1479061≤ good D P S t j C+loss)
  (ok:∀j∈U,∃l c:ℕ,
  uij D r t u ix l c s ∧2481≤l∧
  c+(S j).natDegree≤ r.natDegree∧1479061≤ good D P S t j C+l):
  U.card≤ B+7651:=by
 subst s B
 obtain ⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=uDBK ar (span)
 let V:=U.filter fun j=>good D P S t j C≤u9h.uFit48 (bad D)
 let W:=U.filter fun j=>¬good D P S t j C≤u9h.uFit48 (bad D)
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U):gram (b.sites M) (b.row76 (choosePivot79 D r t u ix)) j j≤ m*100000000000000:=by
  have jp:=b.uAeO a w ct ok fm cn j hj
  have js:1479061≤good D P S t j C+loss:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  have sv:bad D≤42000→uwJ D.n0 D.n1 D.n3=515:=by
   intro h;unfold uwJ;unfold bad at h;split_ifs <;> omega
  have ad:=b.adjustPivot79 a w ct cap loC cn j hj j hj _ sv jp jp
  unfold bill width at jp ad
  unfold heightH cover at er
  rw[gs] at ad
  clear * - ad jp js er sd tl wide
  have x:=le_max_left (0:ℤ) (good D P S t j C-1476580)
  rw[show (good D P S t j C:ℤ)+2481-1479061=good D P S t j C-1476580 by ring] at jp
  push_cast at tl jp ad
  split at ad <;> linarith
 have edge:=b.side48 a w ct ok fm cn rfl cap loC
 have sc (i j:K):
   gram (b.sites M) (fun k a=>10*(b.row76 (choosePivot79 D r t u ix)) k a) i j=100*gram (b.sites M) (b.row76 (choosePivot79 D r t u ix)) i j:=by
  unfold gram
  rw[Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _=>by ring
 have hi:W.card≤824001:=by
  apply u3i.high W (b.sites M) (fun k a=>10*(b.row76 (choosePivot79 D r t u ix)) k a)
  ·intro i hi
   rw[sc]
   have h:=up i (Finset.mem_filter.mp hi).1
   clear * - h ml
   omega
  intro i hi j hj ne
  rw[sc]
  obtain ⟨im,ip⟩:=Finset.mem_filter.mp hi
  obtain ⟨jm,jp⟩:=Finset.mem_filter.mp hj
  have h:=(edge i im j jm ne).2 (not_le.mp ip) (not_le.mp jp)
  omega
 have lo:V.card≤uColorLimit (bad D)-1720000:=by
  apply umd.scale V _ (b.row76 (choosePivot79 D r t u ix)) _ (b.sub w) bound (l*100000000000000) (e*10000000000)
    (m*100000000000000) (uColorLimit (bad D)-1720000) (a:=h) (b:=k) (p:=p)
  ·push_cast
   rw[show (e:ℝ)*10000000000/100000000000000=(e:ℝ)/10000 by ring]
   simpa only[mul_div_cancel_right₀ _ (by norm_num:(100000000000000:ℝ)≠0)] using lv
  ·intro i hi
   rw[b.diag76 a]
   have bd:=b.diagonal48 i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
   clear * - bd dl
   omega
  ·exact fun i hi=>up i (Finset.mem_filter.mp hi).1
  intro i hi j hj ne
  exact le_trans (edge i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1 (by clear * - el; omega)
 have budgetPos:1720000≤uColorLimit (bad D):=by unfold uColorLimit;split_ifs <;> decide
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
theorem uDK2 (wide:2481≤loss) (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (ar:Area D)
  (p:ugW D U P S r t u ix loss)
  (tp:uh7 D t) (res50:∀n:ugW.Normal D t,u3g D t n.G)
  (pair:∀i∈U,∀j∈U,i≠j→ IsCoprime t (P i*S j+P j*S i))
  (small:t.natDegree+ix≤10000)
  (span:uz2 (H D) D.n0 D.n1 D.n3 (3*(r.natDegree+t.natDegree+ix)+2*loss))
  (ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
  (hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F)
  (s:ℤ) (B:ℕ) (sl:s=uwJ D.n0 D.n1 D.n3) (ts:B=uColorLimit (udI.Ledger.bad D)-890000)
  (excl50:Finset I) (cn:excl50.card=D.n0) (zero:∀i∈excl50,D.k i=0)
  (ok:∀i∈U,∃l:ℕ,udI.Ledger.uij D r t u ix l
   (EuclideanDomain.gcd (S i) (P i)).natDegree s ∧
   2481≤l∧l≤ loss∧1479061≤((uff D (P i) (S i*t) t)\excl50).card+l):
  U.card≤ B+47651:=by
 obtain ⟨V,sub,sz,A,C,h,a,_,clean⟩:=uBAG ct tp res50 p pair
 obtain ⟨e⟩:=a.ledger ct cap (udI.uAhO ct (by omega) ha hb) excl50 zero
 obtain ⟨M,w⟩:=udI.ground (U:=V) (D:=D) (P:=A) (S:=C)
  (r:=r) (t:=t) (u:=u) (g:=h)
 have news(i:K)(hi:i∈V): ∃l c:ℕ,udI.Ledger.uij D r t u ix l c s ∧2481≤l∧
   c+(C i).natDegree≤ r.natDegree∧l≤ loss∧1479061≤ udI.Ledger.good D A C t i excl50+l:=by
  obtain ⟨l,pay,l0,fee,fit⟩:=ok i (sub hi)
  refine ⟨l,_,pay,l0,(clean i hi).1,fee,fit.trans (Nat.add_le_add_right (Finset.card_le_card ?_) _)⟩
  exact Finset.sdiff_subset_sdiff (clean i hi).2 (Finset.Subset.refl _)
 have main:=e.mass48 a w wide cap zero ct ar span cn s B sl ts (fun i hi=>by
  obtain ⟨_,_,_,_,_,fee,fit⟩:=news i hi
  exact fit.trans (Nat.add_le_add_left fee _)) (fun i hi=>by
  obtain ⟨l,c,price,l0,de,_,fit⟩:=news i hi
  exact ⟨l,c,price,l0,de,fit⟩)
 omega
