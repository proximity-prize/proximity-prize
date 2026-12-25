import ProximityPrize.SubmissionBinaryLower.Sphere54Tickets
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Sphere51 (level c1 c2 c3 c4 cap)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5300
set_option Elab.async false
/-- A pencil at the high end of the count range uses a smaller
pairwise allowance. The two inequalities below use the same node budget. -/
def unitShade65 (n m v:ℕ):ℤ:=if 68000 ≤ n+m+v then 489 else 510

def Window63 (H n m v width:ℕ):Prop:=
 (n+m+v≤42000 ∧ width≤32722) ∨
 1000*(H+4*(n+m)+width)≤4531912000+2365*(n+m+v)

namespace Next65
theorem shadeHigh65 (t n m v d r u h i j c w back cut : ℤ)
  (nd : 12*r+18*h+18*i+11*v+5*j+2097166 ≤ 7*t+8*(n+m))
  (ur : u ≤ r) (jl : j ≤ h) (ln : w ≤ n) (dt : d ≤ t)
  (low : 1000000*t+2446384*n+1223102*m-1143624*v-74742*d < 289024000000)
  (hi : 68000 ≤ n+m+v)
  (n0 : 0 ≤ n) (v0 : 0 ≤ v) (h0 : 0 ≤ h) (i0 : 0 ≤ i) (r0 : 0 ≤ r)
  (c0 : 0 ≤ c) (bk : 0≤back) (cu : 0≤cut) :
  330408028000000-1100000000*t-3050000000*n-1420000000*m+
   1329750000*v+7000000*(n+m+v)+8000000000*r+9500000000*h+8400000000*i+
   1100000000*u+8100000000*(1441+w+j) ≤
   820250000*n+20000000*back+1400000000*cut+489*10000000000+
   12000000000*c+2580250000*j := by
  linarith

theorem diag65 (t n m v d r h i j : ℤ)
  (nd : 12*r+18*h+18*i+11*v+5*j+2097166 ≤ 7*t+8*(n+m))
  (jl : j ≤ h) (dt : d ≤ t)
  (low : 1000000*t+2446384*n+1223102*m-1143624*v-74742*d < 289024000000)
  (n0 : 0 ≤ n) (m0 : 0 ≤ m) (v0 : 0 ≤ v) (h0 : 0 ≤ h) (i0 : 0 ≤ i) (r0 : 0 ≤ r) :
  1000*(t+4194300+4*(n+m)+3*(r+h+i)+2*(1441+n+j)) ≤
    4531912000+2365*(n+m+v) := by
  linarith

/-- Separate bounds on the diagonal before counting the Gram rows. -/
theorem joined65 {H n m v width:ℕ} (w:Window63 H n m v width)
 (top:1000*(H+4*(n+m))≤4506314000+2690*(n+m+v)) :
 (n+m+v≤42000 → 1000*(H+4*(n+m)+width)≤4539036000+2690*(n+m+v)) ∧
 (42000<n+m+v → 1000*(H+4*(n+m)+width)≤4531912000+2365*(n+m+v)):=by
 unfold Window63 at w
 constructor <;> intro h <;> omega

private def Check65 (N:ℕ) (d m e a b p:ℤ):Prop:=
 0<d∧0≤e∧0 ≤ m∧0≤a∧0 ≤ b∧(N+2:ℤ)*p≤3*d^2∧
 0≤2*a*10000-e∧0≤(a^2+2*b+p)*10000-2*a*e∧
 0≤2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e)∧
 0 ≤ b^2*10000-2*a*b*e+p*((a^2+2*b+p)*10000-2*a*e)∧
 (N:ℤ)*(m*(m^2+a*m+b)^2)*10000<155100000000000000*
   ((2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e))*d^2-N*e*b^2)
private theorem step65 (N:ℕ) (d m e a b p:ℤ) (h:Check65 N d m e a b p):
 level 155100000000000000 d ((e:ℝ)/10000) m a b p N:=by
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


theorem panel65 {z x y:ℕ} {s:ℤ}
 (lower:z≤42000 → 1000*x≤4539036000+2690*z)
 (upper:42000<z → 1000*x≤4531912000+2365*z)
 (high:z≤71357) (cnt:y+z≤2097152)
 (shade:s≤510) (endShade:68000≤z → s≤489):
 ∃ (N:ℕ),y≤N ∧
  ∃ (l m e:ℤ) (h k p:ℝ),m≤725000∧s≤516∧2*l+z≤871000 ∧
   (x:ℤ)+s ≤ m+2*1479061+1048575 ∧
   s*10000≤e+7*(z:ℤ) ∧
   Sphere51.level 155100000000000000 l ((e:ℝ)/10000) m h k p N:=by
 have bound:1000*x≤4539036000+2690*z:=by
  by_cases h:z≤42000
  ·exact lower h
  have := upper (by omega)
  omega
 by_cases h6848:z≤6848
 ·refine ⟨2097152,by omega,432076,551270,5100000,531,3666,267061,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2097152 432076 551270 5100000 531 3666 267061:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h13888:z≤13888
 ·refine ⟨2090303,by omega,428556,570207,5052057,530,4312,263588,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2090303 428556 570207 5052057 530 4312 263588:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h20826:z≤20826
 ·refine ⟨2083263,by omega,425087,588870,5002777,531,5327,260215,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2083263 425087 588870 5002777 531 5327 260215:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h27374:z≤27374
 ·refine ⟨2076325,by omega,421813,606485,4954211,531,6154,257078,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2076325 421813 606485 4954211 531 6154 257078:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h33300:z≤33300
 ·refine ⟨2069777,by omega,418850,622426,4908375,533,7281,254281,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2069777 418850 622426 4908375 533 7281 254281:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h38460:z≤38460
 ·refine ⟨2063851,by omega,416270,636306,4866893,534,8162,251879,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2063851 416270 636306 4866893 534 8162 251879:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h42000:z≤42000
 ·refine ⟨2058691,by omega,414500,645829,4830773,538,9488,250367,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2058691 414500 645829 4830773 538 9488 250367:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 have above:=upper (by omega)
 by_cases h48514:z≤48514
 ·refine ⟨2055151,by omega,411243,640460,4805993,532,8801,246873,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2055151 411243 640460 4805993 532 8801 246873:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h54070:z≤54070
 ·refine ⟨2048637,by omega,408465,653600,4760395,534,9916,244323,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2048637 408465 653600 4760395 534 9916 244323:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h58660:z≤58660
 ·refine ⟨2043081,by omega,406170,664455,4721503,536,10920,242242,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2043081 406170 664455 4721503 536 10920 242242:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h62356:z≤62356
 ·refine ⟨2038491,by omega,404322,673196,4689373,538,11811,240584,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2038491 404322 673196 4689373 538 11811 240584:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h65268:z≤65268
 ·refine ⟨2034795,by omega,402866,680083,4663501,540,12597,239288,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2034795 402866 680083 4663501 540 12597 239288:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h67525:z≤67525
 ·refine ⟨2031883,by omega,401737,685421,4643117,542,13290,238289,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2031883 401737 685421 4643117 542 13290 238289:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h67999:z≤67999
 ·refine ⟨2029626,by omega,401500,686542,4627318,546,14292,238273,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2029626 401500 686542 4627318 546 14292 238273:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 have below:=endShade (by omega)
 refine ⟨2029152,by omega,399821,694463,4414000,599,28128,236340,by decide,by omega,by omega,by omega,by omega,?_⟩
 have chk:Check65 2029152 399821 694463 4414000 599 28128 236340:=by unfold Check65;decide +kernel
 exact_mod_cast step65 _ _ _ _ _ _ _ chk
end Next65
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
