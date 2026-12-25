import ProximityPrize.SubmissionBinaryLower.Sphere54Tickets
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Sphere51 (level c1 c2 c3 c4 cap)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5300
set_option Elab.async false
/-- A pencil at the high end of the count range uses a smaller
pairwise allowance. The two inequalities below use the same node budget. -/
def unitShade65 (n m v:ℕ):ℤ:=if 72400 ≤ n+m+v then 489 else 510

def Window63 (H n m v width:ℕ):Prop:=
 (n+m+v≤42000 ∧ width≤35042) ∨
 1000*(H+4*(n+m)+width)≤4534295000+2365*(n+m+v)

namespace Next65
theorem shadeHigh65 (t n m v d r u h i j c w back cut : ℤ)
  (nd : 12*r+18*h+18*i+11*v+5*j+2097166 ≤ 7*t+8*(n+m))
  (ur : u ≤ r) (jl : j ≤ h) (ln : w ≤ n) (dt : d ≤ t)
  (low : 1000000*t+2446384*n+1223102*m-1143624*v-74742*d < 289772000000)
  (hi : 72400 ≤ n+m+v)
  (n0 : 0 ≤ n) (v0 : 0 ≤ v) (h0 : 0 ≤ h) (i0 : 0 ≤ i) (r0 : 0 ≤ r)
  (c0 : 0 ≤ c) (bk : 0≤back) (cu : 0≤cut) :
  330408028000000-1100000000*t-3050000000*n-1420000000*m+
   1329750000*v+7000000*(n+m+v)+8000000000*r+9500000000*h+8400000000*i+
   1100000000*u+8100000000*(1521+w+j) ≤
   820250000*n+20000000*back+1400000000*cut+489*10000000000+
   12000000000*c+2580250000*j := by
  linarith

theorem diag65 (t n m v d r h i j : ℤ)
  (nd : 12*r+18*h+18*i+11*v+5*j+2097166 ≤ 7*t+8*(n+m))
  (jl : j ≤ h) (dt : d ≤ t)
  (low : 1000000*t+2446384*n+1223102*m-1143624*v-74742*d < 289772000000)
  (n0 : 0 ≤ n) (m0 : 0 ≤ m) (v0 : 0 ≤ v) (h0 : 0 ≤ h) (i0 : 0 ≤ i) (r0 : 0 ≤ r) :
  1000*(t+4194300+4*(n+m)+3*(r+h+i)+2*(1521+n+j)) ≤
    4534295000+2365*(n+m+v) := by
  linarith

/-- Separate bounds on the diagonal before counting the Gram rows. -/
theorem joined65 {H n m v width:ℕ} (w:Window63 H n m v width)
 (top:1000*(H+4*(n+m))≤4506878000+2690*(n+m+v)) :
 (n+m+v≤42000 → 1000*(H+4*(n+m)+width)≤4541920000+2690*(n+m+v)) ∧
 (42000<n+m+v → 1000*(H+4*(n+m)+width)≤4534295000+2365*(n+m+v)):=by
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
 (lower:z≤42000 → 1000*x≤4541920000+2690*z)
 (upper:42000<z → 1000*x≤4534295000+2365*z)
 (high:z≤75146) (cnt:y+z≤2097152)
 (shade:s≤510) (endShade:72400≤z → s≤489):
 ∃ (N:ℕ),y≤N ∧
  ∃ (l m e:ℤ) (h k p:ℝ),m≤725000∧s≤516∧2*l+z≤871000 ∧
   (x:ℤ)+s ≤ m+2*1479061+1048575 ∧
   s*10000≤e+7*(z:ℤ) ∧
   Sphere51.level 155100000000000000 l ((e:ℝ)/10000) m h k p N:=by
 have bound:1000*x≤4541920000+2690*z:=by
  by_cases h:z≤42000
  ·exact lower h
  have := upper (by omega)
  omega
 by_cases h6626:z≤6626
 ·refine ⟨2097152,by omega,432187,553556,5100000,531,3667,267198,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2097152 432187 553556 5100000 531 3667 267198:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h13418:z≤13418
 ·refine ⟨2090525,by omega,428791,571827,5053611,530,4288,263849,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2090525 428791 571827 5053611 530 4288 263849:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h20102:z≤20102
 ·refine ⟨2083733,by omega,425449,589807,5006067,531,5274,260599,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2083733 425449 589807 5006067 531 5274 260599:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h26410:z≤26410
 ·refine ⟨2077049,by omega,422295,606775,4959279,532,6245,257576,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2077049 422295 606775 4959279 532 6245 257576:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h32127:z≤32127
 ·refine ⟨2070741,by omega,419436,622154,4915123,533,7171,254874,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2070741 419436 622154 4915123 533 7171 254874:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h37120:z≤37120
 ·refine ⟨2065024,by omega,416940,635585,4875104,534,8028,252547,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2065024 416940 635585 4875104 534 8028 252547:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h41340:z≤41340
 ·refine ⟨2060031,by omega,414830,646937,4840153,536,8972,250603,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2060031 414830 646937 4840153 536 8972 250603:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h42000:z≤42000
 ·refine ⟨2055811,by omega,414500,648713,4810613,472,0,250718,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2055811 414500 648713 4810613 472 0 250718:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 have above:=upper (by omega)
 by_cases h48214:z≤48214
 ·refine ⟨2055151,by omega,411393,642134,4805993,531,8636,247053,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2055151 411393 642134 4805993 531 8636 247053:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h53505:z≤53505
 ·refine ⟨2048937,by omega,408747,654647,4762495,534,9888,244625,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2048937 408747 654647 4762495 534 9888 244625:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h57874:z≤57874
 ·refine ⟨2043646,by omega,406563,664980,4725458,536,10861,242644,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2043646 406563 664980 4725458 536 10861 242644:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h61394:z≤61394
 ·refine ⟨2039277,by omega,404803,673304,4694875,538,11726,241063,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2039277 404803 673304 4694875 538 11726 241063:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h64174:z≤64174
 ·refine ⟨2035757,by omega,403413,679879,4670235,540,12492,239825,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2035757 403413 679879 4670235 540 12492 239825:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h66334:z≤66334
 ·refine ⟨2032977,by omega,402333,684987,4650775,542,13169,238868,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2032977 402333 684987 4650775 542 13169 238868:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h67992:z≤67992
 ·refine ⟨2030817,by omega,401504,688909,4635655,542,13431,238138,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2030817 401504 688909 4635655 542 13431 238138:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h69254:z≤69254
 ·refine ⟨2029159,by omega,400873,691893,4624049,543,13803,237584,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2029159 400873 691893 4624049 543 13803 237584:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h70208:z≤70208
 ·refine ⟨2027897,by omega,400396,694149,4615215,544,14128,237167,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2027897 400396 694149 4615215 544 14128 237167:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h70924:z≤70924
 ·refine ⟨2026943,by omega,400038,695843,4608537,545,14416,236854,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2026943 400038 695843 4608537 545 14416 236854:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h71460:z≤71460
 ·refine ⟨2026227,by omega,399770,697110,4603525,545,14503,236620,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2026227 399770 697110 4603525 545 14503 236620:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h71860:z≤71860
 ·refine ⟨2025691,by omega,399570,698056,4599773,545,14568,236446,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2025691 399570 698056 4599773 545 14568 236446:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h72158:z≤72158
 ·refine ⟨2025291,by omega,399421,698761,4596973,545,14617,236317,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2025291 399421 698761 4596973 545 14617 236317:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h72380:z≤72380
 ·refine ⟨2024993,by omega,399310,699286,4594887,546,14825,236220,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2024993 399310 699286 4594887 546 14825 236220:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h72399:z≤72399
 ·refine ⟨2024771,by omega,399300,699331,4593333,529,11943,236234,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2024771 399300 699331 4593333 529 11943 236234:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 have below:=endShade (by omega)
 refine ⟨2024752,by omega,397927,705807,4383200,411,0,234615,by decide,by omega,by omega,by omega,by omega,?_⟩
 have chk:Check65 2024752 397927 705807 4383200 411 0 234615:=by unfold Check65;decide +kernel
 exact_mod_cast step65 _ _ _ _ _ _ _ chk
end Next65
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
