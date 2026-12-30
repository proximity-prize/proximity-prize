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
def uwJ (n m v:ℕ):ℤ:=if 42000<n+m+v then 500 else 515
def uz2 (H n m v width:ℕ):Prop:=
 (n+m+v<=42000 /\ (width<=40000 \/
   1000*(H+4*(n+m)+width)<=4556625000+2680*(n+m+v))) \/
 1000*(H+4*(n+m)+width)<=4556625000+2341*(n+m+v)
def uColorLimit (z:ℕ):ℕ:=if z<=42000 then 187000000000000000 else 207997000000000000
namespace u9h
theorem uDK1 (t n m v d r u h i j c w back cut : ℤ)
  (nd : 12*r+18*h+18*i+11*v+5*j+2097166 <= 7*t+8*(n+m))
  (ur : u <= r) (jl : j <= h) (ln : w <= n) (dt : d <= t)
  (low : 1000000*t+2460846*n+1230349*m-1146553*v-75293*d < 296514000000)
  (hi : 110000 <= n+m+v)
  (n0 : 0 <= n) (v0 : 0 <= v) (h0 : 0 <= h) (i0 : 0 <= i) (r0 : 0 <= r)
  (c0 : 0 <= c) (bk : 0<=back) (cu : 0<=cut) :
  330408028000000-1100000000*t-3050000000*n-1420000000*m+
   1329750000*v+7000000*(n+m+v)+8000000000*r+9500000000*h+8400000000*i+
   1100000000*u+8100000000*(2401+w+j) <=
   820250000*n+20000000*back+1400000000*cut+
   (if 110000<=n+m+v then 500 else 503)*10000000000+
   12000000000*c+2580250000*j := by
  split <;> linarith
theorem diag65 (t n m v d r h i j : ℤ)
  (nd : 12*r+18*h+18*i+11*v+5*j+2097166 <= 7*t+8*(n+m))
  (jl : j <= h) (dt : d <= t)
  (low : 1000000*t+2460846*n+1230349*m-1146553*v-75293*d < 296514000000)
  (n0 : 0 <= n) (m0 : 0 <= m) (v0 : 0 <= v) (h0 : 0 <= h) (i0 : 0 <= i) (r0 : 0 <= r) :
  1000*(t+4194300+4*(n+m)+3*(r+h+i)+2*(2401+n+j)) <=
    4556625000+2341*(n+m+v) := by
  linarith
theorem uCRD {H n m v width:ℕ} (w:uz2 H n m v width)
 (top:1000*(H+4*(n+m))<=4515000000+2680*(n+m+v)) :
 (n+m+v<=42000 -> 1000*(H+4*(n+m)+width)<=4556625000+2680*(n+m+v)) /\
 (42000<n+m+v -> 1000*(H+4*(n+m)+width)<=4556625000+2341*(n+m+v)):=by
 unfold uz2 at w
 constructor <;> intro h <;> omega
private def uFit48 (z:ℕ):ℕ:=if 98000<=z then 1477360 else if z<=42000 then 1477517 else 1477461
private def uik (B N:ℕ) (d m e a b p:ℤ):Prop:=
 0<d/\0<=e/\0 <= m/\0<=a/\0 <= b/\(N+2:ℤ)*p<=3*d^2/\
 0<=2*a*10000-e/\0<=(a^2+2*b+p)*10000-2*a*e/\
 0<=2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e)/\
 0 <= b^2*10000-2*a*b*e+p*((a^2+2*b+p)*10000-2*a*e)/\
 (N:ℤ)*(m*(m^2+a*m+b)^2)*10000<(B:ℤ)*
   ((2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e))*d^2-N*e*b^2)
private theorem step65 {B:ℕ} (N:ℕ) (d m e a b p:ℤ) (h:uik B N d m e a b p):
 level B d ((e:ℝ)/10000) m a b p N:=by
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩:=h
 unfold level cap c1 c2 c3 c4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact_mod_cast h0
 .exact div_nonneg (by exact_mod_cast h1) (by norm_num)
 .exact_mod_cast h2
 .exact_mod_cast h3
 .exact_mod_cast h4
 .exact_mod_cast h5
 .have hc:=Int.cast_nonneg (R:=ℝ) h6
  push_cast at hc
  linarith only[hc]
 .have hc:=Int.cast_nonneg (R:=ℝ) h7
  push_cast at hc
  linarith only[hc]
 .have hc:=Int.cast_nonneg (R:=ℝ) h8
  push_cast at hc
  linarith only[hc]
 .have hc:=Int.cast_nonneg (R:=ℝ) h9
  push_cast at hc
  linarith only[hc]
 .have hc:=(Int.cast_lt (R:=ℝ)).mpr h10
  push_cast at hc
  norm_num
  linarith only[hc]
theorem uCeq {z x y:ℕ} {s:ℤ}
 (lower:z<=42000 -> 1000*x<=4556625000+2680*z)
 (upper:42000<z -> 1000*x<=4556625000+2341*z)
 (high:z<=112229) (cnt:y+z<=2097152)
 (shade:s<=515) (mid:42000<z -> s<=500)
 (late:110000<=z -> s<=503) (endShade:110000<=z -> s<=500):
 ∃ (N:ℕ),y<=N /\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=814000/\s<=516 /\
   10000000000*l<=10423369728000000-4970250000*z-4100000000*uFit48 z /\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z /\
   s*10000<=e+7*(z:ℤ) /\
   umd.level (uColorLimit z-1700000) l ((e:ℝ)/10000) m h k p N:=by
 by_cases b1312:z<=1312
 .have hx:=lower (by omega)
  have hs:s<=515:=shade
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2097152,by omega,435902,553959,5150000,530,3114,271812,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2097152 435902 553959 5150000 530 3114 271812:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=186999999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b2625:z<=2625
 .have hx:=lower (by omega)
  have hs:s<=515:=shade
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2095839,by omega,435250,557477,5140809,530,3278,271169,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2095839 435250 557477 5140809 530 3278 271169:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=186999999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b3938:z<=3938
 .have hx:=lower (by omega)
  have hs:s<=515:=shade
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2094526,by omega,434597,560995,5131618,530,3441,270525,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2094526 434597 560995 5131618 530 3441 270525:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=186999999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b5250:z<=5250
 .have hx:=lower (by omega)
  have hs:s<=515:=shade
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2093213,by omega,433945,564510,5122427,530,3605,269883,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2093213 433945 564510 5122427 530 3605 269883:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=186999999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b7875:z<=7875
 .have hx:=lower (by omega)
  have hs:s<=515:=shade
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2091901,by omega,432640,571543,5113243,528,3328,268431,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2091901 432640 571543 5113243 528 3328 268431:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=186999999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b10500:z<=10500
 .have hx:=lower (by omega)
  have hs:s<=515:=shade
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2089276,by omega,431336,578576,5094868,528,3652,267150,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2089276 431336 578576 5094868 528 3652 267150:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=186999999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b13125:z<=13125
 .have hx:=lower (by omega)
  have hs:s<=515:=shade
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2086651,by omega,430031,585609,5076493,528,3975,265870,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2086651 430031 585609 5076493 528 3975 265870:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=186999999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b15750:z<=15750
 .have hx:=lower (by omega)
  have hs:s<=515:=shade
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2084026,by omega,428726,592642,5058118,528,4297,264592,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2084026 428726 592642 5058118 528 4297 264592:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=186999999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b18375:z<=18375
 .have hx:=lower (by omega)
  have hs:s<=515:=shade
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2081401,by omega,427422,599676,5039743,528,4621,263316,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2081401 427422 599676 5039743 528 4621 263316:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=186999999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b21000:z<=21000
 .have hx:=lower (by omega)
  have hs:s<=515:=shade
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2078776,by omega,426117,606709,5021368,528,4943,262041,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2078776 426117 606709 5021368 528 4943 262041:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=186999999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b23625:z<=23625
 .have hx:=lower (by omega)
  have hs:s<=515:=shade
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2076151,by omega,424812,613742,5002993,528,5265,260768,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2076151 424812 613742 5002993 528 5265 260768:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=186999999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b26250:z<=26250
 .have hx:=lower (by omega)
  have hs:s<=515:=shade
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2073526,by omega,423508,620775,4984618,528,5588,259498,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2073526 423508 620775 4984618 528 5588 259498:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=186999999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b28875:z<=28875
 .have hx:=lower (by omega)
  have hs:s<=515:=shade
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2070901,by omega,422203,627808,4966243,528,5910,258228,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2070901 422203 627808 4966243 528 5910 258228:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=186999999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b31500:z<=31500
 .have hx:=lower (by omega)
  have hs:s<=515:=shade
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2068276,by omega,420898,634841,4947868,529,6231,256960,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2068276 420898 634841 4947868 529 6231 256960:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=186999999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b32813:z<=32813
 .have hx:=lower (by omega)
  have hs:s<=515:=shade
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2065651,by omega,420246,638359,4929493,531,7017,256490,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2065651 420246 638359 4929493 531 7017 256490:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=186999999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b34125:z<=34125
 .have hx:=lower (by omega)
  have hs:s<=515:=shade
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2064338,by omega,419594,641875,4920302,531,7180,255857,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2064338 419594 641875 4920302 531 7180 255857:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=186999999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b35438:z<=35438
 .have hx:=lower (by omega)
  have hs:s<=515:=shade
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2063026,by omega,418941,645393,4911118,531,7341,255224,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2063026 418941 645393 4911118 531 7341 255224:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=186999999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b36750:z<=36750
 .have hx:=lower (by omega)
  have hs:s<=515:=shade
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2061713,by omega,418289,648908,4901927,531,7504,254592,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2061713 418289 648908 4901927 531 7504 254592:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=186999999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b38063:z<=38063
 .have hx:=lower (by omega)
  have hs:s<=515:=shade
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2060401,by omega,417636,652426,4892743,531,7665,253959,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2060401 417636 652426 4892743 531 7665 253959:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=186999999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b39375:z<=39375
 .have hx:=lower (by omega)
  have hs:s<=515:=shade
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2059088,by omega,416984,655941,4883552,531,7827,253328,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2059088 416984 655941 4883552 531 7827 253328:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=186999999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b40688:z<=40688
 .have hx:=lower (by omega)
  have hs:s<=515:=shade
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2057776,by omega,416332,659459,4874368,531,7989,252698,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2057776 416332 659459 4874368 531 7989 252698:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=186999999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b42000:z<=42000
 .have hx:=lower (by omega)
  have hs:s<=515:=shade
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2056463,by omega,415679,662974,4865177,531,8150,252067,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2056463 415679 662974 4865177 531 8150 252067:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=186999999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b56000:z<=56000
 .have hx:=upper (by omega)
  have hs:s<=500:=mid (by omega)
  have ft:uFit48 z=1477461:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2055151,by omega,408744,681485,4705993,542,12692,243882,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207996999998300000 2055151 408744 681485 4705993 542 12692 243882:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=207996999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b70000:z<=70000
 .have hx:=upper (by omega)
  have hs:s<=500:=mid (by omega)
  have ft:uFit48 z=1477461:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2041151,by omega,401786,714249,4607993,543,14486,237265,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207996999998300000 2041151 401786 714249 4607993 543 14486 237265:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=207996999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b84000:z<=84000
 .have hx:=upper (by omega)
  have hs:s<=500:=mid (by omega)
  have ft:uFit48 z=1477461:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2027151,by omega,394827,747014,4509993,544,16284,230700,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207996999998300000 2027151 394827 747014 4509993 544 16284 230700:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=207996999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b91000:z<=91000
 .have hx:=upper (by omega)
  have hs:s<=500:=mid (by omega)
  have ft:uFit48 z=1477461:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2013151,by omega,391348,763396,4411993,562,21223,228228,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207996999998300000 2013151 391348 763396 4411993 562 21223 228228:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=207996999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b97999:z<=97999
 .have hx:=upper (by omega)
  have hs:s<=500:=mid (by omega)
  have ft:uFit48 z=1477461:=by unfold uFit48;split_ifs <;> omega
  refine ⟨2006151,by omega,387870,779776,4362993,563,22185,224972,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207996999998300000 2006151 387870 779776 4362993 563 22185 224972:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=207996999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b101557:z<=101557
 .have hx:=upper (by omega)
  have hs:s<=500:=mid (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs <;> omega
  refine ⟨1999152,by omega,386143,788102,4314000,573,24861,223754,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207996999998300000 1999152 386143 788102 4314000 573 24861 223754:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=207996999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b105114:z<=105114
 .have hx:=upper (by omega)
  have hs:s<=500:=mid (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs <;> omega
  refine ⟨1995594,by omega,384375,796427,4289094,574,25370,222105,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207996999998300000 1995594 384375 796427 4289094 574 25370 222105:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=207996999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b108672:z<=108672
 .have hx:=upper (by omega)
  have hs:s<=500:=mid (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs <;> omega
  refine ⟨1992037,by omega,382606,804754,4264195,574,25878,220458,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207996999998300000 1992037 382606 804754 4264195 574 25878 220458:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=207996999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b110451:z<=110451
 .have hx:=upper (by omega)
  have hs:s<=500:=mid (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs <;> omega
  refine ⟨1988479,by omega,381722,808917,4239289,580,27300,219833,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207996999998300000 1988479 381722 808917 4239289 580 27300 219833:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=207996999998300000:=by unfold uColorLimit;split_ifs <;> omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b112229:z<=112229
 .have hx:=upper (by omega)
  have hs:s<=500:=mid (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs <;> omega
  refine ⟨1986700,by omega,380838,813078,4226836,580,27561,219012,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207996999998300000 1986700 380838 813078 4226836 580 27561 219012:=by unfold uik;decide +kernel
  have bu:uColorLimit z-1700000=207996999998300000:=by unfold uColorLimit;split_ifs <;> omega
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
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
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
  8100000000*(loss:ℤ)<=820250000*(D.n0:ℤ)+20000000*(back49 D r t u:ℤ)+1400000000*(tCut50 D t:ℤ)+s*10000000000+12000000000*(c:ℤ)+2580250000*(ucL D t:ℤ)+1000*boost76 D r t u ix D.n0 11
variable {s:ℤ} (ct:ChartNative47 D) (ok:∀j∈U,∃l c:ℕ,
  uij D r t u ix l c s /\2401<=l/\
  c+(S j).natDegree<= r.natDegree/\1479061<= good D P S t j C+l)
variable (fm:∀j∈U,1479061<= good D P S t j C+loss)
variable (cn:C.card=D.n0)
include a w ct ok fm cn
theorem uAeO (j:K) (hj:j∈U):
  b.bill M j+8100000000*(max 0 ((good D P S t j C:ℤ)+2401-1479061)) <=
   s*10000000000-7000000*(bad D:ℤ)+1000*boost76 D r t u ix D.n0 11:=by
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
theorem side48 (shade:s=uwJ D.n0 D.n1 D.n3) (cap:∀i,D.k i<=3) (loC:∀i∈C,D.k i=0) (j:K) (hj:j∈U)
  (k:K) (hk:k∈U) (ne:j≠k):
  gram (b.sites M) (b.row76 (choose76 D r t u ix C.card 11)) j k<= 10000*(s*10000000000-7000000*(bad D:ℤ)) /\
  (u9h.uFit48 (bad D)<good D P S t j C->u9h.uFit48 (bad D)<good D P S t k C ->
   gram (b.sites M) (b.row76 (choose76 D r t u ix C.card 11)) j k <= -100000000000000):=by
 have jp:=b.uAeO a w ct ok fm cn j hj
 have kp:=b.uAeO a w ct ok fm cn k hk
 have pair:=b.pair a w j hj k hk ne
 unfold bill width at jp kp
 unfold width at pair
 have ad:=b.adjust76 a w ct cap loC cn.le j hj k hk 11 (by decide)
 rw[gs] at ad
 rw[cn] at ad ⊢
 constructor
 .split at ad <;> omega
 intro hj hk
 have su:s<=515:=by rw[shade];unfold uwJ;split_ifs<;>decide
 have mid:42000<bad D→s<=504:=by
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
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I} (b:Ledger U D P S r t u g ix C) (w:Ground M U D P S r t u g)
def uAWb (D:ubN) (span:ℕ) (s:ℤ) (B:ℕ):Prop :=
 ∃ (N:ℕ),(targets D).card<=N /\
 ∃ (l m e:ℤ) (h k p:ℝ),m<=815000/\s<=516/\2*l+(bad D:ℤ)<=871000 /\
  (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+s<= m+2*1479061+1048575 /\
  s*10000<=e*10000+7*(bad D:ℤ) /\
  umd.level B l e m h k p N
include a b w
theorem mass51 (cap:∀i,D.k i<=3) (loC:∀i∈C,D.k i=0) (cl:C.card<=D.n0) (wide:2401<=loss) (ct:ChartNative47 D) (s:ℤ) (B:ℕ)
  (qt:uAWb D (3*(r.natDegree+t.natDegree+ix)+2*loss) s B)
  (fm:∀j∈U,1479061<=good D P S t j C+loss)
  (ok:rate D r t u ix loss s C.card) :
  U.card<=B+8151:=by
 obtain ⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=qt
 let V:=U.filter fun j=>good D P S t j C<=1480000
 let W:=U.filter fun j=>¬good D P S t j C<=1480000
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U):gram (b.sites M) (b.row76 (choose76 D r t u ix C.card 8)) j j<= m*100000000000000:=by
  have jp:=b.fee_bound a w ct ok fm j hj
  have js:1479061<=good D P S t j C+loss:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  unfold bill width at jp
  unfold heightH cover at er
  have ad:=b.adjust76 a w ct cap loC cl j hj j hj 8 (by decide)
  rw[gs] at ad
  clear * - ad jp js er sd tl wide
  split at ad <;> omega
 have edge:=b.side a w ct ok fm cap loC cl wide
 have hi:W.card<=8151:=by
  apply u3i.high W (b.sites M) (b.row76 (choose76 D r t u ix C.card 8))
  .intro i hi
   exact le_trans (up i (Finset.mem_filter.mp hi).1) (by clear * - ml; omega)
  intro i hi j hj ne
  obtain ⟨im,ip⟩:=Finset.mem_filter.mp hi
  obtain ⟨jm,jp⟩:=Finset.mem_filter.mp hj
  exact (edge i im j jm ne).2 sl (not_le.mp ip) (not_le.mp jp)
 have lo:V.card<=B:=by
  apply umd.scale V _ (b.row76 (choose76 D r t u ix C.card 8)) _ (b.sub w) bound (l*100000000000000) (e*100000000000000)
    (m*100000000000000) B (a:=h) (b:=k) (p:=p)
  .simpa only [Int.cast_mul,Int.cast_ofNat,mul_div_cancel_right₀ _ (by norm_num:(100000000000000:ℝ)≠0)] using lv
  .intro i hi
   rw[b.diag76 a]
   have bd:=b.diag i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
   clear * - bd dl
   omega
  .exact fun i hi=>up i (Finset.mem_filter.mp hi).1
  intro i hi j hj ne
  exact le_trans (edge i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1 (by clear * - el; omega)
 omega
end Ledger
end
end udI
theorem uCR6 (ct:ChartNative47 D) (cap:∀i,D.k i<=3)
  (U:Finset K) (P:K-> K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree<=1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative/\D.f1.eval (P y)≠0)
  (loss:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (fits:∀y∈U,1479061<=((uff D (P y) 1 1)\C).card+loss)
  (s:ℤ) (B:ℕ) (qt:udI.Ledger.uAWb D (2*loss) s B)
  (ok:udI.Ledger.rate D 1 1 1 0 loss s C.card) (cl:C.card<=D.n0) (wide:2401<=loss) :
  U.card<= B+8151:=by
 have a:=udI.scalar inj deg graph (loss:=loss) (fun y hy=>(fits y hy).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
 obtain ⟨e⟩:=a.ledger ct cap (udI.ready_zero ct) C loC
 obtain ⟨M,w⟩:=udI.ground (U:=U) (D:=D) (P:=P) (S:=fun _=>1)
  (r:=1) (t:=1) (u:=1) (g:=1)
 exact e.mass51 a w cap loC cl wide ct s B (by simpa only [natDegree_one,zero_add,mul_zero] using qt)
  (by simpa only [udI.Ledger.good,one_mul] using fits) (by simpa only [natDegree_one] using ok)
end
section
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I} (b:Ledger U D P S r t u g ix C) (w:Ground M U D P S r t u g)
open umd (level c1 c2 c3 c4 cap)
private theorem uDBK {span:ℕ} (ar:Area D) (bound:uz2 (H D) D.n0 D.n1 D.n3 span) :
  ∃ (N:ℕ),(targets D).card<=N /\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=814000/\uwJ D.n0 D.n1 D.n3<=516 /\
   10000000000*l<=10423369728000000-4970250000*(bad D:ℤ)-4100000000*(u9h.uFit48 (bad D):ℤ) /\
   10000*((H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+uwJ D.n0 D.n1 D.n3)<=
     10000*(m+2*1479061+1048575)+7*(bad D:ℤ) /\
   uwJ D.n0 D.n1 D.n3*10000<=e+7*(bad D:ℤ) /\
   umd.level (uColorLimit (bad D)-1700000) l ((e:ℝ)/10000) m h k p N:=by
 have top:=ar.ok.2
 have ex:=bad_cap ar
 have rg:(targets D).card+bad D<=2097152:=by
  have u:(targets D).card<=(regular D).card:=Finset.card_image_le
  have v:=sumsR D
  unfold bad
  omega
 obtain ⟨low,hi⟩:=u9h.uCRD bound (by omega)
 have su:uwJ D.n0 D.n1 D.n3<=515:=by unfold uwJ;split_ifs<;>decide
 have edge:110000<=D.n0+D.n1+D.n3 -> uwJ D.n0 D.n1 D.n3<=500:=by
  intro h;unfold uwJ;split_ifs <;> omega
 have late:110000<=D.n0+D.n1+D.n3 -> uwJ D.n0 D.n1 D.n3<=503:=by
  intro h;unfold uwJ;split_ifs<;>omega
 have mid:42000<D.n0+D.n1+D.n3 -> uwJ D.n0 D.n1 D.n3<=500:=by
  intro h;unfold uwJ;split_ifs<;>omega
 obtain ⟨N,u,l,m,e,a,b,p,ml,sl,dl,tl,el,lv⟩:=
  u9h.uCeq low hi (by unfold bad at ex;omega) rg su mid late edge
 refine ⟨N,u,l,m,e,a,b,p,ml,sl,dl,?_,el,lv⟩
 push_cast at tl
 exact tl
private theorem diagonal48 (j:K) (hj:j∈U) (fit:good D P S t j C<=u9h.uFit48 (bad D)) :
  10423369728000000-4970250000*(bad D:ℤ)-4100000000*(u9h.uFit48 (bad D):ℤ)<=
   gram (targets D) b.row j j:=by
 have sz:=sumsR D
 have g:=Finset.sum_le_sum (s:=regular D) fun i hi=>(b.mark i hi).2.2 j hj
 have hits:(∑i∈regular D,kept50 D P S t j C i)<=good D P S t j C:=by
  rw[<-fits_sum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
 have hits':(∑i∈regular D,(kept50 D P S t j C i:ℤ))<=(u9h.uFit48 (bad D):ℤ):=by
  exact_mod_cast hits.trans fit
 rw[Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,<-Finset.mul_sum] at g
 unfold gram targets
 rw[Finset.sum_image (target_inj D).injOn,bad]
 change _<=∑i∈regular D,(b.d (some (x i))).value j [y D i]*(b.d (some (x i))).value j [y D i]
 unfold bad at hits'
 omega
include a b w
theorem mass48 (wide:2401<=loss) (cap:∀i,D.k i<=3) (loC:∀i∈C,D.k i=0) (ct:ChartNative47 D) (ar:Area D)
  (span:uz2 (H D) D.n0 D.n1 D.n3 (3*(r.natDegree+t.natDegree+ix)+2*loss))
  (cn:C.card=D.n0) (s:ℤ) (B:ℕ) (hs:s=uwJ D.n0 D.n1 D.n3) (hb:B=uColorLimit (bad D)-890000)
  (fm:∀j∈U,1479061<= good D P S t j C+loss)
  (ok:∀j∈U,∃l c:ℕ,
  uij D r t u ix l c s /\2401<=l/\
  c+(S j).natDegree<= r.natDegree/\1479061<= good D P S t j C+l):
  U.card<= B+7651:=by
 subst s B
 obtain ⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=uDBK ar (span)
 let V:=U.filter fun j=>good D P S t j C<=u9h.uFit48 (bad D)
 let W:=U.filter fun j=>¬good D P S t j C<=u9h.uFit48 (bad D)
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U):gram (b.sites M) (b.row76 (choose76 D r t u ix C.card 11)) j j<= m*100000000000000:=by
  have jp:=b.uAeO a w ct ok fm cn j hj
  have js:1479061<=good D P S t j C+loss:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  unfold bill width at jp
  unfold heightH cover at er
  have ad:=b.adjust76 a w ct cap loC cn.le j hj j hj 11 (by decide)
  rw[gs] at ad
  rw[cn] at ad ⊢
  clear * - ad jp js er sd tl wide
  have x:=le_max_left (0:ℤ) (good D P S t j C-1476660)
  rw[show (good D P S t j C:ℤ)+2401-1479061=good D P S t j C-1476660 by ring] at jp
  push_cast at tl jp
  split at ad <;> linarith
 have edge:=b.side48 a w ct ok fm cn rfl cap loC
 have sc (i j:K):
   gram (b.sites M) (fun k a=>10*(b.row76 (choose76 D r t u ix C.card 11)) k a) i j=100*gram (b.sites M) (b.row76 (choose76 D r t u ix C.card 11)) i j:=by
  unfold gram
  rw[Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _=>by ring
 have hi:W.card<=814001:=by
  apply u3i.high W (b.sites M) (fun k a=>10*(b.row76 (choose76 D r t u ix C.card 11)) k a)
  .intro i hi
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
 have lo:V.card<=uColorLimit (bad D)-1700000:=by
  apply umd.scale V _ (b.row76 (choose76 D r t u ix C.card 11)) _ (b.sub w) bound (l*100000000000000) (e*10000000000)
    (m*100000000000000) (uColorLimit (bad D)-1700000) (a:=h) (b:=k) (p:=p)
  .push_cast
   rw[show (e:ℝ)*10000000000/100000000000000=(e:ℝ)/10000 by ring]
   simpa only[mul_div_cancel_right₀ _ (by norm_num:(100000000000000:ℝ)≠0)] using lv
  .intro i hi
   rw[b.diag76 a]
   have bd:=b.diagonal48 i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
   clear * - bd dl
   omega
  .exact fun i hi=>up i (Finset.mem_filter.mp hi).1
  intro i hi j hj ne
  exact le_trans (edge i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1 (by clear * - el; omega)
 have budgetPos:1700000<=uColorLimit (bad D):=by unfold uColorLimit;split_ifs <;> decide
 omega
end Ledger
end
end udI
section
theorem uBAG (ct:ChartNative47 D) (tp:uh7 D t)
  (res50:∀n:ugW.Normal D t,u3g D t n.G)
  (b:ugW D U P S r t u ix loss)
  (pair:∀i∈U,∀j∈U,i≠j-> IsCoprime t (P i*S j+P j*S i)):
  ∃V⊆U,U.card<= V.card+4*t.natDegree /\
   ∃ (A B:K-> K[X]) (g:K[X]),udI D V A B r t u g ix loss /\
   (∀i∈V,∃d:K[X],P i=d*A i/\S i=d*B i) /\
   ∀i∈V,(EuclideanDomain.gcd (S i) (P i)).natDegree+(B i).natDegree<= r.natDegree /\
   uff D (P i) (S i*t) t⊆uff D (A i) (B i*t) t:=by
 obtain ⟨n⟩:=ugW.uAi7 ct tp
 obtain ⟨V,sub,sz,tm⟩:=n.trim U P S (fun i hi=>(b.base i hi).2.2.2.2.1) pair
 choose! A B d pa sb cop using fun i (hi:i∈V)=>uAAk (P i) (S i) (b.base i (sub hi)).1
 have dn (i:K) (hi:i∈V):d i≠0/\B i≠0:=by
  have h:=(b.base i (sub hi)).1
  rw[sb i hi] at h
  exact ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩
 have dd (i:K) (hi:i∈V):(d i).natDegree+(B i).natDegree=r.natDegree:=by
  rw[<-natDegree_mul (dn i hi).1 (dn i hi).2,<-sb i hi,(b.base i (sub hi)).2.1]
 have dl (i:K) (hi:i∈V):d i∣S i:=⟨_,sb i hi⟩
 have hn (i:K) (hi:i∈V):liftH D (P i) (S i*t)=(d i)^4*liftH D (A i) (B i*t):=by
  rw[pa i hi,sb i hi,mul_assoc,hmul47]
 have cr (i:K) (hi:i∈V):IsCoprime (d i) r:=
  (b.base i (sub hi)).2.2.2.2.2.of_isCoprime_of_dvd_left (dl i hi)
 refine ⟨V,sub,sz,A,B,n.G,⟨b.rn,b.tn,b.un,n.gn,b.ur,n.gt,b.rt,b.rc,b.clear,b.res,
  res50 n,⟨_,n.c⟩,?_,cop,?_,?_,?_,?_,?_,?_⟩,fun i hi=>⟨_,pa i hi,sb i hi⟩,?_⟩
 .intro i hi
  obtain ⟨_,_,p,q,w,h⟩:=b.base i (sub hi)
  have div:B i∣S i:=⟨d i,(sb i hi).trans (mul_comm _ _)⟩
  exact ⟨(dn i hi).2,by have:=dd i hi;omega,p.of_isCoprime_of_dvd_left div,
   q.of_isCoprime_of_dvd_left div,w.of_isCoprime_of_dvd_left div,h.of_isCoprime_of_dvd_left div⟩
 .intro i hi
  by_cases z:A i=0
  .simp[z]
  have h:=b.deg i (sub hi)
  rw[pa i hi,natDegree_mul (dn i hi).1 z] at h
  have:=dd i hi
  omega
 .intro i hi
  obtain ⟨g,pn,_⟩:=b.graph i (sub hi)
  rw[pa i hi,sb i hi,mul_assoc,uAHv] at g
  rw[hn i hi] at pn
  exact ⟨(mul_eq_zero.mp g).resolve_left (pow_ne_zero _ (dn i hi).1),right_ne_zero_of_mul pn⟩
 .intro i hi
  obtain ⟨_,_,M,e,mc⟩:=b.graph i (sub hi)
  exact take47 (dn i hi).1 (cr i hi)
   ((cr i hi).pow_right.of_isCoprime_of_dvd_right b.ur) ((hn i hi).symm.trans e) mc
 .intro i hi
  have cp:IsCoprime (d i) t:=(b.base i (sub hi)).2.2.2.2.1.of_isCoprime_of_dvd_left (dl i hi)
  exact take47 (dn i hi).1 cp (cp.of_isCoprime_of_dvd_right n.gt)
   ((hn i hi).symm.trans (n.hform (P i) (S i))) (tm i hi).symm
 .intro i hi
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
 .intro i hi j hj ne
  obtain ⟨nz,v⟩:=b.pair i (sub hi) j (sub hj) ne
  have eq:P i*S j+P j*S i=d i*d j*(A i*B j+A j*B i):=by
   rw[pa i hi,sb i hi,pa j hj,sb j hj]
   ring
  rw[eq] at nz v
  exact ⟨right_ne_zero_of_mul nz,((cr i hi).mul_left (cr j hj)).symm.dvd_of_dvd_mul_left v⟩
 .intro i hi
  constructor
  .have h:EuclideanDomain.gcd (S i) (P i)∣d i:=by
    obtain ⟨l,r,E⟩:=cop i hi
    have h1:=EuclideanDomain.gcd_dvd_left (S i) (P i)
    have h2:=EuclideanDomain.gcd_dvd_right (S i) (P i)
    have r0:=dvd_add (dvd_mul_of_dvd_right h2 l) (dvd_mul_of_dvd_right h1 r)
    convert r0 using 1
    rw[pa i hi,sb i hi]
    linear_combination -(d i)*E
   exact (Nat.add_le_add_right (natDegree_le_of_dvd h (dn i hi).1) _).trans (dd i hi).le
  .have h:=(b.base i (sub hi)).2.2.1.of_isCoprime_of_dvd_left (dl i hi)
   intro k hk
   obtain ⟨mem,w,e⟩:=Finset.mem_filter.mp hk
   refine Finset.mem_filter.mpr ⟨mem,w,?_⟩
   rw[pa i hi,sb i hi,mul_assoc,eval_mul,eval_mul] at e
   apply mul_left_cancel₀ (usH h k)
   rw[e]
   ring
end
section
theorem uDK2 (wide:2401<=loss) (ct:ChartNative47 D) (cap:∀i,D.k i<=3) (ar:Area D)
  (p:ugW D U P S r t u ix loss)
  (tp:uh7 D t) (res50:∀n:ugW.Normal D t,u3g D t n.G)
  (pair:∀i∈U,∀j∈U,i≠j-> IsCoprime t (P i*S j+P j*S i))
  (small:t.natDegree+ix<=10000)
  (span:uz2 (H D) D.n0 D.n1 D.n3 (3*(r.natDegree+t.natDegree+ix)+2*loss))
  (ha:(D.gj 2).natDegree+4*ix+5242874<= D.W_F)
  (hb:(D.gj 1).natDegree+2*ix+2+5242874<=2097152+D.W_F)
  (s:ℤ) (B:ℕ) (sl:s=uwJ D.n0 D.n1 D.n3) (ts:B=uColorLimit (udI.Ledger.bad D)-890000)
  (excl50:Finset I) (cn:excl50.card=D.n0) (zero:∀i∈excl50,D.k i=0)
  (ok:∀i∈U,∃l:ℕ,udI.Ledger.uij D r t u ix l
   (EuclideanDomain.gcd (S i) (P i)).natDegree s /\
   2401<=l/\l<= loss/\1479061<=((uff D (P i) (S i*t) t)\excl50).card+l):
  U.card<= B+47651:=by
 obtain ⟨V,sub,sz,A,C,h,a,_,clean⟩:=uBAG ct tp res50 p pair
 obtain ⟨e⟩:=a.ledger ct cap (udI.uAhO ct (by omega) ha hb) excl50 zero
 obtain ⟨M,w⟩:=udI.ground (U:=V) (D:=D) (P:=A) (S:=C)
  (r:=r) (t:=t) (u:=u) (g:=h)
 have news(i:K)(hi:i∈V): ∃l c:ℕ,udI.Ledger.uij D r t u ix l c s /\2401<=l/\
   c+(C i).natDegree<= r.natDegree/\l<= loss/\1479061<= udI.Ledger.good D A C t i excl50+l:=by
  obtain ⟨l,pay,l0,fee,fit⟩:=ok i (sub hi)
  refine ⟨l,_,pay,l0,(clean i hi).1,fee,fit.trans (Nat.add_le_add_right (Finset.card_le_card ?_) _)⟩
  exact Finset.sdiff_subset_sdiff (clean i hi).2 (Finset.Subset.refl _)
 have main:=e.mass48 a w wide cap zero ct ar span cn s B sl ts (fun i hi=>by
  obtain ⟨_,_,_,_,_,fee,fit⟩:=news i hi
  exact fit.trans (Nat.add_le_add_left fee _)) (fun i hi=>by
  obtain ⟨l,c,price,l0,de,_,fit⟩:=news i hi
  exact ⟨l,c,price,l0,de,fit⟩)
 omega
