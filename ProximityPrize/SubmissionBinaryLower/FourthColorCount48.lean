import ProximityPrize.SubmissionBinaryLower.FourthPoleTaper48
import ProximityPrize.SubmissionBinaryLower.UnitDiagonal72
import ProximityPrize.SubmissionBinaryLower.TJoin60
set_option Elab.async false
set_option linter.all false
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open umd (level c1 c2 c3 c4 Kw)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5300
def uwJ (n m v:ℕ):ℤ:=if 109800<=n+m+v then 500 else if 109760<=n+m+v then 503 else if 42000<n+m+v then 504 else 515
def uz2 (H n m v width:ℕ):Prop:=
 (n+m+v<=42000/\ (width<=40000 \/
   1000*(H+4*(n+m)+width)<=4556532000+2680*(n+m+v))) \/
 1000*(H+4*(n+m)+width)<=4556532000+2341*(n+m+v)
def Av6 (z:ℕ):ℕ:=if z<=42000 then 187000000000000000 else 215500000000000000
namespace u9h
theorem SkL (t n m v d r u h i j c w back MG:ℤ)
  (nd:12*r+18*h+18*i+11*v+5*j+2097166<=7*t+8*(n+m))
  (ur:u<=r) (jl:j<=h) (ln:w<=n) (dt:d<=t)
  (low:1000000*t+2460846*n+1230349*m-1146553*v-75293*d<296483000000)
  (hi:109760<=n+m+v)
  (n0:0<=n) (v0:0<=v) (h0:0<=h) (i0:0<=i) (r0:0<=r)
  (c0:0<=c) (bk:0<=back) (cu:0<=MG):
  330408028000000-1100000000*t-3050000000*n-1420000000*m+
   1329750000*v+7000000*(n+m+v)+8000000000*r+9500000000*h+8400000000*i+
   1100000000*u+8100000000*(2401+w+j)<=
   820250000*n+20000000*back+1400000000*MG+
   (if 109800<=n+m+v then 500 else 503)*10000000000+
   12000000000*c+2580250000*j:=by
  split<;>linarith
theorem Oy6 (t n m v d r h i j:ℤ)
  (nd:12*r+18*h+18*i+11*v+5*j+2097166<=7*t+8*(n+m))
  (jl:j<=h) (dt:d<=t)
  (low:1000000*t+2460846*n+1230349*m-1146553*v-75293*d<296483000000)
  (n0:0<=n) (m0:0<=m) (v0:0<=v) (h0:0<=h) (i0:0<=i) (r0:0<=r):
  1000*(t+4194300+4*(n+m)+3*(r+h+i)+2*(2401+n+j))<=
    4556532000+2341*(n+m+v):=by
  linarith
theorem SNJ {H n m v width:ℕ} (w:uz2 H n m v width)
 (top:1000*(H+4*(n+m))<=4515000000+2680*(n+m+v)):
 (n+m+v<=42000 ->1000*(H+4*(n+m)+width)<=4556532000+2680*(n+m+v))/\
 (42000<n+m+v ->1000*(H+4*(n+m)+width)<=4556532000+2341*(n+m+v)):=by
 unfold uz2 at w
 constructor<;>intro h<;>omega
private def K2 (z:ℕ):ℕ:=if 98000<=z then 1477360 else if z<=42000 then 1477517 else 1477461
private def uik (B N:ℕ) (d m e a b p:ℤ):Prop:=
 0<d/\0<=e/\0<=m/\0<=a/\0<=b/\(N+2:ℤ)*p<=3*d^2/\
 0<=2*a*10000-e/\0<=(a^2+2*b+p)*10000-2*a*e/\
 0<=2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e)/\
 0<=b^2*10000-2*a*b*e+p*((a^2+2*b+p)*10000-2*a*e)/\
 (N:ℤ)*(m*(m^2+a*m+b)^2)*10000<(B:ℤ)*
   ((2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e))*d^2-N*e*b^2)
private theorem K3 {B:ℕ} (N:ℕ) (d m e a b p:ℤ) (h:uik B N d m e a b p):
 level B d ((e:ℝ)/10000) m a b p N:=by
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,TD⟩:=h
 unfold level Kw c1 c2 c3 c4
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
 .have hc:=(Int.cast_lt (R:=ℝ)).mpr TD
  push_cast at hc
  norm_num
  linarith only[hc]
theorem SVx {z x y:ℕ} {s:ℤ}
 (lower:z<=42000 ->1000*x<=4556532000+2680*z)
 (upper:42000<z ->1000*x<=4556532000+2341*z)
 (high:z<=112051) (cnt:y+z<=2097152)
 (BIo:s<=515) (mid:42000<z ->s<=504)
 (BN9:109760<=z ->s<=503) (K6:109800<=z ->s<=500):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=815000/\s<=516/\
   10000000000*l<=10423369728000000-4970250000*z-4100000000*K2 z/\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level (Av6 z-1700000) l ((e:ℝ)/10000) m h k p N:=by
 by_cases b2343:z<=2343
 .have hx:=lower (by omega)
  have ft:K2 z=1477517:=by unfold K2;split_ifs<;>omega
  refine ⟨2097152,by omega,435390,556628,5150000,533,3159,271173,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2097152 435390 556628 5150000 533 3159 271173:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=186999999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b4899:z<=4899
 .have hx:=lower (by omega)
  have ft:K2 z=1477517:=by unfold K2;split_ifs<;>omega
  refine ⟨2094808,by omega,434120,563476,5133592,532,3267,269895,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2094808 434120 563476 5133592 532 3267 269895:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=186999999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b7649:z<=7649
 .have hx:=lower (by omega)
  have ft:K2 z=1477517:=by unfold K2;split_ifs<;>omega
  refine ⟨2092252,by omega,432753,570844,5115700,532,3575,268526,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2092252 432753 570844 5115700 532 3575 268526:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=186999999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b10562:z<=10562
 .have hx:=lower (by omega)
  have ft:K2 z=1477517:=by unfold K2;split_ifs<;>omega
  refine ⟨2089502,by omega,431305,578649,5096450,532,3905,267083,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2089502 431305 578649 5096450 532 3905 267083:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=186999999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b13598:z<=13598
 .have hx:=lower (by omega)
  have ft:K2 z=1477517:=by unfold K2;split_ifs<;>omega
  refine ⟨2086589,by omega,429796,586784,5076059,531,4080,265588,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2086589 429796 586784 5076059 531 4080 265588:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=186999999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b16711:z<=16711
 .have hx:=lower (by omega)
  have ft:K2 z=1477517:=by unfold K2;split_ifs<;>omega
  refine ⟨2083553,by omega,428249,595124,5054807,531,4444,264063,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2083553 428249 595124 5054807 531 4444 264063:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=186999999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b19846:z<=19846
 .have hx:=lower (by omega)
  have ft:K2 z=1477517:=by unfold K2;split_ifs<;>omega
  refine ⟨2080440,by omega,426691,603524,5033016,531,4816,262538,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2080440 426691 603524 5033016 531 4816 262538:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=186999999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b22942:z<=22942
 .have hx:=lower (by omega)
  have ft:K2 z=1477517:=by unfold K2;split_ifs<;>omega
  refine ⟨2077305,by omega,425152,611819,5011071,531,5191,261041,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2077305 425152 611819 5011071 531 5191 261041:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=186999999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b25946:z<=25946
 .have hx:=lower (by omega)
  have ft:K2 z=1477517:=by unfold K2;split_ifs<;>omega
  refine ⟨2074209,by omega,423659,619868,4989399,532,5734,259597,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2074209 423659 619868 4989399 532 5734 259597:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=186999999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b28807:z<=28807
 .have hx:=lower (by omega)
  have ft:K2 z=1477517:=by unfold K2;split_ifs<;>omega
  refine ⟨2071205,by omega,422237,627533,4968371,532,6092,258232,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2071205 422237 627533 4968371 532 6092 258232:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=186999999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b31485:z<=31485
 .have hx:=lower (by omega)
  have ft:K2 z=1477517:=by unfold K2;split_ifs<;>omega
  refine ⟨2068344,by omega,420906,634708,4948344,532,6433,256961,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2068344 420906 634708 4948344 532 6433 256961:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=186999999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b33952:z<=33952
 .have hx:=lower (by omega)
  have ft:K2 z=1477517:=by unfold K2;split_ifs<;>omega
  refine ⟨2065666,by omega,419680,641318,4929598,533,6926,255798,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2065666 419680 641318 4929598 533 6926 255798:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=186999999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b36187:z<=36187
 .have hx:=lower (by omega)
  have ft:K2 z=1477517:=by unfold K2;split_ifs<;>omega
  refine ⟨2063199,by omega,418569,647306,4912329,533,7220,254749,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2063199 418569 647306 4912329 533 7220 254749:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=186999999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b38186:z<=38186
 .have hx:=lower (by omega)
  have ft:K2 z=1477517:=by unfold K2;split_ifs<;>omega
  refine ⟨2060964,by omega,417575,652662,4896684,534,7660,253816,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2060964 417575 652662 4896684 534 7660 253816:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=186999999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b39949:z<=39949
 .have hx:=lower (by omega)
  have ft:K2 z=1477517:=by unfold K2;split_ifs<;>omega
  refine ⟨2058965,by omega,416699,657386,4882691,534,7899,252997,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2058965 416699 657386 4882691 534 7899 252997:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=186999999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b41489:z<=41489
 .have hx:=lower (by omega)
  have ft:K2 z=1477517:=by unfold K2;split_ifs<;>omega
  refine ⟨2057202,by omega,415933,661512,4870350,535,8282,252284,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2057202 415933 661512 4870350 535 8282 252284:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=186999999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b42000:z<=42000
 .have hx:=lower (by omega)
  have ft:K2 z=1477517:=by unfold K2;split_ifs<;>omega
  refine ⟨2055662,by omega,415679,662881,4859570,537,8829,252165,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998300000 2055662 415679 662881 4859570 537 8829 252165:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=186999999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b59061:z<=59061
 .have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:K2 z=1477461:=by unfold K2;split_ifs<;>omega
  refine ⟨2055151,by omega,407223,688560,4745993,530,9419,242070,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 215499999998300000 2055151 407223 688560 4745993 530 9419 242070:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=215499999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b73318:z<=73318
 .have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:K2 z=1477461:=by unfold K2;split_ifs<;>omega
  refine ⟨2038090,by omega,400137,721926,4626566,536,12454,235675,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 215499999998300000 2038090 400137 721926 4626566 536 12454 235675:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=215499999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b84380:z<=84380
 .have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:K2 z=1477461:=by unfold K2;split_ifs<;>omega
  refine ⟨2023833,by omega,394638,747814,4526767,544,15524,230857,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 215499999998300000 2023833 394638 747814 4526767 544 15524 230857:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=215499999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b92498:z<=92498
 .have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:K2 z=1477461:=by unfold K2;split_ifs<;>omega
  refine ⟨2012771,by omega,390604,766813,4449333,552,18241,227404,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 215499999998300000 2012771 390604 766813 4449333 552 18241 227404:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=215499999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b97999:z<=97999
 .have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:K2 z=1477461:=by unfold K2;split_ifs<;>omega
  refine ⟨2004653,by omega,387870,779687,4392507,559,20459,225140,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 215499999998300000 2004653 387870 779687 4392507 559 20459 225140:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=215499999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b102064:z<=102064
 .have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:K2 z=1477360:=by unfold K2;split_ifs<;>omega
  refine ⟨1999152,by omega,385891,789200,4354000,564,22001,223462,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 215499999998300000 1999152 385891 789200 4354000 564 22001 223462:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=215499999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b104811:z<=104811
 .have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:K2 z=1477360:=by unfold K2;split_ifs<;>omega
  refine ⟨1995087,by omega,384525,795629,4325545,567,23035,222335,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 215499999998300000 1995087 384525 795629 4325545 567 23035 222335:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=215499999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b106645:z<=106645
 .have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:K2 z=1477360:=by unfold K2;split_ifs<;>omega
  refine ⟨1992340,by omega,383614,799921,4306316,570,23905,221588,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 215499999998300000 1992340 383614 799921 4306316 570 23905 221588:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=215499999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b107862:z<=107862
 .have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:K2 z=1477360:=by unfold K2;split_ifs<;>omega
  refine ⟨1990506,by omega,383009,802769,4293478,572,24486,221093,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 215499999998300000 1990506 383009 802769 4293478 572 24486 221093:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=215499999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b108663:z<=108663
 .have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:K2 z=1477360:=by unfold K2;split_ifs<;>omega
  refine ⟨1989289,by omega,382611,804644,4284959,573,24817,220768,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 215499999998300000 1989289 382611 804644 4284959 573 24817 220768:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=215499999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b109190:z<=109190
 .have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:K2 z=1477360:=by unfold K2;split_ifs<;>omega
  refine ⟨1988488,by omega,382349,805877,4279352,574,25094,220555,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 215499999998300000 1988488 382349 805877 4279352 574 25094 220555:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=215499999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b109536:z<=109536
 .have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:K2 z=1477360:=by unfold K2;split_ifs<;>omega
  refine ⟨1987961,by omega,382177,806687,4275663,575,25335,220415,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 215499999998300000 1987961 382177 806687 4275663 575 25335 220415:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=215499999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b109759:z<=109759
 .have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:K2 z=1477360:=by unfold K2;split_ifs<;>omega
  refine ⟨1987615,by omega,382066,807208,4273241,575,25380,220325,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 215499999998300000 1987615 382066 807208 4273241 575 25380 220325:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=215499999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b109799:z<=109799
 .have hs:s<=503:=BN9 (by omega)
  have hx:=upper (by omega)
  have ft:K2 z=1477360:=by unfold K2;split_ifs<;>omega
  refine ⟨1987392,by omega,382046,807301,4261680,579,26338,220327,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 215499999998300000 1987392 382046 807301 4261680 579 26338 220327:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=215499999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
 by_cases b112051:z<=112051
 .have hs:s<=500:=K6 (by omega)
  have hx:=upper (by omega)
  have ft:K2 z=1477360:=by unfold K2;split_ifs<;>omega
  refine ⟨1987352,by omega,380927,812568,4231400,583,27584,219043,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 215499999998300000 1987352 380927 812568 4231400 583 27584 219043:=by unfold uik;decide+kernel
  have bu:Av6 z-1700000=215499999998300000:=by unfold Av6;split_ifs<;>omega
  rw[bu]
  exact_mod_cast K3 _ _ _ _ _ _ _ chk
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
variable {D:Mt}
open ube ubQ ubQ.ub2 ubQ.ub2.Wz
attribute [local irreducible] LY
open ubQ.ub2.ugW (A19 ALf BPA)
variable {U:Finset K} {P S:K->K[X]} {r t u g:K[X]} {ix XC:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix XC)
variable {M:Finset L}
namespace AOj
variable {C:Finset I} (b:AOj U D P S r t u g ix C) (w:CMA M U D P S r t u g)
def Cx3 (D:Mt) (t:K[X]):=
 t.natDegree-(EuclideanDomain.gcd t (D.gj 0)).natDegree
def uij (D:Mt) (r t u:K[X]) (ix XC c:ℕ) (s:ℤ):Prop:=
 330408028000000-1100000000*((D.Mg:ℤ)-5242874)-3050000000*(D.n0:ℤ)-1420000000*(D.n1:ℤ)+
  1329750000*(D.n3:ℤ)+
  7000000*((D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
  8000000000*(r.natDegree:ℤ)+9500000000*(t.natDegree:ℤ)+8400000000*(ix:ℤ)+1100000000*(u.natDegree:ℤ)+
  8100000000*(XC:ℤ)<=820250000*(D.n0:ℤ)+20000000*(B9K D r t u:ℤ)+1400000000*(Cx3 D t:ℤ)+s*10000000000+12000000000*(c:ℤ)+2580250000*(YX D t:ℤ)+1000*BNY D r t u ix D.n0 11
variable {s:ℤ} (ct:AYY D) (ok:∀j∈U,∃l c:ℕ,
  uij D r t u ix l c s/\2401<=l/\
  c+(S j).natDegree<=r.natDegree/\1479061<=good D P S t j C+l)
variable (fm:∀j∈U,1479061<=good D P S t j C+XC)
variable (cn:C.card=D.n0)
include a w ct ok fm cn
theorem Jm2 (j:K) (hj:j∈U):
  b.AAO M j+8100000000*(max 0 ((good D P S t j C:ℤ)+2401-1479061))<=
   s*10000000000-7000000*(KG D:ℤ)+1000*BNY D r t u ix D.n0 11:=by
 have sp:=b.DE6 w ct
 have er:=(b.right w j hj).1
 have sz:=D.ARc
 norm_num[wY] at sz
 unfold R N47.H at sp
 unfold B47 cover N47.H at er
 have lc:=b.lc
 have gd:=natDegree_le_of_dvd a.gt a.tn
 have sd:=(a.base j hj).2.1
 obtain ⟨l,c,z,l0,c1,c2⟩:=ok j hj
 have Kj:=natDegree_le_of_dvd (EuclideanDomain.dvd_gcd a.gt a.gc)
  (ne_zero_of_dvd_ne_zero a.tn (EuclideanDomain.gcd_dvd_left t (D.gj 0)))
 have K9:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) a.tn
 unfold uij Cx3 at z
 unfold AAO KG width
 lia
theorem O4I (BIo:s=uwJ D.n0 D.n1 D.n3) (Kw:∀i,D.k i<=3) (loC:∀i∈C,D.k i=0) (j:K) (hj:j∈U)
  (k:K) (hk:k∈U) (ne:j≠k):
  gram (b.ON M) (b.BvF (CiW D r t u ix C.card 11)) j k<=10000*(s*10000000000-7000000*(KG D:ℤ))/\
  (u9h.K2 (KG D)<good D P S t j C->u9h.K2 (KG D)<good D P S t k C ->
   gram (b.ON M) (b.BvF (CiW D r t u ix C.card 11)) j k<= -100000000000000):=by
 have jp:=b.Jm2 a w ct ok fm cn j hj
 have kp:=b.Jm2 a w ct ok fm cn k hk
 have pair:=b.pair a w j hj k hk ne
 unfold AAO width at jp kp
 unfold width at pair
 have ad:=b.Flm a w ct Kw loC cn.le j hj k hk 11 (by decide)
 rw[gs] at ad
 rw[cn] at ad ⊢
 constructor
 .split at ad<;>omega
 intro hj hk
 have su:s<=515:=by rw[BIo];unfold uwJ;split_ifs<;>decide
 have mid:42000<KG D→s<=504:=by
  intro e
  rw[BIo]
  unfold uwJ
  unfold KG at e
  split_ifs<;>omega
 unfold u9h.K2 at hj hk
 split_ifs at hj hk ad<;>omega
end AOj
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
variable {D:Mt}
open ube ubQ ubQ.ub2 ubQ.ub2.Wz
attribute [local irreducible] LY
section
variable {U:Finset K} {P S:K->K[X]} {r t u g:K[X]} {ix XC:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix XC)
variable {M:Finset L}
namespace AOj
variable {C:Finset I} (b:AOj U D P S r t u g ix C) (w:CMA M U D P S r t u g)
def IDL (D:Mt) (span:ℕ) (s:ℤ) (B:ℕ):Prop:=
 ∃ (N:ℕ),(targets D).card<=N/\
 ∃ (l m e:ℤ) (h k p:ℝ),m<=820000/\s<=516/\2*l+(KG D:ℤ)<=871000/\
  (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+s<=m+2*1479061+1048575/\
  s*10000<=e*10000+7*(KG D:ℤ)/\
  umd.level B l e m h k p N
include a b w
theorem Dn3 (Kw:∀i,D.k i<=3) (loC:∀i∈C,D.k i=0) (cl:C.card<=D.n0) (Yw:2401<=XC) (ct:AYY D) (s:ℤ) (B:ℕ)
  (qt:IDL D (3*(r.natDegree+t.natDegree+ix)+2*XC) s B)
  (fm:∀j∈U,1479061<=good D P S t j C+XC)
  (ok:rate D r t u ix XC s C.card):
  U.card<=B+8201:=by
 obtain ⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=qt
 let V:=U.filter fun j=>good D P S t j C<=1480000
 let W:=U.filter fun j=>¬good D P S t j C<=1480000
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U):gram (b.ON M) (b.BvF (CiW D r t u ix C.card 8)) j j<=m*100000000000000:=by
  have jp:=b.Ep5 a w ct ok fm j hj
  have js:1479061<=good D P S t j C+XC:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  unfold AAO width at jp
  unfold B47 cover at er
  have ad:=b.Flm a w ct Kw loC cl j hj j hj 8 (by decide)
  rw[gs] at ad
  clear * - ad jp js er sd tl Yw
  split at ad<;>omega
 have A5B:=b.side a w ct ok fm Kw loC cl Yw
 have hi:W.card<=8201:=by
  apply u3i.high W (b.ON M) (b.BvF (CiW D r t u ix C.card 8))
  .intro i hi
   exact le_trans (up i (Finset.mem_filter.mp hi).1) (by clear * - ml; omega)
  intro i hi j hj ne
  obtain ⟨im,ip⟩:=Finset.mem_filter.mp hi
  obtain ⟨jm,jp⟩:=Finset.mem_filter.mp hj
  exact (A5B i im j jm ne).2 sl (not_le.mp ip) (not_le.mp jp)
 have lo:V.card<=B:=by
  apply umd.scale V _ (b.BvF (CiW D r t u ix C.card 8)) _ (b.sub w) bound (l*100000000000000) (e*100000000000000)
    (m*100000000000000) B (a:=h) (b:=k) (p:=p)
  .simpa only [Int.cast_mul,Int.cast_ofNat,mul_div_cancel_right₀ _ (by norm_num:(100000000000000:ℝ)≠0)] using lv
  .intro i hi
   rw[b.Ik0 a]
   have bd:=b.diag i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
   clear * - bd dl
   omega
  .exact fun i hi=>up i (Finset.mem_filter.mp hi).1
  intro i hi j hj ne
  exact le_trans (A5B i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1 (by clear * - el; omega)
 omega
end AOj
end
end udI
theorem SNE (ct:AYY D) (Kw:∀i,D.k i<=3)
  (U:Finset K) (P:K->K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree<=1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative/\D.f1.eval (P y)≠0)
  (XC:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (AGy:∀y∈U,1479061<=((uff D (P y) 1 1)\C).card+XC)
  (s:ℤ) (B:ℕ) (qt:udI.AOj.IDL D (2*XC) s B)
  (ok:udI.AOj.rate D 1 1 1 0 XC s C.card) (cl:C.card<=D.n0) (Yw:2401<=XC):
  U.card<=B+8201:=by
 have a:=udI.scalar inj deg graph (XC:=XC) (fun y hy=>(AGy y hy).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
 obtain ⟨e⟩:=a.FpB ct Kw (udI.LHj ct) C loC
 obtain ⟨M,w⟩:=udI.ground (U:=U) (D:=D) (P:=P) (S:=fun _=>1)
  (r:=1) (t:=1) (u:=1) (g:=1)
 exact e.Dn3 a w Kw loC cl Yw ct s B (by simpa only [natDegree_one,zero_add,mul_zero] using qt)
  (by simpa only [udI.AOj.good,one_mul] using AGy) (by simpa only [natDegree_one] using ok)
end
section
open ubQ.ub2.ugW (A19 ALf BPA)
variable {U:Finset K} {P S:K->K[X]} {r t u g:K[X]} {ix XC:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix XC)
variable {M:Finset L}
namespace AOj
variable {C:Finset I} (b:AOj U D P S r t u g ix C) (w:CMA M U D P S r t u g)
open umd (level c1 c2 c3 c4 Kw)
private theorem K7 {span:ℕ} (ar:CR6 D) (bound:uz2 (H D) D.n0 D.n1 D.n3 span):
  ∃ (N:ℕ),(targets D).card<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=815000/\uwJ D.n0 D.n1 D.n3<=516/\
   10000000000*l<=10423369728000000-4970250000*(KG D:ℤ)-4100000000*(u9h.K2 (KG D):ℤ)/\
   10000*((H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+uwJ D.n0 D.n1 D.n3)<=
     10000*(m+2*1479061+1048575)+7*(KG D:ℤ)/\
   uwJ D.n0 D.n1 D.n3*10000<=e+7*(KG D:ℤ)/\
   umd.level (Av6 (KG D)-1700000) l ((e:ℝ)/10000) m h k p N:=by
 have top:=ar.ok.2
 have ex:=Ork ar
 have rg:(targets D).card+KG D<=2097152:=by
  have u:(targets D).card<=(regular D).card:=Finset.card_image_le
  have v:=ByU D
  unfold KG
  omega
 obtain ⟨low,hi⟩:=u9h.SNJ bound (by omega)
 have su:uwJ D.n0 D.n1 D.n3<=515:=by unfold uwJ;split_ifs<;>decide
 have A5B:109800<=D.n0+D.n1+D.n3 ->uwJ D.n0 D.n1 D.n3<=500:=by
  intro h;unfold uwJ;rw[if_pos h]
 have BN9:109760<=D.n0+D.n1+D.n3 ->uwJ D.n0 D.n1 D.n3<=503:=by
  intro h;unfold uwJ;split_ifs<;>omega
 have mid:42000<D.n0+D.n1+D.n3 ->uwJ D.n0 D.n1 D.n3<=504:=by
  intro h;unfold uwJ;split_ifs<;>omega
 obtain ⟨N,u,l,m,e,a,b,p,ml,sl,dl,tl,el,lv⟩:=
  u9h.SVx low hi (by unfold KG at ex;omega) rg su mid BN9 A5B
 refine ⟨N,u,l,m,e,a,b,p,ml,sl,dl,?_,el,lv⟩
 push_cast at tl
 exact tl
private theorem K5 (j:K) (hj:j∈U) (SP:good D P S t j C<=u9h.K2 (KG D)):
  10423369728000000-4970250000*(KG D:ℤ)-4100000000*(u9h.K2 (KG D):ℤ)<=
   gram (targets D) b.row j j:=by
 have sz:=ByU D
 have g:=Finset.sum_le_sum (s:=regular D) fun i hi=>(b.Ya i hi).2.2 j hj
 have AwU:(∑i∈regular D,Bfe D P S t j C i)<=good D P S t j C:=by
  rw[<-D0Q]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
 have IuN:(∑i∈regular D,(Bfe D P S t j C i:ℤ))<=(u9h.K2 (KG D):ℤ):=by
  exact_mod_cast AwU.trans SP
 rw[Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,<-Finset.mul_sum] at g
 unfold gram targets
 rw[Finset.sum_image (HTL D).injOn,KG]
 change _<=∑i∈regular D,(b.d (some (x i))).value j [y D i]*(b.d (some (x i))).value j [y D i]
 unfold KG at IuN
 omega
include a b w
theorem O2G (Yw:2401<=XC) (Kw:∀i,D.k i<=3) (loC:∀i∈C,D.k i=0) (ct:AYY D) (ar:CR6 D)
  (span:uz2 (H D) D.n0 D.n1 D.n3 (3*(r.natDegree+t.natDegree+ix)+2*XC))
  (cn:C.card=D.n0) (s:ℤ) (B:ℕ) (hs:s=uwJ D.n0 D.n1 D.n3) (hb:B=Av6 (KG D)-890000)
  (fm:∀j∈U,1479061<=good D P S t j C+XC)
  (ok:∀j∈U,∃l c:ℕ,
  uij D r t u ix l c s/\2401<=l/\
  c+(S j).natDegree<=r.natDegree/\1479061<=good D P S t j C+l):
  U.card<=B+7651:=by
 subst s B
 obtain ⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=K7 ar (span)
 let V:=U.filter fun j=>good D P S t j C<=u9h.K2 (KG D)
 let W:=U.filter fun j=>¬good D P S t j C<=u9h.K2 (KG D)
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U):gram (b.ON M) (b.BvF (CiW D r t u ix C.card 11)) j j<=m*100000000000000:=by
  have jp:=b.Jm2 a w ct ok fm cn j hj
  have js:1479061<=good D P S t j C+XC:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  unfold AAO width at jp
  unfold B47 cover at er
  have ad:=b.Flm a w ct Kw loC cn.le j hj j hj 11 (by decide)
  rw[gs] at ad
  rw[cn] at ad ⊢
  clear * - ad jp js er sd tl Yw
  have x:=le_max_left (0:ℤ) (good D P S t j C-1476660)
  rw[show (good D P S t j C:ℤ)+2401-1479061=good D P S t j C-1476660 by ring] at jp
  push_cast at tl jp
  split at ad<;>linarith
 have A5B:=b.O4I a w ct ok fm cn rfl Kw loC
 have sc (i j:K):
   gram (b.ON M) (fun k a=>10*(b.BvF (CiW D r t u ix C.card 11)) k a) i j=100*gram (b.ON M) (b.BvF (CiW D r t u ix C.card 11)) i j:=by
  unfold gram
  rw[Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _=>by ring
 have hi:W.card<=815001:=by
  apply u3i.high W (b.ON M) (fun k a=>10*(b.BvF (CiW D r t u ix C.card 11)) k a)
  .intro i hi
   rw[sc]
   have h:=up i (Finset.mem_filter.mp hi).1
   clear * - h ml
   omega
  intro i hi j hj ne
  rw[sc]
  obtain ⟨im,ip⟩:=Finset.mem_filter.mp hi
  obtain ⟨jm,jp⟩:=Finset.mem_filter.mp hj
  have h:=(A5B i im j jm ne).2 (not_le.mp ip) (not_le.mp jp)
  omega
 have lo:V.card<=Av6 (KG D)-1700000:=by
  apply umd.scale V _ (b.BvF (CiW D r t u ix C.card 11)) _ (b.sub w) bound (l*100000000000000) (e*10000000000)
    (m*100000000000000) (Av6 (KG D)-1700000) (a:=h) (b:=k) (p:=p)
  .push_cast
   rw[show (e:ℝ)*10000000000/100000000000000=(e:ℝ)/10000 by ring]
   simpa only[mul_div_cancel_right₀ _ (by norm_num:(100000000000000:ℝ)≠0)] using lv
  .intro i hi
   rw[b.Ik0 a]
   have bd:=b.K5 i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
   clear * - bd dl
   omega
  .exact fun i hi=>up i (Finset.mem_filter.mp hi).1
  intro i hi j hj ne
  exact le_trans (A5B i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1 (by clear * - el; omega)
 have K8:1700000<=Av6 (KG D):=by unfold Av6;split_ifs<;>decide
 omega
end AOj
end
end udI
section
theorem M1i (ct:AYY D) (tp:uh7 D t)
  (DcG:∀n:ugW.Normal D t,u3g D t n.G)
  (b:ugW D U P S r t u ix XC)
  (pair:∀i∈U,∀j∈U,i≠j->IsCoprime t (P i*S j+P j*S i)):
  ∃V⊆U,U.card<=V.card+4*t.natDegree/\
   ∃ (A B:K->K[X]) (g:K[X]),udI D V A B r t u g ix XC/\
   (∀i∈V,∃d:K[X],P i=d*A i/\S i=d*B i)/\
   ∀i∈V,(EuclideanDomain.gcd (S i) (P i)).natDegree+(B i).natDegree<=r.natDegree/\
   uff D (P i) (S i*t) t⊆uff D (A i) (B i*t) t:=by
 obtain ⟨n⟩:=ugW.JpK ct tp
 obtain ⟨V,sub,sz,tm⟩:=n.trim U P S (fun i hi=>(b.base i hi).2.2.2.2.1) pair
 choose! A B d pa sb WU using fun i (hi:i∈V)=>F9n (P i) (S i) (b.base i (sub hi)).1
 have dn (i:K) (hi:i∈V):d i≠0/\B i≠0:=by
  have h:=(b.base i (sub hi)).1
  rw[sb i hi] at h
  exact ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩
 have dd (i:K) (hi:i∈V):(d i).natDegree+(B i).natDegree=r.natDegree:=by
  rw[<-natDegree_mul (dn i hi).1 (dn i hi).2,<-sb i hi,(b.base i (sub hi)).2.1]
 have dl (i:K) (hi:i∈V):d i∣S i:=⟨_,sb i hi⟩
 have hn (i:K) (hi:i∈V):ATn D (P i) (S i*t)=(d i)^4*ATn D (A i) (B i*t):=by
  rw[pa i hi,sb i hi,mul_assoc,LXR]
 have cr (i:K) (hi:i∈V):IsCoprime (d i) r:=
  (b.base i (sub hi)).2.2.2.2.2.of_isCoprime_of_dvd_left (dl i hi)
 refine ⟨V,sub,sz,A,B,n.G,⟨b.rn,b.tn,b.un,n.gn,b.ur,n.gt,b.rt,b.rc,b.clear,b.res,
  DcG n,⟨_,n.c⟩,?_,WU,?_,?_,?_,?_,?_,?_⟩,fun i hi=>⟨_,pa i hi,sb i hi⟩,?_⟩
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
  rw[pa i hi,sb i hi,mul_assoc,G4K] at g
  rw[hn i hi] at pn
  exact ⟨(mul_eq_zero.mp g).resolve_left (pow_ne_zero _ (dn i hi).1),right_ne_zero_of_mul pn⟩
 .intro i hi
  obtain ⟨_,_,M,e,mc⟩:=b.graph i (sub hi)
  exact Ha3 (dn i hi).1 (cr i hi)
   ((cr i hi).pow_right.of_isCoprime_of_dvd_right b.ur) ((hn i hi).symm.trans e) mc
 .intro i hi
  have cp:IsCoprime (d i) t:=(b.base i (sub hi)).2.2.2.2.1.of_isCoprime_of_dvd_left (dl i hi)
  exact Ha3 (dn i hi).1 cp (cp.of_isCoprime_of_dvd_right n.gt)
   ((hn i hi).symm.trans (n.CdD (P i) (S i))) (tm i hi).symm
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
    obtain ⟨l,r,E⟩:=WU i hi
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
theorem SkM (Yw:2401<=XC) (ct:AYY D) (Kw:∀i,D.k i<=3) (ar:CR6 D)
  (p:ugW D U P S r t u ix XC)
  (tp:uh7 D t) (DcG:∀n:ugW.Normal D t,u3g D t n.G)
  (pair:∀i∈U,∀j∈U,i≠j->IsCoprime t (P i*S j+P j*S i))
  (small:t.natDegree+ix<=10000)
  (span:uz2 (H D) D.n0 D.n1 D.n3 (3*(r.natDegree+t.natDegree+ix)+2*XC))
  (ha:(D.gj 2).natDegree+4*ix+5242874<=D.Mg)
  (hb:(D.gj 1).natDegree+2*ix+2+5242874<=2097152+D.Mg)
  (s:ℤ) (B:ℕ) (sl:s=uwJ D.n0 D.n1 D.n3) (ts:B=Av6 (udI.AOj.KG D)-890000)
  (K4:Finset I) (cn:K4.card=D.n0) (zero:∀i∈K4,D.k i=0)
  (ok:∀i∈U,∃l:ℕ,udI.AOj.uij D r t u ix l
   (EuclideanDomain.gcd (S i) (P i)).natDegree s/\
   2401<=l/\l<=XC/\1479061<=((uff D (P i) (S i*t) t)\K4).card+l):
  U.card<=B+47651:=by
 obtain ⟨V,sub,sz,A,C,h,a,_,clean⟩:=M1i ct tp DcG p pair
 obtain ⟨e⟩:=a.FpB ct Kw (udI.Jow ct (by omega) ha hb) K4 zero
 obtain ⟨M,w⟩:=udI.ground (U:=V) (D:=D) (P:=A) (S:=C)
  (r:=r) (t:=t) (u:=u) (g:=h)
 have Aur(i:K)(hi:i∈V):∃l c:ℕ,udI.AOj.uij D r t u ix l c s/\2401<=l/\
   c+(C i).natDegree<=r.natDegree/\l<=XC/\1479061<=udI.AOj.good D A C t i K4+l:=by
  obtain ⟨l,KX,l0,MO,SP⟩:=ok i (sub hi)
  refine ⟨l,_,KX,l0,(clean i hi).1,MO,SP.trans (Nat.add_le_add_right (Finset.card_le_card ?_) _)⟩
  exact Finset.sdiff_subset_sdiff (clean i hi).2 (Finset.Subset.refl _)
 have main:=e.O2G a w Yw Kw zero ct ar span cn s B sl ts (fun i hi=>by
  obtain ⟨_,_,_,_,_,MO,SP⟩:=Aur i hi
  exact SP.trans (Nat.add_le_add_left MO _)) (fun i hi=>by
  obtain ⟨l,c,X7,l0,de,_,SP⟩:=Aur i hi
  exact ⟨l,c,X7,l0,de,SP⟩)
 omega
